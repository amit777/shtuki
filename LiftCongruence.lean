import Init

/-!
The polynomial congruence used in the binary test, before division by p.
The application is to the box modulo p². We need neither a residue field
nor cancellability of p in this ring. The input is the elementary binomial
identity (x+y)^p = x^p + y^p + p C(x,y) for a polynomial over the naturals.
-/
namespace LiftCongruence
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option autoImplicit false

/-- Syntax for polynomials with nonnegative integer coefficients. -/
inductive Poly
  | one | X | Y
  | add (f g : Poly)
  | mul (f g : Poly)

variable {A : Type} [CommRing A] {p : Nat}

def eval (x y : A) : Poly → A
  | .one => 1
  | .X => x
  | .Y => y
  | .add f g => eval x y f + eval x y g
  | .mul f g => eval x y f * eval x y g

def Binomial (p : Nat) (C : Poly) (A : Type) [CommRing A] : Prop :=
  ∀ x y : A, (x+y)^p = x^p + y^p + (Nat.cast p : A) * eval x y C

private theorem one_pow (n : Nat) : (1 : A) ^ n = 1 := by
  induction n with
  | zero => exact Semiring.pow_zero _
  | succ _ ih => rw [Semiring.pow_succ, ih, Semiring.mul_one]

private theorem pow_mul (x : A) (m n : Nat) : x ^ (m*n) = (x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero, Semiring.pow_zero, Semiring.pow_zero]
  | succ n ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

/-- Frobenius on expressions, modulo p, encoded after multiplying by p. -/
theorem frobenius (hsq : (Nat.cast p : A) * p = 0)
    (C : Poly) (hC : Binomial p C A) (x y : A) (f : Poly) :
    (Nat.cast p : A) * eval (x^p) (y^p) f = (Nat.cast p : A) * (eval x y f)^p := by
  induction f with
  | one => simp only [eval, one_pow]
  | X | Y => rfl
  | add f g ihf ihg =>
    simp only [eval]
    rw [hC, Semiring.left_distrib, Semiring.left_distrib, ihf, ihg,
        ← Semiring.mul_assoc _ (Nat.cast p : A), hsq, Semiring.zero_mul,
        Semiring.add_zero, Semiring.left_distrib]
  | mul f g ihf ihg =>
    simp only [eval]
    rw [CommSemiring.mul_pow, ← Semiring.mul_assoc, ihf,
        Semiring.mul_assoc, CommSemiring.mul_left_comm, ihg,
        CommSemiring.mul_left_comm]

/-- First-order binomial expansion at a square-zero increment. -/
private theorem linear (x h : A) (hh : h*h = 0) (k : Nat) :
    (x+h)^(k+1) = x^(k+1) + Nat.cast (k+1) * x^k * h := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Semiring.pow_one, Semiring.natCast_one,
      Semiring.pow_zero, Semiring.one_mul]
  | succ k ih =>
    rw [Semiring.pow_succ (x+h) (k+1), ih, Semiring.natCast_succ (k+1),
      Semiring.pow_succ x (k+1), Semiring.pow_succ x k]
    grind

private theorem lift (hp : 0 < p) (hsq : (Nat.cast p : A) * p = 0) (x c : A) :
    (x + (Nat.cast p : A)*c)^p = x^p := by
  have h : ((Nat.cast p : A)*c) * (p*c) = 0 := by grind
  have he := linear x _ h (p-1)
  rw [Nat.sub_add_cancel hp] at he
  rw [he]
  grind

/-- In the box modulo p², (X+Y)^(p(p+1)) equals p times Q^p.
Lift this congruence back to the torsion-free box before dividing by p. -/
theorem binary (hp : 0 < p) (hsq : (Nat.cast p : A) * p = 0)
    (C : Poly) (hC : Binomial p C A)
    (x y : A) (hx : x^(p*p) = 0) (hy : y^(p*p) = 0) :
    (x+y)^(p*(p+1)) = (Nat.cast p : A) * ((x+y)*eval x y C)^p := by
  have hp2 : (x+y)^(p*p) = (Nat.cast p : A) * (eval x y C)^p := by
    rw [pow_mul, hC, lift hp hsq, hC, ← pow_mul x, ← pow_mul y, hx, hy,
        frobenius hsq C hC x y C]
    grind
  rw [Nat.mul_succ, Semiring.pow_add, hp2, CommSemiring.mul_pow]
  grind

end LiftCongruence

#print axioms LiftCongruence.binary
