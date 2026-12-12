module

public import Init

/-!
Binary integrality by comparing one coefficient after X ↦ (1+T)X.
The formal series identity is an input, represented by its ordinary
coefficient equations. The indexing constraints explicitly encode the
three factors U(X,Y,T) f(X,Y) f(TX,Y), with U(0,0,T) = 1.
-/
@[expose] public section
namespace CoefficientDescent
open Lean.Grind
set_option autoImplicit false

variable {A : Type} [CommRing A]
abbrev Series (A : Type) := Nat → Nat → A

structure Closed (O : A → Prop) : Prop where
  zero : O 0
  add : ∀ {a b}, O a → O b → O (a+b)
  mul : ∀ {a b}, O a → O b → O (a*b)

/-- X^i Y^j T^t from U, X^a Y^b from f, X^c Y^d T^c from f(TX,Y).
The terms with i=j=0 and t>0 vanish by normalization and are omitted. -/
structure Term (n m r : Nat) where
  i : Nat
  j : Nat
  t : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  x : i + a + c = n
  y : j + b + d = m
  aux : t + c = r
  normalized : i + j = 0 → t = 0

def value {n m r : Nat} (u : Nat → Nat → Nat → A) (f : Series A)
    (s : Term n m r) : A :=
  u s.i s.j s.t * f s.a s.b * f s.c s.d

/-- B n r is the coefficient of T^r in (1+T)^n. -/
def Split (q : Nat) (O : A → Prop) (B f : Series A) : Prop :=
  ∃ u : Nat → Nat → Nat → A, (∀ i j t, O (u i j t)) ∧
    ∀ n m r, n < q → m < q → 0 < r → r < n →
      ∃ terms : List (Term n m r),
        B n r * f n m = (terms.map (value u f)).sum

/-- An interior binomial coefficient is a unit for each p < n < q. -/
def Detect (p q : Nat) (O : A → Prop) (B : Series A) : Prop :=
  ∀ n, p < n → n < q →
    ∃ r, 0 < r ∧ r < n ∧ ∃ v, O v ∧ v * B n r = 1

variable {p q : Nat} {O : A → Prop} {B f : Series A}

private theorem closed_sum {ι : Type} (h : Closed O)
    (g : ι → A) (hg : ∀ x, O (g x)) (l : List ι) : O (l.map g).sum := by
  induction l with
  | nil => exact h.zero
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    exact h.add (hg x) ih

/-- Both f coefficients in every contributing summand have smaller degree. -/
theorem recover (h : Closed O) (det : Detect p q O B) (hx : Split q O B f)
    {n m : Nat} (hp : p < n) (hn : n < q) (hm : m < q)
    (low : ∀ a b, a < q → b < q → a+b < n+m → O (f a b)) : O (f n m) := by
  obtain ⟨r,hr,hrn,v,hv,hinv⟩ := det n hp hn
  obtain ⟨u,hu,he⟩ := hx
  obtain ⟨terms,eq⟩ := he n m r hn hm hr hrn
  have good : O (B n r * f n m) := by
    rw [eq]
    apply closed_sum h
    rintro ⟨i,j,t,a,b,c,d,ex,ey,et,hz⟩
    exact h.mul (h.mul (hu i j t) (low a b (by omega) (by omega) (by omega)))
      (low c d (by omega) (by omega) (by omega))
  have result := h.mul hv good
  rwa [← Semiring.mul_assoc, hinv, Semiring.one_mul] at result

/-- The low-degree check suffices whenever the cutoff exceeds 2p. -/
theorem integral (h : Closed O) (bound : 2*p < q) (det : Detect p q O B)
    (hx : Split q O B f) (hy : Split q O B (fun i j => f j i))
    (base : ∀ n m, n+m < q → O (f n m)) :
    ∀ n m, n < q → m < q → O (f n m) := by
  suffices aux : ∀ k n m : Nat, n < q → m < q → n+m < k → O (f n m) from
    fun n m hn hm => aux (n+m+1) n m hn hm (by omega)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro n m hn hm hk
    by_cases hsmall : n+m < q
    · exact base n m hsmall
    by_cases hp : p < n
    · exact recover h det hx hp hn hm (fun a b ha hb hab => ih a b ha hb (by omega))
    exact recover h det hy (show p < m by omega) hm hn
      (fun a b ha hb hab => ih b a hb ha (by omega))

end CoefficientDescent

#print axioms CoefficientDescent.integral
