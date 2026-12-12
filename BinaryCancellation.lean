import Init

/-!
Cancellation in the two-variable proof, computed modulo p.
The ambient ring can have zero divisors. In the application it is the
truncated polynomial ring over O/pO. The theta addition formula supplies
one even coefficient that vanishes after clearing denominators. The
hypotheses name this coefficient, its unit property and the polynomial
congruence used in the research note.
-/
namespace BinaryCancellation
open Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
set_option autoImplicit false

/-- (s + 1) ⋯ (s + r). Starting with s = 0 gives r!. -/
def rising (s : Nat) : Nat → Nat
  | 0 => 1
  | r+1 => rising s r * (s+(r+1))

def fact := rising 0

/-- (p+r)! with the single factor p removed. -/
def omitted (p r : Nat) := fact (p-1) * rising p r

theorem clear (p r : Nat) (hp : 0 < p) :
    fact (p+r) = p * omitted p r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, omitted, rising, Nat.mul_one]
    have h : fact ((p-1)+1) = fact (p-1) * ((p-1)+1) := by
      simp [fact, rising]
    rw [Nat.sub_add_cancel hp] at h
    exact h.trans (Nat.mul_comm _ _)
  | succ r ih =>
    have h : fact (p + (r+1)) = fact (p+r) * (p+(r+1)) := by
      simp [fact, ← Nat.add_assoc, rising]
    rw [h, ih]
    simp only [omitted, rising, Nat.mul_assoc]

variable {A : Type} [CommRing A] {p : Nat}

private theorem rising_mod (hz : (Nat.cast p : A) = 0) (r : Nat) :
    (Nat.cast (rising p r) : A) = (Nat.cast (fact r) : A) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have he : fact (r+1) = fact r * (r+1) := by simp [fact, rising]
    rw [rising, he, Semiring.natCast_mul, Semiring.natCast_mul, ih,
        Semiring.natCast_add p (r+1), hz, Semiring.add_comm, Semiring.add_zero]

/-- If the parity test at one unit coefficient c succeeds, the numerators
of every possibly nonintegral degree (p+r)(p+1) vanish modulo p. -/
theorem cancel_all (hz : (Nat.cast p : A) = 0) (a b Q W c : A)
    (hw : W = Q ^ p) (hc : ∃ u, c * u = 1)
    (htest : (a ^ p + (Nat.cast (fact (p-1)) : A) * b) * c = 0) (r : Nat) :
    (Nat.cast (fact r) : A) * (a * Q) ^ (p+r) +
    (Nat.cast (omitted p r) : A) * b * W * (a * Q) ^ r = 0 := by
  obtain ⟨u, hu⟩ := hc
  have hkill : a ^ p + (Nat.cast (fact (p-1)) : A) * b = 0 := by
    have h := congrArg (fun x => x * u) htest
    rwa [Semiring.mul_assoc, hu, Semiring.mul_one, Semiring.zero_mul] at h
  rw [hw, Semiring.pow_add, CommSemiring.mul_pow a Q p, omitted,
      Semiring.natCast_mul, rising_mod hz]
  calc
    _ = (a ^ p + (Nat.cast (fact (p-1)) : A) * b) *
        ((Nat.cast (fact r) : A) * Q ^ p * (a * Q) ^ r) := by grind
    _ = 0 := by rw [hkill, Semiring.zero_mul]

end BinaryCancellation

#print axioms BinaryCancellation.clear
#print axioms BinaryCancellation.cancel_all
