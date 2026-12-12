module

public import Rescaling
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
Specialize the rescaling criterion to the norm unit ball of ℂ_[p].
The bound on the norm of p gives the residue characteristic.
-/

@[expose] public section
noncomputable section
namespace Rescaling

set_option autoImplicit false

/-- The same norm unit ball as the upstream definition of New.valRingCp. -/
def integers (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] :=
  (NormedField.valuation (K := ℂ_[p])).integer

variable {p : ℕ} [Fact p.Prime]

theorem mem_integers {x : ℂ_[p]} : x ∈ integers p ↔ ‖x‖ ≤ 1 := Iff.rfl

private theorem norm_prime_lt (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by
  have e : ‖(p : ℂ_[p])‖ = ‖(p : ℚ_[p])‖ := by
    simpa only [PadicAlgCl.coe_eq, map_natCast, PadicComplex.coe_natCast] using
      PadicComplex.norm_extends' p (p : ℚ_[p])
  exact e.trans_lt Padic.norm_p_lt_one

private theorem not_unit_prime (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : integers p) := by
  intro hu
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have h : (p : ℂ_[p]) * v.val = 1 := by simpa using congrArg (integers p).subtype hv
  have hn : ‖(p : ℂ_[p]) * v.val‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (mem_integers.mp v.property))
      (norm_prime_lt p)
  rw [h, norm_one] at hn
  exact lt_irrefl _ hn

/-- On the p²-by-p² box, integrality of a symmetric rescaling series
in low total degree propagates to every coefficient. -/
theorem padic_integral {F : Bi ℂ_[p]} (hp : 2 < p)
    (split : Rescales (integers p) (p*p) F)
    (symm : ∀ i j, xy F i j = xy F j i)
    (base : ∀ i j, i+j < p*p → ‖xy F i j‖ ≤ 1) :
    ∀ i j, i < p*p → j < p*p → ‖xy F i j‖ ≤ 1 := by
  let _ : IsLocalRing (integers p) := by unfold integers; infer_instance
  let _ : CharP (IsLocalRing.ResidueField (integers p)) p := by
    apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    rw [← map_natCast (IsLocalRing.residue (integers p)), IsLocalRing.residue_eq_zero_iff,
        IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact not_unit_prime p
  exact integral hp split symm (fun i j h => (mem_integers.mpr (base i j h)))

end Rescaling

#print axioms Rescaling.padic_integral
