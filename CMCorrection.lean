module

public import New.Derivatives.FormalGroup.Exponent
public import New.Derivatives.FormalGroup.Resolution
public import Lib.CM.Integrality.LogTheta

/-!
Specialization to the original complex multiplication lattice.
The signs here use the logarithm of theta. Upstream negLogTheta uses its negative.
-/

@[expose] public section
noncomputable section
namespace CMCorrection

open PowerSeries New
set_option autoImplicit false

variable {p d : ℕ} [Fact p.Prime] [PrimeSevenModEight d] [PadicPlace p]

/-- Substitution into any series respects agreement below q. -/
theorem subst_agree {K : Type} [Field K] {q : ℕ} {f g : K⟦X⟧}
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (he : ∀ n < q, coeff n f = coeff n g) (F : K⟦X⟧) (n : ℕ) (hn : n < q) :
    coeff n (F.subst f) = coeff n (F.subst g) := by
  have hd : X ^ q ∣ f-g := X_pow_dvd_iff.mpr (by
    intro k hk
    rw [map_sub, he k hk, sub_self])
  rw [coeff_subst' (.of_constantCoeff_zero hf), coeff_subst' (.of_constantCoeff_zero hg)]
  apply finsum_congr
  intro k
  have h := X_pow_dvd_iff.mp (hd.trans (sub_dvd_pow_sub_pow f g k)) n hn
  rw [map_sub, sub_eq_zero] at h
  rw [h]

variable (C : CMLattice d)

/-- The logarithmic leading coefficient, with its denominator removed. -/
def leading (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℂ_[p] :=
  -((p : ℂ_[p]) * coeff (p+1) C.negLogTheta)

theorem leading_norm (hi : chiK d p = -1) : ‖leading C p‖ = 1 := by
  have hu := C.norm_coeff_exponentSeries_eq_one hi (one_ne_zero : (1 : ℂ_[p]) ≠ 0)
  simpa [leading, CMLattice.exponentSeries, CMLattice.negLogThetaPart,
    coeff_congruencePart, Nat.ModEq.refl, smul_eq_mul] using hu

def correction (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℂ_[p]⟦X⟧ :=
  (-(leading C p / p)) • (X ^ (p+1))

def corrected (p : ℕ) [Fact p.Prime] [PadicPlace p] : ℂ_[p]⟦X⟧ :=
  taylorVia ιₚ C.θ * expSubst (correction C p)

omit [PrimeSevenModEight d] in
theorem correction_zero : constantCoeff (correction C p) = 0 := by
  simp [correction]

theorem correction_agree (hp : 2 < p) (hi : chiK d p = -1)
    (n : ℕ) (hn : n < p*p) :
    coeff n (correction C p) = coeff n C.negLogThetaPart := by
  have hq : primeNorm d p = p*p := by simp [primeNorm, hi, pow_two]
  have hl : p + 1 < p*p - 1 := by
    have hmul := Nat.mul_le_mul_right p hp
    omega
  have hiff : n ≡ p+1 [MOD p*p-1] ↔ n = p+1 := by
    constructor
    · intro h
      apply h.eq_of_abs_lt
      rw [abs_lt]
      omega
    · rintro rfl; exact Nat.ModEq.refl _
  have hne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [correction, coeff_smul, coeff_X_pow, CMLattice.negLogThetaPart, coeff_congruencePart,
    hq, smul_eq_mul]
  simp only [hiff]
  split
  · subst n
    unfold leading
    field_simp
  · simp

/-- The actual corrected theta series has integral coefficients in all degrees < p². -/
theorem corrected_below (hp : 2 < p) (hi : chiK d p = -1)
    (n : ℕ) (hn : n < p*p) : ‖coeff n (corrected C p)‖ ≤ 1 := by
  have hq : primeNorm d p = p*p := by simp [primeNorm, hi, pow_two]
  have hc : constantCoeff (-C.negLogTheta : ℂ_[p]⟦X⟧) = 0 := by
    simp [C.constantCoeff_negLogTheta]
  have hf : constantCoeff (C.negLogThetaPart - C.negLogTheta : ℂ_[p]⟦X⟧) = 0 := by
    rw [map_sub, C.constantCoeff_negLogThetaPart, C.constantCoeff_negLogTheta, sub_zero]
  have he : ∀ i < p*p, coeff i (-C.negLogTheta + correction C p) =
      coeff i (C.negLogThetaPart - C.negLogTheta) := by
    intro i h
    rw [map_add, map_sub, map_neg, correction_agree C hp hi i h, add_comm, sub_eq_add_neg]
  have he' : constantCoeff (-C.negLogTheta + correction C p) = 0 := by
    rw [map_add, hc, correction_zero, add_zero]
  rw [corrected, C.taylorVia_theta_eq_expSubst, ← expSubst_add _ hc (correction_zero C)]
  rw [show coeff n (expSubst (-C.negLogTheta + correction C p)) =
      coeff n (expSubst (C.negLogThetaPart - C.negLogTheta)) from
        subst_agree he' hf he (exp ℂ_[p]) n hn]
  exact C.norm_coeff_le_one_of_lt C.expSubst_negLogThetaPart_sub_mem (by rwa [hq])

end CMCorrection
#print axioms CMCorrection.leading_norm
#print axioms CMCorrection.corrected_below
