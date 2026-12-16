module

public import BoxSpan
public import Lib.General.Algebra.IntegralPowerSeries
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring

/-! Two ways for an integral exponent to avoid non-unit factorials. -/
@[expose] public section
noncomputable section
namespace FrobErrors

open New BoxSpan SeriesImage ExactJets Finset MvPowerSeries
set_option autoImplicit false

variable {K : Type} [Field K] [CharZero K] {n p : ℕ}
  {S : Subring K} {ν : Orders n} {F G : PS n K}

theorem cc_exp (h : constantCoeff F = 0) : constantCoeff (expSubst F) = 1 := by
  rw [expSubst, PowerSeries.constantCoeff_subst_of_constantCoeff_zero h,
    PowerSeries.constantCoeff_exp, map_one]

theorem exp_zero : expSubst (0 : PS n K) = 1 := by
  rw [expSubst, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp, map_one, map_one]

theorem exp_cancel (h : constantCoeff F = 0) : expSubst F * expSubst (-F) = 1 := by
  rw [← expSubst_add _ h (by rw [map_neg,h,neg_zero]), add_neg_cancel, exp_zero]

omit [CharZero K] in
theorem mapped (A : PS n S) : Bound S ν (MvPowerSeries.map S.subtype A) := by
  intro e _
  rw [coeff_map]
  exact (coeff e A).property

omit [CharZero K] in
theorem scalar {a : K} (ha : a ∈ S) : Bound S ν (C a) := by
  intro e _
  rw [coeff_C]
  split
  · exact ha
  · exact S.zero_mem

omit [CharZero K] in
theorem var (i : Fin n) : Bound S ν (X i) := by
  intro e _
  rw [coeff_X]
  split <;> simp

theorem sum_defect {R I : Type} [CommRing R] (hp : p.Prime) (f : I → R) (s : Finset I) :
    ∃ B : R, (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p = p * B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hp (f a) (∑ i ∈ s, f i)
    refine ⟨B + f a * (∑ i ∈ s, f i) * r, ?_⟩
    rw [sum_insert ha, sum_insert ha, hr, mul_add, ← hB]
    ring

structure Safe (S : Subring K) (ν : Orders n) (F : PS n K) : Prop where
  zero : constantCoeff F = 0
  bound : Bound S ν (expSubst F)

theorem Safe.add (hf : Safe S ν F) (hg : Safe S ν G) : Safe S ν (F+G) :=
  ⟨by rw [map_add,hf.zero,hg.zero,add_zero],
   by rw [expSubst_add _ hf.zero hg.zero]; exact hf.bound.mul hg.bound⟩

theorem Safe.sum {I : Type} (s : Finset I) (f : I → PS n K)
    (h : ∀ i, Safe S ν (f i)) : Safe S ν (∑ i ∈ s, f i) := by
  refine ⟨by simp [map_sum, fun i => (h i).zero], ?_⟩
  rw [expSubst_sum (fun i => (h i).zero)]
  exact Bound.prod _ fun i => (h i).bound

variable [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p]

theorem Safe.of_vanish (hp : p.Prime) (hf : Bound S ν F) (h₀ : constantCoeff F = 0)
    (hz : ∀ e ≤ idx ν, coeff e (F ^ p) = 0) : Safe S ν F := by
  refine ⟨h₀, fun e he => ?_⟩
  have hs : PowerSeries.HasSubst F := .of_constantCoeff_zero h₀
  rw [expSubst, PowerSeries.coeff_subst hs,
    finsum_eq_sum _ (PowerSeries.coeff_subst_finite hs _ _)]
  apply S.sum_mem
  intro k _
  rw [smul_eq_mul]
  by_cases hk : k < p
  · apply S.mul_mem _ (hf.pow k e he)
    obtain ⟨v,hv⟩ := factorial_scalar S hp (hk.trans_le (Nat.le_mul_of_pos_right p hp.pos))
    rw [Nat.div_eq_of_lt hk,pow_zero,one_mul] at hv
    rw [PowerSeries.coeff_exp,map_div₀,map_one,map_natCast,hv,one_div]
    have hi : (S.subtype v.val)⁻¹ = S.subtype (↑v⁻¹ : S) := by
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← map_mul, Units.inv_mul, map_one]
    rw [hi]
    exact (↑v⁻¹ : S).property
  · have hmatch : Matches ν (F^p) 0 := fun a ha => by rw [hz a ha, map_zero]
    have eq := hmatch.mul (show Matches ν (F^(k-p)) (F^(k-p)) from fun _ _ => rfl)
    rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt hk),zero_mul] at eq
    rw [eq _ he,map_zero,mul_zero]
    exact S.zero_mem

theorem Safe.axis (hp : p.Prime) (hν : ∀ i, ν i < p*p) (i : Fin n) (hg : Bound S ν G) :
    Safe S ν (X i ^ p * G) := by
  apply Safe.of_vanish hp (((var i).pow p).mul hg) (by simp [zero_pow hp.ne_zero])
  intro e he
  rw [mul_pow, ← pow_mul]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) e ((he i).trans_lt (hν i))

theorem Safe.degree (hp : p.Prime) (hν : (idx ν).degree < p*p) (hf : Bound S ν F)
    (h₀ : constantCoeff F = 0) (ho : (p : ℕ∞) ≤ F.order) : Safe S ν F := by
  apply Safe.of_vanish hp hf h₀
  intro e he
  have hlt : (e.degree : ℕ∞) < p • (p : ℕ∞) := by
    rw [nsmul_eq_mul, ← Nat.cast_mul]
    exact_mod_cast (Finsupp.degree_mono he).trans_lt hν
  exact coeff_of_lt_order (hlt.trans_le
    ((nsmul_le_nsmul_right ho _).trans (le_order_pow _)))

end FrobErrors
#print axioms FrobErrors.Safe.degree
