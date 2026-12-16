module

public import CMParameters
public import ThetaAddition
public import FrobForm
public import BoxDescent
import TauCeti.Topology.Algebra.Valued.ResidueField
import TauCeti.RingTheory.MvPowerSeries.Rescale
import Mathlib.Tactic.Ring

/-! Integrality of the corrected theta series on every linear form in the box. -/
@[expose] public section
noncomputable section
namespace CMForm

open New BoxSpan CMParameters CMCorrection FrobErrors FrobForm SeriesImage ExactJets
  Finset MvPowerSeries
open scoped NNReal
set_option autoImplicit false

variable {p d n : ℕ} [Fact p.Prime] [PadicPlace p] [PrimeSevenModEight d]
  {ν : Orders n} (D : CMLattice d)

omit [PadicPlace p] in
theorem infinite_residue : Infinite (IsLocalRing.ResidueField (valRingCp p)) := by
  let _ : Valued ℂ_[p] ℝ≥0 := NormedField.toValued
  let _ : IsAlgClosed (IsLocalRing.ResidueField (valRingCp p)) :=
    Valued.instIsAlgClosedResidueField (K := ℂ_[p])
  infer_instance

def T (x : Fin n → valRingCp p) := (taylorVia ιₚ D.θ).subst (L x)
def W (x : Fin n → valRingCp p) := (taylorVia ιₚ D.translatedX).subst (L x)
def G (x : Fin n → valRingCp p) := T D x * expSubst (R p (-leading D p) x)

omit [PrimeSevenModEight d] in
theorem W_zero (x : Fin n → valRingCp p) : constantCoeff (W D x) = 0 := by
  rw [W, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (L_zero x),
    D.constantCoeff_taylorVia_translatedX, map_zero]

omit [PrimeSevenModEight d] in
theorem T_one (x : Fin n → valRingCp p) : constantCoeff (T D x) = 1 := by
  rw [T, PowerSeries.constantCoeff_subst_of_constantCoeff_zero (L_zero x),
    D.constantCoeff_taylorVia_theta, map_one]

omit [PrimeSevenModEight d] in
theorem G_one (x : Fin n → valRingCp p) : constantCoeff (G D x) = 1 := by
  rw [G, map_mul, T_one, cc_exp (R_zero ..), one_mul]

theorem W_bound (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p) (x : Fin n → valRingCp p) :
    Bound (valRingCp p) ν (W D x) := by
  let μ : Unit → Fin n → ℂ_[p] := fun _ => vec x
  have h : W D x ∈ D.multiSeriesRing μ :=
    CMLattice.subst_mem_multiSeriesRing μ D.taylorVia_translatedX_mem_integralSeriesRing ()
  obtain ⟨A,he⟩ := D.mem_multiSeriesRing_iff.mp h
  rw [← he]
  exact Bound.subst (D.hasSubst_translatedY_subst μ)
    (fun _ => y_linear D hi hν (c := vec x) fun i => (x i).property) A

omit [PrimeSevenModEight d] in
theorem rescaled (x : Fin n → valRingCp p) :
    rescale (vec x) (G D 1) = G D x := by
  have ha : vec x * vec (1 : Fin n → valRingCp p) = vec x := by ext; simp [vec]
  have ht : rescale (vec x) (T D 1) = T D x := by
    rw [T,L,rescale_subst_linearSeries_eq_mul,ha]
    rfl
  have hr : rescale (vec x) (R p (-leading D p) (1 : Fin n → valRingCp p)) = R p (-leading D p) x := by
    simp only [R, Q, B, L, linearSeries, ← rescaleAlgHom_apply, map_sum, map_mul,
      map_pow, map_smul, rescaleAlgHom_X, vec, Pi.one_apply, Subring.coe_one, one_smul,
      ← smul_eq_C_mul]
  rw [G, map_mul, ht, expSubst, PowerSeries.subst_def,
    MvPowerSeries.rescale_subst _ (PowerSeries.HasSubst.of_constantCoeff_zero (R_zero ..)).const]
  simp only [hr]
  rfl

theorem leading_mem (hi : chiK d p = -1) : leading D p ∈ valRingCp p :=
  mem_valRingCp.mpr (leading_norm D hi).le

theorem low (hp : 2 < p) (hi : chiK d p = -1) (hν : (idx ν).degree < p*p)
    (x : Fin n → valRingCp p) : Bound (valRingCp p) ν (G D x) := by
  have hs : PowerSeries.HasSubst (L x) := .of_constantCoeff_zero (L_zero x)
  have hc : Bound (valRingCp p) ν ((corrected D p).subst (L x)) := by
    intro e he
    rw [PowerSeries.coeff_subst hs, finsum_eq_sum _ (PowerSeries.coeff_subst_finite hs _ _)]
    apply (valRingCp p).sum_mem
    intro k _
    rw [smul_eq_mul]
    by_cases hk : k < p*p
    · exact (valRingCp p).mul_mem (corrected_below D hp hi k hk) ((L_bound x).pow k e he)
    · have hlt : (e.degree : ℕ∞) < k := by
        exact_mod_cast (((Finsupp.degree_mono he).trans_lt hν).trans_le (le_of_not_gt hk))
      rw [coeff_of_lt_order (hlt.trans_le
        (le_order_pow_of_constantCoeff_eq_zero k (L_zero x))), mul_zero]
      exact zero_mem _
  have hd := low_safe (Fact.out : p.Prime) hν (leading_mem D hi) x
  have hsub : PowerSeries.subst (L x) (correction D p) =
      C (-(leading D p / p)) * L x ^ (p+1) := by
    rw [correction, PowerSeries.subst_smul hs, PowerSeries.subst_pow hs,
      PowerSeries.subst_X hs, smul_eq_C_mul]
  have he := hc.mul hd.bound
  rw [corrected, PowerSeries.subst_mul hs, expSubst, PowerSeries.subst_comp_subst_apply
      (.of_constantCoeff_zero' (correction_zero D)) hs, hsub, mul_assoc] at he
  have eq : C (-(leading D p / p)) * L x ^ (p+1) +
      C (leading D p / (p : ℂ_[p])) * (L x ^ p - B p x) * L x = R p (-leading D p) x := by
    rw [R,Q,neg_div,map_neg,pow_succ]
    ring
  rw [← expSubst_add _ (by simp) hd.zero, eq] at he
  exact he


theorem split (hp : 2 < p) (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    (x y : Fin n → valRingCp p) :
    ∃ V, Bound (valRingCp p) ν V ∧ constantCoeff V = 1 ∧
      G D (x+y) * G D (x-y) = G D x ^ 2 * G D y ^ 2 * V := by
  let r := R (n := n) (S := valRingCp p) p (-leading D p)
  let E := (r x + r x) + (r y + r y)
  let Δ := r (x+y) + r (x-y) - E
  have hp' : p.Prime := Fact.out
  have safe : Safe (valRingCp p) ν Δ := split_safe hp' (hp'.odd_of_ne_two hp.ne') hν
    ((valRingCp p).neg_mem (leading_mem D hi)) x y
  refine ⟨(1 - W D x * W D y) * expSubst Δ,
    (Bound.one.sub ((W_bound D hi hν x).mul (W_bound D hi hν y))).mul safe.bound,
    by rw [map_mul, map_sub, map_one, map_mul, W_zero, zero_mul, sub_zero, cc_exp safe.zero,
      one_mul], ?_⟩
  have law := ThetaAddition.formal D (L x) (L y) (L_zero x) (L_zero y)
  have he : T D (x+y) * T D (x-y) =
      T D x ^ 2 * T D y ^ 2 * (1 - W D x * W D y) := by
    rw [T,T,L_add,sub_eq_add_neg x y,L_add,L_neg,← sub_eq_add_neg,
      mul_sub,mul_one,← mul_assoc,eq_sub_iff_add_eq]
    exact law
  have hr (z : Fin n → valRingCp p) : constantCoeff (r z) = 0 := R_zero ..
  have hE : constantCoeff E = 0 := by simp [E,hr]
  have hex : expSubst (r (x+y)) * expSubst (r (x-y)) =
      (expSubst (r x))^2 * (expSubst (r y))^2 * expSubst Δ := by
    rw [← expSubst_add _ (hr _) (hr _), pow_two,pow_two,← expSubst_add _ (hr _) (hr _),
      ← expSubst_add _ (hr _) (hr _),← expSubst_add _ (by simp [hr]) (by simp [hr]),
      ← expSubst_add _ hE safe.zero, show E + Δ = r (x+y) + r (x-y) from add_sub_cancel ..]
  unfold G
  rw [mul_mul_mul_comm, he, hex]
  ring

/-- The full coordinatewise box, even above total degree p². -/
theorem integral (hp : 2 < p) (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    (x : Fin n → valRingCp p) : Bound (valRingCp p) ν (G D x) := by
  let _ : Infinite (IsLocalRing.ResidueField (valRingCp p)) := infinite_residue
  apply BoxDescent.integral hp hν _ x
  refine ⟨G_one D, ?_, ?_, split D hp hi hν⟩
  · intro y e
    rw [← rescaled D y, coeff_rescale, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  · intro e _ he
    let b : Orders n := fun i => e i
    have hb : idx b = e := by ext; rfl
    exact low D hp hi (ν := b) (by rwa [hb]) 1 e hb.ge

end CMForm

#print axioms CMForm.integral
