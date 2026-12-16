module

public import BoxSpan
public import CMCorrection
public import Lib.CM.FormalGroup.FormalParameter
public import Lib.CM.FormalGroup.IntegralParameter
public import Lib.General.Algebra.AdicCompletion

/-! The original CM parameter algebra fills every integral coefficient box below p². -/
@[expose] public section
noncomputable section
namespace CMParameters

open New SeriesImage ExactJets BoxSpan MvPowerSeries Finset
set_option autoImplicit false

variable {p d n : ℕ} [Fact p.Prime] [PadicPlace p] [PrimeSevenModEight d]
  {ν : Orders n} (C : CMLattice d)

omit [PadicPlace p] in
theorem axis {f : PowerSeries ℂ_[p]} (hf : ∀ k < p*p, ‖PowerSeries.coeff k f‖ ≤ 1)
    (hν : ∀ i, ν i < p*p) (i : Fin n) {c : ℂ_[p]} (hc : c ∈ valRingCp p) :
    Bound (valRingCp p) ν (f.subst (c • X i)) := by
  have eq : f.subst (c • X i) =
      PowerSeries.subst (X i : PS n ℂ_[p]) (PowerSeries.rescale c f) := by
    rw [PowerSeries.rescale_eq_subst,
      PowerSeries.subst_comp_subst_apply (.smul_X' c) (.X i),
      PowerSeries.subst_smul (.X i), PowerSeries.subst_X (.X i)]
  intro e he
  rw [eq, PowerSeries.coeff_subst_single]
  split
  · rw [PowerSeries.coeff_rescale]
    exact (valRingCp p).mul_mem ((valRingCp p).pow_mem hc _) (hf _ ((he i).trans_lt (hν i)))
  · exact zero_mem _

omit [PrimeSevenModEight d] in
theorem y_mem : taylorVia ιₚ C.translatedY ∈ C.integralSeriesRing (p := p) := by
  refine (C.isSeriesGenerator_translatedY.mem_iff _).2 ⟨PowerSeries.X, ?_⟩
  rw [seriesToCp_eq_map, PowerSeries.map_X, PowerSeries.subst_X
    (.of_constantCoeff_zero' C.isSeriesGenerator_translatedY.constantCoeff_eq_zero)]

abbrev Y (p : ℕ) [Fact p.Prime] [PadicPlace p] := (taylorVia ιₚ C.translatedY : PowerSeries ℂ_[p])

theorem y_add {u v : PS n ℂ_[p]} (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (bu : Bound (valRingCp p) ν ((Y C p).subst u))
    (bv : Bound (valRingCp p) ν ((Y C p).subst v)) :
    Bound (valRingCp p) ν ((Y C p).subst (u+v)) := by
  obtain ⟨G,hG⟩ := C.exists_translatedY_add (p := p)
  let b : Fin 2 → PS n ℂ_[p] := ![u,v]
  have hb : ∀ i, constantCoeff (b i) = 0 := by intro i; fin_cases i <;> simp [b,hu,hv]
  have hs := hasSubst_of_constantCoeff_zero hb
  have hy : PowerSeries.constantCoeff (Y C p) = 0 :=
    C.isSeriesGenerator_translatedY.constantCoeff_eq_zero
  have hsy : HasSubst (fun i : Fin 2 => (Y C p).subst (X i : PS 2 ℂ_[p])) :=
    hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hy
  have hsb : HasSubst (fun i => (Y C p).subst (b i)) :=
    hasSubst_of_constantCoeff_zero fun i =>
      PowerSeries.constantCoeff_subst_eq_zero (hb i) _ hy
  have h0 : constantCoeff (X (0 : Fin 2) + X 1 : PS 2 ℂ_[p]) = 0 := by simp
  have he := congrArg (MvPowerSeries.subst b) hG
  have sub (t : PS 2 ℂ_[p]) (ht : constantCoeff t = 0) :
      subst b ((Y C p).subst t) = (Y C p).subst (subst b t) :=
    subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ht).const hs _
  change subst b ((Y C p).subst (X (0 : Fin 2) + X 1)) =
    subst b (subst (fun i : Fin 2 => (Y C p).subst (X i : PS 2 ℂ_[p])) (seriesToCp G)) at he
  rw [sub _ h0, subst_add hs, subst_X hs, subst_X hs, subst_comp_subst_apply hsy hs] at he
  simp only [sub _ (constantCoeff_X _), subst_X hs] at he
  change Bound (valRingCp p) ν ((Y C p).subst (b 0 + b 1))
  rw [he]
  exact Bound.subst hsb (by intro i; fin_cases i; exact bu; exact bv) G

theorem y_linear (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    {c : Fin n → ℂ_[p]} (hc : ∀ i, c i ∈ valRingCp p) :
    Bound (valRingCp p) ν ((Y C p).subst (linearSeries c)) := by
  have hy (k : ℕ) (hk : k < p*p) : ‖PowerSeries.coeff k (Y C p)‖ ≤ 1 :=
    C.norm_coeff_le_one_of_lt (y_mem C) (by simpa [primeNorm,hi,pow_two] using hk)
  unfold linearSeries
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty =>
    rw [sum_empty, PowerSeries.subst_zero_of_constantCoeff_zero
      (show PowerSeries.constantCoeff (Y C p) = 0 from
        C.isSeriesGenerator_translatedY.constantCoeff_eq_zero)]
    exact .zero
  | insert i s h ih =>
    rw [sum_insert h]
    exact y_add C (by simp) (by simp) (axis hy hν i (hc i)) ih


omit [PrimeSevenModEight d] in
theorem y_first (c : Fin n → ℂ_[p]) (e : Multi n) (he : e.degree ≤ 1) :
    coeff e ((Y C p).subst (linearSeries c)) = coeff e (linearSeries c) := by
  rw [PowerSeries.coeff_subst (hasSubst_linearSeries c), finsum_eq_single _ 1]
  · rw [show PowerSeries.coeff 1 (Y C p) = 1 from C.isSeriesGenerator_translatedY.coeff_one,
      one_smul, pow_one]
  · intro k hk
    by_cases hz : k = 0
    · rw [hz, PowerSeries.coeff_zero_eq_constantCoeff,
        show PowerSeries.constantCoeff (Y C p) = 0 from
          C.isSeriesGenerator_translatedY.constantCoeff_eq_zero, zero_smul]
    · have hlt : (e.degree : ℕ∞) < k := by exact_mod_cast (show e.degree < k by omega)
      rw [coeff_of_lt_order (hlt.trans_le
        (le_order_pow_of_constantCoeff_eq_zero k (constantCoeff_linearSeries c))), smul_zero]

variable {I : Type} [Fintype I] {μ : I → Fin n → ℂ_[p]}

/-- An integral linear combination recovering each coordinate. -/
def LeftInverse (μ : I → Fin n → ℂ_[p]) : Prop :=
  ∀ i : Fin n, ∃ r : I → valRingCp p, ∑ j, (r j).val • linearSeries (μ j) = X i

theorem spans (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    (hμ : ∀ j i, μ j i ∈ valRingCp p) (hl : LeftInverse μ) :
    Spans (valRingCp p) ν (C.multiSeriesRing μ) where
  bound H hH := by
    obtain ⟨A,rfl⟩ := C.mem_multiSeriesRing_iff.mp hH
    exact Bound.subst (C.hasSubst_translatedY_subst μ) (fun i => y_linear C hi hν (hμ i)) A
  constants _ hc := C.C_mem_multiSeriesRing hc
  linear i := by
    obtain ⟨r,hr⟩ := hl i
    refine ⟨∑ j, (r j).val • (Y C p).subst (linearSeries (μ j)), ?_, ?_⟩
    · exact (C.multiSeriesRing μ).sum_mem fun j _ => C.smul_mem_multiSeriesRing (r j).property
        (CMLattice.subst_mem_multiSeriesRing μ (y_mem C) j)
    · intro e he
      rw [Finsupp.degree_single] at he
      rw [← coeff_X e i, ← hr, map_sum, map_sum]
      exact sum_congr rfl fun j _ => by rw [map_smul, map_smul, y_first C _ e he]

end CMParameters

#print axioms CMParameters.spans
