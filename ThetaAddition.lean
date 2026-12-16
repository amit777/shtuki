module

public import SeriesLines
public import Lib.CM.Sigma.ThetaSections
public import Lib.CM.Integrality.LogTheta

/-! Transfer the analytic theta addition theorem to formal inputs. -/
@[expose] public section
noncomputable section
namespace ThetaAddition

open New MvPowerSeries
set_option autoImplicit false
variable {R σ τ : Type} [Field R]

/-- Polynomial form of theta addition, with no division by theta. -/
def Law (T x : PowerSeries R) (u v : MvPowerSeries σ R) : Prop :=
  T.subst (u+v) * T.subst (u-v) +
    T.subst u ^ 2 * T.subst v ^ 2 * x.subst u * x.subst v =
    T.subst u ^ 2 * T.subst v ^ 2

private theorem sub_eval {u : MvPowerSeries σ R} (hu : constantCoeff u = 0)
    {b : σ → MvPowerSeries τ R} (hb : HasSubst b) (f : PowerSeries R) :
    subst b (f.subst u) = f.subst (subst b u) :=
  subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hu).const hb f

theorem Law.subst {T x : PowerSeries R} {u v : MvPowerSeries σ R}
    (law : Law T x u v) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    {b : σ → MvPowerSeries τ R} (hb : HasSubst b) :
    Law T x (MvPowerSeries.subst b u) (MvPowerSeries.subst b v) := by
  unfold Law at *
  have he := congrArg (MvPowerSeries.subst b) law
  simpa only [subst_add hb, subst_mul hb, subst_pow hb, sub_eval hu hb, sub_eval hv hb,
    sub_eval (show constantCoeff (u+v) = 0 by simp [hu,hv]) hb,
    sub_eval (show constantCoeff (u-v) = 0 by simp [hu,hv]) hb, subst_sub hb] using he

theorem Law.map {T x : PowerSeries R} {u v : MvPowerSeries σ R}
    (law : Law T x u v) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    {K : Type} [Field K] (ι : R →+* K) :
    Law (PowerSeries.map ι T) (PowerSeries.map ι x) (MvPowerSeries.map ι u)
      (MvPowerSeries.map ι v) := by
  unfold Law at *
  have he := congrArg (MvPowerSeries.map ι) law
  simpa only [map_add, map_mul, map_pow, map_sub,
    PowerSeries.map_subst (.of_constantCoeff_zero hu),
    PowerSeries.map_subst (.of_constantCoeff_zero hv),
    PowerSeries.map_subst (.of_constantCoeff_zero (show constantCoeff (u+v) = 0 by simp [hu,hv])),
    PowerSeries.map_subst (.of_constantCoeff_zero (show constantCoeff (u-v) = 0 by simp [hu,hv]))]
    using he

variable {d : ℕ} (C : CMLattice d)

private theorem on_line (a b : ℂ) :
    Law (taylorAtZero C.θ) (taylorAtZero C.translatedX)
      (a • PowerSeries.X) (b • PowerSeries.X) := by
  let f := fun z : ℂ => C.θ ((a+b)*z) * C.θ ((a-b)*z) +
    C.θ (a*z)^2 * C.θ (b*z)^2 * C.translatedX (a*z) * C.translatedX (b*z)
  let g := fun z : ℂ => C.θ (a*z)^2 * C.θ (b*z)^2
  let s := {z : ℂ | z + C.t ∉ C.Λ}
  let w := (fun z => a*z) ⁻¹' s ∩ (fun z => b*z) ⁻¹' s
  have hs : IsOpen s := C.isOpen_setOf_add_t_notMem
  have hw : IsOpen w := (hs.preimage (by fun_prop : Continuous fun z => a*z)).inter
    (hs.preimage (by fun_prop : Continuous fun z => b*z))
  have hz : (0 : ℂ) ∈ w := by simp [w,s,C.t_notMem]
  have agree : Set.EqOn f g w := by
    intro z h
    have ha : a*z + C.t ∉ C.Λ := h.1
    have hb : b*z + C.t ∉ C.Λ := h.2
    unfold f g
    rw [add_mul, sub_mul, C.theta_add_mul_theta_sub ha,
      C.sigma_sq_eq_translatedX_mul_theta_sq hb]
    ring
  have eq : taylorAtZero f = taylorAtZero g := by
    ext n
    simp [taylorAtZero, agree.iteratedDeriv_of_isOpen hw n hz]
  have ha : AnalyticAt ℂ (fun z => C.translatedX (a*z)) 0 :=
    (show AnalyticAt ℂ C.translatedX (a*0) by simpa using C.analyticAt_translatedX_zero).comp
      (by fun_prop : AnalyticAt ℂ (fun z => a*z) 0)
  have hb : AnalyticAt ℂ (fun z => C.translatedX (b*z)) 0 :=
    (show AnalyticAt ℂ C.translatedX (b*0) by simpa using C.analyticAt_translatedX_zero).comp
      (by fun_prop : AnalyticAt ℂ (fun z => b*z) 0)
  unfold Law
  rw [← add_smul, ← sub_smul]
  simp (disch := first | assumption | fun_prop) only [f, g, taylorAtZero_add,
    taylorAtZero_mul, taylorAtZero_pow, taylorAtZero_comp_mul,
    PowerSeries.rescale_eq_subst] at eq
  exact eq

theorem complex :
    Law (taylorAtZero C.θ) (taylorAtZero C.translatedX) (X (0 : Fin 2)) (X 1) := by
  unfold Law
  apply SeriesLines.ext
  intro x
  have hl := SeriesLines.has_line x
  have ha : constantCoeff (X (0 : Fin 2) + X 1 : MvPowerSeries (Fin 2) ℂ) = 0 := by simp
  have hs : constantCoeff (X (0 : Fin 2) - X 1 : MvPowerSeries (Fin 2) ℂ) = 0 := by simp
  simp only [subst_add hl, subst_mul hl, subst_pow hl, sub_eval ha hl, sub_eval hs hl,
    sub_eval (constantCoeff_X _) hl, subst_sub hl, subst_X hl]
  simpa only [Law, PowerSeries.smul_eq_C_mul, SeriesLines.line] using on_line C (x 0) (x 1)

theorem formal {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (u v : MvPowerSeries σ ℂ_[p]) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) :
    Law (taylorVia ιₚ C.θ) (taylorVia ιₚ C.translatedX) u v := by
  have hb : HasSubst (![u,v] : Fin 2 → MvPowerSeries σ ℂ_[p]) :=
    hasSubst_of_constantCoeff_zero (by intro i; fin_cases i <;> simp [hu,hv])
  have e := (complex C).map (constantCoeff_X _) (constantCoeff_X _) (ιₚ : ℂ →+* ℂ_[p])
  simp only [map_X] at e
  simpa only [subst_X hb, Matrix.cons_val_zero, Matrix.cons_val_one] using
    e.subst (constantCoeff_X _) (constantCoeff_X _) hb
end ThetaAddition

#print axioms ThetaAddition.formal
