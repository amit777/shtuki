module

public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.MvPolynomial.Funext

/-! Detection of a formal identity by its one-variable line restrictions. -/
@[expose] public section
noncomputable section
namespace SeriesLines
open MvPowerSeries Finset

variable {K σ : Type} [Field K] [Fintype σ]

def line (x : σ → K) (s : σ) : PowerSeries K :=
  PowerSeries.C (x s) * PowerSeries.X

theorem has_line (x : σ → K) : HasSubst (line x) :=
  hasSubst_of_constantCoeff_zero fun i => by
    change PowerSeries.constantCoeff _ = _
    simp [line]

private def part (f : MvPowerSeries σ K) (n : ℕ) :=
  ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := σ) n).toFinset,
    MvPolynomial.monomial e (coeff e f)

private theorem line_coeff (x : σ → K) (f : MvPowerSeries σ K) (n : ℕ) :
    PowerSeries.coeff n (subst (line x) f) = MvPolynomial.eval x (part f n) := by
  classical
  have hc (d : σ →₀ ℕ) : PowerSeries.coeff n (d.prod fun s k => line x s ^ k) =
      if d.degree = n then d.prod (fun s k => x s ^ k) else 0 := by
    rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ (fun s k => x s ^ k) (by simp)]
    simp only [line, mul_pow, prod_mul_distrib, ← map_pow, ← map_prod,
      prod_pow_eq_pow_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      Finsupp.degree_eq_sum, mul_ite, mul_one, mul_zero, eq_comm]
  unfold part
  rw [PowerSeries.coeff, coeff_subst (has_line x), map_sum]
  change (∑ᶠ d, coeff d f • (PowerSeries.coeff n (d.prod fun s k => line x s ^ k))) = _
  rw [finsum_eq_sum_of_support_subset _
    (s := (Finsupp.finite_of_degree_eq (σ := σ) n).toFinset)]
  · refine sum_congr rfl fun d hd => ?_
    have hd' : d.degree = n := by simpa using hd
    rw [hc, ite_eq_left hd', MvPolynomial.eval_monomial, smul_eq_mul]
  · intro d hd
    suffices h : d.degree = n by simpa using h
    by_contra he
    exact hd (by simp only [hc, ite_eq_right he, smul_zero])

theorem ext [Infinite K] {f g : MvPowerSeries σ K}
    (h : ∀ x : σ → K, subst (line x) f = subst (line x) g) : f = g := by
  classical
  apply MvPowerSeries.ext
  intro e
  have he : part f e.degree = part g e.degree := by
    apply MvPolynomial.funext
    intro x
    rw [← line_coeff, ← line_coeff, h x]
  have hpart (w : MvPowerSeries σ K) :
      (part w e.degree).coeff e = coeff e w := by
    simp [part, MvPolynomial.coeff_monomial]
  rw [← hpart f, he, hpart]
end SeriesLines
#print axioms SeriesLines.ext
