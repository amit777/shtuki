module

public import SeriesImage
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Tactic.Ring

/-! Truncated integral coefficients and lifting through a parameter ring. -/
@[expose] public section
noncomputable section
namespace BoxSpan

open SeriesImage ExactJets MvPowerSeries Finset
set_option autoImplicit false

variable {K : Type} [Field K] {d : ℕ} {S : Subring K} {ν : Orders d}
  {F G : PS d K}

def Bound (S : Subring K) (ν : Orders d) (F : PS d K) : Prop :=
  ∀ e, e ≤ idx ν → coeff e F ∈ S

theorem Bound.one : Bound S ν 1 := by
  intro e _
  rw [coeff_one]
  split <;> simp

theorem Bound.zero : Bound S ν 0 := by
  intro e _
  simp

theorem Bound.add (hf : Bound S ν F) (hg : Bound S ν G) : Bound S ν (F+G) := by
  intro e he
  rw [map_add]
  exact S.add_mem (hf e he) (hg e he)

theorem Bound.sub (hf : Bound S ν F) (hg : Bound S ν G) : Bound S ν (F-G) := by
  intro e he
  rw [map_sub]
  exact S.sub_mem (hf e he) (hg e he)

theorem Bound.mul (hf : Bound S ν F) (hg : Bound S ν G) : Bound S ν (F*G) := by
  intro e he
  rw [coeff_mul]
  apply S.sum_mem
  intro ab hab
  have h := (mem_antidiagonal.mp hab).le.trans he
  exact S.mul_mem (hf _ (le_trans le_self_add h)) (hg _ (le_trans le_add_self h))

theorem Bound.pow (hf : Bound S ν F) (k : ℕ) : Bound S ν (F ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact .one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem Bound.prod {ι : Type} {f : ι → PS d K} (s : Finset ι)
    (h : ∀ i, Bound S ν (f i)) : Bound S ν (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact .one
  | insert i s hi ih => rw [prod_insert hi]; exact (h i).mul ih

theorem Bound.represent (hf : Bound S ν F) :
    ∃ H : PS d S, Matches ν F (MvPowerSeries.map S.subtype H) := by
  classical
  let H : PS d S := fun e => if h : e ≤ idx ν then ⟨coeff e F, hf e h⟩ else 0
  refine ⟨H, fun e he => ?_⟩
  rw [coeff_map]
  change _ = S.subtype (if h : e ≤ idx ν then ⟨coeff e F, hf e h⟩ else 0)
  rw [dite_eq_left he]
  rfl

theorem Bound.subst {ι : Type} {b : ι → PS d K} (hb : HasSubst b)
    (h : ∀ i, Bound S ν (b i)) (A : MvPowerSeries ι S) :
    Bound S ν (MvPowerSeries.subst b (MvPowerSeries.map S.subtype A)) := by
  intro e he
  rw [coeff_subst hb, finsum_eq_sum _ (coeff_subst_finite hb _ _)]
  apply S.sum_mem
  intro a _
  rw [coeff_map, smul_eq_mul]
  exact S.mul_mem (coeff a A).property
    (Bound.prod a.support (f := fun i => b i ^ a i) (fun i => (h i).pow _) e he)

/-- A monomial up through its own total degree. -/
def Starts (a : Multi d) (F : PS d K) : Prop :=
  ∀ e : Multi d, e.degree ≤ a.degree → coeff e F = if e = a then 1 else 0

theorem Starts.unit (hf : constantCoeff F = 1) : Starts 0 F := by
  intro e he
  have h : e = 0 := (Finsupp.degree_eq_zero_iff e).mp (by simpa using he)
  rw [h, ite_eq_left rfl, coeff_zero_eq_constantCoeff, hf]

theorem Starts.one : Starts (0 : Multi d) (1 : PS d K) := .unit (map_one _)

theorem Starts.mul {a b : Multi d} (hf : Starts a F) (hg : Starts b G) :
    Starts (a+b) (F*G) := by
  intro e he
  rw [← coeff_monomial e (a+b), ← one_mul (1 : K), ← monomial_mul_monomial,
    coeff_mul, coeff_mul]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hij
  have h : i+j = e := mem_antidiagonal.mp hij
  rw [← h, map_add, map_add] at he
  change coeff i F * coeff j G = coeff i _ * coeff j _
  rw [coeff_monomial, coeff_monomial]
  rcases lt_trichotomy i.degree a.degree with hlt | heq | hgt
  · rw [hf i hlt.le, ite_eq_right (by rintro rfl; omega), zero_mul, zero_mul]
  · rw [hf i heq.le, hg j (by omega)]
  · have hj : j ≠ b := by rintro rfl; omega
    rw [hg j (by omega), ite_eq_right hj, mul_zero, mul_zero]

variable {A : Subring (PS d K)}

theorem monomials (hx : ∀ i, ∃ F ∈ A, Starts (Finsupp.single i 1) F)
    (a : Multi d) : ∃ F ∈ A, Starts a F := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨1, A.one_mem, .one⟩
  | add a b ha hb =>
    obtain ⟨F,hF,hf⟩ := ha
    obtain ⟨G,hG,hg⟩ := hb
    exact ⟨_, A.mul_mem hF hG, hf.mul hg⟩
  | single i n =>
    induction n with
    | zero => rw [Finsupp.single_zero]; exact ⟨1, A.one_mem, .one⟩
    | succ n ih =>
      obtain ⟨F,hF,hf⟩ := ih
      obtain ⟨G,hG,hg⟩ := hx i
      rw [Finsupp.single_add]
      exact ⟨_, A.mul_mem hF hG, hf.mul hg⟩


structure Spans (S : Subring K) (ν : Orders d) (A : Subring (PS d K)) : Prop where
  bound : ∀ H ∈ A, Bound S ν H
  constants : ∀ c ∈ S, C c ∈ A
  linear : ∀ i, ∃ H ∈ A, Starts (Finsupp.single i 1) H

/-- Integral multiples of a series with constant term one still cover the box.
Only the linear terms of the parameter generators are needed. -/
theorem Spans.lift (h : Spans S ν A) (hf : Bound S ν F) (h₀ : constantCoeff F = 1)
    (hg : Bound S ν G) : ∃ H ∈ A, Matches ν (F * H) G := by
  classical
  choose B hB hlead using monomials h.linear
  have stage (k : ℕ) : ∃ H ∈ A, ∀ e ≤ idx ν, e.degree < k → coeff e (F*H) = coeff e G := by
    induction k with
    | zero => exact ⟨0, A.zero_mem, fun _ _ he => (Nat.not_lt_zero _ he).elim⟩
    | succ k ih =>
      obtain ⟨H,hH,hh⟩ := ih
      let D := G - F*H
      have hd : Bound S ν D := hg.sub (hf.mul (h.bound H hH))
      let s := (Iic (idx ν)).filter fun a => a.degree = k
      let Z := ∑ a ∈ s, C (coeff a D) * B a
      have hz : Z ∈ A := A.sum_mem fun a ha =>
        A.mul_mem (h.constants _ (hd a (mem_Iic.mp (mem_filter.mp ha).1))) (hB a)
      refine ⟨H+Z, A.add_mem hH hz, fun e he hk => ?_⟩
      have hform : coeff e (F*Z) = ∑ a ∈ s, if e = a then coeff a D else 0 := by
        rw [show F*Z = ∑ a ∈ s, F*(C (coeff a D)*B a) from Finset.mul_sum .., map_sum]
        apply sum_congr rfl
        intro a ha
        have hstart : Starts a (F*B a) := by simpa using (Starts.unit h₀).mul (hlead a)
        have hak : a.degree = k := (mem_filter.mp ha).2
        rw [mul_left_comm, coeff_C_mul, hstart e (by omega), mul_ite, mul_one, mul_zero]
      rw [mul_add, map_add, hform, sum_ite_eq]
      by_cases h : e.degree = k
      · rw [ite_eq_left (mem_filter.mpr ⟨mem_Iic.mpr he,h⟩)]
        unfold D
        rw [map_sub, add_sub_cancel]
      · rw [ite_eq_right (by simp [s,h]), add_zero, hh e he (by omega)]
  obtain ⟨H,hH,hh⟩ := stage ((idx ν).degree+1)
  exact ⟨H, hH, fun e he => hh e he (Nat.lt_succ_of_le (Finsupp.degree_mono he))⟩

/-- Transfer from the exponential to a theta product, using any integral
constant-one correction on the finite box. -/
theorem image [CharZero K] [IsLocalRing S] {p : ℕ} [CharP (IsLocalRing.ResidueField S) p]
    (hp : p.Prime) (hν : ∀ i, ν i < p*p) (P : Equiv.Perm (Fin d)) (a : Sˣ)
    (h : Spans S ν A) (hf : Bound S ν F) (h₀ : constantCoeff F = 1)
    (he : G = couplingExp p P (S.subtype a.val / p) * F) (t : K) :
    (∃ H ∈ A, derivative ν (G*H) = t) ↔
    ∃ r : S, t = (p : K) ^ score p P ν * S.subtype r := by
  rw [← SeriesImage.image S hp hν P a t, he]
  let E := couplingExp p P (S.subtype a.val / p)
  have hee : Matches ν E E := fun _ _ => rfl
  constructor
  · rintro ⟨H,hH,rfl⟩
    obtain ⟨B,hb⟩ := (hf.mul (h.bound _ hH)).represent
    exact ⟨B, by rw [mul_assoc, derivative, derivative, (hee.mul hb) _ le_rfl]⟩
  · rintro ⟨B,rfl⟩
    have hb : Bound S ν (MvPowerSeries.map S.subtype B) := by
      intro e _
      rw [coeff_map]
      exact (coeff e B).property
    obtain ⟨H,hH,hh⟩ := h.lift hf h₀ hb
    exact ⟨H, hH, by rw [mul_assoc, derivative, derivative, (hee.mul hh) _ le_rfl]⟩

end BoxSpan

#print axioms BoxSpan.image
