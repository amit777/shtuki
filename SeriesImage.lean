module

public import ExactJets
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Ring.GrindInstances
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp

/-!
Ordinary derivatives of an exponential of a permutation coupling.
The proof starts with a product of substituted Mathlib exponentials, then
derives the finite convolution and all its unit weights.
-/
@[expose] public section
noncomputable section
namespace SeriesImage
open ExactJets MvPowerSeries Finset
set_option autoImplicit false

variable {K : Type} [Field K] [CharZero K] {d p : ℕ}
abbrev Multi (d : ℕ) := Fin d →₀ ℕ
abbrev PS (d : ℕ) (K : Type) := MvPowerSeries (Fin d) K

def idx (ν : Orders d) : Multi d := Finsupp.equivFunOnFinite.symm ν

@[simp] theorem idx_apply (ν : Orders d) (i : Fin d) : idx ν i = ν i := rfl

def edge (p : ℕ) (P : Equiv.Perm (Fin d)) (i : Fin d) : Multi d :=
  Finsupp.single i p + Finsupp.single (P i) 1

def couplingExp (p : ℕ) (P : Equiv.Perm (Fin d)) (c : K) : PS d K :=
  ∏ i, PowerSeries.subst (monomial (edge p P i) c) (PowerSeries.exp K)

def derivative (ν : Orders d) (F : PS d K) : K :=
  (∏ i, ((ν i).factorial : K)) * coeff (idx ν) F

variable {P : Equiv.Perm (Fin d)} {ν : Orders d}

theorem mass_eq (n : Orders d) : mass n = ∑ i, n i := by
  have h : (List.finRange d).toFinset = univ := by ext; simp
  rw [mass, ← List.sum_toFinset _ (List.nodup_finRange d), h]

theorem edge_source (p : ℕ) (P : Equiv.Perm (Fin d)) (i : Fin d) : p ≤ edge p P i i := by
  simp [edge]

theorem edge_sum (p : ℕ) (P : Equiv.Perm (Fin d)) (n : Orders d) :
    ∑ i, n i • edge p P i = idx (used p P.symm n) := by
  ext j
  simp only [idx_apply, used, Finsupp.finsetSum_apply, Finsupp.smul_apply, edge,
    Finsupp.add_apply, Finsupp.single_apply, smul_eq_mul, mul_add, mul_ite,
    mul_one, mul_zero, sum_add_distrib, ← P.eq_symm_apply]
  simp [mul_comm]

def Matches (ν : Orders d) (F G : PS d K) : Prop :=
  ∀ e, e ≤ idx ν → coeff e F = coeff e G

variable {A B F G : PS d K}

omit [CharZero K] in
theorem Matches.mul (ha : Matches ν A B) (hf : Matches ν F G) :
    Matches ν (A*F) (B*G) := by
  intro e he
  rw [coeff_mul, coeff_mul]
  refine sum_congr rfl fun ab hab => ?_
  have h := (mem_antidiagonal.mp hab).le.trans he
  rw [ha _ (le_trans le_self_add h), hf _ (le_trans le_add_self h)]

omit [CharZero K] in
theorem Matches.prod {ι : Type} (s : Finset ι) (f g : ι → PS d K)
    (h : ∀ i, Matches ν (f i) (g i)) :
    Matches ν (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matches]
  | insert i s hi ih => rw [prod_insert hi, prod_insert hi]; exact (h i).mul ih

def term (p : ℕ) (P : Equiv.Perm (Fin d)) (c : K) (i : Fin d) (n : ℕ) : PS d K :=
  monomial (n • edge p P i) (c ^ n / (n.factorial : K))

/-- Terms with n ≥ p cannot reach a coefficient in the box. -/
theorem exp_matches (hp : 0 < p) (hν : ∀ i, ν i < p*p) (c : K) (i : Fin d) :
    Matches ν (PowerSeries.subst (monomial (edge p P i) c) (PowerSeries.exp K))
      (∑ k ∈ range p, term p P c i k) := by
  have hn : edge p P i ≠ 0 := by
    intro eq
    have he := edge_source p P i
    rw [eq, Finsupp.zero_apply] at he
    omega
  have hs : PowerSeries.HasSubst (monomial (edge p P i) c) :=
    .of_constantCoeff_zero (by rw [← coeff_zero_eq_constantCoeff, coeff_monomial,
      ite_eq_right (Ne.symm hn)])
  intro e he
  rw [PowerSeries.coeff_subst hs, finsum_eq_sum_of_support_subset _ (s := range p), map_sum]
  · refine sum_congr rfl fun k _ => ?_
    simp only [term, monomial_pow, PowerSeries.coeff_exp, coeff_monomial,
      smul_eq_mul, map_div₀, map_one, map_natCast, mul_ite, mul_zero]
    simp [div_eq_mul_inv, mul_comm]
  · intro k hk
    change _ ≠ 0 at hk
    apply mem_range.mpr
    by_contra! hpk
    have hne : e ≠ k • edge p P i := by
      intro eq
      have h := he i
      rw [eq, Finsupp.smul_apply, smul_eq_mul, idx_apply] at h
      exact (hν i).not_ge ((Nat.mul_le_mul hpk (edge_source p P i)).trans h)
    simp [monomial_pow, coeff_monomial, hne] at hk

omit [CharZero K] in
theorem prod_term (p : ℕ) (P : Equiv.Perm (Fin d)) (c : K) (n : Orders d) :
    ∏ i, term p P c i (n i) = monomial (idx (used p P.symm n))
      (c ^ mass n / ∏ i, ((n i).factorial : K)) := by
  have aux (s : Finset (Fin d)) :
      ∏ i ∈ s, term p P c i (n i) =
      monomial (∑ i ∈ s, n i • edge p P i)
        (∏ i ∈ s, c ^ n i / ((n i).factorial : K)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi, ih, sum_insert hi, prod_insert hi, term, monomial_mul_monomial]
  rw [aux, edge_sum, prod_div_distrib, Finset.prod_pow_eq_pow_sum, mass_eq]


open scoped Classical in
def feasible (p : ℕ) (P : Equiv.Perm (Fin d)) (ν : Orders d) : Finset (Orders d) :=
  (Fintype.piFinset fun _ => range p).filter (Fits p P.symm ν)

theorem feasible_iff (hp : 0 < p) (hν : ∀ i, ν i < p*p) (n : Orders d) :
    n ∈ feasible p P ν ↔ Fits p P.symm ν n := by
  simp only [feasible, mem_filter, Fintype.mem_piFinset, mem_range]
  exact ⟨And.right, fun h => ⟨h.small hp hν, h⟩⟩

theorem expansion (hp : 0 < p) (hν : ∀ i, ν i < p*p) (P : Equiv.Perm (Fin d))
    (c : K) (H : PS d K) :
    coeff (idx ν) (couplingExp p P c * H) =
      ∑ n ∈ feasible p P ν, (c ^ mass n / ∏ i, ((n i).factorial : K)) *
        coeff (idx (slack p P.symm ν n)) H := by
  classical
  have trunc := Matches.prod univ _ _ (exp_matches (P := P) hp hν c)
  have hmatch := trunc.mul (show Matches ν H H from fun _ _ => rfl)
  unfold couplingExp
  rw [hmatch _ le_rfl, Finset.prod_univ_sum, Finset.sum_mul, map_sum, feasible,
    Finset.sum_filter]
  refine sum_congr rfl fun n _ => ?_
  have hiff : idx (used p P.symm n) ≤ idx ν ↔ Fits p P.symm ν n := Iff.rfl
  have hslack : idx ν - idx (used p P.symm n) = idx (slack p P.symm ν n) := by ext; rfl
  rw [prod_term, coeff_monomial_mul, hslack]
  simp only [hiff]

theorem order_factorial (hp : p.Prime) {n : ℕ} (hn : n < p*p) :
    n.factorial.factorization p = n/p := by
  by_cases h : n = 0
  · simp [h]
  have hlog : Nat.log p n < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt h).mpr (by rwa [pow_two])
  rw [Nat.factorization_factorial hp hlog, show Ico 1 2 = {1} by decide]
  simp

variable (S : Subring K) [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p]

omit [CharZero K] in
theorem factorial_scalar (hp : p.Prime) {n : ℕ} (hn : n < p*p) :
    ∃ v : Sˣ, (n.factorial : K) = (p : K) ^ (n/p) * S.subtype v.val := by
  let m := n.factorial / p ^ (n.factorial.factorization p)
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp (Nat.factorial_ne_zero _)
  have hunit : IsUnit (m : S) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact fun e => hm ((CharP.cast_eq_zero_iff _ p _).mp e)
  refine ⟨hunit.unit, ?_⟩
  rw [hunit.unit_spec, map_natCast, ← order_factorial hp hn, ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.ordProj_mul_ordCompl_eq_self]

omit [CharZero K] in
theorem factorial_product (hp : p.Prime) (hν : ∀ i, ν i < p*p) :
    ∃ v : Sˣ, (∏ i, ((ν i).factorial : K)) =
      (p : K) ^ (base p ν) * S.subtype v.val := by
  choose v hv using fun i => factorial_scalar S hp (hν i)
  refine ⟨∏ i, v i, ?_⟩
  simp only [hv, prod_mul_distrib, prod_pow_eq_pow_sum, base, mass_eq]
  congr 1
  exact (map_prod (S.subtype.toMonoidHom.comp (Units.coeHom S)) v univ).symm

theorem weights (hp : p.Prime) (hν : ∀ i, ν i < p*p) (n : Orders d)
    (hn : Fits p P.symm ν n) (a : Sˣ) :
    ∃ u : Sˣ, (∏ i, ((ν i).factorial : K)) *
      ((S.subtype a.val / (p : K)) ^ mass n / ∏ i, ((n i).factorial : K)) =
      (p : K) ^ (base p ν - mass n) * S.subtype u.val := by
  obtain ⟨v, hv⟩ := factorial_product S hp hν
  obtain ⟨w, hw⟩ := factorial_product S hp
    (fun i => (hn.small hp.pos hν i).trans (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos))
  have hz : base p n = 0 := by
    rw [base, mass_eq]
    exact sum_eq_zero fun i _ => Nat.div_eq_of_lt (hn.small hp.pos hν i)
  rw [hz, pow_zero, one_mul] at hw
  refine ⟨v * a ^ mass n * w⁻¹, ?_⟩
  have hpow : (p : K) ^ base p ν = (p : K) ^ (base p ν - mass n) * (p : K) ^ mass n := by
    rw [← pow_add, Nat.sub_add_cancel (hn.mass_le hp.pos)]
  have hpn : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hwinv : S.subtype (↑w⁻¹ : S) = (S.subtype w.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul, map_one]
  rw [hv, hw, hpow, div_pow, div_eq_mul_inv, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    map_mul, map_mul, map_pow, hwinv]
  have hwn : S.subtype w.val ≠ 0 := (w.isUnit.map S.subtype).ne_zero
  field_simp


/-- Maximum over the actual feasible vectors. -/
def score (p : ℕ) (P : Equiv.Perm (Fin d)) (ν : Orders d) :=
  base p ν - optimum (feasible p P ν).toList

/-- The entire derivative ideal of the normalized series with arbitrary integral
multipliers. Both divisibility and attainment follow without assuming a formula
for the derivative, an enumeration of its terms, or unit weights. -/
theorem image (hp : p.Prime) (hν : ∀ i, ν i < p*p) (P : Equiv.Perm (Fin d))
    (a : Sˣ) (t : K) :
    (∃ H : PS d S, derivative ν (couplingExp p P (S.subtype a.val / p) *
      MvPowerSeries.map S.subtype H) = t) ↔
    ∃ r : S, t = (p : K) ^ score p P ν * S.subtype r := by
  classical
  let ns := (feasible p P ν).toList
  have hnd : ns.Nodup := nodup_toList _
  have hen : ∀ n, n ∈ ns ↔ Fits p P.symm ν n := fun n =>
    mem_toList.trans (feasible_iff hp.pos hν n)
  have hex (n : Orders d) : ∃ u : Sˣ, Fits p P.symm ν n →
      (∏ i, ((ν i).factorial : K)) *
        ((S.subtype a.val / (p : K)) ^ mass n / ∏ i, ((n i).factorial : K)) =
        (p : K) ^ (base p ν - mass n) * S.subtype u.val := by
    by_cases hn : Fits p P.symm ν n
    · obtain ⟨v, hv⟩ := weights S hp hν n hn a
      exact ⟨v, fun _ => hv⟩
    · exact ⟨1, fun h => (hn h).elim⟩
  choose u hu using hex
  let v : Orders d → S := fun n => (u n).val
  have hunit : ∀ n ∈ ns, ∃ w, v n * w = 1 := fun n _ => (u n).isUnit.exists_right_inv
  have link (H : PS d S) :
      derivative ν (couplingExp p P (S.subtype a.val / p) * MvPowerSeries.map S.subtype H) =
        S.subtype (jet p P.symm ν ns (p : S) v (fun l => coeff (idx l) H)) := by
    rw [derivative, expansion hp.pos hν, Finset.mul_sum, jet, ← List.sum_toFinset _ hnd,
      show ns.toFinset = feasible p P ν by simp [ns], map_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [← mul_assoc, hu n ((feasible_iff hp.pos hν _).mp hn), coeff_map, map_mul,
      map_mul, map_pow, map_natCast, mul_assoc]
  constructor
  · rintro ⟨H, rfl⟩
    rw [link]
    obtain ⟨r, hr⟩ := ExactJets.lower hen (p : S) v (fun l => coeff (idx l) H)
    exact ⟨r, by rw [hr, map_mul, map_pow, map_natCast]; rfl⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨B, hB⟩ := ExactJets.upper hp.pos hν hnd hen (p : S) v hunit r
    let H : PS d S := fun e => B (fun i => e i)
    have hH : (fun l => coeff (idx l) H) = B := by funext; rfl
    exact ⟨H, by rw [link, hH, hB, map_mul, map_pow, map_natCast]; rfl⟩

end SeriesImage

#print axioms SeriesImage.image
