module

public import FrobForm
import Mathlib.Tactic.Ring

/-! The polynomial frame congruence modulo the ideal (p), not just its residue field. -/
@[expose] public section
noncomputable section
namespace Frame

open New BoxSpan FrobErrors FrobForm SeriesImage ExactJets Finset MvPowerSeries
set_option autoImplicit false

variable {A I : Type} [CommRing A] [Fintype I] {n p : ℕ}
  {P : Equiv.Perm (Fin n)} {x : I → Fin n → A} {m : I → ℕ} {U : A}

def gamma (p : ℕ) (P : Equiv.Perm (Fin n)) : PS n A := ∑ i, X i ^ p * X (P i)

def Condition (p : ℕ) (P : Equiv.Perm (Fin n)) (x : I → Fin n → A)
    (m : I → ℕ) (U : A) : Prop :=
  C (p : A) ∣ (∑ r, (m r : PS n A) * linearSeries (x r) ^ (p+1)) - C U * gamma p P

def raw (p : ℕ) (v : Fin n → A) : PS n A :=
  (∑ i, (v i • X i) ^ p) * linearSeries v

def error (p : ℕ) (P : Equiv.Perm (Fin n)) (x : I → Fin n → A)
    (m : I → ℕ) (U : A) : PS n A :=
  (∑ r, (m r : PS n A) * raw p (x r)) - C U * gamma p P

def entry (p : ℕ) (P : Equiv.Perm (Fin n)) (x : I → Fin n → A)
    (m : I → ℕ) (U : A) (i j : Fin n) : A :=
  (∑ r, (m r : A) * x r i ^ p * x r j) - if P i = j then U else 0

theorem reduce_iff (hp : p.Prime) :
    Condition p P x m U ↔ C (p : A) ∣ error p P x m U := by
  have hd : C (p : A) ∣ ∑ r, (m r : PS n A) *
      (linearSeries (x r) ^ (p+1) - raw p (x r)) := by
    apply dvd_sum
    intro r _
    obtain ⟨B,hB⟩ := sum_defect hp (fun i => (x r i • X i : PS n A)) univ
    change linearSeries (x r) ^ p - _ = _ at hB
    rw [pow_succ,raw,← sub_mul,hB,map_natCast]
    exact (dvd_mul_right _ _).mul_right _ |>.mul_left _
  simp only [mul_sub, sum_sub_distrib] at hd
  unfold Condition error
  constructor
  · intro h
    have := dvd_sub h hd
    rwa [sub_sub_sub_cancel_left] at this
  · intro h
    have := dvd_add hd h
    rwa [sub_add_sub_cancel] at this

def pair (p : ℕ) (i j : Fin n) : Multi n :=
  Finsupp.single i p + Finsupp.single j 1

theorem pair_inj (hp : 1 < p) (i j k l : Fin n) :
    pair p i j = pair p k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    have hik : i = k := by
      by_contra hne
      have he := DFunLike.congr_fun h i
      simp [pair,Finsupp.single_apply,Ne.symm hne] at he
      split_ifs at he <;> omega
    subst k
    have hsingle := add_left_cancel (a := Finsupp.single i p) h
    exact ⟨rfl, (Finsupp.single_left_injective one_ne_zero) hsingle⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem term_eq (p : ℕ) (i j : Fin n) (a : A) :
    C a * (X i ^ p * X j) = monomial (pair p i j) a := by
  rw [X_pow_eq, X_def, monomial_mul_monomial, ← monomial_zero_eq_C_apply,
    monomial_mul_monomial, zero_add, one_mul, mul_one]
  rfl

theorem expand (p : ℕ) (P : Equiv.Perm (Fin n)) (x : I → Fin n → A) (m : I → ℕ) (U : A) :
    error p P x m U =
      ∑ i, ∑ j, C (entry p P x m U i j) * (X i ^ p * X j) := by
  have h₁ (r : I) : (m r : PS n A) * raw p (x r) =
      ∑ i, ∑ j, C ((m r : A) * x r i ^ p * x r j) * (X i ^ p * X j) := by
    simp only [raw,linearSeries,smul_eq_C_mul,sum_mul,mul_sum,map_mul,map_natCast,map_pow,mul_pow]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h₂ : C U * gamma p P =
      ∑ i, ∑ j, C (if P i = j then U else 0) * (X i ^ p * X j) := by
    rw [gamma, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (P i) (mem_univ _)]
    · simp
    · intro j _ hj; simp [hj.symm]
  simp only [error,h₁,h₂,entry,map_sub,map_sum,sub_mul,sum_mul,sum_sub_distrib]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

theorem coeff_error (hp : 1 < p) (P : Equiv.Perm (Fin n)) (x : I → Fin n → A)
    (m : I → ℕ) (U : A) (i j : Fin n) :
    coeff (pair p i j) (error p P x m U) = entry p P x m U i j := by
  simp only [expand,term_eq,map_sum,coeff_monomial,pair_inj hp]
  simp [ite_and]

theorem entry_dvd (hp : p.Prime) (h : Condition p P x m U) (i j : Fin n) :
    (p : A) ∣ entry p P x m U i j := by
  obtain ⟨F,hF⟩ := (reduce_iff hp).mp h
  rw [← coeff_error hp.one_lt,hF,coeff_C_mul]
  exact dvd_mul_right _ _


variable {K : Type} [Field K] [CharZero K] {S : Subring K}
  [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p] {ν : Orders n}
  {v : I → Fin n → S} {u : S} {a : K}

omit [CharZero K] [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p] in
theorem map_error : MvPowerSeries.map S.subtype (error p P v m u) =
      (∑ r, (m r : PS n K) * Q p (v r)) - C u.val * gamma p P := by
    simp only [error,raw,map_sub,map_sum,map_mul,map_natCast,L_map,Q,map_C,gamma,
      map_X,map_pow,Subring.subtype_apply,B,vec,smul_eq_C_mul]

theorem safe (hp : p.Prime) (hν : ∀ i, ν i < p*p) (ha : a ∈ S)
    (h : Condition p P v m u) :
    Safe S ν (C (a / (p : K)) * ((∑ r, (m r : PS n K) * Q p (v r)) -
      C u.val * gamma p P)) := by
  rw [← map_error,expand]
  simp only [map_sum,map_mul,map_C,map_pow,map_X,mul_sum]
  apply Safe.sum
  intro i
  apply Safe.sum
  intro j
  obtain ⟨b,hb⟩ := entry_dvd hp h i j
  rw [hb,map_mul,map_natCast,map_mul, ← mul_assoc, ← mul_assoc _ (C (p : K)), clear hp]
  rw [show C a * C (S.subtype b) * (X i ^ p * X j) =
      X i ^ p * (C a * C b.val * X j) by rw [Subring.subtype_apply]; ring]
  exact Safe.axis hp hν i (((scalar ha).mul (scalar b.property)).mul (var j))

end Frame
#print axioms Frame.safe
