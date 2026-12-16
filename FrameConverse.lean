module

public import Frame
public import BoxDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The first affected homogeneous degree detects the frame congruence. -/
@[expose] public section
noncomputable section
namespace Frame

open New BoxSpan BoxDescent FrobErrors FrobForm SeriesImage ExactJets Finset MvPowerSeries
set_option autoImplicit false

variable {K I : Type} [Field K] [CharZero K] [Fintype I] {n p : ℕ}
  {P : Equiv.Perm (Fin n)} {S : Subring K} {v : I → Fin n → S} {m : I → ℕ} {u : S}
  {F V : PS n K} {e : Multi n}

theorem first (he : e ≠ 0) (hF : constantCoeff F = 0) (ho : (e.degree : ℕ∞) ≤ F.order) :
    AtIndex S e (expSubst F) (coeff e F) := by
  have pos : 0 < e.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp he)
  have hc (a : Multi n) (ha : a ≤ e) :
      coeff a (expSubst F) = coeff a 1 + coeff a F := by
    have hs : PowerSeries.HasSubst F := .of_constantCoeff_zero hF
    rw [expSubst,PowerSeries.coeff_subst hs,
      finsum_eq_sum_of_support_subset _ (s := ({0,1} : Finset ℕ))]
    · simp [PowerSeries.coeff_exp]
    intro k hk
    change k ∈ ({0,1} : Finset ℕ)
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    have hlt : (a.degree : ℕ∞) < k • (e.degree : ℕ∞) := by
      have h₁ := Finsupp.degree_mono ha
      have h₂ := Nat.mul_lt_mul_of_pos_right (show 1 < k by omega) pos
      rw [nsmul_eq_mul,← Nat.cast_mul]
      exact_mod_cast (show a.degree < k * e.degree by omega)
    have hz := coeff_of_lt_order (d := a)
      (hlt.trans_le ((nsmul_le_nsmul_right ho k).trans (le_order_pow (f := F) k)))
    change _ ≠ 0 at hk
    simp [hz] at hk
  refine ⟨cc_exp hF, fun i hi => ?_, ?_⟩
  · have hlt : (i.degree : ℕ∞) < e.degree := by exact_mod_cast Finsupp.degree_strictMono hi
    rw [hc _ hi.le, coeff_of_lt_order (hlt.trans_le ho), add_zero,coeff_one]
    split <;> simp
  · rw [hc _ le_rfl,coeff_one,ite_eq_right he,zero_add,sub_self]
    exact S.zero_mem

def box (p n : ℕ) : Orders n := fun _ => p*p-1

theorem fits_pair (hp : 2 < p) (i j : Fin n) : pair p i j ≤ idx (box p n) := by
  intro k
  have h := Nat.mul_le_mul_right p hp
  simp only [idx_apply,box,pair,Finsupp.add_apply,Finsupp.single_apply]
  split_ifs <;> omega

def diff (p : ℕ) (P : Equiv.Perm (Fin n)) (v : I → Fin n → S)
    (m : I → ℕ) (u : S) (a : K) : PS n K :=
  C (a / (p : K)) * MvPowerSeries.map S.subtype (error p P v m u)

omit [CharZero K] in
theorem order_diff (a : K) : ((p+1 : ℕ) : ℕ∞) ≤ (diff p P v m u a).order := by
  apply nat_le_order
  intro e he
  rw [diff,coeff_C_mul,coeff_map,expand]
  have hne (i j : Fin n) : e ≠ pair p i j := by
    intro h
    rw [h,pair,map_add,Finsupp.degree_single,Finsupp.degree_single] at he
    omega
  simp only [term_eq,map_sum,coeff_monomial,ite_eq_right (hne _ _),sum_const_zero,
    map_zero,mul_zero]

omit [CharZero K] in
theorem zero_diff (a : K) : constantCoeff (diff p P v m u a) = 0 := by
  simp [diff,error,raw,linearSeries,gamma,map_sum]

theorem necessary (hp : p.Prime) (hp' : 2 < p) {a : Sˣ}
    (hV : Bound S (box p n) V) (hc : constantCoeff V = 1)
    (h : Bound S (box p n) (expSubst (diff p P v m u a.val.val) * V)) :
    Condition p P v m u := by
  apply (reduce_iff hp).mpr
  rw [expand]
  apply dvd_sum
  intro i _
  apply dvd_sum
  intro j _
  apply Dvd.dvd.mul_right
  apply map_dvd
  let e := pair p i j
  have hd : e.degree = p+1 := by simp [e,pair]
  have he : e ≠ 0 := by intro hz; rw [hz,map_zero] at hd; omega
  have hb := fits_pair hp' i j
  have hV' : AtIndex S e V 0 :=
    ⟨hc,fun b hbe => hV b (hbe.le.trans hb),by rw [sub_zero]; exact hV _ hb⟩
  let F := diff p P v m u a.val.val
  have ht : AtIndex S e (expSubst F) (coeff e F) :=
    first he (zero_diff _) (by rw [hd]; exact order_diff _)
  have hm := S.sub_mem (h e hb) (ht.mul hV' he).top
  rw [add_zero,sub_sub_cancel] at hm
  unfold F e diff at hm
  rw [coeff_C_mul, coeff_map, coeff_error hp.one_lt] at hm
  let b : S := ⟨_,hm⟩
  refine ⟨(↑a⁻¹ : S) * b, ?_⟩
  apply (show Function.Injective S.subtype from fun _ _ h => Subtype.ext h)
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ha : S.subtype (↑a⁻¹ : S) * S.subtype a.val = 1 := by
    rw [← map_mul,Units.inv_mul,map_one]
  rw [map_mul,map_natCast,map_mul]
  change _ = (p : K) * (S.subtype (↑a⁻¹ : S) * (S.subtype a.val / p * _))
  field_simp
  linear_combination -S.subtype (entry p P v m u i j) * ha

end Frame
#print axioms Frame.necessary
