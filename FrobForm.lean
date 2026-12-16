module

public import FrobErrors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The Frobenius lift on a linear form, including its error under addition. -/
@[expose] public section
noncomputable section
namespace FrobForm

open New BoxSpan FrobErrors SeriesImage ExactJets Finset MvPowerSeries
set_option autoImplicit false

variable {K : Type} [Field K] {n p : ℕ} {S : Subring K} {ν : Orders n}

def vec (x : Fin n → S) (i : Fin n) : K := (x i).val

def L (x : Fin n → S) : PS n K := linearSeries (vec x)

def B (p : ℕ) (x : Fin n → S) : PS n K := ∑ i, (vec x i • X i) ^ p

def Q (p : ℕ) (x : Fin n → S) : PS n K := B p x * L x

def R (p : ℕ) (a : K) (x : Fin n → S) : PS n K := C (a/p) * Q p x

@[simp] theorem L_zero (x : Fin n → S) : constantCoeff (L x) = 0 :=
  constantCoeff_linearSeries _

@[simp] theorem Q_zero (p : ℕ) (x : Fin n → S) : constantCoeff (Q p x) = 0 := by
  simp [Q]

@[simp] theorem R_zero (p : ℕ) (a : K) (x : Fin n → S) : constantCoeff (R p a x) = 0 := by
  simp [R]

theorem L_map (x : Fin n → S) :
    MvPowerSeries.map S.subtype (linearSeries x) = L x := by
  simp [linearSeries, L, vec, smul_eq_C_mul, map_sum]

theorem L_bound (x : Fin n → S) : Bound S ν (L x) := by
  rw [← L_map]; exact mapped _

theorem L_add (x y : Fin n → S) : L (x+y) = L x + L y := by
  simp [L, linearSeries, vec, add_smul, sum_add_distrib]

theorem L_neg (x : Fin n → S) : L (-x) = -L x := by
  simp [L, linearSeries, vec, neg_smul]

theorem B_neg (hp : Odd p) (x : Fin n → S) : B p (-x) = -B p x := by
  simp [B, vec, neg_smul, hp.neg_pow]

theorem B_map (p : ℕ) (x : Fin n → S) :
    MvPowerSeries.map S.subtype (∑ i, (x i • X i : PS n S)^p) = B p x := by
  simp [B,vec,smul_eq_C_mul,map_sum]

variable [CharZero K]

theorem clear (hp : p.Prime) (a : K) :
    (C (a / (p : K)) : PS n K) * C (p : K) = C a := by
  rw [← map_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]

theorem low_bound (hp : p.Prime) {a : K} (ha : a ∈ S) (x : Fin n → S) :
    Bound S ν (C (a / (p : K)) * (L x ^ p - B p x) * L x) := by
  obtain ⟨A,hA⟩ := sum_defect hp (fun i => (x i • X i : PS n S)) univ
  change linearSeries x ^ p - _ = _ at hA
  have he := congrArg (MvPowerSeries.map S.subtype) hA
  rw [map_sub, map_pow, L_map, B_map, map_mul, map_natCast,
    ← map_natCast (C : K →+* PS n K)] at he
  rw [he, ← mul_assoc, clear hp]
  exact ((scalar ha).mul (mapped _)).mul (L_bound _)

omit [CharZero K] in
theorem low_order (p : ℕ) (a : K) (x : Fin n → S) :
    (p : ℕ∞) ≤ (C (a / (p : K)) * (L x ^ p - B p x) * L x).order := by
  have h : (p : ℕ∞) ≤ (L x ^ p - B p x).order := by
    apply nat_le_order
    intro e he
    have hl : (e.degree : ℕ∞) < p := by exact_mod_cast he
    rw [map_sub, coeff_of_lt_order (hl.trans_le
      (le_order_pow_of_constantCoeff_eq_zero p (L_zero x))), B, map_sum, sum_eq_zero, sub_zero]
    intro i _
    exact coeff_of_lt_order (hl.trans_le (le_order_pow_of_constantCoeff_eq_zero p (by simp)))
  exact ((h.trans le_add_self).trans le_order_mul).trans (le_self_add.trans le_order_mul)

variable [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p]

theorem low_safe (hp : p.Prime) (hν : (idx ν).degree < p*p)
    {a : K} (ha : a ∈ S) (x : Fin n → S) :
    Safe S ν (C (a / (p : K)) * (L x ^ p - B p x) * L x) :=
  Safe.degree hp hν (low_bound hp ha x) (by simp) (low_order p a x)

theorem sum_safe (hp : p.Prime) (hν : ∀ i, ν i < p*p)
    {a : K} (ha : a ∈ S) (x y : Fin n → S) :
    Safe S ν (C (a / (p : K)) * (B p (x+y) - B p x - B p y) * L (x+y)) := by
  have h (i : Fin n) : ∃ r : S, (vec (x+y) i)^p - vec x i ^ p - vec y i ^ p =
      (p : K) * r.val := by
    obtain ⟨s,hs⟩ := exists_add_pow_prime_eq hp (x i) (y i)
    refine ⟨x i * y i * s, ?_⟩
    have he : (x i+y i)^p - x i ^ p - y i ^ p = (p : S)*(x i*y i*s) := by rw [hs]; ring
    simpa [vec] using congrArg S.subtype he
  choose r hr using h
  have he : C (a / (p : K)) * (B p (x+y) - B p x - B p y) * L (x+y) =
      ∑ i, X i ^ p * (C a * C (r i).val * L (x+y)) := by
    simp only [B, ← sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [smul_eq_C_mul, mul_pow, ← sub_mul, ← map_pow, ← map_sub, hr, map_mul]
    rw [← mul_assoc, ← mul_assoc, clear hp]
    ring
  rw [he]
  exact Safe.sum _ _ fun i => Safe.axis hp hν i
    (((scalar ha).mul (scalar (r i).property)).mul (L_bound _))

theorem split_safe (hp : p.Prime) (hodd : Odd p) (hν : ∀ i, ν i < p*p)
    {a : K} (ha : a ∈ S) (x y : Fin n → S) :
    Safe S ν (R p a (x+y) + R p a (x-y) - ((R p a x + R p a x) + (R p a y + R p a y))) := by
  have h := (sum_safe hp hν ha x y).add (sum_safe hp hν ha x (-y))
  convert h using 1
  simp only [R, Q, sub_eq_add_neg, L_add, L_neg, B_neg hodd]
  ring

end FrobForm
#print axioms FrobForm.split_safe
