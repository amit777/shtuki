module

public import BoxSpan
public import Rescaling
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! A monomial of high total degree in the box cannot satisfy the parallelogram
law over an infinite residue field. This tests every number of variables at once. -/
@[expose] public section
noncomputable section
namespace QuadraticTest

open Finset SeriesImage
set_option autoImplicit false

variable {n p : ℕ} {K : Type} [Field K]

def value {K : Type} [CommRing K] (e : Multi n) (x : Fin n → K) : K := ∏ i, x i ^ e i

def Quad (e : Multi n) (K : Type) [Field K] : Prop :=
  ∀ x y : Fin n → K, value e (x+y) + value e (x-y) = 2 * value e x + 2 * value e y

variable {e : Multi n}

theorem vanishes (x : Fin n → K) (i : Fin n) (hi : i ∈ e.support) (hx : x i = 0) :
    value e x = 0 := by
  exact prod_eq_zero (mem_univ i) (by rw [hx, zero_pow (Finsupp.mem_support_iff.mp hi)])

theorem two_coords (hq : Quad e K) (ht : (2 : K) ≠ 0) : e.support.card ≤ 2 := by
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  let y : Fin n → K := fun l => if l = i then -1 else if l = j then 1 else 0
  have h₁ := vanishes (1 + y) i hi (by simp [y])
  have h₂ := vanishes (1 - y) j hj (by simp [y,hij.symm])
  have h₃ := vanishes y k hk (by simp [y,hik.symm,hjk.symm])
  have h₄ : value e (1 : Fin n → K) = 1 := by simp [value]
  have he := hq 1 y
  rw [h₁,h₂,h₃,h₄,mul_one,mul_zero,add_zero,add_zero] at he
  exact ht he.symm

theorem affine (hq : Quad e K) (ht : (2 : K) ≠ 0)
    {i j : Fin n} (hij : i ≠ j) (hi : i ∈ e.support) (hj : j ∈ e.support) (t : K) :
    (t+1) ^ e i = t ^ e i + 1 := by
  let u (a : K) (l : Fin n) := if l = i then a else (1 : K)
  let v (b : K) (l : Fin n) := if l = i then b else (0 : K)
  have eval (a : K) : value e (u a) = a ^ e i := by
    unfold value
    rw [prod_eq_single i]
    · simp [u]
    · intro l _ hl; simp [u,hl]
    · simp
  have pair (a b : K) : (a+b)^e i + (a-b)^e i = 2 * a^e i := by
    have h := hq (u a) (v b)
    have hv := vanishes (v b) j hj (by simp [v, hij.symm])
    have ep : u a + v b = u (a+b) := by ext l; by_cases h : l = i <;> simp [u,v,h]
    have em : u a - v b = u (a-b) := by ext l; by_cases h : l = i <;> simp [u,v,h]
    rwa [ep,em,hv,eval,eval,eval,mul_zero,add_zero] at h
  have dbl (a : K) : (a+a)^e i = 2 * a^e i := by
    simpa [zero_pow (Finsupp.mem_support_iff.mp hi)] using pair a a
  have r := pair (t+1) (t-1)
  rw [show t+1+(t-1) = t+t by ring, show t+1-(t-1) = (1:K)+1 by ring, dbl,dbl,one_pow,
    ← mul_add] at r
  exact mul_left_cancel₀ ht r.symm

theorem impossible [Fact p.Prime] [Infinite K] [CharP K p]
    (hp : 2 < p) (hn : ∀ i, e i < p*p) (hd : p*p ≤ e.degree) : ¬ Quad e K := by
  intro hq
  have ht : (2 : K) ≠ 0 := by
    simpa using (CharP.cast_ne_zero_of_ne_of_prime (R := K) (p := p) (q := 2)
      (by decide) (by omega))
  have hsum : ∑ i ∈ e.support, e i = e.degree := rfl
  have large : ∃ i, p < e i := by
    by_contra! h
    have hle := sum_le_card_nsmul e.support (fun i => e i) p (fun i _ => h i)
    rw [hsum, smul_eq_mul] at hle
    exact (Nat.mul_lt_mul_of_pos_right ((two_coords hq ht).trans_lt hp)
      (Fact.out : p.Prime).pos).not_ge (hd.trans hle)
  obtain ⟨i,hi⟩ := large
  have hmi : i ∈ e.support := Finsupp.mem_support_iff.mpr (by omega)
  have other : ∃ j ∈ e.support, i ≠ j := by
    by_contra! h
    rw [sum_eq_single_of_mem i hmi (fun j hj hji => (hji (h j hj).symm).elim)] at hsum
    exact (hn i).not_ge (hsum ▸ hd)
  obtain ⟨j,hj,hij⟩ := other
  obtain ⟨r,hr,hr',hunit⟩ := Rescaling.probe hi (hn i)
  have eq : (Polynomial.X + 1 : Polynomial K) ^ e i = Polynomial.X ^ e i + 1 := by
    apply Polynomial.funext
    intro t
    simpa using affine hq ht hij hmi hj t
  have h := congrArg (fun f : Polynomial K => f.coeff r) eq
  simp only [Polynomial.coeff_X_add_one_pow, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_one, ite_eq_right hr'.ne, ite_eq_right hr.ne', add_zero] at h
  exact hunit ((CharP.cast_eq_zero_iff _ p _).mp h)


/-- Test a possible denominator against all integral evaluations. -/
theorem test [Fact p.Prime] {S : Subring K} [IsLocalRing S]
    [Infinite (IsLocalRing.ResidueField S)] [CharP (IsLocalRing.ResidueField S) p]
    (hp : 2 < p) (hn : ∀ i, e i < p*p) (hd : p*p ≤ e.degree) (z : K)
    (h : ∀ x y : Fin n → S,
      (value e (fun i => (x i).val + (y i).val) + value e (fun i => (x i).val - (y i).val)
        - (2 * value e (fun i => (x i).val) + 2 * value e (fun i => (y i).val))) * z ∈ S) :
    z ∈ S := by
  by_contra hz
  have aux (a : S) (ha : a.val * z ∈ S) : IsLocalRing.residue S a = 0 := by
    by_contra hne
    have haunit : IsUnit a := by rwa [← IsLocalRing.residue_ne_zero_iff_isUnit]
    obtain ⟨v,hv⟩ := haunit.exists_left_inv
    apply hz
    have hm := S.mul_mem v.property ha
    rwa [← mul_assoc, ← Subring.coe_mul, hv, Subring.coe_one, one_mul] at hm
  apply impossible (K := IsLocalRing.ResidueField S) hp hn hd
  intro u v
  choose x hx using fun i => IsLocalRing.residue_surjective (u i)
  choose y hy using fun i => IsLocalRing.residue_surjective (v i)
  have hz' := aux (value e (x+y) + value e (x-y) - (2 * value e x + 2 * value e y)) (by
    simpa [value,← one_add_one_eq_two] using h x y)
  simpa [value,map_prod,hx,hy,sub_eq_zero,← one_add_one_eq_two] using hz'

end QuadraticTest
#print axioms QuadraticTest.test
