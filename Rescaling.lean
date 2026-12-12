module

public import CoefficientDescent
public import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
A two-variable integrality criterion over a local subring of residue
characteristic p. We use actual Mathlib formal series and a polynomial
indeterminate T. Only the coefficients in the box are compared.

The input is an identity of rescaled series up to an integral factor.
The coefficient equations, the interior binomial unit, and the induction
through the box are conclusions. No information about the CM curve is
part of the criterion.
-/

@[expose] public section
noncomputable section
namespace Rescaling

open CoefficientDescent
open Finset (antidiagonal mem_antidiagonal)

set_option autoImplicit false

variable {K : Type} [CommRing K] {p : ℕ} [Fact p.Prime]

/-- In the range p < n < p², an interior binomial is prime to p. -/
theorem probe {n : ℕ} (hn : p < n) (hb : n < p*p) :
    ∃ r, 0 < r ∧ r < n ∧ ¬p ∣ n.choose r := by
  have hp := (Fact.out : p.Prime).pos
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    have hk : k < p := Nat.lt_of_mul_lt_mul_left hb
    have hk0 : k ≠ 0 := by rintro rfl; simp at hn
    refine ⟨p, hp, hn, ?_⟩
    have hz : (p*k).choose p ≡ k [MOD p] := by
      simpa using (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := k) (b := 1))
    intro hd
    have hk' : k % p = 0 := hz.symm.trans (Nat.modEq_zero_iff_dvd.mpr hd)
    exact hk0 ((Nat.mod_eq_of_lt hk).symm.trans hk')
  · exact ⟨1, Nat.zero_lt_one, lt_of_le_of_lt hp hn, by simpa using h⟩

/-- Ordinary binomial coefficients supply the abstract detection hypothesis. -/
theorem detect (S : Subring K) [IsLocalRing S]
    [CharP (IsLocalRing.ResidueField S) p] :
    Detect p (p*p) (fun x => x ∈ S) (fun n r => (n.choose r : K)) := by
  intro n hn hb
  obtain ⟨r, hr, hlt, hd⟩ := probe hn hb
  have hu : IsUnit (n.choose r : S) := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
    exact fun h => hd ((CharP.cast_eq_zero_iff _ p _).mp h)
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨r, hr, hlt, v.val, v.property, ?_⟩
  simpa using congrArg S.subtype hv

/-- Outer variable X, inner variable Y. -/
abbrev Bi (R : Type) := PowerSeries (PowerSeries R)

def xy (F : Bi K) (n m : ℕ) : K :=
  PowerSeries.coeff m (PowerSeries.coeff n F)

/-- Replace X by a(T)X, embedding the scalar coefficients as constants. -/
def shift (a : Polynomial K) (F : Bi K) : Bi (Polynomial K) :=
  PowerSeries.rescale (PowerSeries.C a)
    (PowerSeries.map (PowerSeries.map Polynomial.C) F)

theorem xy_shift (a : Polynomial K) (F : Bi K) (n m : ℕ) :
    xy (shift a F) n m = a ^ n * Polynomial.C (xy F n m) := by
  simp only [xy, shift, PowerSeries.coeff_rescale, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

theorem xy_mul (F G : Bi K) (n m : ℕ) :
    xy (F * G) n m =
      ∑ x ∈ antidiagonal n, ∑ y ∈ antidiagonal m,
        xy F x.1 y.1 * xy G x.2 y.2 := by
  simp only [xy, PowerSeries.coeff_mul, map_sum]

/-- The identity H((1+T)X,Y) = V H(X,Y) H(TX,Y) in the box.
The lift of V can be chosen zero outside the box. -/
def Rescales (S : Subring K) (q : ℕ) (F : Bi K) : Prop :=
  ∃ V : Bi (Polynomial K), xy V 0 0 = 1 ∧
    (∀ i j t, (xy V i j).coeff t ∈ S) ∧
    ∀ n m, n < q → m < q →
      xy (shift (1 + Polynomial.X) F) n m =
        xy (V * shift 1 F * shift Polynomial.X F) n m

section Extraction

variable {n m r : ℕ} {u : ℕ → ℕ → ℕ → K} {f : Series K}

private def Terms (u : ℕ → ℕ → ℕ → K) (f : Series K) (n m r : ℕ) (x : K) : Prop :=
  ∃ terms : List (Term n m r), x = (terms.map (value u f)).sum

private theorem zero_terms : Terms u f n m r 0 := ⟨[], rfl⟩

private theorem sum_terms {ι : Type} {s : Finset ι} {g : ι → K}
    (h : ∀ i ∈ s, Terms u f n m r (g i)) :
    Terms u f n m r (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_terms (u := u) (f := f) (n := n) (m := m) (r := r))
  | @insert a s ha ih =>
    obtain ⟨l, hl⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨l', hl'⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨l ++ l', by rw [Finset.sum_insert ha, List.map_append, List.sum_append, hl, hl']⟩

/-- The inner coefficient in the product is a single admissible term
or zero. The normalization removes the spurious terms with i=j=0, t>0. -/
private theorem term_of_product (V : Bi (Polynomial K)) (hV : xy V 0 0 = 1)
    (F : Bi K) {i j a b c d : ℕ} (hx : i+a+c = n) (hy : j+b+d = m) :
    Terms (fun i j t => (xy V i j).coeff t) (xy F) n m r
      ((xy V i j * Polynomial.C (xy F a b) *
        (Polynomial.X ^ c * Polynomial.C (xy F c d))).coeff r) := by
  rw [← mul_assoc, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
  split
  next hc =>
    rw [Polynomial.coeff_mul_C]
    by_cases hn : i+j = 0 → r-c = 0
    · exact ⟨[⟨i,j,r-c,a,b,c,d,hx,hy,by omega,hn⟩], by simp [value]⟩
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      have ht : r-c ≠ 0 := by omega
      rw [hi, hj, hV, Polynomial.coeff_one, ite_eq_right ht, zero_mul, zero_mul]
      exact zero_terms
  next => rw [zero_mul]; exact zero_terms

end Extraction

variable {q : ℕ} {S : Subring K} {F : Bi K}

/-- Extract the ordinary coefficient equations from the polynomial identity. -/
theorem split_of_rescales (h : Rescales S q F) :
    Split q (fun x => x ∈ S) (fun n r => (n.choose r : K)) (xy F) := by
  obtain ⟨V, hV, hu, he⟩ := h
  refine ⟨fun i j t => (xy V i j).coeff t, hu, ?_⟩
  intro n m r hn hm _ _
  have eq := congrArg (fun g : Polynomial K => g.coeff r) (he n m hn hm)
  simp only [xy_shift, Polynomial.coeff_mul_C, Polynomial.coeff_one_add_X_pow] at eq
  rw [eq]
  change Terms _ _ n m r _
  simp only [xy_mul, xy_shift, one_pow, one_mul, Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply sum_terms
  intro x hx
  apply sum_terms
  intro y hy
  apply sum_terms
  intro a ha
  apply sum_terms
  intro b hb
  exact term_of_product V hV F
    (by rw [mem_antidiagonal.mp ha]; exact mem_antidiagonal.mp hx)
    (by rw [mem_antidiagonal.mp hb]; exact mem_antidiagonal.mp hy)

/-- Symmetry gives the other splitting identity. The low-degree bound
then forces integrality of every coefficient in the p²-by-p² box. -/
theorem integral [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p]
    (hp : 2 < p) (split : Rescales S (p*p) F)
    (symm : ∀ i j, xy F i j = xy F j i)
    (base : ∀ i j, i+j < p*p → xy F i j ∈ S) :
    ∀ i j, i < p*p → j < p*p → xy F i j ∈ S := by
  have hx := split_of_rescales split
  have flip : (fun i j => xy F j i) = xy F := by
    funext i j
    exact symm j i
  have closed : Closed (fun x => x ∈ S) :=
    ⟨S.zero_mem, S.add_mem, S.mul_mem⟩
  have bound := Nat.mul_lt_mul_of_pos_right hp (Fact.out : p.Prime).pos
  exact CoefficientDescent.integral closed bound (detect S) hx (by rw [flip]; exact hx) base

end Rescaling

#print axioms Rescaling.detect
#print axioms Rescaling.split_of_rescales
#print axioms Rescaling.integral
