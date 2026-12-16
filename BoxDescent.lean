module

public import QuadraticTest
import Mathlib.Tactic.Ring

/-! Descent from the parallelogram identity up to an integral unit. -/
@[expose] public section
noncomputable section
namespace BoxDescent

open BoxSpan QuadraticTest Finset SeriesImage ExactJets MvPowerSeries
set_option autoImplicit false
variable {n p : ℕ} {K : Type} [Field K] {S : Subring K} {ν : Orders n}
  {e : Multi n} {F G : PS n K} {u v : K}

/-- The coefficient at e modulo the integral subring. -/
structure AtIndex (S : Subring K) (e : Multi n) (F : PS n K) (u : K) : Prop where
  one : constantCoeff F = 1
  low : ∀ a < e, coeff a F ∈ S
  top : coeff e F - u ∈ S

theorem AtIndex.mul (h : AtIndex S e F u) (k : AtIndex S e G v) (he : e ≠ 0) :
    AtIndex S e (F*G) (u+v) where
  one := by rw [map_mul,h.one,k.one,one_mul]
  low a ha := by
    rw [coeff_mul]
    apply S.sum_mem
    intro b hb
    have hlt := (mem_antidiagonal.mp hb).le.trans_lt ha
    exact S.mul_mem (h.low _ (le_self_add.trans_lt hlt)) (k.low _ (le_add_self.trans_lt hlt))
  top := by
    let s := antidiagonal e
    have hu : ∑ b ∈ s, (if b = (e,0) then u else 0) = u := by simp [s]
    have hv : ∑ b ∈ s, (if b = (0,e) then v else 0) = v := by simp [s]
    rw [coeff_mul, ← hu, ← hv, ← sum_add_distrib, ← sum_sub_distrib]
    apply S.sum_mem
    rintro ⟨i,j⟩ hij
    have hsum : i+j = e := mem_antidiagonal.mp hij
    by_cases hi : i = e
    · subst i
      have : j = 0 := add_left_cancel (hsum.trans (add_zero e).symm)
      subst j
      simpa [he,coeff_zero_eq_constantCoeff,k.one] using h.top
    by_cases hj : j = e
    · subst j
      have : i = 0 := add_right_cancel (hsum.trans (zero_add e).symm)
      subst i
      simpa [he,coeff_zero_eq_constantCoeff,h.one] using k.top
    have h₁ := lt_of_le_of_ne (le_self_add.trans hsum.le) hi
    have h₂ := lt_of_le_of_ne (le_add_self.trans hsum.le) hj
    simpa [hi,hj] using S.mul_mem (h.low i h₁) (k.low j h₂)

theorem AtIndex.compare (h : AtIndex S e F u) (k : AtIndex S e F v) : u-v ∈ S := by
  have hm := S.sub_mem k.top h.top
  rwa [sub_sub_sub_cancel_left] at hm

/-- A normalized series on integral linear forms. -/
structure Family (S : Subring K) (ν : Orders n) (p : ℕ)
    (A : (Fin n → S) → PS n K) : Prop where
  one : ∀ x, constantCoeff (A x) = 1
  scale : ∀ x e, coeff e (A x) = value e (fun i => (x i).val) * coeff e (A 1)
  low : ∀ e ≤ idx ν, e.degree < p*p → coeff e (A 1) ∈ S
  split : ∀ x y, ∃ W, Bound S ν W ∧ constantCoeff W = 1 ∧
    A (x+y) * A (x-y) = A x ^ 2 * A y ^ 2 * W

theorem integral [Fact p.Prime] [IsLocalRing S] [CharP (IsLocalRing.ResidueField S) p]
    [Infinite (IsLocalRing.ResidueField S)] (hp : 2 < p) (hν : ∀ i, ν i < p*p)
    {A : (Fin n → S) → PS n K} (h : Family S ν p A) (x : Fin n → S) :
    Bound S ν (A x) := by
  have hv (y : Fin n → S) (a : Multi n) : value a (fun i => (y i).val) ∈ S :=
    S.prod_mem fun i _ => S.pow_mem (y i).property _
  have base : Bound S ν (A 1) := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro he
      by_cases hd : e.degree < p*p
      · exact h.low _ he hd
      have hne : e ≠ 0 := by
        intro hz
        exact hd (by rw [hz,map_zero]; exact Nat.mul_pos (by omega) (by omega))
      have hat (y : Fin n → S) : AtIndex S e (A y)
          (value e (fun i => (y i).val) * coeff e (A 1)) := by
        refine ⟨h.one y, fun a ha => ?_, by rw [h.scale, sub_self]; exact S.zero_mem⟩
        rw [h.scale]
        exact S.mul_mem (hv y a) (ih a ha (ha.le.trans he))
      apply test hp (fun i => (he i).trans_lt (hν i)) (le_of_not_gt hd)
      intro y z
      obtain ⟨W,hW,h₀,eq⟩ := h.split y z
      have hw : AtIndex S e W 0 :=
        ⟨h₀,fun a ha => hW a (ha.le.trans he), by rw [sub_zero]; exact hW _ he⟩
      have hL := (hat (y+z)).mul (hat (y-z)) hne
      have hR := (((hat y).mul (hat y) hne).mul ((hat z).mul (hat z) hne) hne).mul hw hne
      rw [pow_two,pow_two] at eq
      rw [eq] at hL
      simpa only [Pi.add_apply, Pi.sub_apply, Subring.coe_add, show ∀ a b : S, (a-b).val = a.val - b.val from fun _ _ => rfl,
        sub_mul, add_mul, mul_assoc, two_mul, add_zero] using hL.compare hR
  intro a ha
  rw [h.scale]
  exact S.mul_mem (hv _ _) (base _ ha)

end BoxDescent
#print axioms BoxDescent.integral
