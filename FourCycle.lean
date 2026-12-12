import ExactJets

/-!
The seating examples in the README, with cost p at the source and one
at the neighbor. The bounds apply to all count vectors.
The image theorems then use the normalized convolution in ExactJets.
-/
namespace FourCycle
open ExactJets Lean.Grind
set_option autoImplicit false

def prev (i : Fin 4) : Fin 4 := ⟨(i.val + 3) % 4, by omega⟩

def tickets (k : Nat) : Orders 4 := fun _ => k

private def opposite : Orders 4 := fun i => if i.val % 2 = 0 then 1 else 0

private theorem bound_three (n : Orders 4) (h : Fits 3 prev (tickets 3) n) :
    mass n ≤ 2 := by
  have a : 3 * n 0 + n 3 ≤ 3 := h 0
  have b : 3 * n 1 + n 0 ≤ 3 := h 1
  have c : 3 * n 2 + n 1 ≤ 3 := h 2
  have d : 3 * n 3 + n 2 ≤ 3 := h 3
  change n 0 + (n 1 + (n 2 + (n 3 + 0))) ≤ 2
  have h01 : n 0 + n 1 ≤ 1 := by omega
  have h23 : n 2 + n 3 ≤ 1 := by omega
  omega

variable {ns : List (Orders 4)}

/-- Same four budgets, in two orders. -/
def adjacent (p : Nat) : Orders 4 := fun i => if i.val < 2 then p else 1
def alternating (p : Nat) : Orders 4 := fun i => if i.val % 2 = 0 then p else 1

private def first : Orders 4 := fun i => if i.val = 0 then 1 else 0

variable {p : Nat}

private theorem index (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem adjacent_gap (hp : 1 < p)
    (hen : ∀ n, n ∈ ns ↔ Fits p prev (adjacent p) n) :
    base p (adjacent p) - optimum ns = 1 := by
  obtain ⟨⟨n,hn,hopt⟩,upper⟩ := maximum_spec hen
  have hw := upper first (by
    intro i
    rcases index i with rfl | rfl | rfl | rfl
    · change p*1 + 0 ≤ p; omega
    · change p*0 + 1 ≤ p; omega
    · change p*0 + 0 ≤ 1; omega
    · change p*0 + 0 ≤ 1; omega)
  change 1 ≤ optimum ns at hw
  have h := (hen n).mp hn
  have hpos : 0 < p := by omega
  have le := h.le_quotient hpos
  have h₀ : n 0 ≤ p/p := le 0
  have h₁ : n 1 ≤ p/p := le 1
  have h₂ : n 2 ≤ 1/p := le 2
  have h₃ : n 3 ≤ 1/p := le 3
  have edge : p*n 1 + n 0 ≤ p := h 1
  change n 0 + (n 1 + (n 2 + (n 3 + 0))) = optimum ns at hopt
  change p/p + (p/p + (1/p + (1/p + 0))) - optimum ns = 1
  simp only [Nat.div_self hpos, Nat.div_eq_of_lt hp] at h₀ h₁ h₂ h₃ ⊢
  by_cases ha : n 1 = 1
  · rw [ha, Nat.mul_one] at edge
    omega
  · omega

theorem alternating_gap (hp : 1 < p)
    (hen : ∀ n, n ∈ ns ↔ Fits p prev (alternating p) n) :
    base p (alternating p) - optimum ns = 0 := by
  have hw := (maximum_spec hen).2 opposite (by
    intro i
    rcases index i with rfl | rfl | rfl | rfl
    · change p*1 + 0 ≤ p; omega
    · change p*0 + 1 ≤ 1; omega
    · change p*1 + 0 ≤ p; omega
    · change p*0 + 1 ≤ 1; omega)
  change 2 ≤ optimum ns at hw
  change p/p + (1/p + (p/p + (1/p + 0))) - optimum ns = 0
  rw [Nat.div_self (by omega : 0 < p), Nat.div_eq_of_lt hp]
  omega

theorem three (hen : ∀ n, n ∈ ns ↔ Fits 3 prev (tickets 3) n) :
    base 3 (tickets 3) - optimum ns = 2 := by
  obtain ⟨⟨n,hn,hopt⟩,upper⟩ := maximum_spec hen
  have ht := bound_three n ((hen n).mp hn)
  have hw := upper opposite (by unfold Fits; decide)
  change 2 ≤ optimum ns at hw
  change 4 - optimum ns = 2
  omega

theorem four (hen : ∀ n, n ∈ ns ↔ Fits 3 prev (tickets 4) n) :
    base 3 (tickets 4) - optimum ns = 0 := by
  have hw := (maximum_spec hen).2 (tickets 1) (by unfold Fits; decide)
  exact Nat.sub_eq_zero_of_le hw

variable {R : Type} [Semiring R]

private theorem in_box (hp : 1 < p) {n : Nat} (h : n ≤ p) : n < p*p := by
  have ht := Nat.mul_lt_mul_of_pos_left hp (by omega : 0 < p)
  omega

theorem image_adjacent (hp : 1 < p) (nd : ns.Nodup)
    (hen : ∀ n, n ∈ ns ↔ Fits p prev (adjacent p) n)
    (π : R) (u : Orders 4 → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (t : R) :
    (∃ H, jet p prev (adjacent p) ns π u H = t) ↔ ∃ r, t = π * r := by
  have box : ∀ i, adjacent p i < p*p := by
    intro i
    apply in_box hp
    unfold adjacent
    split <;> omega
  rw [exact_image (by omega : 0 < p) box nd hen π u hu, adjacent_gap hp hen,
    Semiring.pow_one]

theorem image_alternating (hp : 1 < p) (nd : ns.Nodup)
    (hen : ∀ n, n ∈ ns ↔ Fits p prev (alternating p) n)
    (π : R) (u : Orders 4 → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (t : R) :
    ∃ H, jet p prev (alternating p) ns π u H = t := by
  have box : ∀ i, alternating p i < p*p := by
    intro i
    apply in_box hp
    unfold alternating
    split <;> omega
  rw [exact_image (by omega : 0 < p) box nd hen π u hu, alternating_gap hp hen,
    Semiring.pow_zero]
  exact ⟨t, (Semiring.one_mul t).symm⟩

theorem image_three (nd : ns.Nodup)
    (hen : ∀ n, n ∈ ns ↔ Fits 3 prev (tickets 3) n)
    (π : R) (u : Orders 4 → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (t : R) :
    (∃ H, jet 3 prev (tickets 3) ns π u H = t) ↔ ∃ r, t = π^2 * r := by
  rw [exact_image (by decide) (by intro; exact Nat.lt_succ_of_le (by decide : 3 ≤ 8))
    nd hen π u hu, three hen]

theorem image_four (nd : ns.Nodup)
    (hen : ∀ n, n ∈ ns ↔ Fits 3 prev (tickets 4) n)
    (π : R) (u : Orders 4 → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (t : R) :
    ∃ H, jet 3 prev (tickets 4) ns π u H = t := by
  rw [exact_image (by decide) (by intro; exact Nat.lt_succ_of_le (by decide : 4 ≤ 8))
    nd hen π u hu, four hen, Semiring.pow_zero]
  exact ⟨t, (Semiring.one_mul t).symm⟩

end FourCycle

#print axioms FourCycle.image_three
#print axioms FourCycle.image_four
#print axioms FourCycle.image_adjacent
#print axioms FourCycle.image_alternating
