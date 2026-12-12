import Init

/-!
The passage from binary factors to arbitrary finite support.
Use the additive group of pairs (L,F) as source, with F an independent
degree-p polynomial. The target is the quotient of the units in the
fraction-algebra box by integral units, written additively. The argument
requires halves only in the source. The target may have torsion.
-/
namespace JetPolarization
open Lean.Grind
set_option autoImplicit false

variable {V A : Type} [IntModule V] [IntModule A]

/-- The identity satisfied by the theta class and the quadratic correction. -/
def Parallelogram (q : V → A) : Prop :=
  ∀ x y, q (x+y) + q (x-y) = q x + q x + q y + q y

theorem diff {f g : V → A} (hf : Parallelogram f) (hg : Parallelogram g) :
    Parallelogram (fun v => f v - g v) := by
  intro x y
  have := hf x y
  have := hg x y
  grind

/-- The diagonal of a biadditive map satisfies the same identity. -/
theorem diagonal (B : V → V → A)
    (hl : ∀ x y z, B (x+y) z = B x z + B y z)
    (hr : ∀ x y z, B x (y+z) = B x y + B x z) :
    Parallelogram (fun v => B v v) := by
  intro x y
  have hs : x-y+y = x := by grind
  have h₁ := hl (x-y) y (x-y)
  have h₂ := hr y (x-y) y
  have h₃ := hr x (x-y) y
  rw [hs] at h₁ h₂ h₃
  simp only [hl, hr]
  grind

variable {q : V → A}

/-- A third difference vanishes, with no division in the target. -/
theorem cube (half : ∀ v : V, ∃ a, a+a=v) (hq : Parallelogram q)
    (h0 : q 0 = 0) (x y z : V) :
    q (x+y+z) + q x + q y + q z = q (x+y) + q (x+z) + q (y+z) := by
  obtain ⟨a,ha⟩ := half y
  obtain ⟨b,hb⟩ := half z
  let s := a+b
  let t := a-b
  have hss : s+s = y+z := by unfold s; grind
  have hst : s+t = y := by unfold s t; grind
  have hsd : s-t = z := by unfold s t; grind
  have h₁ := hq (x+s) s
  have h₂ := hq (x+s) t
  have h₃ := hq s s
  have h₄ := hq s t
  rw [show x+s+s = x+y+z by grind, show x+s-s = x by grind] at h₁
  rw [show x+s+t = x+y by grind, show x+s-t = x+z by grind] at h₂
  rw [hss, show s-s = 0 by grind, h0] at h₃
  rw [hst, hsd] at h₄
  grind

/-- Split the first argument of the normalized binary class. -/
theorem polar_add (half : ∀ v : V, ∃ a, a+a=v)
    (hq : Parallelogram q) (h0 : q 0 = 0) (x y z : V) :
    q (x+y+z) - q (x+y) - q z =
      (q (x+z) - q x - q z) + (q (y+z) - q y - q z) := by
  have := cube half hq h0 x y z
  grind

private theorem extend (half : ∀ v : V, ∃ a, a+a=v)
    (hq : Parallelogram q) (h0 : q 0 = 0)
    (x : V) (hx : q x = 0) (xs : List V)
    (h : ∀ y ∈ xs, q y = 0 ∧ q (x+y) = 0) :
    q (x + xs.sum) = q xs.sum := by
  induction xs with
  | nil =>
    rw [List.sum_nil, AddCommMonoid.add_zero, hx, h0]
  | cons y ys ih =>
    obtain ⟨hy, hxy⟩ := h y List.mem_cons_self
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hc := cube half hq h0 x y ys.sum
    rw [AddCommMonoid.add_assoc x y ys.sum] at hc
    rw [List.sum_cons]
    grind

/-- The only tests needed are on individual summands and distinct positions
in the list. In the application they are supported on at most two variables. -/
theorem from_pairs (half : ∀ v : V, ∃ a, a+a=v)
    (hq : Parallelogram q) (h0 : q 0 = 0) (xs : List V)
    (hone : ∀ x ∈ xs, q x = 0)
    (htwo : xs.Pairwise (fun x y => q (x+y) = 0)) :
    q xs.sum = 0 := by
  induction xs with
  | nil => exact h0
  | cons x xs ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp htwo
    have hx := hone x List.mem_cons_self
    have hrest := fun y (hy : y ∈ xs) => hone y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, extend half hq h0 x hx xs
      (fun y hy => ⟨hrest y hy, hp y hy⟩)]
    exact ih hrest ht

end JetPolarization

#print axioms JetPolarization.diagonal
#print axioms JetPolarization.diff
#print axioms JetPolarization.polar_add
#print axioms JetPolarization.from_pairs
