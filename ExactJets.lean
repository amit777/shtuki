module

public import Init

/-!
Finite coefficient calculation for the integral CM jet problem.

Input after the power series argument: the coefficient of the ordinary derivative
is a finite convolution. The coefficient for a feasible vector n is a unit times
π^(base - mass n). The multiplier may have arbitrary integral coefficients.
We prove its image is exactly the multiples of π^(base - M). No p-adic analysis
or statement about theta functions is assumed to be formalized here.
-/
@[expose] public section
namespace ExactJets
open Lean.Grind
set_option autoImplicit false

abbrev Orders (d : Nat) := Fin d → Nat
variable {d : Nat} {p : Nat} {ν n m : Orders d} {prev : Fin d → Fin d}

/-- The exponent vector of a product of the coupling monomials. -/
def used (p : Nat) (prev : Fin d → Fin d) (n : Orders d) : Orders d :=
  fun i => p * n i + n (prev i)

def Fits (p : Nat) (prev : Fin d → Fin d) (ν n : Orders d) : Prop :=
  ∀ i, used p prev n i ≤ ν i

def slack (p : Nat) (prev : Fin d → Fin d) (ν n : Orders d) : Orders d :=
  fun i => ν i - used p prev n i

def mass (n : Orders d) : Nat := ((List.finRange d).map n).sum
def base (p : Nat) (ν : Orders d) : Nat := mass (fun i => ν i / p)

theorem Fits.le_quotient (hp : 0 < p) (h : Fits p prev ν n) (i : Fin d) :
    n i ≤ ν i / p := by
  apply (Nat.le_div_iff_mul_le hp).mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.le_add_right _ _) (h i)

theorem Fits.small (hp : 0 < p) (hν : ∀ i, ν i < p * p)
    (h : Fits p prev ν n) (i : Fin d) : n i < p :=
  Nat.lt_of_le_of_lt (h.le_quotient hp i) ((Nat.div_lt_iff_lt_mul hp).mpr (hν i))

theorem Fits.mass_le (hp : 0 < p) (h : Fits p prev ν n) : mass n ≤ base p ν := by
  unfold base mass
  induction List.finRange d with
  | nil => exact Nat.le_refl _
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h.le_quotient hp i) ih

/-- On the box the two counts are the quotient and remainder in base p. -/
theorem Fits.decode (hp : 0 < p) (hν : ∀ i, ν i < p * p)
    (h : Fits p prev ν n) (i : Fin d) :
    (ν i - slack p prev ν n i) / p = n i := by
  unfold slack
  rw [Nat.sub_sub_self (h i)]
  unfold used
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt (h.small hp hν (prev i)), Nat.add_zero]

theorem slack_injective (hp : 0 < p) (hν : ∀ i, ν i < p * p)
    (hn : Fits p prev ν n) (hm : Fits p prev ν m)
    (e : slack p prev ν n = slack p prev ν m) : n = m := by
  funext i
  exact (hn.decode hp hν i).symm.trans (by rw [e, hm.decode hp hν])

/-- A finite search space for all feasible count vectors. -/
def vectors (p : Nat) : (d : Nat) → List (Orders d)
  | 0 => [fun _ => 0]
  | k + 1 => (List.range p).flatMap fun a =>
    (vectors p k).map fun v => fun i => Fin.cases a v i

private theorem mem_vectors (h : ∀ i, n i < p) : n ∈ vectors p d := by
  induction d with
  | zero =>
    have he : n = (fun _ => 0) := by funext i; exact Fin.elim0 i
    rw [he]
    exact List.mem_cons_self
  | succ k ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨n 0, List.mem_range.mpr (h 0), List.mem_map.mpr ?_⟩
    refine ⟨fun i => n i.succ, ih (fun i => h i.succ), ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

/-- Give an enumeration without repetitions, without relying on an ordering. -/
private theorem select {α : Type} (P : α → Prop) (l : List α) :
    ∃ t : List α, t.Nodup ∧ ∀ x, x ∈ t ↔ x ∈ l ∧ P x := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons a l ih =>
    obtain ⟨t, hnd, ht⟩ := ih
    by_cases ha : P a ∧ a ∉ t
    · refine ⟨a :: t, List.nodup_cons.mpr ⟨ha.2, hnd⟩, ?_⟩
      intro x
      by_cases hx : x = a
      · subst x; simp [ha.1]
      · simp [hx, ht]
    · refine ⟨t, hnd, ?_⟩
      intro x
      by_cases hx : x = a
      · subst x
        simp only [List.mem_cons, true_or, true_and]
        exact ⟨fun h => ((ht a).mp h).2, fun h => Classical.byContradiction
          (fun hn => ha ⟨h, hn⟩)⟩
      · simp [hx, ht]

theorem enumeration (hp : 0 < p) (hν : ∀ i, ν i < p * p) (prev : Fin d → Fin d) :
    ∃ ns : List (Orders d), ns.Nodup ∧ ∀ n, n ∈ ns ↔ Fits p prev ν n := by
  obtain ⟨ns, hnd, h⟩ := select (Fits p prev ν) (vectors p d)
  exact ⟨ns, hnd, fun n => (h n).trans
    ⟨fun ht => ht.2, fun hn => ⟨mem_vectors (hn.small hp hν), hn⟩⟩⟩

def optimum (ns : List (Orders d)) : Nat := ((ns.map mass).max?).getD 0

theorem maximum_spec {ns : List (Orders d)} (hen : ∀ n, n ∈ ns ↔ Fits p prev ν n) :
    (∃ n, n ∈ ns ∧ mass n = optimum ns) ∧
    (∀ n, Fits p prev ν n → mass n ≤ optimum ns) := by
  have h0 : (fun _ => 0) ∈ ns := (hen _).mpr (by intro i; simp [used])
  have hne : ns.map mass ≠ [] := by
    intro hf
    have hz := List.mem_map_of_mem (f := mass) h0
    rw [hf] at hz
    exact List.not_mem_nil hz
  cases h : (ns.map mass).max? with
  | none => exact False.elim (hne (List.max?_eq_none_iff.mp h))
  | some a =>
    obtain ⟨ha, hmax⟩ := List.max?_eq_some_iff.mp h
    unfold optimum
    rw [h]
    exact ⟨List.mem_map.mp ha, fun n hn =>
      hmax _ (List.mem_map_of_mem ((hen n).mpr hn))⟩

section Image
variable {R : Type} [Semiring R] {ns : List (Orders d)}

/-- The finite coefficient convolution after factoring out powers of π. -/
def jet (p : Nat) (prev : Fin d → Fin d) (ν : Orders d)
    (ns : List (Orders d)) (π : R) (u H : Orders d → R) : R :=
  (ns.map fun n => π ^ (base p ν - mass n) * (u n * H (slack p prev ν n))).sum

private theorem sum_multiple {α : Type} (l : List α) (f : α → R) (a : R)
    (hf : ∀ n ∈ l, ∃ b, f n = a * b) : ∃ b, (l.map f).sum = a * b := by
  induction l with
  | nil => exact ⟨0, (Semiring.mul_zero a).symm⟩
  | cons x l ih =>
    obtain ⟨b, hb⟩ := hf x List.mem_cons_self
    obtain ⟨c, hc⟩ := ih (fun n hn => hf n (List.mem_cons_of_mem _ hn))
    exact ⟨b+c, by rw [List.map_cons, List.sum_cons, hb, hc, Semiring.left_distrib]⟩

private theorem sum_zero {α : Type} (l : List α) (f : α → R)
    (hf : ∀ n ∈ l, f n = 0) : (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, hf x List.mem_cons_self,
      ih (fun n hn => hf n (List.mem_cons_of_mem _ hn)), Semiring.add_zero]

private theorem sum_single {α : Type} (l : List α) (f : α → R) (x : α)
    (hnd : l.Nodup) (hx : x ∈ l) (hf : ∀ n ∈ l, n ≠ x → f n = 0) :
    (l.map f).sum = f x := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hnd
    have ht := fun n (hn : n ∈ l) => hf n (List.mem_cons_of_mem _ hn)
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sum_zero l f (fun n hn => ht n hn (by rintro rfl; contradiction)),
        Semiring.add_zero]
    · rw [hf _ List.mem_cons_self (by rintro rfl; contradiction), ih htail hx ht,
        Semiring.add_comm, Semiring.add_zero]

/-- Every coefficient is divisible by the claimed power. -/
theorem lower (hen : ∀ n, n ∈ ns ↔ Fits p prev ν n)
    (π : R) (u H : Orders d → R) :
    ∃ r, jet p prev ν ns π u H = π ^ (base p ν - optimum ns) * r := by
  unfold jet
  apply sum_multiple
  intro n hn
  have hle := (maximum_spec hen).2 n ((hen n).mp hn)
  have he : base p ν - mass n = base p ν - optimum ns +
      ((base p ν - mass n) - (base p ν - optimum ns)) := by omega
  refine ⟨π ^ ((base p ν - mass n) - (base p ν - optimum ns)) *
      (u n * H (slack p prev ν n)), ?_⟩
  rw [← Semiring.mul_assoc (π ^ (base p ν - optimum ns)), ← Semiring.pow_add, ← he]

/-- Choosing one coefficient of H isolates a maximizing term, even if
several different terms have maximal mass. Every multiple is attained. -/
theorem upper (hp : 0 < p) (hν : ∀ i, ν i < p * p) (hnd : ns.Nodup)
    (hen : ∀ n, n ∈ ns ↔ Fits p prev ν n)
    (π : R) (u : Orders d → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (r : R) :
    ∃ H, jet p prev ν ns π u H = π ^ (base p ν - optimum ns) * r := by
  classical
  obtain ⟨x, hx, hw⟩ := (maximum_spec hen).1
  obtain ⟨v, hv⟩ := hu x hx
  let H : Orders d → R := fun y => if y = slack p prev ν x then v * r else 0
  refine ⟨H, ?_⟩
  unfold jet
  rw [sum_single ns _ x hnd hx]
  · simp only [H, ite_true, hw, ← Semiring.mul_assoc (u x), hv, Semiring.one_mul]
  · intro y hy hne
    have hdiff : slack p prev ν y ≠ slack p prev ν x :=
      fun e => hne (slack_injective hp hν ((hen y).mp hy) ((hen x).mp hx) e)
    simp only [H, ite_eq_right hdiff, Semiring.mul_zero]

/-- Exact image of the ordinary derivative in the normalized lattice. -/
theorem exact_image (hp : 0 < p) (hν : ∀ i, ν i < p * p)
    (hnd : ns.Nodup) (hen : ∀ n, n ∈ ns ↔ Fits p prev ν n)
    (π : R) (u : Orders d → R) (hu : ∀ n ∈ ns, ∃ v, u n * v = 1) (t : R) :
    (∃ H, jet p prev ν ns π u H = t) ↔
    (∃ r, t = π ^ (base p ν - optimum ns) * r) := by
  constructor
  · rintro ⟨H, rfl⟩
    exact lower hen π u H
  · rintro ⟨r, rfl⟩
    exact upper hp hν hnd hen π u hu r

end Image
end ExactJets

#print axioms ExactJets.enumeration
#print axioms ExactJets.Fits.mass_le
#print axioms ExactJets.exact_image
