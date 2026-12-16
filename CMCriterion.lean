module

public import CMImage

/-! The frame congruence is necessary and sufficient for equality of the
full local lattices, tested on all coefficients in the coordinatewise box. -/
@[expose] public section
noncomputable section
namespace CMCriterion

open New BoxSpan CMParameters CMCorrection FrobErrors FrobForm SeriesImage ExactJets
  Finset MvPowerSeries
set_option autoImplicit false

variable {I : Type} [Fintype I] {n p d : ℕ} [Fact p.Prime] [PadicPlace p]
  [PrimeSevenModEight d] (D : CMLattice d)

def InExponential (P : Equiv.Perm (Fin n)) (U : (valRingCp p)ˣ) (Z : PS n ℂ_[p]) : Prop :=
  ∃ B : PS n (valRingCp p), Matches (Frame.box p n)
    (couplingExp p P (leading D p * U.val.val / p) * MvPowerSeries.map (valRingCp p).subtype B) Z

def Same (P : Equiv.Perm (Fin n)) (v : I → Fin n → valRingCp p) (m : I → ℕ)
    (U : (valRingCp p)ˣ) : Prop :=
  ∀ Z, (∃ H ∈ D.multiSeriesRing (fun r => vec (v r)),
    Matches (Frame.box p n) (D.thetaProd (fun r => vec (v r)) m * H) Z) ↔ InExponential D P U Z

variable {P : Equiv.Perm (Fin n)} {v : I → Fin n → valRingCp p} {m : I → ℕ}
    {U : (valRingCp p)ˣ}

omit [PadicPlace p] in
theorem box_lt (i : Fin n) : Frame.box p n i < p*p :=
  Nat.sub_lt (Nat.mul_pos (Fact.out : p.Prime).pos (Fact.out : p.Prime).pos) Nat.one_pos

theorem sufficient (hp : 2 < p) (hi : chiK d p = -1) (hf : Frame.Condition p P v m U.val) :
    Same D P v m U := by
  obtain ⟨V,hV,h0,he⟩ := CMImage.factor D hp hi box_lt hf
  have hs := CMParameters.spans D hi box_lt
    (μ := fun r => vec (v r)) (fun r i => (v r i).property) (Frame.inverse hf)
  let E := couplingExp p P (leading D p * U.val.val / p)
  have hee : Matches (Frame.box p n) E E := fun _ _ => rfl
  intro Z
  constructor
  · rintro ⟨H,hH,hh⟩
    obtain ⟨B,hB⟩ := (hV.mul (hs.bound _ hH)).represent
    rw [he,mul_assoc] at hh
    exact ⟨B, fun e h => ((hee.mul hB) e h).symm.trans (hh e h)⟩
  · rintro ⟨B,hB⟩
    obtain ⟨H,hH,hh⟩ := hs.lift hV h0 (mapped B)
    refine ⟨H,hH,?_⟩
    rw [he,mul_assoc]
    exact fun e h => ((hee.mul hh) e h).trans (hB e h)

omit [PrimeSevenModEight d] in
theorem membership (h : Same D P v m U) :
    InExponential D P U (D.thetaProd (fun r => vec (v r)) m) := by
  apply (h _).mp
  exact ⟨1,one_mem _,by rw [mul_one]; exact fun _ _ => rfl⟩

/-- Testing the single theta product already forces the full modulus p. -/
theorem necessary (hp : 2 < p) (hi : chiK d p = -1)
    (h : InExponential D P U (D.thetaProd (fun r => vec (v r)) m)) :
    Frame.Condition p P v m U.val := by
  obtain ⟨B,hB⟩ := h
  let a : valRingCp p := ⟨leading D p, CMForm.leading_mem D hi⟩
  have ha : IsUnit a := isUnit_integer_iff_norm_eq_one.mpr (leading_norm D hi)
  let V := ∏ r, CMForm.G D (v r) ^ m r
  have hV : Bound (valRingCp p) (Frame.box p n) V :=
    Bound.prod _ fun r => (CMForm.integral D hp hi box_lt _).pow _
  apply Frame.necessary (a := ha.unit) (Fact.out : p.Prime) hp hV
    (by simp [V,map_prod,CMForm.G_one])
  rw [ha.unit_spec]
  rw [CMImage.normalized D P v m U,← CMImage.exp_gamma (Fact.out : p.Prime).pos] at hB
  let A := C (leading D p * U.val.val / (p : ℂ_[p])) * Frame.gamma p P
  have h0 : constantCoeff A = 0 := by simp [A,Frame.gamma]
  have hneg : Matches (Frame.box p n) (expSubst (-A)) (expSubst (-A)) := fun _ _ => rfl
  have hh := hneg.mul hB
  have hcan : expSubst (-A) * expSubst A = 1 := by rw [mul_comm,exp_cancel h0]
  rw [← mul_assoc,hcan,one_mul,← mul_assoc,hcan,one_mul] at hh
  intro e he
  rw [← hh e he]
  exact mapped B e he

theorem criterion (hp : 2 < p) (hi : chiK d p = -1) :
    Same D P v m U ↔ Frame.Condition p P v m U.val :=
  ⟨fun h => necessary D hp hi (membership D h), sufficient D hp hi⟩

end CMCriterion
#print axioms CMCriterion.criterion
#print axioms CMCriterion.necessary
