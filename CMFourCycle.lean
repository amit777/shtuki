import CMImage
import FourCycle

/-! The four seats of the README, evaluated on the original CM lattice. -/
noncomputable section
namespace CMFourCycle

open New SeriesImage ExactJets FourCycle FrobForm
set_option autoImplicit false

variable {p d : ℕ} [Fact p.Prime] [PadicPlace p] [PrimeSevenModEight d]
    {I : Type} [Fintype I] {v : I → Fin 4 → valRingCp p} {m : I → ℕ}
    {U : (valRingCp p)ˣ}

def circle : Equiv.Perm (Fin 4) where
  toFun i := ⟨(i.val+1)%4,by omega⟩
  invFun := prev
  left_inv := by decide
  right_inv := by decide

/-- With the same forms and multiplicities, adjacent large orders give the
ideal (p), while alternating large orders give every integral value. -/
theorem seats (D : CMLattice d) (hp : 2 < p) (hi : chiK d p = -1)
    (hf : Frame.Condition p circle v m U.val) (t : ℂ_[p]) :
    let can := fun ν : Orders 4 => ∃ H ∈ D.multiSeriesRing (fun r => vec (v r)),
      MvPolynomial.jetPairing (MvPolynomial.monomial (idx ν) 1)
        (D.thetaProd (fun r => vec (v r)) m * H) = t
    (can (adjacent p) ↔ ∃ r : valRingCp p, t = p*r.val) ∧
    (can (alternating p) ↔ t ∈ valRingCp p) := by
  dsimp only
  have h' := Nat.mul_le_mul_right p hp
  have ha : ∀ i, adjacent p i < p*p := by intro; unfold adjacent; split <;> omega
  have hb : ∀ i, alternating p i < p*p := by intro; unfold alternating; split <;> omega
  have aux {ν : Orders 4} (h : ∀ i, ν i < p*p) (k : Orders 4) :
      k ∈ (feasible p circle ν).toList ↔ Fits p prev ν k :=
    Finset.mem_toList.trans (feasible_iff (by omega) h k)
  have ea : score p circle (adjacent p) = 1 := adjacent_gap (by omega) (aux ha)
  have eb : score p circle (alternating p) = 0 := alternating_gap (by omega) (aux hb)
  rw [CMImage.image D hp hi ha hf t, CMImage.image D hp hi hb hf t, ea, eb, pow_one, pow_zero]
  simp

omit [PadicPlace p] in
/-- A one-variable identity frame satisfies the hypotheses on the forms. -/
theorem identity_frame : Frame.Condition p (1 : Equiv.Perm (Fin 1))
    (fun (_ : Unit) (_ : Fin 1) => (1 : valRingCp p)) (fun _ => 1) 1 := by
  simp [Frame.Condition, Frame.gamma, linearSeries, pow_succ]

end CMFourCycle

#print axioms CMFourCycle.seats
#print axioms CMFourCycle.identity_frame
