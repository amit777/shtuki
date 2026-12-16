module

public import Frame
public import CMParameters
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Recover the parameter coordinates from the frame congruence. -/
@[expose] public section
noncomputable section
namespace Frame

open New FrobForm Finset IsLocalRing
set_option autoImplicit false

variable {I : Type} [Fintype I] {n p : ℕ} {P : Equiv.Perm (Fin n)}
  {A : Type} [CommRing A] [IsLocalRing A] [CharP (ResidueField A) p]
  {x : I → Fin n → A} {m : I → ℕ} {u : Aˣ}

theorem left (hp : p.Prime) (h : Condition p P x m u.val) :
    ∃ B : Matrix (Fin n) I A, B * Matrix.of x = 1 := by
  classical
  let D : Matrix (Fin n) I A := Matrix.of fun i j => (m j : A) * x j (P.symm i) ^ p
  let M := D * Matrix.of x
  have eq : (residue A).mapMatrix M = residue A u.val • (1 : Matrix (Fin n) (Fin n)
      (ResidueField A)) := by
    ext i j
    obtain ⟨b,hb⟩ := entry_dvd hp h (P.symm i) j
    have hm : M i j - (if i = j then u.val else 0) = (p : A) * b := by
      simpa [M, D, Matrix.mul_apply,entry] using hb
    change residue A (M i j) = _
    rw [sub_eq_iff_eq_add.mp hm,map_add,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,zero_add,
      Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> simp
  have hu : IsUnit M.det := by
    rw [← residue_ne_zero_iff_isUnit,RingHom.map_det,eq,Matrix.det_smul,Matrix.det_one,mul_one]
    exact pow_ne_zero _ (u.isUnit.map (residue A)).ne_zero
  exact ⟨M⁻¹ * D, by rw [Matrix.mul_assoc]; exact M.nonsing_inv_mul hu⟩

theorem inverse [Fact p.Prime] {v : I → Fin n → valRingCp p} {U : (valRingCp p)ˣ}
    (h : Condition p P v m U.val) : CMParameters.LeftInverse (fun r => vec (v r)) := by
  obtain ⟨B,hB⟩ := left (Fact.out : p.Prime) h
  intro i
  refine ⟨B i, ?_⟩
  simp_rw [← linearSeries_smul]
  rw [← linearSeries_sum]
  have he (j : Fin n) : (∑ r, (B i r).val • vec (v r)) j =
      if i = j then (1 : ℂ_[p]) else 0 := by
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) (valRingCp p) => M i j) hB
    simpa [Matrix.mul_apply,Matrix.one_apply,vec,sum_apply,apply_ite] using
      congrArg (valRingCp p).subtype eq
  simp [linearSeries,he,ite_smul]

end Frame
#print axioms Frame.inverse
