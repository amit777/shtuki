module

public import CMForm
public import FrameInverse
public import FrameConverse
public import TauCeti.RingTheory.MvPolynomial.JetPairing.Basic
import Mathlib.Tactic.Ring

/-! The full local image of an ordinary CM theta jet in the inert box. -/
@[expose] public section
noncomputable section
namespace CMImage

open New BoxSpan CMParameters CMCorrection FrobErrors FrobForm SeriesImage ExactJets
  Finset MvPowerSeries
set_option autoImplicit false

variable {I K : Type} [Field K] [CharZero K] [Fintype I] {n p d : ℕ}
  {P : Equiv.Perm (Fin n)} {ν : Orders n}

theorem exp_nat {F : PS n K} (h : constantCoeff F = 0) (k : ℕ) :
    expSubst ((k : PS n K) * F) = expSubst F ^ k := by
  induction k with
  | zero => rw [Nat.cast_zero,zero_mul,exp_zero,pow_zero]
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,expSubst_add _ (by simp [h]) h,ih,pow_succ]

theorem exp_gamma (hp : 0 < p) (P : Equiv.Perm (Fin n)) (a : K) :
    expSubst (C a * Frame.gamma p P) = couplingExp p P a := by
  rw [Frame.gamma,mul_sum,expSubst_sum (fun i => by simp [zero_pow hp.ne_zero])]
  simp only [Frame.term_eq,couplingExp,Frame.pair,edge,expSubst]

omit [CharZero K] in
theorem pairing (ν : Orders n) (F : PS n K) :
    MvPolynomial.jetPairing (MvPolynomial.monomial (idx ν) 1) F = derivative ν F := by
  rw [MvPolynomial.jetPairing_monomial,one_mul,
    Finsupp.prod_fintype _ _ (by simp)]
  rfl

variable [Fact p.Prime] [PadicPlace p] [PrimeSevenModEight d] (D : CMLattice d)
  {v : I → Fin n → valRingCp p} {m : I → ℕ} {U : (valRingCp p)ˣ}

omit [PadicPlace p] in
private theorem exp_sum (a : ℂ_[p]) (v : I → Fin n → valRingCp p) (m : I → ℕ) :
    expSubst (C (a / (p : ℂ_[p])) * ∑ r, (m r : PS n ℂ_[p]) * Q p (v r)) =
      ∏ r, expSubst (R p a (v r)) ^ m r := by
  rw [mul_sum,expSubst_sum (fun i => by simp)]
  exact prod_congr rfl fun r _ => by rw [mul_left_comm, R, exp_nat (by simp)]

omit [PrimeSevenModEight d] in
theorem theta_factor (v : I → Fin n → valRingCp p) (m : I → ℕ) :
    D.thetaProd (fun r => vec (v r)) m =
      expSubst (C (leading D p / p) * ∑ r, (m r : PS n ℂ_[p]) * Q p (v r)) *
        ∏ r, CMForm.G D (v r) ^ m r := by
  rw [exp_sum,← prod_mul_distrib,CMLattice.thetaProd]
  apply prod_congr rfl
  intro r _
  rw [← mul_pow,CMForm.G,mul_left_comm,show R p (-leading D p) (v r) =
    -R p (leading D p) (v r) by rw [R,R,neg_div,map_neg,neg_mul],
    exp_cancel (R_zero ..),mul_one]
  rfl

omit [PrimeSevenModEight d] in
theorem normalized (P : Equiv.Perm (Fin n)) (v : I → Fin n → valRingCp p) (m : I → ℕ)
    (U : (valRingCp p)ˣ) :
    D.thetaProd (fun r => vec (v r)) m =
      couplingExp p P (leading D p * U.val.val / p) *
        (expSubst (Frame.diff p P v m U.val (leading D p)) * ∏ r, CMForm.G D (v r) ^ m r) := by
  let A : PS n ℂ_[p] := C (leading D p / p)
  let B := C U.val.val * Frame.gamma p P
  have hB : constantCoeff (A*B) = 0 := by simp [B,Frame.gamma]
  have hg : couplingExp p P (leading D p * U.val.val / p) = expSubst (A*B) := by
    rw [← exp_gamma (Fact.out : p.Prime).pos]
    unfold A B
    rw [← mul_assoc, ← map_mul (C : ℂ_[p] →+* PS n ℂ_[p]),div_mul_eq_mul_div]
  rw [theta_factor,hg,← mul_assoc,← expSubst_add _ hB (Frame.zero_diff _),
    Frame.diff,Frame.map_error]
  unfold A B
  rw [← mul_add,add_sub_cancel]

/-- Equality up to a series with constant term one and coefficients integral
on the whole requested box. -/
theorem factor (hp : 2 < p) (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    (hf : Frame.Condition p P v m U.val) :
    ∃ V : PS n ℂ_[p], Bound (valRingCp p) ν V ∧ constantCoeff V = 1 ∧
      D.thetaProd (fun r => vec (v r)) m =
        couplingExp p P (leading D p * U.val.val / p) * V := by
  have hs : Safe (valRingCp p) ν (Frame.diff p P v m U.val (leading D p)) := by
    rw [Frame.diff,Frame.map_error]
    exact Frame.safe (Fact.out : p.Prime) hν (CMForm.leading_mem D hi) hf
  refine ⟨_,hs.bound.mul (Bound.prod _ fun r => (CMForm.integral D hp hi hν (v r)).pow (m r)),
    ?_, normalized D P v m U⟩
  simp [cc_exp hs.zero,map_prod,CMForm.G_one]

/-- Exact derivative ideal. The inputs are a normalized CM lattice, an inert
odd prime, integral forms with a frame congruence modulo p, and coordinate
orders below p². All integral formal parameter multipliers are allowed. -/
theorem image (hp : 2 < p) (hi : chiK d p = -1) (hν : ∀ i, ν i < p*p)
    (hf : Frame.Condition p P v m U.val) (t : ℂ_[p]) :
    (∃ H ∈ D.multiSeriesRing (fun r => vec (v r)),
      MvPolynomial.jetPairing (MvPolynomial.monomial (idx ν) 1)
        (D.thetaProd (fun r => vec (v r)) m * H) = t) ↔
    ∃ r : valRingCp p, t = (p : ℂ_[p]) ^ score p P ν * r.val := by
  obtain ⟨V,hV,h0,he⟩ := factor D hp hi hν hf
  let a : valRingCp p := ⟨leading D p, CMForm.leading_mem D hi⟩
  have ha : IsUnit a := isUnit_integer_iff_norm_eq_one.mpr (leading_norm D hi)
  have eq : (valRingCp p).subtype (ha.unit * U).val = leading D p * U.val.val := by
    rw [Units.val_mul,ha.unit_spec,map_mul]; rfl
  rw [← eq] at he
  have hspan := CMParameters.spans D hi hν
    (μ := fun r => vec (v r)) (fun r i => (v r i).property) (Frame.inverse hf)
  simp only [pairing]
  exact BoxSpan.image (Fact.out : p.Prime) hν P (ha.unit * U) hspan hV h0 he t

end CMImage

#print axioms CMImage.factor
#print axioms CMImage.image
