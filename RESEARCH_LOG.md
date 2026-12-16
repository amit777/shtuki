# Research log

Entries record what changed, how it was checked, and where the argument stops. The source links in each note pin the Lean revision used for that analysis.

## 2026-12-12 · Frobenius and multiplicity

**Question.** Can one recover the prime weights and theta couplings from a single Frobenius action?

**Source analysis.** [Note 1](absolute-shtuki.md) traces the partner permutation, height-two formal group, and divisibility estimates through the [original submission](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005) and [readable revision](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e). The project inspected the sources without rebuilding them.

**Proposed interpretation.** Keeping the two conjugate orientations and averaging over inertia recovers the split, inert, and ramified weights. In the inert case a pairing of Frobenius iterates gives the reduced couplings. Replacing the generator of Fontaine’s kernel by the scalar $p$ preserves the crystalline determinant and the normalized couplings. This leaves the position of the modification undetermined.

**Finite check.** [check_couplings.py](check_couplings.py) compared 1,100 monomials and checked their gradients. It checked signed transitions and inertia averaging through exponent 9 for 11 inert primes, 9 split primes, and the ramified prime 9239.

## 2026-12-12 · Integral jets at inert primes

**Question.** Can the period-ring comparison distinguish the two candidate ideals and predict a jet valuation computed from the curve?

**Argument under review.** [Note 2](inert-jets.md) obtains the degree $[y/p^e-w]_+$ from inverse Frobenius translates of Fontaine’s kernel. The alternative ideal $(p)$ loses the decay in $e$. For a single isolated pair in the first range, the predicted jet valuation is the floor of the first comparison degree. When pairs share embeddings, the proposed formula imposes one constraint per embedding.

**Evidence.** [integral_jets.py](integral_jets.py) computes derivatives on the curve $Y^2=X^3-35X-98$. [verify_jets.py](verify_jets.py) checks the following samples using exact arithmetic.

| Sample | Outcome |
| --- | --- |
| Each of four orders from 0 through 8 at 3 | All 6,561 agree with the proposed formula using minima over lower theta coefficients. |
| Total order at most 14 at 3 | All 2,556 in range agree by direct parameter enumeration. Across all 3,060 orders the rounded general bound falls short by one in 517 cases. |
| Total order at most 14 at 13 | All 3,060 orders agree by direct parameter enumeration. This covers only part of the first range. |
| Third Frobenius iterate at 3 | Orders (27, 0, 0, 1), (54, 0, 0, 2), and (81, 0, 0, 3) give valuations 9, 18, and 28. |

**Limitation.** The local parameter ring allows more multipliers than a prescribed global source space might allow. Local tests alone cannot determine the index loss at exceptional primes.

## 2026-12-12 · Verification and the first excluded order

**Result.** The [second proof](verification.md) derives the same image ideal for every coordinate below $p^2$. A single even coefficient of the theta addition identity controls all potentially nonintegral terms of the binary correction. For an isolated pair of distinct neighbors at $(p^2,1)$ the valuation is $p$. Extending the formula would give $p-1$.

**Checks.** [BinaryCancellation.lean](BinaryCancellation.lean) checks the cleared factorials and the cancellation implication modulo $p$. [ExactJets.lean](ExactJets.lean) proves the precise image of the finite convolution including attainment. Both passed kernel replay with Lean 4.37.0-rc1. The CM reduction is a written proof. [check_binary.py](check_binary.py) checked 29,267 binary coefficients, all 625 first-range orders of a two-cycle at 5, and valuation 3 at $(9,1,0,0)$ at 3.

**Priority.** The [original Lean submission](https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/IncomingBounds/IncomingBound.lean#L12-L28) already contains the real flow constraints. [Shtuka Observatory](https://github.com/cole-dexter/absolute-shtuka/blob/be393862feac6c927245c8c6792c39dba7e68ac8/COUPLED-DERIVATIVES.md#L56-L89) derives the two-place optimization for a different space of multipliers. The present verification concerns the integral parameter lattice. Priority for that formula has not been established.

## 2026-12-12 · Audit of the local lattice

**Result.** [Note 4](lattice-audit.md) proves that for a fixed permutation and unit, the lattice identity in Note 3 is equivalent to the frame congruence modulo $p$. The congruence implies the left inverse. The converse follows in degree $p+1$ without the binary argument.

**Counterexample.** Shearing the two-cycle at 5 by $\sqrt5$ preserves both the integral left inverse and the residue-field frame. The sixth derivative along the second coordinate has valuation $1/2$ and attains the minimum. Replacing the original congruence by residue-field agreement would predict $1$.

**Shorter proof.** Splitting $X$ into $X+TX$ forces a hypothetical first nonintegral coefficient to have both exponents at most $p$. The known integrality through total degree $p^2-1$ after correction rules this out. [CoefficientDescent.lean](CoefficientDescent.lean) checks this induction under the split coefficient equations and an interior binomial unit hypothesis.

**Checks.** [audit_lattice.py](audit_lattice.py) recomputed the theta coefficients from duplication. For each of the corrected section and the parameter it checked 33,345 index orbits across the eight-variable box at 3 and the four-variable box at 5. All passed. Both deliberate coefficient errors were detected at both primes. [LiftCongruence.lean](LiftCongruence.lean), [Polarization.lean](Polarization.lean) and [ParameterSpan.lean](ParameterSpan.lean) check further abstract steps. All six local modules passed fresh kernel replay. This was an internal audit.

## 2026-12-12 · Rescaling over the p-adic numbers and a four-seat test

**A comparison with the same total order.** Put the orders $(p,p,1,1)$ around a four-cycle, then swap the middle two. Both prime sums vanish. The first image is $p\mathcal O$ and the second is $\mathcal O$ under the hypotheses of Note 2. [FourCycle.lean](FourCycle.lean) proves both images for the normalized convolution. The [curve computation](inert-jets.md#the-same-orders-in-a-different-arrangement) checks the minima directly at 3 and 13. The same multiplier $1+b_3^2$ attains both minima at both primes.

**Formal progress.** [Rescaling.lean](Rescaling.lean) proves the binomial unit condition and derives the coefficient equations assumed by [CoefficientDescent.lean](CoefficientDescent.lean) from a rescaling identity for Mathlib power series. [PadicRescaling.lean](PadicRescaling.lean) applies the criterion to the norm unit ball in $\mathbb C_p$. The declarations in all nine local modules passed kernel replay. The Mathlib imports were taken from the pinned dependency cache.

**Scope.** The corrected CM series must still be shown in Lean to satisfy the symmetry, rescaling and low-degree hypotheses. The calculation tests a local feature that a proposed geometric theory could explain. It leaves originality and the global construction open.

## 2026-12-16 · Complete local proof in Lean

**Exact image.** [CMImage.image](CMImage.lean) proves that the derivative values of the upstream CM theta product with arbitrary integral parameter multipliers form precisely $p^{s-M}\mathcal O$. It starts with an odd inert prime, integral forms satisfying the frame congruence, and orders below $p^2$ in each coordinate. A single upper bound on total order would miss part of the theorem. Each multiple is attained.

**Frame equivalence.** [CMCriterion.criterion](CMCriterion.lean) proves the equivalence between the frame congruence modulo $(p)$ and equality of the full coefficient lattices. [CMCriterion.necessary](CMCriterion.lean) only needs membership of the single theta product. [FrameInverse.lean](FrameInverse.lean) derives an integral left inverse. Agreement of individual jet ideals alone is a different condition.

**Proof method.** The [all-variable argument](lattice-audit.md#a-direct-proof-in-all-variables) uses the parallelogram identity of the corrected theta family up to an integral factor. A first bad coefficient would make a high-degree monomial quadratic over the infinite residue field. Three distinct coordinates contradict the identity directly. With two, an interior binomial coefficient gives the contradiction. This uses the binomial lemma from the earlier work and bypasses the auxiliary rescaling identity in the binary proof.

**Four seats.** [CMFourCycle.seats](CMFourCycle.lean) specializes the exact image to $(p,p,1,1)$ and $(p,1,p,1)$ for the same CM lattice and cyclic frame. The first image is $p\mathcal O$ and the second is $\mathcal O$.

**Checks.** `make check` repeated the exact arithmetic tests. `make check-lean FRESH=1` and `make check-cm` together cover 26 distinct local Lean modules. The CM modules replay serially to limit memory use. The main theorems report only `propext`, `Classical.choice` and `Quot.sound`. See [reproduction instructions](README.md#reproduce-the-lean-proofs). The CM build used cached dependencies for [upstream revision d2b019f](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e) and replayed local declarations against those imports. The proof concerns the local theorem. The upstream RH proof was not independently replayed.

**Scope.** The existence of the prescribed frame in a global application, the image obtained by restricting the multiplier space to global sections, and the geometric interpretation require separate arguments. No claim of priority follows from the kernel check.

## Open questions

- [ ] **Source lattice.** Identify which integral multipliers arise from allowed sections. Compute the elementary divisors of the scaled Hecke operator in a small example and compare them with the index allowed in [MarkOperator](https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Divisibility/MarkOperator.lean#L14-L53).
- [ ] **Proof review.** Seek independent review of the statement, its interpretation and its relation to earlier results. Verify the global application of the frame hypotheses separately.
- [ ] **Higher orders.** Explain when the integral factor changes the lower bound, starting with the order (0, 0, 0, 8) at 3.
- [ ] **Global compatibility.** Test the comparison at ramified primes and across levels, then identify what additional data would supply the Archimedean metric.
