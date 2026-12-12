---
title: "What the Lean proof of RH suggests about absolute shtuki"
date: "12 December 2026"
---

**The strongest clue is a rule for measuring multiplicity.** A prime moves a complex embedding to another embedding. Whenever the move changes the chosen complex orientation, the proof compares two orders of differentiation. One can recover the entire local prime sum by measuring how much of a pulled-back ideal survives on a truncated disc. This gives a concrete requirement for a proposed geometry over $\mathrm{Spec}\,\mathbb Z$.

This note examines selected declarations in [the original submission][original] and the [Lean community's readable version][readable] at the linked revisions. The analysis uses the Lean source without rebuilding it. Sections 2–4 develop interpretations and a proposed local model. The search for an explicit definition of absolute shtuki did not find one in either source tree or in the [separate December archive][dec]. The latter has 41 statements with proof placeholders. [Scholze's explanation][mo] identifies the intended goal with shtukas over $\mathrm{Spec}\,\mathbb Z$ and cautions that the key definition in the announcement might be something else.

## 1. What the proof needs

Consider a grid indexed by primes. The entry at $(p,\ell)$ is multiplication by $p$ modulo $\ell$. For $p\ne\ell$ this is exactly [arithmetic Frobenius][cyclo] on the $\ell$-th roots of unity after writing a root as $\zeta_\ell^x$. On the diagonal, $X^p-1=(X-1)^p$ in characteristic $p$. There is [only one geometric point][roots], but its coordinate ring has length $p$. The zero in the grid hides a nonreduced scheme.

There is a separate way to see multiplicity in the grid. Iterate the scalar map on the $\ell$-adic integers, giving multiplication by $p^m$. The cokernel has length zero away from $p=\ell$ and length $m$ on the diagonal. Reducing modulo $\ell$ would make every positive $m$ look the same. That lost information is the starting point.

[Alpöge's account, pp. 1 and 3–4][remark] identifies the problem as finding the analogue of high-order vanishing in Stepanov's method. The proof obtains multiplicity from a chain of $m$ theta lifts. Two different integers appear here. The chain length $m$ is chosen between $\sqrt{x}$ and $2\sqrt{x}$, while the exponent $e$ below indexes a prime power $p^e$.

* **Local calculation.** In the [original `PlaceTie.frob`][tie] and its [construction][pins], taking a $p$-th power at an inert prime agrees modulo the prime with passing to the conjugate of a specified partner embedding. The [original height-two calculation][honda] uses a Frobenius square. In the rewrite, [`ThetaProducts`][partners] gives the embedding congruence explicitly, and [`FormalParameter`][param] gives the integral series for multiplication by $p$ at an inert prime.
* **Quantitative calculation.** [`localPrimeSum` and `gain`][measures] turn this action into a target for divisibility. [`exists_colengthDvd_gaugeLe_compositeLift`][loss] proves a lower bound after allowing losses and restricting to a submodule of controlled index. A complementary [sharpness theorem][sharp] finds a coefficient with an upper bound on its valuation up to an additional factor, under its own degree hypotheses. These are bounds, and individual valuations can vary.
* **Global calculation.** [`mem_integralVectors_targetLattice`][integral] tests integrality at $\ell$ by requiring all allowed twisted lifts to be integral there. The [twisted lattice][twist] also carries a positive definite Gram matrix. Comparing upper and lower estimates on the same covolume, with the index correction, gives [`star_inequality`][star], $m\,\mathrm{rem}\le f a(\log b)^5$. Here $\mathrm{rem}$ is the aggregate prime-sum error and $f$ counts infinite places. The multiplier $m$ supplies the square-root saving in the [one-sided bound][one], which leads to [RH][rh]. It is a determinant argument. The code does not identify the zeros with eigenvalues of a global Frobenius.

## 2. One operator explains all three local weights

Fix the proof's auxiliary fields $K=\mathbb Q(\sqrt{-d})$ and $E=K(\zeta_{q_1})$. The infinite places are labelled by $\tau\in(\mathbb Z/q_1)^\times$. Write $\chi$ for the quadratic character of $K$, $\kappa$ for the place weights and $[u]_+=\max(u,0)$. For $p\nmid q_1$ the [Lean definition][measures] can be written

$$
s_p(y,\tau)=\sum_{e\ge1}
\frac{1-\chi(p)^e}{2}
\left[\frac{y}{p^e}-\kappa(-p^e\tau)\right]_+ .
$$

The [local-to-global equality][sum] sums $2\log(p)\,s_p(y,\tau)$ over primes for $y\le a$. Primes dividing $q_1$ [split in $K$][qsplit] and contribute zero. The labels $\tau$ index places of an auxiliary field. The second prime $\ell$ in the grid plays a different role, as a coefficient prime.

Here is a way to derive both the minus sign in the partner and the factor in front. Label the embeddings of $E$ by $(\tau,s)$, where $s=\pm1$ specifies the image $s\sqrt{-d}$ and the root of unity goes to $\zeta_{q_1}^{s\tau}$. The two labels over $\tau$ are complex conjugates. On their rational permutation space let $P_-$ project to the negative labels. Let $T_p$ be arithmetic Frobenius after averaging over inertia. This is the usual [inertia-invariants construction][artin] extended by zero on the complement.

For $p\nmid q_1d$, the [Frobenius computed in Lean][frob] sends

$$
(\tau,s)\longmapsto(\chi(p)p\tau,\chi(p)s).
$$

Indeed, Frobenius raises the [root of unity to its $p$-th power][cyclo] and acts by $\chi(p)$ on $\sqrt{-d}$. After $e$ steps starting on the positive side, the cyclotomic exponent is $p^e\tau$. If we land on the negative side its label must be $-p^e\tau$.

| Prime in $K$ | Exponents reaching the negative side | Weight |
|:--|:--|:--|
| Split | None | $0$ |
| Inert | Odd $e$ | $1$ |
| Ramified, $p=d$ | Every $e\ge1$ | $1/2$ |

At $d$ the cyclotomic extension is unramified since $d\nmid q_1$. Inertia fixes the root of unity while interchanging the two choices for $\sqrt{-d}$, so its average puts half the mass on either choice. This average is idempotent. The weight stays $1/2$ even after many steps. Thus, for basis vectors $b_{\tau,s}$, in all three cases

$$
P_- T_p^e b_{\tau,+}
=\frac{1-\chi(p)^e}{2}\, b_{-p^e\tau,-}.
$$

This is a reformulation of the local weights. It uses one Galois representation for all good primes at a fixed auxiliary level. The projection depends on the chosen complex orientation, and the auxiliary field varies in the proof.

### The order comparison is a length

Take an integer $y\ge0$, as in the orders used for the gain. Attach a formal disc to each label over a field $k$ of characteristic $p$. For the move to the partner let the target parameter pull back by $t'\mapsto t^{p^e}$. With $w=\kappa(-p^e\tau)$, pull back the ideal $(t'^w)$ and take its image in $k[[t]]/(t^y)$. Then

$$
\frac{1}{p^e}\,\mathrm{length}
\left(\frac{(t^{p^e w})+(t^y)}{(t^y)}\right)
=\frac{\max(y-p^e w,0)}{p^e}
=\left[\frac y{p^e}-w\right]_+ .
$$

The surviving monomials have degrees $p^e w$ through $y-1$. Weight their normalized count by the negative-side coefficient above and sum over $e$. This recovers $s_p$ exactly. These discs model orders of jets. Identifying them with an actual arithmetic diagonal would require a further comparison theorem.

**Example.** Take $q_0=18480$, $d=9239$ and $p=23$ inert. Project the unit labels to the quotient modulo $5$. Multiplication by $-23$ cycles through $1,2,4,3,1$. Starting on the positive side, the first and third steps reach the negative side at $2$ and $3$. For illustrative orders $y=100,w=3$, the first step leaves $t^{69},\ldots,t^{99}$, giving $31/23$. A third step with the same $w$ leaves nothing. The small orders illustrate the formula independently of the large-scale hypotheses.

## 3. A Frobenius pairing hidden in the derivatives

The same movement of labels occurs inside the theta functions. At an inert prime put $u=-p\bmod q_1$. Work over the residue field on formal variables $z_\tau$, suppressing a repeated coordinate index. Define the additive map $F$ by $(Fz)_{u\tau}=z_\tau^p$. For odd $e$, $u^e=-p^e$. Hence the [coupling][coupling] in the theta normal form is

$$
\Gamma_e(z)=\sum_\tau z_\tau^{p^e}z_{-p^e\tau}
=\langle F^e z,z\rangle ,
$$

with the ordinary bilinear dot product. There is a useful detail inside [the proof of `exists_exponent_tsum`][unit]. Its inert branch chooses **one and the same unit** $\lambda$ for every $(e,j)$, although the theorem statement only requires certain coefficients to be units. [`exists_hasNormalForm`][normal] carries that choice to the product. Reduce the integral coupling sum modulo the maximal ideal and divide by $\bar\lambda$. Call the result $H$. This normalization applies to the coupling sum inside the exponent, before the separate scaling factor.

$$
H=\sum_{e\ \mathrm{odd},\,e\ge1}\sum_{j\ge0}\Gamma_e^{p^j}.
$$

**Pairing calculation.** Put $Y=\sum_{r\ge0}F^{2r}z$. These series make sense formally because the degrees grow. Then

$$
Y-F^2Y=z,\qquad H=\langle FY,Y\rangle,\qquad
\nabla H=FY .
$$

To prove the middle identity, expand the pairing. Each term has one odd iterate and one even iterate. Subtract the smaller index $j$ from both. The difference is an odd $e$, and removing those $j$ common steps takes out a $p^j$-th power because the permutation preserves the dot product. Every $(e,j)$ occurs once. For the gradient, $dY=dz$ and $d(FY)=0$ in characteristic $p$. This agrees with the [coefficient-level derivative lemmas][grad].

In particular $G=\nabla H$ satisfies $G-F^2G=Fz$. **All the inert couplings are generated by one step.** One still needs the integral structure and the place weights to recover their cost. A formal change of variables alone cannot establish those bounds.

## 4. A local model and a way to rule out false positives

The two orientations suggest a local test with two coordinates per place. For a prime $p$ the proof's [period ring][xi] has $A_{\mathrm{inf}}=W(\mathcal O_{\mathbb C_p^\flat})$, Witt Frobenius $\varphi$ and a generator $\xi$ of the kernel of Fontaine's map to $\mathcal O_{\mathbb C_p}$. The [cyclotomic choice of $\xi$][xisum] maps to $p$ in the Witt vectors of the residue field, since the $p$ summands each map to $1$.

**Proposed local comparison at an inert prime.** On a free $A_{\mathrm{inf}}$-module with basis $b_{\tau,+},b_{\tau,-}$ take the $\varphi$-semilinear map

$$
\Phi b_{\tau,+}=b_{u\tau,-},\qquad
\Phi b_{\tau,-}=-\xi b_{u\tau,+}.
$$

Its linearization is invertible after inverting $\xi$. After reordering the outputs it has blocks $\left(\begin{smallmatrix}0&-\xi\\1&0\end{smallmatrix}\right)$, each of determinant $\xi$ and cokernel $A_{\mathrm{inf}}/(\xi)$. On the crystalline specialization each block has determinant $p$. That recovers the scalar in the grid on a determinant line while retaining two coordinates before taking the determinant. The sign is a choice of convention in this model.

There is a check stronger than matching the determinant. For $e=2h+1$,

$$
\Phi^{2h+1} b_{\tau,+}
=(-1)^h\left(\prod_{j=0}^{h-1}\varphi^{2j+1}(\xi)\right)
 b_{u^{2h+1}\tau,-}.
$$

This follows by taking two more steps and applying semilinearity. Remove the displayed common scalar **before** passing to the residue field. The normalized map on coefficients is $F^{2h+1}$, which recovers precisely the operator paired with $z$ in $\Gamma_{2h+1}$. Even steps stay on the starting side.

**Why this falls short.** Replace $\xi$ in the construction by $p$. All the normalized odd iterates and the crystalline determinant are unchanged. Yet the new cokernel is supported on $p=0$, while the original one lives on $\xi=0$. Fontaine's map sends $\xi$ to zero and $p$ to $p\ne0$. So neither the prime grid nor the reduced theta couplings can select the correct leg. The availability of $A_{\mathrm{inf}}$ in the library does not identify this model with the lattices of the proof.

**The [follow-up note](inert-jets.md)** studies an integral comparison at an inert prime. It constructs a filtered module of jets from the CM formal group and its theta section independently of the weights in the prime sum. The question is whether its Frobenius comparison gives the length in Section 2 for a single isolated pair and the valuation bounds of [`Count`][count] and [`BoundAttained`][sharp] when several pairs interact. One must account for the losses at [exceptional primes][mark]. Defining a filtration by the desired numerical answer would make this test circular.

A global theory would also have to relate the local comparisons as the field and level vary, supply the Archimedean metric behind the determinant estimate, and explain the common geometry carrying the diagonal. [Scholze, section 9 and Figure 2][rio] describe why this last requirement is substantial. The local construction above supplies a test case for that theory.

### Reproducing the checks

Run `python3 check_couplings.py` with the [companion script](check_couplings.py). On the quotient of place labels modulo $5$, the script checks the signed transitions and inertia averages through $e=9$ for 11 inert primes, 9 split primes and $d=9239$. It compares 1,100 monomials across the inert examples in the two expansions of $H$ and checks their formal gradients. These are finite checks of the algebra in this note. They do not test the conjectural integral comparison or replay the RH proof.

[original]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Main.lean
[readable]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/GUIDE.md
[dec]: https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/
[mo]: https://mathoverflow.net/questions/518553/would-a-shtuka-over-operatornamespec-bbb-z-prove-effective-results-in-numbe/519575#519575
[remark]: https://alpo.ge/remark.pdf
[tie]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AbelianVarietyTheory/Definitions/Jets/DepthNumbersThresholdEq.lean#L72-L81
[pins]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AbelianVarietyTheory/Proofs/JetHarmonics/RealPlacesMatchCmTypeFrobeniusOfParameters.lean#L15-L37
[honda]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoFormalGroupUnramifiedMultiplier.lean#L13-L31
[param]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/CM/FormalGroup/FormalParameter.lean#L204-L216
[partners]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/ThetaProducts.lean#L108-L147
[measures]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Size/PrimeMeasures.lean#L55-L81
[loss]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Divisibility/LocalDivisibility.lean#L505-L518
[sharp]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Sharpness/BoundAttained.lean#L524-L553
[integral]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/IntegralTargetForms.lean#L96-L105
[twist]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/Lattices/TwistedLattice.lean#L129-L180
[star]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/MainInequality.lean#L130-L168
[one]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/OneSidedBound.lean#L135-L185
[rh]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Main.lean#L8-L23
[qsplit]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Reduction/Data/FieldsAndPlaces.lean#L146-L156
[sum]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Size/Estimates.lean#L80-L102
[artin]: https://people.math.harvard.edu/~smarks/mod-forms-tutorial/mf-notes/galois-reps.pdf#page=14
[cyclo]: https://math.mit.edu/classes/18.785/2015fa/LectureNotes20.pdf#page=2
[frob]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Field/PrimeDecomposition.lean#L543-L553
[coupling]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Divisibility/NormalForm.lean#L49-L68
[unit]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/Exponent.lean#L709-L743
[normal]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/FormalGroup/ThetaProducts.lean#L459-L497
[grad]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Divisibility/NormalForm.lean#L262-L307
[xi]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L665-L676
[xisum]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/Lib/PadicHodge/PeriodRings/Ainf.lean#L219-L236
[count]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/Derivatives/Divisibility/Count.lean#L15-L43
[mark]: https://github.com/leanprover-community/riemann-hypothesis/blob/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e/src/New/UpperBound/Divisibility/MarkOperator.lean#L14-L53
[rio]: https://www.math.uni-bonn.de/people/scholze/Rio.pdf#page=21

[roots]: https://stacks.math.columbia.edu/tag/09HW
