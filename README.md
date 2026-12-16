# Absolute shtuki

What would an absolute shtuka over the integers have to remember about differentiation at a prime?

This research notebook studies that question through the Frobenius action and theta derivatives in the [Lean formalization of the Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e). The working hypothesis is that the orders of differentiation available at each embedding must be shared across the Frobenius terms that meet there.

**Status · 16 December 2026.** Lean proves the [exact local derivative image](CMImage.lean) and the [criterion for equality of the two local lattices](CMCriterion.lean) under the hypotheses below. This AI-assisted project welcomes independent review. Originality, the restriction to global sections and a global construction of absolute shtuki remain open.

## Why would this matter?

**Rearranging the same eight tickets can change the answer.** Imagine four people sitting in a circle. Two have three tickets each. The other two have one apiece. A move costs three of your own tickets and one from the person on your right. Each ticket can be spent only once.

* **Side by side**, the two people with three tickets compete for one of those tickets. Only one can move.
* **Opposite each other**, each can take a ticket from a different neighbor. Both can move.

The tickets represent how many times we differentiate a function in each of four directions. In the first arrangement, every allowed calculation gives a result divisible by 3. In the second, some results escape that factor. We checked this with the very same function, changing only which directions get the extra derivatives.

One estimate in the source proof gives the same score in both cases. It provides a lower bound. The local theorem gives the **exact amount of divisibility guaranteed across all allowed results** in this model. It accounts for two directions competing for the same ticket.

This gives researchers a local test for proposed theories of absolute shtuki, geometric objects that might explain patterns in the arithmetic of primes. A theory meant to recover these calculations must retain enough information to tell the two arrangements apart. The example gives a specific prediction to check while the larger construction and the question of originality remain open.

## The mathematical test case

At the inert prime 3, take four embeddings in a Frobenius cycle. Each term uses three derivatives at its source and one at its destination. Count how many groups of three each person starts with, add those counts, then subtract the maximum number of moves. The result is the number of guaranteed factors of 3.

| Orders around the cycle | Prime sum | Minimum 3-adic valuation of the jet |
| --- | ---: | ---: |
| (3, 3, 1, 1) | 0 | 1 |
| (3, 1, 3, 1) | 0 | 0 |
| (3, 3, 3, 3) | 0 | 2 |
| (4, 4, 4, 4) | 0 | 0 |

For the first two rows, the same [CM curve and parameter multiplier](inert-jets.md#the-same-orders-in-a-different-arrangement) give derivatives of $-41\,136\,291\,840$ and $4\,721\,728\,000$. The first is divisible by 3 exactly once. The second is a unit at 3. [CMFourCycle.seats](CMFourCycle.lean) proves the first two image formulas for the full local CM lattice at every odd inert prime satisfying the frame hypotheses, with orders $(p,p,1,1)$ and $(p,1,p,1)$. [FourCycle.lean](FourCycle.lean) proves all four predictions for the normalized finite formula. [verify_jets.py](verify_jets.py) checks the curve directly. These examples use freely chosen orders outside the global weight assumptions of the source estimates.

## Read the research

1. [What the Lean proof of RH suggests about absolute shtuki](absolute-shtuki.md) traces the local weights to Frobenius and proposes a model over Fontaine’s period ring.
2. [An integral test for absolute shtuki](inert-jets.md) compares that model with actual theta jets. It gives an exact formula when each order is below $p^2$ and a lower bound in higher degrees.
3. [Verifying the integral theta-jet formula](verification.md) gives a second proof using just two variables for the denominator calculation. It also proves that extending the formula to orders $(p^2,1)$ on distinct neighbors gives a wrong answer.
4. [When does the theta lattice equal the exponential lattice?](lattice-audit.md) shows that the frame congruence modulo $p$ is necessary and sufficient for the local lattice identity. In a two-variable example at 5, agreement only in the residue field lets the minimum valuation fall from $1$ to $1/2$.

The [research log](RESEARCH_LOG.md) tracks the evidence, limitations, and open questions, including the Hecke operator on the global source lattice.

## Reproduce the examples

Use Python 3.10 or later with the standard library. Run these commands from the repository root, or run `make check`.

```sh
python3 check_couplings.py
python3 integral_jets.py
python3 verify_jets.py
python3 check_binary.py
python3 audit_lattice.py
```

The first script checks the Frobenius pairings. The second prints exact rational predictions and section valuations. The third compares predictions with independently computed derivatives. It covers all 6,561 orders in the first range at 3, and separately 3,060 orders of total degree at most 14 at each of 3 and 13. The samples overlap. The fourth script checks 29,267 binary coefficients at 3, 5 and 13, a separate two-cycle at 5, and a counterexample to extending the cutoff at 3.

The fifth script builds the theta coefficients from the duplication law. It checks the corrected section and parameter in eight variables at 3 and four at 5 by permutation symmetry, and computes the counterexample over $\mathbb Q(\sqrt5)$.

## Reproduce the Lean proofs

Use the toolchain in [lean-toolchain](lean-toolchain), currently Lean 4.37.0-rc1. The local result has two entry points.

| Theorem | What Lean checks |
| --- | --- |
| [CMImage.image](CMImage.lean) | An ordinary derivative value is attainable exactly when it is an integral multiple of $p^{s-M}$. The inputs are a normalized CM lattice, an inert odd prime, integral forms, a permutation, a unit, the frame congruence modulo $p$, and orders $0\le\nu_i<p^2$. |
| [CMCriterion.criterion](CMCriterion.lean) | The frame congruence is equivalent to equality of the full theta and exponential lattices in this box. Testing the theta product with multiplier one suffices. |

The forms are indexed by a finite type and the variables by `Fin n`. [Frame.Condition](Frame.lean) expresses the polynomial congruence by divisibility by the constant series $p$ over the valuation ring. [SeriesImage.score](SeriesImage.lean) computes $s-M$ over the actual feasible vectors. The theorem uses the upstream `CMLattice.thetaProd`, `CMLattice.multiSeriesRing` and `MvPolynomial.jetPairing`. The proof derives the left inverse, the correction of the theta product, the factorial weights, and attainment of every multiple. The [direct all-variable proof](lattice-audit.md#a-direct-proof-in-all-variables) explains the main integrality argument.

From a fresh checkout, run the following with Git, Make, Python 3, and Lean available. The two workspaces share a Mathlib revision. The upstream cache also supplies Tau Ceti and the CM modules. Allow space for both dependency trees.

```sh
lake exe cache get
git clone https://github.com/leanprover-community/riemann-hypothesis .lake/packages/GRH
(
  cd .lake/packages/GRH
  git checkout --detach d2b019fd1a88c07003e3c33d0c2e890bf5d7190e
  lake exe cache get
  lake build
)
make check-cm
```

An existing build of that revision works with `make check-cm GRH=/path/to/riemann-hypothesis`. The target checks the upstream revision and tracked source changes, builds the Mathlib modules, compiles the local CM modules in a temporary directory, and replays the local declarations using `leanchecker`. It replays the CM modules one at a time to limit memory use. The two main results print only `propext`, `Classical.choice`, and `Quot.sound`. The replay trusts the imported dependencies. The project has not independently verified the entire upstream RH development.

Two smaller checks are available separately.

* `make check-mathlib` builds and replays the Mathlib portion, including the exponential image, coefficient lifting and the polynomial test. It needs the root Mathlib cache only.
* `make check-lean FRESH=1` replays the seven standard-library modules including their imports. These include [ExactJets](ExactJets.lean), [FourCycle](FourCycle.lean), and the auxiliary proofs [BinaryCancellation](BinaryCancellation.lean), [LiftCongruence](LiftCongruence.lean), [Polarization](Polarization.lean), [ParameterSpan](ParameterSpan.lean) and [CoefficientDescent](CoefficientDescent.lean).

For offline reading, `make html` builds all four notes with MathML using Make, sed, and Pandoc (tested with Pandoc 3.12.1). The Markdown files are the sources.

Corrections and counterexamples are welcome in [Issues](https://github.com/amit777/shtuki/issues). Please identify the note and section, and include the prime and derivative orders for computational examples.
