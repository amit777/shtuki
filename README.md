# Absolute shtuki

What would an absolute shtuka over the integers have to remember about differentiation at a prime?

This research notebook studies that question through the Frobenius action and theta derivatives in the [Lean formalization of the Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e). The working hypothesis is that the orders of differentiation available at each embedding must be shared across the Frobenius terms that meet there.

**Status** · Exploratory, AI-assisted research. The notes distinguish the upstream Lean declarations from the mathematical arguments and finite computations developed here. The exact local formula has several written arguments and a partial Lean formalization. Independent review is welcome. A global construction of absolute shtuki remains open.

## Why would this matter?

**Rearranging the same eight tickets can change the answer.** Imagine four people sitting in a circle. Two have three tickets each. The other two have one apiece. A move costs three of your own tickets and one from the person on your right. Each ticket can be spent only once.

* **Side by side**, the two people with three tickets compete for one of those tickets. Only one can move.
* **Opposite each other**, each can take a ticket from a different neighbor. Both can move.

The tickets represent how many times we differentiate a function in each of four directions. In the first arrangement, every allowed calculation gives a result divisible by 3. In the second, some results escape that factor. We checked this with the very same function, changing only which directions get the extra derivatives.

One estimate in the source proof gives the same score in both cases. It provides a lower bound. Our proposed rule predicts the **exact amount of divisibility guaranteed across all allowed results** in this local model. It accounts for two directions competing for the same ticket.

If confirmed, this gives researchers a test for proposed theories of absolute shtuki, geometric objects that might explain patterns in the arithmetic of primes. A theory meant to recover these calculations must retain enough information to tell the two arrangements apart. The example gives a specific prediction to check while the larger construction and the question of originality remain open.

## The mathematical test case

At the inert prime 3, take four embeddings in a Frobenius cycle. Each term uses three derivatives at its source and one at its destination. Count how many groups of three each person starts with, add those counts, then subtract the maximum number of moves. The result is the number of guaranteed factors of 3.

| Orders around the cycle | Prime sum | Minimum 3-adic valuation of the jet |
| --- | ---: | ---: |
| (3, 3, 1, 1) | 0 | 1 |
| (3, 1, 3, 1) | 0 | 0 |
| (3, 3, 3, 3) | 0 | 2 |
| (4, 4, 4, 4) | 0 | 0 |

For the first two rows, the same [CM curve and parameter multiplier](inert-jets.md#the-same-orders-in-a-different-arrangement) give derivatives of $-41\,136\,291\,840$ and $4\,721\,728\,000$. The first is divisible by 3 exactly once. The second is a unit at 3. [FourCycle.lean](FourCycle.lean) proves all four predictions for the normalized finite formula. [verify_jets.py](verify_jets.py) checks the curve directly. These examples use freely chosen orders outside the global weight assumptions of the source estimates.

## Read the research

1. [What the Lean proof of RH suggests about absolute shtuki](absolute-shtuki.md) traces the local weights to Frobenius and proposes a model over Fontaine’s period ring.
2. [An integral test for absolute shtuki](inert-jets.md) compares that model with actual theta jets. It gives an exact formula when each order is below $p^2$ and a lower bound in higher degrees.
3. [Verifying the integral theta-jet formula](verification.md) gives a second proof using just two variables for the denominator calculation. It also proves that extending the formula to orders $(p^2,1)$ on distinct neighbors gives a wrong answer.
4. [When does the theta lattice equal the exponential lattice?](lattice-audit.md) shows that the frame congruence modulo $p$ is necessary and sufficient for the local lattice identity. In a two-variable example at 5, agreement only in the residue field lets the minimum valuation fall from $1$ to $1/2$.

The [research log](RESEARCH_LOG.md) tracks the evidence, limitations, and open questions, including the remaining formalization and the Hecke operator on the global source lattice.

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

Run `make check-lean` with the pinned Lean toolchain. It checks the [finite jet image](ExactJets.lean), [four-cycle cases](FourCycle.lean), [denominator cancellation](BinaryCancellation.lean), [polynomial congruence](LiftCongruence.lean), [polarization](Polarization.lean), [parameter spanning](ParameterSpan.lean), and [coefficient descent](CoefficientDescent.lean). It prints the axiom dependencies and replays all seven modules through Lean’s kernel. Use `make check-lean FRESH=1` to include imported declarations in the replay.

The Mathlib proofs use the same revision as the pinned RH source. To fetch the relevant precompiled dependencies and check the two additional modules, run

```sh
lake exe cache get Mathlib.Data.Nat.Choose.Lucas Mathlib.RingTheory.PowerSeries.Basic Mathlib.RingTheory.LocalRing.ResidueField.Basic Mathlib.NumberTheory.Padics.Complex Mathlib.RingTheory.Valuation.ValuationRing
make check-mathlib
```

[Rescaling.lean](Rescaling.lean) derives the coefficient equations from a formal series identity and supplies the binomial units. [PadicRescaling.lean](PadicRescaling.lean) specializes the result to $\mathbb C_p$. The kernel replays the local declarations against the imported Mathlib environment. The [remaining argument](lattice-audit.md#6-what-remains-to-verify) includes proving the rescaling identity for the corrected CM theta series in Lean.

For offline reading, `make html` builds all four notes with MathML using Make, sed, and Pandoc (tested with Pandoc 3.12.1). The Markdown files are the sources.

Corrections and counterexamples are welcome in [Issues](https://github.com/amit777/shtuki/issues). Please identify the note and section, and include the prime and derivative orders for computational examples.
