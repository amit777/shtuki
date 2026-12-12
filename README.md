# Absolute shtuki

What would an absolute shtuka over the integers have to remember about differentiation at a prime?

This research notebook studies that question through the Frobenius action and theta derivatives in the [Lean formalization of the Riemann hypothesis](https://github.com/leanprover-community/riemann-hypothesis/tree/d2b019fd1a88c07003e3c33d0c2e890bf5d7190e). The working hypothesis is that the orders of differentiation available at each embedding must be shared across the Frobenius terms that meet there.

**Status** · Exploratory, AI-assisted research. The notes distinguish the upstream Lean declarations from the mathematical arguments and finite computations developed here. The exact local formula has several written arguments and a partial Lean formalization. Independent review is welcome. A global construction of absolute shtuki remains open.

## A test case

At the inert prime 3, take four embeddings in a Frobenius cycle. Each term uses three derivatives at its source and one at its destination. With exactly three derivatives at each embedding, two neighboring terms cannot both be used. Adding one derivative at every embedding allows all four terms to be used together.

| Orders around the cycle | Prime sum | Minimum 3-adic valuation of the jet |
| --- | ---: | ---: |
| (3, 3, 3, 3) | 0 | 2 |
| (4, 4, 4, 4) | 0 | 0 |

The prime sum agrees in both cases. Yet every jet in the first lattice at that order is divisible by 9, while the second admits a unit. [The calculation on a CM curve](inert-jets.md#5-independent-test-on-a-cm-curve) explains the distinction. These examples use freely chosen orders, outside the global weight assumptions of the Lean estimates.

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

Run `make check-lean` with the pinned Lean toolchain. It checks the [finite jet image](ExactJets.lean), [denominator cancellation](BinaryCancellation.lean), [polynomial congruence](LiftCongruence.lean), [polarization](Polarization.lean), [parameter spanning](ParameterSpan.lean), and [coefficient descent](CoefficientDescent.lean). It prints the axiom dependencies and replays all six modules through Lean’s kernel. Use `make check-lean FRESH=1` to include imported declarations in the replay. The argument connecting these lemmas to the CM theta lattice remains on paper.

For offline reading, `make html` builds all four notes with MathML using Make, sed, and Pandoc (tested with Pandoc 3.12.1). The Markdown files are the sources.

Corrections and counterexamples are welcome in [Issues](https://github.com/amit777/shtuki/issues). Please identify the note and section, and include the prime and derivative orders for computational examples.
