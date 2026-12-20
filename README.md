# A Dichotomy for Additive Estimation of Quantum Circuit Probabilities

**Chenghua Liu and Boning Meng**

[Paper (PDF)](Paper/additive-dichotomy.pdf) · [LaTeX source](Paper/additive-dichotomy.tex) · [Lean theorems](AdditiveDichotomyRebuild/NativeFiniteTowerAxiomCatalogue.lean) · [Formal scope](SCOPE.md) · [Build instructions](DEPENDENCIES.md)

The paper classifies the complexity of estimating the probability of a
specified outcome on any subset of a quantum circuit's output wires.
We fix a finite library of qubit gates with algebraic entries. Each gate
may act on any ordered tuple of distinct wires. Inputs and measurements
use the computational basis.

A randomized classical algorithm can estimate every such probability
to inverse-polynomial additive error in polynomial time if the library
satisfies at least one of three conditions.

* Every gate maps pure product states to pure product states.
* All gates are monomial in a common one-qubit basis.
* All gates are Clifford in a common one-qubit basis.

For every other library and any fixed $0<a<b<1$, distinguishing a
probability of at least $b$ from one of at most $a$ is BQP-complete.
This holds even for a single output wire. It also holds on $2m$ wires
when both the input and the output are fixed to $1^m0^m$, the string
of $m$ ones followed by $m$ zeros.

## What the Lean proofs cover

The [final module](AdditiveDichotomyRebuild/NativeFiniteTowerAxiomCatalogue.lean)
proves two results for algebraic gate libraries.

| Lean declaration | What it establishes |
| --- | --- |
| [`finite_tower_rigidity_with_axiom_catalogue`](AdditiveDichotomyRebuild/NativeFiniteTowerAxiomCatalogue.lean#L22) | If the projective group is finite at every circuit width, the library satisfies at least one of the three conditions above. |
| [`full_main_dichotomy`](AdditiveDichotomyRebuild/NativeFiniteTowerAxiomCatalogue.lean#L29) | The estimation and decision dichotomy for the absolute value of a transition amplitude and its square, with both input and output strings fully specified. |

The second theorem uses fixed thresholds of $2/5$ and $3/5$ for the
amplitude modulus and $1/6$ and $1/3$ for the probability. It also
covers rational thresholds given as input with a unary bound on the
inverse gap.

The paper goes beyond these two formal statements. It treats arbitrary
output marginals and every fixed threshold pair $0<a<b<1$, proves
hardness for single-wire readout and for return to the prescribed
string, and extends finite-tower rigidity to arbitrary complex entries.
The [proof guide](SCOPE.md) gives the precise statements and links
to the Lean declarations.

## Checking the theorems

The project uses Lean 4.35.0. The [Lean checker](verification/AuditEndpoints.lean)
checks the types of both theorems and reports the axioms they use.
See the [build instructions](DEPENDENCIES.md) for the pinned dependencies
and the commands to run the checks.

> **Storage requirements.** The compiled CFSG dependency alone can take
> about 184 GB. Check available space and caches before running Lake.

## Citation and licensing

Please cite the manuscript when using this formalization. The
[citation file](CITATION.cff) lists the authors and title.

OpenAI's GPT-6 Astra helped us develop the proofs and write the manuscript.
See the [AI methodology statement](Paper/additive-dichotomy.pdf) on page 77.

The [Apache License, Version 2.0](LICENSE) applies to the project's original
code. The manuscript, its LaTeX source and any typeset copies are excluded.
See [NOTICE](NOTICE) and [third-party credits](THIRD_PARTY.md) for the
upstream proof material.
