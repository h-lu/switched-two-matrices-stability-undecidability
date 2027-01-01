# Undecidability of uniform exponential stability under continuous-time switching between two matrices

[![Lean official mechanical verification](https://github.com/h-lu/switched-two-matrices-stability-undecidability/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/switched-two-matrices-stability-undecidability/actions/runs/52862728460)

**Formalization scope:** Theorems A, B (including Corollary 12.1), C, and the one-mode decidability/minimality result: all four official groups passed. [official run](https://github.com/h-lu/switched-two-matrices-stability-undecidability/actions/runs/52862728460).

**Haibo Lu · Shanghai Institute of Technology**  
[Read the preprint (35 pages)](Switching.pdf) · [LaTeX manuscript](main.tex) · [Source and reproduction archive](artifacts/Switching-source.zip) · [License](PAPER-LICENSE.md)
**Public archives:** [Hexagon 2612.11744v1](https://hexagonmath.org/2612.11744v1) · [Zenodo](https://doi.org/10.5281/zenodo.25772903)


## Problem and significance

For a finite list of rational square matrices, consider the continuous-time switched system

$$
\dot x(t)=A_{\sigma(t)}x(t),\qquad \sigma:[0,\infty)\to\{1,\dots,m\}
$$

with arbitrary measurable switching and no lower dwell-time, clock, reset, or state constraints. Let $\Phi_\sigma(t)$ be its transition operator. Uniform exponential stability means that there exist constants $C,\eta>0$ satisfying

$$
\Vert\Phi_\sigma(t)\Vert\le Ce^{-\eta t}\qquad\text{for every switching law and all }t\ge0.
$$

Writing

$$
\lambda(\mathcal A)=\lim_{T\to\infty}\frac{1}{T}\log\sup_\sigma\Vert\Phi_\sigma(T)\Vert,
$$

this is equivalent to $\lambda<0$. A positive growth rate can be detected by finite periodic tests, and uniform decay admits finite-time contraction witnesses, but zero growth is a fundamentally different case. In contrast with the decidable eigenvalue test for a single matrix, the paper addresses the smallest possible number of switching modes.

## Main results

- **Theorem A — decision boundary.** For rational lists the maximal Lyapunov exponent is uniformly computable, but strict negativity is computably-enumerable complete; zero and nonnegative growth are co-computably-enumerable complete. These assertions already hold on a fixed affine line of pairs of fixed order, with dyadic $s\in(0,1)$ as the input and just one off-diagonal entry, $-(1+s)/2$, varying. Each parameter has a common nonincreasing quadratic norm and every periodic law in the convex hull decays exponentially.
- **Theorem B — geometry of the zero set.** The zero sets of maximal exponents of rational affine families on $[0,1]^p$ are exactly the effectively closed subsets; the UES regions are exactly the effectively open sets. Prescribed zero sets can be effectively realized by pairs with nonpositive exponent, including constructions with a common Euclidean norm over the parameter cube or strictly Metzler matrices with low-rank parameter variation.
- **Theorem C — a structural restriction.** For affine finite lists on a compact polytope with rank-one changes of every mode between any two parameters and nonpositive joint vertex-union exponent, the zero sets are unions of closed faces. The face result is not a restriction on the difference between the two modes.
- The paper also derives obstructions to computable bounds on Lyapunov certificate degree, contraction horizon and negative stability margin.

The proof uses computability reductions, finite-time transition estimates, algebraic relations, damped-plane realizations and Lie-algebraic witnesses. The finite computations illustrate ingredients; they do not replace the general proofs.

## Context and limits

The introduction and bibliography compare with continuous-time and discrete-time switching undecidability, including Blondel–Tsitsiklis, Morris, and Shevchenko–Liu–Liu ([arXiv:2612.44214](https://arxiv.org/abs/2612.44214)). The result here distinguishes negative and zero growth on one fixed pair line. The least possible matrix order is not determined; the universal pair is specified by terminating mathematical constructions and its full matrix arrays are not explicitly instantiated. Periodic decay constants may depend on the law. No claim is made for all additional switching constraints or for a generic rank-one difference of the switching generators.

This is a research preprint. The mathematical conclusions rest on the proofs in the manuscript, not on the finite examples, and have not been independently certified by an external journal. The four reviewed principal Lean proof declarations are now available below.

## Lean formalization



The [Lean 4 project](formalization/README.md) includes Theorem A, Theorem B together with Corollary 12.1, Theorem C, and the one-mode decidability/minimality result. The original manuscript and all original mathematical target proof texts are unchanged. All four exact reviewed targets have local Lean proof and local independent module-replay evidence. The unmodified local Lake comparator accepted each exact selected-target check. Official full verification is tracked by the dynamic CI badge; the local evidence is not an official verdict or Palomar registration.

The B-specific comparator Challenge explicitly selects four identical generated auxiliary proofs and leaves its mathematical statement and definitions intact; the original reviewed Challenge also remains in the source tree. See the [verification and scope note](formalization/README.md).

## Reproduce the materials

With Python 3, the pinned packages in requirements.txt, and pdfLaTeX available:

```sh
python3 -m pip install -r requirements.txt
sha256sum -c SHA256SUMS
bash build.sh
python3 -B checks/replay.py
```

The build runs three pdfLaTeX passes without shell escape and compares the generated PDF with the supplied manuscript. The six checks cover finite stack transitions and reversal, realizations, pulse derivatives, jets, tensors and the Lie certificate. The saved output is in [verification/calculations.txt](verification/calculations.txt). The all-dimensional theorems are analytic; the examples do not instantiate the universal matrix pair.

## Citation

Haibo Lu, *Undecidability of uniform exponential stability under continuous-time switching between two matrices*, preprint, December 2026. Shanghai Institute of Technology. See the [license](PAPER-LICENSE.md) and [AI-use statement in the paper](Switching.pdf).
