# Sharp Switching Counts for Small-Time Local Controllability in Dimension Three

**Haibo Lu · Shanghai Institute of Technology**

[![Lean CI](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml)

[Read the 19-page preprint](paper/paper.pdf) · [Download the LaTeX source](paper/source.zip) · [Open the Lean formalization](formal/AllSolution.lean)

## The question

Suppose a system can reach a neighborhood of its starting point no matter how
little time is available. For each time budget, finitely many switches suffice.
Agrachev asked: **can one fixed bound on the number of switches work for every
time budget**, even if the reachable neighborhood is allowed to shrink?

## The answer: dimension three is the first failure

In dimensions one and two a time-independent bound exists. In dimension three,
just two fixed affine vector fields give a counterexample. The system remains
small-time locally controllable, but every fixed switch budget fails once the
available time is sufficiently short.

The paper then asks how fast the *minimum* switch count must grow. For both the
affine example and a separate quadratic example:

| What the controller may use on each segment | Minimum switch count as the time budget $T$ tends to zero |
| --- | --- |
| Only one of the two original fields | A positive constant times $T^{-2}$ |
| Any fixed convex combination of the two fields | A positive constant times $T^{-1/2}$ |

The paper computes the leading constant in each of the four cases. It also
determines how the switch budget changes the radius of the largest reachable
ball centered at the origin. The difference is not whether the system is
locally controllable, but **how much switching is needed**.

## What Lean checks

The eight numbered results in the 19-page manuscript are represented by
22 checked declarations: the two main theorems, four lemmas, one corollary,
and Appendix C Proposition C.1. Two additional support facts are compared
as part of the same verification. The standalone challenge and its solution
use the same statement definitions. Both Lean and Nanoda accepted the solution in the local Comparator verification.

- [The eight paper results and their Lean declarations](verification/palomar/coverage.md)
- [Exact declaration crosswalk](verification/palomar/crosswalk.tsv)
- [Original pinned paper-alignment audit and reproduction commands](https://github.com/h-lu/stlc3-switching-complexity/blob/9771a3c9c974dfcc548f23e8edcaeb8bad60ea47/formal/mcss19/audit/VERIFY.md)
- [GitHub CI](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml) checks the original pinned audit and builds the current Challenge and Solution.

The Lean development retains its Apache-2.0 licence. The published
manuscript and LaTeX source are available from [Zenodo](https://doi.org/10.5281/zenodo.25480304)
under their existing terms.

The files in [paper/](paper/) use the final title. The audit preserves the
[same manuscript under its earlier title and the reproduction supplement](input-mcss-19p/);
the mathematical text and theorem statements are unchanged.
