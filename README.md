# Sharp Switching Counts for Small-Time Local Controllability in Dimension Three

Haibo Lu, Shanghai Institute of Technology

[![Lean CI](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml)

[19-page manuscript](paper/paper.pdf) · [LaTeX source](paper/source.zip) · [Lean entry point](formal/mcss19/MCSS19.lean) · [Paper-to-Lean correspondence](formal/mcss19/audit/PAPER.md)

## Result

For a finite family of analytic vector fields, small-time local controllability
does not guarantee that a fixed switch bound works at every positive time.
Dimension three is the first failure: two affine fields already give a
counterexample, whereas dimensions one and two admit a uniform bound.

For both an affine and a quadratic pair, the sharp minimum number of switches
grows as a computed positive constant times $T^{-2}$ when using the two fixed
fields, and $T^{-1/2}$ when each segment can use a constant convex combination.
The paper also gives the limiting radius profile at a scaled switch budget.

## Lean verification

The formalization covers the two theorems, four lemmas, corollary, and Appendix C
Proposition C.1 in the 19-page manuscript. The checked development contains
481 baseline modules and 131 additional modules. An offline reconstruction
and isolated replay checked the archived 65,687 declarations with both the
Lean kernel and Nanoda. See the [verification report](formal/mcss19/audit/VERIFY.md)
and [reproduction instructions](formal/mcss19/README.md).
The manuscript was retitled after that audit; its mathematical text and
theorem statements are unchanged. The exact original audit inputs are
retained under [input-mcss-19p/](input-mcss-19p/).

The CI workflow elaborates the 612 source modules from a clean project build,
checks the numbered statements and transitive dependencies, and independently
replays the archived export with the Lean kernel. The published offline
Nanoda run is separately recorded in the verification report. The sample
tables distinguish formal certificates from numerical recomputations.

To check the preserved input hashes without a prior local Git object, use
`(cd input-mcss-19p && sha256sum -c SHA256SUMS)`. To reproduce the
full development and use Nanoda locally, follow the pinned-toolchain
instructions linked above.
