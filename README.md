# Switching complexity in three dimensions

[![Lean CI](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml/badge.svg)](https://github.com/h-lu/stlc3-switching-complexity/actions/workflows/lean.yml)

Does small-time local controllability (STLC) imply that a fixed number of
switches suffices at every time scale? This Lean 4 formalization gives a
counterexample in $\mathbb{R}^3$ with just **two affine vector fields**.
As the deadline $T$ tends to zero, the minimum switch count grows like
$T^{-2}$. Allowing a constant convex combination on each segment reduces
the growth rate to $T^{-1/2}$.

## What is proved

A [path](formal/PhysicalWords.lean) starts at the origin and follows a
nonempty finite sequence of [ODE segments](formal/PhysicalSegment.lean).
Each segment lasts a strictly positive time, and the total duration is
strictly less than $T$. On each segment the control selects either one of
the two fields or, in the convex model, a weight $u\in[0,1]$ for
$(1-u)F_0+uF_1$. A switch is a change of label. Merging adjacent equal
labels makes a budget of $N$ switches equivalent to at most $N+1$ segments.

For the [affine pair](formal/PhysicalCounter.lean), both control models
satisfy two assertions about actual endpoints.

* For every $T>0$ there are a finite budget $N$ and a radius $r>0$ such
  that **every point** in the open Euclidean ball $B(0,r)$ is reachable
  within that budget.
* For every fixed $N$ there is a $\delta_N>0$ such that for
  $0<T\leq\delta_N$ that budget misses **every** $(0,0,z)$ with $z<0$.

The budget in the first assertion works for the entire ball. The proofs
take no closure of the reachable set. For all sufficiently small $T$,
[a range of common budgets](formal/PhysicalSeparation.lean) lets convex
controls cover a ball while the two fixed fields still miss the negative
axis.

### Sharp small-time laws

Let $m(T)$ be the least switch budget that puts the origin in the interior
of the reachable set. Write $\rho_N(T)$ for its Euclidean inradius about
the origin at budget $N$, and $\rho_\infty(T)$ for the inradius of the
union over all finite budgets. The [main theorems](formal/PaperTheorems.lean)
give explicit positive constants $C,R$ such that, as $T\downarrow0$,

$$
m(T)\sim C T^{-\gamma},\qquad \rho_\infty(T)\sim R T^P.
$$

| System | $\gamma$ for two fixed fields | $\gamma$ for convex weights | $P$ | Lean theorem in `Switching.Two.Paper` |
| --- | ---: | ---: | ---: | --- |
| Affine pair | $2$ | $1/2$ | $9$ | `affine_law` |
| Quadratic pair | $2$ | $1/2$ | $9$ | `quadratic_law` |
| Polynomial family, fixed integer $k\geq4$ | $k-2$ | $(k-3)/2$ | $2k+1$ | `family_law` |

The [radius profile](formal/PhysicalLaw.lean) also gives the effect of a
finite budget. If $N(T)T^\gamma\to x>0$, then
$\rho_{N(T)}(T)/T^P\to R\max\{0,1-(C/x)^p\}$, with $p=2$ for fixed
fields and $p=4$ for convex weights. The limits at zero and infinity are
$0$ and $R$, respectively. An [independent proof](formal/PaperSimpleResults.lean)
establishes the orders of growth for the affine and quadratic pairs.

Two further parts of the development address finite budgets directly.

* For a separate four-mode system, the [exact interior criterion](formal/FourGroupResult.lean)
  is $N\geq2$ and $T>1/D(N)$, with [a parity-dependent threshold](formal/FourRates.lean).
  The proofs also give the [negative-axis depth](formal/FourDepth.lean)
  and [explicit inradius estimates](formal/FourEffectiveBall.lean).
* For the affine pair, the [matrix formulation](formal/SampleGlobal.lean)
  yields [12 certified prefixes](formal/NumericTable.lean) and
  [six explicit ball bounds](formal/NumericResults.lean). For example,
  `Word580.physical` certifies radius $10^{-35}$ with at most 583 switches
  between the fixed fields and total time strictly below $0.02222$.

## Machine checking

**Local verification of this release.** The full development was built
from source with warnings treated as errors. `leanchecker` replayed the
individual modules. Both `leanchecker` and the independent checker Nanoda
then checked the same export of the safe local declarations. The replay
archive, tools and logs are outside this source release.

**[Lean CI](.github/workflows/lean.yml).** On pushes and pull requests, the
Ubuntu job scans the proof sources for placeholders, builds [`Full`](formal/Full.lean)
and runs two audits with warnings treated as errors.

* [`Statements.lean`](formal/audit/Statements.lean) checks 47 definitions
  and 45 statements or declaration types, including the original fields,
  time inequalities, switch counts and sharp constants.
* [`Inspect.lean`](formal/audit/Inspect.lean) examines all 481 local proof
  modules, validates the 943 theorem names listed in `Full.lean` and checks
  53 groups of required and excluded dependencies. It rejects local axioms
  and any transitive axiom outside `propext`, `Classical.choice` and
  `Quot.sound`. This also rejects proofs that depend on `sorryAx`.

The badge covers the source build and audits. The independent export
replay was a separate local check.

## Reproduce the source checks

The project pins [Lean 4.36.0](formal/lean-toolchain) and
[Mathlib `fc4f59e`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
in [the Lake configuration](formal/lakefile.toml). Start in a fresh
checkout with Bash, Git and curl. If elan is missing, install it first.

```bash
curl -fsSL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh |
  sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
```

Run the following from the repository root. Plain `lake build` selects
only the original four-module `Switching` library.

```bash
cd formal
elan toolchain install "$(cat lean-toolchain)"
if [[ ! -f lake-manifest.json ]]; then lake update; fi
lake exe cache get
lake build Full
lake env lean -DwarningAsError=true audit/Statements.lean
```

Stay in `formal/` for the source and dependency audit. The following
commands write `modules` and `roots` in the repository root, where
`Inspect.lean` also writes `declarations.tsv` and `export`.

```bash
(
  set -eo pipefail
  if grep -nwE 'sorry|admit|sorryAx|axiom|native_decide' -- *.lean; then exit 1; fi
  printf '%s\n' *.lean | sed 's/\.lean$//' > ../modules
  awk '$1 == "#print" && $2 == "axioms" {print $3}' Full.lean > ../roots
  test -s ../roots
  test "$(sort -u ../roots | wc -l)" -eq "$(wc -l < ../roots)"
  lake env lean -DwarningAsError=true audit/Inspect.lean
  test -s ../declarations.tsv
  test -s ../export
)
```
