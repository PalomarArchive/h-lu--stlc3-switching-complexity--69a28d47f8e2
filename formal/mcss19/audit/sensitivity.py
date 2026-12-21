#!/usr/bin/env python3
"""Negative controls for the expression guards. Each variant must elaborate
and then fail specifically at definitional equality. No edit to a proof file.
These are sensitivity checks, not proofs that two propositions differ in truth.
"""
from pathlib import Path
import re
import subprocess
import tempfile

START = """import MCSS19
open Set Filter Switching Switching.Two
open MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable (T b : ℝ) (N : ℕ) (V : Bool → ℝ → ℝ)
  (F : Pair) (f : ℝ → ℝ) (x y : ℝ) (w : List (Bool × ℝ))
  (i : Kind) (S : NegativeWords F i) (J : ℕ → ℕ) (t : ℕ → ℝ)
  (g : ℝ → Access.Kawski.Four) (v : Reduction.Table)
  (ι : Type) [Fintype ι] (W : ι → ℝ → ℝ)
"""

checks = [
    ("zero duration allowed",
     "Low.Segment f T x y =~ (0 ≤ T ∧ ∃ g : ℝ → ℝ, g 0 = x ∧ g T = y ∧ "
     "∀ s ∈ Icc 0 T, HasDerivWithinAt g (f (g s)) (Icc 0 T) s)"),
    ("time equal to T accepted",
     "Low.reach V T N =~ {z | ∃ w, w ≠ [] ∧ Physical.changes w ≤ N ∧ "
     "Physical.duration w ≤ T ∧ Low.Path V w 0 z}"),
    ("empty word accepted at the origin",
     "Low.all V T =~ {z | ∃ p : Low.Trip V 0 z, p.time < T}"),
    ("zero excluded from the neighborhood",
     "Low.STLC V =~ (∀ t > (0:ℝ), insert (0:ℝ) (Low.all V t) ∈ 𝓝 0)"),
    ("uniform budget moved inside time quantifier",
     "Low.Uniform V =~ (∀ t > (0:ℝ), ∃ n : ℕ, (0:ℝ) ∈ interior (Low.reach V t n))"),
    ("piece count used as change count",
     "Low.reach V T N =~ {z | ∃ v, v ≠ [] ∧ v.length ≤ N ∧ "
     "Physical.duration v < T ∧ Low.Path V v 0 z}"),
    ("four pieces in place of five",
     "Low.Covers V 5 =~ Low.Covers V 4"),
    ("wrong far endpoint in a return",
     "Low.Path V w 0 0 =~ Low.Path V w 0 x"),
    ("closed inradius test ball",
     "euclidean T =~ {p : State | p.1^2+p.2.1^2+p.2.2^2 ≤ T^2}"),
    ("infinite budget replaced by zero",
     "Physical.allowed F T ⊤ =~ Physical.reach F T 0"),
    ("truncated signed reference",
     "Smoothing.optimalRef .ends b =~ max 0 (1-1/b^Kind.ends.power)"),
    ("vanishing smoothing in the mesh",
     "Smoothing.mesh .interval (1/2000) T =~ (2*min T (1-T)+b)^Kind.interval.α"),
    ("closing switch omitted",
     "Paper.charge .interval N =~ N+2"),
    ("extra factor in the physical clock",
     "Paper.physicalDepth 4 (fun _ => T) (fun _ => b) N =~ -b/(2*T)^(2*4+1:ℕ)"),
    ("nonpositive return time accepted",
     "Low.Segment f T 0 0 =~ (∃ g : ℝ → ℝ, g 0 = 0 ∧ g T = 0 ∧ "
     "∀ s ∈ Icc 0 T, HasDerivWithinAt g (f (g s)) (Icc 0 T) s)"),
    ("germ cardinality replaced by the number of labels",
     "Low.Covers W (max 5 (range (Low.germs W)).ncard) =~ Low.Covers W (max 5 (Fintype.card ι))"),
    ("active pieces counted before merging",
     "Reduction.q v =~ Reduction.live v"),
    ("the budget constrains redundant cuts",
     "Reduction.BoundedChanges S N J t =~ (∃ H : ℝ, 0 < H ∧ ∀ᶠ n in atTop, "
     "(S.trip n).schedule.length ≤ J n ∧ S.L n ≤ t n ∧ (J n:ℝ)*(t n)^(gamma N i) ≤ H)"),
    ("absolute continuity removed from the ODE",
     "Access.Kawski.Solves T f g =~ (g 0 = 0 ∧ ∀ᵐ r ∂volume.restrict (Icc 0 T), "
     "HasDerivAt g (Access.Kawski.rhs (f r) (g r)) r)"),
    ("global analyticity imposed instead of local analyticity",
     "Low.Regular W =~ (∀ j y, AnalyticAt ℝ (W j) y)"),
    ("negative height required in Lemma 2.1",
     "Paper.CoarseCost F b i =~ (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ "
     "∀ {p} (v : Trip (shadow F) i.allows 0 p), p.1 = 0 → p.2.2 < 0 → v.time ≤ δ → "
     "∀ r, v.Peak r → 0 < r → 0 < v.liveCount ∧ c*r^(i.j+2)/(v.liveCount:ℝ)^i.power ≤ b*v.energy)"),
    ("closing constant allowed to depend on the transverse error function",
     "Paper.Lemma22 F id =~ (∀ e : ℝ, 0 < e → e < 1 → "
     "∀ η : ℝ → ℝ, η =o[𝓝[>] (0:ℝ)] (fun d => d^(2/5:ℝ)) → ∃ C : ℝ, 0 < C ∧ "
     "∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p : State, p.1^2+p.2.1^2+p.2.2^2 ≤ ((1-e)*d)^2 → "
     "∃ l u v : ℝ, 0 < l ∧ 0 < u ∧ 0 < v ∧ l+u+v ≤ C*d^(1/5:ℝ) ∧ "
     "Physical.Path F [(true,l),(false,u),(true,v)] (0,η d,-d) p)"),
    ("moment subsequence allowed to depend on the exponent",
     "Paper.Moments41 F N b =~ (∀ (j : Kind) (Y : NegativeWords F j), "
     "∀ p : ℝ, 0 < p → ∃ σ : ℕ → ℕ, ∃ hs : StrictMono σ, ∃ Q : ℝ → ℝ, "
     "(∀ s ∈ Icc (0:ℝ) 1, 0 ≤ Q s) ∧ Q 0 = 0 ∧ Q 1 = 0 ∧ "
     "(∀ s ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, |Q s-Q u| ≤ b*|s-u|) ∧ "
     "Tendsto (fun n => ∫ s in (0:ℝ)..1, |Y.X (σ n) s|^p) atTop (𝓝 (∫ s in (0:ℝ)..1, Q s^p)) ∧ "
     "let A := ∫ s in (0:ℝ)..1, Q s^j.α; let B := ∫ s in (0:ℝ)..1, Q s^(2*N); "
     "B ≤ Bstar b N ∧ B ≤ Bstar b N*(A/Astar b j)^j.j ∧ "
     "(∀ m r, Paper.FiniteScale (Y.sub hs) N m r → 0 < B))"),
    ("incorrect power of active length in Lemma 4.2",
     "Reduction.effectiveCost S t =~ (fun n => "
     "(Reduction.q (S.trip n).schedule:ℝ)^i.power*t n/(S.L n)^(i.j+1))"),
]

def main():
    script = START + "".join("#guard_expr " + expr + "\n" for _,expr in checks)
    parent = Path(__file__).resolve().parents[2] / ".build"
    parent.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        path = Path(tmp) / "Changed.lean"
        path.write_text(script)
        run = subprocess.run(["lean", "-DwarningAsError=true", path],
                             text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    failures = re.findall(r"Changed\.lean:(\d+):0: error: Failed:", run.stdout)
    lines = list(range(START.count("\n")+1, START.count("\n")+len(checks)+1))
    if (run.returncode != 1 or list(map(int, failures)) != lines or
            run.stdout.count("is not definitionally equal to") != len(lines) or
            run.stdout.count("error") != len(lines)):
        raise RuntimeError(run.stdout)
    for title,_ in checks:
        print(f"Distinguished: {title}")
    print(f"{len(lines)} changed formulas rejected by definitional equality checks.")

if __name__ == "__main__":
    main()

