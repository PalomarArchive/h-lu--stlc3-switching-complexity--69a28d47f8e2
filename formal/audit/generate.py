#!/usr/bin/env python3
"""Generate Lean input blocks with untrusted integer endpoints."""
import argparse
import hashlib
from math import log2
from pathlib import Path

from boxes import S, V0, box, data, order, play
from candidates import candidates


def array(v):
    if isinstance(v,int):
        return str(v)
    return "⟨" + ",".join(array(x) for x in v) + "⟩"


def generate(w,limit=40):
    N = w["N"]
    mode = ".ends" if w["end"] else ".interval"
    rows = data(w)
    code = [f"""import DyadicBlocks

/-! Generated integer data for the prefix with switch budget {N}.
Run audit/generate.py to reproduce these values. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000
namespace Switching.Certificate.Dyadic.Word{N}
"""]
    v = V0
    blocks = []
    for off in range(0,len(rows),limit):
        i = len(blocks)
        chunk = rows[off:off+limit]
        num = len(chunk)
        elapsed = sum((a+b)<<704 for a,b,n in chunk)
        v = play(chunk,v)
        begin = "Vec.zero" if not i else f"state{i}"
        stop = f"state{i+1}"
        body = ",\n  ".join(f"({a},{b},{n})" for a,b,n in chunk)
        code.append(f"""def part{i} : Data := [
  {body}]

def {stop} : Vec := {array(v)}

theorem block{i} : Block {mode} part{i} {begin} {stop} {elapsed} {num} :=
  checked (by decide +kernel)
""")
        blocks.append((f"part{i}",f"block{i}"))
    while len(blocks)>1:
        next_blocks=[]
        for i in range(0,len(blocks),2):
            if i+1==len(blocks):
                next_blocks.append(blocks[i])
                break
            a,b=blocks[i]
            c,d=blocks[i+1]
            next_blocks.append((f"({a} ++ {c})",f"(Block.join {b} {d})"))
        blocks=next_blocks
    total=sum((a+b)<<704 for a,b,n in rows)
    expr,proof=blocks[0]
    code.append(f"""def word : Data := {expr}

def result := {stop}

def duration : ℕ := {total}

theorem valid : Block {mode} word Vec.zero result duration {len(rows)} :=
  {proof}

end Switching.Certificate.Dyadic.Word{N}
""")
    return "\n".join(code)


# Numeric inputs selected well within the computed strict margins
GATES = {
    580: (5,35,2222,5),
    2316: (6,41,10606,6),
    9268: (7,46,5168,6),
    32: (13,76,100145,9),
    314: (20,112,100004,11),
    3136: (27,148,100001,13),
}


def generate_tail(w):
    N = w["N"]
    t,r = w["center"],w["radius"]
    k,b,time,e = GATES[N]
    order0 = order(88*(max(t)+r)/S,112+int(10*log2(S/min(t))))
    rows = [array(tuple(map(box,row))) for row in w["inverse"]]
    mat = ",\n    ".join(rows)
    s = ",".join(str(x) for x in t)
    act = "Affine.fields" if w["end"] else "(Physical.blend Affine.fields)"
    typ = ".ends" if w["end"] else ".interval"
    alias = "discrete" if w["end"] else "interval"
    return f"""import Numeric{N}
import DyadicRecovery

/-! Exact certificate of a physical return after prefix {N}. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 18000
namespace Switching.Certificate.Dyadic.Word{N}
open Two Metric

def witness : Cube where
  times := ![{s}]
  r := {r}
  order := {order0}
  inverse := ![
    {mat}]

theorem verified : Pass witness result duration (10^{k}) (10^{b}) {time} (10^{e}) :=
  accept (by decide +kernel)

theorem recovery : Returns {act} (decode word) witness result
    {N} (10^{k}) (10^{b}) {time} (10^{e}) :=
  verified.returns (i₀ := {typ}) (Physical.{alias} Affine.fields) valid

theorem ball : 0 < 1/((10^{b} : ℕ):ℝ) ∧
    closedBall 0 (1/((10^{b} : ℕ):ℝ)) ⊆
      Physical.segments {act} ({time}/((10^{e} : ℕ):ℝ)) ({N}+3) := by
  simpa only [Nat.cast_ofNat] using recovery.covered

end Switching.Certificate.Dyadic.Word{N}
"""


def generate_table(lines):
    from decimal import Decimal

    def exact(x,precision):
        num = abs(Decimal(x))
        d = precision-1-num.adjusted()
        assert d >= 0 and num*10**d == int(num*10**d)
        return f"{int(num*10**d)},10^{d}"

    def six(x):
        num = abs(Decimal(x)) * 10**6
        assert num == int(num)
        return int(num)

    rows = [line.split() for line in lines if line.startswith(("end ","pc "))]
    assert len(rows) == 12
    imports = ["import DyadicTable"]+[f"import Numeric{row[1]}" for row in rows]
    body = ["\n".join(imports),"""
/-! Decimal readouts for every prefix in verification/affine-samples.txt.
A positive sign means negative height. Six decimal places are used for
the normalized switch count, normalized depth, and prediction. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace Switching.Certificate.Dyadic
"""]
    for row in rows:
        kind,N,t,r,z,p,xy = row[:7]
        i = ".ends" if kind=="end" else ".interval"
        pos = str(Decimal(z)>0).lower()
        assert (Decimal(z)>0) == (Decimal(p)>0)
        body.append(f"""namespace Word{N}
def display : Display :=
  ⟨{pos},{exact(t,4)},{six(r)},{six(z)},{six(p)},{exact(xy,3)}⟩
theorem accurate : Accurate {i} word {N} display :=
  report valid (by decide +kernel)
end Word{N}
""")
    return "\n".join(body)+"\nend Switching.Certificate.Dyadic\n"


def generate_closing(lines):
    from decimal import Decimal

    def printed(value, digits):
        x = Decimal(value)
        exponent = digits - 1 - x.adjusted()
        num = x * 10**exponent
        assert x > 0 and exponent >= 0 and num == int(num)
        return f"{int(num)} (10^{exponent})"

    rows = [row.split() for row in lines if row.startswith(("end ", "pc "))
            and len(row.split()) == 9]
    assert sorted(int(row[1]) for row in rows) == sorted(GATES)
    imports = ["import DyadicClosingTable"] + [f"import NumericTail{row[1]}" for row in rows]
    body = ["\n".join(imports), """
/-! Six negative returns in verification/affine-samples.txt.
Every return time is certified on both sides of the rounding interval.
The row test is strictly below the upper end printed for the bound. -/
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 30000
namespace Switching.Certificate.Dyadic
"""]
    for row in rows:
        n = row[1]
        time = printed(row[7], 6)
        threshold = printed(row[8], 3)
        body.append(f"""namespace Word{n}
theorem rounding : closingTest witness result duration {time} {threshold} = true := by
  decide +kernel

theorem closing : ClosingTable (decode word) witness result {time} {threshold} :=
  closing_table valid rounding
end Word{n}
""")
    return "\n".join(body) + "\nend Switching.Certificate.Dyadic\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="also keep generated files in a new directory")
    args = parser.parse_args()
    formal = Path(__file__).resolve().parents[1]
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)

    def compare(name, contents):
        raw = contents.encode()
        if args.output:
            (args.output / name).write_bytes(raw)
        if raw != (formal / name).read_bytes():
            raise ValueError(f"Generated output differs from {name}")
        print(hashlib.sha256(raw).hexdigest(), name, sep="  ", flush=True)

    numbers = set()
    for w in candidates():
        n = w["N"]
        if n in numbers or (n in GATES) != w["negative"]:
            raise ValueError(f"Unexpected budget or sign for {n}")
        numbers.add(n)
        compare(f"Numeric{n}.lean", generate(w))
        if w["negative"]:
            compare(f"NumericTail{n}.lean", generate_tail(w))
    if len(numbers) != 12 or not GATES.keys() <= numbers:
        raise ValueError("Missing sample rows")
    table = formal.parent / "verification" / "affine-samples.txt"
    compare("NumericTable.lean", generate_table(table.read_text().splitlines()))
    compare("NumericClosing.lean", generate_closing(table.read_text().splitlines()))
    print("All 20 finite-sample files agree byte for byte.")


if __name__ == "__main__":
    main()
