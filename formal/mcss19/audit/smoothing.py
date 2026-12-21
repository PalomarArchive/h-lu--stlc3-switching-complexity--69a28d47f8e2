#!/usr/bin/env python3
"""Source-level check of the revised mesh and reference-column wording.
No imported code from either simulation is executed here.
"""
import ast
from zipfile import ZipFile

from inputs import FORMAL, INPUT, authenticate, check, digests, sha


def routines(source):
    return {f.name: f for f in ast.parse(source).body if isinstance(f, ast.FunctionDef)}


def assignment(function, name):
    statement, = [s for s in ast.walk(function) if isinstance(s, ast.Assign)
                  and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name)
                  and s.targets[0].id == name]
    return statement.value


def expression(function, name, expected):
    check(ast.dump(assignment(function, name)) == ast.dump(ast.parse(expected, mode="eval").body),
          f"Unexpected expression for {function.name}.{name}")


def data_rows(text):
    return [r.split() for r in text.splitlines() if r.startswith(("end ", "pc "))]


def check_revisions():
    repo = FORMAL.parent
    pinned = digests((repo / "SHA256SUMS").read_text())

    def versions(path):
        raw = (repo / path).read_bytes()
        check(sha(raw) == pinned[path], "Changed old input " + path)
        return raw.decode(), archive.read("ESM_1/" + path).decode()

    with ZipFile(INPUT / "ESM_1.zip") as archive:
        for script, fn, report, size in [
            ("simulate.py", "leg_nodes", "simulation.txt", 14),
            ("simulate_affine.py", "search", "affine-samples.txt", 12),
        ]:
            old, new = versions(script)
            previous, current = routines(old), routines(new)
            # This renaming is confined to mesh construction, before the input
            # controls and the time/index expressions are compared separately.
            old_mesh, new_mesh = previous[fn], current[fn]
            expression(old_mesh, "eps", "R('0.0005')")
            expression(new_mesh, "e0", "R('0.0005')")
            expression(new_mesh, "cdf_power", "1+R(2)/j")
            expression(new_mesh, "low", "e0**cdf_power")
            expression(new_mesh, "span", "(1+e0)**cdf_power-low")
            expression(new_mesh, "mesh", "[(low+span*i/n)**(1/cdf_power)-e0 for i in range(n+1)]")
            for node in ast.walk(old_mesh):
                if isinstance(node, ast.Name):
                    node.id = {"eps":"e0", "alpha":"cdf_power"}.get(node.id, node.id)
            check(ast.dump(old_mesh) == ast.dump(new_mesh), "Changed mesh procedure in " + script)
            if fn == "leg_nodes":
                old_calc, calc = previous["experiment"], current["experiment"]
                expression(old_calc, "budget", "switches*time**gamma/C")
                expression(old_calc, "predicted", "1-budget**(1-j)")
                expression(calc, "b", "switches*time**gamma/C")
                check(ast.dump(old_calc.body[-1]) ==
                      ast.dump(ast.parse("return switches,time,budget,depth,predicted,worst").body[0]),
                      "Old experiment return tuple")
                check(ast.dump(calc.body[-1]) ==
                      ast.dump(ast.parse("return switches,time,b,depth,optimal_ref,worst").body[0]),
                      "New experiment return tuple")
            else:
                old_calc, calc = previous["main"], current["main"]
                expression(old_calc, "pred", "1-b**(1-j)")
                for code in (old_calc, calc):
                    expression(code, "b", "N*float(t)**float(gamma)/float(C)")
                check(ast.dump(previous["replay"]) == ast.dump(current["replay"]),
                      "Changed prefix replay")
            expression(calc, "optimal_ref", "1-b**(1-j)")
            check(ast.dump(assignment(old_calc, "depth")) == ast.dump(assignment(calc, "depth")),
                  "Changed signed depth expression")
            a, b = versions("verification/" + report)
            check("prediction" in a and "optimal_ref" in b, "Column heading")
            check("The normalized depth need not approach optimal_ref" in b and
                  "cannot decide whether zero is interior at the critical budget" in b,
                  "Missing warning about the reference column")
            check(data_rows(a) == data_rows(b) and len(data_rows(b)) == size, "Changed sample cells")
            print(f"{script}: {fn} matches after renaming eps and alpha. Smoothing stays at 0.0005.")
            print(f"{report}: b, depth and 1-b**(1-j) agree. All {size} rows agree cell by cell.")
    print("Both revised reports explicitly exclude an inference about critical interiority.")


if __name__ == "__main__":
    authenticate()
    check_revisions()
