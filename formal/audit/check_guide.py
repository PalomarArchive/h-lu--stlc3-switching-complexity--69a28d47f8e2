#!/usr/bin/env python3
"""Check the locations in the manuscript guide. No Lean or special packages required."""
import argparse
import csv
import hashlib
from pathlib import Path
import re
import shutil
import subprocess

here = Path(__file__).resolve().parent
formal = here.parent
repo = formal.parent
files = {}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    if path not in files:
        files[path] = path.read_text().splitlines()
    return files[path]


def rows(name):
    with (here / name).open(newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")


def locations():
    table = {}
    for row in rows("declarations.tsv"):
        name = row["declaration"]
        require(name not in table, f"Duplicate {name}")
        module = row["module"]
        a, b = int(row["start"]), int(row["end"])
        if a:
            require(0 < a <= b <= len(read(formal / module)), f"Bad location for {name}")
        else:
            require(b == 0, f"Bad generated range for {name}")
        table[name] = (module, a, b)
    return table


def tex_labels():
    # Section numbers and theorem/equation counters in this frozen main.tex.
    result = {}
    sections = iter(["1", "2", "3", "4", "5", "6", "A", "B"])
    for source in ["main", "coordinates", "sharp", "family", "four", "affine"]:
        tex = source + ".tex"
        for idx, line in enumerate(read(repo / tex), 1):
            if line.startswith(r"\section{"):
                sec = next(sections)
                counters = [0, 0]
            m = re.match(r"\\begin\{(equation|theorem|lemma|prop|cor)\}\\label\{([^}]+)\}", line)
            if m:
                kind, label = m.groups()
                k = int(kind == "equation")
                counters[k] += 1
                require(label not in result, f"Duplicate label {label}")
                result[label] = (kind, f"{sec}.{counters[k]}", tex, idx)
    return result


def paper_pages(labels):
    # These are the starting pages in the SHA-256-pinned 14-page PDF.
    starts = [1,1,1,1,2, 2,2,2,3,3,4,4,4,4,4, 5, 6,6,6,6,7,7,7, 8,8,8, 9,10, 10,13]
    require(len(labels) == len(starts), "Different page index")
    pages = dict(zip(labels, starts))
    if shutil.which("pdftotext"):
        output = subprocess.check_output(["pdftotext", "-layout", repo / "main.pdf", "-"])
        contents = [part for part in output.decode().split("\f") if part.strip()]
        require(len(contents) == 14, "Different page count")
        headers = {"theorem": "Theorem", "lemma": "Lemma", "cor": "Corollary"}
        for key, (kind, number, _, _) in labels.items():
            page = contents[pages[key]-1]
            if kind == "equation":
                match = re.search(rf"\({re.escape(number)}\) *$", page, re.MULTILINE)
            else:
                match = re.search(rf"^{headers[kind]} {re.escape(number)}\.", page, re.MULTILINE)
            require(match, f"Could not locate {key} on page {pages[key]}")
        print("Located all numbered items in the 14-page main.pdf using pdftotext.")
    return pages


def crosswalk(decls):
    labels = tex_labels()
    pages = paper_pages(labels)
    mappings = set()
    for row in rows("crosswalk.tsv"):
        label, name = row["label"], row["declaration"]
        require(pages[label] == int(row["pdf_page"]), f"Incorrect PDF page for {label}")
        require((label, name) not in mappings, f"Repeated link {label} to {name}")
        require(labels[label] == (row["kind"], row["number"], row["source"], int(row["line"])),
                f"Incorrect TeX location for {label}")
        require(decls[name] == (row["module"], int(row["start"]), int(row["end"])),
                f"Incorrect Lean location for {name}")
        mappings.add((label, name))
    require(set(labels) == {k for k, _ in mappings}, "Missing numbered manuscript entries")
    equations = sum(1 for kind, *_ in labels.values() if kind == "equation")
    print(f"Checked {len(labels)} labels ({equations} equations, "
          f"{len(labels)-equations} results) and {len(mappings)} cross-references.")
    return {v for _, v in mappings}


LINK = re.compile(r'\[([^\]]+)\]\(([^ )]+)(?: "([^"]+)")?\)')


def markdown(file, decls):
    names = set()
    count = 0
    for line in read(file):
        for text, url, title in LINK.findall(line):
            if url.startswith("https://"):
                continue
            target, _, anchor = url.partition("#")
            path = (file.parent / target).resolve()
            require(path.is_relative_to(repo) and path.is_file(), f"Bad link {url} in {file.name}")
            if anchor and path.suffix == ".pdf":
                require(re.fullmatch(r"page=(?:[1-9]|1[0-4])", anchor), f"Bad PDF anchor {url}")
            elif anchor:
                require(re.fullmatch("L[0-9]+", anchor), f"Unknown anchor {anchor}")
                n = int(anchor[1:])
                require(1 <= n <= len(read(path)), f"Missing line {url}")
                if path.suffix == ".lean" and path.parent == formal:
                    name = title or "Switching." + text.strip(chr(96))
                    require(name in decls and decls[name][:2] == (path.name, n),
                            f"Incorrect declaration link {name} at {url}")
                    names.add(name)
                    count += 1
    if count:
        print(f"{file.name} has {count} verified Lean source links.")
    return names


def mathlib_links(source):
    from dependencies import MATHLIB_REFERENCES

    pin = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    require(f'rev = "{pin}"' in read(formal / "lakefile.toml"), "Different Mathlib version")
    base = f"https://github.com/leanprover-community/mathlib4/blob/{pin}/Mathlib/"
    table = read(formal / "FULL.md")
    for owner, target in MATHLIB_REFERENCES:
        lines = [s for s in table if f"[`{owner}`]" in s and f"[`{target}`]" in s]
        require(len(lines) == 1, f"Expected one reuse entry for {owner} and {target}")
        urls = [url for label, url, _ in LINK.findall(lines[0]) if label == f"`{target}`"]
        require(len(urls) == 1 and urls[0].startswith(base), f"Bad Mathlib link for {target}")
        locator = re.fullmatch(r"([A-Za-z0-9_/]+\.lean)#L([1-9][0-9]*)", urls[0][len(base):])
        require(locator, f"Missing Mathlib location for {target}")
        if source is None:
            continue
        path = source / "Mathlib" / locator.group(1)
        n = int(locator.group(2))
        leaf = target.rsplit(".", 1)[-1]
        lines = read(path)
        require(n <= len(lines) and re.match(
            rf"(?:noncomputable )?(?:theorem|def) {re.escape(leaf)}(?:\s|$)", lines[n-1]),
            f"Wrong Mathlib declaration at {path}:{n}")
    note = " and local source lines" if source is not None else ""
    print(f"Matched {len(MATHLIB_REFERENCES)} pinned Mathlib links{note}.")


def sample_numbers():
    from fractions import Fraction

    def block(file, n):
        text = "\n".join(read(formal / file))
        chunks = re.findall(rf"^namespace Word{n}\n(.*?)^end Word{n}$",
                            text, re.MULTILINE | re.DOTALL)
        require(len(chunks) == 1, f"Missing or repeated Word{n} in {file}")
        return chunks[0]

    def significant(num, power, value, digits):
        require(len(num) == digits and Fraction(int(num), 10**int(power)) == Fraction(value),
                f"Different value or displayed precision for {value}")

    displayed = "\n".join(read(here / "SAMPLES.md"))
    prefixes, closed = set(), set()
    for line in read(repo / "verification" / "affine-samples.txt"):
        if not line.startswith(("end ", "pc ")):
            continue
        mode, n, time, rel, depth, pred, xy, *tail = line.split()
        require(n not in prefixes, f"Repeated sample {n}")
        prefixes.add(n)
        src = block("NumericTable.lean", n)
        kind = ".ends" if mode == "end" else ".interval"
        require(f"theorem accurate : Accurate {kind} word {n} display :=" in src,
                f"Different input alphabet or budget for {n}")
        row = re.search(r"⟨(true|false),(\d+),10\^(\d+),(\d+),(\d+),(\d+),(\d+),10\^(\d+)⟩", src)
        sign, t, d, i, z, estimate, err, precision = row.groups()
        significant(t, d, time, 4)
        significant(err, precision, xy, 3)
        orientation = 1 if sign == "true" else -1
        for actual, given in [(int(i), rel), (orientation*int(z), depth), (orientation*int(estimate), pred)]:
            require(Fraction(actual, 10**6) == Fraction(given), f"Wrong value {given}")
        label = "正" if orientation == 1 else "负"
        require(f"| {mode} | {n} | {label} |" in displayed, f"Missing prefix {n}")
        require(bool(tail) == (orientation == 1), f"Unexpected return claim {n}")
        if not tail:
            continue
        closed.add(n)
        closing = re.search(r"theorem closing : ClosingTable \(decode word\) witness result "
                            r"(\d+) \(10\^(\d+)\) (\d+) \(10\^(\d+)\) :=", block("NumericClosing.lean", n))
        total, denom, fee, den = closing.groups()
        significant(total, denom, tail[0], 6)
        significant(fee, den, tail[1], 3)
        theorem = re.search(r"theorem physical : Quantified (.+) \((\d+)/10\^(\d+)\) "
                            r"(\d+) \(1/10\^(\d+)\) :=", block("NumericResults.lean", n))
        system, T, D, switches, b = theorem.groups()
        expected = "Affine.fields" if mode == "end" else "(blend Affine.fields)"
        require(system == expected and int(switches) == int(n)+3, f"Wrong physical claim {n}")
        tail_file = "\n".join(read(formal / f"NumericTail{n}.lean"))
        k = re.search(rf"{n} \(10\^(\d+)\) \(10\^{b}\) {T} \(10\^{D}\) :=", tail_file).group(1)
        numbers = f"| {mode} | {n} | {switches} | $" + f"{T}/10^{{{D}}}$ | $10^{{-{b}}}$ | $<10^{{-{k}}}$"
        require(numbers in displayed, f"Incorrect time, radius or fee in row {n}")
    require(len(prefixes) == 12 and len(closed) == 6, "Unexpected number of sample reports")
    print("Matched all 12 prefix rows, 6 closing rows and 6 physical ball bounds.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, help="Optional pinned Mathlib package root")
    args = parser.parse_args()
    require(hashlib.sha256((repo / "main.pdf").read_bytes()).hexdigest() ==
            "b2e1a03ac337c07c0aa2b92928099de552d0930c794330259addab97178faa9a",
            "This index is for a different main.pdf")
    decls = locations()
    mapped = crosswalk(decls)
    cited = markdown(here / "PAPER.md", decls)
    require(mapped <= cited, f"Guide does not cite {sorted(mapped - cited)}")
    samples = markdown(here / "SAMPLES.md", decls)
    for line in read(repo / "verification" / "affine-samples.txt"):
        words = line.split()
        if words and words[0] in ("end", "pc"):
            require(len(words) in (7, 9), f"Unexpected sample {line}")
            prefix = f"Switching.Certificate.Dyadic.Word{words[1]}."
            expected = ["valid", "accurate"]
            if len(words) == 9:
                expected.extend(["recovery", "closing", "physical"])
            for suffix in expected:
                require(prefix + suffix in samples, f"Missing sample link {prefix + suffix}")
    sample_numbers()
    markdown(formal / "FULL.md", decls)
    markdown(here / "VERIFY.md", decls)
    mathlib_links(args.mathlib)
    print("All local links and declaration references match the frozen paper and source tree.")
