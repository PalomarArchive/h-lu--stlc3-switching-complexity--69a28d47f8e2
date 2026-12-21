#!/usr/bin/env python3
"""Bind the MCSS page map to the three fixed inputs. No source is written back."""
from hashlib import sha256
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
INPUT = FORMAL.parent / "input-mcss-19p"
DIGEST = {
    "manuscript.pdf": "d3dbf24f6d96ca87ce9305092e3c4dcaf6409950a34be19625a6a5a25b360dbe",
    "manuscript-source.zip": "d9e039c9e0ec37c9435706e87dc14d415cd7e940316fefd541bec509b0b7f844",
    "ESM_1.zip": "82adc08aed96c762656e28a02a9e8aa7550ab01e6271e9fc89719cff1aa16ccc",
}
FILES = ("main", "coordinates", "sharp", "family", "four", "affine", "low",
         "reproduction", "declarations", "references")
HEADINGS = {"theorem": "Theorem", "lemma": "Lemma", "cor": "Corollary", "prop": "Proposition"}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return sha256(raw).hexdigest()


def digests(s):
    rows = [r.split("  ", 1) for r in s.splitlines()]
    data = {name: digest for digest, name in rows}
    check(len(rows) == len(data), "Duplicate checksum")
    return data


def authenticate():
    check(digests((INPUT / "SHA256SUMS").read_text()) == DIGEST, "Wrong input manifest")
    for key, expected in DIGEST.items():
        check(sha((INPUT / key).read_bytes()) == expected, key)
        print(expected, key, flush=True)
    with ZipFile(INPUT / "ESM_1.zip") as z:
        d = digests(z.read("ESM_1/SHA256SUMS").decode())
        check(len(d) == 38, "Supplement manifest length")
        for f, value in d.items():
            check(sha(z.read("ESM_1/" + f)) == value, f)
        members = [x for x in z.namelist() if not x.endswith("/")]
        check(len(members) == len(set(members)) == len(d)+1, "Supplement file list")
        print(f"ESM_1.zip: verified {len(d)} payloads, including both scripts and six witnesses.")


def sources():
    with ZipFile(INPUT / "manuscript-source.zip") as z:
        names = [f + ".tex" for f in FILES]
        check(sorted(names) == sorted(z.namelist()), "Different manuscript source list")
        data = {f: z.read(f).decode() for f in names}
    includes = re.findall(r"^\\input\{([^}]+)\}", data["main.tex"], re.M)
    check(includes == list(FILES[1:]), "Different section order")
    return data


def labelled(data):
    found = {}
    for file, contents in data.items():
        for n, line in enumerate(contents.splitlines(), 1):
            m = re.match(r"\\begin\{(equation|lemma|cor|theorem|prop)\}", line)
            if m:
                label, = re.findall(r"\\label\{([^}]+)\}", line)
                kind = m[1]
            elif line.startswith(r"\caption{"):
                label, = re.findall(r"\\label\{([^}]+)\}", line)
                kind = "table"
            else:
                continue
            check(label not in found, label)
            found[label] = kind, file, n
    check(len(found) == 32 and sum(k in HEADINGS for k,_,_ in found.values()) == 8,
          "Missing numbered formulas, table or results")
    return found


def typeset(data):
    (FORMAL / ".build").mkdir(exist_ok=True)
    with TemporaryDirectory(dir=FORMAL / ".build") as tmp:
        folder = Path(tmp)
        for f, s in data.items():
            (folder / f).write_bytes(s.encode())
        env = dict(os.environ, SOURCE_DATE_EPOCH="1797811200", FORCE_SOURCE_DATE="1", TZ="UTC")
        # Suppress shell escapes even for this checksum-pinned TeX source.
        for _ in range(3):
            run = subprocess.run(["pdflatex", "-no-shell-escape", "-interaction=batchmode",
                                  "-halt-on-error", "main.tex"], cwd=folder,
                                 env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                raise ValueError((folder / "main.log").read_text(errors="replace")[-1500:])
        aux = (folder / "main.aux").read_text()
        check(r"\gdef \@abspage@last{19}" in aux, "Unexpected page count")
        check((folder / "main.pdf").read_bytes() == (INPUT / "manuscript.pdf").read_bytes(),
              "The rebuilt PDF differs. Check the TeX Live version and the pinned epoch.")
        print("Three local pdfLaTeX passes reproduced the supplied 19-page PDF byte for byte.")
    return {label: (num,int(page)) for label,num,page in
            re.findall(r"^\\newlabel\{([^}]+)\}\{\{([^}]+)\}\{(\d+)\}", aux, re.M)}


def pages(data):
    loc = typeset(data)
    raw = subprocess.check_output(["pdftotext","-layout",INPUT / "manuscript.pdf","-"])
    pages = [p for p in raw.decode().split("\f") if p.strip()]
    check(len(pages) == 19, "Wrong number of nonempty pages")
    rows = ["label\tkind\tnumber\tpdf_page\tsource\tline"]
    for key,(kind,file,line) in labelled(data).items():
        number,page = loc[key]
        num = re.escape(number)
        if kind == "equation":
            pattern = rf"\({num}\) *$"
        elif kind == "table":
            pattern = rf"^ *Table {num}:"
        else:
            pattern = rf"^{HEADINGS[kind]} {num}\."
        check(re.search(pattern, pages[page-1], re.M), f"{key} not found on page {page}")
        rows.append("\t".join((key,kind,number,str(page),file,str(line))))
    print("Page locations agree for 23 equations, Table 1 and all 8 numbered results.")
    return ("\n".join(rows)+"\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="Save page map to a new TSV instead of checking")
    args = parser.parse_args()
    authenticate()
    table = pages(sources())
    if args.save:
        with args.save.open("xb") as stream:
            stream.write(table)
    else:
        check((HERE / "labels.tsv").read_bytes() == table, "Different page map")
        print("labels.tsv matches the source, auxiliary labels and PDF text.")


if __name__ == "__main__":
    main()
