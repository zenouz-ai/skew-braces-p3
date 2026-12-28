#!/usr/bin/env python3
"""Check that the Lean tags in paper/main.tex match the state of Lean.

\\lean{A,B}: every name must exist and use only the standard axioms.
\\leandraft{A,B}: every name must exist and still depend on `sorry`.
Every numbered statement must have \\lean, \\leandraft or \\notlean (not in Lean, with the reason).
Run after `lake build`. A path ending in .tex checks that paper instead. With --pdf, also compile that paper.
"""
import re, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
paper = Path(next((a for a in sys.argv[1:] if a.endswith(".tex")), root / "paper/main.tex"))
tex = re.sub(r"(?<!\\)%.*", "", paper.read_text())
body = tex.split(r"\begin{document}", 1)[1]


def names(tag):
    found = re.findall(r"\\%s\{([^}]*)\}" % tag, body)
    return sorted({n.strip() for group in found for n in group.split(",")})


proved, draft = names("lean"), names("leandraft")
code = "import SkewBraces\nopen SkewBraces SkewBraces.OrderP3 SkewBraces.OrderP4 SkewBraces.SkewBrace\n"
code += "".join(f"#print axioms {n}\n" for n in proved + draft)
run = subprocess.run(["lake", "env", "lean", "--stdin"], input=code, text=True,
                     capture_output=True, cwd=root / "lean_src")
allowed = {"propext", "Classical.choice", "Quot.sound"}
printed = {}
for full, found in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend)", run.stdout):
    printed[full] = {a.strip() for a in found.split(",") if a.strip()}
# Two theorems can end in the same name, so take the shortest full name that ends in the tag.
axioms = {}
for n in proved + draft:
    full = [f for f in printed if ("." + f).endswith("." + n)]
    if full:
        axioms[n] = printed[min(full, key=len)]

bad = []
statements = re.findall(r"\\begin\{(maintheorem|theorem|proposition|lemma|corollary|example|remark|definition)\}(.*?)\\end\{\1\}",
                        body, re.S)
for kind, text in statements:
    if not re.search(r"\\(lean|leandraft|notlean)\{", text):
        label = re.search(r"\\label\{([^}]*)\}", text)
        bad.append(f"{kind} {label[1] if label else text[:60]!r}: no \\lean or \\notlean")
for n in proved:
    if n not in axioms:
        bad.append(f"{n}: not found in Lean")
    elif axioms[n] - allowed:
        bad.append(f"{n}: tagged as proved, but uses {sorted(axioms[n] - allowed)}")
for n in draft:
    if n not in axioms:
        bad.append(f"{n}: not found in Lean")
    elif "sorryAx" not in axioms[n]:
        bad.append(f"{n}: now proved in Lean, so write its proof and change the tag to \\lean")
print("\n".join(bad))
print(f"{len(statements)} statements, all labelled" if not any("no \\lean" in b for b in bad) else "Statements without a label")
print(f"{len(proved)} names proved, {len(draft)} drafts, {body.count(chr(92) + 'openproof{')} open proofs in the paper")
if bad:
    sys.exit("FAIL")
if "--pdf" in sys.argv:
    subprocess.run(["tectonic", paper.name], check=True, cwd=paper.resolve().parent)
print("PASS")
