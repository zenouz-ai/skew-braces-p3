#!/bin/bash
# Builds main.pdf. The numbers of the statements in the other paper are read from ../paper/main.tex.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d); cp ../paper/main.tex ../paper/refs.bib "$T"
tectonic --keep-intermediates "$T/main.tex" >/dev/null 2>&1
python3 - "$T/main.aux" > mainrefs.tex <<'P'
import re,sys
print("% Written by build.sh: numbers of the statements in ../paper/main.tex")
for l,n in re.findall(r"\\newlabel\{([a-z]+:[A-Za-z0-9]+)\}\{\{([^}]*)\}",open(sys.argv[1]).read()):
    print(r"\expandafter\def\csname mp@%s\endcsname{%s}"%(l,n))
P
tectonic main.tex
