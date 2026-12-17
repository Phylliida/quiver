#!/usr/bin/env bash
# Works in the source snapshot and in the full repository. Requires Lake/Lean and Python 3.
set -euo pipefail
cd "$(dirname "$0")/../../../lean"
lake build QuiverMutation.TwoPages.Audit
# Recheck the actual guards and collect fresh reports even when Lake replays a cached log.
f=QuiverMutation/TwoPages/Audit.lean
lake env lean -DautoImplicit=false "$f" | python3 -c '
from pathlib import Path
import re, sys
text = sys.stdin.read()
print(text, end="")
expected = re.findall(r"^#print axioms (\S+)", Path(sys.argv[1]).read_text(), re.M)
if not {"two_pages_in_P", "paper_window", "paper_trial", "decideC_iff", "grid_cost"} <= set(expected):
    raise SystemExit("missing target in audit source")
got = re.findall(r"\x27([^\x27]+)\x27 depends on axioms:\s*\[([^\]]*)\]", text)
if len(got) != len(expected):
    raise SystemExit(f"expected {len(expected)} reports, received {len(got)}")
for name, (decl, axs) in zip(expected, got):
    if decl != "QuiverMutation.TwoPages." + name or set(map(str.strip, axs.split(","))) != {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(f"unexpected axiom report for {name}: {decl}, [{axs}]")
print(f"All {len(got)} dependency reports match.")
' "$f"
