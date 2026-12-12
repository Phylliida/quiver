#!/usr/bin/env bash
# Spec gate for the QuiverMutation library (see docs/SPEC.md).
#
#  1. lean/QuiverMutation/Spec/Spec.lean imports only Mathlib, and its SHA-256 equals the pinned value in
#     lean/QuiverMutation/Spec/SPEC_DIGEST (so the reviewed statements cannot change silently);
#  2. every `def specX` of Spec.lean has `theorem checkX : Spec.specX ...` and `#print axioms Spec.Check.checkX`
#     in Check.lean;
#  3. `lake build QuiverMutation.Spec.Check` succeeds;
#  4. every `#print axioms` line (re-elaborated with `lake env lean`) lists only propext, Classical.choice,
#     Quot.sound (or no axioms), and there is one such line per check theorem;
#  4b. the same for the computability companion lean/QuiverMutation/CompMA/SpecComp.lean (SPECCOMP_DIGEST);
#  5. forbidden-token scan over lean/QuiverMutation/ (comments, docstrings and string literals removed):
#     sorry, admit, native_decide, implemented_by, extern, and `axiom` declarations.
#
# Usage: scripts/spec_gate.sh            (run all checks)
#        scripts/spec_gate.sh --pin      (recompute and write SPEC_DIGEST, then run all checks)
# Environment: LEAN_BIN (default /home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin).
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
LEANDIR="$ROOT/lean"
SPECDIR="$LEANDIR/QuiverMutation/Spec"
SPEC="$SPECDIR/Spec.lean"
CHECK="$SPECDIR/Check.lean"
DIGEST_FILE="$SPECDIR/SPEC_DIGEST"
export PATH="${LEAN_BIN:-/home/bepis/math/.toolchains/lean-4.30.0-rc2-linux/bin}:$PATH"
G="command grep"
fail=0
say() { printf '%s\n' "$*"; }
bad() { printf 'FAIL: %s\n' "$*"; fail=1; }

# --- 1. imports and digest -------------------------------------------------------------------------------
digest="$(sha256sum "$SPEC" | cut -d' ' -f1)"
if [ "${1:-}" = "--pin" ]; then
  printf '%s\n' "$digest" > "$DIGEST_FILE"
  say "pinned SPEC_DIGEST = $digest"
fi
nonmathlib="$($G -E '^[[:space:]]*import[[:space:]]' "$SPEC" | $G -vE '^[[:space:]]*import[[:space:]]+Mathlib(\.[A-Za-z0-9_.]+)?[[:space:]]*$' || true)"
[ -z "$nonmathlib" ] && say "ok: Spec.lean imports only Mathlib" || bad "Spec.lean has non-Mathlib imports: $nonmathlib"
pinned="$(tr -d '[:space:]' < "$DIGEST_FILE" 2>/dev/null || true)"
[ "$digest" = "$pinned" ] && say "ok: Spec.lean SHA-256 matches SPEC_DIGEST ($digest)" \
  || bad "Spec.lean SHA-256 $digest differs from pinned '$pinned' (review the change, then run with --pin)"

# --- 2. one check theorem per spec ------------------------------------------------------------------------
specs="$($G -oE '^def spec[A-Za-z0-9_]+' "$SPEC" | sed 's/^def spec//' | sort)"
nspec=0
for s in $specs; do
  nspec=$((nspec + 1))
  $G -qE "^theorem check$s : Spec\.spec$s( |$)" "$CHECK" || bad "no 'theorem check$s : Spec.spec$s' in Check.lean"
  $G -qE "^#print axioms Spec\.Check\.check$s[[:space:]]*$" "$CHECK" || bad "no '#print axioms Spec.Check.check$s'"
done
say "ok: $nspec headline specs, each with a check theorem and an axiom print (failures above if not)"

# --- 3. build -------------------------------------------------------------------------------------------
cd "$LEANDIR" || exit 2
if lake build QuiverMutation.Spec.Check > /tmp/spec_gate_build.$$ 2>&1; then
  say "ok: lake build QuiverMutation.Spec.Check"
else
  $G -E '^error' /tmp/spec_gate_build.$$ | head -20
  bad "lake build QuiverMutation.Spec.Check failed (log: /tmp/spec_gate_build.$$)"
fi

# --- 4. axioms --------------------------------------------------------------------------------------------
lake env lean QuiverMutation/Spec/Check.lean > /tmp/spec_gate_axioms.$$ 2>&1
naxl=0
while IFS= read -r line; do
  naxl=$((naxl + 1))
  name="$(printf '%s' "$line" | sed -E "s/.*'([^']+)' (depends on axioms|does not depend).*/\1/")"
  if printf '%s' "$line" | $G -q "does not depend on any axioms"; then continue; fi
  axs="$(printf '%s' "$line" | sed -E 's/.*depends on axioms: \[(.*)\].*/\1/' | tr ',' '\n' | tr -d ' ')"
  for a in $axs; do
    case "$a" in
      propext|Classical.choice|Quot.sound) ;;
      *) bad "$name uses axiom $a" ;;
    esac
  done
done < <($G -E "depends on axioms|does not depend on any axioms" /tmp/spec_gate_axioms.$$)
nprint="$($G -cE '^#print axioms' "$CHECK")"
if $G -qE '(^|: )error' /tmp/spec_gate_axioms.$$; then bad "lake env lean Check.lean reported errors"; fi
[ "$naxl" -eq "$nprint" ] && [ "$naxl" -eq "$nspec" ] \
  && say "ok: $naxl axiom reports, all within {propext, Classical.choice, Quot.sound}" \
  || bad "axiom reports: $naxl lines, $nprint #print axioms commands, $nspec specs"

# --- 4b. computability companion (CompMA/SpecComp.lean, Mathlib only, pinned) --------------------------------
COMPDIR="$LEANDIR/QuiverMutation/CompMA"
CSPEC="$COMPDIR/SpecComp.lean"; CCHECK="$COMPDIR/CheckComp.lean"; CDIGEST_FILE="$COMPDIR/SPECCOMP_DIGEST"
cdigest="$(sha256sum "$CSPEC" | cut -d' ' -f1)"
[ "${1:-}" = "--pin" ] && { printf '%s\n' "$cdigest" > "$CDIGEST_FILE"; say "pinned SPECCOMP_DIGEST = $cdigest"; }
cnonml="$($G -E '^[[:space:]]*import[[:space:]]' "$CSPEC" | $G -vE '^[[:space:]]*import[[:space:]]+Mathlib(\.[A-Za-z0-9_.]+)?[[:space:]]*$' || true)"
[ -z "$cnonml" ] && say "ok: SpecComp.lean imports only Mathlib" || bad "SpecComp.lean has non-Mathlib imports: $cnonml"
cpinned="$(tr -d '[:space:]' < "$CDIGEST_FILE" 2>/dev/null || true)"
[ "$cdigest" = "$cpinned" ] && say "ok: SpecComp.lean SHA-256 matches SPECCOMP_DIGEST ($cdigest)" \
  || bad "SpecComp.lean SHA-256 $cdigest differs from pinned '$cpinned' (review the change, then run with --pin)"
cspecs="$($G -oE '^def spec[A-Za-z0-9_]+' "$CSPEC" | sed 's/^def spec//' | sort)"; ncspec=0
for s in $cspecs; do
  ncspec=$((ncspec + 1))
  $G -qE "^theorem check$s : SpecComp\.spec$s( |$)" "$CCHECK" || bad "no 'theorem check$s : SpecComp.spec$s' in CheckComp.lean"
  $G -qE "^#print axioms check$s[[:space:]]*$" "$CCHECK" || bad "no '#print axioms check$s' in CheckComp.lean"
done
if lake build QuiverMutation.CompMA.CheckComp > /tmp/spec_gate_cbuild.$$ 2>&1; then
  say "ok: lake build QuiverMutation.CompMA.CheckComp"; rm -f /tmp/spec_gate_cbuild.$$
else
  bad "lake build QuiverMutation.CompMA.CheckComp failed (log: /tmp/spec_gate_cbuild.$$)"
fi
lake env lean QuiverMutation/CompMA/CheckComp.lean > /tmp/spec_gate_caxioms.$$ 2>&1
ncax="$($G -cE 'depends on axioms|does not depend on any axioms' /tmp/spec_gate_caxioms.$$)"
nbadax="$($G -E 'depends on axioms' /tmp/spec_gate_caxioms.$$ | sed -E 's/.*\[(.*)\].*/\1/' | tr ',' '\n' | tr -d ' ' \
  | $G -cvE '^(propext|Classical\.choice|Quot\.sound)$' || true)"
if $G -qE '(^|: )error' /tmp/spec_gate_caxioms.$$; then bad "lake env lean CheckComp.lean reported errors"; fi
[ "$ncax" -eq "$ncspec" ] && [ "$nbadax" -eq 0 ] \
  && say "ok: $ncspec computability specs, $ncax axiom reports, all within {propext, Classical.choice, Quot.sound}" \
  || bad "computability axiom reports: $ncax lines for $ncspec specs, $nbadax non-standard axioms"
rm -f /tmp/spec_gate_caxioms.$$

# --- 5. forbidden tokens ------------------------------------------------------------------------------------
python3 -I - "$LEANDIR/QuiverMutation" > /tmp/spec_gate_scan.$$ <<'PY'
import os, re, sys
root = sys.argv[1]
TOK = re.compile(r"(?<![\w.'])(sorry|admit|native_decide|implemented_by|extern)(?![\w'])"
                 r"|^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected|noncomputable)[ \t]+)*axiom[ \t]", re.M)
def strip(src):
    """Blank out `--` comments, nested `/- -/` comments (incl. docstrings) and string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth == 0 and src.startswith('--', i):
            j = src.find('\n', i); j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j; continue
        if src.startswith('/-', i):
            depth += 1; out.append('  '); i += 2; continue
        if depth > 0 and src.startswith('-/', i):
            depth -= 1; out.append('  '); i += 2; continue
        if depth > 0:
            out.append('\n' if src[i] == '\n' else ' '); i += 1; continue
        if src.startswith("'\"'", i):
            out.append('   '); i += 3; continue
        if src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == '\\' else 1
            out.append(re.sub(r'[^\n]', ' ', src[i:j + 1])); i = j + 1; continue
        out.append(src[i]); i += 1
    return ''.join(out)
hits = 0
for dp, dn, fn in os.walk(root):
    dn.sort()
    for f in sorted(fn):
        if f.endswith('.lean'):
            p = os.path.join(dp, f)
            s = strip(open(p, encoding='utf-8').read())
            for m in TOK.finditer(s):
                hits += 1
                print(f"{os.path.relpath(p, root)}:{s.count(chr(10), 0, m.start()) + 1}: {m.group(0).strip()}")
print(f"HITS {hits}")
PY
nhits="$(tail -1 /tmp/spec_gate_scan.$$ | sed 's/HITS //')"
nraw="$($G -rEwn 'sorry|admit|native_decide|implemented_by|extern' --include='*.lean' "$LEANDIR/QuiverMutation" | wc -l)"
if [ "$nhits" = "0" ]; then
  say "ok: forbidden-token scan clean ($nraw raw grep matches of the tokens, all inside comments/docstrings)"
else
  head -n -1 /tmp/spec_gate_scan.$$
  bad "forbidden-token scan: $nhits hits outside comments"
fi
rm -f /tmp/spec_gate_axioms.$$ /tmp/spec_gate_scan.$$
[ "$fail" -eq 0 ] && rm -f /tmp/spec_gate_build.$$

if [ "$fail" -eq 0 ]; then say "SPEC GATE: PASS"; else say "SPEC GATE: FAIL"; fi
exit "$fail"
