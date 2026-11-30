#!/usr/bin/env bash
# Axiom check of the library, split into parts that each run in well under 90 s.
#
#   scripts/check_axioms.sh            # all parts Tests/Axioms<k>.lean
#   scripts/check_axioms.sh 2 3        # only parts 2 and 3
#   scripts/check_axioms.sh F.lean     # an arbitrary file (path relative to lean/ or absolute)
#
# Runs `lake env lean Tests/Axioms<k>.lean` from `lean/` and fails (exit 1) if any output line reports an axiom
# outside {propext, Classical.choice, Quot.sound}, mentions `sorryAx`, or is an error, if `lean` exits non-zero,
# or if a part prints fewer axiom reports than it has `#print axioms` lines.
set -u
cd "$(dirname "$0")/.." || exit 1
TC="$HOME/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin"
[ -d "$TC" ] && export PATH="$TC:$PATH"

if [ "$#" -eq 0 ]; then
  parts=$(command ls Tests/Axioms[0-9]*.lean | command sed 's/[^0-9]//g' | sort -n)
else
  parts="$*"
fi

std_ok() {  # $1: comma-separated axiom list; succeed iff all are standard
  local IFS=','
  for a in $1; do
    a="${a// /}"
    case "$a" in
      propext|Classical.choice|Quot.sound|"") ;;
      *) return 1 ;;
    esac
  done
  return 0
}

fail=0; tprint=0; tres=0; tbad=0
for k in $parts; do
  case "$k" in *.lean) f="$k" ;; *) f="Tests/Axioms$k.lean" ;; esac
  [ -f "$f" ] || { echo "missing $f"; fail=1; continue; }
  start=$(date +%s)
  out=$(lake env lean "$f" 2>&1); rc=$?
  # join wrapped axiom lists (continuation lines start with a space)
  out=$(printf '%s' "$out" | command sed ':a;N;$!ba;s/\n / /g')
  secs=$(( $(date +%s) - start ))
  nprint=$(command grep -c '^#print axioms' "$f")
  nres=$(printf '%s\n' "$out" | command grep -c 'depends on axioms: \[\|does not depend on any axioms')
  bad=0
  while IFS= read -r line; do
    case "$line" in
      *"depends on axioms: ["*|*"axioms used by any of them: ["*)
        list="${line##*\[}"; list="${list%%\]*}"
        std_ok "$list" || { echo "  NON-STANDARD: $line"; bad=$((bad + 1)); } ;;
    esac
    case "$line" in
      *sorryAx*) echo "  SORRY: $line"; bad=$((bad + 1)) ;;
    esac
    if printf '%s' "$line" | command grep -qE ':[0-9]+:[0-9]+: error|^error|uncaught exception'; then
      echo "  ERROR: $line"; bad=$((bad + 1))
    fi
  done <<< "$out"
  [ "$rc" -ne 0 ] && { echo "  lean exited with code $rc"; bad=$((bad + 1)); }
  [ "$nres" -lt "$nprint" ] && { echo "  only $nres axiom reports for $nprint #print axioms lines"; bad=$((bad + 1)); }
  extra=$(printf '%s\n' "$out" | command grep -E 'QuiverMutation constants|no line starts with' || true)
  [ -n "$extra" ] && printf '%s\n' "$extra" | command sed 's/^/  /'
  if [ "$bad" -eq 0 ]; then st=OK; else st=FAIL; fail=1; fi
  echo "part $k: $nprint #print axioms lines, $nres reports, $bad problems, ${secs}s: $st"
  tprint=$((tprint + nprint)); tres=$((tres + nres)); tbad=$((tbad + bad))
done
echo "total: $tprint #print axioms lines, $tres reports, $tbad problems"
exit $fail
