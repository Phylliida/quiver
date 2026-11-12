#!/usr/bin/env bash
# Rust orders=auto against the stored Python reference outputs (tests/data/py_auto_*.jsonl, made with run_py_auto.py):
#   bash tests/check_auto.sh [BINARY]          (default: dist/mutation-acyclic)
# Every line must report 0 differences (strict: answer, reason, certificate, mutation path, scheduler stats).
H=$(cd "$(dirname "$0")" && pwd); BIN=${1:-$H/../dist/mutation-acyclic}; D=$H/data; T=$(mktemp -d)
run() { # name [env...]
  local name=$1; shift
  [ -f "$D/py_auto_$name.jsonl" ] || { echo "$name: no reference (run run_py_auto.py)"; return; }
  env "$@" "$BIN" --batch "$D/cases_$name.jsonl" > "$T/rs_$name.jsonl" && python3 "$H/cmp_full.py" "$D/py_auto_$name.jsonl" "$T/rs_$name.jsonl"
}
run v619                                            # the 619 validation quivers
run r5b                                             # rank-5 set b (11 of the 36 rank-5 cases took >600 s in Python 'all')
run rand                                            # 2160 random quivers, n = 3..10
run skip MA_AUTO_SKIP=vortex,sub3,comb              # without the early filters: c-vector certificates, finite search, R2
run late MA_AUTO_LATE=0 MA_AUTO_SKIP=vortex,sub3,comb   # late filters after the first round
run fsdyn MA_AUTO_SKIP=vortex,sub3,comb             # mutated Dynkin quivers, n = 7..9: labelled finite-type search
rm -rf "$T"
