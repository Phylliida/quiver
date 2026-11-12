#!/usr/bin/env bash
# usage: P=6 bash run_dir.sh DIR TAG MODE TIMEOUT   (MODE = native | wasm); writes DIR/cN.TAG.{out,time}
D=$1; TAG=$2; MODE=$3; T=$4
BIN=${BIN:-/home/bepis/math/quiver-mutation/rust/target/release/mutation-acyclic}
cd "$D"
for f in $(command ls | command grep -E '^c[0-9]+\.jsonl$'); do echo $f; done | \
  TAG=$TAG MODE=$MODE T=$T BIN=$BIN xargs -P ${P:-6} -I{} bash -c '
  f={}; b=${f%.jsonl}; s=$(date +%s%N)
  if [ "$MODE" = native ]; then timeout $T $BIN --batch $f > $b.$TAG.out 2>/dev/null
  else timeout $T node /home/bepis/math/quiver-mutation/rust/tests/run_wasm.js $f > $b.$TAG.out 2>/dev/null; fi
  rc=$?; echo "$rc $(( ($(date +%s%N) - s) / 1000000 ))" > $b.$TAG.time'
