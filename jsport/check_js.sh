#!/usr/bin/env bash
# JS orders='auto' against the Python references in ref/ (made by make_refs.sh):  bash check_js.sh [SET...]
# Each set runs in SHARDS parallel node processes (default 8); results go to out/js_<set>.jsonl.
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$H/out"; K=${SHARDS:-8}
# sets fb_X: case file of X with SELECT skipped as well (exercises the fallback class search); all_X: orders 'all'
ordof() { [ "${1#all_}" != "$1" ] && echo all || echo auto; }
casef() { local s=${1#fb_}; echo ${s#all_}; }
envof() { local s=${1#fb_} x=; [ "$s" != "$1" ] && x=select; case $s in
  skip|fsdyn) echo MA_AUTO_SKIP=vortex,sub3,comb,$x ;;
  late) echo MA_AUTO_LATE=0 MA_AUTO_SKIP=vortex,sub3,comb,$x ;;
  tails) echo MA_AUTO_SKIP=comb,$x ;;
  *) echo MA_AUTO_SKIP=$x ;;
esac; }
sets=${*:-"selftest49 disc tails v619 r5b rand skip late fsdyn r4b2 r4b3 r5 fb_v619 fb_r5b fb_rand fb_skip fb_late fb_fsdyn fb_selftest49 fb_r4b2 fb_r4b3"}
for s in $sets; do
  for ((i = 0; i < K; i++)); do
    env $(envof $s) node "$H/run_js_auto.js" --orders $(ordof $s) --shard $i/$K "$H/cases/cases_$(casef $s).jsonl" > "$H/out/js_$s.$i.part" &
  done
  wait
  cat "$H"/out/js_$s.*.part > "$H/out/js_$s.jsonl" && rm -f "$H"/out/js_$s.*.part
  python3 "$H/compare.py" "$H/ref/py_$s.jsonl" "$H/out/js_$s.jsonl" --quiet
done
