#!/usr/bin/env bash
# Python orders='auto' references for the JS port tests (one background job per set):  bash make_refs.sh [SET...]
# Output: ref/py_<set>.jsonl (format of rust/tests/run_py_auto.py: answer, reason, certificate, path, stats, seconds).
H=$(cd "$(dirname "$0")" && pwd); RUN=$H/run_py_auto_x.py   # = rust/tests/run_py_auto.py plus the knob MA_AUTO_SKIP=...,select
# sets fb_X: case file of X with SELECT skipped as well (exercises the fallback class search); all_X: orders 'all'
ordof() { [ "${1#all_}" != "$1" ] && echo all || echo auto; }
casef() { local s=${1#fb_}; echo ${s#all_}; }
envof() { local s=${1#fb_} x=; [ "$s" != "$1" ] && x=select; case $s in
  skip|fsdyn) echo MA_AUTO_SKIP=vortex,sub3,comb,$x ;;
  late) echo MA_AUTO_LATE=0 MA_AUTO_SKIP=vortex,sub3,comb,$x ;;
  tails) echo MA_AUTO_SKIP=comb,$x ;;
  *) echo MA_AUTO_SKIP=$x ;;
esac; }
sets=${*:-"v619 r5b rand skip late fsdyn selftest49 disc tails r4b2 r4b3 r5 fb_v619 fb_r5b fb_rand fb_skip fb_late fb_fsdyn fb_selftest49 fb_r4b2 fb_r4b3"}
for s in $sets; do
  ( env $(envof $s) python3 "$RUN" "$H/cases/cases_$(casef $s).jsonl" $(ordof $s) 900 > "$H/ref/py_$s.jsonl.tmp" && mv "$H/ref/py_$s.jsonl.tmp" "$H/ref/py_$s.jsonl" ) &
done
wait
