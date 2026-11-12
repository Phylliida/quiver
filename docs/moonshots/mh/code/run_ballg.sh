#!/bin/sh
# usage: run_ballg.sh n R limit seedfile outprefix nproc timeout
n=$1; R=$2; L=$3; SF=$4; OP=$5; NP=$6; TO=$7
split -n r/$NP -d "$SF" "$OP.part."
for f in "$OP".part.*; do
  timeout "$TO" ./cpp/${BIN:-ballg} "$n" "$R" "$L" < "$f" > "$f.out" 2>&1 &
done
wait
cat "$OP".part.*.out | command grep -h "TOTAL\|VIOL\|G2" > "$OP.summary"
