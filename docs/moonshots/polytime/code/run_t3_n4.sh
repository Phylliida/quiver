#!/bin/bash
# T3 at n = 4: all generators of thmg x2_validate
cd /home/bepis/math/quiver-mutation/docs/moonshots/polytime
for spec in "e1 1000" "e2 600" "deep 300" "hyp 400" "rand 400"; do
  set -- $spec
  timeout 7000 python3 -u code/t3_frames.py out/t3_${1}_n4.jsonl $1 4 0 $2 56 1800 > out/t3_${1}_n4.log 2>&1
done
