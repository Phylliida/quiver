#!/bin/bash
# T3 batch 2: more n = 4 seeds (disjoint from batch 1), and n = 5, 6, 7 (8 as a bonus)
cd /home/bepis/math/quiver-mutation/docs/moonshots/polytime
run() { timeout 9000 python3 -u code/t3_frames.py out/t3_${1}_n${2}_b${3}.jsonl $1 $2 $3 $4 56 1800 > out/t3_${1}_n${2}_b${3}.log 2>&1; }
run e1 4 1000 3000; run e2 4 600 1400; run deep 4 300 700; run hyp 4 400 1100; run rand 4 400 1100
for n in 5 6 7; do
  run e1 $n 0 1500; run e2 $n 0 1000; run deep $n 0 400; run hyp $n 0 600; run rand $n 0 600
done
run e1 8 0 500; run e2 8 0 300; run rand 8 0 200
