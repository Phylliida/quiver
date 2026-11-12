#!/bin/bash
cd /home/bepis/math/quiver-mutation/docs/moonshots/window
for f in py_selftest py_r4b3 py_r4b2; do timeout 2400 python3 code/t2_gstats.py out/t2_$f.jsonl file ../tools/data/$f.jsonl; done
timeout 5400 python3 code/t2_gstats.py out/t2_rand1.jsonl rand 1 400
echo done > out/run_t2.done
