#!/usr/bin/env bash
# full correctness batch (sequential batches, 40 procs each)
cd /home/bepis/math/quiver-mutation/docs/moonshots/polytime/affine-elem
python3 test_elem.py out/std_10000.jsonl 100000 10000 40 std > out/std_10000.log 2>&1
python3 test_elem.py out/ties_5000.jsonl 200000 5000 40 ties > out/ties_5000.log 2>&1
python3 test_elem.py out/eqT_3000.jsonl 300000 3000 40 eqT > out/eqT_3000.log 2>&1
python3 test_elem.py out/closed_3000.jsonl 400000 3000 40 closed > out/closed_3000.log 2>&1
python3 test_elem.py out/bigX_1500.jsonl 500000 1500 40 bigX > out/bigX_1500.log 2>&1
