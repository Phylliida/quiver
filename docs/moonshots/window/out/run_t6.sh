cd /home/bepis/math/quiver-mutation/docs/moonshots/window
timeout 1200 python3 code/t6_coverage.py out/t6_r4b2.jsonl ../tools/data/py_r4b2.jsonl 6
timeout 1200 python3 code/t6_coverage.py out/t6_r4b3s.jsonl ../tools/data/py_r4b3.jsonl 6
timeout 1200 python3 code/t6_coverage.py out/t6_cases_r5.jsonl ../tools/data/cases_r5.jsonl 6
timeout 3600 python3 code/t6_coverage.py out/t6_r5b1all.jsonl r5b1all 6
timeout 5400 python3 code/t6_coverage.py out/t6_r4b3all.jsonl r4b3all 6
timeout 7200 python3 code/t6_coverage.py out/t6_r5b2rand.jsonl r5b2rand 6
echo done > out/run_t6.done
