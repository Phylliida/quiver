Test inputs (upper tuples, one per line) and reference outputs of mutation_acyclic.py (py_*.jsonl) and of
js/mutationAcyclic.js (js_r4b2.jsonl), in the format of run_py.py / run_js.js. Compare a run with
    python3 compare.py py_r4b2.jsonl rs_r4b2.jsonl
where rs_r4b2.jsonl comes from `mutation-acyclic --batch cases_r4b2.jsonl` or `node ../run_wasm.js cases_r4b2.jsonl`.
Rank-5 per-case runs: see ../run_dir.sh and ../compare_all.py (directories with cN.jsonl, cN.<engine>.{out,time}).
