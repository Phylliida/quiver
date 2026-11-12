Test inputs (upper tuples, one per line) and reference outputs of mutation_acyclic.py (py_*.jsonl) and of
js/mutationAcyclic.js (js_r4b2.jsonl), in the format of run_py.py / run_js.js. Compare a run with
    python3 compare.py py_r4b2.jsonl rs_r4b2.jsonl
where rs_r4b2.jsonl comes from `mutation-acyclic --batch cases_r4b2.jsonl` or `node ../run_wasm.js cases_r4b2.jsonl`.
Rank-5 per-case runs: see ../run_dir.sh and ../compare_all.py (directories with cN.jsonl, cN.<engine>.{out,time}).

orders='auto' references (2026-11-12), made with ../run_py_auto.py from the current mutation_acyclic.py, in the same
format plus scheduler stats; compare with ../cmp_full.py, or run all of them with ../check_auto.sh:
    cases_v619   the 619 validation quivers (docs/moonshots/integration/validate_auto_results.jsonl)
    cases_r5b    16 rank-5 quivers (set b of the all-orders timing runs)
    cases_rand   2160 random quivers, n = 3..10
    cases_skip   v619 + r5b with MA_AUTO_SKIP=vortex,sub3,comb (reaches c-vector certificates, finite search, R2)
    cases_late   3035 quivers with MA_AUTO_LATE=0 MA_AUTO_SKIP=vortex,sub3,comb (late filters after one round)
    cases_fsdyn  84 mutated Dynkin quivers, n = 7..9, with MA_AUTO_SKIP=vortex,sub3,comb (labelled finite search)
    cases_tails  27 triangles (1,2,2) with a pendant path at vertex 2 (3 orientations), n = 10..18, MA_AUTO_SKIP=comb
    py_auto_skipfb / py_auto_latefb: cases_skip / cases_late with ...,select added to MA_AUTO_SKIP (SELECT skipped:
                 the class-search fallback)
Since 2026-11-12 (Python aa48fdd, 613f9c2, 19f15b0) 'auto' runs SELECT after the filters; all py_auto_* were
regenerated then.
auto_units.jsonl: building blocks of 'auto' (../gen_auto_units.py), checked by ../auto_units.rs (cargo test).
select_units.jsonl: building blocks of SELECT (../gen_select_units.py), checked by ../select_units.rs (cargo test).
The reflection class `cls` is omitted by the drivers for large n (Python, JS: n > 7; Rust: n > 8).
