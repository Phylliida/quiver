# Rust port of mutation_acyclic — progress notes

## Current state
- 2026-11-11: started. Reading mutation_acyclic.py / mutationAcyclic.js.

## Plan
1. Read Python reference + JS port; understand algorithm & output shapes.
2. Write Rust crate (lib + bin + wasm feature).
3. Compare vs py_*.jsonl / js_*.jsonl on all cases_*.jsonl.
4. wasm-pack build, Node test, integrate into quiver3.html worker, headless Chromium test.
5. Timing table.

## Log
