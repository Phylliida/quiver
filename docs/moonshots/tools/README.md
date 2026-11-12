# Shared tools for the moonshot agents (copied from the Theorem P session, 2026-11-11)
All scripts import ../../../mutation_acyclic.py (exact solver). Data: data/py_*.jsonl = stored exact results
(fields u = upper triangle, answer, comps[...]); data/cases_r5.jsonl = hard rank-5 inputs.
- conjP_check.py: gram(C,U0), topo(X) (seed order from c-vectors), chordless_cycles(B), wind, prescribed_ok(B, order)
  (= order in Lambda(B)), wiggle_class, fn_proper, naive_proper; main() = numerical check of Theorem P.
- tp_classes.py: classes(B) = one linear order per class of Lambda(B) (brute force over (n-1)! cyclic orders).
- cmp_cls.py: decide_tp(B) = Corollary 7.4 version (orders = classes of Lambda(B)); compares with stored results.
- cmp_tp.py: n-rotations shortcut (INVALID in general, see writeup Example 7.7).
- pp_single.py: orient(B, lam); per-class certification test on YES quivers.
- pp_reflect.py: seed-order orientations of a fixed seed over acyclic initial seeds (sink/source mutations).
- cutform.py: cut-form classes O_G (B arrows with arrows from outside G into G reversed) within Lambda(B).
- pp_tail.py: Example 7.7 family (cyclic triangle + pendant tail).
- papers/: arXiv sources of Fomin-Neville COQ (2406.03604) and Neville ATP (2409.17832).
Note: tp_classes.py truncates sys.argv when imported (legacy); capture argv before importing it.
