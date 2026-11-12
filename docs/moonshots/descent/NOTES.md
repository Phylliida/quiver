# Descent-length moonshot — NOTES (journal)

## 2026-11-11 start
- Plan: read writeup §§2–7, solver code, tools README; then experiments (a), theory (b), report (c).
- code/dlib.py: float mirror of M.descent (checked: identical G and step counts vs exact on samples; grid s_0=1 gives
  exact 'zero' heights -> skip j=0), YES-instance generator with tracked C, seed_order from C^T U0 C.
- E1 (code/e1_random.py): random YES instances, n=3..6, W in {1,2,3,5}, L in {0..20}; descents at seed order, grid j=1..2n.
