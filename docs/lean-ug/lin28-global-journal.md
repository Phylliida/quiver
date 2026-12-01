# Lin28 global layer (prover log 28 §1, §6–§10) — journal (helper: global)

## 2026-11-30 start
- Owned files: lean/QuiverMutation/Lin28/{Causal,Strategy,Count,Final}.lean.
- Other agent (local layer): Lin28/Local*.lean + docs/lean-ug/LIN28-BLUEPRINT.md.
- Step 1: read prover-logs-28.txt (all), V12 prompt §2, log 27; then Lean infra.
- Read log 28 fully. Now V12 prompt §2 (defs) and log 27.
- Read V12 §0–§2, log 27. Now looking at Lean infra (UGPattern, UGRel, AccelReduce, AccelPoly).
- Math check of §6–§8 (first pass): causal chain OK; chain of distinct positions has s+1 ≤ n, so the bound is
  actually log₂(H/h_i(t₁)) ≤ n + L(t₀) − L(t₁) (log 28's n+1 is loose but correct). §7 telescoping OK.
  §3: D = max{1, 2310−P} equals 2310−P whenever h(y) ≥ max_K h (P integer < 2310), so D_start−D_end ≥ T holds.
- Plan for Causal.lean: abstract run g : ℕ → ι → α, height ht, positive-pairing predicate Pos; strong induction
  on first-modification time with invariant H ≤ 2^|C| · Π_{C\{i}} r_k · h_i(t₀), r_k = h_k(t₀)/h_k(t₁).
- Now: check Lean env (lakefile, Mathlib lemma names), then write Lin28/Causal.lean.
- Message from main: §6–§8 checked by hand, no gap; partner bound per move type confirmed; same-bin pairings
  are 1 or 2 only. Agrees with my first pass. Proceeding to write Causal.lean.
- Wrote Causal.lean draft; building QuiverMutation.Lin28.Causal (background).
- Causal.lean builds clean (causal_chain_mul/log/L/L'). Committing; checking for blueprint.
