# Readable decidability proof (reusing the search rule) — journal

## 2026-11-29 start
- Task: READABLE-DECIDE-BLUEPRINT.md. Plan: read blueprint, then R0 refactor (light Search base), then
  cand_of_seed, then Readable/Decide.lean.
- R0 plan: SearchDefs becomes the light base (imports ZEmptyCPlus, EigenBounds, SpectralExists, DominantLimit;
  `EigenLines` := same body as TermMain's EigenCheck); chain SearchDefs → SearchCong → SearchConn → SearchFin →
  SearchHalt is light; SearchSound (Theorem S via visited_lift, best class, adjS_correct_best) is the heavy leaf.
  Closure checker: scratchpad closure.py (parses import lines transitively).
- R0 done: light chain builds; closure of SearchHalt has no Wide/Cap/Term (closure.py). SearchSound (heavy)
  builds; root builds; Axioms5 OK. Committing.
