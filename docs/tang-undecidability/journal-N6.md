# Journal N6 (AanderaaCohen.lean)

- 2026-11-29: start (after N5, N2, N4). §2.9 already read. Plan: θsrc/θtgt (match on D), θsrc_tt/θtgt_tt,
  θsrc_inj/θtgt_inj, goodness lemma via θ_mem_TS_iff_of_preimage + src_preimage_halting + bridges;
  acDatum/acDatum_φ; acTower; tGen; AC; helper tower_letter_rel' (subst on ds[i] = d) to avoid
  dependent-type issue with (quads.map acDatum)[j]; Lemma 7 by ReflTransGen.head_induction_on;
  tGen_le; ac_main via t_comm_iff + tower_good + tt_mem_TS. Next: write file.
- Wrote AanderaaCohen.lean draft; compiling.
- Fix: clear hp before head_induction_on. Recompiling.
- Compiles clean with lake env lean. Running targeted lake build + axioms (scratch-N5/AxiomsN6.lean).
- Build clean, axioms OK. Adding helper acTower_hys for N7 (converts towerLift hypothesis to θsrc/θtgt form).
- DONE (2026-11-29). `lake build QuiverMutation.WordProblem.AanderaaCohen` clean, no warnings.
  Axioms of ac_main, halting_mem_tGen (and others): [propext, Classical.choice, Quot.sound].
  ac_main statement exactly as §3. Extras: M_ne_zero, θsrc_inj, θtgt_inj, θsrc_mem_TS_iff, tower_letter_rel',
  acTower_letter_rel, acTower_letter_mem_tGen, acDatum_good, acTower_hys (for N7's towerLift).
