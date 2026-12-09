import QuiverMutation.PAIndepStair.StairGrowth
import QuiverMutation.PAIndepStair.Table
import QuiverMutation.PAIndepStair.StairMain

/-! Axiom check for the Stair26 development (agents MIRA2S, MIRA2S2). -/

-- ordinal half (MIRA2S)
#print axioms PAIndepStair.stairStd_parse
#print axioms PAIndepStair.greedy
#print axioms PAIndepStair.battle_terminates
#print axioms PAIndepStair.battle_long
#print axioms PAIndepStair.play_hardy
#print axioms PAIndepStair.stair_battle_long
-- machine half and assembly (MIRA2S2)
#print axioms PAIndepStair.cut_law
#print axioms PAIndepStair.blank_law
#print axioms PAIndepStair.step_run
#print axioms PAIndepStair.primrec_stairStage
#print axioms PAIndepStair.stairSource
#print axioms PAIndepStair.stair_never_stops_beeping
#print axioms PAIndepStair.stair_beeps_slowly
#print axioms PAIndepStair.stair_family_mutEquiv
#print axioms PAIndepStair.stair_family_computable
#print axioms PAIndepStair.stair_independence
#print axioms PAIndepStair.stair_pa_independent
