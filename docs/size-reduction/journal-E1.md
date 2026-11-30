# journal-E1 (S-E1 PerProgramS)
- Mon Nov 30 01:18:51 AM PST 2026: start. Reading Tang/InstanceS.lean (A5) API: quiverOfS, isTrivial_iff_mutEquivS, NTS.
- Mon Nov 30 01:18:56 AM PST 2026: reading InstanceS lines 1-30, 129-202
- Mon Nov 30 01:19:58 AM PST 2026: writing Exec/PerProgramS.lean: B (srcQB/tgtQB), AB (srcQ2/tgtQ2, isTrivial_iff_mutEquiv2, NTS_twoGen), TM0 A/AB (halts_iff_mutEquivS/AB, NS_eq, NAB_eq), std ABC (srcQuiverStd, std_halts_iff_mutEquiv, NStd_eq), Antihydra/K211/K215 instances (+ TM0-table forms via *_std_iff)
- Mon Nov 30 01:20:19 AM PST 2026: PerProgramS builds first try; #eval AB [270052, 9169252, 9342052], ABC [68452, 2046052, 2084452] = §5.3. Axioms check
- Mon Nov 30 01:20:37 AM PST 2026: axioms standard; adding axiom comment, final build
- DONE S-E1 (+S-E2) (2026-11-30): lean/QuiverMutation/Exec/PerProgramS.lean.
  Presentations: srcQB/tgtQB + isTrivial_iff_mutEquivB (B), srcQ2/tgtQ2 + isTrivial_iff_mutEquiv2 (A+B), mT_twoGen = 8(1+r),
  NTS_twoGen = 400r+452, NT_twoGen. TM0 tables: halts_iff_mutEquivS + NS_eq (A), halts_iff_mutEquivAB + NAB_eq = 1600q+1252.
  Std machines: srcQuiverStd/tgtQuiverStd, std_halts_iff_mutEquiv (A+B+C), NStd_eq = 3200(Q+1)(nS+1)+1252.
  Instances: antihydraM_halts_iff / antihydraM_N = 68452; k211M_halts_iff / k211M_N = 2046052; k215M_halts_iff / k215M_N = 2084452;
  TM0-table forms antihydra_halts_iffM, zf_halts_iffM, zf215_halts_iffM. #eval: AB 270052/9169252/9342052, ABC 68452/2046052/2084452 (= §5.3).
