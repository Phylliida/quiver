import QuiverMutation.BooneDeg.System

/-!
# BOONEDEG, part B3: the step function of the tame system

`F x` is the unique functional rule step from `x` (`none` if no functional rule applies).

* `F_rule`: for `r ∈ fRules`, `F (src v) = some (dst v)`;
* `exists_rule_of_F`: conversely every `F`-step is a functional rule step;
* `step_iff`: `Step rules a b ↔ (a, b) is a link ∨ F a = some b`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

/-- The step function (phases `0, …, 4`). -/
noncomputable def F (x : Vec 9) : Option (Vec 9) :=
  if x 0 = 0 then
    if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = x 4 ∧ x 5 = x 6 ∧ x 7 = x 8 then
      some (mk9 1 s0 c0 (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)) else none
  else if x 0 = 1 then
    if x 2 % Mz = c0 then
      if x 3 % 3 = 1 then
        some (mk9 1 (x 1) (Mz ^ 2 * (x 2 / Mz) + (Mz * b1 + c0)) (x 3 / 3) (x 4) (x 5) (x 6) (x 7) (x 8))
      else if x 3 = 0 then
        some (mk9 2 (x 1) (Mz ^ 3 * (x 2 / Mz) + (Mz ^ 2 * b0 + Mz * b1 + c0)) 0 (x 4) (x 5) (x 6) (x 7)
          (x 8))
      else none
    else none
  else if x 0 = 2 then
    if x 3 = 0 then
      if x 5 = 0 then some (mk9 3 (x 1) (x 2) 0 (x 4) 0 (x 6) (x 7) (x 8))
      else if x 2 % Mz = c0 ∧ x 5 % 3 = 1 then
        some (mk9 2 (x 1) (Mz ^ 2 * (x 2 / Mz) + (Mz * b1 + c0)) 0 (x 4) (x 5 / 3) (x 6) (x 7) (x 8))
      else none
    else none
  else if x 0 = 3 then
    if x 3 = 0 ∧ x 5 = 0 then
      if x 7 % 3 = 1 then
        (U.step (x 1, x 2)).map fun p => mk9 3 p.1 p.2 0 (x 4) 0 (x 6) (x 7 / 3) (x 8)
      else if x 1 = 0 ∧ x 2 = 0 ∧ x 7 = 0 then some (mk9 4 0 0 0 (x 4) 0 (x 6) 0 (x 8))
      else none
    else none
  else if x 0 = 4 then
    if x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 5 = 0 ∧ x 7 = 0 then
      if x 6 % 3 = 1 then some (mk9 4 0 0 0 (x 4) 0 (x 6 / 3) 0 (x 8))
      else if x 6 = 0 ∧ x 8 % 3 = 1 then some (mk9 4 0 0 0 (x 4) 0 0 0 (x 8 / 3))
      else none
    else none
  else none

theorem three_ne (p : ℤ) : 3 * p + 1 ≠ 0 := by omega

theorem c0_emod : c0 % Mz = c0 := Int.emod_eq_of_lt c0_nonneg c0_lt

/-! ### Every functional rule step is an `F`-step -/

theorem F_rule {r : CRule 9} (hr : r ∈ fRules) (v : Vec r.rank) :
    F (r.src.toEmb.point v) = some (r.dst.toEmb.point v) := by
  simp only [fRules, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨q, hq, rfl⟩
  · show F (sigSrc.toEmb.point v) = some (startDst.toEmb.point v)
    rw [sigSrc_point, startDst_point]
    simp [F, σ]
  · show F (bePopSrc.toEmb.point v) = some (bePopDst.toEmb.point v)
    rw [bePopSrc_point, bePopDst_point]
    simp [F, emod_c0, ediv_c0, emod3, ediv3, c0_emod]
  · show F (beEndSrc.toEmb.point v) = some (beEndDst.toEmb.point v)
    rw [beEndSrc_point, beEndDst_point]
    simp [F, emod_c0, ediv_c0, c0_emod]
  · show F (bpPopSrc.toEmb.point v) = some (bpPopDst.toEmb.point v)
    rw [bpPopSrc_point, bpPopDst_point]
    simp [F, emod_c0, ediv_c0, emod3, ediv3, three_ne, c0_emod]
  · show F (bpEndSrc.toEmb.point v) = some (bpEndDst.toEmb.point v)
    rw [bpEndSrc_point, bpEndDst_point]
    simp [F]
  · show F (accSrc.toEmb.point v) = some (accDst.toEmb.point v)
    rw [accSrc_point, accDst_point]
    simp [F]
  · show F (erPSrc.toEmb.point v) = some (erPDst.toEmb.point v)
    rw [erPSrc_point, erPDst_point]
    simp [F, emod3, ediv3]
  · show F (erTSrc.toEmb.point v) = some (erTDst.toEmb.point v)
    rw [erTSrc_point, erTDst_point]
    simp [F, emod3, ediv3]
  · change Vec 6 at v
    show F ((runSrc q).toEmb.point v) = some ((runDst q).toEmb.point v)
    rw [runSrc_point, runDst_point]
    have hs := U.step_src hq (v 0, v 1)
    simp only [F, mk9_0, mk9_3, mk9_5, mk9_7, mk9_1, mk9_2, mk9_4, mk9_6, mk9_8, emod3, ediv3]
    simp [hs]

/-! ### Every `F`-step is a functional rule step -/

theorem ext9 {x y : Vec 9} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3)
    (h4 : x 4 = y 4) (h5 : x 5 = y 5) (h6 : x 6 = y 6) (h7 : x 7 = y 7) (h8 : x 8 = y 8) : x = y := by
  funext j; fin_cases j
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem exists_rule_of_F {x y : Vec 9} (h : F x = some y) :
    ∃ r ∈ fRules, ∃ v, x = r.src.toEmb.point v ∧ y = r.dst.toEmb.point v := by
  unfold F at h
  split_ifs at h with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  · obtain ⟨e1, e2, e3, e5, e7⟩ := h1
    refine ⟨startC, by simp [fRules], (![x 4, x 6, x 8] : Vec 3), ?_, ?_⟩
    · show _ = sigSrc.toEmb.point _
      rw [sigSrc_point]
      exact ext9 h0 e1 e2 e3 rfl e5 rfl e7 rfl
    · show _ = startDst.toEmb.point _
      rw [startDst_point]; cases h; rw [e3, e5, e7]; rfl
  · refine ⟨bePopC, by simp [fRules],
      (![x 1, x 2 / Mz, x 3 / 3, x 4, x 5, x 6, x 7, x 8] : Vec 8), ?_, ?_⟩
    · show _ = bePopSrc.toEmb.point _
      rw [bePopSrc_point]
      exact ext9 h2 rfl (eq_of_emod_c0 h3) (eq_of_emod3 h4) rfl rfl rfl rfl rfl
    · show _ = bePopDst.toEmb.point _
      rw [bePopDst_point]; cases h; rfl
  · refine ⟨beEndC, by simp [fRules], (![x 1, x 2 / Mz, x 4, x 5, x 6, x 7, x 8] : Vec 7), ?_, ?_⟩
    · show _ = beEndSrc.toEmb.point _
      rw [beEndSrc_point]
      exact ext9 h2 rfl (eq_of_emod_c0 h3) h5 rfl rfl rfl rfl rfl
    · show _ = beEndDst.toEmb.point _
      rw [beEndDst_point]; cases h; rfl
  · refine ⟨bpEndC, by simp [fRules], (![x 1, x 2, x 4, x 6, x 7, x 8] : Vec 6), ?_, ?_⟩
    · show _ = bpEndSrc.toEmb.point _
      rw [bpEndSrc_point]
      exact ext9 h6 rfl rfl h7 rfl h8 rfl rfl rfl
    · show _ = bpEndDst.toEmb.point _
      rw [bpEndDst_point]; cases h; rfl
  · obtain ⟨e2, e5⟩ := h9
    refine ⟨bpPopC, by simp [fRules], (![x 1, x 2 / Mz, x 4, x 5 / 3, x 6, x 7, x 8] : Vec 7), ?_, ?_⟩
    · show _ = bpPopSrc.toEmb.point _
      rw [bpPopSrc_point]
      exact ext9 h6 rfl (eq_of_emod_c0 e2) h7 rfl (eq_of_emod3 e5) rfl rfl rfl
    · show _ = bpPopDst.toEmb.point _
      rw [bpPopDst_point]; cases h; rfl
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨q, hq, w, hw, rfl⟩ := U.step_decomp hp
    obtain ⟨e3, e5⟩ := h11
    refine ⟨runC q, List.mem_append_right _ (List.mem_map_of_mem hq), (![w.1, w.2, x 4, x 6, x 7 / 3, x 8] : Vec 6), ?_, ?_⟩
    · show _ = (runSrc q).toEmb.point _
      rw [runSrc_point]
      exact ext9 h10 (congrArg Prod.fst hw) (congrArg Prod.snd hw) e3 rfl e5 rfl (eq_of_emod3 h12) rfl
    · show _ = (runDst q).toEmb.point _
      rw [runDst_point]; rfl
  · obtain ⟨e3, e5⟩ := h11
    obtain ⟨e1, e2, e7⟩ := h13
    refine ⟨accC, by simp [fRules], (![x 4, x 6, x 8] : Vec 3), ?_, ?_⟩
    · show _ = accSrc.toEmb.point _
      rw [accSrc_point]
      exact ext9 h10 e1 e2 e3 rfl e5 rfl e7 rfl
    · show _ = accDst.toEmb.point _
      rw [accDst_point]; cases h; rfl
  · obtain ⟨e1, e2, e3, e5, e7⟩ := h15
    refine ⟨erPC, by simp [fRules], (![x 4, x 6 / 3, x 8] : Vec 3), ?_, ?_⟩
    · show _ = erPSrc.toEmb.point _
      rw [erPSrc_point]
      exact ext9 h14 e1 e2 e3 rfl e5 (eq_of_emod3 h16) e7 rfl
    · show _ = erPDst.toEmb.point _
      rw [erPDst_point]; cases h; rfl
  · obtain ⟨e1, e2, e3, e5, e7⟩ := h15
    obtain ⟨e6, e8⟩ := h17
    refine ⟨erTC, by simp [fRules], (![x 4, x 8 / 3] : Vec 2), ?_, ?_⟩
    · show _ = erTSrc.toEmb.point _
      rw [erTSrc_point]
      exact ext9 h14 e1 e2 e3 rfl e5 e6 e7 (eq_of_emod3 e8)
    · show _ = erTDst.toEmb.point _
      rw [erTDst_point]; cases h; rfl

/-! ### The step relation of the rule list -/

theorem step_iff (a b : Vec 9) :
    Step rules a b ↔ (∃ c d e, a = σ c d e ∧ b = σ c d (3 * e + 1)) ∨ F a = some b := by
  constructor
  · rintro ⟨R, hR, v, rfl, rfl⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hR
    rcases List.mem_cons.1 hr with rfl | hr
    · left
      change Vec 3 at v
      refine ⟨v 0, v 1, v 2, ?_, ?_⟩
      · exact sigSrc_point v
      · exact linkDst_point v
    · right
      exact F_rule hr v
  · rintro (⟨c, d, e, rfl, rfl⟩ | h)
    · refine ⟨linkC.toRule, List.mem_map.2 ⟨linkC, List.mem_cons_self .., rfl⟩, (![c, d, e] : Vec 3), ?_, ?_⟩
      · show _ = sigSrc.toEmb.point _
        rw [sigSrc_point]; rfl
      · show _ = linkDst.toEmb.point _
        rw [linkDst_point]; rfl
    · obtain ⟨r, hr, v, rfl, rfl⟩ := exists_rule_of_F h
      exact ⟨r.toRule, List.mem_map.2 ⟨r, List.mem_cons_of_mem _ hr, rfl⟩, v, rfl, rfl⟩

theorem step_of_F {a b : Vec 9} (h : F a = some b) : Step rules a b :=
  (step_iff a b).2 (Or.inr h)

theorem step_link (c d e : ℤ) : Step rules (σ c d e) (σ c d (3 * e + 1)) :=
  (step_iff _ _).2 (Or.inl ⟨c, d, e, rfl, rfl⟩)

end BooneDeg
