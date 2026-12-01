import QuiverMutation.SmallCancel.Band.CCut
import QuiverMutation.Collatz.Tern.BandSplit

/-!
# The band count, part 7: the `t,s`-count and the weighted lower bound

`docs/collatz/BAND-BLUEPRINT.md`, §8. A derivation of `ternWord n = c B c⁻¹ B⁻¹` gives a diagram
(`bouquet_tok`, `fold_reduce_tok`); cutting along the `c`-corridor (`cut_corridor`) leaves two pieces, whose
`c`-free faces form regions for `β = b_n` and `β = b_n⁻¹` (`region_bound`). Each region certifies `n` with weight at
most its `t,s`-face count, so `2 Δ(n) ≤ #(t,s-relator uses)` (`ts_bound`). With the diagram-free half
(`bandLower_of_ts`), this gives `band_lower` and the weighted distance bound `tern_distance_lower`.
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem Multiplicative

/-- A derivation as a lollipop list. -/
def lol0 (Dl : List (Word 6 × Word 6 × Bool)) : List (Word 6 × Word 6) :=
  Dl.map fun q => (q.1, if q.2.2 then q.2.1 else rinv finv q.2.1)

theorem mk_lol0 (Dl : List (Word 6 × Word 6 × Bool)) :
    FreeGroup.mk (lolWord finv (lol0 Dl)) = Tang.dval Dl := by
  rw [mk_lolWord, lol0, List.map_map, Tang.dval]
  congr 1
  apply List.map_congr_left
  intro q _
  cases h : q.2.2 <;> simp [h] <;> rfl

theorem fcU_lol0 {Dl : List (Word 6 × Word 6 × Bool)} {i : ℕ} {l : Word 6} (h : FcU finv (lol0 Dl) i l) :
    ∃ hi : i < Dl.length, l.IsRotated Dl[i].2.1 ∨ l.IsRotated (rinv finv Dl[i].2.1) := by
  obtain ⟨hi, h⟩ := h
  have hi' : i < Dl.length := by simpa [lol0] using hi
  refine ⟨hi', ?_⟩
  have e : (lol0 Dl)[i] = (Dl[i].1, if Dl[i].2.2 then Dl[i].2.1 else rinv finv Dl[i].2.1) := by
    simp [lol0]
  rw [e] at h
  cases hb : Dl[i].2.2 <;> simp only [hb, if_true, Bool.false_eq_true, if_false] at h
  · rcases h with h | h
    · rw [rinv_rinv finv_finv] at h; exact Or.inl h
    · exact Or.inr h
  · rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem split_unique : ∀ (P₁ B : Word 6) {s y : Fin 6 × Bool} {P₂ B' : Word 6},
    P₁ ++ s :: P₂ = B ++ y :: B' → stC s = true → B.countP stC = 0 → B'.countP stC = 0 → P₁ = B ∧ P₂ = B'
  | [], [], _, _, _, _, h, _, _, _ => by simp at h; exact ⟨rfl, h.2⟩
  | [], b :: B, s, y, P₂, B', h, hs, hB, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [List.countP_cons, hs] at hB
  | p :: P₁, [], s, y, P₂, B', h, hs, _, hB' => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨-, rfl⟩ := h
    have : (P₁ ++ s :: P₂).countP stC ≠ 0 := by simp [List.countP_append, List.countP_cons, hs]
    exact absurd hB' this
  | p :: P₁, b :: B, s, y, P₂, B', h, hs, hB, hB' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have hB0 : B.countP stC = 0 := List.countP_eq_zero.2 fun a ha =>
      List.countP_eq_zero.1 hB a (List.mem_cons_of_mem _ ha)
    obtain ⟨rfl, rfl⟩ := split_unique P₁ B h hs hB0 hB'
    exact ⟨rfl, rfl⟩

theorem valB_ternBn (n : ℕ) : valB (ternBn n) = bb3 (cΓ n) := by
  have hc : vB 5 * vB 0 * (vB 5)⁻¹ = vB 0 ^ 3 := by
    show P3 * A3 * P3⁻¹ = A3 ^ 3
    rw [P3_A3]; rfl
  rw [valB, evalW_ternBn vB hc n, bb3_aΓ_pow]
  simp [vB, zpow_natCast]

theorem valB_invWord (w : Word 6) : valB (invWord w) = (valB w)⁻¹ := valB_rinv w

theorem deltaW_le_of_cert {n : ℕ} {N : ℕ} (h : cΓ n ∈ Cert N) : DeltaW n ≤ N := by
  obtain ⟨-, w, hw, hW⟩ := h
  rw [cΓ, aΓ_zpow, SemidirectProduct.left_inl, toAdd_ofAdd] at hW
  exact (deltaW_le_ext wtE (fun m => (wtE_coe m).ge) hW).trans hw

theorem countC_zero_of {w : Word 6} (h : ∀ x ∈ w, x.1 ≠ 4 ∧ stTS x = false) : w.countP stC = 0 :=
  List.countP_eq_zero.2 fun x hx => by simpa [stC] using (h x hx).1

/-- **The `t,s`-count**: `2 Δ(n) ≤ #(t,s-relator uses)` for every derivation of `ternWord n`. -/
theorem ts_bound (n : ℕ) (Dl : List (Word 6 × Word 6 × Bool)) (hD : ∀ q ∈ Dl, q.2.1 ∈ ternRels)
    (hv : Tang.dval Dl = FreeGroup.mk (ternWord n)) :
    2 * DeltaW n ≤ Dl.countP (fun q => charged q.2.1 && !isCRel q.2.1) := by
  set L₀ := lol0 Dl with hL₀
  set B := ternBn n with hBdef
  have hL₀ne : ∀ q ∈ L₀, q.2 ≠ [] := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have h1 := (rel_facts _ (hD q' hq')).2.2.1
    cases q'.2.2 <;> simp [SmallCancel.Diagram.rinv, h1]
  have hFT : ∀ i l, FcU finv L₀ i l → FaceT l := fun i l h => by
    obtain ⟨hi, hrot⟩ := fcU_lol0 h
    exact ⟨_, hD _ (List.getElem_mem hi), hrot⟩
  -- the diagram
  obtain ⟨D, Ω, tok, hI, hcyc, hlab, hT⟩ := bouquet_tok finv finv_finv L₀ hL₀ne ((0 : Fin 6), true)
  have hmkD : FreeGroup.mk ((D.o :: Ω).map D.lab) = FreeGroup.mk (ternWord n) := by
    have e2 : FreeGroup.mk [((0 : Fin 6), true), finv ((0 : Fin 6), true)] = 1 := mk_cons_finv _ []
    rw [hlab, ← FreeGroup.mul_mk, e2, mul_one, hL₀, mk_lol0, hv]
  obtain ⟨D', Ω', tok', -, hI', hT', hcyc', hlab', -⟩ :=
    fold_reduce_tok (Fc := FcU finv L₀) (isReduced_ternWord n) (by simp [ternWord, commC6]) Ω.length D Ω tok
      rfl hI hT hcyc hmkD
  have hTD : TD D' finv tok' (FcU finv L₀) := ⟨hI'.1, hI'.2.1, hT'⟩
  have hlab0 : D'.lab D'.o = (4, true) := by
    have := congrArg List.head? hlab'
    simpa [ternWord, commC6] using this
  have hF2 : ∀ i l, FcU finv L₀ i l → l.countP stC = 0 ∨ l.countP stC = 2 := fun i l h => (hFT i l h).countC
  -- the acceptance corridor
  obtain ⟨sides, P₁, P₂, sEnd, out₁, out₂, hread, hsEnd, hch, hsides, hmk₁, hmk₂, hTok, -, -, -⟩ :=
    cut_corridor stC stC_finv hF2 _ D' Ω' tok' rfl hTD hcyc' (by rw [hlab0]; rfl)
  have hBl := ternBn_letters n
  have hB0 : B.countP stC = 0 := countC_zero_of hBl
  have hBi0 : (invWord B).countP stC = 0 := by
    rw [show invWord B = rinv finv B from rfl, countP_rinv stC_finv]; exact hB0
  obtain ⟨rfl, rfl⟩ : P₁ = B ∧ P₂ = invWord B := by
    rw [hlab', hlab0] at hread
    simp only [ternWord, commC6, List.cons.injEq, true_and] at hread
    exact split_unique P₁ B hread.symm hsEnd hB0 hBi0
  have hpieces := c_chain sides _ sEnd hch (by rw [hlab0]; rfl) (fun q hq => ⟨hFT _ _ (hsides q hq).1, (hsides q hq).2⟩)
  have hXB : ∀ g ∈ segs (sideB sides), valB g ∈ KC (Cert 0) := by
    refine segs_pieces (sides.reverse.map fun q => q.2.2.2.1) (fun Y hY => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hY
    exact cpiece_val (hpieces q (List.mem_reverse.1 hq)).2
  have hXA : ∀ g ∈ segs (sideA sides), valB g ∈ KC (Cert 0) := by
    refine segs_pieces (sides.map fun q => q.2.1) (fun Y hY => ?_)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hY
    exact cpiece_val (hpieces q hq).1
  have hcA : ∀ p ∈ sideA sides, p.1 ≠ 4 := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_sideA hp
    exact cfree_of_countC (hsides q hq).2.1 p hpq
  have hcB : ∀ p ∈ sideB sides, p.1 ≠ 4 := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_sideB hp
    exact cfree_of_countC (hsides q hq).2.2 p hpq
  have hBs : B.countP stTS = 0 := List.countP_eq_zero.2 fun x hx => by simpa using (hBl x hx).2
  have hBis : (invWord B).countP stTS = 0 := by
    rw [show invWord B = rinv finv B from rfl, countP_rinv stTS_finv]; exact hBs
  have hF₁ : ∀ e ∈ out₁, FaceT e.2.1 := fun e he => hFT _ _ (hTok.2 e (List.mem_append_left _ he)).1
  have hF₂ : ∀ e ∈ out₂, FaceT e.2.1 := fun e he => hFT _ _ (hTok.2 e (List.mem_append_right _ he)).1
  -- region 1: `sideB · B`
  have hc₁ : ∀ p ∈ sideB sides ++ B, p.1 ≠ 4 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · exact hcB p hp
    · exact (hBl p hp).1
  have hR₁ := region_bound (valB B) _ (sideB sides ++ B) (toLol (ckill out₁)) 0 _ le_rfl le_rfl
    (validL_ckill hF₁) (region_word hc₁ hF₁ hmk₁) hc₁ (segOK_init_right hBs hXB)
  -- region 2: `B⁻¹ · sideA`
  have hc₂ : ∀ p ∈ invWord B ++ sideA sides, p.1 ≠ 4 := fun p hp => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨y, hy, e⟩ := mem_invWord hp
      rw [e]; exact (hBl y hy).1
    · exact hcA p hp
  have hR₂ := region_bound (valB (invWord B)) _ (invWord B ++ sideA sides) (toLol (ckill out₂)) 0 _ le_rfl
    le_rfl (validL_ckill hF₂) (region_word hc₂ hF₂ hmk₂) hc₂ (segOK_init_left hBis hXA)
  rw [valB_invWord, hBdef, valB_ternBn, zero_add] at hR₂
  rw [hBdef, valB_ternBn, zero_add] at hR₁
  have hd₁ := deltaW_le_of_cert (mem_of_bb3_mem_KC hR₁)
  have hd₂ := deltaW_le_of_cert (mem_of_bb3_mem_KC (by simpa using inv_mem_KC hR₂))
  -- the count
  set P : Word 6 × Word 6 × Bool → Bool := fun q => charged q.2.1 && !isCRel q.2.1 with hP
  set g : ℕ → ℕ := fun i => if P (Dl.getD i ([], [], true)) then 1 else 0 with hg
  have hck : ∀ out : List (FreeGroup (Fin 6) × Word 6 × ℕ), costL (toLol (ckill out)) =
      ((out.filter fun e => e.2.1.countP stC = 0).map fun e => wtL e.2.1).sum := by
    intro out
    rw [costL_toLol, ckill, List.map_map]
    rfl
  have hpt : ∀ e ∈ (out₁ ++ out₂).filter (fun e => e.2.1.countP stC = 0), wtL e.2.1 ≤ g e.2.2 := by
    intro e he
    obtain ⟨he, h0⟩ := List.mem_filter.1 he
    have h0' : e.2.1.countP stC = 0 := of_decide_eq_true h0
    obtain ⟨hi, hrot⟩ := fcU_lol0 (hTok.2 e he).1
    unfold wtL
    split_ifs with hts
    · exact Nat.zero_le _
    · have hr := hD _ (List.getElem_mem hi)
      have hts' : Dl[e.2.2].2.1.countP stTS ≠ 0 := by rwa [← FaceT.countP stTS_finv hrot]
      have hc0 : Dl[e.2.2].2.1.countP stC = 0 := by rwa [← FaceT.countP stC_finv hrot]
      have hnc : isCRel Dl[e.2.2].2.1 = false := by
        by_contra hc
        exact (rel_facts _ hr).2.2.2 (by simpa using hc) hc0
      have hmem := (cfree_rels _ hr hnc).2.2.2 hts'
      have hPq : P Dl[e.2.2] = true := (List.mem_filter.1 hmem).2
      rw [hg]
      dsimp only
      rw [List.getD_eq_getElem _ _ hi, if_pos hPq]
  have hnd : ((out₁ ++ out₂).map fun e => e.2.2).Nodup := hTok.1
  have hlt : ∀ i ∈ (out₁ ++ out₂).map (fun e => e.2.2), i < Dl.length := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
    exact (fcU_lol0 (hTok.2 e he).1).1
  have hsum : costL (toLol (ckill out₁)) + costL (toLol (ckill out₂)) ≤ Dl.countP P := by
    rw [hck, hck, ← List.sum_append, ← List.map_append, ← List.filter_append]
    refine (List.sum_le_sum hpt).trans ((sum_filter_le _ _ _).trans ?_)
    have := sum_nodup_le g Dl.length _ hnd hlt
    rw [List.map_map] at this
    refine this.trans (le_of_eq ?_)
    rw [countP_eq_sum_range P ([], [], true) Dl]
  omega

/-- **`band_lower`**, from the `t,s`-count and the diagram-free half. -/
theorem band_lower : BandLower := bandLower_of_ts fun n _ Dl hD hv => ts_bound n Dl hD hv

/-- **The weighted lower bound** on the mutation distance of the ternary Collatz family. -/
theorem tern_distance_lower (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 620))
    (π : Equiv.Perm (Fin 620)) (hw : QuiverMutation.mutateSeq ks srcT = QuiverMutation.relabel π (tgtT n)) :
    8 * DeltaW n + 8 * cdist n + 4 ≤ ks.length :=
  tern_distance_lower_of_band band_lower n h ks π hw

/-- **Stopping-time form**: `16 T(n) ≤ d + 12`. -/
theorem tern_distance_lower_stop (n : ℕ) (h : ∃ k, collatz^[k] n = 1) (ks : List (Fin 620))
    (π : Equiv.Perm (Fin 620)) (hw : QuiverMutation.mutateSeq ks srcT = QuiverMutation.relabel π (tgtT n)) :
    16 * collatzStop n ≤ ks.length + 12 :=
  tern_distance_lower_stop_of_band band_lower n h ks π hw

end SmallCancel.Band
