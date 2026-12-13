import QuiverMutation.CounterSim.Lemma9

/-!
# The single-copy walk theorem (P6 proof, §5.1, after Lemma 9)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §5.1, last paragraph.

`walk_of_states`: a site word carrying the unscaled single-copy state `(xrow ∅, yrow (enc c) 0)` to
`(xrow ∅, yrow (enc c') 0)` (any flips) has length at least `92 n`, where `n` is the length of an
undirected lifted walk (with stutters) from `c` to `c'`. Proof: syllable reduction (`reduceW_spec`),
Lemma 9 (`lemma9`), Lemma 4 (`blocks_of_legal`), Lemmas 2, 3, 5 and 1 (`gate_word_AB/BA`,
`fireX_xrow`, `fireY_yrow`, `Fm_enc`).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ} (M : Machine m s)

lemma fwdS_cons {S O κ : Type*} [DecidableEq S] [DecidableEq O] (E : Matrix S S ℤ)
    (p : κ × Finset S) (F : List (κ × Finset S)) (st : SSt S O) :
    fwdS E (p :: F) st = fwdS E F (fireS E p.2 st) := rfl

lemma fireS_mk {S O : Type*} [DecidableEq S] [DecidableEq O] (E : Matrix S S ℤ) (U : Finset S)
    (f : S → Bool) (X Y : O → S → ℤ) : fireS E U (f, X, Y) = (fireF U f, fireX E U X, fireY E U X Y) :=
  rfl

lemma gsyl_snd (i : Gate (Br s)) : (gsyl (m := m) i).2 = (gateList i).toFinset := rfl

/-- Legal complete gate firings on unscaled states follow (1). -/
theorem fwd_gates : ∀ (G : List (Gate (Br s))) (σ : GS (Br s) (Coord m s → ℤ)) (f : Site m s → Bool),
    LegalRun σ.N G →
    (fwdS (Esite M) (G.map gsyl) (f, xrow σ.N, yrow M σ.z σ.u)).2 =
      (xrow (G.foldl (gstep M.tv M.dsp) σ).N,
        yrow M (G.foldl (gstep M.tv M.dsp) σ).z (G.foldl (gstep M.tv M.dsp) σ).u)
  | [], _, _, _ => rfl
  | i :: G, σ, f, ⟨hi, hG⟩ => by
    have hN : (gstep M.tv M.dsp σ i).N = tog σ.N i := by unfold gstep; split <;> rfl
    have e1 : fireX (Esite M) (gateList i).toFinset (xrow σ.N) = xrow (gstep M.tv M.dsp σ i).N := by
      rw [hN]; exact funext fun o => funext fun b => fireX_xrow M hi o b
    have e2 : fireY (Esite M) (gateList i).toFinset (xrow σ.N) (yrow M σ.z σ.u) =
        yrow M (gstep M.tv M.dsp σ i).z (gstep M.tv M.dsp σ i).u :=
      funext fun o => funext fun b => fireY_yrow M σ.N σ.z σ.u i o b
    have step : fwdS (Esite M) ((i :: G).map gsyl) (f, xrow σ.N, yrow M σ.z σ.u) =
        fwdS (Esite M) (G.map gsyl) (fireF (gateList i).toFinset f,
          fireX (Esite M) (gateList i).toFinset (xrow σ.N),
          fireY (Esite M) (gateList i).toFinset (xrow σ.N) (yrow M σ.z σ.u)) := by
      rw [List.map_cons, fwdS_cons, gsyl_snd, fireS_mk]
    rw [step, e1, e2, fwd_gates G _ _ (by rw [hN]; exact hG)]
    rfl

lemma foldl_gstep_N {Z : Type*} [AddCommGroup Z] (t : Br s → Z → ℤ) (d : Br s → Z) :
    ∀ (G : List (Gate (Br s))) (σ : GS (Br s) Z), (G.foldl (gstep t d) σ).N = G.foldl tog σ.N
  | [], _ => rfl
  | i :: G, σ => by
    rw [List.foldl_cons, List.foldl_cons, foldl_gstep_N t d G]
    congr 1; unfold gstep; split <;> rfl

/-- Four-gate words from the hub with a valid `z` give an undirected lifted walk. -/
theorem walk_blocks : ∀ (G : List (Gate (Br s))), Blocks G → ∀ c : LConfig m s,
    ∃ n c', G.length = 4 * n ∧ G.foldl (gstep M.tv M.dsp) ⟨enc c, 0, ∅⟩ = ⟨enc c', 0, ∅⟩ ∧
      M.LWalk n c c' := by
  intro G hB
  induction hB with
  | nil => intro c; exact ⟨0, c, rfl, rfl, Machine.LWalk.nil c⟩
  | @cons i w _ ih =>
    intro c
    obtain ⟨r, e⟩ := i
    obtain ⟨c1, hF1, ht1, hstep⟩ := M.Fm_enc r c
    have ht := M.tv_enc_cases r c
    have hF : M.tv r (enc c + M.tv r (enc c) • M.dsp r) = -M.tv r (enc c) := by
      rw [← ht1, ← hF1]; rfl
    have h4 : [((r, e) : Gate (Br s)), partner (r, e), (r, e), partner (r, e)].foldl
        (gstep M.tv M.dsp) ⟨enc c, 0, ∅⟩ = ⟨enc c1, 0, ∅⟩ := by
      rw [← hF1]
      cases e
      · exact gate_word_AB M.tv M.dsp r (enc c) ht hF
      · exact gate_word_BA M.tv M.dsp r (enc c) ht hF
    obtain ⟨n, c', hlen, hfold, hwalk⟩ := ih c1
    refine ⟨n + 1, c', by simp only [List.length_cons, hlen]; ring, ?_, ?_⟩
    · show w.foldl (gstep M.tv M.dsp)
        ([((r, e) : Gate (Br s)), partner (r, e), (r, e), partner (r, e)].foldl
          (gstep M.tv M.dsp) ⟨enc c, 0, ∅⟩) = _
      rw [h4, hfold]
    · refine Machine.LWalk.cons ?_ hwalk
      rcases hstep with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

lemma chain_of_FOK : ∀ (p : Option (Option (Gate (Br s)))) (G : List (Gate (Br s))),
    FOK (blkS (m := m)) p (G.map gsyl) → G.IsChain (· ≠ ·)
  | _, [], _ => List.IsChain.nil
  | _, [_], _ => List.IsChain.singleton _
  | _, i :: j :: G, ⟨_, _, _, h2, h3, h4, h5⟩ => by
    rw [List.isChain_cons_cons]
    exact ⟨fun h => h2 (by rw [h]), chain_of_FOK _ (j :: G) ⟨h2, h3, h4, h5⟩⟩

lemma xrow_eq_empty {N : Finset (Gate (Br s))} (h : xrow (m := m) N = xrow ∅) : N = ∅ := by
  by_contra hne
  obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
  have := congrFun (congrFun h (.inl 1)) (.inl (i, .inr 0))
  rw [xrow_ctrl_g, xrow_ctrl_g] at this
  simp only [chi, hi, if_true, Finset.notMem_empty, if_false] at this
  revert this; decide

lemma sum_card_gsyl : ∀ G : List (Gate (Br s)),
    ((G.map (gsyl (m := m))).map fun p => p.2.card).sum = 23 * G.length
  | [] => rfl
  | i :: G => by
    rw [List.map_cons, List.map_cons, List.sum_cons, sum_card_gsyl G]
    simp only [gsyl, card_gate, List.length_cons]; ring

/-- **Single-copy walk theorem (§5.1).** A site word carrying the unscaled hub state at `c` to the
hub state at `c'` has at least `92 n` letters, where `M.LWalk n c c'`. -/
theorem walk_of_states (w : List (Site m s)) (f : Site m s → Bool) (c c' : LConfig m s)
    (h : (w.foldl (smS (Esite M)) (f, xrow ∅, yrow M (enc c) 0)).2 = (xrow ∅, yrow M (enc c') 0)) :
    ∃ n, 92 * n ≤ w.length ∧ M.LWalk n c c' := by
  set st0 : SSt (Site m s) (Row m s) := (f, xrow ∅, yrow M (enc c) 0) with hst0
  obtain ⟨hR, hact, hsize⟩ :=
    reduceW_spec blkS (fun a b h => Esite_zero_of_blk M h) (Esite_diag M) w st0
  set R := reduceW blkS w with hRdef
  have hFOK := (FOK_reverse blkS R hR).1
  have hfw : fwdS (Esite M) R.reverse st0 = w.foldl (smS (Esite M)) st0 := by
    rw [← actRev_eq_fwdS, hact]
  have hX : ∀ o, fireAs (absE M) R.reverse (xrow ∅ o) = xrow ∅ o := by
    intro o
    have e := fwdS_X (Esite M) o R.reverse st0
    rw [hfw, congrArg Prod.fst h] at e
    exact e.symm
  obtain ⟨G, hG, hL⟩ := lemma9 M R.reverse ∅ none hFOK (hX _) (hX _)
  rw [hG] at hFOK hfw
  have hchain := chain_of_FOK none G hFOK
  have hgates := fwd_gates M G ⟨enc c, 0, ∅⟩ f hL
  rw [hfw, h] at hgates
  have hN : G.foldl tog ∅ = ∅ := by
    rw [← foldl_gstep_N M.tv M.dsp G ⟨enc c, 0, ∅⟩]
    exact xrow_eq_empty (congrArg Prod.fst hgates).symm
  have hB := blocks_of_legal G hL hchain hN
  obtain ⟨n, c'', hlen, hfold, hwalk⟩ := walk_blocks M G hB c
  rw [hfold] at hgates
  have hy := (congrArg Prod.snd hgates)
  have hz : enc c' = enc c'' := by
    funext a
    have := congrFun (congrFun hy (.inl 0)) (.inr a)
    simp only [yrow_data_ro] at this
    have hH : (2 * H : ℤ) ≠ 0 := by unfold H; norm_num
    exact mul_left_cancel₀ hH this
  rw [enc_injective hz] at *
  refine ⟨n, ?_, hwalk⟩
  have hsz : sizeR R = 23 * G.length := by
    rw [sizeR_eq, ← List.sum_reverse, ← List.map_reverse, hG, sum_card_gsyl]
  omega

end CounterSim
