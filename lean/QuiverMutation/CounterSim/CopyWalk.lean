import QuiverMutation.CounterSim.CopyPairs

/-!
# From one copy word to a configuration walk (P6 proof, §4.4 end and §5.1)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.4 (last paragraph of the proof of Lemma 8) and §5.1.

The site moves of copy `c` act on the doubled state as the single-copy moves act on the unscaled
state, up to the factor `sg c · g_o` (`Proj`, `proj_foldl`). Marker rows are fixed. Comparing with the
`π`-pullback of `B(C')`: the markers force `π` to preserve sites, a copy exchange would force
`E_{a, other a} = 0` (`copy_final`), and then the unscaled averages and differences are exactly
those of `C'`. The single-copy walk theorem gives `copy_walk`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

lemma Phi_sg (c : Bool) (t u : ℤ) : Phi (sg c * t) (sg c * u) = Phi t u := by
  cases c
  · simp
  · simp only [sg_true, neg_one_mul]; exact Phi_neg_neg t u

/-- Copy `c` of a doubled state is the single state scaled by `sg c · g_o`. -/
structure Proj (c : Bool) (stD : SSt (Bool × Site m s) (Option (Row m s)))
    (st : SSt (Site m s) (Row m s)) : Prop where
  f : ∀ a, stD.1 (c, a) = st.1 a
  x : ∀ o a, stD.2.1 (some o) (c, a) = sg c * (gsc o * st.2.1 o a)
  y : ∀ o a, stD.2.2 (some o) (c, a) = sg c * (gsc o * st.2.2 o a)

variable (M : Machine m s)

lemma proj_smS {c : Bool} {stD : SSt (Bool × Site m s) (Option (Row m s))}
    {st : SSt (Site m s) (Row m s)} (hP : Proj c stD st) (a : Site m s) :
    Proj c (smS (dblE (Esite M)) stD (c, a)) (smS (Esite M) st a) := by
  have hne : ∀ b : Site m s, b ≠ a → ((c, b) : Bool × Site m s) ≠ (c, a) := fun b h h' =>
    h (Prod.ext_iff.1 h').2
  constructor
  · intro b
    simp only [smS]
    by_cases hb : b = a
    · subst hb; rw [Function.update_self, Function.update_self, hP.f]
    · rw [Function.update_of_ne (hne b hb), Function.update_of_ne hb, hP.f]
  · intro o b
    simp only [smS, Xmv]
    by_cases hb : b = a
    · subst hb; rw [if_pos rfl, if_pos rfl, hP.x]; ring
    · rw [if_neg (hne b hb), if_neg hb, hP.x, hP.x]
      have : dblE (Esite M) (c, a) (c, b) = sg c * Esite M a b := by simp [dblE]
      rw [this, abs_sg_mul]; ring
  · intro o b
    simp only [smS, Ymv]
    by_cases hb : b = a
    · subst hb; rw [if_pos rfl, if_pos rfl, hP.y]
    · rw [if_neg (hne b hb), if_neg hb, hP.y, hP.y, hP.x]
      have : dblE (Esite M) (c, a) (c, b) = sg c * Esite M a b := by simp [dblE]
      rw [this, Phi_sg, Phi_mul (gsc_pos o).le]; ring

lemma proj_foldl {c : Bool} : ∀ (L : List (Bool × Site m s)), (∀ p ∈ L, p.1 = c) →
    ∀ (stD : SSt (Bool × Site m s) (Option (Row m s))) (st : SSt (Site m s) (Row m s)),
      Proj c stD st →
      Proj c (L.foldl (smS (dblE (Esite M))) stD) ((L.map Prod.snd).foldl (smS (Esite M)) st)
  | [], _, _, _, hP => hP
  | p :: L, hL, stD, st, hP => by
    obtain ⟨c', a⟩ := p
    have hc : c' = c := hL _ List.mem_cons_self
    subst hc
    simp only [List.foldl_cons, List.map_cons]
    exact proj_foldl L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ _ (proj_smS M hP a)

/-- Rows with zero averages are fixed by site moves. -/
lemma zero_row_foldl (o : Row m s) : ∀ (L : List (Site m s)) (st : SSt (Site m s) (Row m s)),
    st.2.1 o = 0 → (L.foldl (smS (Esite M)) st).2.1 o = 0 ∧ (L.foldl (smS (Esite M)) st).2.2 o = st.2.2 o
  | [], _, h => ⟨h, rfl⟩
  | a :: L, st, h => by
    simp only [List.foldl_cons]
    have h1 : (smS (Esite M) st a).2.1 o = 0 := by
      funext b; simp only [smS, Xmv, h]; split_ifs <;> simp
    have h2 : (smS (Esite M) st a).2.2 o = st.2.2 o := by
      funext b; simp only [smS, Ymv, h]; split_ifs with hb
      · rw [hb]
      · simp
    obtain ⟨e1, e2⟩ := zero_row_foldl o L _ h1
    exact ⟨e1, e2.trans h2⟩

/-- **End of Lemma 8.** In the labels of (6), the copy-`c` site word ends exactly at the unscaled
state of `C'`; a copy exchange is impossible. -/
theorem copy_final {C' : Config m s} {π : Equiv.Perm (Vtx m s)} {d c : Bool}
    (hπ : ∀ o, π (.inr o) = .inr o)
    (hcopy : ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν))
    {F : Bool × Site m s → Bool} {XD YD : Option (Row m s) → Bool × Site m s → ℤ}
    {W' : Matrix (Option (Row m s)) (Option (Row m s)) ℤ} {f1 : Site m s → Bool}
    {X1 Y1 : Row m s → Site m s → ℤ} (hP : Proj c (F, XD, YD) (f1, X1, Y1))
    (hmk : ∀ b a, X1 (.inr b) a = 0 ∧ Y1 (.inr b) a = if a = b then 1 else 0)
    (hend : ∀ a γ j, Msite (dblE (Esite M)) F XD YD W' (.inl ((c, a), γ)) j =
      Bmat M C' (π (.inl ((c, a), γ))) (π j)) :
    X1 = xrow ∅ ∧ Y1 = yrow M (enc (liftC C')) 0 := by
  set z1 := enc (liftC C')
  have hPx : ∀ o a, XD (some o) (c, a) = sg c * (gsc o * X1 o a) := hP.x
  have hPy : ∀ o a, YD (some o) (c, a) = sg c * (gsc o * Y1 o a) := hP.y
  -- (i) the markers: `π` preserves sites
  have hsite : ∀ a γ, ∃ ν, π (.inl ((c, a), γ)) = .inl ((xor c d, a), ν) ∧
      sg (xor γ (F (c, a))) * sg c = sg ν * sg (xor c d) := by
    intro a γ
    obtain ⟨b, ν, hb⟩ := hcopy c a γ
    have h := hend a γ (mkV a)
    rw [hb, mkV, hπ] at h
    change _ = Bst M z1 0 ∅ _ _ at h
    rw [Msite_lr, Bst_ao, hPx, hPy, (hmk a a).1, (hmk a a).2, if_pos rfl] at h
    simp only [Xs, Ys, xrow_mk, yrow_mk, mul_zero, mul_one, zero_add, neg_inj] at h
    have hg := gsc_pos (m := m) (s := s) (.inr a)
    by_cases hba : b = a
    · subst hba
      rw [if_pos rfl, mul_one] at h
      refine ⟨ν, hb, ?_⟩
      have : (sg (xor γ (F (c, b))) * sg c - sg ν * sg (xor c d)) * gsc (.inr b) = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · omega
    · exfalso
      rw [if_neg hba, mul_zero, mul_zero] at h
      revert h
      rcases γ with _ | _ <;> rcases F (c, a) with _ | _ <;> rcases c with _ | _ <;> simp <;> omega
  -- (ii) no copy exchange
  have hd : xor c d = c := by
    by_contra hdc
    set a : Site m s := .inr (.inr none)
    obtain ⟨ν, h1, e1⟩ := hsite a false
    obtain ⟨ν', h2, e2⟩ := hsite (other a) false
    have h := hend a false (.inl ((c, other a), false))
    rw [h1, h2] at h
    change _ = Bst M z1 0 ∅ _ _ at h
    rw [Msite_ll, Bst_aa, if_pos rfl] at h
    simp only [dblE, if_pos rfl] at h
    have hE := big_absE M (blk_other a).symm
    unfold absE at hE
    have hE0 : Esite M a (other a) ≠ 0 := by intro h0; rw [h0] at hE; norm_num at hE
    revert h e1 e2 hdc
    generalize Esite M a (other a) = E at hE0
    generalize F (c, a) = fa
    generalize F (c, other a) = fb
    rcases c with _ | _ <;> rcases d with _ | _ <;> rcases fa with _ | _ <;> rcases fb with _ | _ <;>
      rcases ν with _ | _ <;> rcases ν' with _ | _ <;> simp <;> omega
  -- (iii) the exact unscaled rows
  have hval : ∀ o a, X1 o a = xrow ∅ o a ∧ Y1 o a = yrow M z1 0 o a := by
    intro o a
    obtain ⟨ν0, h0, e0⟩ := hsite a false
    obtain ⟨ν1, h1, e1⟩ := hsite a true
    have k0 := hend a false (.inr (some o))
    have k1 := hend a true (.inr (some o))
    rw [h0, hπ] at k0
    rw [h1, hπ] at k1
    change _ = Bst M z1 0 ∅ _ _ at k0 k1
    rw [Msite_lr, Bst_ao, hPx, hPy, hd] at k0 k1
    simp only [Xs, Ys, neg_inj] at k0 k1
    rw [hd] at e0 e1
    have hg := gsc_pos (m := m) (s := s) o
    revert k0 k1 e0 e1
    generalize F (c, a) = fa
    generalize X1 o a = x
    generalize Y1 o a = y
    generalize xrow ∅ o a = x'
    generalize yrow M z1 0 o a = y'
    intro e0 e1 k0 k1
    rcases c with _ | _ <;> rcases fa with _ | _ <;> rcases ν0 with _ | _ <;> rcases ν1 with _ | _ <;>
      simp at e0 e1 k0 k1 ⊢ <;>
      first
      | (constructor <;> nlinarith)
      | omega
  exact ⟨funext fun o => funext fun a => (hval o a).1, funext fun o => funext fun a => (hval o a).2⟩

/-- **One copy (§§4.4–5.1).** A copy word whose copy rows end at the `π`-pullback of `B(C')` has
length at least `184 n` for an undirected lifted walk of `n` steps from `C` to `C'`. -/
theorem copy_walk {C C' : Config m s} {π : Equiv.Perm (Vtx m s)} {d c : Bool} {u : List (Vtx m s)}
    (hπ : ∀ o, π (.inr o) = .inr o)
    (hcopy : ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν))
    (hlet : ∀ k ∈ u, ∃ a γ, k = .inl ((c, a), γ))
    (hrows : ∀ a γ j, gmutateSeq u (Bmat M C) (.inl ((c, a), γ)) j =
      Bmat M C' (π (.inl ((c, a), γ))) (π j)) :
    ∃ n, 184 * n ≤ u.length ∧ M.LWalk n (liftC C) (liftC C') := by
  obtain ⟨L, hL1, hL2, hL3⟩ := copy_pairs M hπ hcopy hlet hrows
  have hB0 : Bmat M C = Msite (dblE (Esite M)) (fun x => flipS ∅ x.2) (dbl (Xs ∅))
      (dbl (Ys M (enc (liftC C)) 0)) Wg := rfl
  obtain ⟨W', _, hB'⟩ := foldl_smove_Msite (dblE_skew (Esite_skew M)) L
    ((fun x => flipS ∅ x.2), dbl (Xs ∅), dbl (Ys M (enc (liftC C)) 0)) Wg Wg_skew
  rw [← hB0] at hB'
  have hP0 : Proj c ((fun x => flipS ∅ x.2), dbl (Xs ∅), dbl (Ys M (enc (liftC C)) 0))
      (((fun a => flipS ∅ a), xrow ∅, yrow M (enc (liftC C)) 0) : SSt (Site m s) (Row m s)) :=
    ⟨fun a => rfl, fun o a => rfl, fun o a => rfl⟩
  have hP := proj_foldl M L hL1 _ _ hP0
  have hmk0 : ∀ b, (L.map Prod.snd).foldl (smS (Esite M))
      (((fun a => flipS ∅ a), xrow ∅, yrow M (enc (liftC C)) 0) : SSt (Site m s) (Row m s)) |>.2.1 (.inr b) = 0 ∧
      ((L.map Prod.snd).foldl (smS (Esite M))
      (((fun a => flipS ∅ a), xrow ∅, yrow M (enc (liftC C)) 0) : SSt (Site m s) (Row m s))).2.2 (.inr b) =
      yrow M (enc (liftC C)) 0 (.inr b) :=
    fun b => zero_row_foldl M (.inr b) _ _ (funext fun a => xrow_mk ∅ b a)
  have hend : ∀ a γ j, gmutateSeq u (Bmat M C) (.inl ((c, a), γ)) j =
      Bmat M C' (π (.inl ((c, a), γ))) (π j) := hrows
  rw [hL3, hB'] at hend
  generalize L.foldl (smS (dblE (Esite M)))
    ((fun x => flipS ∅ x.2), dbl (Xs ∅), dbl (Ys M (enc (liftC C)) 0)) = D at hP hend
  generalize hS : (L.map Prod.snd).foldl (smS (Esite M))
    (((fun a => flipS ∅ a), xrow ∅, yrow M (enc (liftC C)) 0) : SSt (Site m s) (Row m s)) = S at hP hmk0
  obtain ⟨F, XD, YD⟩ := D
  obtain ⟨f1, X1, Y1⟩ := S
  have hmk : ∀ b a, X1 (.inr b) a = 0 ∧ Y1 (.inr b) a = if a = b then 1 else 0 := by
    intro b a
    obtain ⟨e1, e2⟩ := hmk0 b
    have e2' : Y1 (.inr b) a = yrow M (enc (liftC C)) 0 (.inr b) a := congrFun e2 a
    exact ⟨congrFun e1 a, by rw [e2']; exact yrow_mk M _ 0 b a⟩
  obtain ⟨hX, hY⟩ := copy_final M hπ hcopy hP hmk hend
  obtain ⟨n, hn, hw⟩ := walk_of_states M (L.map Prod.snd) (fun a => flipS ∅ a) (liftC C) (liftC C')
    (by rw [hS, hX, hY])
  refine ⟨n, ?_, hw⟩
  rw [List.length_map] at hn
  omega

end CounterSim
