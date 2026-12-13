import QuiverMutation.CounterSim.GateAlgebra

/-!
# The compiled run: the upper bound (P6 proof, §3.4)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §3.4.

* `wordOf L`: the elementary letters of a list of site moves (two letters per site).
* `gate_fire`: a legal two-copy firing of gate `i` (92 letters) maps `Bst z u N` to the state of (1).
* `block_word`: the four-gate word `A_r B_r A_r B_r` (368 letters) maps `Bst z 0 ∅` to
  `Bst (F_r z) 0 ∅` for valid `z`.
* `upper_bound` (**§3.4**): if the run from `C` reaches `C_*` in `T` steps, a word of length exactly
  `368 T` carries `B(C)` to `B(C_*)` (with the identity relabelling).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ} (M : Machine m s)

/-! ### Words of site moves -/

/-- Elementary letters of a list of site moves. -/
def wordOf {S O : Type*} (L : List S) : List (S × Bool ⊕ O) :=
  L.flatMap (fun a => [Sum.inl (a, false), Sum.inl (a, true)])

lemma gmutateSeq_wordOf {S O : Type*} [DecidableEq S] [DecidableEq O] (L : List S)
    (B : Matrix (S × Bool ⊕ O) (S × Bool ⊕ O) ℤ) :
    gmutateSeq (wordOf (O := O) L) B = fireList L B := by
  induction L generalizing B with
  | nil => rfl
  | cons a L ih =>
    simp only [wordOf, List.flatMap_cons, List.cons_append, List.nil_append, gmutateSeq_cons]
    exact ih _

lemma length_wordOf {S O : Type*} (L : List S) : (wordOf (O := O) L).length = 2 * L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [wordOf] at ih ⊢; simp [ih]; ring

/-! ### Scaling of the outside rows -/

lemma gsc_pos (o : Row m s) : 0 < gsc o := by unfold gsc; positivity

lemma fireX_Xs {N : Finset (Gate (Br s))} {i : Gate (Br s)} (hL : Legal N i)
    (o : Option (Row m s)) (b : Site m s) :
    fireX (Esite M) (gateList i).toFinset (Xs N) o b = Xs (tog N i) o b := by
  rcases o with _ | o
  · unfold fireX; simp only [Xs]; split_ifs <;> simp only [neg_zero, mul_zero, Finset.sum_const_zero,
      add_zero]
  · rw [← show gsc o * fireX (Esite M) (gateList i).toFinset (xrow N) o b = Xs (tog N i) (some o) b
      by rw [fireX_xrow M hL]; rfl]
    simp only [fireX, Xs]
    split_ifs
    · ring
    · rw [mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl (fun a _ => by ring))

lemma fireY_Ys (N : Finset (Gate (Br s))) (z : Coord m s → ℤ) (u : ℤ) (i : Gate (Br s))
    (o : Option (Row m s)) (b : Site m s) :
    fireY (Esite M) (gateList i).toFinset (Xs N) (Ys M z u) o b =
      Ys M (gstep M.tv M.dsp ⟨z, u, N⟩ i).z (gstep M.tv M.dsp ⟨z, u, N⟩ i).u o b := by
  rcases o with _ | o
  · unfold fireY; simp only [Xs, Ys]; split_ifs <;> simp only [Phi_zero_left, mul_zero,
      Finset.sum_const_zero, add_zero]
  · rw [← show gsc o * fireY (Esite M) (gateList i).toFinset (xrow N) (yrow M z u) o b =
      Ys M (gstep M.tv M.dsp ⟨z, u, N⟩ i).z (gstep M.tv M.dsp ⟨z, u, N⟩ i).u (some o) b
      by rw [fireY_yrow M N z u]; rfl]
    simp only [fireY, Xs, Ys]
    split_ifs
    · rfl
    · rw [mul_add, Finset.mul_sum]
      exact congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl (fun a _ => by rw [Phi_mul (gsc_pos o).le]; ring))

lemma fireF_flipS (N : Finset (Gate (Br s))) (i : Gate (Br s)) (b : Site m s) :
    fireF (gateList i).toFinset (flipS N) b = flipS (tog N i) b := by
  unfold fireF
  rcases b with ⟨j, y⟩ | a
  · by_cases hji : j = i
    · subst hji
      rw [if_pos (mem_gateList.2 ⟨y, rfl⟩)]
      by_cases h : j ∈ N <;> simp [flipS, tog, h]
    · rw [if_neg (by rw [mem_gateList]; rintro ⟨x, hx⟩; simp at hx; exact hji hx.1)]
      simp only [flipS, mem_tog_iff, hji, false_and, false_or, ne_eq, not_false_eq_true, true_and]
  · rw [if_neg (by rw [mem_gateList]; rintro ⟨x, hx⟩; simp at hx)]; rfl

/-! ### One gate in both copies -/

/-- The 92 letters of a two-copy firing of gate `i`. -/
def gateWord (i : Gate (Br s)) : List (Vtx m s) := wordOf (dblList (gateList i))

lemma length_gateWord (i : Gate (Br s)) : (gateWord (m := m) i).length = 92 := by
  simp [gateWord, length_wordOf, dblList, gateList, lsites]

/-- **§3.4, one gate.** A legal two-copy firing of gate `i` maps `Bst z u N` to the state of (1). -/
theorem gate_fire (z : Coord m s → ℤ) (u : ℤ) {N : Finset (Gate (Br s))} {i : Gate (Br s)}
    (hL : Legal N i) :
    gmutateSeq (gateWord i) (Bst M z u N) =
      Bst M (gstep M.tv M.dsp ⟨z, u, N⟩ i).z (gstep M.tv M.dsp ⟨z, u, N⟩ i).u (tog N i) := by
  have hz : ∀ a ∈ gateList (m := m) i, ∀ b ∈ gateList (m := m) i, Esite M a b = 0 := by
    intro a ha b hb
    obtain ⟨x, rfl⟩ := mem_gateList.1 (List.mem_toFinset.2 ha)
    obtain ⟨y, rfl⟩ := mem_gateList.1 (List.mem_toFinset.2 hb)
    exact Esite_gate_self M i x y
  have e1 : (fun x : Bool × Site m s => fireF (gateList i).toFinset (flipS N) x.2) =
      fun x => flipS (tog N i) x.2 := funext fun x => fireF_flipS N i x.2
  have e2 : fireX (Esite M) (gateList i).toFinset (Xs N) = Xs (tog N i) :=
    funext fun o => funext fun b => fireX_Xs M hL o b
  have e3 : fireY (Esite M) (gateList i).toFinset (Xs N) (Ys M z u) =
      Ys M (gstep M.tv M.dsp ⟨z, u, N⟩ i).z (gstep M.tv M.dsp ⟨z, u, N⟩ i).u :=
    funext fun o => funext fun b => fireY_Ys M N z u i o b
  unfold gateWord Bst
  rw [gmutateSeq_wordOf, fireList_dbl (Esite_skew M) _ (gateList_nodup i) hz _ _ _ _ Wg_skew, e1, e2,
    e3]

/-- A legal gate word, compiled. -/
theorem gates_fire : ∀ (w : List (Gate (Br s))) (σ : GS (Br s) (Coord m s → ℤ)), LegalRun σ.N w →
    gmutateSeq (w.flatMap gateWord) (Bst M σ.z σ.u σ.N) =
      Bst M (w.foldl (gstep M.tv M.dsp) σ).z (w.foldl (gstep M.tv M.dsp) σ).u
        (w.foldl (gstep M.tv M.dsp) σ).N
  | [], _, _ => rfl
  | i :: w, σ, ⟨hi, hw⟩ => by
    rw [List.flatMap_cons, gmutateSeq_append, gate_fire M σ.z σ.u hi]
    have hN : (gstep M.tv M.dsp ⟨σ.z, σ.u, σ.N⟩ i).N = tog σ.N i := by
      unfold gstep; split <;> rfl
    have := gates_fire w (gstep M.tv M.dsp ⟨σ.z, σ.u, σ.N⟩ i) (by rw [hN]; exact hw)
    rw [hN] at this
    rw [this]
    rfl

/-- The four-gate word `A_r B_r A_r B_r` of branch `r` (368 letters). -/
def blockWord (r : Br s) : List (Vtx m s) :=
  [((r, false) : Gate (Br s)), (r, true), (r, false), (r, true)].flatMap gateWord

lemma length_blockWord (r : Br s) : (blockWord (m := m) r).length = 368 := by
  simp [blockWord, length_gateWord]

/-- **Lemmas 2–5 combined.** On a valid `z`, the four-gate word of branch `r` maps
`Bst z 0 ∅` to `Bst (F_r z) 0 ∅`. -/
theorem block_word (r : Br s) (c : LConfig m s) :
    gmutateSeq (blockWord r) (Bst M (enc c) 0 ∅) = Bst M (M.Fm r (enc c)) 0 ∅ := by
  obtain ⟨c', hFc, htc, _⟩ := M.Fm_enc r c
  have hL : LegalRun (∅ : Finset (Gate (Br s))) [(r, false), (r, true), (r, false), (r, true)] :=
    legalRun_block ((r, false) : Gate (Br s)) [] trivial
  have h := gates_fire M [(r, false), (r, true), (r, false), (r, true)] ⟨enc c, 0, ∅⟩ hL
  have hF : M.tv r (enc c + M.tv r (enc c) • M.dsp r) = -M.tv r (enc c) := by
    rw [← htc, ← hFc]; rfl
  rw [gate_word_AB M.tv M.dsp r (enc c) (M.tv_enc_cases r c) hF] at h
  exact h

/-- **Upper bound (§3.4).** If the run from `C` reaches `C_*` after `T` instructions, the compiled
word of length `368 T` carries `B(C)` to `B(C_*)`. -/
theorem upper_bound (C : Config m s) (T : ℕ) (hT : M.HaltsIn C T) :
    ∃ ks : List (Vtx m s), ks.length = 368 * T ∧ gmutateSeq ks (Bmat M C) = Bmat M terminal := by
  have hl : M.lrunN T (liftC C) = some lterminal := by
    rw [← M.haltsIn_proj_iff, proj_liftC]; exact hT
  unfold Bmat
  rw [liftC_terminal]
  generalize liftC C = c at hl
  clear hT
  induction T generalizing c with
  | zero =>
    simp only [Machine.lrunN, Option.some.injEq] at hl
    exact ⟨[], rfl, by rw [hl]; rfl⟩
  | succ T ih =>
    simp only [Machine.lrunN] at hl
    cases hs : M.lstep c with
    | none => rw [hs] at hl; simp at hl
    | some c' =>
      rw [hs] at hl
      obtain ⟨ks, hlen, hks⟩ := ih c' hl
      obtain ⟨r, _, hF⟩ := M.exists_Fm_of_lstep hs
      refine ⟨blockWord r ++ ks, by rw [List.length_append, length_blockWord, hlen]; ring, ?_⟩
      rw [gmutateSeq_append, block_word, hF, hks]

end CounterSim
