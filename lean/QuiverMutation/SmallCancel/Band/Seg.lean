import QuiverMutation.SmallCancel.Band.Faces

/-!
# The band count, part 3: segments and the certified-letter invariant

`docs/collatz/BAND-BLUEPRINT.md`, §8. `segs ω` splits a word at its `t,s`-letters. For a set `C` of indices,
`KC C` is the set of elements of `K = ker(B3 → Γ)` whose reduced form uses only letters `b_γ` with `γ ∈ C`. The
invariant `SegV C β` on the list of segment values says:

* for two or more segments, every middle segment lies in `KC C`, and the wrap segment (last · first) lies in
  `KC C · β · KC C`;
* for a single segment, its value is conjugate to an element of `KC C · β · KC C`.

It survives free reduction and the replacement of a pinch by a side in `KC C'` (`segV_replace`).
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem

/-- The segments of a word between its `t,s`-letters. -/
def segs : Word 6 → List (Word 6)
  | [] => [[]]
  | q :: w => if stTS q then [] :: segs w else (q :: (segs w).headD []) :: (segs w).tail

theorem segs_ne_nil : ∀ w : Word 6, segs w ≠ []
  | [] => by simp [segs]
  | q :: w => by unfold segs; split_ifs <;> simp

theorem segs_cons_st {q : Fin 6 × Bool} (h : stTS q = true) (w : Word 6) : segs (q :: w) = [] :: segs w := by
  simp [segs, h]

theorem segs_cons_base {q : Fin 6 × Bool} (h : stTS q = false) (w : Word 6) :
    segs (q :: w) = (q :: (segs w).headD []) :: (segs w).tail := by
  simp [segs, h]

theorem dropLast_append_getLastD {L : List (Word 6)} (h : L ≠ []) : L.dropLast ++ [L.getLastD []] = L := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast h, Option.getD_some]
  exact List.dropLast_append_getLast h

theorem headD_cons_tail {L : List (Word 6)} (h : L ≠ []) : L.headD [] :: L.tail = L := by
  cases L with
  | nil => exact absurd rfl h
  | cons x L => rfl

/-- **Segments of a concatenation.** -/
theorem segs_join : ∀ (X Y : Word 6),
    segs (X ++ Y) = (segs X).dropLast ++ ((segs X).getLastD [] ++ (segs Y).headD []) :: (segs Y).tail
  | [], Y => by
    show segs Y = [] ++ ([] ++ (segs Y).headD []) :: (segs Y).tail
    simp only [List.nil_append]; exact (headD_cons_tail (segs_ne_nil Y)).symm
  | q :: X, Y => by
    have ih := segs_join X Y
    obtain ⟨z, Z, hZ⟩ : ∃ z Z, segs X = z :: Z := by
      cases h : segs X with
      | nil => exact absurd h (segs_ne_nil X)
      | cons z Z => exact ⟨z, Z, rfl⟩
    by_cases hq : stTS q = true
    · rw [List.cons_append, segs_cons_st hq, segs_cons_st hq, ih, hZ,
        List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons_append]
      simp only [List.getLastD_cons]
    · have hq' : stTS q = false := by simpa using hq
      rw [List.cons_append, segs_cons_base hq', segs_cons_base hq', ih, hZ]
      cases Z with
      | nil => simp
      | cons z' Z' =>
        simp only [List.headD_cons, List.tail_cons, List.cons_append, List.getLastD_cons,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]

theorem segs_append_st {x : Fin 6 × Bool} (hx : stTS x = true) (A B : Word 6) :
    segs (A ++ x :: B) = segs A ++ segs B := by
  rw [segs_join, segs_cons_st hx]
  simp only [List.headD_cons, List.append_nil, List.tail_cons]
  conv_rhs => rw [← dropLast_append_getLastD (segs_ne_nil A)]
  simp

theorem segs_free {W : Word 6} (hW : W.countP stTS = 0) : segs W = [W] := by
  induction W with
  | nil => rfl
  | cons q W ih =>
    have h0 := List.countP_eq_zero.1 hW
    have hq : stTS q = false := by simpa using h0 q List.mem_cons_self
    have hW' : W.countP stTS = 0 := List.countP_eq_zero.2 fun a ha => h0 a (List.mem_cons_of_mem _ ha)
    rw [segs_cons_base hq, ih hW']; rfl

/-! ### Certified subgroups -/

/-- Elements of `K` whose reduced form only uses letters indexed by `C`. -/
def KC (C : Set Γ) : Set B3 := {f | f.right = 1 ∧ ∀ q ∈ f.left.toWord, q.1 ∈ C}

theorem one_mem_KC (C : Set Γ) : (1 : B3) ∈ KC C := by
  refine ⟨rfl, fun q hq => ?_⟩
  simp at hq

theorem mul_mem_KC {C : Set Γ} {f g : B3} (hf : f ∈ KC C) (hg : g ∈ KC C) : f * g ∈ KC C := by
  refine ⟨by simp [hf.1, hg.1], fun q hq => ?_⟩
  have hl : (f * g).left = f.left * g.left := by
    rw [SemidirectProduct.mul_left, hf.1, map_one, MulAut.one_apply]
  rw [hl] at hq
  rcases mem_toWord_mul hq with h | h
  · exact hf.2 q h
  · exact hg.2 q h

theorem inv_mem_KC {C : Set Γ} {f : B3} (hf : f ∈ KC C) : f⁻¹ ∈ KC C := by
  refine ⟨by simp [hf.1], fun q hq => ?_⟩
  have hl : (f⁻¹).left = (f.left)⁻¹ := by
    rw [SemidirectProduct.inv_left, hf.1, inv_one, map_one, MulAut.one_apply]
  rw [hl, FreeGroup.toWord_inv] at hq
  simp only [FreeGroup.invRev, List.mem_reverse, List.mem_map] at hq
  obtain ⟨q', hq', rfl⟩ := hq
  exact hf.2 q' hq'

theorem KC_mono {C C' : Set Γ} (h : C ⊆ C') {f : B3} (hf : f ∈ KC C) : f ∈ KC C' :=
  ⟨hf.1, fun q hq => h (hf.2 q hq)⟩

/-- `KC C · β · KC C`. -/
def SpOK (C : Set Γ) (β f : B3) : Prop := ∃ g h, g ∈ KC C ∧ h ∈ KC C ∧ f = g * β * h

/-- Conjugate to an element of `KC C · β · KC C`. -/
def SpOKc (C : Set Γ) (β f : B3) : Prop := ∃ x g h, g ∈ KC C ∧ h ∈ KC C ∧ f = x * (g * β * h) * x⁻¹

theorem SpOK.mono {C C' : Set Γ} (hC : C ⊆ C') {β f : B3} (h : SpOK C β f) : SpOK C' β f := by
  obtain ⟨g, k, hg, hk, rfl⟩ := h
  exact ⟨g, k, KC_mono hC hg, KC_mono hC hk, rfl⟩

theorem SpOK.mul_right {C : Set Γ} {β f w : B3} (h : SpOK C β f) (hw : w ∈ KC C) : SpOK C β (f * w) := by
  obtain ⟨g, k, hg, hk, rfl⟩ := h
  exact ⟨g, k * w, hg, mul_mem_KC hk hw, by group⟩

theorem SpOK.mul_left {C : Set Γ} {β f w : B3} (h : SpOK C β f) (hw : w ∈ KC C) : SpOK C β (w * f) := by
  obtain ⟨g, k, hg, hk, rfl⟩ := h
  exact ⟨w * g, k, mul_mem_KC hw hg, hk, by group⟩

/-- The invariant on the list of segment values. -/
def SegV (C : Set Γ) (β : B3) (V : List B3) : Prop :=
  (∀ v, V = [v] → SpOKc C β v) ∧ (∀ f t M, V = f :: (M ++ [t]) → SpOK C β (t * f) ∧ ∀ m ∈ M, m ∈ KC C)

theorem getLastD_snoc (l : List B3) (a d : B3) : (l ++ [a]).getLastD d = a := by
  simp [List.getLastD_eq_getLast?]

theorem dropLast_snoc (l : List B3) (a : B3) : (l ++ [a]).dropLast = l := by
  simp

theorem snoc_inj {l l' : List B3} {a a' : B3} (h : l ++ [a] = l' ++ [a']) : l = l' ∧ a = a' := by
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  exact ⟨h1, by simpa using h2⟩

theorem exists_snoc {V : List B3} (h : V ≠ []) : ∃ B t, V = B ++ [t] := by
  rcases List.eq_nil_or_concat V with h' | ⟨B, t, h'⟩
  · exact absurd h' h
  · exact ⟨B, t, by rw [h', List.concat_eq_append]⟩

/-- **Replacing a middle segment** (`V₁ ++ v :: V₂`, both sides nonempty) by a factor `w ∈ KC C'` that merges
its neighbours. -/
theorem segV_replace {C C' : Set Γ} (hC : C ⊆ C') {β : B3} {V₁ V₂ : List B3} {v w : B3}
    (h : SegV C β (V₁ ++ v :: V₂)) (h₁ : V₁ ≠ []) (h₂ : V₂ ≠ []) (hw : w ∈ KC C') :
    SegV C' β (V₁.dropLast ++ (V₁.getLastD 1 * w * V₂.headD 1) :: V₂.tail) := by
  obtain ⟨f, A, rfl⟩ : ∃ f A, V₁ = f :: A := by
    cases V₁ with
    | nil => exact absurd rfl h₁
    | cons f A => exact ⟨f, A, rfl⟩
  obtain ⟨B, t, rfl⟩ := exists_snoc h₂
  obtain ⟨hw1, hmid⟩ := h.2 f t (A ++ v :: B) (by simp)
  have hmid' : ∀ m ∈ A ++ v :: B, m ∈ KC C' := fun m hm => KC_mono hC (hmid m hm)
  have hw1' := hw1.mono hC
  by_cases hA : A = []
  · subst hA
    cases B with
    | nil =>
      have e : ([f] : List B3).dropLast ++ ([f].getLastD 1 * w * ([] ++ [t]).headD 1) :: ([] ++ [t]).tail =
          [f * w * t] := rfl
      rw [e]
      refine ⟨fun u hu => ?_, fun f' t' M hM => ?_⟩
      · obtain rfl : f * w * t = u := by simpa using hu
        obtain ⟨g, k, hg, hk, hgk⟩ := hw1'
        refine ⟨t⁻¹, g, k * w, hg, mul_mem_KC hk hw, ?_⟩
        rw [show g * β * (k * w) = t * f * w by rw [← mul_assoc, ← hgk]]
        group
      · have := congrArg List.length hM; simp at this
    | cons b₀ B' =>
      have e : ([f] : List B3).dropLast ++ ([f].getLastD 1 * w * (b₀ :: B' ++ [t]).headD 1) ::
          (b₀ :: B' ++ [t]).tail = (f * w * b₀) :: (B' ++ [t]) := rfl
      rw [e]
      refine ⟨fun u hu => by simp at hu, fun f' t' M hM => ?_⟩
      simp only [List.cons.injEq] at hM
      obtain ⟨rfl, hM⟩ := hM
      obtain ⟨rfl, rfl⟩ := snoc_inj hM
      refine ⟨?_, fun m hm => hmid' m (by simp [hm])⟩
      have hb₀ : b₀ ∈ KC C' := hmid' b₀ (by simp)
      have := (hw1'.mul_right hw).mul_right hb₀
      simpa [mul_assoc] using this
  · obtain ⟨A', a, rfl⟩ := exists_snoc hA
    have hd : (f :: (A' ++ [a])).dropLast = f :: A' := by
      rw [← List.cons_append, dropLast_snoc]
    have hl : (f :: (A' ++ [a])).getLastD 1 = a := by
      rw [← List.cons_append, getLastD_snoc]
    rw [hd, hl]
    have ha : a ∈ KC C' := hmid' a (by simp)
    cases B with
    | nil =>
      simp only [List.nil_append, List.headD_cons, List.tail_cons]
      refine ⟨fun u hu => by simp at hu, fun f' t' M hM => ?_⟩
      simp only [List.cons_append, List.cons.injEq] at hM
      obtain ⟨rfl, hM⟩ := hM
      obtain ⟨rfl, rfl⟩ := snoc_inj hM
      refine ⟨?_, fun m hm => hmid' m (by simp [hm])⟩
      have := hw1'.mul_left (mul_mem_KC ha hw)
      simpa [mul_assoc] using this
    | cons b₀ B' =>
      simp only [List.cons_append, List.headD_cons, List.tail_cons]
      refine ⟨fun u hu => by simp at hu, fun f' t' M hM => ?_⟩
      simp only [List.cons.injEq] at hM
      obtain ⟨rfl, hM⟩ := hM
      rw [show A' ++ (a * w * b₀) :: (B' ++ [t]) = (A' ++ (a * w * b₀) :: B') ++ [t] by simp] at hM
      obtain ⟨rfl, rfl⟩ := snoc_inj hM
      refine ⟨hw1', fun m hm => ?_⟩
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hm | rfl | hm
      · exact hmid' m (by simp [hm])
      · exact mul_mem_KC (mul_mem_KC ha hw) (hmid' b₀ (by simp))
      · exact hmid' m (by simp [hm])

/-- The invariant on a word. -/
def SegOK (C : Set Γ) (β : B3) (ω : Word 6) : Prop := SegV C β ((segs ω).map valB)

theorem getLastD_map_valB {L : List (Word 6)} (h : L ≠ []) :
    (L.map valB).getLastD 1 = valB (L.getLastD []) := by
  obtain ⟨B, t, rfl⟩ : ∃ B t, L = B ++ [t] := by
    rcases List.eq_nil_or_concat L with h' | ⟨B, t, h'⟩
    · exact absurd h' h
    · exact ⟨B, t, by rw [h', List.concat_eq_append]⟩
  simp [List.getLastD_eq_getLast?]

theorem headD_map_valB {L : List (Word 6)} (h : L ≠ []) : (L.map valB).headD 1 = valB (L.headD []) := by
  cases L with
  | nil => exact absurd rfl h
  | cons x L => rfl

theorem map_segs_join (X Y : Word 6) :
    (segs (X ++ Y)).map valB = ((segs X).map valB).dropLast ++
      (((segs X).map valB).getLastD 1 * ((segs Y).map valB).headD 1) :: ((segs Y).map valB).tail := by
  rw [segs_join, getLastD_map_valB (segs_ne_nil X), headD_map_valB (segs_ne_nil Y)]
  simp [List.map_dropLast, valB_append]

/-- **Replacing a pinch by a side.** -/
theorem segOK_replace {C C' : Set Γ} (hC : C ⊆ C') {β : B3} {X τ₂ u W : Word 6} {x x' : Fin 6 × Bool}
    (hx : stTS x = true) (hx' : stTS x' = true) (hu : u.countP stTS = 0) (hW : W.countP stTS = 0)
    (hWv : valB W ∈ KC C') (h : SegOK C β (X ++ x :: (u ++ x' :: τ₂))) : SegOK C' β (X ++ (W ++ τ₂)) := by
  unfold SegOK at h ⊢
  rw [segs_append_st hx, segs_append_st hx', segs_free hu] at h
  rw [map_segs_join, segs_join W τ₂, segs_free hW]
  simp only [List.map_append, List.map_cons, List.map_nil, List.singleton_append] at h
  have := segV_replace hC h (by simpa using segs_ne_nil X) (by simpa using segs_ne_nil τ₂) hWv
  convert this using 2
  simp only [List.dropLast_singleton, List.getLastD_cons, List.getLastD_nil, List.nil_append,
    List.headD_cons, List.tail_cons, List.map_cons, valB_append, headD_map_valB (segs_ne_nil τ₂), List.map_tail]
  try rw [mul_assoc]

theorem valB_pair (z : Fin 6 × Bool) : valB [z, (z.1, !z.2)] = 1 := by
  rcases z with ⟨j, b⟩
  cases b <;> simp [valB]

/-- **Free reduction keeps the invariant.** -/
theorem segOK_step {C : Set Γ} {β : B3} {L₁ L₂ : Word 6} (h : FreeGroup.Red.Step L₁ L₂)
    (hS : SegOK C β L₁) : SegOK C β L₂ := by
  cases h with
  | @not A B x b =>
    unfold SegOK at hS ⊢
    by_cases hst : stTS (x, b) = true
    · have hst' : stTS (x, !b) = true := hst
      rw [segs_append_st hst, segs_cons_st hst'] at hS
      rw [map_segs_join]
      simp only [List.map_append, List.map_cons] at hS
      have := segV_replace (subset_refl C) hS (by simpa using segs_ne_nil A) (by simpa using segs_ne_nil B)
        (one_mem_KC C)
      simpa using this
    · have hb : stTS (x, b) = false := by simpa using hst
      have hb' : stTS (x, !b) = false := hb
      rw [map_segs_join] at hS ⊢
      rw [segs_cons_base hb, segs_cons_base hb'] at hS
      simp only [List.map_cons, List.headD_cons, List.tail_cons] at hS
      convert hS using 3
      · rw [show (x, b) :: (x, !b) :: (segs B).headD [] = [(x, b), (x, !b)] ++ (segs B).headD [] from rfl,
          valB_append, valB_pair, one_mul, headD_map_valB (segs_ne_nil B)]
      · rw [List.map_tail]

theorem segOK_red {C : Set Γ} {β : B3} {L₁ L₂ : Word 6} (h : FreeGroup.Red L₁ L₂) (hS : SegOK C β L₁) :
    SegOK C β L₂ := by
  induction h with
  | refl => exact hS
  | tail _ hstep ih => exact segOK_step hstep ih

theorem segOK_mono {C C' : Set Γ} (hC : C ⊆ C') {β : B3} {ω : Word 6} (h : SegOK C β ω) : SegOK C' β ω := by
  refine ⟨fun v hv => ?_, fun f t M hM => ?_⟩
  · obtain ⟨x, g, k, hg, hk, e⟩ := h.1 v hv
    exact ⟨x, g, k, KC_mono hC hg, KC_mono hC hk, e⟩
  · obtain ⟨h1, h2⟩ := h.2 f t M hM
    exact ⟨h1.mono hC, fun m hm => KC_mono hC (h2 m hm)⟩

end SmallCancel.Band
