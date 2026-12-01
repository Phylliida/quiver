import QuiverMutation.SmallCancel.Band.Loop

/-!
# The band count, part 6: the acceptance corridor

`docs/collatz/BAND-BLUEPRINT.md`, §8. The boundary word `ternWord n = c · B · c⁻¹ · B⁻¹` is reduced; the
`c`-corridor from its `c` to its `c⁻¹` has side pieces `t^{±1}`, `s^{±1}`, `a b^{±1} a⁻¹` (`cface_table`), so the
segments of its sides are certified at radius `0`; killing `c` turns each of the two pieces into a region with
`c`-free relators.
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem Multiplicative

/-! ### `ternWord n` is reduced -/

theorem isReduced_replicate (x : Fin 6 × Bool) : ∀ r, FreeGroup.IsReduced (List.replicate r x)
  | 0 => FreeGroup.IsReduced.nil
  | r + 1 => by
    rw [List.replicate_succ, FreeGroup.IsReduced, List.isChain_cons]
    refine ⟨fun y hy => ?_, isReduced_replicate x r⟩
    have : y = x := by
      cases r with
      | zero => simp at hy
      | succ r => simpa [List.replicate_succ] using hy.symm
    subst this; exact fun _ => rfl

theorem isReduced_sep {l₁ l₂ : Word 6} {y : Fin 6 × Bool} (h₁ : FreeGroup.IsReduced l₁)
    (h₂ : FreeGroup.IsReduced l₂) (hy₁ : ∀ x ∈ l₁, x.1 ≠ y.1) (hy₂ : ∀ x ∈ l₂, x.1 ≠ y.1) :
    FreeGroup.IsReduced (l₁ ++ y :: l₂) := by
  rw [FreeGroup.IsReduced, List.isChain_append, List.isChain_cons]
  refine ⟨h₁, ⟨fun z hz h => absurd h.symm (hy₂ z (List.mem_of_mem_head? hz)), h₂⟩, fun x hx z hz h => ?_⟩
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
  subst hz
  exact absurd h (hy₁ x (List.mem_of_mem_getLast? hx))

theorem isReduced_invWord {w : Word 6} (h : FreeGroup.IsReduced w) : FreeGroup.IsReduced (invWord w) := by
  rw [invWord, FreeGroup.IsReduced, List.isChain_reverse, List.isChain_map]
  refine List.IsChain.imp (fun a b hab => ?_) h
  intro e
  simp only at e ⊢
  rw [hab e.symm]

theorem mem_invWord {w : Word 6} {x : Fin 6 × Bool} (h : x ∈ invWord w) : ∃ y ∈ w, x.1 = y.1 := by
  simp only [invWord, List.mem_reverse, List.mem_map] at h
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y, hy, rfl⟩

theorem ternA_spec : ∀ n, FreeGroup.IsReduced (ternA n) ∧ (∀ x ∈ (ternA n).head?, x.2 = true) ∧
    (∀ x ∈ (ternA n).getLast?, x.1 = 5 → x.2 = false) ∧ (∀ x ∈ ternA n, x.1 = 0 ∨ x.1 = 5) ∧
    (n ≠ 0 → ternA n ≠ []) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · simp [ternA, FreeGroup.IsReduced.nil]
  · rw [ternA]
    by_cases h0 : (n + 1) / 3 = 0
    · rw [if_pos h0, List.append_nil]
      have hr : (n + 1) % 3 = n + 1 := by omega
      rw [hr]
      refine ⟨isReduced_replicate _ _, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ => by simp⟩
      · rw [List.replicate_succ] at hx; simp at hx; rw [← hx]
      · rw [List.replicate_succ'] at hx; simp at hx; rw [← hx]; simp
      · rw [List.mem_replicate] at hx; rw [hx.2]; simp
    · rw [if_neg h0]
      obtain ⟨hR, hH, hL, hM, hN⟩ := ih ((n + 1) / 3) (by omega)
      have hne := hN h0
      set A := ternA ((n + 1) / 3)
      set r := (n + 1) % 3
      have hrest : FreeGroup.IsReduced ((5, true) :: (A ++ [(5, false)])) := by
        rw [FreeGroup.IsReduced, List.isChain_cons]
        refine ⟨fun y hy e => ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ hne] at hy
          exact (hH y hy).symm
        · rw [List.isChain_append]
          refine ⟨hR, List.isChain_singleton _, fun x hx y hy e => ?_⟩
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          exact hL x hx e
      refine ⟨?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun _ => by simp⟩
      · rw [FreeGroup.IsReduced, List.isChain_append]
        refine ⟨isReduced_replicate _ _, hrest, fun x hx y hy e => ?_⟩
        have hx' : x = (0, true) := (List.mem_replicate.1 (List.mem_of_mem_getLast? hx)).2
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy hx'
        simp at e
      · cases hr : r with
        | zero => simp [hr] at hx; rw [← hx]
        | succ r' => rw [hr, List.replicate_succ] at hx; simp at hx; rw [← hx]
      · have : (List.replicate r ((0 : Fin 6), true) ++ (5, true) :: (A ++ [(5, false)])).getLast? =
            some (5, false) := by
          rw [show List.replicate r ((0 : Fin 6), true) ++ (5, true) :: (A ++ [(5, false)]) =
            (List.replicate r ((0 : Fin 6), true) ++ (5, true) :: A) ++ [(5, false)] by simp]
          exact List.getLast?_concat
        rw [this] at hx
        simp at hx; rw [← hx]; simp
      · simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ⟨-, rfl⟩ | rfl | hx | rfl
        · simp
        · simp
        · exact hM x hx
        · simp

theorem ternBn_letters (n : ℕ) : ∀ x ∈ ternBn n, x.1 ≠ 4 ∧ stTS x = false := by
  intro x hx
  have hM := (ternA_spec n).2.2.2.1
  have key : x.1 = 0 ∨ x.1 = 5 ∨ x.1 = 1 := by
    simp only [ternBn, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · rcases hM x hx with h | h <;> simp [h]
    · simp
    · obtain ⟨y, hy, e⟩ := mem_invWord hx
      rcases hM y hy with h | h <;> simp [e, h]
  rcases x with ⟨j, b⟩
  simp only at key
  rcases key with rfl | rfl | rfl <;> simp [stTS]

theorem isReduced_ternBn (n : ℕ) : FreeGroup.IsReduced (ternBn n) := by
  have hM := (ternA_spec n).2.2.2.1
  refine isReduced_sep (ternA_spec n).1 (isReduced_invWord (ternA_spec n).1) (fun x hx => ?_) (fun x hx => ?_)
  · rcases hM x hx with h | h <;> simp [h]
  · obtain ⟨y, hy, e⟩ := mem_invWord hx
    rcases hM y hy with h | h <;> simp [e, h]

theorem isReduced_ternWord (n : ℕ) : FreeGroup.IsReduced (ternWord n) := by
  have hB := ternBn_letters n
  have hsep : FreeGroup.IsReduced (ternBn n ++ (4, false) :: invWord (ternBn n)) :=
    isReduced_sep (isReduced_ternBn n) (isReduced_invWord (isReduced_ternBn n)) (fun x hx => (hB x hx).1)
      (fun x hx => by obtain ⟨y, hy, e⟩ := mem_invWord hx; rw [e]; exact (hB y hy).1)
  rw [ternWord, commC6, FreeGroup.IsReduced, List.isChain_cons]
  refine ⟨fun y hy e => ?_, hsep⟩
  have hne : ternBn n ≠ [] := by simp [ternBn]
  rw [List.head?_append_of_ne_nil _ hne] at hy
  exact absurd e.symm (hB y (List.mem_of_mem_head? hy)).1

/-! ### The faces of the acceptance relators -/

/-- Side pieces of `c`-faces: `t^{±1}`, `s^{±1}`, `a b^{±1} a⁻¹`. -/
def cpiece (Y : Word 6) : Bool :=
  decide (Y = [(2, true)] ∨ Y = [(2, false)] ∨ Y = [(3, true)] ∨ Y = [(3, false)] ∨
    Y = [(0, true), (1, true), (0, false)] ∨ Y = [(0, true), (1, false), (0, false)])

/-- Split a face read from a `c`-letter. -/
def splitC (l : Word 6) : Option (Word 6 × Word 6) :=
  match l with
  | [] => none
  | _ :: rest =>
    match rest.dropWhile (fun q => !stC q) with
    | [] => none
    | _ :: Yb => some (rest.takeWhile (fun q => !stC q), Yb)

def cfaceOK (l : Word 6) : Bool :=
  match splitC l with
  | none => false
  | some (Ya, Yb) => cpiece Ya && cpiece Yb

theorem cface_table : ∀ r ∈ ternRels, isCRel r = true → ∀ l ∈ allRots r ++ allRots (rinv finv r),
    stC (l.headD (0, true)) = true → cfaceOK l = true := by
  decide +kernel

theorem rel_facts : ∀ r ∈ ternRels, (r.countP stC = 0 ∨ r.countP stC = 2) ∧ (r.countP stC ≠ 0 → isCRel r = true) ∧
    r ≠ [] ∧ (isCRel r = true → r.countP stC ≠ 0) := by
  decide +kernel

/-- Face boundaries of all relators. -/
def FaceT (l : Word 6) : Prop := ∃ r ∈ ternRels, l.IsRotated r ∨ l.IsRotated (rinv finv r)

theorem FaceT.countP {st : Fin 6 × Bool → Bool} (hst : ∀ a, st (finv a) = st a) {l : Word 6} {r : Word 6}
    (h : l.IsRotated r ∨ l.IsRotated (rinv finv r)) : l.countP st = r.countP st := by
  rcases h with h | h
  · exact countP_rotated h
  · rw [countP_rotated h, countP_rinv hst]

theorem FaceT.countC {l : Word 6} (h : FaceT l) : l.countP stC = 0 ∨ l.countP stC = 2 := by
  obtain ⟨r, hr, h⟩ := h
  rw [FaceT.countP stC_finv h]; exact (rel_facts r hr).1

theorem FaceT.faceR {l : Word 6} (h : FaceT l) (h0 : l.countP stC = 0) : FaceR l := by
  obtain ⟨r, hr, h⟩ := h
  refine ⟨r, hr, ?_, h⟩
  by_contra hc
  have := (rel_facts r hr).2.2.2 (by simpa using hc)
  rw [FaceT.countP stC_finv h] at h0
  exact this h0

theorem takeWhile_splitC : ∀ (Ya : Word 6) (σ' : Fin 6 × Bool) (Yb : Word 6), Ya.countP stC = 0 →
    stC σ' = true → (Ya ++ σ' :: Yb).takeWhile (fun q => !stC q) = Ya ∧
      (Ya ++ σ' :: Yb).dropWhile (fun q => !stC q) = σ' :: Yb
  | [], σ', Yb, _, h => by simp [h]
  | y :: Ya, σ', Yb, h0, h => by
    have hy : stC y = false := by
      have := List.countP_eq_zero.1 h0 y List.mem_cons_self; simpa using this
    have := takeWhile_splitC Ya σ' Yb (List.countP_eq_zero.2 fun a ha =>
      List.countP_eq_zero.1 h0 a (List.mem_cons_of_mem _ ha)) h
    simp [hy, this.1, this.2]

theorem cface_struct {σ σ' : Fin 6 × Bool} {Ya Yb : Word 6} (hF : FaceT (σ :: (Ya ++ σ' :: Yb)))
    (hσ : stC σ = true) (ha : Ya.countP stC = 0) (hb : Yb.countP stC = 0) :
    stC σ' = true ∧ cpiece Ya = true ∧ cpiece Yb = true := by
  have hσ' : stC σ' = true := by
    rcases hF.countC with h | h
    · simp [List.countP_cons, List.countP_append, hσ] at h
    · simp only [List.countP_cons, List.countP_append, ha, hb, hσ] at h
      by_contra h'
      simp [h'] at h
  refine ⟨hσ', ?_⟩
  obtain ⟨r, hr, hrot⟩ := hF
  have hcr : isCRel r = true := (rel_facts r hr).2.1 (by
    rw [← FaceT.countP stC_finv hrot]; simp [List.countP_cons, hσ])
  have hmem : σ :: (Ya ++ σ' :: Yb) ∈ allRots r ++ allRots (rinv finv r) := by
    rcases hrot with h | h
    · exact List.mem_append_left _ (mem_allRots h (List.cons_ne_nil _ _))
    · exact List.mem_append_right _ (mem_allRots h (List.cons_ne_nil _ _))
  have hok := cface_table r hr hcr _ hmem (by simpa using hσ)
  obtain ⟨h1, h2⟩ := takeWhile_splitC Ya σ' Yb ha hσ'
  simp only [cfaceOK, splitC, h1, h2, Bool.and_eq_true] at hok
  exact hok

theorem c_chain : ∀ (sides : List (Side (Fin 6))) (a b : Fin 6 × Bool), SChain a sides b → stC a = true →
    (∀ q ∈ sides, FaceT (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP stC = 0 ∧
      q.2.2.2.1.countP stC = 0) →
    ∀ q ∈ sides, cpiece q.2.1 = true ∧ cpiece q.2.2.2.1 = true
  | [], _, _, _, _, _ => by simp
  | q :: l, a, b, h, ha, hF => by
    obtain ⟨hq, hl⟩ := h
    obtain ⟨hf, h1, h2⟩ := hF q List.mem_cons_self
    have hσ : stC q.1 = true := by rw [hq]; exact ha
    obtain ⟨hσ', hA, hB⟩ := cface_struct hf hσ h1 h2
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact ⟨hA, hB⟩
    · exact c_chain l _ b hl (by rw [stC_finv]; exact hσ') (fun q'' h'' => hF q'' (List.mem_cons_of_mem _ h''))
        q' hq'

/-! ### Segments of the acceptance sides -/

theorem aΓ_mem_Cert : aΓ ∈ Cert 0 := ⟨rfl, 0, le_rfl, by
  show EWWithin wtE 0 (toAdd (ofAdd (1 : Z3)))
  rw [toAdd_ofAdd]; exact EWWithin.base⟩

theorem bb3_mem_KC {γ : Γ} {C : Set Γ} (h : γ ∈ C) : bb3 γ ∈ KC C := by
  refine ⟨rfl, fun q hq => ?_⟩
  simp only [bb3, SemidirectProduct.left_inl, FreeGroup.toWord_of, List.mem_singleton] at hq
  rw [hq]; exact h

theorem mem_of_bb3_mem_KC {γ : Γ} {C : Set Γ} (h : bb3 γ ∈ KC C) : γ ∈ C := by
  have := h.2 (γ, true) (by simp [bb3, FreeGroup.toWord_of])
  exact this

theorem cpiece_val {Y : Word 6} (h : cpiece Y = true) :
    (∃ y, Y = [y] ∧ stTS y = true) ∨ (Y.countP stTS = 0 ∧ valB Y ∈ KC (Cert 0)) := by
  have hb : bb3 aΓ = A3 * b3 * A3⁻¹ := by rw [bb3_eq]; rfl
  simp only [cpiece, decide_eq_true_eq] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, rfl, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl⟩
  · exact Or.inl ⟨_, rfl, rfl⟩
  · refine Or.inr ⟨rfl, ?_⟩
    have : valB [(0, true), (1, true), (0, false)] = bb3 aΓ := by rw [hb]; simp [valB, vB, mul_assoc]
    rw [this]; exact bb3_mem_KC aΓ_mem_Cert
  · refine Or.inr ⟨rfl, ?_⟩
    have : valB [(0, true), (1, false), (0, false)] = (bb3 aΓ)⁻¹ := by
      rw [hb]; simp [valB, vB, mul_assoc]
    rw [this]; exact inv_mem_KC (bb3_mem_KC aΓ_mem_Cert)

theorem segs_pieces {C : Set Γ} : ∀ (P : List (Word 6)),
    (∀ Y ∈ P, (∃ y, Y = [y] ∧ stTS y = true) ∨ (Y.countP stTS = 0 ∧ valB Y ∈ KC C)) →
    ∀ g ∈ segs P.flatten, valB g ∈ KC C
  | [], _ => by intro g hg; simp [segs] at hg; subst hg; exact one_mem_KC C
  | Y :: P, hP => by
    have ih := segs_pieces P (fun Y' h' => hP Y' (List.mem_cons_of_mem _ h'))
    intro g hg
    rw [List.flatten_cons] at hg
    rcases hP Y List.mem_cons_self with ⟨y, rfl, hy⟩ | ⟨h0, hv⟩
    · rw [List.singleton_append, segs_cons_st hy] at hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact one_mem_KC C
      · exact ih g hg
    · rw [segs_join, segs_free h0] at hg
      simp only [List.dropLast_singleton, List.getLastD_cons, List.getLastD_nil, List.nil_append,
        List.mem_cons] at hg
      have hne := segs_ne_nil P.flatten
      rcases hg with rfl | hg
      · rw [valB_append]
        refine mul_mem_KC hv (ih _ ?_)
        cases h' : segs P.flatten with
        | nil => exact absurd h' hne
        | cons z Z => simp
      · exact ih g (List.mem_of_mem_tail hg)

theorem segV_single {C : Set Γ} {β v : B3} (h : SpOKc C β v) : SegV C β [v] := by
  refine ⟨fun u hu => by simp at hu; rw [← hu]; exact h, fun f t M hM => ?_⟩
  have := congrArg List.length hM; simp at this

theorem segV_multi {C : Set Γ} {β f t : B3} {M : List B3} (h1 : SpOK C β (t * f)) (h2 : ∀ m ∈ M, m ∈ KC C) :
    SegV C β (f :: (M ++ [t])) := by
  refine ⟨fun u hu => by simp at hu, fun f' t' M' hM => ?_⟩
  simp only [List.cons.injEq] at hM
  obtain ⟨rfl, hM⟩ := hM
  obtain ⟨rfl, rfl⟩ := snoc_inj hM
  exact ⟨h1, h2⟩

theorem exists_snocW {V : List (Word 6)} (h : V ≠ []) : ∃ B t, V = B ++ [t] := by
  rcases List.eq_nil_or_concat V with h' | ⟨B, t, h'⟩
  · exact absurd h' h
  · exact ⟨B, t, by rw [h', List.concat_eq_append]⟩

theorem segOK_init_right {C : Set Γ} {X P : Word 6} (hP : P.countP stTS = 0)
    (hX : ∀ g ∈ segs X, valB g ∈ KC C) : SegOK C (valB P) (X ++ P) := by
  unfold SegOK
  rw [segs_join, segs_free hP]
  obtain ⟨Z₀, Zs, hZ⟩ : ∃ Z₀ Zs, segs X = Z₀ :: Zs := by
    cases h' : segs X with
    | nil => exact absurd h' (segs_ne_nil X)
    | cons Z₀ Zs => exact ⟨Z₀, Zs, rfl⟩
  have h0 : valB Z₀ ∈ KC C := hX Z₀ (by rw [hZ]; simp)
  rw [hZ]
  rcases eq_or_ne Zs [] with rfl | hne
  · simp only [List.dropLast_singleton, List.getLastD_cons, List.getLastD_nil, List.headD_cons, List.tail_cons,
      List.nil_append, List.map_cons, List.map_nil, valB_append]
    exact segV_single ⟨1, valB Z₀, 1, h0, one_mem_KC C, by group⟩
  · obtain ⟨Ys, z, rfl⟩ := exists_snocW hne
    have hz : valB z ∈ KC C := hX z (by rw [hZ]; simp)
    have hYs : ∀ m ∈ Ys.map valB, m ∈ KC C := fun m hm => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact hX y (by rw [hZ]; simp [hy])
    have e : (Z₀ :: (Ys ++ [z])).dropLast ++ ((Z₀ :: (Ys ++ [z])).getLastD [] ++ [P].headD []) :: [P].tail =
        Z₀ :: (Ys ++ [z ++ P]) := by
      rw [← List.cons_append, List.dropLast_concat]
      simp only [List.getLastD_eq_getLast?, List.getLast?_concat, Option.getD_some]
      simp
    rw [e]
    simp only [List.map_cons, List.map_append, List.map_nil, valB_append]
    exact segV_multi ⟨valB z, valB Z₀, hz, h0, by group⟩ hYs

theorem segOK_init_left {C : Set Γ} {X P : Word 6} (hP : P.countP stTS = 0)
    (hX : ∀ g ∈ segs X, valB g ∈ KC C) : SegOK C (valB P) (P ++ X) := by
  unfold SegOK
  rw [segs_join, segs_free hP]
  obtain ⟨Z₀, Zs, hZ⟩ : ∃ Z₀ Zs, segs X = Z₀ :: Zs := by
    cases h' : segs X with
    | nil => exact absurd h' (segs_ne_nil X)
    | cons Z₀ Zs => exact ⟨Z₀, Zs, rfl⟩
  have h0 : valB Z₀ ∈ KC C := hX Z₀ (by rw [hZ]; simp)
  rw [hZ]
  simp only [List.dropLast_singleton, List.getLastD_cons, List.getLastD_nil, List.headD_cons, List.tail_cons,
    List.nil_append]
  rcases eq_or_ne Zs [] with rfl | hne
  · simp only [List.map_cons, List.map_nil, valB_append]
    exact segV_single ⟨1, 1, valB Z₀, one_mem_KC C, h0, by group⟩
  · obtain ⟨Ys, z, rfl⟩ := exists_snocW hne
    have hz : valB z ∈ KC C := hX z (by rw [hZ]; simp)
    have hYs : ∀ m ∈ Ys.map valB, m ∈ KC C := fun m hm => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact hX y (by rw [hZ]; simp [hy])
    simp only [List.map_cons, List.map_append, List.map_nil, valB_append]
    exact segV_multi ⟨valB z, valB Z₀, hz, h0, by group⟩ hYs

/-! ### Killing `c` -/

/-- `c ↦ 1`. -/
def κv : Fin 6 → FreeGroup (Fin 6) := fun j => if j = 4 then 1 else FreeGroup.of j

theorem evalW_κv_cfree : ∀ (w : Word 6), (∀ p ∈ w, p.1 ≠ 4) → evalW κv w = FreeGroup.mk w
  | [], _ => rfl
  | (j, b) :: w, h => by
    have hj : j ≠ 4 := h (j, b) List.mem_cons_self
    rw [evalW_cons, evalW_κv_cfree w (fun p hp => h p (List.mem_cons_of_mem _ hp)),
      show ((j, b) :: w : Word 6) = [(j, b)] ++ w from rfl, ← FreeGroup.mul_mk]
    congr 1
    cases b
    · simp only [κv, if_neg hj, cond_false]
      rw [show FreeGroup.of j = FreeGroup.mk [(j, true)] from rfl, FreeGroup.inv_mk]
      rfl
    · simp only [κv, if_neg hj, cond_true]
      rfl

theorem evalW_κv_crel : ∀ r ∈ ternRels, isCRel r = true → evalW κv r = 1 := by
  decide +kernel

theorem cfree_of_countC {l : Word 6} (h : l.countP stC = 0) : ∀ p ∈ l, p.1 ≠ 4 := by
  intro p hp
  have := List.countP_eq_zero.1 h p hp
  simpa [stC] using this

theorem evalW_κv_face {l : Word 6} (h : FaceT l) (h0 : l.countP stC ≠ 0) : evalW κv l = 1 := by
  obtain ⟨r, hr, hrot⟩ := h
  have hc : isCRel r = true := (rel_facts r hr).2.1 (by rwa [FaceT.countP stC_finv hrot] at h0)
  rcases hrot with h | h
  · exact evalW_rot_eq_one _ h (evalW_κv_crel r hr hc)
  · refine evalW_rot_eq_one _ h ?_
    rw [evalW_rinv, evalW_κv_crel r hr hc, inv_one]

/-- The `c`-free faces of a cval list, with `c` killed in the conjugators. -/
def ckill (out : List (FreeGroup (Fin 6) × Word 6 × ℕ)) : List (FreeGroup (Fin 6) × Word 6 × ℕ) :=
  (out.filter fun e => e.2.1.countP stC = 0).map fun e => (FreeGroup.lift κv e.1, e.2.1, e.2.2)

theorem lift_cval_kill : ∀ (out : List (FreeGroup (Fin 6) × Word 6 × ℕ)), (∀ e ∈ out, FaceT e.2.1) →
    FreeGroup.lift κv (cval out) = cval (ckill out)
  | [], _ => by simp [cval, ckill]
  | e :: out, h => by
    have ih := lift_cval_kill out (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [cval_cons, map_mul, ih]
    by_cases h0 : e.2.1.countP stC = 0
    · have hk : ckill (e :: out) = (FreeGroup.lift κv e.1, e.2.1, e.2.2) :: ckill out := by
        rw [ckill, List.filter_cons_of_pos
          (p := fun e : FreeGroup (Fin 6) × Word 6 × ℕ => decide (e.2.1.countP stC = 0))
          (by show decide (e.2.1.countP stC = 0) = true; exact decide_eq_true h0), List.map_cons]; rfl
      rw [hk, cval_cons]
      simp only [map_mul, map_inv, lift_mk_eq_evalW, evalW_κv_cfree _ (cfree_of_countC h0)]
    · have hk : ckill (e :: out) = ckill out := by
        rw [ckill, List.filter_cons_of_neg
          (p := fun e : FreeGroup (Fin 6) × Word 6 × ℕ => decide (e.2.1.countP stC = 0))
          (by show ¬ decide (e.2.1.countP stC = 0) = true; exact fun h' => h0 (of_decide_eq_true h'))]; rfl
      rw [hk]
      simp only [map_mul, map_inv, lift_mk_eq_evalW, evalW_κv_face (h e List.mem_cons_self) h0, inv_one,
        mul_one, mul_inv_cancel, one_mul]

theorem validL_ckill {out : List (FreeGroup (Fin 6) × Word 6 × ℕ)} (h : ∀ e ∈ out, FaceT e.2.1) :
    ValidL (toLol (ckill out)) := by
  intro q hq
  simp only [toLol, ckill, List.map_map, List.mem_map, List.mem_filter, Function.comp_apply] at hq
  obtain ⟨e, ⟨he, h0⟩, rfl⟩ := hq
  exact ((h e he).faceR (by simpa using h0)).flip

theorem region_word {ω : Word 6} (hω : ∀ p ∈ ω, p.1 ≠ 4) {out : List (FreeGroup (Fin 6) × Word 6 × ℕ)}
    (h : ∀ e ∈ out, FaceT e.2.1) (hmk : FreeGroup.mk ω = cval out) :
    FreeGroup.mk ω = FreeGroup.mk (lolWord finv (toLol (ckill out))) := by
  rw [mk_lolWord_toLol, ← lift_cval_kill out h, ← hmk, lift_mk_eq_evalW, evalW_κv_cfree ω hω]

/-! ### Counting -/

theorem sum_nodup_le (f : ℕ → ℕ) (n : ℕ) (I : List ℕ) (hI : I.Nodup) (hlt : ∀ i ∈ I, i < n) :
    (I.map f).sum ≤ ((List.range n).map f).sum := by
  obtain ⟨l, hp, hs⟩ := List.subperm_of_subset hI (fun i hi => List.mem_range.2 (hlt i hi))
  rw [← (hp.map f).sum_eq]
  exact (hs.map f).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem countP_eq_sum_range {α : Type*} (P : α → Bool) (d : α) (l : List α) :
    l.countP P = ((List.range l.length).map fun i => if P (l.getD i d) then 1 else 0).sum := by
  have e : ((List.range l.length).map fun i => if P (l.getD i d) then 1 else 0) =
      l.map fun x => if P x then 1 else 0 := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [e]
  clear e
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
    split_ifs <;> simp [add_comm]

theorem sum_filter_le {α : Type*} (p : α → Bool) (f : α → ℕ) (l : List α) :
    ((l.filter p).map f).sum ≤ (l.map f).sum :=
  ((List.filter_sublist).map f).sum_le_sum (fun _ _ => Nat.zero_le _)

end SmallCancel.Band
