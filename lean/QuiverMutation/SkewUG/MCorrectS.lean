import QuiverMutation.SkewUG.MAlgS

/-!
# The symmetrizable fueled affine macro is sound (SKEWAFF2)

Template: `Affine/CorrectF.lean`. **`affMacroFS_reach`**: the macro returns a state reached by a legal play
(`ReachS`) inside `P`, on a frame (`FrameS`) whose span on `P` is positive semidefinite (`PsdSpanP`).

* components (`compOfS`) are connected; with the check `nullOK`, the component matrix has affine data
  (`affData_comp`);
* random access returns the extended action of a sort of `Qfam t` (`raWS_isAct`), pushed functionals are plays
  (`pushW_eq`); the bisection keeps an unflagged left end (`bisectS_inv`); the block is legal (`blockBS_sound`).
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} {G : Mat n} {φ : Fin n → ℝ} {S : Finset (Fin n)} {y : Fin n}

/-- The span of `P` is positive semidefinite. -/
def PsdSpanP (G : Mat n) (Γ : Fin n → Vec n) (P : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → ℤ, (∀ i, i ∉ P → x i = 0) → 0 ≤ bil G (∑ i, x i • Γ i) (∑ i, x i • Γ i)

/-! ### Components -/

section Comp

variable (G)

/-- One closure step. -/
def clStep (Γ : Fin n → Vec n) (P C : Finset (Fin n)) : Finset (Fin n) :=
  C ∪ P.filter fun τ => ∃ σ ∈ C, bil G (Γ σ) (Γ τ) ≠ 0

/-- The closure set of `i`. -/
def clSet (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  (clStep G Γ P)^[n] (if i ∈ P then {i} else ∅)

lemma compOfS_eq (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) :
    compOfS G Γ P i = nodesOf (clSet G Γ P i) := rfl

variable {G}

lemma clStep_sub {Γ : Fin n → Vec n} {P C : Finset (Fin n)} (hC : C ⊆ P) : clStep G Γ P C ⊆ P :=
  Finset.union_subset hC (Finset.filter_subset _ _)

lemma iter_sub {Γ : Fin n → Vec n} {P : Finset (Fin n)} (i : Fin n) :
    ∀ k, (clStep G Γ P)^[k] (if i ∈ P then {i} else ∅) ⊆ P := by
  intro k
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id]
    split_ifs with h
    · exact Finset.singleton_subset_iff.2 h
    · exact Finset.empty_subset _
  | succ k ih => rw [Function.iterate_succ_apply']; exact clStep_sub ih

lemma clSet_sub (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : clSet G Γ P i ⊆ P := iter_sub i n

lemma iter_mono' {Γ : Fin n → Vec n} {P C : Finset (Fin n)} : ∀ a b, a ≤ b →
    (clStep G Γ P)^[a] C ⊆ (clStep G Γ P)^[b] C := by
  intro a b hab
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact Finset.Subset.refl _
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [Function.iterate_succ_apply']
      exact (ih (by omega)).trans Finset.subset_union_left
    · have : a = b + 1 := by omega
      subst this; exact Finset.Subset.refl _

/-- Adjacency inside a set. -/
def AdjB (G : Mat n) (Γ : Fin n → Vec n) (C : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ C ∧ b ∈ C ∧ bil G (Γ a) (Γ b) ≠ 0

lemma reach_clSet {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i : Fin n} :
    ∀ k ≤ n, ∀ τ ∈ (clStep G Γ P)^[k] (if i ∈ P then {i} else ∅),
      Relation.ReflTransGen (AdjB G Γ (clSet G Γ P i)) i τ := by
  intro k
  induction k with
  | zero =>
    intro _ τ hτ
    simp only [Function.iterate_zero, id] at hτ
    split_ifs at hτ
    · rw [Finset.mem_singleton.1 hτ]
    · simp at hτ
  | succ k ih =>
    intro hk τ hτ
    rw [Function.iterate_succ_apply'] at hτ
    rcases Finset.mem_union.1 hτ with h | h
    · exact ih (by omega) τ h
    · obtain ⟨-, σ, hσ, hne⟩ := Finset.mem_filter.1 h
      have hsub : (clStep G Γ P)^[k + 1] (if i ∈ P then {i} else ∅) ⊆ clSet G Γ P i := iter_mono' _ _ hk
      refine Relation.ReflTransGen.tail (ih (by omega) σ hσ) ⟨hsub ?_, hsub ?_, hne⟩
      · rw [Function.iterate_succ_apply']; exact Finset.subset_union_left hσ
      · rw [Function.iterate_succ_apply']; exact hτ

lemma mem_clSet_self {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i : Fin n} (hi : i ∈ P) : i ∈ clSet G Γ P i := by
  have : (if i ∈ P then {i} else ∅) ⊆ clSet G Γ P i := iter_mono' 0 n (Nat.zero_le _)
  apply this; rw [if_pos hi]; exact Finset.mem_singleton_self i

lemma adjB_symm {Γ : Fin n → Vec n} {C : Finset (Fin n)} (hsymm : ∀ x z : Vec n, bil G x z = bil G z x)
    {a b : Fin n} (h : AdjB G Γ C a b) : AdjB G Γ C b a := ⟨h.2.1, h.1, by rw [hsymm]; exact h.2.2⟩

lemma rtg_adjB_symm {Γ : Fin n → Vec n} {C : Finset (Fin n)} (hsymm : ∀ x z : Vec n, bil G x z = bil G z x)
    {a b : Fin n} (h : Relation.ReflTransGen (AdjB G Γ C) a b) : Relation.ReflTransGen (AdjB G Γ C) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hst ih => exact Relation.ReflTransGen.head (adjB_symm hsymm hst) ih

lemma mem_compOfS {Γ : Fin n → Vec n} {P : Finset (Fin n)} {i σ : Fin n} :
    σ ∈ compOfS G Γ P i ↔ σ ∈ clSet G Γ P i := by
  rw [compOfS_eq]; simp [nodesOf]

lemma compOfS_nodup (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) : (compOfS G Γ P i).Nodup :=
  (List.nodup_finRange n).filter _

lemma compOfS_sub (Γ : Fin n → Vec n) (P : Finset (Fin n)) (i : Fin n) (a : Fin (compOfS G Γ P i).length) :
    (compOfS G Γ P i).get a ∈ P :=
  clSet_sub Γ P i (mem_compOfS.1 (List.get_mem _ _))

/-- **Components are connected.** -/
lemma connS_compOfS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) {P : Finset (Fin n)} (hPS : P ⊆ S) (i : Fin n) :
    ConnS (compRS G Γ (compOfS G Γ P i)) := by
  set cs := compOfS G Γ P i
  intro a b
  have hreach : ∀ τ ∈ clSet G Γ P i, Relation.ReflTransGen (AdjB G Γ (clSet G Γ P i)) i τ :=
    fun τ hτ => reach_clSet n le_rfl τ hτ
  have ha := hreach _ (mem_compOfS.1 (List.get_mem cs a))
  have hb := hreach _ (mem_compOfS.1 (List.get_mem cs b))
  have hab := (rtg_adjB_symm hF.symm ha).trans hb
  -- lift to indices
  have key : ∀ τ, Relation.ReflTransGen (AdjB G Γ (clSet G Γ P i)) (cs.get a) τ → ∀ b', cs.get b' = τ →
      Relation.ReflTransGen (fun a b => compRS G Γ cs a b ≠ 0) a b' := by
    intro τ h
    induction h with
    | refl =>
      intro b' hb'
      rw [(List.Nodup.get_inj_iff (compOfS_nodup Γ P i)).1 hb'.symm]
    | @tail u v _ hst ih =>
      intro b' hb'
      obtain ⟨u', hu'⟩ := List.get_of_mem (mem_compOfS.2 hst.1)
      refine Relation.ReflTransGen.tail (ih u' hu') ?_
      show copG G (Γ (cs.get b')) (Γ (cs.get u')) ≠ 0
      intro h0
      have hcs : ∀ c, cs.get c ∈ S := fun c => hPS (compOfS_sub Γ P i c)
      have h1 := two_bil_eq G hF hcs u' b'
      unfold compRS at h1
      rw [h0, mul_zero] at h1
      rw [hb', hu'] at h1
      have : bil G (Γ v) (Γ u) = 0 := by linarith
      rw [hF.symm] at this
      exact hst.2.2 this
  exact key _ hab b rfl

end Comp

/-! ### Affine data of a component -/

lemma psdSpan_comp {Γ : Fin n → Vec n} {P : Finset (Fin n)} (hpsd : PsdSpanP G Γ P) {cs : List (Fin n)}
    (hcs : ∀ a, cs.get a ∈ P) (hnd : cs.Nodup) : PsdSpanS G Γ cs := by
  intro x
  set xe : Fin n → ℤ := fun j => ∑ a, if cs.get a = j then x a else 0 with hxe
  have hsum : ∑ a, x a • Γ (cs.get a) = ∑ j, xe j • Γ j := by
    simp only [hxe, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_ite_eq]; simp
  rw [hsum]
  refine hpsd xe fun j hj => Finset.sum_eq_zero fun a _ => if_neg fun (e : cs.get a = j) => hj (e ▸ hcs a)

/-- **Affine data** of a connected component on which `nullOK` holds. -/
lemma affData_comp {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) {cs : List (Fin n)} (hcs : ∀ a, cs.get a ∈ S)
    (hnd : cs.Nodup) (hpsd : PsdSpanS G Γ cs) (hconn : ConnS (compRS G Γ cs))
    (hok : nullOK (compRS G Γ cs) (nullV (compRS G Γ cs)) = true) :
    AffDataS (compRS G Γ cs) (symC G Γ cs) (nullV (compRS G Γ cs)) := by
  simp only [nullOK, decide_eq_true_eq] at hok
  exact AffDataS.of_connected (sgcm_compRS G hF hcs hnd) (psd_compRS G hF hcs hpsd) hconn hok.1 hok.2.1


/-! ### Pure pieces -/

section PureSound

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ : Fin m → ℤ}

lemma tailW_sound (R : Matrix (Fin m) (Fin m) ℤ) {L : ℚ} (hL : 0 < L) :
    ∀ (f : ℕ) (p β : Fin m → ℤ) (w : List (Fin m)), tailW R f p β = some w →
      Sorted R.transpose (lx L p β) w := by
  intro f
  induction f with
  | zero =>
    intro p β w h
    simp only [tailW] at h
    split_ifs at h with hall
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨trivial, fun j => ?_⟩
    by_contra hj; push Not at hj
    have := (lexPos_iff hL _ _).2 hj
    rw [hall j] at this; exact absurd this (by simp)
  | succ f ih =>
    intro p β w h
    simp only [tailW] at h
    split at h
    · rename_i hnone
      simp only [Option.some.injEq] at h
      subst h
      refine ⟨trivial, fun j => ?_⟩
      by_contra hj; push Not at hj
      have := List.find?_eq_none.1 hnone j (List.mem_finRange j)
      exact this ((lexPos_iff hL _ _).2 hj)
    · rename_i j hj
      obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.1 h
      have hj' : lexPos (p j) (β j) = true := by simpa using List.find?_some hj
      have hs := ih _ _ _ hw'
      rw [← fireG_lx] at hs
      exact ⟨⟨(lexPos_iff hL _ _).1 hj', hs.1⟩, by simpa only [playG_cons] using hs.2⟩

lemma pushW_eq (hA : AffDataS R e δ) {W : Fin (m - 1) → List (Fin m)} {kk : Fin (m - 1) → ℤ}
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ) (X : CW m) (q : Fin m → ℤ) :
    pushW R W X q = some (regG R.transpose q (X.word W), playG R.transpose q (X.word W)) := by
  unfold pushW CW.word
  rw [prefixTot_eq hA W kk hW X.s q q]
  simp only [Option.map_some, regG_append, playG_append]

lemma raWS_isAct (hA : AffDataS R e δ) {W : Fin (m - 1) → List (Fin m)} {kk : Fin (m - 1) → ℤ}
    (hW : ∀ a z, rrW R (W a) z = z - (kk a * pairC R z (emb a)) • δ) {cvS : Fin (m - 1) → ℚ}
    {b p : Fin m → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {fuel : ℕ} {t : ℚ} {X : CW m}
    (h : raWS R W kk cvS b p δ fuel t = some X) :
    IsAct R.transpose (Qfam p b δ t) (mats R.transpose (X.word W)) := by
  unfold raWS at h
  rw [prefixTot_eq hA W kk hW] at h
  simp only [Option.bind_some] at h
  obtain ⟨wt, hwt, rfl⟩ := Option.map_eq_some_iff.1 h
  have hL : (0 : ℚ) < (famL b δ t : ℚ) := by exact_mod_cast famL_pos hbd t
  have hs := tailW_sound R hL _ _ _ _ hwt
  have hQ : lx (famL b δ t : ℚ) (famP p b δ t) (fun j => -b j) = Qfam p b δ t := lx_fam hbd t
  rw [← playG_lx, hQ] at hs
  obtain ⟨w1, hw1, hm⟩ := isAct_wordS hA (Qfam_level hbd t) (Qfam_regularS hA.sgcm hb t) _ ⟨wt, hs, rfl⟩
  exact ⟨w1, hw1, by rw [hm, CW.word, mats_append]⟩

lemma CW.word_one (W : Fin (m - 1) → List (Fin m)) : (CW.one : CW m).word W = [] := by
  simp only [CW.word, CW.one, List.append_nil, prefixW]
  simp [spowW, repW]

end PureSound

/-- The bisection keeps any invariant preserved by its two moves. -/
lemma bisectS_inv {α : Type} (ra : ℚ → Option α) (rc : ℕ) (fl : α → Costed Bool) (Inv : ℚ → α → ℚ → Prop)
    (hF : ∀ tL XL tR Xm, Inv tL XL tR → ra ((tL + tR) / 2) = some Xm → (fl Xm).val = true →
      Inv tL XL ((tL + tR) / 2))
    (hU : ∀ tL XL tR Xm, Inv tL XL tR → ra ((tL + tR) / 2) = some Xm → (fl Xm).val = false →
      Inv ((tL + tR) / 2) Xm tR) :
    ∀ k tL XL tR r, Inv tL XL tR → (bisectS ra rc fl k tL XL tR).val = some r → Inv r.1 r.2.1 r.2.2 := by
  intro k
  induction k with
  | zero => intro tL XL tR r hI h; simp only [bisectS, Costed.val_pure, Option.some.injEq] at h; subst h; exact hI
  | succ k ih =>
    intro tL XL tR r hI h
    simp only [bisectS, Costed.val_bind] at h
    rcases hra : ra ((tL + tR) / 2) with _ | Xm
    · rw [hra] at h; simp at h
    · rw [hra] at h
      simp only [Costed.val_bind] at h
      by_cases hf : (fl Xm).val = true
      · rw [if_pos hf] at h; exact ih _ _ _ _ (hF _ _ _ _ hI hra hf) h
      · rw [if_neg hf] at h
        exact ih _ _ _ _ (hU _ _ _ _ hI hra (by simpa using hf)) h

/-! ### The state layer -/

section StateSound

variable (O : Oracle φ)

lemma tposCS_false {Γ : Fin n → Vec n} (hT : ¬ TPosS G φ S y Γ) : (tposCS G O S y Γ).val = false := by
  rcases h : (tposCS G O.toRawO S y Γ).val with _ | _
  · rfl
  · exact absurd ((val_tposCS O S y Γ).1 h) hT

lemma selCS_some {P : Finset (Fin n)} {Γ : Fin n → Vec n} {σ : Fin n} (h : selCS G y P Γ = some σ) :
    σ ∈ P ∧ 0 < posS G Γ y σ := by
  have := List.find?_some h
  simpa using this

lemma selCS_none {P : Finset (Fin n)} {Γ : Fin n → Vec n} (h : selCS G y P Γ = none) :
    ∀ σ ∈ P, posS G Γ y σ ≤ 0 := by
  intro σ hσ
  have := List.find?_eq_none.1 h σ (List.mem_finRange σ)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hσ

lemma simPBS_reach {P : Finset (Fin n)} :
    ∀ (f b : ℕ) (Γ : Fin n → Vec n), ReachS G φ S y P Γ (simPBS G O S y P f b Γ).val.1 := by
  intro f
  induction f with
  | zero => intro b Γ; exact .refl _
  | succ f ih =>
    intro b Γ
    by_cases hT : TPosS G φ S y Γ
    · have ht : (tposCS G O S y Γ).val = true := (val_tposCS O S y Γ).2 hT
      have hv : (simPBS G O S y P (f + 1) b Γ).val = (Γ, true, b) := by
        simp [simPBS, Costed.val_bind, ht]
      rw [hv]; exact .refl _
    · have ht := tposCS_false O hT
      rcases hs : selCS G y P Γ with _ | σ
      · have hv : (simPBS G O S y P (f + 1) b Γ).val = (Γ, true, b) := by
          simp [simPBS, Costed.val_bind, ht, hs]
        rw [hv]; exact .refl _
      · obtain ⟨hσ, hp⟩ := selCS_some hs
        by_cases hb : (posS G Γ y σ).toNat ≤ b
        · have hv : (simPBS G O S y P (f + 1) b Γ).val =
              (simPBS G O S y P f (b - (posS G Γ y σ).toNat) (fireAtS G Γ y σ)).val := by
            simp [simPBS, Costed.val_bind, ht, hs, hb]
          rw [hv]
          exact .step σ hT hσ hp (ih _ _)
        · have hv : (simPBS G O S y P (f + 1) b Γ).val = (Γ, false, b) := by
            simp [simPBS, Costed.val_bind, ht, hs, hb]
          rw [hv]; exact .refl _

lemma flagXS_false {bud : ℕ} {Γ : Fin n → Vec n} {cs : List (Fin n)} {T : Fin cs.length → ℤ}
    (h : (flagXS G O S y bud Γ cs T).val = false) :
    firedSumS T ≤ bud ∧ ¬ FlagS G φ S y (stateOfS Γ y cs T) := by
  unfold flagXS at h
  simp only [Costed.val_bind] at h
  split_ifs at h with hb
  exact ⟨hb, fun hf => by rw [(val_flagCS O S y _).2 hf] at h; simp at h⟩

/-- **The block is legal.** -/
lemma blockBS_sound {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → Fin n) {P' : Finset (Fin n)}
    (hcP : ∀ a, c a ∈ P') :
    ∀ (f : ℕ) (ph βh : Fin m → ℤ) (Γc : Fin n → Vec n) (rem used : ℕ) (r : (Fin n → Vec n) × ℕ),
      ¬ FlagS G φ S y Γc → (blockBS G O S y M c ph βh Γc rem used f).val = some r →
        ReachS G φ S y P' Γc r.1 := by
  intro f
  induction f with
  | zero => intro _ _ _ _ _ _ _ h; simp [blockBS] at h
  | succ f ih =>
    intro ph βh Γc rem used r hfl h
    simp only [blockBS] at h
    split at h
    · simp at h
    · rename_i a _
      simp only [Costed.val_bind] at h
      have hT : ¬ TPosS G φ S y Γc := fun hT => hfl (Or.inl hT)
      by_cases hv : 0 < posS G Γc y (c a) ∧ (posS G Γc y (c a)).toNat ≤ rem
      · rw [if_pos hv] at h
        simp only [Costed.val_bind] at h
        by_cases hf : (flagCS G O S y (fireAtS G Γc y (c a))).val = true
        · rw [if_pos hf] at h
          simp only [Costed.val_pure, Option.some.injEq] at h
          subst h
          exact ReachS.single hT (hcP a) hv.1
        · rw [if_neg hf] at h
          exact .step _ hT (hcP a) hv.1 (ih _ _ _ _ _ _ (fun h' => hf ((val_flagCS O S y _).2 h')) h)
      · rw [if_neg hv] at h
        simp only [Costed.val_pure, Option.some.injEq] at h
        subst h
        exact .refl _

end StateSound


/-! ### The fast path and the macro -/

section MacroSound

variable (O : Oracle φ)

lemma stateOfS_zero (Γ : Fin n → Vec n) (cs : List (Fin n)) : stateOfS Γ y cs 0 = Γ := by
  funext τ
  by_cases hτ : τ = y
  · subst hτ; simp [stateOfS]
  · simp [stateOfS, Function.update_of_ne hτ]

lemma ReachS_off {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : ReachS G φ S y P Γ Γ') :
    ∀ τ, τ ≠ y → Γ' τ = Γ τ := by
  induction h with
  | refl => intros; rfl
  | step σ _ _ _ _ ih => intro τ hτ; rw [ih τ hτ, fireAtS_ne hτ]

lemma FrameS.reach {P : Finset (Fin n)} {Γ Γ' : Fin n → Vec n} (h : ReachS G φ S y P Γ Γ')
    (hF : FrameS G φ S y Γ) : FrameS G φ S y Γ' := by
  induction h with
  | refl => exact hF
  | step σ _ _ _ _ ih => exact ih (hF.fire σ)

lemma chooseBS_pos {m : ℕ} (p : Fin m → ℤ) (j : Fin m) : 0 < chooseBS p j := by
  unfold chooseBS; split_ifs <;> simp; split_ifs <;> norm_num

lemma chooseBS_le {m : ℕ} (p : Fin m → ℤ) (j : Fin m) : chooseBS p j ≤ 2 := by
  unfold chooseBS; split_ifs <;> simp; split_ifs <;> norm_num

lemma upperS_spec {m : ℕ} (X : ℕ) (p b δ : Fin m → ℤ) (i0 : Fin m) (hbd : 0 < bdel b δ) :
    0 ≤ upperS X p b δ i0 ∧ (0 ≤ lev p δ ∨ upperS X p b δ i0 * (-(lev p δ : ℚ)) ≤ 1) := by
  unfold upperS
  split_ifs with hl
  · have : (0 : ℚ) < -(lev p δ : ℚ) := by exact_mod_cast neg_pos.2 hl
    exact ⟨(one_div_pos.2 this).le, Or.inr (by rw [one_div, inv_mul_cancel₀ this.ne'])⟩
  · refine ⟨div_nonneg ?_ (abs_nonneg _), Or.inl (not_lt.1 hl)⟩
    have : (0 : ℤ) ≤ (2 ^ X + 1) * Kper m * bdel b δ + 3 := by positivity
    exact_mod_cast this

variable {cs : List (Fin n)} {Γ : Fin n → Vec n}

/-- A random-access state at a parameter in range is reached legally when it is not flagged. -/
lemma reach_of_isAct (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) {e δ : Fin cs.length → ℤ}
    (hA : AffDataS (compRS G Γ cs) e δ) {b : Fin cs.length → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ)
    {t : ℚ} (ht : 0 ≤ t) (htc : 0 ≤ lev (posVS G Γ y cs) δ ∨ t * (-(lev (posVS G Γ y cs) δ : ℚ)) ≤ 1)
    {wd : List (Fin cs.length)}
    (hact : IsAct (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ t) (mats (compRS G Γ cs).transpose wd))
    (hfl : ¬ FlagS G φ S y (stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wd))) :
    ReachS G φ S y cs.toFinset Γ (stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) wd)) := by
  obtain ⟨w1, hw1, hm⟩ := hact
  have hpp : PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) w1 :=
    posPlay_monoS hA.sgcm w1 (fun z hz hq => Qfam_actualS hA.sgcm hb hbd ht htc hz hq) hw1.1
  have hreg : regG (compRS G Γ cs).transpose (posVS G Γ y cs) wd =
      regG (compRS G Γ cs).transpose (posVS G Γ y cs) w1 := by
    rw [← actR_mats, ← actR_mats, hm]
  rw [hreg] at hfl ⊢
  rw [← runWS_eq_stateOfS G hF hcs] at hfl ⊢
  exact reach_runWS G hF hcs w1 hpp hfl

/-- **The core of the fast path is sound.** -/
lemma fastCore_sound (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) {e δ : Fin cs.length → ℤ}
    (hA : AffDataS (compRS G Γ cs) e δ) {W : Fin (cs.length - 1) → List (Fin cs.length)}
    {kk : Fin (cs.length - 1) → ℤ}
    (hW : ∀ a z, rrW (compRS G Γ cs) (W a) z = z - (kk a * pairC (compRS G Γ cs) z (emb a)) • δ)
    {b : Fin cs.length → ℤ} (hb : ∀ j, 0 < b j) (hbd : 0 < bdel b δ) {cvS : Fin (cs.length - 1) → ℚ}
    {fuel bud : ℕ} {U : ℚ} (hU0 : 0 ≤ U)
    (hUc : 0 ≤ lev (posVS G Γ y cs) δ ∨ U * (-(lev (posVS G Γ y cs) δ : ℚ)) ≤ 1)
    (hfl0 : ¬ FlagS G φ S y Γ) {r : (Fin n → Vec n) × ℕ}
    (h : (fastCore G O S y bud cs Γ W kk b (posVS G Γ y cs) δ cvS fuel U).val = some r) :
    ReachS G φ S y cs.toFinset Γ r.1 := by
  have hpush := pushW_eq hA hW
  have hcond : ∀ t, 0 ≤ t → t ≤ U →
      (0 ≤ lev (posVS G Γ y cs) δ ∨ t * (-(lev (posVS G Γ y cs) δ : ℚ)) ≤ 1) := by
    intro t ht htU
    rcases hUc with hc | hc
    · exact Or.inl hc
    · rcases le_or_gt 0 (lev (posVS G Γ y cs) δ) with hl | hl
      · exact Or.inl hl
      · right
        have : (0 : ℚ) < -(lev (posVS G Γ y cs) δ : ℚ) := by exact_mod_cast neg_pos.2 hl
        nlinarith
  unfold fastCore at h
  simp only [Costed.val_bind] at h
  rcases hra : raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ fuel U with _ | XU
  · rw [hra] at h; simp at h
  rw [hra] at h
  simp only [Costed.val_bind, hpush] at h
  by_cases hfU : (flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs)
      (XU.word W))).val = true
  · rw [hfU] at h
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Costed.val_bind] at h
    set Inv : ℚ → CW cs.length → ℚ → Prop := fun tL XL tR =>
      0 ≤ tL ∧ tL ≤ tR ∧ tR ≤ U ∧
        IsAct (compRS G Γ cs).transpose (Qfam (posVS G Γ y cs) b δ tL)
          (mats (compRS G Γ cs).transpose (XL.word W)) ∧
        ¬ FlagS G φ S y (stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (XL.word W)))
      with hInv
    have hI0 : Inv 0 CW.one U := by
      refine ⟨le_rfl, hU0, le_rfl, ?_, ?_⟩
      · rw [CW.word_one]
        exact ⟨[], ⟨trivial, fun j => Qfam_zero_nonpos hb hbd j⟩, rfl⟩
      · rw [CW.word_one]; simp only [regG]; rw [stateOfS_zero]; exact hfl0
    have hbis := bisectS_inv (raWS (compRS G Γ cs) W kk cvS b (posVS G Γ y cs) δ fuel) (rcS n)
      (fun Xc => flagXS G O S y bud Γ cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) (Xc.word W))) Inv
      (fun tL XL tR Xm hI _ _ => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI
        exact ⟨h1, by linarith, by linarith, h4, h5⟩)
      (fun tL XL tR Xm hI hX hf => by
        obtain ⟨h1, h2, h3, h4, h5⟩ := hI
        exact ⟨by linarith, by linarith, h3, raWS_isAct hA hW hb hbd hX, (flagXS_false O hf).2⟩)
    generalize hr : (bisectS _ _ _ _ _ _ _).val = rb at h
    rcases rb with _ | ⟨tL, XL, tR⟩
    · simp at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := hbis _ _ _ _ _ hI0 hr
    have hreach := reach_of_isAct hF hcs hA hb hbd h1 (hcond _ h1 (h2.trans h3)) h4 h5
    exact hreach.trans (blockBS_sound O _ cs.get (fun a => List.mem_toFinset.2 (List.get_mem _ _)) _ _ _ _ _ _ _
      h5 h)
  · simp only [Bool.not_eq_true] at hfU
    rw [hfU] at h
    simp only [Bool.not_false, if_true, Costed.val_pure] at h
    split_ifs at h with hend
    simp only [Option.some.injEq] at h
    subst h
    exact reach_of_isAct hF hcs hA hb hbd hU0 hUc (raWS_isAct hA hW hb hbd hra) (flagXS_false O hfU).2

lemma connS_congr {cs : List (Fin n)} {Γ Γ' : Fin n → Vec n} (h : ∀ a, Γ' (cs.get a) = Γ (cs.get a)) :
    compRS G Γ' cs = compRS G Γ cs := by
  funext a b; simp only [compRS, h]

/-- **The fast path is sound.** -/
lemma fastBS_sound {X bud : ℕ} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup)
    (hpsd : PsdSpanS G Γ cs) (hconn : ConnS (compRS G Γ cs)) {r : (Fin n → Vec n) × ℕ}
    (h : (fastBS G O S y X bud cs Γ).val = some r) : ReachS G φ S y cs.toFinset Γ r.1 := by
  unfold fastBS at h
  by_cases hm : 0 < cs.length
  swap
  · rw [dif_neg hm] at h; simp at h
  rw [dif_pos hm] at h
  simp only [Costed.val_bind] at h
  by_cases hf0 : (flagCS G O S y Γ).val = true
  · rw [if_pos hf0] at h; simp at h; subst h; exact .refl _
  rw [if_neg hf0] at h
  have hfl0 : ¬ FlagS G φ S y Γ := fun h' => hf0 ((val_flagCS O S y Γ).2 h')
  by_cases hnp : decide (∀ a, posS G Γ y (cs.get a) ≤ 0) = true
  · rw [if_pos hnp] at h; simp at h; subst h; exact .refl _
  rw [if_neg hnp] at h
  by_cases hok : nullOK (compRS G Γ cs) (nullV (compRS G Γ cs)) = false
  · rw [if_pos hok] at h; simp at h
  rw [if_neg hok] at h
  have hok' : nullOK (compRS G Γ cs) (nullV (compRS G Γ cs)) = true := by simpa using hok
  have hA := affData_comp hF hcs hnd hpsd hconn hok'
  by_cases hsh : ∀ a : Fin (cs.length - 1), (shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).isSome
  swap
  · rw [dif_neg hsh] at h; simp at h
  rw [dif_pos hsh] at h
  have hbd := bdel_pos hA hm (chooseBS_pos (posVS G Γ y cs))
  obtain ⟨hU0, hUc⟩ := upperS_spec X (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs))
    (firstD (posVS G Γ y cs) (chooseBS (posVS G Γ y cs)) (nullV (compRS G Γ cs)) ⟨0, hm⟩) hbd
  refine fastCore_sound O hF hcs hA (fun a z => ?_) (chooseBS_pos _) hbd hU0 hUc hfl0 h
  have := shearOf_spec hA (show shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a) =
    some (((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).1,
      ((shearOf (compRS G Γ cs) (nullV (compRS G Γ cs)) (emb a)).get (hsh a)).2) by
    rw [Prod.mk.eta]; exact (Option.some_get _).symm)
  exact this.2.2 z

/-- One component is sound. -/
lemma compRunBS_reach {X bud : ℕ} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup)
    (hpsd : PsdSpanS G Γ cs) (hconn : ConnS (compRS G Γ cs)) :
    ReachS G φ S y cs.toFinset Γ (compRunBS G O S y X bud cs Γ).val.1 := by
  unfold compRunBS
  simp only [Costed.val_bind]
  have h1 := simPBS_reach (G := G) (S := S) (y := y) O (P := cs.toFinset) ((cs.length + 1) ^ 8 + 1) bud Γ
  split_ifs with hfin
  · exact h1
  · simp only [Costed.val_bind]
    set r1 := (simPBS G O S y cs.toFinset ((cs.length + 1) ^ 8 + 1) bud Γ).val
    have hoff := ReachS_off h1
    have hcy : ∀ a, cs.get a ≠ y := fun a h' => hF.yS (h' ▸ hcs a)
    have hag : ∀ a, r1.1 (cs.get a) = Γ (cs.get a) := fun a => hoff _ (hcy a)
    rcases ho : (fastBS G O S y X r1.2.2 cs r1.1).val with _ | ⟨Γ2, used⟩
    · exact h1
    · simp only [Costed.val_pure]
      have hF1 := FrameS.reach h1 hF
      have hpsd1 : PsdSpanS G r1.1 cs := by
        intro x; simp only [hag]; exact hpsd x
      have hconn1 : ConnS (compRS G r1.1 cs) := by rw [connS_congr hag]; exact hconn
      exact h1.trans (fastBS_sound O hF1 hcs hnd hpsd1 hconn1 ho)

lemma phase1BS_reach {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) :
    ∀ (l : List (Fin n)) (bud : ℕ) (Γ : Fin n → Vec n), FrameS G φ S y Γ → PsdSpanP G Γ P →
      ReachS G φ S y P Γ (phase1BS G O S y X P l bud Γ).val := by
  intro l
  induction l with
  | nil => intro bud Γ _ _; exact .refl _
  | cons i l ih =>
    intro bud Γ hF hpsd
    simp only [phase1BS, Costed.val_bind]
    have hcsP := compOfS_sub (G := G) Γ P i
    have hcs : ∀ a, (compOfS G Γ P i).get a ∈ S := fun a => hPS (hcsP a)
    have h1 := (compRunBS_reach O (X := X) (bud := bud) hF hcs (compOfS_nodup Γ P i)
      (psdSpan_comp hpsd hcsP (compOfS_nodup Γ P i)) (connS_compOfS hF hPS i)).mono (fun σ hσ => by
        obtain ⟨a, rfl⟩ := List.get_of_mem (List.mem_toFinset.1 hσ); exact hcsP a)
    have hyP : y ∉ P := fun h => hF.yS (hPS h)
    have hoff := ReachS_off h1
    have hpsd' : PsdSpanP G (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 P := by
      intro x hx
      have : ∑ j, x j • (compRunBS G O S y X bud (compOfS G Γ P i) Γ).val.1 j = ∑ j, x j • Γ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ P
        · rw [hoff j (fun h => hyP (h ▸ hj))]
        · rw [hx j hj, zero_smul, zero_smul]
      rw [this]; exact hpsd x hx
    exact h1.trans (ih _ _ (FrameS.reach h1 hF) hpsd')

/-- **The fueled symmetrizable affine macro returns a state reached by a legal play inside `P`.** -/
theorem affMacroFS_reach {X : ℕ} {P : Finset (Fin n)} (hPS : P ⊆ S) (hF : FrameS G φ S y Γ)
    (hpsd : PsdSpanP G Γ P) : ReachS G φ S y P Γ (affMacroFS G O S y X Γ P).val := by
  unfold affMacroFS
  split_ifs
  · exact .refl _
  · exact phase1BS_reach O hPS (nodesOf P) (2 ^ X) Γ hF hpsd

end MacroSound

end SkewUG

end QuiverMutation
