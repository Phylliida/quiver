import QuiverMutation.PAIndep.InfForm
import QuiverMutation.PAIndep.Ord

/-!
# The normed infinitary calculus

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 6.

`Der r α k Γ` (`⊢^α_{r,k} Γ`): a Tait-style derivation of the finite disjunctive sequent `Γ` of closed
infinitary formulas, of height `α < ε₀`, with all cut formulas of rank `< r`, in which every ordinal
occurring at a node with parameter `k` has norm `≤ k`, every `∃`-witness is `≤ k`, the `n`-th premise of an
`ω`-rule has parameter `max k n`, and the `bump` rule raises the parameter to `stepParam k` at the cost of one
ordinal step. This is a Buchholz–Wainer style "norm-controlled" calculus as in the proof skeleton of
Mira-Cult/math (`pa-independent-beepers/lean/BeeperPA/CutElim/InfProof.lean`); code and proofs are ours.

Structural facts: `Der.mono` (weakening in all indices), `Der.elim_false`, inversions `Der.inv_and`,
`Der.inv_or`, `Der.inv_all`, and the identity derivations `Der.identity`.
-/

namespace PAIndep

open IF E0

/-- Normed infinitary derivations `⊢^α_{r,k} Γ`. -/
inductive Der (r : ℕ) : E0 → ℕ → List IF → Prop
  | ax {α : E0} {k : ℕ} {Γ : List IF} : lit true ∈ Γ → Der r α k Γ
  | and {α β₁ β₂ : E0} {k : ℕ} {Γ : List IF} {A B : IF} : and A B ∈ Γ →
      β₁ < α → N β₁ ≤ k → β₂ < α → N β₂ ≤ k →
      Der r β₁ k (A :: Γ) → Der r β₂ k (B :: Γ) → Der r α k Γ
  | or {α β : E0} {k : ℕ} {Γ : List IF} {A B : IF} : or A B ∈ Γ →
      β < α → N β ≤ k → Der r β k (A :: B :: Γ) → Der r α k Γ
  | all {α : E0} {β : ℕ → E0} {k : ℕ} {Γ : List IF} {f : ℕ → IF} : all f ∈ Γ →
      (∀ n, β n < α) → (∀ n, N (β n) ≤ max k n) →
      (∀ n, Der r (β n) (max k n) (f n :: Γ)) → Der r α k Γ
  | ex {α β : E0} {k m : ℕ} {Γ : List IF} {f : ℕ → IF} : ex f ∈ Γ → m ≤ k →
      β < α → N β ≤ k → Der r β k (f m :: Γ) → Der r α k Γ
  | cut {α β₁ β₂ : E0} {k r' : ℕ} {Γ : List IF} {A : IF} : r' < r → RankLe r' A →
      β₁ < α → N β₁ ≤ k → β₂ < α → N β₂ ≤ k →
      Der r β₁ k (A :: Γ) → Der r β₂ k (A.neg :: Γ) → Der r α k Γ
  | bump {α β : E0} {k : ℕ} {Γ : List IF} : 1 ≤ k → 0 < β →
      β < α → N β ≤ k → Der r β (stepParam k) Γ → Der r α k Γ

namespace Der

variable {r : ℕ}

/-- Context bookkeeping. -/
theorem sub_cons {X Y : IF} {Δ Γ : List IF} (h : Δ ⊆ Y :: Γ) : X :: Δ ⊆ Y :: X :: Γ := by
  intro a ha
  rcases List.mem_cons.1 ha with rfl | ha
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · rcases List.mem_cons.1 (h ha) with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')

theorem sub_cons2 {X₁ X₂ Y : IF} {Δ Γ : List IF} (h : Δ ⊆ Y :: Γ) : X₁ :: X₂ :: Δ ⊆ Y :: X₁ :: X₂ :: Γ :=
  fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.1 (sub_cons (X := X₂) h ha) with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')


/-- Weakening in all indices (contexts are compared as sets). -/
theorem mono {α : E0} {k : ℕ} {Γ : List IF} (h : Der r α k Γ) :
    ∀ {r' : ℕ} {α' : E0} {k' : ℕ} {Δ : List IF}, r ≤ r' → α ≤ α' → k ≤ k' → Γ ⊆ Δ → Der r' α' k' Δ := by
  induction h with
  | ax hm => exact fun _ _ _ hΓ => .ax (hΓ hm)
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro r' α' k' Δ hr hα hk hΓ
    exact .and (hΓ hm) (lt_of_lt_of_le h1 hα) (hn1.trans hk) (lt_of_lt_of_le h2 hα) (hn2.trans hk)
      (ih1 hr le_rfl hk (List.cons_subset_cons _ hΓ)) (ih2 hr le_rfl hk (List.cons_subset_cons _ hΓ))
  | or hm h1 hn1 _ ih =>
    intro r' α' k' Δ hr hα hk hΓ
    exact .or (hΓ hm) (lt_of_lt_of_le h1 hα) (hn1.trans hk)
      (ih hr le_rfl hk (List.cons_subset_cons _ (List.cons_subset_cons _ hΓ)))
  | all hm hb hn _ ih =>
    intro r' α' k' Δ hr hα hk hΓ
    have hk' : ∀ n, max _ n ≤ max k' n := fun n => max_le_max hk le_rfl
    exact .all (hΓ hm) (fun n => lt_of_lt_of_le (hb n) hα) (fun n => (hn n).trans (hk' n))
      (fun n => ih n hr le_rfl (hk' n) (List.cons_subset_cons _ hΓ))
  | ex hm hmk h1 hn1 _ ih =>
    intro r' α' k' Δ hr hα hk hΓ
    exact .ex (hΓ hm) (hmk.trans hk) (lt_of_lt_of_le h1 hα) (hn1.trans hk)
      (ih hr le_rfl hk (List.cons_subset_cons _ hΓ))
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro r' α' k' Δ hr hα hk hΓ
    exact .cut (lt_of_lt_of_le hr0 hr) hrk (lt_of_lt_of_le h1 hα) (hn1.trans hk)
      (lt_of_lt_of_le h2 hα) (hn2.trans hk)
      (ih1 hr le_rfl hk (List.cons_subset_cons _ hΓ)) (ih2 hr le_rfl hk (List.cons_subset_cons _ hΓ))
  | bump hk1 hb0 h1 hn1 _ ih =>
    intro r' α' k' Δ hr hα hk hΓ
    exact .bump (hk1.trans hk) hb0 (lt_of_lt_of_le h1 hα) (hn1.trans hk)
      (ih hr le_rfl (stepParam_mono hk) hΓ)

theorem weakenCtx {α : E0} {k : ℕ} {Γ Δ : List IF} (h : Der r α k Γ) (hΓ : Γ ⊆ Δ) : Der r α k Δ :=
  h.mono le_rfl le_rfl le_rfl hΓ

theorem weakenOrd {α α' : E0} {k : ℕ} {Γ : List IF} (h : Der r α k Γ) (hα : α ≤ α') : Der r α' k Γ :=
  h.mono le_rfl hα le_rfl (List.Subset.refl _)

theorem weakenParam {α : E0} {k k' : ℕ} {Γ : List IF} (h : Der r α k Γ) (hk : k ≤ k') : Der r α k' Γ :=
  h.mono le_rfl le_rfl hk (List.Subset.refl _)

/-- `lit false` can be dropped. -/
theorem elim_false {α : E0} {k : ℕ} {Δ : List IF} (h : Der r α k Δ) :
    ∀ {Γ : List IF}, Δ ⊆ lit false :: Γ → Der r α k Γ := by
  have key : ∀ {X : IF} {Γ : List IF}, X ∈ lit false :: Γ → X ≠ lit false → X ∈ Γ := by
    intro X Γ hX hne
    rcases List.mem_cons.1 hX with h | h
    · exact absurd h hne
    · exact h
  induction h with
  | ax hm => exact fun hΓ => .ax (key (hΓ hm) (by simp))
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro Γ hΓ
    exact .and (key (hΓ hm) (by simp)) h1 hn1 h2 hn2
      (ih1 (sub_cons hΓ))
      (ih2 (sub_cons hΓ))
  | or hm h1 hn1 _ ih =>
    intro Γ hΓ
    exact .or (key (hΓ hm) (by simp)) h1 hn1
      (ih (sub_cons2 hΓ))
  | all hm hb hn _ ih =>
    intro Γ hΓ
    exact .all (key (hΓ hm) (by simp)) hb hn
      (fun n => ih n (sub_cons hΓ))
  | ex hm hmk h1 hn1 _ ih =>
    intro Γ hΓ
    exact .ex (key (hΓ hm) (by simp)) hmk h1 hn1
      (ih (sub_cons hΓ))
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro Γ hΓ
    exact .cut hr0 hrk h1 hn1 h2 hn2
      (ih1 (sub_cons hΓ))
      (ih2 (sub_cons hΓ))
  | bump hk1 hb0 h1 hn1 _ ih => exact fun hΓ => .bump hk1 hb0 h1 hn1 (ih hΓ)

/-- Permutation/duplication bookkeeping for contexts. -/
macro "subs" : tactic => `(tactic| (intro a ha; simp only [List.mem_cons] at ha ⊢; tauto))

theorem mem_of_ne {X C : IF} {Γ : List IF} (h : X ∈ C :: Γ) (hne : X ≠ C) : X ∈ Γ :=
  (List.mem_cons.1 h).resolve_left hne

theorem mem1 {X A : IF} {Γ : List IF} (h : X ∈ Γ) : X ∈ A :: Γ := List.mem_cons_of_mem _ h
theorem mem2 {X A B : IF} {Γ : List IF} (h : X ∈ Γ) : X ∈ A :: B :: Γ :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

/-- Inversion of `∨`. -/
theorem inv_or {α : E0} {k : ℕ} {Δ : List IF} (h : Der r α k Δ) :
    ∀ {A B : IF} {Γ : List IF}, Δ ⊆ IF.or A B :: Γ → Der r α k (A :: B :: Γ) := by
  induction h with
  | ax hm => intro A B Γ hΓ; exact .ax (mem2 (mem_of_ne (hΓ hm) (by simp)))
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro A B Γ hΓ
    exact .and (mem2 (mem_of_ne (hΓ hm) (by simp))) h1 hn1 h2 hn2
      ((ih1 (sub_cons hΓ)).weakenCtx (by subs)) ((ih2 (sub_cons hΓ)).weakenCtx (by subs))
  | @or α β k Δ A' B' hm h1 hn1 _ ih =>
    intro A B Γ hΓ
    by_cases hc : IF.or A' B' = IF.or A B
    · obtain ⟨rfl, rfl⟩ := IF.or.inj hc
      exact ((ih (sub_cons2 hΓ)).weakenCtx (by subs)).weakenOrd h1.le
    · exact .or (mem2 (mem_of_ne (hΓ hm) hc)) h1 hn1 ((ih (sub_cons2 hΓ)).weakenCtx (by subs))
  | all hm hb hn _ ih =>
    intro A B Γ hΓ
    exact .all (mem2 (mem_of_ne (hΓ hm) (by simp))) hb hn
      (fun n => (ih n (sub_cons hΓ)).weakenCtx (by subs))
  | ex hm hmk h1 hn1 _ ih =>
    intro A B Γ hΓ
    exact .ex (mem2 (mem_of_ne (hΓ hm) (by simp))) hmk h1 hn1 ((ih (sub_cons hΓ)).weakenCtx (by subs))
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro A B Γ hΓ
    exact .cut hr0 hrk h1 hn1 h2 hn2 ((ih1 (sub_cons hΓ)).weakenCtx (by subs))
      ((ih2 (sub_cons hΓ)).weakenCtx (by subs))
  | bump hk1 hb0 h1 hn1 _ ih => exact fun hΓ => .bump hk1 hb0 h1 hn1 (ih hΓ)

/-- Inversion of `∧`. -/
theorem inv_and {α : E0} {k : ℕ} {Δ : List IF} (h : Der r α k Δ) :
    ∀ {A B : IF} {Γ : List IF}, Δ ⊆ IF.and A B :: Γ → Der r α k (A :: Γ) ∧ Der r α k (B :: Γ) := by
  induction h with
  | ax hm =>
    intro A B Γ hΓ
    have := mem_of_ne (hΓ hm) (by simp)
    exact ⟨.ax (mem1 this), .ax (mem1 this)⟩
  | @and α β₁ β₂ k Δ A' B' hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro A B Γ hΓ
    by_cases hc : IF.and A' B' = IF.and A B
    · obtain ⟨rfl, rfl⟩ := IF.and.inj hc
      exact ⟨((ih1 (sub_cons hΓ)).1.weakenCtx (by subs)).weakenOrd h1.le,
        ((ih2 (sub_cons hΓ)).2.weakenCtx (by subs)).weakenOrd h2.le⟩
    · have hm' := mem_of_ne (hΓ hm) hc
      exact ⟨.and (mem1 hm') h1 hn1 h2 hn2 ((ih1 (sub_cons hΓ)).1.weakenCtx (by subs))
          ((ih2 (sub_cons hΓ)).1.weakenCtx (by subs)),
        .and (mem1 hm') h1 hn1 h2 hn2 ((ih1 (sub_cons hΓ)).2.weakenCtx (by subs))
          ((ih2 (sub_cons hΓ)).2.weakenCtx (by subs))⟩
  | or hm h1 hn1 _ ih =>
    intro A B Γ hΓ
    have hm' := mem_of_ne (hΓ hm) (by simp)
    exact ⟨.or (mem1 hm') h1 hn1 ((ih (sub_cons2 hΓ)).1.weakenCtx (by subs)),
      .or (mem1 hm') h1 hn1 ((ih (sub_cons2 hΓ)).2.weakenCtx (by subs))⟩
  | all hm hb hn _ ih =>
    intro A B Γ hΓ
    have hm' := mem_of_ne (hΓ hm) (by simp)
    exact ⟨.all (mem1 hm') hb hn (fun n => (ih n (sub_cons hΓ)).1.weakenCtx (by subs)),
      .all (mem1 hm') hb hn (fun n => (ih n (sub_cons hΓ)).2.weakenCtx (by subs))⟩
  | ex hm hmk h1 hn1 _ ih =>
    intro A B Γ hΓ
    have hm' := mem_of_ne (hΓ hm) (by simp)
    exact ⟨.ex (mem1 hm') hmk h1 hn1 ((ih (sub_cons hΓ)).1.weakenCtx (by subs)),
      .ex (mem1 hm') hmk h1 hn1 ((ih (sub_cons hΓ)).2.weakenCtx (by subs))⟩
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro A B Γ hΓ
    exact ⟨.cut hr0 hrk h1 hn1 h2 hn2 ((ih1 (sub_cons hΓ)).1.weakenCtx (by subs))
        ((ih2 (sub_cons hΓ)).1.weakenCtx (by subs)),
      .cut hr0 hrk h1 hn1 h2 hn2 ((ih1 (sub_cons hΓ)).2.weakenCtx (by subs))
        ((ih2 (sub_cons hΓ)).2.weakenCtx (by subs))⟩
  | bump hk1 hb0 h1 hn1 _ ih =>
    intro A B Γ hΓ
    exact ⟨.bump hk1 hb0 h1 hn1 (ih hΓ).1, .bump hk1 hb0 h1 hn1 (ih hΓ).2⟩

/-- Inversion of `∀` (the parameter grows to `max k m`). -/
theorem inv_all {α : E0} {k : ℕ} {Δ : List IF} (h : Der r α k Δ) :
    ∀ {f : ℕ → IF} {Γ : List IF}, Δ ⊆ IF.all f :: Γ → ∀ m, Der r α (max k m) (f m :: Γ) := by
  induction h with
  | ax hm => intro f Γ hΓ m; exact .ax (mem1 (mem_of_ne (hΓ hm) (by simp)))
  | and hm h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro f Γ hΓ m
    exact .and (mem1 (mem_of_ne (hΓ hm) (by simp))) h1 (hn1.trans (le_max_left _ _)) h2
      (hn2.trans (le_max_left _ _))
      ((ih1 (sub_cons hΓ) m).weakenCtx (by subs)) ((ih2 (sub_cons hΓ) m).weakenCtx (by subs))
  | or hm h1 hn1 _ ih =>
    intro f Γ hΓ m
    exact .or (mem1 (mem_of_ne (hΓ hm) (by simp))) h1 (hn1.trans (le_max_left _ _))
      ((ih (sub_cons2 hΓ) m).weakenCtx (by subs))
  | @all α β k Δ g hm hb hn _ ih =>
    intro f Γ hΓ m
    by_cases hc : IF.all g = IF.all f
    · cases hc
      have := (ih m (sub_cons hΓ) m).weakenCtx (Δ := g m :: Γ) (by subs)
      rw [max_eq_left (le_max_right k m)] at this
      exact this.weakenOrd (hb m).le
    · have hmax : ∀ n, max (max k n) m = max (max k m) n := fun n => by omega
      exact .all (mem1 (mem_of_ne (hΓ hm) hc)) hb
        (fun n => (hn n).trans (by omega))
        (fun n => by
          have := (ih n (sub_cons hΓ) m).weakenCtx (Δ := g n :: f m :: Γ) (by subs)
          rwa [hmax n] at this)
  | ex hm hmk h1 hn1 _ ih =>
    intro f Γ hΓ m
    exact .ex (mem1 (mem_of_ne (hΓ hm) (by simp))) (hmk.trans (le_max_left _ _)) h1
      (hn1.trans (le_max_left _ _)) ((ih (sub_cons hΓ) m).weakenCtx (by subs))
  | cut hr0 hrk h1 hn1 h2 hn2 _ _ ih1 ih2 =>
    intro f Γ hΓ m
    exact .cut hr0 hrk h1 (hn1.trans (le_max_left _ _)) h2 (hn2.trans (le_max_left _ _))
      ((ih1 (sub_cons hΓ) m).weakenCtx (by subs)) ((ih2 (sub_cons hΓ) m).weakenCtx (by subs))
  | @bump α β k Δ hk1 hb0 h1 hn1 _ ih =>
    intro f Γ hΓ m
    refine .bump (hk1.trans (le_max_left _ _)) hb0 h1 (hn1.trans (le_max_left _ _)) ?_
    refine (ih hΓ m).weakenParam ?_
    exact max_le (stepParam_mono (le_max_left _ _)) ((le_max_right k m).trans (le_stepParam _))


/-- Height bookkeeping for finite heights. -/
theorem ofNat_lt_succ (n : ℕ) : ofNat n < ofNat (n + 1) := ofNat_lt_ofNat.2 (Nat.lt_succ_self n)

/-- **Identity**: if `A` and `¬A` (rank `≤ r`) occur in `Γ`, then `Γ` has a cut-free derivation of height
`2r`, for every parameter `k ≥ 2r`. -/
theorem identity : ∀ (r : ℕ) {A : IF}, RankLe r A → ∀ {k : ℕ} {Γ : List IF}, 2 * r ≤ k →
    A ∈ Γ → A.neg ∈ Γ → Der 0 (ofNat (2 * r)) k Γ
  | _, lit b, _, k, Γ, _, h1, h2 => by
      cases b
      · exact .ax h2
      · exact .ax h1
  | 0, IF.and _ _, h, _, _, _, _, _ => (not_rankLe_zero_and _ _ h).elim
  | 0, IF.or _ _, h, _, _, _, _, _ => (not_rankLe_zero_or _ _ h).elim
  | 0, IF.all _, h, _, _, _, _, _ => (not_rankLe_zero_all _ h).elim
  | 0, IF.ex _, h, _, _, _, _, _ => (not_rankLe_zero_ex _ h).elim
  | r + 1, IF.and B C, h, k, Γ, hk, h1, h2 => by
      have hB : RankLe r B := h.1
      have hC : RankLe r C := h.2
      refine .or h2 (ofNat_lt_succ (2 * r + 1)) (by simp; omega) ?_
      refine .and (mem2 h1) (ofNat_lt_succ (2 * r)) (by simp; omega) (ofNat_lt_succ (2 * r))
        (by simp; omega) ?_ ?_
      · exact identity r hB (by omega) List.mem_cons_self (mem1 List.mem_cons_self)
      · exact identity r hC (by omega) List.mem_cons_self (mem1 (mem1 List.mem_cons_self))
  | r + 1, IF.or B C, h, k, Γ, hk, h1, h2 => by
      have hB : RankLe r B.neg := RankLe.neg (show RankLe r B from h.1)
      have hC : RankLe r C.neg := RankLe.neg (show RankLe r C from h.2)
      refine .or h1 (ofNat_lt_succ (2 * r + 1)) (by simp; omega) ?_
      refine .and (mem2 h2) (ofNat_lt_succ (2 * r)) (by simp; omega) (ofNat_lt_succ (2 * r))
        (by simp; omega) ?_ ?_
      · exact identity r hB (by omega) List.mem_cons_self (by rw [neg_neg]; exact mem1 List.mem_cons_self)
      · exact identity r hC (by omega) List.mem_cons_self
          (by rw [neg_neg]; exact mem1 (mem1 List.mem_cons_self))
  | r + 1, IF.all f, h, k, Γ, hk, h1, h2 => by
      refine .all h1 (fun _ => ofNat_lt_succ (2 * r + 1)) (fun n => by simp; omega) fun n => ?_
      refine .ex (mem1 h2) (le_max_right k n) (ofNat_lt_succ (2 * r)) (by simp; omega) ?_
      exact identity r (show RankLe r (f n) from h n) (by omega) (mem1 List.mem_cons_self) List.mem_cons_self
  | r + 1, IF.ex f, h, k, Γ, hk, h1, h2 => by
      refine .all h2 (fun _ => ofNat_lt_succ (2 * r + 1)) (fun n => by simp; omega) fun n => ?_
      refine .ex (mem1 h1) (le_max_right k n) (ofNat_lt_succ (2 * r)) (by simp; omega) ?_
      exact identity r (RankLe.neg (show RankLe r (f n) from h n)) (by omega) (mem1 List.mem_cons_self)
        (by rw [neg_neg]; exact List.mem_cons_self)


end Der

end PAIndep
