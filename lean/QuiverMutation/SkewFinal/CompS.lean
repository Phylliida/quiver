import QuiverMutation.SkewFinal.WildPsdS
import QuiverMutation.DecideP
import QuiverMutation.SkewP.Final
import QuiverMutation.SkewP.UnitAlgoSoundS
import QuiverMutation.SkewP.UnitAlgoCostS

/-!
# Components and the connected case, skew-symmetrizable (M5, piece 4)

Ports of `DecideComp`, `DecideTop` and `DecideConn` from `IsSkew B` to `IsSymz d B`. The only property of
skewness used there is the sign skew-symmetry `B i j > 0 ↔ B j i < 0` (zero diagonal, symmetric support), which
holds for `IsSymz d B` (`pos_iff_neg_symz`). The library's computable pieces (`Comp.closure`, `Comp.subM`,
`Comp.projL`, …) are reused unchanged; the symmetrizer of a block is `d ∘ emb C`.

* `decideConnCS d B`: `n = 0 ↦ true`; else the UNIT branch `SkewP.decideUnitCS B`, then the wild branch
  `decidePWS d B`. `decideConnCS_iff`: correct for connected `IsSymz d B` (an acyclic seed `Q₀` is either PSD for
  `symz` — `SkewP.decideUnitCS_true` — or wild — `isWild_of_not_psdS`, `spectralDataS_nonempty`,
  `decidePWS_complete`).
* `decideCompCS n d B`: the component of `0`, recursively the rest. `decideCompCS_iff`, `cost_decideCompCS_le`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewSel QuiverMutation.Comp

variable {n : ℕ}

/-! ### Sign skew-symmetry -/

section Sign

variable {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B)
include h

lemma diag_symz (i : Fin n) : B i i = 0 := by
  have h1 := h.2 i i
  have h2 := h.1 i
  have : d i * B i i = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · omega
  · exact h3

lemma pos_iff_neg_symz' (i j : Fin n) : 0 < B j i ↔ B i j < 0 := by
  have e := h.2 i j
  have hi := h.1 i
  have hj := h.1 j
  constructor
  · intro hp
    have : 0 < d j * B j i := mul_pos hj hp
    have : d i * B i j < 0 := by linarith
    by_contra hn; push Not at hn
    have : 0 ≤ d i * B i j := mul_nonneg hi.le hn
    linarith
  · intro hn
    have : d i * B i j < 0 := mul_neg_of_pos_of_neg hi hn
    have : 0 < d j * B j i := by linarith
    by_contra hp; push Not at hp
    have : d j * B j i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hj.le hp
    linarith

lemma zero_iff_symz (i j : Fin n) : B i j = 0 ↔ B j i = 0 := by
  have e := h.2 i j
  have hi := h.1 i
  have hj := h.1 j
  constructor
  · intro h0; rw [h0, mul_zero] at e
    have : d j * B j i = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hj.ne'
  · intro h0; rw [h0, mul_zero] at e
    have : d i * B i j = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hi.ne'

end Sign

/-! ### Heights -/

lemma isAcyclic_of_heightS' {d : Fin n → ℤ} {M : Mat n} (hM : IsSymz d M) (f : Fin n → ℕ)
    (hf : Function.Injective f) (h : ∀ i j, 0 < M i j → f i < f j) : IsAcyclic M := by
  refine ⟨Tuple.sort f, fun a b hab => ?_⟩
  have hmono := Tuple.monotone_sort f
  have hle : f (Tuple.sort f a) ≤ f (Tuple.sort f b) := hmono hab.le
  have hne : f (Tuple.sort f a) ≠ f (Tuple.sort f b) := fun he =>
    hab.ne ((Tuple.sort f).injective (hf he))
  simp only [relabel_apply]
  by_contra hneg; push Not at hneg
  have hpos : 0 < M (Tuple.sort f b) (Tuple.sort f a) := (pos_iff_neg_symz' hM _ _).2 hneg
  have := h _ _ hpos
  omega

lemma height_of_isAcyclicS {d : Fin n → ℤ} {M : Mat n} (hM : IsSymz d M) (h : IsAcyclic M) :
    ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i j, 0 < M i j → f i < f j := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨fun i => (σ.symm i).val, fun i j hij => σ.symm.injective (Fin.ext hij), fun i j hpos => ?_⟩
  simp only
  rcases lt_trichotomy (σ.symm i) (σ.symm j) with hlt | heq | hgt
  · exact hlt
  · exfalso; have := σ.symm.injective heq; subst this; rw [diag_symz hM i] at hpos; exact lt_irrefl 0 hpos
  · exfalso
    have := hσ _ _ hgt
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    have := (pos_iff_neg_symz' hM j i).1 hpos
    omega

/-! ### Splitting along a closed set -/

lemma subM_symz {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (C : Finset (Fin n)) :
    IsSymz (d ∘ emb C) (subM B C) := ⟨fun _ => hB.1 _, fun _ _ => hB.2 _ _⟩

lemma isAcyclic_subMS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (h : IsAcyclic B) (C : Finset (Fin n)) :
    IsAcyclic (subM B C) := by
  obtain ⟨f, hf, hfB⟩ := height_of_isAcyclicS hB h
  exact isAcyclic_of_heightS' (subM_symz hB C) (f ∘ emb C) (hf.comp (emb_injective C))
    fun a b hab => hfB _ _ hab

lemma mutationAcyclic_subMS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) {C : Finset (Fin n)} (h : Closed B C)
    (hma : MutationAcyclic B) : MutationAcyclic (subM B C) := by
  obtain ⟨ks, hks⟩ := hma
  exact ⟨Comp.projL C ks, by rw [← subM_mutateSeq h]; exact isAcyclic_subMS (hB.mutateSeq ks) hks C⟩

lemma isAcyclic_of_blocksS {d : Fin n → ℤ} {M : Mat n} (hM : IsSymz d M) {C : Finset (Fin n)} (h : Closed M C)
    (h1 : IsAcyclic (subM M C)) (h2 : IsAcyclic (subM M Cᶜ)) : IsAcyclic M := by
  classical
  obtain ⟨f1, hf1, hM1⟩ := height_of_isAcyclicS (subM_symz hM C) h1
  obtain ⟨f2, hf2, hM2⟩ := height_of_isAcyclicS (subM_symz hM Cᶜ) h2
  let g : Fin n → ℕ := fun x =>
    (idx C x).elim ((idx Cᶜ x).elim 0 fun b => 2 * f2 b + 1) fun a => 2 * f1 a
  have gC : ∀ a, g (emb C a) = 2 * f1 a := fun a => by simp only [g, idx_emb, Option.elim]
  have gD : ∀ b, g (emb Cᶜ b) = 2 * f2 b + 1 := fun b => by
    have hb : emb Cᶜ b ∉ C := Finset.mem_compl.1 (emb_mem Cᶜ b)
    simp only [g, idx_none hb, idx_emb, Option.elim]
  have hcase : ∀ x, (∃ a, emb C a = x) ∨ ∃ b, emb Cᶜ b = x := fun x => by
    by_cases hx : x ∈ C
    · exact Or.inl (exists_emb hx)
    · exact Or.inr (exists_emb (Finset.mem_compl.2 hx))
  refine isAcyclic_of_heightS' hM g (fun x y hxy => ?_) (fun x y hxy => ?_)
  · rcases hcase x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcase y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [gC, gC] at hxy; rw [hf1 (show f1 a = f1 b by omega)]
    · rw [gC, gD] at hxy; omega
    · rw [gD, gC] at hxy; omega
    · rw [gD, gD] at hxy; rw [hf2 (show f2 a = f2 b by omega)]
  · rcases hcase x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcase y with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [gC, gC]; have := hM1 a b hxy; omega
    · exact absurd hxy (by rw [h _ _ (by simp [emb_mem, Finset.mem_compl.1 (emb_mem Cᶜ b)])]; exact lt_irrefl 0)
    · exact absurd hxy (by rw [h _ _ (by simp [emb_mem, Finset.mem_compl.1 (emb_mem Cᶜ a)])]; exact lt_irrefl 0)
    · rw [gD, gD]; have := hM2 a b hxy; omega

/-- **Splitting along a closed set** (skew-symmetrizable). -/
theorem mutationAcyclic_iff_splitS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) {C : Finset (Fin n)}
    (h : Closed B C) :
    MutationAcyclic B ↔ MutationAcyclic (subM B C) ∧ MutationAcyclic (subM B Cᶜ) := by
  refine ⟨fun hma => ⟨mutationAcyclic_subMS hB h hma, mutationAcyclic_subMS hB (closed_compl h) hma⟩, ?_⟩
  rintro ⟨⟨ks1, h1⟩, ⟨ks2, h2⟩⟩
  set L := ks1.map (emb C) ++ ks2.map (emb Cᶜ)
  have hL1 : Comp.projL C L = ks1 := by
    simp only [L, Comp.projL, List.filterMap_append] at *
    rw [show List.filterMap (idx C) (ks1.map (emb C)) = Comp.projL C (ks1.map (emb C)) from rfl, projL_map_emb,
      show List.filterMap (idx C) (ks2.map (emb Cᶜ)) = Comp.projL C (ks2.map (emb Cᶜ)) from rfl,
      projL_map_out (fun x hx => Finset.mem_compl.1 hx), List.append_nil]
  have hL2 : Comp.projL Cᶜ L = ks2 := by
    simp only [L, Comp.projL, List.filterMap_append] at *
    rw [show List.filterMap (idx Cᶜ) (ks1.map (emb C)) = Comp.projL Cᶜ (ks1.map (emb C)) from rfl,
      projL_map_out (fun x hx => by simpa using hx),
      show List.filterMap (idx Cᶜ) (ks2.map (emb Cᶜ)) = Comp.projL Cᶜ (ks2.map (emb Cᶜ)) from rfl, projL_map_emb,
      List.nil_append]
  refine ⟨L, isAcyclic_of_blocksS (hB.mutateSeq L) (closed_mutateSeq h L) ?_ ?_⟩
  · rw [subM_mutateSeq h, hL1]; exact h1
  · rw [subM_mutateSeq (closed_compl h), hL2]; exact h2

/-! ### The component of a vertex -/

lemma closed_closureS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (r : Fin n) : Closed B (closure B r) := by
  intro x y hxy
  by_contra h
  by_cases hx : x ∈ closure B r
  · exact (hxy.1 hx) (closure_adj hx h)
  · have hy : y ∈ closure B r := by by_contra hy; exact hx (hxy.2 hy)
    exact hx (closure_adj hy (fun h0 => h ((zero_iff_symz hB y x).1 h0)))

lemma isConnected_subM_closureS {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (r : Fin n) :
    IsConnected (subM B (closure B r)) := by
  set C := closure B r
  obtain ⟨ar, har⟩ := exists_emb (mem_closure_self B r)
  have hsymm : Symmetric (Adj (subM B C)) := fun a b h => by
    show subM B C b a ≠ 0
    exact fun h0 => h ((zero_iff_symz (subM_symz hB C) b a).1 h0)
  have hreach : ∀ k, ∀ y ∈ (stepS B)^[k] {r}, ∀ b, emb C b = y →
      Relation.ReflTransGen (Adj (subM B C)) ar b := by
    intro k
    induction k with
    | zero =>
      intro y hy b hb
      simp only [Function.iterate_zero, id, Finset.mem_singleton] at hy
      rw [emb_injective C (hb.trans (hy.trans har.symm))]
    | succ k ih =>
      intro y hy b hb
      rw [Function.iterate_succ_apply'] at hy
      rcases Finset.mem_union.1 hy with hy | hy
      · exact ih y hy b hb
      · obtain ⟨-, x, hx, hxy⟩ := Finset.mem_filter.1 hy
        have hxC : x ∈ C := iter_subset_closure B r k hx
        obtain ⟨a, rfl⟩ := exists_emb hxC
        exact (ih _ hx a rfl).tail (by show subM B C a b ≠ 0; simp only [subM]; rw [hb]; exact hxy)
  intro a b
  have ha := hreach n _ (emb_mem C a) a rfl
  have hb := hreach n _ (emb_mem C b) b rfl
  exact (Relation.ReflTransGen.symmetric hsymm ha).trans hb

/-! ### The connected case -/

/-- The connected-case decider: the UNIT branch, then the wild branch. -/
def decideConnCS {n : ℕ} (d : Fin n → ℤ) (B : Mat n) : Costed Bool :=
  if n = 0 then pure true else
    SkewP.decideUnitCS B >>= fun a => if a then pure true else decidePWS d B

/-- **Correctness of the connected-case decider.** -/
theorem decideConnCS_iff {d : Fin n → ℤ} {B : Mat n} (hB : IsSymz d B) (hconn : IsConnected B) :
    (decideConnCS d B).val = true ↔ MutationAcyclic B := by
  unfold decideConnCS
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (SkewP.decideUnitCS B).val = true
    · exact SkewP.decideUnitCS_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWS_sound h
  · intro h
    obtain ⟨ks0, σ0, hup0⟩ := h
    set Q0 := relabel σ0 (mutateSeq ks0 B)
    have hmut : MutEquiv B Q0 := ⟨ks0, σ0.symm, (relabel_symm σ0 _).symm⟩
    obtain ⟨ks, π, hks⟩ := hmut.symm
    obtain ⟨ks', π', heq⟩ := hmut
    have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn heq
    have h0 : IsSymz (d ∘ π) Q0 := isSymz_of_mutateSeq hB hks
    by_cases hpsd : ∀ x : Vec n, 0 ≤ bil (symz (d ∘ π) Q0) x x
    · rw [if_pos (SkewP.decideUnitCS_true h0 hup0 hQconn hpsd (Nat.pos_of_ne_zero hn) hks), val_pure]
    · have hwild := isWild_of_not_psdS h0 hup0 hpsd
      obtain ⟨sd⟩ := SkewP.spectralDataS_nonempty h0 hQconn hwild
      have hw := decidePWS_complete hB hconn hup0 hQconn hwild sd hks
      by_cases ha : (SkewP.decideUnitCS B).val = true
      · rw [if_pos ha, val_pure]
      · rw [if_neg ha]; exact hw

/-- The cost of the connected-case decider. -/
theorem cost_decideConnCS_le (d : Fin n → ℤ) (B : Mat n) :
    (decideConnCS d B).cost ≤ (SkewP.decideUnitCS B).cost + (decidePWS d B).cost := by
  unfold decideConnCS
  split_ifs with hn
  · simp
  · rw [cost_bind]
    split_ifs <;> simp

/-! ### All components -/

/-- **The decision procedure**: the component of vertex `0` by the connected-case decider, the rest
recursively. -/
def decideCompCS : (n : ℕ) → (Fin n → ℤ) → Mat n → Costed Bool
  | 0, _, _ => pure true
  | n + 1, d, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnCS (d ∘ emb (closure B 0)) (subM B (closure B 0)) >>= fun a =>
    decideCompCS _ (d ∘ emb (closure B 0)ᶜ) (subM B (closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact length_compl_lt B

/-- **Correctness of the decision procedure.** -/
theorem decideCompCS_iff : ∀ (n : ℕ) (d : Fin n → ℤ) (B : Mat n), IsSymz d B →
    ((decideCompCS n d B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d B hB
  cases n with
  | zero =>
    rw [decideCompCS, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompCS]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnCS_iff (subM_symz hB _) (isConnected_subM_closureS hB 0),
      ih _ (length_compl_lt B) _ _ (subM_symz hB _), mutationAcyclic_iff_splitS hB (closed_closureS hB 0)]

lemma maxD_comp_le (d : Fin n → ℤ) (C : Finset (Fin n)) : maxD (d ∘ emb C) ≤ maxD d :=
  Finset.sup_le fun a _ => Finset.le_sup (f := fun i => (d i).toNat) (Finset.mem_univ (emb C a))

/-- **The cost of the decision procedure**, given a monotone bound `PD` for the connected case on
skew-symmetrizable inputs. -/
theorem cost_decideCompCS_le (PD : ℕ → ℕ → ℕ → ℕ)
    (hPD : ∀ {m : ℕ} (d : Fin m → ℤ) (B : Mat m), IsSymz d B →
      (decideConnCS d B).cost ≤ PD m (Nat.size (maxAbs B)) (Nat.size (maxD d)))
    (hmono : ∀ {m m' s s' t t' : ℕ}, m ≤ m' → s ≤ s' → t ≤ t' → PD m s t ≤ PD m' s' t') :
    ∀ (n : ℕ) (d : Fin n → ℤ) (B : Mat n), IsSymz d B → (decideCompCS n d B).cost ≤
      n * ((n + 1) ^ 4 + PD n (Nat.size (maxAbs B)) (Nat.size (maxD d))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro d B hB
  cases n with
  | zero => rw [decideCompCS, cost_pure]; exact Nat.zero_le _
  | succ n =>
    rw [decideCompCS]
    simp only [cost_bind, cost_tick, cost_pure, add_zero]
    have hsC := Nat.size_le_size (maxAbs_subM_le B (closure B 0))
    have hsD := Nat.size_le_size (maxAbs_subM_le B (closure B 0)ᶜ)
    have htC := Nat.size_le_size (maxD_comp_le d (closure B 0))
    have htD := Nat.size_le_size (maxD_comp_le d (closure B 0)ᶜ)
    have hmC : (vlist (closure B 0)).length ≤ n + 1 := by
      rw [length_vlist]; simpa using Finset.card_le_univ (closure B 0)
    have hmD := length_compl_lt B
    have hconn : (decideConnCS (d ∘ emb (closure B 0)) (subM B (closure B 0))).cost ≤
        PD (n + 1) (Nat.size (maxAbs B)) (Nat.size (maxD d)) :=
      (hPD _ _ (subM_symz hB _)).trans (hmono hmC hsC htC)
    have hrec : (decideCompCS _ (d ∘ emb (closure B 0)ᶜ) (subM B (closure B 0)ᶜ)).cost ≤
        n * ((n + 1 + 1) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) (Nat.size (maxD d))) := by
      refine (ih _ hmD _ _ (subM_symz hB _)).trans ?_
      have : (vlist (closure B 0)ᶜ).length ≤ n := by omega
      gcongr
      exact hmono (by omega) hsD htD
    have hK : (n + 1) * ((n + 1 + 1) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) (Nat.size (maxD d))) =
        (n + 2) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) (Nat.size (maxD d)) +
          n * ((n + 1 + 1) ^ 4 + PD (n + 1) (Nat.size (maxAbs B)) (Nat.size (maxD d))) := by
      ring
    rw [hK]
    omega

end QuiverMutation.SkewFinal
