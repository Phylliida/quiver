import QuiverMutation.KDescWeak.Orbit

/-!
# Weak-source decidability, part 3: shortest words are flat (Theorem 4, proposition level)

`docs/formalization-survey/weak/NOTE.md` §§5–6; prover log `improved-gadget-3.txt` §6 (Theorem 4).

* `IsWeakSource B v`: `B` even skew, `v > 0`, `B v = 0`, all budgets weak (`2 v_k ≤ S_k(B, v)`).
* `UnivNonDec B` (the log's "universally nondecreasing on its nonnegative kernel") and the weaker `PosNonDec B`
  (only positive kernel vectors).
* `shorten_of_not_nonDec`: a word that is not nondecreasing from a weak state shortens by two (Tang's bubble).
* **`flat_of_mutEquiv`** (Theorem 4, core): from a weak source to a `PosNonDec` target, some connecting word is
  flat; `mutEquiv_iff_flat`.
* `posNonDec_of_weakSource`: a weak source with nonzero adjugate (corank 1) is `PosNonDec`, so two weak sources
  of a corank-1 class are joined by a flat word (`flat_of_weakSources`, Corollary W).
* `weakSource_run_ge` (Lemma P): states reachable from a weak source dominate it.
-/

namespace KDescWeak

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-! ### Weak sources and the target conditions -/

/-- `(B, v)` is a **weak source**: `B` even skew, `v` a positive kernel vector, all budgets weak. -/
structure IsWeakSource (B : Mat n) (v : Vec n) : Prop where
  skew : IsSkew B
  even : AllEven B
  ker : B *ᵥ v = 0
  pos : ∀ i, 0 < v i
  weak : ∀ k, 2 * v k ≤ budget B v k

instance (B : Mat n) (v : Vec n) : Decidable (IsWeakSource B v) :=
  decidable_of_iff (IsSkew B ∧ AllEven B ∧ B *ᵥ v = 0 ∧ (∀ i, 0 < v i) ∧ ∀ k, 2 * v k ≤ budget B v k)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- **Universally nondecreasing on the nonnegative kernel** (prover log, §6): every nonnegative kernel vector
has weak budgets. -/
def UnivNonDec (B : Mat n) : Prop :=
  ∀ x : Vec n, B *ᵥ x = 0 → (∀ i, 0 ≤ x i) → ∀ k, 2 * x k ≤ budget B x k

/-- Every **positive** kernel vector has weak budgets (weaker than `UnivNonDec`). -/
def PosNonDec (B : Mat n) : Prop :=
  ∀ x : Vec n, B *ᵥ x = 0 → (∀ i, 0 < x i) → ∀ k, 2 * x k ≤ budget B x k

lemma UnivNonDec.posNonDec {B : Mat n} (h : UnivNonDec B) : PosNonDec B :=
  fun x hx hpos => h x hx fun i => (hpos i).le

lemma IsWeakSource.kst {B : Mat n} {v : Vec n} (h : IsWeakSource B v) : Kst v B := ⟨h.skew, h.even, h.ker⟩

lemma IsWeakSource.good {B : Mat n} {v : Vec n} (h : IsWeakSource B v) :
    Good allAct (⟨B, v⟩ : St (Fin n)) := h.kst.good

lemma IsWeakSource.nonneg {B : Mat n} {v : Vec n} (h : IsWeakSource B v) (i : Fin n) : 0 ≤ v i :=
  (h.pos i).le

lemma IsWeakSource.inc {B : Mat n} {v : Vec n} (h : IsWeakSource B v) (k : Fin n) :
    Inc (⟨B, v⟩ : St (Fin n)) k := h.weak k

/-- Weak sources as states. -/
lemma isWeakSource_iff (s : St (Fin n)) :
    IsWeakSource s.B s.v ↔ Good allAct s ∧ (∀ i, 0 < s.v i) ∧ ∀ k, Inc s k := by
  rw [good_allAct_iff]
  constructor
  · intro h; exact ⟨⟨h.skew, h.even, h.ker⟩, h.pos, h.weak⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

lemma IsWeakSource.relabel {B : Mat n} {v : Vec n} (h : IsWeakSource B v) (π : Equiv.Perm (Fin n)) :
    IsWeakSource (relabel π B) (v ∘ π) where
  skew := isSkew_relabel π h.skew
  even := allEven_relabel π h.even
  ker := by rw [mulVec_relabel, h.ker]; rfl
  pos := fun i => h.pos (π i)
  weak := fun k => by rw [budget_relabel]; exact h.weak (π k)

theorem isWeakSource_smul_iff {B : Mat n} {v : Vec n} {c : ℤ} (hc : 0 < c) :
    IsWeakSource B (c • v) ↔ IsWeakSource B v := by
  constructor
  · intro h
    refine ⟨h.skew, h.even, ?_, fun i => ?_, fun k => ?_⟩
    · have := h.ker
      rw [mulVec_smul] at this
      funext i
      have := congrFun this i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hc)
    · have := h.pos i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact pos_of_mul_pos_right this hc.le
    · have := h.weak k
      simp only [budget_smul, Pi.smul_apply, smul_eq_mul] at this
      nlinarith
  · intro h
    refine ⟨h.skew, h.even, ?_, fun i => ?_, fun k => ?_⟩
    · rw [mulVec_smul, h.ker, smul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_pos hc (h.pos i)
    · simp only [budget_smul, Pi.smul_apply, smul_eq_mul]
      have := h.weak k
      nlinarith

/-! ### Shortening and sums along nondecreasing paths -/

/-- **Shortening.** From a state with nonnegative vector and weak budgets, a word that is not a
nondecreasing path can be replaced by one two letters shorter with the same end state. -/
theorem shorten_of_not_nonDec {s : St (Fin n)} (hs : Good allAct s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, Inc s k) (ks : List (Fin n)) (h : ¬ NonDecPath allAct ks s) :
    ∃ ks', ks'.length + 2 = ks.length ∧ s.run ks' = s.run ks := by
  rcases nonDec_or_split ks s (allAct_mem ks) with h' | ⟨pre, k, post, heq, hp, hd⟩
  · exact absurd h' h
  · obtain ⟨pre', hlen, -, hrun⟩ := bubble hs hnn (fun k _ => hb k) pre k hp trivial hd
    refine ⟨pre' ++ post, ?_, ?_⟩
    · rw [heq]; simp; omega
    · rw [heq, St.run_append, hrun, ← St.run_append]; simp

/-- The coordinate sum does not decrease along a nondecreasing path. -/
theorem nonDecPath_sum_le {act : Fin n → Prop} :
    ∀ {ks : List (Fin n)} {s : St (Fin n)}, NonDecPath act ks s → ∑ i, s.v i ≤ ∑ i, (s.run ks).v i
  | [], _, _ => le_rfl
  | k :: ks, s, ⟨_, hinc, hp⟩ => by
    have := nonDecPath_sum_le hp
    have hm := sum_mut s k
    unfold Inc at hinc
    rw [St.run_cons]
    linarith

/-- A nondecreasing path whose end has coordinate sum at most the start is flat. -/
theorem nonDecPath_flatPath {act : Fin n → Prop} :
    ∀ {ks : List (Fin n)} {s : St (Fin n)}, NonDecPath act ks s → ∑ i, (s.run ks).v i ≤ ∑ i, s.v i →
      FlatPath s.v ks s.B
  | [], _, _, _ => trivial
  | k :: ks, s, ⟨_, hinc, hp⟩, hsum => by
    have h1 := nonDecPath_sum_le hp
    have hm := sum_mut s k
    unfold Inc at hinc
    rw [St.run_cons] at hsum
    have hflat : FlatAt s.v s.B k := by unfold FlatAt; linarith
    have hmut : s.mut k = ⟨mutate k s.B, s.v⟩ := by
      have := St.mut_of_flat (v := s.v) (A := s.B) hflat
      exact this
    refine ⟨hflat, ?_⟩
    have ih := nonDecPath_flatPath hp (by rw [hmut] at hsum ⊢; simpa using hsum)
    rw [hmut] at ih
    exact ih

/-! ### Theorem 4 -/

/-- Positive kernel vectors of a relabelled `PosNonDec` matrix have weak budgets. -/
lemma PosNonDec.relabel {T : Mat n} (hT : PosNonDec T) (π : Equiv.Perm (Fin n)) : PosNonDec (relabel π T) := by
  intro u hu hpos k
  have hx : T *ᵥ (u ∘ π.symm) = 0 := by
    have e := mulVec_relabel π T (u ∘ π.symm)
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, hu] at e
    funext i
    have := congrFun e (π.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] at this
    exact this.symm
  have h1 := hT (u ∘ π.symm) hx (fun i => hpos (π.symm i)) (π k)
  have e2 := budget_relabel π T (u ∘ π.symm) k
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at e2
  rw [e2]
  simpa using h1

/-- **Theorem 4 (core).** If `(B, v)` is a weak source and `T` is `PosNonDec`, then any mutation equivalence
`B ∼ T` is realized by a **flat** word (for the vector `v`); in particular `v` is a kernel vector of the
relabelled target. Prover log `improved-gadget-3.txt`, §6, Theorem 4 ("a shortest word is flat"). -/
theorem flat_of_mutEquiv {B T : Mat n} {v : Vec n} (hB : IsWeakSource B v) (hT : PosNonDec T)
    (h : MutEquiv B T) :
    ∃ (w : List (Fin n)) (π : Equiv.Perm (Fin n)), FlatPath v w B ∧ mutateSeq w B = relabel π T := by
  classical
  have hex : ∃ m, ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), ks.length = m ∧
      mutateSeq ks B = relabel π T := by
    obtain ⟨ks, π, hks⟩ := h; exact ⟨_, ks, π, rfl, hks⟩
  obtain ⟨ks, π, hlen, hks⟩ := Nat.find_spec hex
  have hmin : ∀ (ks' : List (Fin n)) (π' : Equiv.Perm (Fin n)), ks'.length < ks.length →
      mutateSeq ks' B ≠ relabel π' T := by
    intro ks' π' hlt he
    exact Nat.find_min hex (hlen ▸ hlt) ⟨ks', π', rfl, he⟩
  set s₀ : St (Fin n) := ⟨B, v⟩ with hs₀
  have hg₀ : Good allAct s₀ := hB.good
  -- (1) the word is nondecreasing from `s₀`
  have hnd : NonDecPath allAct ks s₀ := by
    by_contra hc
    obtain ⟨ks', hl', hr'⟩ := shorten_of_not_nonDec hg₀ hB.nonneg hB.inc ks hc
    apply hmin ks' π (by omega)
    have := congrArg St.B hr'
    rw [run_B_eq_mutateSeq, run_B_eq_mutateSeq] at this
    rw [this]; exact hks
  -- (2) the end state is weak
  set s₁ := s₀.run ks with hs₁
  have hg₁ : Good allAct s₁ := hg₀.run (allAct_mem ks)
  have hs₁B : s₁.B = relabel π T := by rw [hs₁, run_B_eq_mutateSeq]; exact hks
  have hs₁pos : ∀ i, 0 < s₁.v i := fun i => lt_of_lt_of_le (hB.pos i) (hnd.v_le_run i)
  have hs₁ker : relabel π T *ᵥ s₁.v = 0 := by
    rw [← hs₁B]; exact ((good_allAct_iff _).1 hg₁).2.2
  have hs₁inc : ∀ k, Inc s₁ k := by
    intro k
    unfold Inc; rw [hs₁B]
    exact hT.relabel π s₁.v hs₁ker hs₁pos k
  -- (3) the reversed word is nondecreasing from `s₁`
  have hback : s₁.run ks.reverse = s₀ := St.run_reverse hg₀ (allAct_mem ks)
  have hnd' : NonDecPath allAct ks.reverse s₁ := by
    by_contra hc
    obtain ⟨ks'', hl'', hr''⟩ := shorten_of_not_nonDec hg₁ (fun i => (hs₁pos i).le) hs₁inc _ hc
    rw [hback] at hr''
    have e : s₀.run ks''.reverse = s₁ := by
      rw [← hr'']; exact St.run_reverse hg₁ (allAct_mem ks'')
    apply hmin ks''.reverse π (by simp at hl''; simp; omega)
    have := congrArg St.B e
    rw [run_B_eq_mutateSeq] at this
    rw [this]; exact hs₁B
  -- (4) sums: both directions nondecreasing, so every step is flat
  have hsum : ∑ i, s₁.v i ≤ ∑ i, s₀.v i := by
    have := nonDecPath_sum_le hnd'; rw [hback] at this; exact this
  have hflat := nonDecPath_flatPath hnd hsum
  exact ⟨ks, π, hflat, hks⟩

/-- **Theorem 4 (proposition level).** For a weak source `(B, v)` and a `PosNonDec` target `T`:
`B ∼ T` iff some relabelling of `T` is reachable from `B` by flat steps. -/
theorem mutEquiv_iff_flat {B T : Mat n} {v : Vec n} (hB : IsWeakSource B v) (hT : PosNonDec T) :
    MutEquiv B T ↔ ∃ (w : List (Fin n)) (π : Equiv.Perm (Fin n)), FlatPath v w B ∧
      mutateSeq w B = relabel π T := by
  refine ⟨flat_of_mutEquiv hB hT, ?_⟩
  rintro ⟨w, π, -, h⟩
  exact ⟨w, π, h⟩

/-! ### Corollary W and Lemma P -/

/-- A weak source with nonzero adjugate (one-dimensional kernel) is `PosNonDec`: its positive kernel vectors are
positively proportional to the source vector. -/
theorem posNonDec_of_weakSource {T : Mat n} {u : Vec n} (hT : IsWeakSource T u) (hadj : adjugate T ≠ 0) :
    PosNonDec T := by
  intro x hx hpos k
  obtain ⟨a, b, ha, hb, hab⟩ := pos_ker_proportional hadj hx hT.ker hpos hT.pos
  have h1 : IsWeakSource T (b • u) := (isWeakSource_smul_iff hb).2 hT
  rw [← hab] at h1
  exact ((isWeakSource_smul_iff ha).1 h1).weak k

/-- **Corollary W.** Two mutation-equivalent weak sources, the target with one-dimensional kernel
(nonzero adjugate), are joined by a flat word. -/
theorem flat_of_weakSources {S T : Mat n} {v u : Vec n} (hS : IsWeakSource S v) (hT : IsWeakSource T u)
    (hadj : adjugate T ≠ 0) (h : MutEquiv S T) :
    ∃ (w : List (Fin n)) (π : Equiv.Perm (Fin n)), FlatPath v w S ∧ mutateSeq w S = relabel π T :=
  flat_of_mutEquiv hS (posNonDec_of_weakSource hT hadj) h

/-- **Lemma P.** Every state reachable from a weak source dominates it coordinatewise. -/
theorem weakSource_run_ge {B : Mat n} {v : Vec n} (hB : IsWeakSource B v) (ws : List (Fin n)) (i : Fin n) :
    v i ≤ ((⟨B, v⟩ : St (Fin n)).run ws).v i := by
  obtain ⟨ks, hks, hrun⟩ := normalize hB.good hB.nonneg (fun k _ => hB.inc k) ws (allAct_mem ws)
  rw [← hrun]; exact hks.v_le_run i

theorem weakSource_run_pos {B : Mat n} {v : Vec n} (hB : IsWeakSource B v) (ws : List (Fin n)) (i : Fin n) :
    0 < ((⟨B, v⟩ : St (Fin n)).run ws).v i :=
  lt_of_lt_of_le (hB.pos i) (weakSource_run_ge hB ws i)

/-! ### The strict-step bound of the log's bounded search -/

/-- The number of strict steps along a word. -/
def strictCount : List (Fin n) → St (Fin n) → ℕ
  | [], _ => 0
  | k :: ks, s => (if 2 * s.v k < budget s.B s.v k then 1 else 0) + strictCount ks (s.mut k)

/-- Along a nondecreasing path every strict step raises the coordinate sum by at least one. -/
theorem strictCount_le {act : Fin n → Prop} :
    ∀ {ks : List (Fin n)} {s : St (Fin n)}, NonDecPath act ks s →
      (strictCount ks s : ℤ) ≤ ∑ i, (s.run ks).v i - ∑ i, s.v i
  | [], _, _ => by simp [strictCount]
  | k :: ks, s, ⟨_, hinc, hp⟩ => by
    have ih := strictCount_le hp
    have hm := sum_mut s k
    unfold Inc at hinc
    rw [St.run_cons]
    simp only [strictCount]
    split_ifs with hk
    · push_cast; linarith
    · push_cast; linarith

/-- **Strict-step bound** (prover log, Theorem 3 proof): every word from a weak source has a nondecreasing
representative with the same end state and at most `Σ u − Σ v` strict steps (`u` the end vector); all other steps
are flat. -/
theorem exists_nonDec_strictCount_le {B : Mat n} {v : Vec n} (hB : IsWeakSource B v) (ws : List (Fin n)) :
    ∃ ks, NonDecPath allAct ks (⟨B, v⟩ : St (Fin n)) ∧ (⟨B, v⟩ : St (Fin n)).run ks = (⟨B, v⟩ : St (Fin n)).run ws ∧
      (strictCount ks ⟨B, v⟩ : ℤ) ≤ ∑ i, ((⟨B, v⟩ : St (Fin n)).run ws).v i - ∑ i, v i := by
  obtain ⟨ks, hks, hrun⟩ := normalize hB.good hB.nonneg (fun k _ => hB.inc k) ws (allAct_mem ws)
  refine ⟨ks, hks, hrun, ?_⟩
  have := strictCount_le hks
  rw [hrun] at this
  exact this

end KDescWeak
