import QuiverMutation.Tang.GMat

/-!
# Lemma 4.1: normalisation of mutation words (Track Q, milestone Q1)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §4, Lemma 4.1.
See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.2.

A state `St` is a matrix `B` with a column `v`; a step `St.mut k` mutates at `k` and transports `v`.
`Good act s` is the invariant (skew; even principal entries; `v = 0` off the active set; `B v = 0` on
active rows). `Inc s k` / `SInc s k` say that the step at `k` does not decrease / strictly increases `v k`.

* `crit_pair`: a strict decrease at `k` and a non-increase at `j` force `b_kj = 0`.
* `bubble`: a strict decrease right after a nondecreasing prefix cancels against an earlier letter.
* `normalize` (Lemma 4.1, non-strict) and `normalize_strict` (Lemma 4.1, strict, via the
  "no flat directions" invariant `NoFlat`).
* `NonDecPath.v_le`: coordinates are monotone along a nondecreasing path.
* `pull_last`: a strict decrease at the end of a strictly increasing path can be moved to the end of
  the word (used by Prop 5.1).
* `run_mulVec`: charge conservation along an active word.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### States, steps and runs -/

/-- A state: a matrix together with a column (Tang's transported kernel vector). -/
@[ext] structure St (ι : Type*) where
  /-- The full square matrix. -/
  B : Matrix ι ι ℤ
  /-- The transported column. -/
  v : ι → ℤ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One step: mutate at `k` and transport the column. -/
def St.mut (k : ι) (s : St ι) : St ι := ⟨gmutate k s.B, transport s.B s.v k⟩

/-- Run a word, letters from left to right. -/
def St.run (ks : List ι) (s : St ι) : St ι := ks.foldl (fun s k => s.mut k) s

/-- The invariant of Lemma 4.1 (blueprint §2.2), for the active set `act`. -/
structure Good (act : ι → Prop) (s : St ι) : Prop where
  skew : GIsSkew s.B
  even : ∀ i j, act i → act j → Even (s.B i j)
  frz : ∀ i, ¬ act i → s.v i = 0
  ker : ∀ i, act i → (s.B *ᵥ s.v) i = 0

/-- The step at `k` does not decrease `v k`. -/
def Inc (s : St ι) (k : ι) : Prop := 2 * s.v k ≤ budget s.B s.v k

/-- The step at `k` strictly increases `v k`. -/
def SInc (s : St ι) (k : ι) : Prop := 2 * s.v k < budget s.B s.v k

/-- Every step is active and nondecreasing. -/
def NonDecPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ Inc s k ∧ NonDecPath act ks (s.mut k)

/-- Every step is active and strictly increasing. -/
def StrictPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ SInc s k ∧ StrictPath act ks (s.mut k)

@[simp] lemma St.mut_B (k : ι) (s : St ι) : (s.mut k).B = gmutate k s.B := rfl
@[simp] lemma St.mut_v (k : ι) (s : St ι) : (s.mut k).v = transport s.B s.v k := rfl

@[simp] lemma St.run_nil (s : St ι) : s.run [] = s := rfl
@[simp] lemma St.run_cons (k : ι) (ks : List ι) (s : St ι) : s.run (k :: ks) = (s.mut k).run ks := rfl

lemma St.run_append (ks ls : List ι) (s : St ι) : s.run (ks ++ ls) = (s.run ks).run ls := by
  simp [St.run, List.foldl_append]

lemma St.run_concat (ks : List ι) (k : ι) (s : St ι) : s.run (ks ++ [k]) = (s.run ks).mut k := by
  rw [St.run_append]; rfl

lemma St.run_B (ks : List ι) (s : St ι) : (s.run ks).B = gmutateSeq ks s.B := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => simp [ih]

lemma NonDecPath.append_iff {act : ι → Prop} (l₁ l₂ : List ι) (s : St ι) :
    NonDecPath act (l₁ ++ l₂) s ↔ NonDecPath act l₁ s ∧ NonDecPath act l₂ (s.run l₁) := by
  induction l₁ generalizing s with
  | nil => simp [NonDecPath]
  | cons k l ih => simp [NonDecPath, ih, and_assoc]

lemma StrictPath.append_iff {act : ι → Prop} (l₁ l₂ : List ι) (s : St ι) :
    StrictPath act (l₁ ++ l₂) s ↔ StrictPath act l₁ s ∧ StrictPath act l₂ (s.run l₁) := by
  induction l₁ generalizing s with
  | nil => simp [StrictPath]
  | cons k l ih => simp [StrictPath, ih, and_assoc]

theorem StrictPath.append_left {act : ι → Prop} {s : St ι} {ks₁ ks₂ : List ι}
    (h : StrictPath act (ks₁ ++ ks₂) s) : StrictPath act ks₁ s :=
  ((StrictPath.append_iff ks₁ ks₂ s).1 h).1

lemma StrictPath.singleton_iff {act : ι → Prop} (k : ι) (s : St ι) :
    StrictPath act [k] s ↔ act k ∧ SInc s k := by
  simp [StrictPath]

lemma NonDecPath.singleton_iff {act : ι → Prop} (k : ι) (s : St ι) :
    NonDecPath act [k] s ↔ act k ∧ Inc s k := by
  simp [NonDecPath]

lemma StrictPath.nonDecPath {act : ι → Prop} :
    ∀ {ks : List ι} {s : St ι}, StrictPath act ks s → NonDecPath act ks s
  | [], _, _ => trivial
  | _ :: _, _, ⟨hk, hs, hp⟩ => ⟨hk, le_of_lt hs, hp.nonDecPath⟩

lemma NonDecPath.active {act : ι → Prop} :
    ∀ {ks : List ι} {s : St ι}, NonDecPath act ks s → ∀ k ∈ ks, act k
  | [], _, _ => by simp
  | _ :: _, _, ⟨hk, _, hp⟩ => by
    intro k hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact hk
    · exact hp.active k hmem

/-! ### One step -/

lemma St.mut_v_self (k : ι) (s : St ι) : (s.mut k).v k = budget s.B s.v k - s.v k := by simp

lemma St.mut_v_of_ne {k j : ι} (h : j ≠ k) (s : St ι) : (s.mut k).v j = s.v j := by
  simp [transport_apply_of_ne _ _ h]

omit [DecidableEq ι] in
lemma budget_nonneg {B : Matrix ι ι ℤ} {v : ι → ℤ} (hnn : ∀ i, 0 ≤ v i) (k : ι) : 0 ≤ budget B v k :=
  Finset.sum_nonneg fun j _ => mul_nonneg (pos_nonneg _) (hnn j)

lemma even_pos {x : ℤ} (h : Even x) : Even (pos x) := by
  rcases le_total 0 x with hx | hx
  · rw [pos_of_nonneg hx]; exact h
  · rw [pos_of_nonpos hx]; exact ⟨0, by simp⟩

lemma even_corr {x y : ℤ} (hx : Even x) : Even (corr x y) := by
  rw [corr_eq]
  exact (even_pos hx).mul_right y |>.add (hx.mul_right _)

theorem Good.mut {act : ι → Prop} {s : St ι} {k : ι} (hs : Good act s) (hk : act k) :
    Good act (s.mut k) where
  skew := hs.skew.gmutate k
  even := by
    intro i j hi hj
    simp only [St.mut_B, gmutate_apply]
    split_ifs
    · exact (hs.even i j hi hj).neg
    · exact (hs.even i j hi hj).add (even_corr (hs.even i k hi hk))
  frz := by
    intro i hi
    have hik : i ≠ k := fun h => hi (h ▸ hk)
    rw [St.mut_v_of_ne hik, hs.frz i hi]
  ker := by
    intro i hi
    simp only [St.mut_B, St.mut_v]
    rw [mulVec_gmutate_transport hs.skew (hs.ker k hk)]
    exact hs.ker i hi

theorem Good.run {act : ι → Prop} {s : St ι} (hs : Good act s) :
    ∀ {ks : List ι}, (∀ k ∈ ks, act k) → Good act (s.run ks)
  | [], _ => hs
  | k :: ks, hks => (hs.mut (hks k (by simp))).run (fun j hj => hks j (by simp [hj]))

/-- Charge conservation along an active word (Tang (4.2)). -/
theorem run_mulVec {act : ι → Prop} {s : St ι} (hs : Good act s) :
    ∀ {ks : List ι}, (∀ k ∈ ks, act k) → (s.run ks).B *ᵥ (s.run ks).v = s.B *ᵥ s.v
  | [], _ => rfl
  | k :: ks, hks => by
    have hk : act k := hks k (by simp)
    rw [St.run_cons, run_mulVec (hs.mut hk) (fun j hj => hks j (by simp [hj]))]
    exact mulVec_gmutate_transport hs.skew (hs.ker k hk)

/-- Undoing a step. -/
lemma St.mut_mut {act : ι → Prop} {s : St ι} {k : ι} (hs : Good act s) (hk : act k) :
    (s.mut k).mut k = s := by
  ext1
  · simp
  · exact transport_transport hs.skew (hs.ker k hk)

/-- The budget at `k` is unchanged by the step at `k`. -/
lemma St.budget_mut_self {act : ι → Prop} {s : St ι} {k : ι} (hs : Good act s) (hk : act k) :
    budget (s.mut k).B (s.mut k).v k = budget s.B s.v k :=
  budget_gmutate_transport hs.skew (hs.ker k hk)

/-- After the step at `k`, the excess `2 v_k − S_k` is negated. -/
lemma St.excess_mut {act : ι → Prop} {s : St ι} {k : ι} (hs : Good act s) (hk : act k) :
    2 * (s.mut k).v k - budget (s.mut k).B (s.mut k).v k = budget s.B s.v k - 2 * s.v k := by
  rw [St.budget_mut_self hs hk, St.mut_v_self]; ring

/-- If `B j k = 0`, the step at `k` leaves `v j` and the budget at `j` unchanged. -/
lemma St.budget_mut_of_zero {s : St ι} {k j : ι} (hkj : k ≠ j) (h : s.B j k = 0) :
    budget (s.mut k).B (s.mut k).v j = budget s.B s.v j :=
  budget_gmutate_transport_of_zero hkj h

/-- Steps at indices with zero mutual entry commute. -/
lemma St.mut_comm {s : St ι} {k j : ι} (hskew : GIsSkew s.B) (hkj : k ≠ j) (h : s.B k j = 0) :
    (s.mut k).mut j = (s.mut j).mut k := by
  have h' : s.B j k = 0 := by rw [hskew k j, h, neg_zero]
  ext1
  · exact gmutate_comm hkj h h'
  · exact transport_comm hkj h h'

lemma St.nonneg_mut {s : St ι} {k : ι} (hnn : ∀ i, 0 ≤ s.v i) (hinc : Inc s k) :
    ∀ i, 0 ≤ (s.mut k).v i := by
  intro i
  by_cases hi : i = k
  · subst hi; rw [St.mut_v_self]; have := hnn i; unfold Inc at hinc; linarith
  · rw [St.mut_v_of_ne hi]; exact hnn i

lemma St.v_le_mut {s : St ι} {k : ι} (hinc : Inc s k) (i : ι) : s.v i ≤ (s.mut k).v i := by
  by_cases hi : i = k
  · subst hi; rw [St.mut_v_self]; unfold Inc at hinc; linarith
  · rw [St.mut_v_of_ne hi]

lemma NonDecPath.nonneg {act : ι → Prop} :
    ∀ {ks : List ι} {s : St ι}, NonDecPath act ks s → (∀ i, 0 ≤ s.v i) → ∀ i, 0 ≤ (s.run ks).v i
  | [], _, _, hnn => hnn
  | _ :: _, _, ⟨_, hinc, hp⟩, hnn => hp.nonneg (St.nonneg_mut hnn hinc)

lemma NonDecPath.v_le_run {act : ι → Prop} :
    ∀ {ks : List ι} {s : St ι}, NonDecPath act ks s → ∀ i, s.v i ≤ (s.run ks).v i
  | [], _, _, _ => le_rfl
  | _ :: _, _, ⟨_, hinc, hp⟩, i => (St.v_le_mut hinc i).trans (hp.v_le_run i)

/-- Coordinates are monotone along a nondecreasing path. -/
theorem NonDecPath.v_le {act : ι → Prop} {s : St ι} {ks₁ ks₂ : List ι}
    (h : NonDecPath act (ks₁ ++ ks₂) s) (i : ι) :
    s.v i ≤ (s.run ks₁).v i ∧ (s.run ks₁).v i ≤ (s.run (ks₁ ++ ks₂)).v i := by
  rw [NonDecPath.append_iff] at h
  refine ⟨h.1.v_le_run i, ?_⟩
  rw [St.run_append]
  exact h.2.v_le_run i

/-! ### The critical pair lemma -/

omit [DecidableEq ι] in
lemma abs_mul_le_budget {B : Matrix ι ι ℤ} {v : ι → ℤ} {k : ι} (hker : (B *ᵥ v) k = 0)
    (hnn : ∀ i, 0 ≤ v i) (l : ι) : |B k l| * v l ≤ budget B v k := by
  have hp : pos (B k l) * v l ≤ budget B v k :=
    Finset.single_le_sum (f := fun j => pos (B k j) * v j)
      (fun j _ => mul_nonneg (pos_nonneg _) (hnn j)) (Finset.mem_univ l)
  have hn : pos (-B k l) * v l ≤ budget B v k := by
    rw [budget_eq_neg hker]
    exact Finset.single_le_sum (f := fun j => pos (-B k j) * v j)
      (fun j _ => mul_nonneg (pos_nonneg _) (hnn j)) (Finset.mem_univ l)
  rcases le_total 0 (B k l) with h | h
  · rwa [abs_of_nonneg h, ← pos_of_nonneg h]
  · rwa [abs_of_nonpos h, ← pos_of_nonneg (neg_nonneg.mpr h)]

lemma two_le_abs_of_even {x : ℤ} (he : Even x) (hne : x ≠ 0) : 2 ≤ |x| := by
  obtain ⟨r, hr⟩ := he
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

omit [DecidableEq ι] in
/-- **Critical pair lemma.** A strict decrease at `k` and a non-increase at `j` force `b_kj = 0`.
(For `j = k` this is trivial, since `b_kk = 0`; no hypothesis `k ≠ j` is needed.) -/
theorem crit_pair {act : ι → Prop} {s : St ι} {k j : ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hk : act k) (hj : act j) (hdec : budget s.B s.v k < 2 * s.v k)
    (hni : budget s.B s.v j ≤ 2 * s.v j) : s.B k j = 0 := by
  by_contra hne
  have hc : 2 ≤ |s.B k j| := two_le_abs_of_even (hs.even k j hk hj) hne
  have hjk : |s.B j k| = |s.B k j| := by rw [hs.skew k j, abs_neg]
  have h1 := abs_mul_le_budget (hs.ker k hk) hnn j
  have h2 := abs_mul_le_budget (hs.ker j hj) hnn k
  rw [hjk] at h2
  have h3 : 2 * s.v j ≤ |s.B k j| * s.v j := mul_le_mul_of_nonneg_right hc (hnn j)
  have h4 : 2 * s.v k ≤ |s.B k j| * s.v k := mul_le_mul_of_nonneg_right hc (hnn k)
  linarith

/-! ### The bubble lemma and Lemma 4.1 -/

/-- **Bubble lemma.** A strict decrease right after a nondecreasing prefix can be cancelled
against an earlier letter by zero-entry commutations: the word shortens by two. -/
theorem bubble {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) :
    ∀ (pre : List ι) (k : ι), NonDecPath act pre s → act k →
      budget (s.run pre).B (s.run pre).v k < 2 * (s.run pre).v k →
      ∃ pre', pre'.length + 1 = pre.length ∧ (∀ x ∈ pre', act x) ∧ s.run pre' = s.run (pre ++ [k]) := by
  intro pre
  induction pre using List.reverseRecOn with
  | nil =>
    intro k _ hk hdec
    exact absurd (hb k hk) (by unfold Inc; simp only [St.run_nil] at hdec; omega)
  | append_singleton pre₀ j ih =>
    intro k hpath hk hdec
    rw [NonDecPath.append_iff, NonDecPath.singleton_iff] at hpath
    obtain ⟨hpre, hj, hincj⟩ := hpath
    set σ' := s.run pre₀ with hσ'
    have hgood' : Good act σ' := hs.run hpre.active
    have hnn' : ∀ i, 0 ≤ σ'.v i := hpre.nonneg hnn
    have hrun : s.run (pre₀ ++ [j]) = σ'.mut j := St.run_concat _ _ _
    rw [hrun] at hdec
    by_cases hjk : j = k
    · subst hjk
      refine ⟨pre₀, by simp, hpre.active, ?_⟩
      rw [St.run_append, hrun, St.run_cons, St.run_nil, St.mut_mut hgood' hj]
    · have hgood : Good act (σ'.mut j) := hgood'.mut hj
      have hnnσ : ∀ i, 0 ≤ (σ'.mut j).v i := St.nonneg_mut hnn' hincj
      have hni : budget (σ'.mut j).B (σ'.mut j).v j ≤ 2 * (σ'.mut j).v j := by
        have := St.excess_mut hgood' hj; unfold Inc at hincj; linarith
      have hz : (σ'.mut j).B k j = 0 := crit_pair hgood hnnσ hk hj hdec hni
      have hz' : σ'.B k j = 0 := by
        have : (σ'.mut j).B k j = -σ'.B k j := by simp
        linarith
      have hzt : σ'.B k j = 0 := hz'
      have hdec' : budget σ'.B σ'.v k < 2 * σ'.v k := by
        have e1 := St.budget_mut_of_zero (s := σ') hjk hzt
        have e2 := St.mut_v_of_ne (Ne.symm hjk) σ'
        rw [e1, e2] at hdec; exact hdec
      obtain ⟨pre₀', hlen, hact, hrun'⟩ := ih k hpre hk hdec'
      refine ⟨pre₀' ++ [j], by simp [hlen], ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · simp at hx; exact hx ▸ hj
      · rw [St.run_concat, hrun', St.run_concat, St.run_append, hrun,
          St.mut_comm hgood'.skew (Ne.symm hjk) hzt]
        rfl

/-- Either the word is a nondecreasing path, or it splits at its first strict decrease. -/
lemma nonDec_or_split {act : ι → Prop} :
    ∀ (ks : List ι) (s : St ι), (∀ k ∈ ks, act k) →
      NonDecPath act ks s ∨ ∃ pre k post, ks = pre ++ k :: post ∧ NonDecPath act pre s ∧
        budget (s.run pre).B (s.run pre).v k < 2 * (s.run pre).v k
  | [], _, _ => Or.inl trivial
  | k :: ks, s, hks => by
    have hk : act k := hks k (by simp)
    by_cases hinc : Inc s k
    · rcases nonDec_or_split ks (s.mut k) (fun j hj => hks j (by simp [hj])) with h | ⟨pre, k', post, heq, hp, hd⟩
      · exact Or.inl ⟨hk, hinc, h⟩
      · exact Or.inr ⟨k :: pre, k', post, by simp [heq], ⟨hk, hinc, hp⟩, by simpa using hd⟩
    · refine Or.inr ⟨[], k, ks, rfl, trivial, ?_⟩
      unfold Inc at hinc; simp only [St.run_nil]; omega

/-- **Lemma 4.1 (non-strict).** Every active word has a nondecreasing representative with the
same endpoint (matrix and transported column). -/
theorem normalize {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks := by
  induction hn : ks.length using Nat.strong_induction_on generalizing ks with
  | _ n ih =>
    rcases nonDec_or_split ks s hks with h | ⟨pre, k, post, heq, hp, hd⟩
    · exact ⟨ks, h, rfl⟩
    · have hk : act k := hks k (by simp [heq])
      obtain ⟨pre', hlen, hact, hrun⟩ := bubble hs hnn hb pre k hp hk hd
      have hks' : ∀ x ∈ pre' ++ post, act x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · exact hks x (by simp [heq, hx])
      have hlt : (pre' ++ post).length < n := by
        rw [← hn, heq]; simp; omega
      obtain ⟨ks', hp', hrun'⟩ := ih _ hlt (pre' ++ post) hks' rfl
      refine ⟨ks', hp', ?_⟩
      rw [hrun', St.run_append, hrun, heq, ← St.run_append]
      simp

/-! ### The strict version -/

/-- No flat direction and positive coordinates on the active set. -/
def NoFlat (act : ι → Prop) (s : St ι) : Prop :=
  ∀ i, act i → 0 < s.v i ∧ budget s.B s.v i ≠ 2 * s.v i

lemma NoFlat.step {act : ι → Prop} {s : St ι} {k : ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hf : NoFlat act s) (hk : act k) (hinc : Inc s k) : SInc s k ∧ NoFlat act (s.mut k) := by
  have hsinc : SInc s k := lt_of_le_of_ne hinc (fun h => (hf k hk).2 h.symm)
  refine ⟨hsinc, ?_⟩
  have hgood' : Good act (s.mut k) := hs.mut hk
  have hnn' : ∀ i, 0 ≤ (s.mut k).v i := St.nonneg_mut hnn hinc
  intro i hi
  by_cases hik : i = k
  · subst hik
    have hex := St.excess_mut hs hi
    have hv := (hf i hi).1
    unfold SInc at hsinc
    rw [St.mut_v_self] at hex ⊢
    constructor
    · linarith
    · intro h; linarith
  · have hvi : (s.mut k).v i = s.v i := St.mut_v_of_ne hik s
    refine ⟨hvi ▸ (hf i hi).1, ?_⟩
    by_cases hz : s.B i k = 0
    · rw [St.budget_mut_of_zero (Ne.symm hik) hz, hvi]; exact (hf i hi).2
    · intro hflat
      have hdec : budget (s.mut k).B (s.mut k).v k < 2 * (s.mut k).v k := by
        have := St.excess_mut hs hk; unfold SInc at hsinc; linarith
      have hz' := crit_pair hgood' hnn' hk hi hdec (le_of_eq hflat)
      have : (s.mut k).B k i = -s.B k i := by simp
      have hski : s.B k i = -s.B i k := hs.skew i k
      apply hz; linarith

lemma NonDecPath.strictPath {act : ι → Prop} :
    ∀ {ks : List ι} {s : St ι}, Good act s → (∀ i, 0 ≤ s.v i) → NoFlat act s →
      NonDecPath act ks s → StrictPath act ks s
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, hs, hnn, hf, ⟨hk, hinc, hp⟩ => by
    obtain ⟨hsinc, hf'⟩ := NoFlat.step hs hnn hf hk hinc
    exact ⟨hk, hsinc, hp.strictPath (hs.mut hk) (St.nonneg_mut hnn hinc) hf'⟩

/-- **Lemma 4.1 (strict).** With positive coordinates and strict budgets on the active set,
every active word has a strictly increasing representative with the same endpoint. -/
theorem normalize_strict {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) : ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks := by
  obtain ⟨ks', hp, hrun⟩ := normalize hs hnn (fun k hk => le_of_lt (hb k hk)) ks hks
  refine ⟨ks', hp.strictPath hs hnn (fun i hi => ⟨hpos i hi, ne_of_gt (hb i hi)⟩), hrun⟩

/-! ### Pull-last (used by Prop 5.1) -/

/-- **Pull-last lemma.** If `j` is a strict decrease at the end of a strictly increasing path,
then the path can be rewritten to end with the letter `j`. -/
theorem pull_last {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) :
    ∀ (ks : List ι) (j : ι), StrictPath act ks s → act j →
      budget (s.run ks).B (s.run ks).v j < 2 * (s.run ks).v j →
      ∃ ks'', StrictPath act (ks'' ++ [j]) s ∧ s.run (ks'' ++ [j]) = s.run ks ∧
        ks''.length + 1 = ks.length := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil =>
    intro j _ hj hdec
    exact absurd (hb j hj) (by unfold Inc; simp only [St.run_nil] at hdec; omega)
  | append_singleton ks₀ k ih =>
    intro j hpath hj hdec
    have hpath' := hpath
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hpath'
    obtain ⟨hp₀, hk, hsinck⟩ := hpath'
    set σ' := s.run ks₀ with hσ'
    have hgood' : Good act σ' := hs.run hp₀.nonDecPath.active
    have hnn' : ∀ i, 0 ≤ σ'.v i := hp₀.nonDecPath.nonneg hnn
    have hrun : s.run (ks₀ ++ [k]) = σ'.mut k := St.run_concat _ _ _
    by_cases hkj : k = j
    · subst hkj
      exact ⟨ks₀, hpath, rfl, by simp⟩
    · rw [hrun] at hdec
      have hgood : Good act (σ'.mut k) := hgood'.mut hk
      have hnnσ : ∀ i, 0 ≤ (σ'.mut k).v i := St.nonneg_mut hnn' (le_of_lt hsinck)
      have hdeck : budget (σ'.mut k).B (σ'.mut k).v k < 2 * (σ'.mut k).v k := by
        have := St.excess_mut hgood' hk; unfold SInc at hsinck; linarith
      have hz : (σ'.mut k).B k j = 0 := crit_pair hgood hnnσ hk hj hdeck (le_of_lt hdec)
      have hz' : σ'.B k j = 0 := by
        have : (σ'.mut k).B k j = -σ'.B k j := by simp
        linarith
      have hzjk : σ'.B j k = 0 := by rw [hgood'.skew k j, hz', neg_zero]
      have hdec' : budget σ'.B σ'.v j < 2 * σ'.v j := by
        rw [St.budget_mut_of_zero hkj hzjk, St.mut_v_of_ne (Ne.symm hkj)] at hdec; exact hdec
      obtain ⟨ks₀'', hp'', hrun'', hlen⟩ := ih j hp₀ hj hdec'
      set τ := s.run ks₀'' with hτ
      have hτj : σ' = τ.mut j := by rw [← hrun'', St.run_concat]
      have hp''' := hp''
      rw [StrictPath.append_iff, StrictPath.singleton_iff] at hp'''
      obtain ⟨hpτ, _, hsincj⟩ := hp'''
      have hgoodτ : Good act τ := hs.run hpτ.nonDecPath.active
      have hzτ : τ.B k j = 0 := by
        have : (τ.mut j).B k j = -τ.B k j := by simp
        rw [← hτj] at this; linarith
      have hzτ' : τ.B j k = 0 := by rw [hgoodτ.skew k j, hzτ, neg_zero]
      have hsincτk : SInc τ k := by
        have e1 := St.budget_mut_of_zero (s := τ) (Ne.symm hkj) hzτ
        have e2 := St.mut_v_of_ne hkj τ
        unfold SInc at hsinck ⊢
        rw [hτj, e1, e2] at hsinck; exact hsinck
      have hsincj' : SInc (τ.mut k) j := by
        have e1 := St.budget_mut_of_zero (s := τ) hkj hzτ'
        have e2 := St.mut_v_of_ne (Ne.symm hkj) τ
        unfold SInc at hsincj ⊢
        rw [e1, e2]; exact hsincj
      refine ⟨ks₀'' ++ [k], ?_, ?_, by simp [hlen]⟩
      · rw [StrictPath.append_iff, StrictPath.append_iff, StrictPath.singleton_iff,
          StrictPath.singleton_iff, St.run_concat]
        exact ⟨⟨hpτ, hk, hsincτk⟩, hj, hsincj'⟩
      · rw [St.run_concat, St.run_concat, St.mut_comm hgoodτ.skew hkj hzτ, ← hτj, hrun]

end Tang
