import QuiverMutation.Tang.Normalize

/-!
# Kernel-vector descent, part 1: the descent theorem (BLUEPRINT-K, milestone K1)

See `docs/kernel-descent/BLUEPRINT-K.md`, §2.3, §2.5 and §5. A state `s = ⟨B, v⟩` (`Tang.St`) carries a
transported kernel vector; `k` is a *descent* of `s` if `budget s.B s.v k < 2 * s.v k`.

**General index type, active set `act`** (frozen rows allowed):
* `desc_exchange`: a descent path from the end of a strict path shortens it (via `pull_last`).
* `noDesc_iff`: the end of a strict path has no descent iff the path is empty.
* `exists_maximal`, `kd_descent` (**Theorem A**), `strictSource_unique_state` (**Theorem B**, state level).
* Scaling (`St.smul`), reversal (`St.run_reverse`), the sum bounds (`DescPath.length_add_sum_le`,
  `StrictPath.sum_add_length_le`) and positivity of descent endpoints (`descPath_end_ge`).

**`Fin n`, all indices active**: `AllEven`, `IsStrictSource` (decidable), `allAct`, the wrappers
`descent_theorem`, `run_ge`, `strictSource_unique_state'`, `descPath_end_ge'`, the scaling lemma
`isStrictSource_smul_iff` and the relabelling lemmas `budget_relabel`, `mulVec_relabel`,
`isStrictSource_relabel_iff`.
-/

namespace KDesc

open QuiverMutation Matrix Tang

/-! ### Descents on an arbitrary index type -/

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {act : ι → Prop}

/-- `k` is a (strict) descent of `s`: the step at `k` strictly decreases `v k`. -/
def IsDesc (s : St ι) (k : ι) : Prop := budget s.B s.v k < 2 * s.v k

/-- A descent path: every letter is active and a descent when it is applied. -/
def DescPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ IsDesc s k ∧ DescPath act ks (s.mut k)

/-- `s` has no active descent. -/
def NoDesc (act : ι → Prop) (s : St ι) : Prop := ∀ k, act k → ¬ IsDesc s k

@[simp] lemma descPath_nil (s : St ι) : DescPath act [] s := trivial

@[simp] lemma descPath_cons (k : ι) (ks : List ι) (s : St ι) :
    DescPath act (k :: ks) s ↔ act k ∧ IsDesc s k ∧ DescPath act ks (s.mut k) := Iff.rfl

lemma DescPath.active : ∀ {ds : List ι} {s : St ι}, DescPath act ds s → ∀ k ∈ ds, act k
  | [], _, _ => by simp
  | _ :: _, _, ⟨hk, _, hp⟩ => by
    intro k hmem
    rcases List.mem_cons.1 hmem with rfl | hmem
    · exact hk
    · exact hp.active k hmem

omit [DecidableEq ι] in
/-- A strict ascent is not a descent. -/
lemma not_isDesc_of_sInc {s : St ι} {k : ι} (h : SInc s k) : ¬ IsDesc s k := by
  unfold SInc at h; unfold IsDesc; omega

/-- After a strict ascent at `k`, `k` is a descent. -/
lemma isDesc_mut_of_sInc {s : St ι} {k : ι} (hs : Good act s) (hk : act k) (h : SInc s k) :
    IsDesc (s.mut k) k := by
  have := St.excess_mut hs hk; unfold SInc at h; unfold IsDesc; linarith

/-! #### Exchange, terminal states, Theorem A -/

/-- **Exchange lemma.** A descent path from the end of a strict path from `S` shortens the strict path:
its endpoint is the end of a strict path of length `|ks| − |ds|`. -/
theorem desc_exchange {S : St ι} (hS : Good act S) (hnn : ∀ i, 0 ≤ S.v i)
    (hb : ∀ k, act k → SInc S k) :
    ∀ (ds ks : List ι), StrictPath act ks S → DescPath act ds (S.run ks) →
      ∃ ks', StrictPath act ks' S ∧ S.run ks' = (S.run ks).run ds ∧ ks'.length + ds.length = ks.length
  | [], ks, hks, _ => ⟨ks, hks, rfl, by simp⟩
  | j :: ds, ks, hks, ⟨hj, hdec, hds⟩ => by
    obtain ⟨ks'', hp, hrun, hlen⟩ :=
      pull_last hS hnn (fun k hk => le_of_lt (hb k hk)) ks j hks hj hdec
    have hp'' : StrictPath act ks'' S := hp.append_left
    have hgood : Good act (S.run ks'') := hS.run hp''.nonDecPath.active
    have hback : (S.run ks).mut j = S.run ks'' := by
      rw [← hrun, St.run_concat, St.mut_mut hgood hj]
    rw [hback] at hds
    obtain ⟨ks', hp', hrun', hlen'⟩ := desc_exchange hS hnn hb ds ks'' hp'' hds
    refine ⟨ks', hp', ?_, ?_⟩
    · rw [hrun', St.run_cons, hback]
    · simp only [List.length_cons]; omega

/-- The end of a strict path from a strict source has no descent iff the path is empty. -/
theorem noDesc_iff {S : St ι} (hS : Good act S) (hb : ∀ k, act k → SInc S k) {ks : List ι}
    (hks : StrictPath act ks S) : NoDesc act (S.run ks) ↔ ks = [] := by
  constructor
  · intro h
    rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
    · rfl
    · exfalso
      rw [List.concat_eq_append] at hks h
      rw [StrictPath.append_iff, StrictPath.singleton_iff] at hks
      obtain ⟨hp₀, hk, hsinc⟩ := hks
      have hgood : Good act (S.run ks₀) := hS.run hp₀.nonDecPath.active
      apply h k hk
      rw [St.run_concat]
      exact isDesc_mut_of_sInc hgood hk hsinc
  · rintro rfl k hk
    exact not_isDesc_of_sInc (hb k hk)

/-- Existence of a terminating descent path from the end of a strict path. -/
theorem exists_maximal {S : St ι} (hS : Good act S) (hb : ∀ k, act k → SInc S k) :
    ∀ (ks : List ι), StrictPath act ks S →
      ∃ ds, DescPath act ds (S.run ks) ∧ NoDesc act ((S.run ks).run ds) := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro _; exact ⟨[], trivial, (noDesc_iff hS hb (ks := []) trivial).2 rfl⟩
  | append_singleton ks₀ k ih =>
    intro hks
    have hks' := hks
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hks'
    obtain ⟨hp₀, hk, hsinc⟩ := hks'
    have hgood : Good act (S.run ks₀) := hS.run hp₀.nonDecPath.active
    obtain ⟨ds, hds, hno⟩ := ih hp₀
    refine ⟨k :: ds, ⟨hk, ?_, ?_⟩, ?_⟩
    · rw [St.run_concat]; exact isDesc_mut_of_sInc hgood hk hsinc
    · rwa [St.run_concat, St.mut_mut hgood hk]
    · rwa [St.run_cons, St.run_concat, St.mut_mut hgood hk]

/-- **Theorem A** (BLUEPRINT-K §2.3). From any state reachable from a strict source `S`, every descent
path has length at most `L`, every terminating one has length exactly `L` and ends at `S`, and terminating
descent paths exist. Here `L` is the length of any strict path from `S` to the state. -/
theorem kd_descent {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k) :
    ∃ L : ℕ, (∀ ds, DescPath act ds (S.run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath act ds (S.run ws) → NoDesc act ((S.run ws).run ds) →
        ds.length = L ∧ (S.run ws).run ds = S) ∧
      (∃ ds, DescPath act ds (S.run ws) ∧ NoDesc act ((S.run ws).run ds)) := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS hnn hpos hb ws hws
  rw [← hrun]
  refine ⟨ks.length, fun ds hds => ?_, fun ds hds hno => ?_, exists_maximal hS hb ks hks⟩
  · obtain ⟨ks', -, -, hlen⟩ := desc_exchange hS hnn hb ds ks hks hds; omega
  · obtain ⟨ks', hp', hrun', hlen⟩ := desc_exchange hS hnn hb ds ks hks hds
    rw [← hrun'] at hno ⊢
    have := (noDesc_iff hS hb hp').1 hno
    subst this; simp at hlen; exact ⟨hlen, rfl⟩

/-- **Theorem B, state level.** A strict source reachable from a strict source is that source. -/
theorem strictSource_unique_state {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k)
    (h : ∀ k, act k → SInc (S.run ws) k) : S.run ws = S := by
  obtain ⟨L, -, hmax, -⟩ := kd_descent hS hpos hnn hb ws hws
  have hno : NoDesc act ((S.run ws).run []) := fun k hk => not_isDesc_of_sInc (h k hk)
  exact (hmax [] trivial hno).2

/-- Every reachable state is coordinatewise at least the strict source. -/
theorem run_ge_of_strict {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k)
    (i : ι) : S.v i ≤ (S.run ws).v i := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS hnn hpos hb ws hws
  rw [← hrun]; exact hks.nonDecPath.v_le_run i

/-- The endpoint of a descent path from the end of a strict path is coordinatewise at least `S`. -/
theorem descPath_end_ge {S : St ι} (hS : Good act S) (hnn : ∀ i, 0 ≤ S.v i)
    (hb : ∀ k, act k → SInc S k) {ks ds : List ι} (hks : StrictPath act ks S)
    (hds : DescPath act ds (S.run ks)) (i : ι) : S.v i ≤ ((S.run ks).run ds).v i := by
  obtain ⟨ks', hp', hrun', -⟩ := desc_exchange hS hnn hb ds ks hks hds
  rw [← hrun']; exact hp'.nonDecPath.v_le_run i

/-! #### Reversal -/

/-- Running a word and then its reverse returns to the start (all letters active). -/
theorem _root_.Tang.St.run_reverse {s : St ι} (hs : Good act s) :
    ∀ {ks : List ι}, (∀ k ∈ ks, act k) → (s.run ks).run ks.reverse = s := by
  intro ks
  induction ks generalizing s with
  | nil => intro _; rfl
  | cons k ks ih =>
    intro hks
    have hk : act k := hks k (by simp)
    rw [List.reverse_cons, St.run_append, St.run_cons k ks s,
      ih (hs.mut hk) (fun j hj => hks j (by simp [hj])), St.run_cons, St.run_nil, St.mut_mut hs hk]

/-! #### Sum bounds -/

/-- The coordinate sum after one step changes by the excess `S_k − 2 v_k`. -/
theorem sum_mut (s : St ι) (k : ι) :
    ∑ i, (s.mut k).v i = ∑ i, s.v i + (budget s.B s.v k - 2 * s.v k) := by
  have h1 : ∑ i, (s.mut k).v i = (budget s.B s.v k - s.v k) + ∑ i ∈ Finset.univ \ {k}, s.v i := by
    simp only [St.mut_v, transport]
    exact Finset.sum_update_of_mem (Finset.mem_univ k) _ _
  have h2 : ∑ i, s.v i = s.v k + ∑ i ∈ Finset.univ \ {k}, s.v i := by
    rw [← Finset.sum_sdiff (Finset.subset_univ {k}), Finset.sum_singleton, add_comm]
  rw [h1, h2]; ring

/-- Along a descent path the coordinate sum drops by at least one per step. -/
theorem DescPath.length_add_sum_le :
    ∀ {ds : List ι} {s : St ι}, DescPath act ds s →
      (ds.length : ℤ) + ∑ i, (s.run ds).v i ≤ ∑ i, s.v i
  | [], _, _ => by simp
  | k :: ds, s, ⟨_, hdec, hp⟩ => by
    have ih := hp.length_add_sum_le
    have hm := sum_mut s k
    unfold IsDesc at hdec
    simp only [List.length_cons, St.run_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-- Along a strict path the coordinate sum rises by at least one per step. -/
theorem _root_.Tang.StrictPath.sum_add_length_le :
    ∀ {ks : List ι} {s : St ι}, StrictPath act ks s →
      ∑ i, s.v i + (ks.length : ℤ) ≤ ∑ i, (s.run ks).v i
  | [], _, _ => by simp
  | k :: ks, s, ⟨_, hsinc, hp⟩ => by
    have ih := hp.sum_add_length_le
    have hm := sum_mut s k
    unfold SInc at hsinc
    simp only [List.length_cons, St.run_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
    linarith

/-! #### Scaling -/

/-- Scale the transported vector. -/
def _root_.Tang.St.smul (c : ℤ) (s : St ι) : St ι := ⟨s.B, c • s.v⟩

omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma _root_.Tang.St.smul_B (c : ℤ) (s : St ι) : (s.smul c).B = s.B := rfl
omit [Fintype ι] [DecidableEq ι] in
@[simp] lemma _root_.Tang.St.smul_v (c : ℤ) (s : St ι) : (s.smul c).v = c • s.v := rfl

omit [DecidableEq ι] in
lemma budget_smul (B : Matrix ι ι ℤ) (v : ι → ℤ) (c : ℤ) (k : ι) :
    budget B (c • v) k = c * budget B v k := by
  simp only [budget, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma transport_smul (B : Matrix ι ι ℤ) (v : ι → ℤ) (c : ℤ) (k : ι) :
    transport B (c • v) k = c • transport B v k := by
  funext j
  by_cases hj : j = k
  · subst hj
    simp only [transport_apply_self, Pi.smul_apply, smul_eq_mul, budget_smul]
    ring
  · simp [transport_apply_of_ne _ _ hj]

lemma _root_.Tang.St.mut_smul (c : ℤ) (s : St ι) (k : ι) : (s.smul c).mut k = (s.mut k).smul c := by
  ext1
  · rfl
  · exact transport_smul _ _ _ _

lemma _root_.Tang.St.run_smul (c : ℤ) :
    ∀ (ks : List ι) (s : St ι), (s.smul c).run ks = (s.run ks).smul c
  | [], _ => rfl
  | k :: ks, s => by rw [St.run_cons, St.mut_smul, Tang.St.run_smul c ks, St.run_cons]

omit [DecidableEq ι] in
lemma isDesc_smul_iff {c : ℤ} (hc : 0 < c) (s : St ι) (k : ι) :
    IsDesc (s.smul c) k ↔ IsDesc s k := by
  simp only [IsDesc, St.smul_B, St.smul_v, budget_smul, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

omit [DecidableEq ι] in
lemma sInc_smul_iff {c : ℤ} (hc : 0 < c) (s : St ι) (k : ι) : SInc (s.smul c) k ↔ SInc s k := by
  simp only [SInc, St.smul_B, St.smul_v, budget_smul, Pi.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> nlinarith

lemma descPath_smul_iff {c : ℤ} (hc : 0 < c) :
    ∀ (ds : List ι) (s : St ι), DescPath act ds (s.smul c) ↔ DescPath act ds s
  | [], _ => Iff.rfl
  | k :: ds, s => by
    rw [descPath_cons, descPath_cons, isDesc_smul_iff hc, St.mut_smul, descPath_smul_iff hc ds]

omit [DecidableEq ι] in
lemma noDesc_smul_iff {c : ℤ} (hc : 0 < c) (s : St ι) : NoDesc act (s.smul c) ↔ NoDesc act s := by
  simp only [NoDesc, isDesc_smul_iff hc]

omit [DecidableEq ι] in
lemma _root_.Tang.Good.smul {s : St ι} (hs : Good act s) (c : ℤ) : Good act (s.smul c) where
  skew := hs.skew
  even := hs.even
  frz := fun i hi => by simp [hs.frz i hi]
  ker := fun i hi => by
    simp only [St.smul_B, St.smul_v, mulVec_smul, Pi.smul_apply, hs.ker i hi, smul_zero]

omit [Fintype ι] [DecidableEq ι] in
lemma _root_.Tang.St.smul_inj {c : ℤ} (hc : c ≠ 0) {s t : St ι} (h : s.smul c = t.smul c) : s = t := by
  have hB : (s.smul c).B = (t.smul c).B := congrArg St.B h
  have hv : (s.smul c).v = (t.smul c).v := congrArg St.v h
  simp only [St.smul_B, St.smul_v] at hB hv
  ext1
  · exact hB
  · funext i
    have := congrFun hv i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact mul_left_cancel₀ hc this

end General

/-! ### Strict sources on `Fin n` (all indices active) -/

section Fin

variable {n : ℕ}

/-- All entries are even. -/
def AllEven (B : Mat n) : Prop := ∀ i j, Even (B i j)

instance (B : Mat n) : Decidable (AllEven B) := by unfold AllEven; infer_instance

/-- `(B, v)` is a **strict source**: `B` even skew, `v` a positive kernel vector, all budgets strict. -/
structure IsStrictSource (B : Mat n) (v : Vec n) : Prop where
  skew : IsSkew B
  even : AllEven B
  ker : B *ᵥ v = 0
  pos : ∀ i, 0 < v i
  strict : ∀ k, 2 * v k < budget B v k

instance (B : Mat n) (v : Vec n) : Decidable (IsStrictSource B v) :=
  decidable_of_iff (IsSkew B ∧ AllEven B ∧ B *ᵥ v = 0 ∧ (∀ i, 0 < v i) ∧ ∀ k, 2 * v k < budget B v k)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩

/-- Every index is active. -/
abbrev allAct : Fin n → Prop := fun _ => True

lemma allAct_mem (ks : List (Fin n)) : ∀ k ∈ ks, allAct k := fun _ _ => trivial

/-- A state is good for `allAct` iff its matrix is even skew and its vector is a kernel vector. -/
lemma good_allAct_iff (s : St (Fin n)) :
    Good allAct s ↔ IsSkew s.B ∧ AllEven s.B ∧ s.B *ᵥ s.v = 0 := by
  constructor
  · intro h
    exact ⟨h.skew, fun i j => h.even i j trivial trivial, funext fun i => h.ker i trivial⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun i j _ _ => h2 i j, fun i hi => absurd trivial hi,
      fun i _ => congrFun h3 i⟩

/-- Strict sources as states. -/
lemma isStrictSource_iff (s : St (Fin n)) :
    IsStrictSource s.B s.v ↔ Good allAct s ∧ (∀ i, 0 < s.v i) ∧ ∀ k, SInc s k := by
  rw [good_allAct_iff]
  constructor
  · intro h; exact ⟨⟨h.skew, h.even, h.ker⟩, h.pos, h.strict⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

section StrictSource

variable {B : Mat n} {v : Vec n}

lemma IsStrictSource.good (h : IsStrictSource B v) : Good allAct (⟨B, v⟩ : St (Fin n)) :=
  ((isStrictSource_iff ⟨B, v⟩).1 h).1

lemma IsStrictSource.nonneg (h : IsStrictSource B v) (i : Fin n) : 0 ≤ v i := le_of_lt (h.pos i)

lemma IsStrictSource.sInc (h : IsStrictSource B v) (k : Fin n) : SInc (⟨B, v⟩ : St (Fin n)) k :=
  h.strict k

/-- Good states stay good along any word (all indices active). -/
lemma IsStrictSource.good_run (h : IsStrictSource B v) (ws : List (Fin n)) :
    Good allAct ((⟨B, v⟩ : St (Fin n)).run ws) :=
  h.good.run (allAct_mem ws)

/-- The matrix of a run is `mutateSeq`. -/
lemma run_B_eq_mutateSeq (s : St (Fin n)) (ws : List (Fin n)) : (s.run ws).B = mutateSeq ws s.B := by
  rw [St.run_B, mutateSeq_eq_gmutateSeq]

/-- **Theorem A** for strict sources on `Fin n` (BLUEPRINT-K §5.4), with the bound A(5). -/
theorem descent_theorem (hS : IsStrictSource B v) (ws : List (Fin n)) :
    ∃ L : ℕ,
      (∀ ds, DescPath allAct ds ((⟨B, v⟩ : St (Fin n)).run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath allAct ds ((⟨B, v⟩ : St (Fin n)).run ws) →
        NoDesc allAct (((⟨B, v⟩ : St (Fin n)).run ws).run ds) →
        ds.length = L ∧ ((⟨B, v⟩ : St (Fin n)).run ws).run ds = ⟨B, v⟩) ∧
      (∃ ds, DescPath allAct ds ((⟨B, v⟩ : St (Fin n)).run ws) ∧
        NoDesc allAct (((⟨B, v⟩ : St (Fin n)).run ws).run ds)) ∧
      ((L : ℤ) + ∑ i, v i ≤ ∑ i, ((⟨B, v⟩ : St (Fin n)).run ws).v i) := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS.good hS.nonneg (fun i _ => hS.pos i)
    (fun k _ => hS.sInc k) ws (allAct_mem ws)
  obtain ⟨L, h1, h2, h3⟩ := kd_descent hS.good (fun i _ => hS.pos i) hS.nonneg
    (fun k _ => hS.sInc k) ws (allAct_mem ws)
  refine ⟨L, h1, h2, h3, ?_⟩
  -- `L = |ks|`: the maximal descent has length `L` and also length `|ks|`.
  have hL : L = ks.length := by
    obtain ⟨ds, hds, hno⟩ := h3
    have e1 := (h2 ds hds hno).1
    rw [← hrun] at hds hno
    obtain ⟨ks', hp', hrun', hlen⟩ :=
      desc_exchange hS.good hS.nonneg (fun k _ => hS.sInc k) ds ks hks hds
    rw [← hrun'] at hno
    have := (noDesc_iff hS.good (fun k _ => hS.sInc k) hp').1 hno
    subst this; simp at hlen; omega
  rw [hL, ← hrun]
  have := hks.sum_add_length_le
  simpa [add_comm] using this

/-- Positivity of reachable vectors: they dominate the strict source coordinatewise. -/
theorem run_ge (hS : IsStrictSource B v) (ws : List (Fin n)) (i : Fin n) :
    v i ≤ ((⟨B, v⟩ : St (Fin n)).run ws).v i :=
  run_ge_of_strict hS.good (fun i _ => hS.pos i) hS.nonneg (fun k _ => hS.sInc k) ws (allAct_mem ws) i

theorem run_pos (hS : IsStrictSource B v) (ws : List (Fin n)) (i : Fin n) :
    0 < ((⟨B, v⟩ : St (Fin n)).run ws).v i :=
  lt_of_lt_of_le (hS.pos i) (run_ge hS ws i)

/-- Reachable vectors are kernel vectors of the reached matrix. -/
theorem run_ker (hS : IsStrictSource B v) (ws : List (Fin n)) :
    ((⟨B, v⟩ : St (Fin n)).run ws).B *ᵥ ((⟨B, v⟩ : St (Fin n)).run ws).v = 0 :=
  ((good_allAct_iff _).1 (hS.good_run ws)).2.2

/-- **Theorem B**, state level, on `Fin n`. -/
theorem strictSource_unique_state' (hS : IsStrictSource B v) (ws : List (Fin n))
    (h : IsStrictSource ((⟨B, v⟩ : St (Fin n)).run ws).B ((⟨B, v⟩ : St (Fin n)).run ws).v) :
    (⟨B, v⟩ : St (Fin n)).run ws = ⟨B, v⟩ :=
  strictSource_unique_state hS.good (fun i _ => hS.pos i) hS.nonneg (fun k _ => hS.sInc k) ws
    (allAct_mem ws) (fun k _ => ((isStrictSource_iff _).1 h).2.2 k)

/-- Any descent path from a reachable state ends at a state dominating the strict source. -/
theorem descPath_end_ge' (hS : IsStrictSource B v) (ws : List (Fin n)) {ds : List (Fin n)}
    (hds : DescPath allAct ds ((⟨B, v⟩ : St (Fin n)).run ws)) (i : Fin n) :
    v i ≤ (((⟨B, v⟩ : St (Fin n)).run ws).run ds).v i := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS.good hS.nonneg (fun i _ => hS.pos i)
    (fun k _ => hS.sInc k) ws (allAct_mem ws)
  rw [← hrun] at hds ⊢
  exact descPath_end_ge hS.good hS.nonneg (fun k _ => hS.sInc k) hks hds i

/-- Scaling a strict source by a positive integer gives a strict source, and conversely. -/
theorem isStrictSource_smul_iff {c : ℤ} (hc : 0 < c) : IsStrictSource B (c • v) ↔ IsStrictSource B v := by
  have hs := isStrictSource_iff (⟨B, v⟩ : St (Fin n))
  have hs' := isStrictSource_iff ((⟨B, v⟩ : St (Fin n)).smul c)
  simp only [St.smul_B, St.smul_v] at hs'
  rw [hs, hs']
  constructor
  · rintro ⟨hg, hp, hi⟩
    refine ⟨(good_allAct_iff _).2 ?_, fun i => ?_, fun k => (sInc_smul_iff hc _ k).1 (hi k)⟩
    · obtain ⟨h1, h2, h3⟩ := (good_allAct_iff _).1 hg
      refine ⟨h1, h2, ?_⟩
      simp only [St.smul_B, St.smul_v, mulVec_smul] at h3
      funext i
      have := congrFun h3 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_left (ne_of_gt hc)
    · have := hp i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact pos_of_mul_pos_right this (le_of_lt hc)
  · rintro ⟨hg, hp, hi⟩
    refine ⟨hg.smul c, fun i => ?_, fun k => (sInc_smul_iff hc _ k).2 (hi k)⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hc (hp i)

end StrictSource

/-! #### Relabelling -/

section Relabel

variable (π : Equiv.Perm (Fin n)) (B : Mat n) (v : Vec n)

lemma budget_relabel (k : Fin n) : budget (relabel π B) (v ∘ π) k = budget B v (π k) := by
  simp only [budget, relabel_apply, Function.comp_apply]
  exact Equiv.sum_comp π (fun j => pos (B (π k) j) * v j)

lemma mulVec_relabel : relabel π B *ᵥ (v ∘ π) = (B *ᵥ v) ∘ π := by
  funext i
  simp only [mulVec, dotProduct, relabel_apply, Function.comp_apply]
  exact Equiv.sum_comp π (fun j => B (π i) j * v j)

lemma isSkew_relabel {B : Mat n} (h : IsSkew B) : IsSkew (relabel π B) := fun i j => h (π i) (π j)

lemma allEven_relabel {B : Mat n} (h : AllEven B) : AllEven (relabel π B) := fun i j => h (π i) (π j)

lemma IsStrictSource.relabel {B : Mat n} {v : Vec n} (h : IsStrictSource B v) :
    IsStrictSource (relabel π B) (v ∘ π) where
  skew := isSkew_relabel π h.skew
  even := allEven_relabel π h.even
  ker := by rw [mulVec_relabel, h.ker]; rfl
  pos := fun i => h.pos (π i)
  strict := fun k => by rw [budget_relabel]; exact h.strict (π k)

theorem isStrictSource_relabel_iff : IsStrictSource (relabel π B) (v ∘ π) ↔ IsStrictSource B v := by
  refine ⟨fun h => ?_, fun h => h.relabel π⟩
  have := h.relabel π.symm
  rwa [relabel_symm, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this

end Relabel

end Fin

end KDesc
