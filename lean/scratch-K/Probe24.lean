import QuiverMutation.Tang.Normalize
open QuiverMutation Matrix Tang
namespace KDesc
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {act : ι → Prop}

/-- `k` is a (strict) descent of `s`. -/
def IsDesc (s : St ι) (k : ι) : Prop := budget s.B s.v k < 2 * s.v k

/-- A descent path: every letter is active and a descent when applied. -/
def DescPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ IsDesc s k ∧ DescPath act ks (s.mut k)

def NoDesc (act : ι → Prop) (s : St ι) : Prop := ∀ k, act k → ¬ IsDesc s k

section
variable {S : St ι} (hS : Good act S) (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k)
include hS hnn hb

/-- Exchange lemma: a descent path from the end of a strict path shortens it. -/
theorem desc_exchange : ∀ (ds ks : List ι), StrictPath act ks S → DescPath act ds (S.run ks) →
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
    obtain ⟨ks', hp', hrun', hlen'⟩ := desc_exchange ds ks'' hp'' hds
    refine ⟨ks', hp', ?_, ?_⟩
    · rw [hrun', St.run_cons, hback]
    · simp only [List.length_cons]; omega

/-- The end of a strict path has no descent iff the path is empty. -/
theorem noDesc_iff {ks : List ι} (hks : StrictPath act ks S) : NoDesc act (S.run ks) ↔ ks = [] := by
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
      unfold IsDesc; rw [St.run_concat]
      have := St.excess_mut hgood hk; unfold SInc at hsinc; linarith
  · rintro rfl k hk hdec
    have := hb k hk; unfold SInc at this; unfold IsDesc at hdec; simp only [St.run_nil] at hdec; linarith

/-- Existence of a terminating descent path. -/
theorem exists_maximal : ∀ (ks : List ι), StrictPath act ks S →
    ∃ ds, DescPath act ds (S.run ks) ∧ NoDesc act ((S.run ks).run ds) := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro _; exact ⟨[], trivial, (noDesc_iff hS hnn hb (ks := []) trivial).2 rfl⟩
  | append_singleton ks₀ k ih =>
    intro hks
    have hks' := hks
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hks'
    obtain ⟨hp₀, hk, hsinc⟩ := hks'
    have hgood : Good act (S.run ks₀) := hS.run hp₀.nonDecPath.active
    obtain ⟨ds, hds, hno⟩ := ih hp₀
    refine ⟨k :: ds, ⟨hk, ?_, ?_⟩, ?_⟩
    · unfold IsDesc; rw [St.run_concat]
      have := St.excess_mut hgood hk; unfold SInc at hsinc; linarith
    · rwa [St.run_concat, St.mut_mut hgood hk]
    · rwa [St.run_cons, St.run_concat, St.mut_mut hgood hk]

end

/-- **Theorem (A)**. -/
theorem kd_descent {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k) :
    ∃ L : ℕ, (∀ ds, DescPath act ds (S.run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath act ds (S.run ws) → NoDesc act ((S.run ws).run ds) →
        ds.length = L ∧ (S.run ws).run ds = S) ∧
      (∃ ds, DescPath act ds (S.run ws) ∧ NoDesc act ((S.run ws).run ds)) := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS hnn hpos hb ws hws
  rw [← hrun]
  refine ⟨ks.length, fun ds hds => ?_, fun ds hds hno => ?_, exists_maximal hS hnn hb ks hks⟩
  · obtain ⟨ks', -, -, hlen⟩ := desc_exchange hS hnn hb ds ks hks hds; omega
  · obtain ⟨ks', hp', hrun', hlen⟩ := desc_exchange hS hnn hb ds ks hks hds
    rw [← hrun'] at hno ⊢
    have := (noDesc_iff hS hnn hb hp').1 hno
    subst this; simp at hlen; exact ⟨hlen, rfl⟩

/-- **Theorem (B), state level.** -/
theorem strictSource_unique_state {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k)
    (h : ∀ k, act k → SInc (S.run ws) k) : S.run ws = S := by
  obtain ⟨L, -, hmax, -⟩ := kd_descent hS hpos hnn hb ws hws
  have hno : NoDesc act ((S.run ws).run []) := by
    intro k hk hd; have := h k hk; unfold SInc at this; unfold IsDesc at hd; simp at hd; linarith
  exact (hmax [] trivial hno).2

end KDesc
#print axioms KDesc.kd_descent
#print axioms KDesc.strictSource_unique_state
