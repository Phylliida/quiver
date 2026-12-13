import QuiverMutation.Tang.SC2Freeze

/-!
# One implicit frozen vertex, detected by the absence of a positive kernel vector

`Tang.IceSlice.slice_iff`: for a nonnegative weak source with just one zero f, such that
its f-row is nonzero and its whole kernel vanishes at f, the part of its ordinary labelled
mutation class admitting no positive kernel vector is precisely its one-frozen-vertex orbit.
The target is arbitrary. See `docs/mutation-equivalence/orbit/ICE.md`, §6.
-/
namespace Tang.IceSlice
open Matrix QuiverMutation

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def PosKer (B : Matrix ι ι ℤ) : Prop := ∃ x : ι → ℤ, B *ᵥ x = 0 ∧ ∀ j, 0 < x j

def ZeroAt (B : Matrix ι ι ℤ) (f : ι) : Prop := ∀ x : ι → ℤ, B *ᵥ x = 0 → x f = 0

def IceReach (f : ι) (B C : Matrix ι ι ℤ) : Prop := ∃ ks : List ι, f ∉ ks ∧ gmutateSeq ks B = C

variable {B C : Matrix ι ι ℤ} {f : ι}

private lemma zero_preserved {s : St ι} (hs : Good (fun _ => True) s)
    (hzero : ZeroAt s.B f) {ks : List ι} (hks : f ∉ ks) : ZeroAt (s.run ks).B f := by
  induction ks generalizing s with
  | nil => exact hzero
  | cons k ks ih =>
    rw [List.mem_cons, not_or] at hks
    apply ih (hs.mut (k := k) trivial) _ hks.2
    intro x hx
    let t : St ι := ⟨(s.mut k).B, x⟩
    have ht : Good (fun _ => True) t := ⟨(hs.mut (k := k) trivial).skew,
      (hs.mut (k := k) trivial).even, fun _ h => (h trivial).elim,
      fun j _ => congrFun hx j⟩
    have hk : s.B *ᵥ (t.mut k).v = 0 := by
      have e : (t.mut k).B = s.B := by simp [t]
      rw [← e]
      exact funext (fun j => (ht.mut (k := k) trivial).ker j trivial)
    have := hzero _ hk
    rwa [St.mut_v_of_ne hks.1] at this

private lemma nz_preserved {s : St ι} (hn : ∃ a, s.B f a ≠ 0)
    {ks : List ι} (hks : f ∉ ks) : ∃ a, (s.run ks).B f a ≠ 0 := by
  induction ks generalizing s with
  | nil => exact hn
  | cons k ks ih =>
    rw [List.mem_cons, not_or] at hks
    apply ih _ hks.2
    by_cases hk : s.B f k = 0
    · obtain ⟨a, ha⟩ := hn
      have hne : a ≠ k := fun e => ha (e.symm ▸ hk)
      refine ⟨a, ?_⟩
      rw [St.mut_B, gmutate_apply_of_ne hks.1 hne, hk, corr_zero_left, add_zero]
      exact ha
    · exact ⟨k, by simp [hk]⟩

/-- If the target has no positive kernel vector, some word avoids the missing coordinate.
This direction does not need `ZeroAt`. -/
theorem ice_of_no_pos {s : St ι} (hs : Good (fun _ => True) s)
    (hv : s.v f = 0) (hpos : ∀ j, j ≠ f → 0 < s.v j) (hi : ∀ k, Inc s k)
    (hn : ∃ a, s.B f a ≠ 0) (ks : List ι) (hC : ¬ PosKer (gmutateSeq ks s.B)) :
    IceReach f s.B (gmutateSeq ks s.B) := by
  have hnn : ∀ i, 0 ≤ s.v i := by
    intro i; by_cases e : i = f
    · rw [e, hv]
    · exact (hpos i e).le
  obtain ⟨ws, hw, he⟩ := normalize hs hnn (fun k _ => hi k) ks (fun _ _ => trivial)
  have hB : (s.run ws).B = gmutateSeq ks s.B := by rw [he, St.run_B]
  refine ⟨ws, ?_, by rw [← St.run_B, he, St.run_B]⟩
  intro hmem
  obtain ⟨l, g, r, heq, hfg, hfl⟩ := exists_first (· = f) ws ⟨f, hmem, rfl⟩
  subst g; subst ws
  have hfl : f ∉ l := fun hf => hfl f hf rfl
  let t := s.run l
  have hnz := nz_preserved (s := s) hn (ks := l) hfl
  have hp : ∀ a, a ≠ f → 0 < t.v a := fun a ha =>
    lt_of_lt_of_le (hpos a ha) (hw.v_le a).1
  have ht : Good (fun _ => True) t := hs.run (fun _ _ => trivial)
  have h0 : t.v f = 0 := by
    change (s.run l).v f = 0
    have aux : ∀ w : List ι, f ∉ w → ∀ u : St ι, (u.run w).v f = u.v f := by
      intro w
      induction w with
      | nil => intros; rfl
      | cons k w ih =>
        intro hw u
        rw [List.mem_cons, not_or] at hw
        rw [St.run_cons, ih hw.2, St.mut_v_of_ne hw.1]
    rw [aux l hfl, hv]
  have hnn' : ∀ j, 0 ≤ t.v j := fun j => (hnn j).trans (hw.v_le j).1
  obtain ⟨a, ha⟩ := hnz
  change t.B f a ≠ 0 at ha
  have hne : a ≠ f := by rintro rfl; have := ht.skew a a; omega
  have hbudget : 0 < budget t.B t.v f :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr ha) (hp a hne)) (abs_mul_le_budget (ht.ker f trivial) hnn' a)
  have hstep : 0 < (t.mut f).v f := by rwa [St.mut_v_self, h0, sub_zero]
  apply hC
  rw [← hB]
  refine ⟨_, funext (fun j => (hs.run hw.active).ker j trivial), fun j => ?_⟩
  by_cases h : j = f
  · subst j
    rw [St.run_append, St.run_cons]
    rw [NonDecPath.append_iff] at hw
    exact lt_of_lt_of_le hstep (hw.2.2.2.v_le_run f)
  · exact lt_of_lt_of_le (hpos j h) (hw.v_le_run j)

/-- The exact slice, with arbitrary labelled target. -/
theorem slice_iff {s : St ι} (hs : Good (fun _ => True) s)
    (hv : s.v f = 0) (hpos : ∀ j, j ≠ f → 0 < s.v j) (hi : ∀ k, Inc s k)
    (hn : ∃ a, s.B f a ≠ 0) (hz : ZeroAt s.B f) (C : Matrix ι ι ℤ) :
    ((∃ ks, gmutateSeq ks s.B = C) ∧ ¬ PosKer C) ↔ IceReach f s.B C := by
  constructor
  · rintro ⟨⟨ks, rfl⟩, hn'⟩
    exact ice_of_no_pos hs hv hpos hi hn ks hn'
  · rintro ⟨ks, hks, rfl⟩
    refine ⟨⟨ks,rfl⟩, ?_⟩
    rintro ⟨x,hx,hxp⟩
    rw [← St.run_B] at hx
    exact (hxp f).ne' (zero_preserved hs hz hks x hx)

end Tang.IceSlice
#print axioms Tang.IceSlice.slice_iff
