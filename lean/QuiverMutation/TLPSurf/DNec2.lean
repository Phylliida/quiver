import QuiverMutation.TLPSurf.DNec1

/-!
# Type D necessity, part 2: monotonicity along nested arcs with a common end (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity". For a
triangulation whose degrees `mD + δp` lie in `{0,1}` on all arrows, the heights increase along
nested arcs with a common end, in the coordinatewise order of their lifts (no word is needed):

* `left_mono`: `(a, b) ⊂ (a, b')` (common start) gives `p (a,b) ≤ p (a,b')`;
* `right_mono`: lifts `(x, Q) ⊃ (y, Q)` (common end) give `P(x,Q) ≤ P(y,Q)` (`P = p + cnt`).

Both by induction through the inner face of the longer arc, using `arrow_S1`/`arrow_S2`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

lemma cnt_vals (hn : 0 < n) :
    cnt n 0 = 0 ∧ cnt n n = 1 ∧ cnt n (2 * n) = 2 ∧ cnt n (3 * n) = 3 ∧ cnt n (4 * n) = 4 := by
  unfold cnt; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> split_ifs <;> omega

section Mono

variable {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {p : Fin m → ℤ}
  (hdeg : ∀ i j, 0 < polyD n T i j → 0 ≤ mDg n T i j + p j - p i ∧ mDg n T i j + p j - p i ≤ 1)
include hT hn hdeg

/-- **Left monotonicity**: arcs with a common start, the longer one peripheral. -/
theorem left_mono : ∀ (N : ℕ) (i j : Fin m), (T j).b ≤ (T i).b + N → (T i).a = (T j).a →
    (T i).b < (T j).b → ¬ IsRad n (T j) → p i ≤ p j := by
  intro N
  induction N with
  | zero => intro i j h1 h2 h3; omega
  | succ N ih =>
    intro i j hN hab hb hj
    have ci := valid_coord hT i; have cj := valid_coord hT j
    have hjb := cj.2.2.2.2 hj
    have hjn : (T j).b < (T j).a + n := by
      have := cj.2.2.1; by_contra h; exact hj (cj.2.2.2.1.1 (by omega))
    have hjs : ¬ SpokeLab n T (T j) := fun h => hj h.1
    have hir : ¬ IsRad n (T i) := fun h => by have := ci.2.2.2.1.2 h; omega
    have hib := ci.2.2.2.2 hir
    have his : ¬ SpokeLab n T (T i) := fun h => hir h.1
    have ej : EdgeL n T ((T j).a + 2 * n, some ((T j).b + 2 * n)) :=
      Or.inr ⟨j, sits_of_fin hjs (by unfold Sh; omega)⟩
    obtain ⟨b, hb1, hb2, eb1, eb2⟩ := exists_inner hT (P := (T j).a + 2 * n)
      (Q := (T j).b + 2 * n) (by omega) (by omega) (by omega) ej
    have hsi : Sits n T i ((T j).a + 2 * n, some ((T i).b + 2 * n)) := by
      have := sits_of_fin his (s := 2 * n) (by unfold Sh; omega); rwa [hab] at this
    have ei : EdgeL n T ((T j).a + 2 * n, some ((T i).b + 2 * n)) := Or.inr ⟨i, hsi⟩
    have hbx : (T i).b + 2 * n ≤ b := by
      by_contra h
      exact noncross_fin hT ei eb2 ⟨by omega, by omega, by omega⟩
    rcases eb1 with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨hls, s, hs, e1, e2⟩ := sits_fin hl
    have cl := valid_coord hT l
    have hs2 : s = 2 * n := by unfold Sh at hs; omega
    subst hs2
    have hla : (T l).a = (T j).a := by omega
    have hlr : ¬ IsRad n (T l) := fun h => by have := cl.2.2.2.1.2 h; omega
    have hF : IsFace n T ((T l).a + 2 * n, (T l).b + 2 * n, some ((T j).b + 2 * n)) :=
      ⟨by show (T l).a + 2 * n < (T l).b + 2 * n; omega,
        fun w hw => by dsimp only at hw ⊢; cases hw; omega,
        Or.inr ⟨l, sits_of_fin hls (by unfold Sh; omega)⟩, by rw [hla]; exact ej,
        by rw [← e2]; exact eb2⟩
    have harr := (arrow_S1 hT hlr hF).2 j (by rw [hla]; exact sits_of_fin hjs (by unfold Sh; omega))
    have hd := (hdeg l j harr).1
    have hm : mDg n T l j = 0 := by
      unfold mDg mD; rw [if_pos ⟨by omega, by omega, fun h => absurd h.2 (by omega)⟩]
    rw [hm] at hd
    by_cases hbi : b = (T i).b + 2 * n
    · have : l = i := sits_inj hT hl (by rw [hbi]; exact hsi) (fun v hv => by
        simp only [Option.some.injEq] at hv; omega)
      subst this; linarith
    · have := ih i l (by omega) (by omega) (by omega) hlr
      linarith

/-- **Right monotonicity**: lifts `(x, Q) ⊃ (y, Q)` with a common end (`x` the lift of `i` by `2n`, `y`
the lift of `j` by `sj`) give `p i + 2 ≤ p j + cnt sj`. -/
theorem right_mono : ∀ (N : ℕ) (i j : Fin m) (sj : ℕ), (T j).a + sj ≤ (T i).a + 2 * n + N →
    ¬ IsRad n (T i) → (sj = 2 * n ∨ sj = 3 * n) → (T j).b + sj = (T i).b + 2 * n →
    (T i).a + 2 * n < (T j).a + sj → p i + 2 ≤ p j + cnt n sj := by
  have hn0 : 0 < n := by omega
  obtain ⟨c0, c1, c2, c3, c4⟩ := cnt_vals hn0
  intro N
  induction N with
  | zero => intro i j sj h1 h2 h3 h4 h5; omega
  | succ N ih =>
    intro i j sj hN hi hsj hQ hxy
    have ci := valid_coord hT i; have cj := valid_coord hT j
    have hib := ci.2.2.2.2 hi
    have hin : (T i).b < (T i).a + n := by
      have := ci.2.2.1; by_contra h; exact hi (ci.2.2.2.1.1 (by omega))
    have hjr : ¬ IsRad n (T j) := fun h => by have := cj.2.2.2.1.2 h; omega
    have hjb := cj.2.2.2.2 hjr
    have his : ¬ SpokeLab n T (T i) := fun h => hi h.1
    have hjs : ¬ SpokeLab n T (T j) := fun h => hjr h.1
    have ei : EdgeL n T ((T i).a + 2 * n, some ((T i).b + 2 * n)) :=
      Or.inr ⟨i, sits_of_fin his (by unfold Sh; omega)⟩
    have hsj' : Sits n T j ((T j).a + sj, some ((T i).b + 2 * n)) := by
      have := sits_of_fin hjs (s := sj) (by unfold Sh; omega); rwa [hQ] at this
    obtain ⟨w, hw1, hw2, ew1, ew2⟩ := exists_inner hT (P := (T i).a + 2 * n)
      (Q := (T i).b + 2 * n) (by omega) (by omega) (by omega) ei
    have ej : EdgeL n T ((T j).a + sj, some ((T i).b + 2 * n)) := Or.inr ⟨j, hsj'⟩
    have hwy : w ≤ (T j).a + sj := by
      by_contra h
      exact noncross_fin hT ew1 ej ⟨by omega, by omega, by omega⟩
    rcases ew2 with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨hls, sl, hsl, e1, e2⟩ := sits_fin hl
    have cl := valid_coord hT l
    have hsl' : sl = 2 * n ∨ sl = 3 * n := by unfold Sh at hsl; omega
    have hlr : ¬ IsRad n (T l) := fun h => by have := cl.2.2.2.1.2 h; omega
    have hF : IsFace n T ((T i).a + 2 * n, w, some ((T i).b + 2 * n)) :=
      ⟨hw1, fun w' hw' => by dsimp only at hw' ⊢; cases hw'; omega, ew1, ei, Or.inr ⟨l, hl⟩⟩
    have harr := (arrow_S2 hT hi hF).2 l hl
    have hd := (hdeg i l harr).1
    have hsl2 : Sh n sl := by unfold Sh; omega
    have hm := (mD_chain hn0 (num_of hT i) (num_of hT l) (by unfold Sh; omega : Sh n (2 * n)) hsl2
      (by unfold LCh; omega)).1
    unfold mDg at hd
    rw [hm, c2] at hd
    by_cases hwy' : w = (T j).a + sj
    · have : l = j := sits_inj hT hl (by rw [hwy']; exact hsj') (fun v hv => by
        simp only [Option.some.injEq] at hv; omega)
      subst this
      have : sl = sj := by omega
      subst this
      linarith
    · rcases hsl' with rfl | rfl
      · have := ih l j sj (by omega) hlr hsj (by omega) (by omega)
        rw [c2] at hd; linarith
      · have hsj3 : sj = 3 * n := by omega
        subst hsj3
        have := ih l j (2 * n) (by omega) hlr (Or.inl rfl) (by omega) (by omega)
        rw [c3] at hd ⊢; rw [c2] at this; linarith

end Mono

end QuiverMutation.TLP.Punctured
