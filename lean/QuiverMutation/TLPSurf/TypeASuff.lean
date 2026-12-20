import QuiverMutation.TLPSurf.PolyReach

/-!
# Type A: the pairwise test and its sufficiency (TLPSURF, milestone M1)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A", "The test",
"Sufficiency".

* `liftT N (a, b) = (b, a + N)` (the lift `T`), `Le2` the coordinatewise order, and
  `mT N x y = min {r : x ≤ T^r y}` for numbered pairs (`0` if `x ≤ y`, `1` if `x ≤ T y`, else `2`;
  `x ≤ T² y` always holds).
* `phat N T p y = max_i (p i - mT N (T i) y)`: the monotone periodic extension of the heights
  (`p̂(y) = max {p(x) : x ≤ y, x a lift of an initial diagonal}`, using `T^r x ≤ y ↔ x ≤ T^{-r} y`).
  `phat_mono`, `phat_le_succ` (monotone, `p̂(z) ≤ p̂(y) + 1` for `z ≤ T y`), `phat_eq` (equals `p` on
  the initial diagonals when the test passes), `phat_arrow` (degrees `gref + δp̂` in `{0,1}`).
* `typeA_step`: the family of all triangulations with degrees `gref + δp̂` is closed under flips with a
  legal sign; `tlpOnline_typeA_of_test` (**sufficiency, online**).
* `exists_ref`: every triangulation has a totally proper order with degrees `gref + δq` (propagated
  from the topological order of a fan).
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP
open scoped Classical

variable {n N : ℕ}

/-- The lift `T(a, b) = (b, a + N)` [P10-PROOF]. -/
def liftT (N : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.2, x.1 + N)

/-- The coordinatewise order of pairs. -/
def Le2 (x y : ℕ × ℕ) : Prop := x.1 ≤ y.1 ∧ x.2 ≤ y.2

instance (x y : ℕ × ℕ) : Decidable (Le2 x y) := by unfold Le2; infer_instance

/-- **The bound of the pairwise test**: `mT N x y = min {r : x ≤ T^r y}` (for numbered pairs only
`r ∈ {0, 1, 2}` occur, see `mT_spec`). -/
def mT (N : ℕ) (x y : ℕ × ℕ) : ℤ :=
  if Le2 x y then 0 else if Le2 x (liftT N y) then 1 else 2

lemma mT_nonneg (x y : ℕ × ℕ) : 0 ≤ mT N x y := by unfold mT; split_ifs <;> norm_num

lemma mT_le_two (x y : ℕ × ℕ) : mT N x y ≤ 2 := by unfold mT; split_ifs <;> norm_num

lemma mT_self (x : ℕ × ℕ) : mT N x x = 0 := by unfold mT Le2; simp

lemma mT_anti {x y z : ℕ × ℕ} (h : Le2 y z) : mT N x z ≤ mT N x y := by
  unfold mT Le2 liftT at *
  split_ifs <;> omega

lemma mT_le_succ {x y z : ℕ × ℕ} (h : Le2 z (liftT N y)) : mT N x y ≤ mT N x z + 1 := by
  unfold mT Le2 liftT at *
  split_ifs <;> omega

variable (N) in
/-- **The monotone periodic extension** of heights `p` on the diagonals of `T` [P10-PROOF,
Sufficiency]. -/
noncomputable def phat (T : Fin n → ℕ × ℕ) (p : Fin n → ℤ) (y : ℕ × ℕ) : ℤ :=
  if h : Nonempty (Fin n) then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 h) (fun i => p i - mT N (T i) y)
  else 0

lemma le_phat (T : Fin n → ℕ × ℕ) (p : Fin n → ℤ) (y : ℕ × ℕ) (i : Fin n) :
    p i - mT N (T i) y ≤ phat N T p y := by
  unfold phat
  rw [dif_pos ⟨i⟩]
  exact Finset.le_sup' (fun i => p i - mT N (T i) y) (Finset.mem_univ i)

lemma phat_le {T : Fin n → ℕ × ℕ} {p : Fin n → ℤ} {y : ℕ × ℕ} {c : ℤ} (hn : Nonempty (Fin n))
    (h : ∀ i, p i - mT N (T i) y ≤ c) : phat N T p y ≤ c := by
  unfold phat
  rw [dif_pos hn]
  exact Finset.sup'_le _ _ (fun i _ => h i)

/-- `p̂` is weakly increasing. -/
lemma phat_mono (T : Fin n → ℕ × ℕ) (p : Fin n → ℤ) {y z : ℕ × ℕ} (h : Le2 y z) :
    phat N T p y ≤ phat N T p z := by
  by_cases hn : Nonempty (Fin n)
  · exact phat_le hn (fun i => le_trans (by have := mT_anti (N := N) (x := T i) h; linarith)
      (le_phat (N := N) T p z i))
  · unfold phat; rw [dif_neg hn, dif_neg hn]

/-- `p̂(z) ≤ p̂(y) + 1` when `z ≤ T y` (periodicity `p̂(Ty) = p̂(y) + 1` and monotonicity). -/
lemma phat_le_succ (T : Fin n → ℕ × ℕ) (p : Fin n → ℤ) {y z : ℕ × ℕ} (h : Le2 z (liftT N y)) :
    phat N T p z ≤ phat N T p y + 1 := by
  by_cases hn : Nonempty (Fin n)
  · exact phat_le hn (fun i => by
      have := mT_le_succ (N := N) (x := T i) h
      have := le_phat (N := N) T p y i
      linarith)
  · unfold phat; rw [dif_neg hn, dif_neg hn]; norm_num

/-- The pairwise test. -/
def Test (N : ℕ) (T : Fin n → ℕ × ℕ) (p : Fin n → ℤ) : Prop := ∀ i j, p i - p j ≤ mT N (T i) (T j)

/-- On the initial diagonals `p̂ = p` when the test passes. -/
lemma phat_eq {T : Fin n → ℕ × ℕ} {p : Fin n → ℤ} (ht : Test N T p) (j : Fin n) :
    phat N T p (T j) = p j := by
  apply le_antisymm
  · exact phat_le ⟨j⟩ (fun i => by have := ht i j; linarith)
  · have := le_phat (N := N) T p (T j) j
    rw [mT_self] at this; linarith

/-- **Face condition**: on every arrow of every triangulation the degrees `gref + δp̂` lie in
`{0,1}` (the lifted sides of a face satisfy `ab ≤ ac ≤ bc ≤ T(ab)`). -/
lemma phat_arrow {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (T₀ : Fin n → ℕ × ℕ) (p : Fin n → ℤ)
    {i j : Fin n} (h : 0 < polyB N T i j) :
    0 ≤ gref T i j + phat N T₀ p (T j) - phat N T₀ p (T i) ∧
      gref T i j + phat N T₀ p (T j) - phat N T₀ p (T i) ≤ 1 := by
  rw [polyB_pos_iff hT] at h
  have hli := hT.lt i; have hlj := hT.lt j
  unfold ArrE at h
  rcases h with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ | ⟨e1, -⟩
  · have m1 := phat_mono (N := N) T₀ p (y := T i) (z := T j) ⟨by omega, by omega⟩
    have m2 := phat_le_succ (N := N) T₀ p (y := T i) (z := T j)
      (by unfold Le2 liftT; simp only; omega)
    unfold gref; rw [if_neg (by omega)]; constructor <;> linarith
  · have m1 := phat_mono (N := N) T₀ p (y := T i) (z := T j) ⟨by omega, by omega⟩
    have m2 := phat_le_succ (N := N) T₀ p (y := T i) (z := T j)
      (by unfold Le2 liftT; simp only; omega)
    unfold gref; rw [if_neg (by omega)]; constructor <;> linarith
  · have m1 := phat_mono (N := N) T₀ p (y := T j) (z := T i) ⟨by omega, by omega⟩
    have m2 := phat_le_succ (N := N) T₀ p (y := T j) (z := T i)
      (by unfold Le2 liftT; simp only; omega)
    unfold gref; rw [if_pos (by omega)]; constructor <;> linarith

/-! ### The family of triangulations with heights `p̂` -/

/-- Triangulations of the `N`-gon labelled by `Fin n`. -/
abbrev Tri (N n : ℕ) := {T : Fin n → ℕ × ℕ // IsTri N T}

/-- The flip on `Tri`. -/
noncomputable def Tri.flip (x : Tri N n) (k : Fin n) : Tri N n := ⟨Polygon.flip N x.1 k, isTri_flip x.2 k⟩

/-- Degrees `gref + δp̂` of a triangulation. -/
noncomputable def hdeg (T₀ : Fin n → ℕ × ℕ) (p : Fin n → ℤ) (x : Tri N n) (i j : Fin n) : ℤ :=
  gref x.1 i j + phat N T₀ p (x.1 j) - phat N T₀ p (x.1 i)

/-- **Every flip is legal with the sign given by `p̂`** [P10-PROOF, Sufficiency]: for `ac ↦ bd`,
`s = p̂(bd) - p̂(ac)`, for `bd ↦ ac`, `s = 1 + p̂(ac) - p̂(bd)`, both in `{0,1}` since
`ac ≤ bd ≤ T(ac)`. -/
theorem typeA_step (T₀ : Fin n → ℕ × ℕ) (p : Fin n → ℤ) (x : Tri N n) (k : Fin n) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ ∀ i j, 0 < polyB N (x.flip k).1 i j →
      0 ≤ hdeg T₀ p (x.flip k) i j ∧
        dstep (polyB N x.1) k (hdeg T₀ p x) s i j = hdeg T₀ p (x.flip k) i j := by
  obtain ⟨T, hT⟩ := x
  obtain ⟨a, b, c, d, hq, ⟨hk, hk', hg⟩ | ⟨hk, hk', hg⟩⟩ := flip_cases hT k
  all_goals
    have hN := (hq.2.2.2.2.2.1.lt hT).2
    simp only at hN
    have m1 := phat_mono (N := N) T₀ p (y := (a, c)) (z := (b, d))
      ⟨by simp only; have := hq.1; omega, by simp only; have := hq.2.2.1; omega⟩
    have m2 := phat_le_succ (N := N) T₀ p (y := (a, c)) (z := (b, d))
      (by unfold Le2 liftT; simp only; have := hq.2.1; omega)
  · refine ⟨phat N T₀ p (b, d) - phat N T₀ p (a, c), by omega, fun i j hij => ⟨?_, ?_⟩⟩
    · exact (phat_arrow (isTri_flip hT k) T₀ p hij).1
    · have e := hg (fun i => phat N T₀ p (T i)) (phat N T₀ p (b, d) - phat N T₀ p (a, c)) i j hij
      unfold hdeg
      simp only [Tri.flip] at e ⊢
      rw [e]
      have hq' : Function.update (fun i => phat N T₀ p (T i)) k
          (phat N T₀ p (T k) + (phat N T₀ p (b, d) - phat N T₀ p (a, c))) =
          fun i => phat N T₀ p (Polygon.flip N T k i) := by
        funext i
        by_cases hi : i = k
        · subst hi; rw [Function.update_self, hk', hk]; ring
        · rw [Function.update_of_ne hi, flip_apply_ne T hi]
      rw [hq']
  · refine ⟨1 + phat N T₀ p (a, c) - phat N T₀ p (b, d), by omega, fun i j hij => ⟨?_, ?_⟩⟩
    · exact (phat_arrow (isTri_flip hT k) T₀ p hij).1
    · have e := hg (fun i => phat N T₀ p (T i)) (1 + phat N T₀ p (a, c) - phat N T₀ p (b, d)) i j hij
      unfold hdeg
      simp only [Tri.flip] at e ⊢
      rw [e]
      have hq' : Function.update (fun i => phat N T₀ p (T i)) k
          (phat N T₀ p (T k) + (1 + phat N T₀ p (a, c) - phat N T₀ p (b, d)) - 1) =
          fun i => phat N T₀ p (Polygon.flip N T k i) := by
        funext i
        by_cases hi : i = k
        · subst hi; rw [Function.update_self, hk', hk]; ring
        · rw [Function.update_of_ne hi, flip_apply_ne T hi]
      rw [hq']

lemma typeA_hstep (T₀ : Fin n → ℕ × ℕ) (p : Fin n → ℤ) (x : Tri N n) (k : Fin n) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ ∀ i j, 0 < polyB N (Tri.flip x k).1 i j →
      0 ≤ hdeg T₀ p (Tri.flip x k) i j ∧
        dstep (polyB N x.1) k (hdeg T₀ p x) s i j = hdeg T₀ p (Tri.flip x k) i j :=
  typeA_step T₀ p x k

lemma nxtSeq_val : ∀ (ks : List (Fin n)) (x : Tri N n),
    (nxtSeq Tri.flip x ks).1 = flipSeq N x.1 ks
  | [], _ => rfl
  | k :: ks, x => by
    simp only [nxtSeq, List.foldl_cons] at *
    exact nxtSeq_val ks (Tri.flip x k)

/-- **Sufficiency, online** [P10-PROOF, type A]: a totally proper order with degrees
`gref + δp̂` is online TLP. -/
theorem tlpOnline_of_hdeg {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (T₀ : Fin n → ℕ × ℕ)
    (p : Fin n → ℤ) {o : Equiv.Perm (Fin n)} (ho : TotallyProper (polyB N T) o)
    (hd : HasCut (polyB N T) o (hdeg T₀ p ⟨T, hT⟩)) : TLPOnline (polyB N T) o :=
  family_tlpOnline (Bx := fun x : Tri N n => polyB N x.1) (Dx := hdeg T₀ p) (nxt := Tri.flip)
    (fun x => polyB_isSkew x.2) (fun x k => polyB_flip x.2 k) (typeA_hstep T₀ p) (x := ⟨T, hT⟩)
    ho hd

lemma flipSeq_reverse : ∀ (ks : List (Fin n)) {T : Fin n → ℕ × ℕ}, IsTri N T →
    flipSeq N (flipSeq N T ks) ks.reverse = T
  | [], _, _ => rfl
  | k :: ks, T, hT => by
    rw [List.reverse_cons, flipSeq_append, flipSeq_cons T k ks, flipSeq_reverse ks (isTri_flip hT k)]
    simp only [flipSeq_cons, flipSeq_nil]
    exact flip_flip hT k

/-- **A totally proper reference order for every triangulation**, with degrees `gref + δq`. -/
theorem exists_ref {T : Fin n → ℕ × ℕ} (hT : IsTri N T) :
    ∃ (o : Equiv.Perm (Fin n)) (q : Fin n → ℤ), TotallyProper (polyB N T) o ∧
      HasCut (polyB N T) o (fun i j => gref T i j + q j - q i) := by
  obtain ⟨ks, hks⟩ := exists_fan hT
  set T₀ := flipSeq N T ks
  have hT₀ : IsTri N T₀ := isTri_flipSeq ks hT
  obtain ⟨o₀, ho₀, hc₀⟩ := fan_topological hT₀ hks
  have htest : Test N T₀ 0 := fun i j => by simp only [Pi.zero_apply, sub_self]; exact mT_nonneg _ _
  have hd₀ : HasCut (polyB N T₀) o₀ (hdeg T₀ 0 ⟨T₀, hT₀⟩) := by
    intro i j hij
    unfold hdeg
    simp only
    rw [phat_eq htest, phat_eq htest, (hc₀ i j hij).1, (hc₀ i j hij).2]
    simp
  obtain ⟨o, -, ho, hd⟩ := family_run (Bx := fun x : Tri N n => polyB N x.1) (Dx := hdeg T₀ 0)
    (nxt := Tri.flip) (fun x => polyB_isSkew x.2) (fun x k => polyB_flip x.2 k) (typeA_hstep T₀ 0)
    ks.reverse ⟨T₀, hT₀⟩ o₀ ho₀ hd₀
  have e : (nxtSeq Tri.flip (⟨T₀, hT₀⟩ : Tri N n) ks.reverse).1 = T := by
    rw [nxtSeq_val]; exact flipSeq_reverse ks hT
  refine ⟨o, fun i => phat N T₀ 0 (T i), ?_, ?_⟩
  · rw [← e]; exact ho
  · intro i j hij
    rw [← e] at hij
    have := hd i j hij
    rw [this]
    unfold hdeg
    rw [e]

end QuiverMutation.TLP.Polygon
