import QuiverMutation.Paper.Cert.Intro

/-!
# Paper §1.1: a triangle that takes long to open

"Recognizing mutation-acyclic quivers in polynomial time", §1.1. `Q_m` is `Paper.Qm m`
(`Paper/Cert/Intro.lean`): `1 --(2m+2)--> 2 --2--> 3 --(2m)--> 1`, vertices `1, 2, 3` = `0, 1, 2`.

* `sec_1_1_mutate`: mutating `Q_m` at vertex `3` (the vertex opposite the heaviest edge) gives the
  triangle `2 --(2m-2)--> 1 --(2m)--> 3 --2--> 2`, which is `Q_{m-1}` after exchanging the labels `2`, `3`
  (every `m ≥ 0`; the paper takes `m ≥ 1`, and for `m = 1` the result `Q_0` has the edge `3 → 1` of
  multiplicity `0`).
* `sec_1_1_open`: after `m` such steps (alternately at vertices `3` and `2`) one edge disappears and the
  quiver is acyclic.
* `sec_1_1_no_shorter`: no shorter route exists: every mutation sequence that makes `Q_m` acyclic has
  length at least `m`.
* `sec_1_1_triangle` (the triangle claim, [BBH, proof of Lemma 2.1]): for an oriented triangle with
  multiplicities `2 ≤ a ≤ b < c`, mutating at the vertex opposite `a` or `b` produces the multiplicity
  `bc - a` or `ac - b`, which exceeds `c`, and the triangle stays oriented; `sec_1_1_growth`: from then on
  the largest multiplicity keeps growing unless the last mutation is undone.
-/

namespace QuiverMutation.Paper

open Matrix

namespace Tri

/-- The triangle on the vertices `0, 1, 2` whose edge opposite vertex `k` has multiplicity `w k`, oriented
`0 → 1 → 2 → 0` for `s = 1` and `0 → 2 → 1 → 0` for `s = -1`: `b₀₁ = s w₂`, `b₁₂ = s w₀`, `b₂₀ = s w₁`. -/
def T (s : ℤ) (w : Fin 3 → ℤ) : Mat 3 :=
  !![0, s * w 2, -(s * w 1); -(s * w 2), 0, s * w 0; s * w 1, -(s * w 0), 0]

/-- The multiplicity of the edge opposite vertex `k` of a quiver on three vertices. -/
def mult (B : Mat 3) (k : Fin 3) : ℤ := |B (k + 1) (k + 2)|

/-- The largest multiplicity of a quiver on three vertices. -/
def maxMult (B : Mat 3) : ℤ := max (mult B 0) (max (mult B 1) (mult B 2))

/-- `B` is an oriented triangle (an oriented `3`-cycle with positive multiplicities). -/
def Oriented (B : Mat 3) : Prop := ∃ s w, (s = 1 ∨ s = -1) ∧ (∀ i, 0 < w i) ∧ B = T s w

lemma T_isSkew (s : ℤ) (w : Fin 3 → ℤ) : IsSkew (T s w) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [T]

lemma mult_T {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 3 → ℤ} (hw : ∀ i, 0 ≤ w i) (k : Fin 3) :
    mult (T s w) k = w k := by
  rcases hs with rfl | rfl <;> fin_cases k <;> simp [mult, T, abs_of_nonneg (hw _)]

/-- **Mutation of a triangle.** If the two edges at `k` have positive multiplicities, mutation at `k`
reverses the orientation and replaces the multiplicity `w k` of the opposite edge by
`w (k+1) w (k+2) - w k`. -/
theorem mutate_T {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 3 → ℤ} (k : Fin 3) (h1 : 0 < w (k + 1))
    (h2 : 0 < w (k + 2)) :
    mutate k (T s w) = T (-s) (Function.update w k (w (k + 1) * w (k + 2) - w k)) := by
  rcases hs with rfl | rfl <;> fin_cases k <;> simp at h1 h2 <;> ext i j <;> fin_cases i <;>
    fin_cases j <;>
    simp [mutate, T, pos, Function.update, max_eq_left h1.le, max_eq_left h2.le,
      max_eq_right (neg_nonpos.2 h1.le), max_eq_right (neg_nonpos.2 h2.le)] <;> ring

/-- An oriented triangle has no source, so it is not acyclic. -/
theorem not_isAcyclic {B : Mat 3} (hB : Oriented B) : ¬ IsAcyclic B := by
  obtain ⟨s, w, hs, hw, rfl⟩ := hB
  rintro ⟨σ, hσ⟩
  -- the vertex `σ 0` is a source
  have hsrc : ∀ u, 0 ≤ T s w (σ 0) u := by
    intro u
    obtain ⟨b, rfl⟩ := σ.surjective u
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
    · generalize σ 0 = v; fin_cases v <;> simp [T]
    · exact hσ 0 _ (Fin.succ_pos b')
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  generalize σ 0 = v at hsrc
  rcases hs with rfl | rfl <;> fin_cases v
  · have := hsrc 2; simp [T] at this; linarith
  · have := hsrc 0; simp [T] at this; linarith
  · have := hsrc 1; simp [T] at this; linarith
  · have := hsrc 1; simp [T] at this; linarith
  · have := hsrc 2; simp [T] at this; linarith
  · have := hsrc 0; simp [T] at this; linarith

/-! ### Growth -/

/-- `Big B l`: `B` is an oriented triangle, all multiplicities are at least `2`, and the edge opposite
`l` is strictly the heaviest. -/
def Big (B : Mat 3) (l : Fin 3) : Prop :=
  ∃ s w, (s = 1 ∨ s = -1) ∧ (∀ i, 2 ≤ w i) ∧ (∀ i, i ≠ l → w i < w l) ∧ B = T s w

lemma Big.oriented {B : Mat 3} {l : Fin 3} (h : Big B l) : Oriented B := by
  obtain ⟨s, w, hs, hw, -, rfl⟩ := h
  exact ⟨s, w, hs, fun i => by linarith [hw i], rfl⟩

lemma maxMult_T {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 3 → ℤ} (hw : ∀ i, 0 ≤ w i) {l : Fin 3}
    (hl : ∀ i, w i ≤ w l) : maxMult (T s w) = w l := by
  simp only [maxMult, mult_T hs hw]
  have := hl 0; have := hl 1; have := hl 2
  fin_cases l <;> simp at * <;> omega

/-- The other two vertices of a triangle. -/
lemma fin3_cases (k : Fin 3) (i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  fin_cases k <;> fin_cases i <;> simp

lemma fin3_ne (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by
  fin_cases k <;> decide

/-- **The growth step.** If the edge opposite `l` is strictly the heaviest and all multiplicities are at
least `2`, then mutation at any `k ≠ l` produces an oriented triangle in which the new edge (opposite `k`)
is strictly the heaviest, heavier than the old heaviest edge. -/
theorem big_mutate {B : Mat 3} {l : Fin 3} (h : Big B l) {k : Fin 3} (hk : k ≠ l) :
    Big (mutate k B) k ∧ maxMult B < maxMult (mutate k B) := by
  obtain ⟨s, w, hs, hw, hl, rfl⟩ := h
  have hw0 : ∀ i, 0 < w i := fun i => by linarith [hw i]
  obtain ⟨n1, n2, n12⟩ := fin3_ne k
  have hlk : l = k + 1 ∨ l = k + 2 := by
    rcases fin3_cases k l with h | h | h
    · exact absurd h.symm hk
    · exact Or.inl h
    · exact Or.inr h
  -- the new multiplicity exceeds `w l`
  have hnew : w l < w (k + 1) * w (k + 2) - w k := by
    have hkl := hl k hk
    rcases hlk with rfl | rfl
    · nlinarith [mul_le_mul_of_nonneg_left (hw (k + 2)) (hw0 (k + 1)).le]
    · nlinarith [mul_le_mul_of_nonneg_right (hw (k + 1)) (hw0 (k + 2)).le]
  rw [mutate_T hs k (hw0 _) (hw0 _)]
  set w' := Function.update w k (w (k + 1) * w (k + 2) - w k) with hw'
  have hw'k : w' k = w (k + 1) * w (k + 2) - w k := by simp [hw']
  have hw'o : ∀ i, i ≠ k → w' i = w i := fun i hi => by simp [hw', hi]
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  have hbig : Big (T (-s) w') k := by
    refine ⟨-s, w', hs', fun i => ?_, fun i hi => ?_, rfl⟩
    · by_cases hi : i = k
      · rw [hi, hw'k]; linarith [hw l]
      · rw [hw'o i hi]; exact hw i
    · rw [hw'o i hi, hw'k]
      by_cases hil : i = l
      · rw [hil]; exact hnew
      · linarith [hl i hil]
  have hw'0 : ∀ i, 0 ≤ w' i := fun i => by
    by_cases hi : i = k
    · rw [hi, hw'k]; linarith [hw l]
    · rw [hw'o i hi]; exact (hw0 i).le
  refine ⟨hbig, ?_⟩
  rw [maxMult_T hs (fun i => (hw0 i).le) (l := l) (fun i => by
      by_cases hil : i = l
      · rw [hil]
      · exact (hl i hil).le),
    maxMult_T hs' hw'0 (l := k) (fun i => by
      by_cases hi : i = k
      · rw [hi]
      · rw [hw'o i hi, hw'k]
        by_cases hil : i = l
        · rw [hil]; exact hnew.le
        · linarith [hl i hil]), hw'k]
  exact hnew

/-- **The largest multiplicity keeps growing unless the last mutation is undone.** If the edge opposite
`l` is strictly the heaviest and all multiplicities are at least `2` (as after a mutation at `l` that
produced a heavier edge), and `ks` is a mutation sequence that never undoes the previous mutation
(`l :: ks` has no two equal consecutive vertices), then every mutation of `ks` produces an oriented
triangle whose largest multiplicity is larger than before. -/
theorem big_mutateSeq {B : Mat 3} {l : Fin 3} (h : Big B l) {ks : List (Fin 3)}
    (hks : (l :: ks).IsChain (· ≠ ·)) :
    ∀ i, i < ks.length → Oriented (mutateSeq (ks.take (i + 1)) B) ∧
      maxMult (mutateSeq (ks.take i) B) < maxMult (mutateSeq (ks.take (i + 1)) B) := by
  induction ks generalizing B l with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    rw [List.isChain_cons_cons] at hks
    obtain ⟨hlk, hks⟩ := hks
    obtain ⟨hbig, hgrow⟩ := big_mutate h (Ne.symm hlk)
    intro i hi
    cases i with
    | zero => exact ⟨by simpa using hbig.oriented, by simpa using hgrow⟩
    | succ i =>
      have := ih hbig hks i (by simpa using hi)
      simpa using this

/-- In the situation of `big_mutateSeq` the quiver never becomes acyclic. -/
theorem big_not_acyclic {B : Mat 3} {l : Fin 3} (h : Big B l) {ks : List (Fin 3)}
    (hks : (l :: ks).IsChain (· ≠ ·)) : ¬ IsAcyclic (mutateSeq ks B) := by
  induction ks generalizing B l with
  | nil => exact not_isAcyclic h.oriented
  | cons k ks ih =>
    rw [List.isChain_cons_cons] at hks
    exact ih (big_mutate h (Ne.symm hks.1)).1 hks.2

/-! ### The triangles `Q_j` up to relabelling and reversal -/

/-- `Desc B j k`: `B` is an oriented triangle with multiplicities `2`, `2j`, `2j + 2`, the heaviest edge
opposite `k` (a relabelling of `Q_j` or of its opposite). -/
def Desc (B : Mat 3) (j : ℕ) (k : Fin 3) : Prop :=
  ∃ s w, (s = 1 ∨ s = -1) ∧ B = T s w ∧ w k = 2 * j + 2 ∧
    ((w (k + 1) = 2 ∧ w (k + 2) = 2 * j) ∨ (w (k + 1) = 2 * j ∧ w (k + 2) = 2))

lemma desc_big {B : Mat 3} {j : ℕ} {k : Fin 3} (h : Desc B j k) (hj : 1 ≤ j) : Big B k := by
  obtain ⟨s, w, hs, rfl, hk, h12⟩ := h
  have hj' : (1 : ℤ) ≤ j := by exact_mod_cast hj
  obtain ⟨n1, n2, -⟩ := fin3_ne k
  refine ⟨s, w, hs, fun i => ?_, fun i hi => ?_, rfl⟩
  · rcases fin3_cases k i with rfl | rfl | rfl <;> rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rcases fin3_cases k i with rfl | rfl | rfl
    · exact absurd rfl hi
    all_goals rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

lemma fin3_add (k : Fin 3) : k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by
  fin_cases k <;> decide

/-- Mutation at the vertex opposite the heaviest edge turns `Q_{j+2}` into `Q_{j+1}` (up to relabelling
and reversal); the heaviest edge is now opposite another vertex. -/
lemma desc_mutate {B : Mat 3} {j : ℕ} {k : Fin 3} (h : Desc B (j + 2) k) :
    ∃ k', k' ≠ k ∧ Desc (mutate k B) (j + 1) k' := by
  obtain ⟨s, w, hs, rfl, hk, h12⟩ := h
  obtain ⟨n1, n2, n12⟩ := fin3_ne k
  obtain ⟨a1, a2, a3, a4⟩ := fin3_add k
  have hpos : 0 < w (k + 1) ∧ 0 < w (k + 2) := by rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [mutate_T hs k hpos.1 hpos.2]
  have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
  set w' := Function.update w k (w (k + 1) * w (k + 2) - w k) with hw'
  have hw'k : w' k = w (k + 1) * w (k + 2) - w k := by simp [hw']
  have e1 : w' (k + 1) = w (k + 1) := by simp [hw', n1]
  have e2 : w' (k + 2) = w (k + 2) := by simp [hw', n2]
  rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨k + 2, n2, -s, w', hs', rfl, ?_, Or.inr ⟨?_, ?_⟩⟩
    · rw [e2, h2]; push_cast; ring
    · rw [a3, hw'k, h1, h2, hk]; push_cast; ring
    · rw [a4, e1, h1]
  · refine ⟨k + 1, n1, -s, w', hs', rfl, ?_, Or.inl ⟨?_, ?_⟩⟩
    · rw [e1, h1]; push_cast; ring
    · rw [a1, e2, h2]
    · rw [a2, hw'k, h1, h2, hk]; push_cast; ring

/-- **Lower bound for the relabelled `Q_j`.** A mutation sequence without immediate repetitions that
makes a triangle of type `Desc · j ·` (`j ≥ 1`) acyclic has at least `j` mutations. -/
theorem desc_lower {B : Mat 3} {j : ℕ} {k : Fin 3} (h : Desc B j k) (hj : 1 ≤ j) {ks : List (Fin 3)}
    (hks : ks.IsChain (· ≠ ·)) (hac : IsAcyclic (mutateSeq ks B)) : j ≤ ks.length := by
  induction ks generalizing B j k with
  | nil => exact absurd hac (not_isAcyclic (desc_big h hj).oriented)
  | cons a ks ih =>
    have hks' : ks.IsChain (· ≠ ·) := hks.tail
    rw [mutateSeq_cons] at hac
    by_cases hak : a = k
    · subst hak
      obtain _ | _ | j := j
      · omega
      · simp
      · obtain ⟨k', -, hd⟩ := desc_mutate h
        have := ih hd (by omega) hks' hac
        simp; omega
    · exact absurd hac (big_not_acyclic (big_mutate (desc_big h hj) hak).1 hks)

/-! ### Reduced words -/

/-- Cancel adjacent equal letters (from the right). -/
def red : List (Fin 3) → List (Fin 3)
  | [] => []
  | a :: l =>
    match red l with
    | [] => [a]
    | b :: r => if a = b then r else a :: b :: r

lemma red_spec (l : List (Fin 3)) :
    (red l).IsChain (· ≠ ·) ∧ (red l).length ≤ l.length ∧ ∀ B : Mat 3, mutateSeq (red l) B = mutateSeq l B := by
  induction l with
  | nil => exact ⟨List.isChain_nil, le_rfl, fun _ => rfl⟩
  | cons a l ih =>
    obtain ⟨hc, hlen, hmut⟩ := ih
    simp only [red]
    split
    · next h =>
      rw [h] at hlen hmut
      refine ⟨List.isChain_singleton a, by simp, fun B => ?_⟩
      simp only [mutateSeq_cons]; exact hmut _
    · next b r h =>
      rw [h] at hc hlen hmut
      split_ifs with hab
      · subst hab
        refine ⟨hc.tail, by simp at hlen ⊢; omega, fun B => ?_⟩
        rw [mutateSeq_cons, ← hmut, mutateSeq_cons, mutate_mutate]
      · refine ⟨List.isChain_cons_cons.2 ⟨hab, hc⟩, by simp at hlen ⊢; omega, fun B => ?_⟩
        simp only [mutateSeq_cons]; exact hmut _

end Tri

/-! ### The claims of §1.1 -/

open Tri

lemma Qm_eq_T (m : ℤ) : Qm m = T 1 ![2, 2 * m, 2 * m + 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Qm, T]

/-- **§1.1, the first mutation.** Mutating `Q_m` at vertex `3` (index `2`), the vertex opposite the
heaviest edge: the path `2 → 3 → 1` contributes `4m` arrows `2 → 1`, which cancel the `2m + 2` arrows
`1 → 2` and leave `2m - 2` arrows `2 → 1`; the arrows at `3` are reversed. The result is the triangle
`2 --(2m-2)--> 1 --(2m)--> 3 --2--> 2`, which is `Q_{m-1}` after exchanging the labels `2` and `3`.
(Stated for every `m ≥ 0`; the paper's `Q_m` has `m ≥ 1`, and `Q_0` is the acyclic quiver
`1 --2--> 2 --2--> 3`.) -/
theorem sec_1_1_mutate (m : ℤ) (hm : 0 ≤ m) :
    mutate 2 (Qm m) = !![0, -(2 * m - 2), 2 * m; 2 * m - 2, 0, -2; -(2 * m), 2, 0] ∧
      mutate 2 (Qm m) = relabel (Equiv.swap 1 2) (Qm (m - 1)) := by
  have h2 : max (2 * m) 0 = 2 * m := max_eq_left (by omega)
  have h2' : max (-(2 * m)) 0 = 0 := max_eq_right (by omega)
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [mutate, Qm, pos, h2, h2'] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mutate, Qm, pos, h2, h2', Equiv.swap_apply_def] <;> ring

/-- `Q_0` is acyclic: `1 --2--> 2 --2--> 3`, the edge `3 → 1` has disappeared. -/
lemma Qm_zero : Qm 0 = !![0, 2, 0; -2, 0, 2; 0, -2, 0] ∧ UpperLabelled (Qm 0) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Qm], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [Qm] at hij ⊢

/-- The alternating sequence `a, b, a, b, …` of length `j`. -/
def alt : ℕ → Fin 3 → Fin 3 → List (Fin 3)
  | 0, _, _ => []
  | j + 1, a, b => a :: alt j b a

lemma alt_length (j : ℕ) (a b : Fin 3) : (alt j a b).length = j := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih => simp [alt, ih]

lemma alt_map (σ : Equiv.Perm (Fin 3)) (j : ℕ) (a b : Fin 3) : (alt j a b).map σ = alt j (σ a) (σ b) := by
  induction j generalizing a b with
  | zero => rfl
  | succ j ih => simp [alt, ih]

/-- **§1.1: `m` mutations make `Q_m` acyclic.** Mutating alternately at vertices `3` and `2` (indices `2`,
`1`; each time at the vertex opposite the heaviest edge), after `m` steps one gets `Q_0` up to relabelling:
one edge has disappeared and the quiver is acyclic. -/
theorem sec_1_1_open (m : ℕ) :
    (alt m 2 1).length = m ∧ (∃ σ : Equiv.Perm (Fin 3), mutateSeq (alt m 2 1) (Qm m) = relabel σ (Qm 0)) ∧
      IsAcyclic (mutateSeq (alt m 2 1) (Qm m)) := by
  have key : ∃ σ : Equiv.Perm (Fin 3), mutateSeq (alt m 2 1) (Qm m) = relabel σ (Qm 0) := by
    induction m with
    | zero => exact ⟨1, rfl⟩
    | succ j ih =>
      obtain ⟨σ, hσ⟩ := ih
      refine ⟨(Equiv.swap 1 2).trans σ, ?_⟩
      have hm := (sec_1_1_mutate ((j + 1 : ℕ) : ℤ) (by positivity)).2
      rw [show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by push_cast; ring] at hm
      rw [alt, mutateSeq_cons, hm, ← relabel_mutateSeq, alt_map]
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_left]
      rw [hσ, relabel_relabel]
  refine ⟨alt_length _ _ _, key, ?_⟩
  obtain ⟨σ, hσ⟩ := key
  rw [hσ, isAcyclic_relabel_iff]
  exact Qm_zero.2.isAcyclic

/-- **§1.1: no shorter route exists.** Every mutation sequence that makes `Q_m` acyclic has at least `m`
mutations. -/
theorem sec_1_1_no_shorter (m : ℕ) (ks : List (Fin 3)) (h : IsAcyclic (mutateSeq ks (Qm m))) :
    m ≤ ks.length := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  obtain ⟨hc, hlen, hmut⟩ := red_spec ks
  have hd : Desc (Qm m) m 2 := ⟨1, ![2, 2 * m, 2 * m + 2], Or.inl rfl, Qm_eq_T _, by simp, Or.inl ⟨by simp, by simp⟩⟩
  rw [← hmut] at h
  exact (desc_lower hd hm hc h).trans hlen

/-- **§1.1, the triangle claim** ([BBH, Sec. 2, proof of Lemma 2.1]). Consider an oriented triangle with
multiplicities `2 ≤ a ≤ b < c` (here: `w k` is the multiplicity of the edge opposite vertex `k`, all
`w i ≥ 2`, and the edge opposite `l` is strictly the heaviest). Mutating at a vertex `k` opposite to `a`
or `b` (`k ≠ l`) produces the multiplicity `bc - a` or `ac - b` (the product of the other two minus
`w k`), which exceeds `c`, and the triangle stays oriented (with the orientation reversed). -/
theorem sec_1_1_triangle {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 3 → ℤ} (hw : ∀ i, 2 ≤ w i) {l : Fin 3}
    (hl : ∀ i, i ≠ l → w i < w l) {k : Fin 3} (hk : k ≠ l) :
    mutate k (T s w) = T (-s) (Function.update w k (w (k + 1) * w (k + 2) - w k)) ∧
      w l < w (k + 1) * w (k + 2) - w k ∧ Oriented (mutate k (T s w)) := by
  have hw0 : ∀ i, 0 < w i := fun i => by linarith [hw i]
  have hB : Big (T s w) l := ⟨s, w, hs, hw, hl, rfl⟩
  refine ⟨mutate_T hs k (hw0 _) (hw0 _), ?_, (big_mutate hB hk).1.oriented⟩
  obtain ⟨n1, n2, -⟩ := fin3_ne k
  have hkl := hl k hk
  rcases fin3_cases k l with h | rfl | rfl
  · exact absurd h.symm hk
  · nlinarith [mul_le_mul_of_nonneg_left (hw (k + 2)) (hw0 (k + 1)).le]
  · nlinarith [mul_le_mul_of_nonneg_right (hw (k + 1)) (hw0 (k + 2)).le]

/-- **§1.1: from then on the largest multiplicity keeps growing unless the last mutation is undone.**
After a mutation at `l` that produced the heaviest edge (opposite `l`) in a triangle with all
multiplicities `≥ 2`, every further sequence of mutations that never repeats the previous mutation
(`l :: ks` has no two equal consecutive entries) keeps the triangle oriented and strictly increases the
largest multiplicity at every step. -/
theorem sec_1_1_growth {s : ℤ} (hs : s = 1 ∨ s = -1) {w : Fin 3 → ℤ} (hw : ∀ i, 2 ≤ w i) {l : Fin 3}
    (hl : ∀ i, i ≠ l → w i < w l) {ks : List (Fin 3)} (hks : (l :: ks).IsChain (· ≠ ·)) :
    ∀ i, i < ks.length → Oriented (mutateSeq (ks.take (i + 1)) (T s w)) ∧
      maxMult (mutateSeq (ks.take i) (T s w)) < maxMult (mutateSeq (ks.take (i + 1)) (T s w)) :=
  big_mutateSeq ⟨s, w, hs, hw, hl, rfl⟩ hks

end QuiverMutation.Paper
