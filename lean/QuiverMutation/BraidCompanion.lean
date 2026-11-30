import QuiverMutation.AnyClass

/-!
# The signed braid action on companions, and the rotation of an acyclic quiver

Neville–Thomas (`spth.tex`, §3; Hubery–Krause, Prop. 2.6): a sequence `V = (v_0, …, v_{n-1})` of vectors
with Gram matrix `(⟨v_a, v_b⟩)` for the form `⟨x, y⟩ = xᵀ U y` carries a signed braid group action:
`σ_i` replaces `(v_i, v_{i+1})` by `(s_{v_i}(v_{i+1}), v_i)`, where `s_v(x) = x − ⦃v, x⦄ v` with the symmetrized
form `⦃x, y⦄ = ⟨x, y⟩ + ⟨y, x⟩`, and `ρ_a` negates `v_a`. For the standard sequence `e_0, …, e_{n-1}` the Gram
matrix is `U` itself.

* `braidRun_simple`: `σ_{k-1} ⋯ σ_0` (apply `σ_0` first) braids `e_0` to position `k`, reflecting
  `e_1, …, e_k` in it. No property of `U` is needed.
* `tau_companion`: **rotation = τ.** For an upper labelled skew-symmetric `R` (so vertex `0` is a source),
  `τ = ρ_{n-1} σ_{n-2} ⋯ σ_0` applied to the standard sequence of `companion R` has Gram matrix
  `companion (relabel (finRotate n) (mutate 0 R))`: the companion of the source reflection of `R`, listed in
  the cyclically shifted order `1, …, n-1, 0`. This is NT Thm "proper mutation braid group" for `μ⁺_0` with
  partner `n-1`. Proof: the run is the frame of the rotation identity `rot_gram` [FN, Prop 4.4], and `ρ`
  supplies the signs of the source reflection.
* `upper_rot_mutate_zero`: the reflected, rotated quiver is again upper labelled.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- The symmetrized form `⦃x, y⦄ = ⟨x, y⟩ + ⟨y, x⟩`. -/
def symb (U : Mat n) (x y : Vec n) : ℤ := bil U x y + bil U y x

/-- The reflection `s_v(x) = x − ⦃v, x⦄ v` (a reflection when `⟨v, v⟩ = 1`). -/
def reflU (U : Mat n) (v x : Vec n) : Vec n := x - symb U v x • v

/-- The braid generator `σ_i` (`0`-indexed): positions `i, i+1` become `s_{v_i}(v_{i+1}), v_i`. -/
def braidSig (U : Mat n) (i : ℕ) (V : Fin n → Vec n) : Fin n → Vec n := fun a =>
  if h : a.val = i ∧ i + 1 < n then reflU U (V a) (V ⟨i + 1, h.2⟩)
  else if h' : a.val = i + 1 then V ⟨i, by omega⟩ else V a

/-- The sign generator `ρ_a`: negate entry `a`. -/
def braidRho (a : Fin n) (V : Fin n → Vec n) : Fin n → Vec n := Function.update V a (-V a)

/-- `σ_{k-1} ⋯ σ_1 σ_0` (`σ_0` applied first). -/
def braidRun (U : Mat n) : ℕ → (Fin n → Vec n) → (Fin n → Vec n)
  | 0, V => V
  | k + 1, V => braidSig U k (braidRun U k V)

/-- The Gram matrix `(⟨v_a, v_b⟩)` of a sequence. -/
def gramSeq (U : Mat n) (V : Fin n → Vec n) : Mat n := fun a b => bil U (V a) (V b)

lemma bil_simple_simple_U (U : Mat n) (a b : Fin n) : bil U (simple a) (simple b) = U a b := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

lemma gramSeq_simple (U : Mat n) : gramSeq U simple = U := by
  ext a b; exact bil_simple_simple_U U a b

/-- **The run of `σ`'s on the standard sequence**: after `k ≤ n - 1` steps, positions `< k` hold
`s_{e_0}(e_{a+1})`, position `k` holds `e_0`, and positions `> k` are unchanged. -/
lemma braidRun_simple {m : ℕ} (U : Mat (m + 1)) :
    ∀ k, (_hk : k ≤ m) → ∀ a : Fin (m + 1), braidRun U k simple a =
      if h : a.val < k then reflU U (simple 0) (simple ⟨a.val + 1, by omega⟩)
      else if a.val = k then simple 0 else simple a
  | 0, _, a => by
    by_cases ha : a.val = 0
    · have : a = 0 := Fin.ext ha
      subst this; simp [braidRun]
    · simp [braidRun, ha]
  | k + 1, hk, a => by
    have ih := braidRun_simple U k (by omega)
    simp only [braidRun, braidSig]
    by_cases ha : a.val = k
    · have hk1 : k + 1 < m + 1 := by omega
      rw [dif_pos ⟨ha, hk1⟩, ih a, ih ⟨k + 1, hk1⟩, dif_pos (by omega : a.val < k + 1)]
      rw [dif_neg (by omega : ¬ a.val < k), if_pos ha,
        dif_neg (by simp : ¬ (⟨k + 1, hk1⟩ : Fin (m + 1)).val < k),
        if_neg (by simp : ¬ (⟨k + 1, hk1⟩ : Fin (m + 1)).val = k)]
      congr 2; exact Fin.ext (by simp [ha])
    · rw [dif_neg (fun h => ha h.1)]
      by_cases ha' : a.val = k + 1
      · rw [dif_pos ha', ih ⟨k, by omega⟩, dif_neg (by simp), if_pos (by simp),
          dif_neg (by omega : ¬ a.val < k + 1), if_pos ha']
      · rw [dif_neg ha', ih a]
        by_cases hlt : a.val < k
        · rw [dif_pos hlt, dif_pos (by omega : a.val < k + 1)]
        · rw [dif_neg hlt, if_neg ha, dif_neg (by omega : ¬ a.val < k + 1), if_neg ha']

/-- `s_{e_0}(e_j) = e_j + r_{0j} e_0` for the companion of `R`, `j ≠ 0`. -/
lemma reflU_companion_simple {R : Mat n} {z j : Fin n} (hzj : z < j) :
    reflU (companion R) (simple z) (simple j) = simple j + R z j • simple z := by
  have h1 : bil (companion R) (simple z) (simple j) = -R z j := by
    rw [bil_simple_simple_U]; simp [companion, ne_of_lt hzj, hzj]
  have h2 : bil (companion R) (simple j) (simple z) = 0 := by
    rw [bil_simple_simple_U]; simp [companion, (ne_of_lt hzj).symm, not_lt.2 hzj.le]
  simp only [reflU, symb, h1, h2, add_zero, neg_smul, sub_neg_eq_add]

/-- After `n - 1` steps the run is the frame of the rotation identity `rot_gram`. -/
lemma braidRun_last {m : ℕ} {R : Mat (m + 1)} (hR : IsSkew R) (a : Fin (m + 1)) :
    braidRun (companion R) m simple a =
      simple (finRotate (m + 1) a) + R 0 (finRotate (m + 1) a) • simple 0 := by
  rw [braidRun_simple _ m le_rfl a]
  by_cases ha : a.val < m
  · have hne : a ≠ Fin.last m := fun h => by rw [h] at ha; simp at ha
    have hr : finRotate (m + 1) a = ⟨a.val + 1, by omega⟩ := Fin.ext (coe_finRotate_of_ne_last hne)
    rw [dif_pos ha, hr, reflU_companion_simple (by simp [Fin.lt_def])]
  · have hl : a = Fin.last m := Fin.ext (by have := a.2; simp; omega)
    subst hl
    have h00 : R 0 0 = 0 := by have := hR 0 0; omega
    rw [dif_neg ha, if_pos (by simp), finRotate_last, h00, zero_smul, add_zero]

/-- Source reflection of an upper labelled quiver: only signs at the source change. -/
lemma mutate_zero_of_upper {m : ℕ} {R : Mat (m + 1)} (hR : IsSkew R) (hup : UpperLabelled R)
    (i j : Fin (m + 1)) : mutate 0 R i j = if i = 0 ∨ j = 0 then -R i j else R i j := by
  unfold mutate
  split_ifs with h
  · rfl
  · push Not at h
    have hi0 : R i 0 ≤ 0 := by
      have := hup 0 i (Fin.pos_of_ne_zero h.1); have := hR 0 i; omega
    have h0j : 0 ≤ R 0 j := hup 0 j (Fin.pos_of_ne_zero h.2)
    simp [pos, max_eq_right hi0, max_eq_right (by omega : -R 0 j ≤ 0)]

private lemma bil_neg_l (U : Mat n) (x y : Vec n) : bil U (-x) y = -bil U x y := by simp [bil]

private lemma bil_neg_r (U : Mat n) (x y : Vec n) : bil U x (-y) = -bil U x y := by
  simp [bil, mulVec_neg, dotProduct_neg]

/-- **Rotation = τ** (NT, proper mutation at a source; Hubery–Krause braid action). For an upper labelled
skew-symmetric `R`, `τ = ρ_{n-1} σ_{n-2} ⋯ σ_0` sends the standard sequence of `companion R` to a sequence
whose Gram matrix is the companion of the source reflection `mutate 0 R`, listed in the order
`1, …, n-1, 0`. -/
theorem tau_companion {m : ℕ} {R : Mat (m + 1)} (hR : IsSkew R) (hup : UpperLabelled R) :
    gramSeq (companion R) (braidRho (Fin.last m) (braidRun (companion R) m simple)) =
      companion (relabel (finRotate (m + 1)) (mutate 0 R)) := by
  set r := finRotate (m + 1)
  have hrot := rot_gram hR
  have hr0 : ∀ a, r a = 0 ↔ a = Fin.last m := by
    intro a; constructor
    · intro h; by_contra hne
      have := coe_finRotate_of_ne_last hne
      rw [h] at this; simp at this
    · rintro rfl; exact finRotate_last
  have hG : ∀ a b, bil (companion R) (braidRun (companion R) m simple a)
      (braidRun (companion R) m simple b) = companion (relabel r R) a b := by
    intro a b
    rw [braidRun_last hR, braidRun_last hR, ← hrot, transpose_colMat_mul_mul_apply]
  have hLHS : ∀ a b, companion (relabel r R) a b =
      if a = b then 1 else if a < b then -R (r a) (r b) else 0 := by
    intro a b; simp only [companion, relabel_apply]
  ext a b
  simp only [gramSeq, braidRho, Function.update_apply]
  have hRHS : companion (relabel r (mutate 0 R)) a b =
      if a = b then 1 else if a < b then -mutate 0 R (r a) (r b) else 0 := by
    simp only [companion, relabel_apply]
  rw [hRHS]
  simp only [mutate_zero_of_upper hR hup, hr0]
  by_cases ha : a = Fin.last m <;> by_cases hb : b = Fin.last m
  · subst ha; subst hb
    simp only [if_true, bil_neg_l, bil_neg_r, neg_neg, hG, hLHS]
  · subst ha
    have hne : Fin.last m ≠ b := Ne.symm hb
    have hnlt : ¬ Fin.last m < b := not_lt.2 (Fin.le_last b)
    simp only [if_true, hb, if_false, bil_neg_l, hG, hLHS, hne, hnlt, neg_zero]
  · subst hb
    have hlt : a < Fin.last m := lt_of_le_of_ne (Fin.le_last a) ha
    simp only [if_true, ha, if_false, bil_neg_r, hG, hLHS, hlt, or_true, neg_neg]
  · simp only [ha, hb, if_false, hG, hLHS, or_self]

/-- The source reflection of an upper labelled quiver, listed in the order `1, …, n-1, 0`, is upper
labelled. -/
theorem upper_rot_mutate_zero {m : ℕ} {R : Mat (m + 1)} (hR : IsSkew R) (hup : UpperLabelled R) :
    UpperLabelled (relabel (finRotate (m + 1)) (mutate 0 R)) := by
  intro a b hab
  set r := finRotate (m + 1)
  have ha : a ≠ Fin.last m := fun h => by rw [h] at hab; exact absurd hab (not_lt.2 (Fin.le_last b))
  have hra : (r a).val = a.val + 1 := coe_finRotate_of_ne_last ha
  rw [relabel_apply, mutate_zero_of_upper hR hup]
  have hra0 : r a ≠ 0 := by
    intro h; have h' := congrArg Fin.val h; rw [hra] at h'; simp at h'
  by_cases hb : b = Fin.last m
  · have hrb : r b = 0 := by rw [hb]; exact finRotate_last
    rw [if_pos (Or.inr hrb), hrb]
    have := hup 0 (r a) (Fin.pos_of_ne_zero hra0); have := hR 0 (r a); omega
  · have hrb : (r b).val = b.val + 1 := coe_finRotate_of_ne_last hb
    have hrb0 : r b ≠ 0 := by
      intro h; have h' := congrArg Fin.val h; rw [hrb] at h'; simp at h'
    rw [if_neg (by simp [hra0, hrb0])]
    exact hup _ _ (by rw [Fin.lt_def, hra, hrb]; exact Nat.add_lt_add_right hab 1)

end QuiverMutation
