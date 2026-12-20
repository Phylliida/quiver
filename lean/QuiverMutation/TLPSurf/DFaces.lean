import QuiverMutation.TLPSurf.DFlip

/-!
# Faces of tagged triangulations: translation and uniqueness (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees".

* `sits_add`, `edgeL_add`, `isFace_add`, `fw_add`: translation by `n` inside the window.
* `normF`: the translate of a face with lowest vertex `< n`; `mem_faceSet_normF`, `fw_normF`.
* `face_ac`, `face_bd`: the faces containing a diagonal of a quadrilateral are the two triangles of
  the quadrilateral on that diagonal.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ} {T : Fin m → DArc}

/-- Translation of a face. -/
def fadd (F : ℕ × ℕ × Option ℕ) (t : ℕ) : ℕ × ℕ × Option ℕ := (F.1 + t, F.2.1 + t, F.2.2.map (· + t))

lemma fadd_fadd (F : ℕ × ℕ × Option ℕ) (s t : ℕ) : fadd (fadd F s) t = fadd F (s + t) := by
  obtain ⟨u, v, w⟩ := F
  unfold fadd
  rcases w with _ | w <;> simp <;> omega

lemma fadd_zero (F : ℕ × ℕ × Option ℕ) : fadd F 0 = F := by
  obtain ⟨u, v, w⟩ := F; unfold fadd; rcases w <;> simp

variable (hT : IsDTri n T)
include hT

lemma sits_add {i : Fin m} {u : ℕ} {w : Option ℕ} (hu : u < 4 * n) :
    Sits n T i (u + n, w.map (· + n)) ↔ Sits n T i (u, w) := by
  have ci := valid_coord hT i
  constructor
  · rintro ⟨s, hs, h⟩
    unfold Sh at hs
    by_cases hc : SpokeLab n T (T i)
    · rw [lift_of_spoke hc] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨s - n, by unfold Sh; omega, ?_⟩
      rw [lift_of_spoke hc]
      rcases w with _ | w
      · simp only [Prod.mk.injEq, and_true]; omega
      · simp at h
    · rw [lift_of_fin hc] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨s - n, by unfold Sh; omega, ?_⟩
      rw [lift_of_fin hc]
      rcases w with _ | w
      · simp at h
      · simp only [Option.map_some, Option.some.injEq] at h
        simp only [Prod.mk.injEq, Option.some.injEq]; omega
  · rintro ⟨s, hs, h⟩
    unfold Sh at hs
    by_cases hc : SpokeLab n T (T i)
    · rw [lift_of_spoke hc] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨s + n, by unfold Sh; omega, ?_⟩
      rw [lift_of_spoke hc]
      rcases w with _ | w
      · simp only [Option.map_none, Prod.mk.injEq, and_true]; omega
      · simp at h
    · rw [lift_of_fin hc] at h
      simp only [Prod.mk.injEq] at h
      refine ⟨s + n, by unfold Sh; omega, ?_⟩
      rw [lift_of_fin hc]
      rcases w with _ | w
      · simp at h
      · simp only [Option.some.injEq] at h
        simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq]; omega

lemma edgeL_add {u : ℕ} {w : Option ℕ} (hu : u < 4 * n) :
    EdgeL n T (u + n, w.map (· + n)) ↔ EdgeL n T (u, w) := by
  unfold EdgeL
  simp only [sits_add hT hu]
  rcases w with _ | w
  · simp
  · simp only [Option.map_some, Option.some.injEq]
    constructor <;> rintro (h | h) <;> first | (left; omega) | (right; exact h)

lemma isFace_add {F : ℕ × ℕ × Option ℕ} (hv : F.2.1 < 4 * n) :
    IsFace n T (fadd F n) ↔ IsFace n T F := by
  obtain ⟨u, v, w⟩ := F
  simp only at hv
  unfold IsFace fadd
  simp only
  by_cases huv : u < v
  · have e1 := edgeL_add hT (u := u) (w := some v) (by omega)
    have e2 := edgeL_add hT (u := u) (w := w) (by omega)
    have e3 := edgeL_add hT (u := v) (w := w) hv
    simp only [Option.map_some] at e1
    rw [e1, e2, e3]
    have hw : (∀ w', Option.map (fun x => x + n) w = some w' → v + n < w') ↔
        (∀ w', w = some w' → v < w') := by
      rcases w with _ | w
      · simp
      · simp
    rw [hw]
    constructor
    · rintro ⟨-, h⟩; exact ⟨huv, h⟩
    · rintro ⟨-, h⟩; exact ⟨by omega, h⟩
  · constructor
    · rintro ⟨h, -⟩; omega
    · rintro ⟨h, -⟩; omega

lemma fw_add {F : ℕ × ℕ × Option ℕ} (hF : F.1 < F.2.1) (hv : F.2.1 < 4 * n) (i j : Fin m) :
    fw n T (fadd F n) i j = fw n T F i j := by
  obtain ⟨u, v, w⟩ := F
  simp only at hv hF
  unfold fw fadd
  simp only
  have e1 := sits_add hT (i := i) (u := u) (w := some v) (by omega)
  have e2 := sits_add hT (i := i) (u := u) (w := w) (by omega)
  have e3 := sits_add hT (i := i) (u := v) (w := w) hv
  have e1' := sits_add hT (i := j) (u := u) (w := some v) (by omega)
  have e2' := sits_add hT (i := j) (u := u) (w := w) (by omega)
  have e3' := sits_add hT (i := j) (u := v) (w := w) hv
  simp only [Option.map_some] at e1 e1'
  rw [e1, e2, e3, e1', e2', e3']

/-- Translation by `t ∈ {0, n, …, 4n}` (iterating `isFace_add`, `fw_add`). -/
lemma fadd_mul_iff {F : ℕ × ℕ × Option ℕ} (hF : F.1 < F.2.1) {j : ℕ} (hj : j ≤ 4)
    (hv : F.2.1 + j * n < 5 * n) :
    (IsFace n T (fadd F (j * n)) ↔ IsFace n T F) ∧ ∀ i i', fw n T (fadd F (j * n)) i i' = fw n T F i i' := by
  induction j with
  | zero => simp [fadd_zero]
  | succ j ih =>
    have e : fadd F ((j + 1) * n) = fadd (fadd F (j * n)) n := by rw [fadd_fadd]; ring_nf
    have hv' : (fadd F (j * n)).2.1 < 4 * n := by unfold fadd; simp only; nlinarith
    have hF' : (fadd F (j * n)).1 < (fadd F (j * n)).2.1 := by unfold fadd; simp only; omega
    obtain ⟨ih1, ih2⟩ := ih (by omega) (by nlinarith)
    rw [e, isFace_add hT hv', ih1]
    exact ⟨Iff.rfl, fun i i' => by rw [fw_add hT hF' hv', ih2]⟩

omit hT in
/-- The translation amount normalizing a lowest vertex `u < 5n` into `[0, n)`. -/
def normT (n u : ℕ) : ℕ :=
  if u < n then 0 else if u < 2 * n then n else if u < 3 * n then 2 * n else if u < 4 * n then 3 * n
  else 4 * n

omit hT in
lemma normT_spec {u : ℕ} (hu : u < 5 * n) :
    ∃ j, j ≤ 4 ∧ normT n u = j * n ∧ j * n ≤ u ∧ u < j * n + n := by
  unfold normT
  split_ifs
  · exact ⟨0, by omega, by ring, by omega, by omega⟩
  · exact ⟨1, by omega, by ring, by omega, by omega⟩
  · exact ⟨2, by omega, by ring, by omega, by omega⟩
  · exact ⟨3, by omega, by ring, by omega, by omega⟩
  · exact ⟨4, by omega, by ring, by omega, by omega⟩

/-! ### Faces on the diagonals of a quadrilateral -/

/-- **The faces on the diagonal `ac`** of a quadrilateral are `(a, b, c)` and `(a, c, d)`. -/
theorem face_ac {a b c : ℕ} {d : Option ℕ} (hq : QuadD n T a b c d) {F : ℕ × ℕ × Option ℕ}
    (hF : IsFace n T F)
    (hs : (F.1 = a ∧ F.2.1 = c) ∨ (F.1 = a ∧ F.2.2 = some c) ∨ (F.2.1 = a ∧ F.2.2 = some c)) :
    F = (a, b, some c) ∨ F = (a, c, d) := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  obtain ⟨u, v, w⟩ := F
  obtain ⟨f1, f2, euv, euw, evw⟩ := hF
  simp only at f1 f2 euv euw evw hs ⊢
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(a, c, w)`
    right
    rcases d with _ | d' <;> rcases w with _ | w'
    · rfl
    · exfalso; have := f2 w' rfl
      have := noncross_spoke hT ecd euw; omega
    · exfalso; have := h3 d' rfl
      have := noncross_spoke hT evw ead; omega
    · have := f2 w' rfl; have := h3 d' rfl
      have c1 := noncross_fin hT euw ecd
      have c2 := noncross_fin hT ead evw
      simp only [Prod.mk.injEq, Option.some.injEq, true_and]; omega
  · -- `(a, v, c)`
    left
    have := f2 c rfl
    have c1 := noncross_fin hT euv ebc
    have c2 := noncross_fin hT eab evw
    simp only [Prod.mk.injEq, true_and, and_true]; omega
  · -- `(u, a, c)`: impossible
    exfalso
    rcases d with _ | d'
    · have := noncross_spoke hT ead euw; omega
    · have := h3 d' rfl
      have := noncross_fin hT euw ead; omega

/-- **The faces on the diagonal `bd`** of a quadrilateral are `(a, b, d)` and `(b, c, d)`. -/
theorem face_bd {a b c : ℕ} {d : Option ℕ} (hq : QuadD n T a b c d) {F : ℕ × ℕ × Option ℕ}
    (hF : IsFace n T F)
    (hs : (F.1 = b ∧ some F.2.1 = d) ∨ (F.1 = b ∧ F.2.2 = d) ∨ (F.2.1 = b ∧ F.2.2 = d)) :
    F = (a, b, d) ∨ F = (b, c, d) := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  obtain ⟨u, v, w⟩ := F
  obtain ⟨f1, f2, euv, euw, evw⟩ := hF
  simp only at f1 f2 euv euw evw hs ⊢
  rcases hs with ⟨rfl, hd⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- `(b, d, w)`: impossible
    exfalso
    subst hd
    have := h3 v rfl
    rcases w with _ | w'
    · have := noncross_spoke hT euw ead; omega
    · have := f2 w' rfl
      have := noncross_fin hT ead euw; omega
  · -- `(b, v, d)`
    right
    simp only [Prod.mk.injEq, true_and, and_true]
    rcases w with _ | w'
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := noncross_spoke hT evw ebc; omega
      · have := noncross_spoke hT ecd euv; omega
    · have := f2 w' rfl; have := h3 w' rfl
      have c1 := noncross_fin hT euv ecd
      have c2 := noncross_fin hT ebc evw
      omega
  · -- `(u, b, d)`
    left
    simp only [Prod.mk.injEq, and_true]
    rcases w with _ | w'
    · by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := noncross_spoke hT ead euv; omega
      · have := noncross_spoke hT euw eab; omega
    · have := f2 w' rfl; have := h3 w' rfl
      have c1 := noncross_fin hT euv ead
      have c2 := noncross_fin hT eab euw
      omega

/-! ### Normal forms of faces -/

omit hT in
lemma normT_cases {u : ℕ} (hu : u < 5 * n) :
    (normT n u = 0 ∨ normT n u = n ∨ normT n u = 2 * n ∨ normT n u = 3 * n ∨ normT n u = 4 * n) ∧
      normT n u ≤ u ∧ u < normT n u + n := by
  unfold normT; split_ifs <;> omega

omit hT in
/-- The normalized translate of a face. -/
def normF (n : ℕ) (F : ℕ × ℕ × Option ℕ) : ℕ × ℕ × Option ℕ :=
  (F.1 - normT n F.1, F.2.1 - normT n F.1, F.2.2.map (· - normT n F.1))

/-- A face (lowest vertex `< 4n`, span `≤ n`) has its normal form in `faceSet`, with the same
arrows. -/
lemma normF_mem {F : ℕ × ℕ × Option ℕ} (hF : IsFace n T F) (hu : F.1 < 4 * n)
    (hspan : F.2.1 ≤ F.1 + n) (hw : ∀ w, F.2.2 = some w → w ≤ F.1 + n) :
    normF n F ∈ faceSet n T ∧ ∀ i j, fw n T (normF n F) i j = fw n T F i j := by
  obtain ⟨u, v, w⟩ := F
  simp only at hu hspan hw
  obtain ⟨ht, ht1, ht2⟩ := normT_cases (n := n) (u := u) (by omega)
  have h1 := hF.1
  simp only at h1
  obtain ⟨j, hj, hjn⟩ : ∃ j, j ≤ 4 ∧ normT n u = j * n := by
    rcases ht with h | h | h | h | h
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨4, by omega, by omega⟩
  have hG : fadd (normF n (u, v, w)) (j * n) = (u, v, w) := by
    rw [← hjn]
    unfold fadd normF
    simp only
    have hv : normT n u ≤ v := by omega
    rcases w with _ | w
    · simp only [Option.map_none, Prod.mk.injEq, and_true]
      exact ⟨Nat.sub_add_cancel ht1, Nat.sub_add_cancel hv⟩
    · have : v < w := hF.2.1 w rfl
      have hw' : normT n u ≤ w := by omega
      simp only [Option.map_some, Prod.mk.injEq, Option.some.injEq]
      exact ⟨Nat.sub_add_cancel ht1, Nat.sub_add_cancel hv, Nat.sub_add_cancel hw'⟩
  have hlt : (normF n (u, v, w)).1 < (normF n (u, v, w)).2.1 := by
    unfold normF; simp only; omega
  obtain ⟨e1, e2⟩ := fadd_mul_iff hT hlt (j := j) hj (by unfold normF; simp only; omega)
  rw [hG] at e1 e2
  refine ⟨?_, fun i i' => (e2 i i').symm⟩
  unfold faceSet faceBox
  rw [Finset.mem_filter]
  refine ⟨?_, e1.1 hF⟩
  unfold normF
  simp only [Finset.mem_product, Finset.mem_range]
  refine ⟨by omega, by omega, ?_⟩
  rcases w with _ | w
  · simp
  · have := hw w rfl
    simp only [Option.map_some]
    rw [Finset.mem_insertNone]
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', Finset.mem_range]; omega

omit hT in
/-- A normalized face translated by `t ∈ {0, …, 4n}` has the translate's normal form. -/
lemma eq_normF {F G : ℕ × ℕ × Option ℕ} (hF : F.1 < n)
    {t : ℕ} (ht : t = 0 ∨ t = n ∨ t = 2 * n ∨ t = 3 * n ∨ t = 4 * n)
    (h : fadd F t = G) : F = normF n G := by
  subst h
  obtain ⟨u, v, w⟩ := F
  simp only at hF
  obtain ⟨hc, h1, h2⟩ := normT_cases (n := n) (u := u + t) (by omega)
  have e : normT n (u + t) = t := by omega
  unfold normF fadd
  simp only [e]
  rcases w with _ | w
  · simp
  · simp

/-- A face of `faceSet` translated by `t ∈ {0, …, 3n}` is a face. -/
lemma isFace_fadd_of_mem {F : ℕ × ℕ × Option ℕ} (hF : F ∈ faceSet n T)
    {t : ℕ} (ht : t = 0 ∨ t = n ∨ t = 2 * n ∨ t = 3 * n) :
    IsFace n T (fadd F t) ∧ ∀ i j, fw n T (fadd F t) i j = fw n T F i j := by
  unfold faceSet faceBox at hF
  rw [Finset.mem_filter] at hF
  obtain ⟨hb, hf⟩ := hF
  simp only [Finset.mem_product, Finset.mem_range] at hb
  obtain ⟨j, hj, hjn⟩ : ∃ j, j ≤ 4 ∧ t = j * n := by
    rcases ht with h | h | h | h
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨3, by omega, by omega⟩
  subst hjn
  obtain ⟨e1, e2⟩ := fadd_mul_iff hT hf.1 hj (by
    rcases ht with h | h | h | h <;> nlinarith [hb.2.1])
  exact ⟨e1.2 hf, e2⟩

end QuiverMutation.TLP.Punctured
