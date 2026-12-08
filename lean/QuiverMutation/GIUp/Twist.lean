import QuiverMutation.CKFin.Flip
import QuiverMutation.Inv.Subdivision

/-!
# Twists: the bookkeeping of sink/source reflections

Sink/source reflections never change the underlying weighted graph; they only reverse arrows. After any sequence
of reflections from `R` to `M`, there is a *push count* `p : Fin n → ℤ` (reflections at sources counted `+1`,
at sinks `-1`) such that an arrow `x → y` of `R` is kept when `p x = p y` and reversed when `p x = p y + 1`
(`Tw R M p`, `tw_of_reflTransGen`).

**Uniqueness of rooted forms** (`eq_of_tw`; cf. Pretzel, *On reorienting graphs by pushing down maximal vertices*,
Order 3 (1986), and Gioan, European J. Combin. 28 (2007), on flip classes of orientations; the proof here is
self-contained): if `O₁` is acyclic and `O₂` is reached from it by reflections, and in both quivers `v` is the only possible source, then `O₁ = O₂`. Proof: along arrows of `O₁` the push count
does not increase, so it is maximal at `v` (every vertex is reached from the only source); a vertex of minimal
push count and minimal rank is a source of `O₂`, hence equal to `v`; so `p` is constant and nothing was reversed.

Reflections preserve acyclicity (`ranked_of_reflTransGen`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix CKFin

variable {n : ℕ}

/-- `u` is a source: every entry of row `u` is `≥ 0` (all arrows at `u` leave `u`). -/
def IsSource (M : Mat n) (u : Fin n) : Prop := ∀ j, 0 ≤ M u j

instance (M : Mat n) (u : Fin n) : Decidable (IsSource M u) := by unfold IsSource; infer_instance

/-- **The twist relation.** Zero entries of `R` stay zero; an arrow `x → y` of `R` is kept if `p x = p y` and
reversed if `p x = p y + 1`. -/
def Tw (R M : Mat n) (p : Fin n → ℤ) : Prop :=
  ∀ x y, (R x y = 0 → M x y = 0) ∧
    (0 < R x y → (p x = p y ∧ M x y = R x y) ∨ (p x = p y + 1 ∧ M x y = -R x y))

lemma tw_refl (R : Mat n) : Tw R R 0 := fun _ _ => ⟨id, fun _ => Or.inl ⟨rfl, rfl⟩⟩

lemma skew_diag {M : Mat n} (hM : IsSkew M) (k : Fin n) : M k k = 0 := by
  have := hM k k; omega

lemma flip_left {M : Mat n} {k y : Fin n} (hy : y ≠ k) : flipAcross {k} M k y = -M k y := by
  simp [flipAcross_apply, hy]

lemma flip_right {M : Mat n} {k x : Fin n} (hx : x ≠ k) : flipAcross {k} M x k = -M x k := by
  simp [flipAcross_apply, hx]

lemma flip_other {M : Mat n} {k x y : Fin n} (hx : x ≠ k) (hy : y ≠ k) : flipAcross {k} M x y = M x y := by
  simp [flipAcross_apply, hx, hy]

/-- A reflection at a source `k` adds `1` to the push count of `k`. -/
lemma tw_source {R M : Mat n} (hR : IsSkew R) (hM : IsSkew M) {p : Fin n → ℤ} (h : Tw R M p) {k : Fin n}
    (hk : IsSource M k) : Tw R (mutate k M) (fun x => if x = k then p x + 1 else p x) := by
  rw [mutate_eq_flipAcross hM (Or.inl hk)]
  intro x y
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · simp only [flipAcross_apply, (h x y).1 h0, neg_zero, ite_self]
  · beta_reduce
    by_cases hx : x = k <;> by_cases hy : y = k
    · rw [hx, hy, skew_diag hR] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [hx] at hpos ⊢
      rw [flip_left hy, if_pos rfl, if_neg hy]
      rcases (h k y).2 hpos with ⟨e1, e2⟩ | ⟨-, e2⟩
      · right; exact ⟨by omega, by rw [e2]⟩
      · have := hk y; omega
    · rw [hy] at hpos ⊢
      rw [flip_right hx, if_neg hx, if_pos rfl]
      rcases (h x k).2 hpos with ⟨-, e2⟩ | ⟨e1, e2⟩
      · have h1 := hk x; have h2 := hM k x; omega
      · left; exact ⟨by omega, by rw [e2, neg_neg]⟩
    · rw [flip_other hx hy, if_neg hx, if_neg hy]
      exact (h x y).2 hpos

/-- A reflection at a sink `k` subtracts `1` from the push count of `k`. -/
lemma tw_sink {R M : Mat n} (hR : IsSkew R) (hM : IsSkew M) {p : Fin n → ℤ} (h : Tw R M p) {k : Fin n}
    (hk : ∀ j, M k j ≤ 0) : Tw R (mutate k M) (fun x => if x = k then p x - 1 else p x) := by
  rw [mutate_eq_flipAcross hM (Or.inr hk)]
  intro x y
  refine ⟨fun h0 => ?_, fun hpos => ?_⟩
  · simp only [flipAcross_apply, (h x y).1 h0, neg_zero, ite_self]
  · beta_reduce
    by_cases hx : x = k <;> by_cases hy : y = k
    · rw [hx, hy, skew_diag hR] at hpos; exact absurd hpos (lt_irrefl 0)
    · rw [hx] at hpos ⊢
      rw [flip_left hy, if_pos rfl, if_neg hy]
      rcases (h k y).2 hpos with ⟨-, e2⟩ | ⟨e1, e2⟩
      · have := hk y; omega
      · left; exact ⟨by omega, by rw [e2, neg_neg]⟩
    · rw [hy] at hpos ⊢
      rw [flip_right hx, if_neg hx, if_pos rfl]
      rcases (h x k).2 hpos with ⟨e1, e2⟩ | ⟨-, e2⟩
      · right; exact ⟨by omega, by rw [e2]⟩
      · have h1 := hk x; have h2 := hM k x; omega
    · rw [flip_other hx hy, if_neg hx, if_neg hy]
      exact (h x y).2 hpos

/-- Skewness is preserved by reflections. -/
lemma isSkew_of_reflTransGen {B B' : Mat n} (hB : IsSkew B) (h : Relation.ReflTransGen ReflStep B B') :
    IsSkew B' := (Inv.reflTransGen_abs hB h).1

/-- **Every reflection sequence is a twist.** -/
theorem tw_of_reflTransGen {R M : Mat n} (hR : IsSkew R) (h : Relation.ReflTransGen ReflStep R M) :
    ∃ p, Tw R M p := by
  induction h with
  | refl => exact ⟨0, tw_refl R⟩
  | @tail M M' hRM hstep ih =>
    obtain ⟨p, hp⟩ := ih
    have hM := isSkew_of_reflTransGen hR hRM
    obtain ⟨k, hk, rfl⟩ := hstep
    rcases hk with hk | hk
    · exact ⟨_, tw_source hR hM hp hk⟩
    · exact ⟨_, tw_sink hR hM hp hk⟩

/-- **Uniqueness of the rooted form** (cf. Pretzel 1986, Gioan 2007). If `O₁` is acyclic, `O₂` is a twist of
`O₁`, and `v` is the only possible source of `O₁` and of `O₂`, then `O₁ = O₂`. -/
theorem eq_of_tw {O1 O2 : Mat n} (h1 : IsSkew O1) (h2 : IsSkew O2) (hR : Ranked O1) {p : Fin n → ℤ}
    (htw : Tw O1 O2 p) {v : Fin n} (hs1 : ∀ u, IsSource O1 u → u = v) (hs2 : ∀ u, IsSource O2 u → u = v) :
    O1 = O2 := by
  obtain ⟨r, -, hrO⟩ := hR
  -- (a) the push count is maximal at `v`
  have ha : ∀ N, ∀ x, r x = N → p x ≤ p v := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro x hx
    by_cases hsrc : IsSource O1 x
    · rw [hs1 x hsrc]
    · simp only [IsSource, not_forall, not_le] at hsrc
      obtain ⟨j, hj⟩ := hsrc
      have hjx : 0 < O1 j x := by have := h1 x j; omega
      have hr := hrO j x hjx
      have hpj := ih (r j) (by omega) j rfl
      rcases (htw j x).2 hjx with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  have hmax : ∀ x, p x ≤ p v := fun x => ha _ x rfl
  -- (b) a vertex of minimal push count and minimal rank is a source of `O₂`
  obtain ⟨x0, -, hx0⟩ := Finset.univ.exists_min_image p ⟨v, Finset.mem_univ v⟩
  set S := Finset.univ.filter fun x => p x = p x0 with hS
  obtain ⟨s, hsS, hsmin⟩ := S.exists_min_image r ⟨x0, by simp [hS]⟩
  have hps : p s = p x0 := (Finset.mem_filter.1 hsS).2
  have hsrc : IsSource O2 s := by
    intro j
    rcases lt_trichotomy (O1 s j) 0 with hneg | hzero | hpos
    · have hjs : 0 < O1 j s := by have := h1 s j; omega
      rcases (htw j s).2 hjs with ⟨e, -⟩ | ⟨-, e⟩
      · have hjS : j ∈ S := by simp [hS]; omega
        have := hsmin j hjS
        have := hrO j s hjs
        omega
      · have := h2 s j; omega
    · rw [(htw s j).1 hzero]
    · rcases (htw s j).2 hpos with ⟨-, e⟩ | ⟨e, -⟩
      · omega
      · have := hx0 j (Finset.mem_univ j); omega
  have hsv := hs2 s hsrc
  subst hsv
  have hconst : ∀ x, p x = p s := fun x => le_antisymm (hmax x) (hps ▸ hx0 x (Finset.mem_univ x))
  -- (c) nothing was reversed
  ext x y
  rcases lt_trichotomy (O1 x y) 0 with hneg | hzero | hpos
  · have hyx : 0 < O1 y x := by have := h1 x y; omega
    rcases (htw y x).2 hyx with ⟨-, e⟩ | ⟨e, -⟩
    · have := h1 x y; have := h2 x y; omega
    · have := hconst x; have := hconst y; omega
  · rw [hzero, (htw x y).1 hzero]
  · rcases (htw x y).2 hpos with ⟨-, e⟩ | ⟨e, -⟩
    · exact e.symm
    · have := hconst x; have := hconst y; omega

/-! ### Reflections preserve acyclicity -/

lemma ranked_mutate_source {M : Mat n} (hM : IsSkew M) (hR : Ranked M) {k : Fin n} (hk : IsSource M k) :
    Ranked (mutate k M) := by
  obtain ⟨r, hr, hrM⟩ := hR
  set N := Finset.univ.sup r
  have hN : ∀ i, r i ≤ N := fun i => Finset.le_sup (f := r) (Finset.mem_univ i)
  refine ⟨fun i => if i = k then N + 1 else r i, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · simp only [hi, hj, if_true, if_false] at hij; have := hN j; omega
    · simp only [hi, hj, if_true, if_false] at hij; have := hN i; omega
    · simp only [hi, hj, if_false] at hij; exact hr hij
  · intro i j hij
    rw [mutate_eq_flipAcross hM (Or.inl hk), flipAcross_apply] at hij
    simp only [Finset.mem_singleton] at hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj, skew_diag hM] at hij; simp at hij
    · rw [if_neg (by tauto), hi] at hij; have := hk j; omega
    · simp only [hi, hj, if_true, if_false]; have := hN i; omega
    · rw [if_pos (by tauto)] at hij
      simp only [hi, hj, if_false]; exact hrM i j hij

lemma ranked_mutate_sink {M : Mat n} (hM : IsSkew M) (hR : Ranked M) {k : Fin n} (hk : ∀ j, M k j ≤ 0) :
    Ranked (mutate k M) := by
  obtain ⟨r, hr, hrM⟩ := hR
  refine ⟨fun i => if i = k then 0 else r i + 1, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj]
    · simp only [hi, hj, if_true, if_false] at hij; omega
    · simp only [hi, hj, if_true, if_false] at hij; omega
    · simp only [hi, hj, if_false] at hij; exact hr (by omega)
  · intro i j hij
    rw [mutate_eq_flipAcross hM (Or.inr hk), flipAcross_apply] at hij
    simp only [Finset.mem_singleton] at hij
    by_cases hi : i = k <;> by_cases hj : j = k
    · rw [hi, hj, skew_diag hM] at hij; simp at hij
    · simp [hi, hj]
    · rw [if_neg (by tauto), hj] at hij; have := hk i; have := hM k i; omega
    · rw [if_pos (by tauto)] at hij
      simp only [hi, hj, if_false]; have := hrM i j hij; omega

/-- **Reflections preserve acyclicity.** -/
theorem ranked_of_reflTransGen {B B' : Mat n} (hB : IsSkew B) (hR : Ranked B)
    (h : Relation.ReflTransGen ReflStep B B') : Ranked B' := by
  induction h with
  | refl => exact hR
  | @tail M M' hBM hstep ih =>
    have hM := isSkew_of_reflTransGen hB hBM
    obtain ⟨k, hk, rfl⟩ := hstep
    rcases hk with hk | hk
    · exact ranked_mutate_source hM ih hk
    · exact ranked_mutate_sink hM ih hk

end GIUp

end QuiverMutation
