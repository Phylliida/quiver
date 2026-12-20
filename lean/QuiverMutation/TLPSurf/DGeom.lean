import QuiverMutation.TLPSurf.DMat

/-!
# Geometry of tagged triangulations in the periodic picture (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees".

Lifted chords live in the window `[0, 3n)` (lifts by `0, n, 2n`).

* `sits_fin`, `sits_spoke`: the lifts a label sits on.
* `folded_rad`: in the folded form at `a` every radius is at `a`.
* `noncross_fin`, `noncross_spoke`: edges do not cross (finite chords do not interleave, no spoke
  ends strictly inside a finite edge).
* `edgeL_add`, `edgeL_sub`: translation by `n`.
* `edge_of_free`: a chord of length `2 … n-1` crossed by no edge and containing no spoke end is an
  edge (maximality).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ} {T : Fin m → DArc}

/-- The label sits on spokes (a radius in the spoke form). -/
def SpokeLab (n : ℕ) (T : Fin m → DArc) (x : DArc) : Prop := IsRad n x ∧ ¬ IsFolded n T

lemma lift_of_spoke {x : DArc} (h : SpokeLab n T x) (s : ℕ) : lift n T x s = (x.a + s, none) := by
  unfold lift; exact if_pos h

lemma lift_of_fin {x : DArc} (h : ¬ SpokeLab n T x) (s : ℕ) :
    lift n T x s = (x.a + s, some (x.b + s)) := by
  unfold lift; exact if_neg h

lemma sits_fin {i : Fin m} {u v : ℕ} (h : Sits n T i (u, some v)) :
    ¬ SpokeLab n T (T i) ∧ ∃ s, Sh n s ∧ u = (T i).a + s ∧ v = (T i).b + s := by
  obtain ⟨s, hs, h⟩ := h
  by_cases hc : SpokeLab n T (T i)
  · rw [lift_of_spoke hc] at h; simp at h
  · rw [lift_of_fin hc] at h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact ⟨hc, s, hs, h.1.symm, h.2.symm⟩

lemma sits_spoke {i : Fin m} {u : ℕ} (h : Sits n T i (u, none)) :
    SpokeLab n T (T i) ∧ ∃ s, Sh n s ∧ u = (T i).a + s := by
  obtain ⟨s, hs, h⟩ := h
  by_cases hc : SpokeLab n T (T i)
  · rw [lift_of_spoke hc] at h
    simp only [Prod.mk.injEq] at h
    exact ⟨hc, s, hs, h.1.symm⟩
  · rw [lift_of_fin hc] at h; simp at h

lemma sits_of_fin {i : Fin m} (hc : ¬ SpokeLab n T (T i)) {s : ℕ} (hs : Sh n s) :
    Sits n T i ((T i).a + s, some ((T i).b + s)) := ⟨s, hs, lift_of_fin hc s⟩

lemma sits_of_spoke {i : Fin m} (hc : SpokeLab n T (T i)) {s : ℕ} (hs : Sh n s) :
    Sits n T i ((T i).a + s, none) := ⟨s, hs, lift_of_spoke hc s⟩

variable (hT : IsDTri n T)
include hT

/-- In the folded form at `a` every radius is at `a`. -/
lemma folded_rad {a : ℕ} (hF : Folded n T a) {i : Fin m} (hi : IsRad n (T i)) : (T i).a = a := by
  by_contra hne
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hF
  have hj' : IsRad n (T j) := by rw [hj]; rfl
  have hk' : IsRad n (T k) := by rw [hk]; rfl
  have e1 := rad_tag_eq hT hi hj' (by rw [hj]; exact hne)
  have e2 := rad_tag_eq hT hi hk' (by rw [hk]; exact hne)
  rw [hj] at e1; rw [hk] at e2
  rw [e1] at e2; exact Bool.false_ne_true e2

/-- Coordinates of a valid arc. -/
lemma valid_coord (i : Fin m) :
    (T i).a < n ∧ (T i).a < (T i).b ∧ (T i).b ≤ (T i).a + n ∧
      ((T i).b = (T i).a + n ↔ IsRad n (T i)) ∧ (¬ IsRad n (T i) → (T i).a + 2 ≤ (T i).b) := by
  have := hT.valid i
  unfold DValid at this; unfold IsRad
  omega

/-- Two finite lifts of labels do not interleave (relative translation `0` or `n`). -/
lemma noncross_base {i j : Fin m} (hi : ¬ SpokeLab n T (T i)) (hj : ¬ SpokeLab n T (T j)) :
    ¬ ((T i).a < (T j).a ∧ (T j).a < (T i).b ∧ (T i).b < (T j).b) ∧
    ¬ ((T i).a < (T j).a + n ∧ (T j).a + n < (T i).b ∧ (T i).b < (T j).b + n) := by
  have ci := valid_coord hT i
  have cj := valid_coord hT j
  have hc := hT.comp i j
  by_cases ri : IsRad n (T i) <;> by_cases rj : IsRad n (T j)
  · -- both radii, folded form, same point
    have hFi : IsFolded n T := by by_contra h; exact hi ⟨ri, h⟩
    obtain ⟨a, ha⟩ := hFi
    have e1 := folded_rad hT ha ri
    have e2 := folded_rad hT ha rj
    have := ci.2.2.2.1.2 ri; have := cj.2.2.2.1.2 rj
    omega
  · have hin : ¬ Inside n (T i).a (T j) := fun h => hc (Or.inr (Or.inl ⟨ri, rj, h⟩))
    have := ci.2.2.2.1.2 ri; have := cj.2.2.2.2 rj
    unfold Inside at hin
    omega
  · have hin : ¬ Inside n (T j).a (T i) := fun h => hc (Or.inr (Or.inr (Or.inl ⟨ri, rj, h⟩)))
    have := cj.2.2.2.1.2 rj; have := ci.2.2.2.2 ri
    unfold Inside at hin
    omega
  · have hp : ¬ PCross n (T i) (T j) := fun h => hc (Or.inr (Or.inr (Or.inr ⟨ri, rj, h⟩)))
    have := ci.2.2.2.2 ri; have := cj.2.2.2.2 rj
    have : ¬ (T i).b = (T i).a + n := fun h => ri (ci.2.2.2.1.1 h)
    have : ¬ (T j).b = (T j).a + n := fun h => rj (cj.2.2.2.1.1 h)
    unfold PCross Cross at hp
    simp only at hp
    omega

/-- **Finite edges do not cross.** -/
theorem noncross_fin {u v u' v' : ℕ} (h : EdgeL n T (u, some v)) (h' : EdgeL n T (u', some v')) :
    ¬ (u < u' ∧ u' < v ∧ v < v') := by
  rcases h with h | ⟨i, hi⟩
  · simp only [Option.some.injEq] at h; omega
  rcases h' with h' | ⟨j, hj⟩
  · simp only [Option.some.injEq] at h'; omega
  obtain ⟨hi1, si, hsi, rfl, rfl⟩ := sits_fin hi
  obtain ⟨hj1, sj, hsj, rfl, rfl⟩ := sits_fin hj
  have := noncross_base hT hi1 hj1
  have ci := valid_coord hT i
  have cj := valid_coord hT j
  unfold Sh at hsi hsj
  omega

/-- **No spoke ends strictly inside a finite edge.** -/
theorem noncross_spoke {p u v : ℕ} (h : EdgeL n T (p, none)) (h' : EdgeL n T (u, some v)) :
    ¬ (u < p ∧ p < v) := by
  rcases h with h | ⟨i, hi⟩
  · simp at h
  obtain ⟨hi1, si, hsi, rfl⟩ := sits_spoke hi
  rcases h' with h' | ⟨j, hj⟩
  · simp only [Option.some.injEq] at h'; omega
  obtain ⟨hj1, sj, hsj, rfl, rfl⟩ := sits_fin hj
  have hc := hT.comp i j
  have ci := valid_coord hT i
  have cj := valid_coord hT j
  have rj : ¬ IsRad n (T j) := fun r => hj1 ⟨r, hi1.2⟩
  have hin : ¬ Inside n (T i).a (T j) := fun h => hc (Or.inr (Or.inl ⟨hi1.1, rj, h⟩))
  have := cj.2.2.2.2 rj
  have : ¬ (T j).b = (T j).a + n := fun h => rj (cj.2.2.2.1.1 h)
  unfold Inside at hin
  unfold Sh at hsi hsj
  omega

lemma EdgeL.fin_lt {u v : ℕ} (h : EdgeL n T (u, some v)) :
    u < v ∧ (u + 1 = v ∨ (u + 2 ≤ v ∧ v ≤ u + n)) := by
  rcases h with h | ⟨i, hi⟩
  · simp only [Option.some.injEq] at h; omega
  · obtain ⟨h1, s, hs, rfl, rfl⟩ := sits_fin hi
    have := valid_coord hT i
    omega

/-- Translation of finite edges by `n` (upwards). -/
lemma edgeF_add {u v : ℕ} (hu : u < 4 * n) (h : EdgeL n T (u, some v)) :
    EdgeL n T (u + n, some (v + n)) := by
  rcases h with h | ⟨i, hi⟩
  · left; simp only [Option.some.injEq] at h ⊢; omega
  · obtain ⟨h1, s, hs, rfl, rfl⟩ := sits_fin hi
    have := valid_coord hT i
    right; refine ⟨i, ?_⟩
    have := sits_of_fin h1 (s := s + n) (by unfold Sh at hs ⊢; omega)
    rwa [← add_assoc, ← add_assoc] at this

/-- Translation of finite edges by `n` (downwards). -/
lemma edgeF_sub {u v : ℕ} (hu : n ≤ u) (h : EdgeL n T (u, some v)) :
    EdgeL n T (u - n, some (v - n)) := by
  rcases h with h | ⟨i, hi⟩
  · left; simp only [Option.some.injEq] at h ⊢; omega
  · obtain ⟨h1, s, hs, rfl, rfl⟩ := sits_fin hi
    have := valid_coord hT i
    unfold Sh at hs
    right; refine ⟨i, ?_⟩
    have := sits_of_fin h1 (s := s - n) (by unfold Sh; omega)
    rwa [show (T i).a + (s - n) = (T i).a + s - n by omega,
      show (T i).b + (s - n) = (T i).b + s - n by omega] at this

lemma edgeS_add {p : ℕ} (hp : p < 4 * n) (h : EdgeL n T (p, none)) : EdgeL n T (p + n, none) := by
  rcases h with h | ⟨i, hi⟩
  · simp at h
  · obtain ⟨h1, s, hs, rfl⟩ := sits_spoke hi
    have := valid_coord hT i
    right; refine ⟨i, ?_⟩
    have := sits_of_spoke h1 (s := s + n) (by unfold Sh at hs ⊢; omega)
    rwa [← add_assoc] at this

lemma edgeS_sub {p : ℕ} (hp : n ≤ p) (h : EdgeL n T (p, none)) : EdgeL n T (p - n, none) := by
  rcases h with h | ⟨i, hi⟩
  · simp at h
  · obtain ⟨h1, s, hs, rfl⟩ := sits_spoke hi
    have := valid_coord hT i
    unfold Sh at hs
    right; refine ⟨i, ?_⟩
    have := sits_of_spoke h1 (s := s - n) (by unfold Sh; omega)
    rwa [show (T i).a + (s - n) = (T i).a + s - n by omega] at this

/-- **Maximality**: a chord `(u, v)` (`t ≤ u < t + n`, `t ∈ {n, 2n, 3n}`, length `2 … n-1`) crossed by
no finite edge and containing no spoke end is an edge. -/
theorem edge_of_free_t {t u v : ℕ} (ht : t = n ∨ t = 2 * n ∨ t = 3 * n) (hu : t ≤ u)
    (hu2 : u < t + n) (h2 : u + 2 ≤ v) (hv : v < u + n)
    (hcr : ∀ u' v', EdgeL n T (u', some v') →
      ¬ (u < u' ∧ u' < v ∧ v < v') ∧ ¬ (u' < u ∧ u < v' ∧ v' < v))
    (hsp : ∀ p, EdgeL n T (p, none) → ¬ (u < p ∧ p < v)) : EdgeL n T (u, some v) := by
  set z : DArc := ⟨u - t, v - t, false⟩ with hz
  have hzv : DValid n z := ⟨by simp [hz]; omega, Or.inl ⟨by simp [hz]; omega, by simp [hz]; omega, rfl⟩⟩
  have hzr : ¬ IsRad n z := by unfold IsRad; simp [hz]; omega
  obtain ⟨i, hi⟩ := hT.maximal z hzv (fun i hd => by
    have ci := valid_coord hT i
    unfold DIncomp at hd
    rcases hd with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, ri, hin⟩ | ⟨-, ri, hp⟩
    · exact hzr h
    · exact hzr h
    · unfold Inside at hin; simp only [hz] at hin
      have hab := ci.2.2.2.1.2 ri
      by_cases hs : SpokeLab n T (T i)
      · have e1 := hsp _ (Or.inr ⟨i, sits_of_spoke hs (s := t) (by unfold Sh; omega)⟩)
        have e2 := hsp _ (Or.inr ⟨i, sits_of_spoke hs (s := t + n) (by unfold Sh; omega)⟩)
        omega
      · have e0 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t - n) (by unfold Sh; omega)⟩)
        have e1 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t) (by unfold Sh; omega)⟩)
        have e2 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t + n) (by unfold Sh; omega)⟩)
        omega
    · have hs : ¬ SpokeLab n T (T i) := fun h => ri h.1
      have e0 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t - n) (by unfold Sh; omega)⟩)
      have e1 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t) (by unfold Sh; omega)⟩)
      have e2 := hcr _ _ (Or.inr ⟨i, sits_of_fin hs (s := t + n) (by unfold Sh; omega)⟩)
      have := ci.2.2.2.2 ri
      unfold PCross Cross at hp; simp only [hz] at hp
      omega)
  have hs : ¬ SpokeLab n T (T i) := fun h => hzr (hi ▸ h.1)
  right; refine ⟨i, ?_⟩
  have := sits_of_fin hs (s := t) (by unfold Sh; omega)
  rw [hi] at this; simp only [hz] at this
  rwa [show u - t + t = u by omega, show v - t + t = v by omega] at this

/-- `edge_of_free_t` in the window `n ≤ u < 4n`. -/
theorem edge_of_free {u v : ℕ} (hu : n ≤ u) (hu2 : u < 4 * n) (h2 : u + 2 ≤ v) (hv : v < u + n)
    (hcr : ∀ u' v', EdgeL n T (u', some v') →
      ¬ (u < u' ∧ u' < v ∧ v < v') ∧ ¬ (u' < u ∧ u < v' ∧ v' < v))
    (hsp : ∀ p, EdgeL n T (p, none) → ¬ (u < p ∧ p < v)) : EdgeL n T (u, some v) := by
  by_cases h1 : u < 2 * n
  · exact edge_of_free_t hT (t := n) (Or.inl rfl) hu (by omega) h2 hv hcr hsp
  by_cases h3 : u < 3 * n
  · exact edge_of_free_t hT (t := 2 * n) (Or.inr (Or.inl rfl)) (by omega) (by omega) h2 hv hcr hsp
  · exact edge_of_free_t hT (t := 3 * n) (Or.inr (Or.inr rfl)) (by omega) (by omega) h2 hv hcr hsp

/-- **Inner apex**: a finite edge `(P, Q)` of length `≥ 2` (`n ≤ P`, `Q ≤ 4n`) bounds a face
`(P, b, Q)`. -/
theorem exists_inner {P Q : ℕ} (hP : n ≤ P) (hQ : Q ≤ 4 * n) (h2 : P + 2 ≤ Q)
    (hPQ : EdgeL n T (P, some Q)) :
    ∃ b, P < b ∧ b < Q ∧ EdgeL n T (P, some b) ∧ EdgeL n T (b, some Q) := by
  have hl := (hPQ.fin_lt hT).2
  set S := (Finset.Ioo P Q).filter (fun w => EdgeL n T (P, some w)) with hS
  have hne : S.Nonempty := ⟨P + 1, by
    simp only [hS, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨by omega, by omega⟩, Or.inl rfl⟩⟩
  have hb := S.max'_mem hne
  have hbmax : ∀ w ∈ S, w ≤ S.max' hne := fun w hw => S.le_max' w hw
  set b := S.max' hne
  simp only [hS, Finset.mem_filter, Finset.mem_Ioo] at hb hbmax
  refine ⟨b, hb.1.1, hb.1.2, hb.2, ?_⟩
  by_cases hb1 : b + 1 = Q
  · exact Or.inl (by simp [hb1])
  refine edge_of_free hT (by omega) (by omega) (by omega) (by omega) (fun u' v' he => ?_)
    (fun p hp => ?_)
  · have c1 := noncross_fin hT hPQ he
    have c2 := noncross_fin hT he hPQ
    have c3 := noncross_fin hT hb.2 he
    have c4 := noncross_fin hT he hb.2
    have hlt := (he.fin_lt hT).1
    have c5 : u' = P → v' < Q → v' ≤ b := fun e1 e2 => hbmax v' ⟨⟨by omega, e2⟩, e1 ▸ he⟩
    omega
  · have := noncross_spoke hT hp hPQ
    omega

/-- In the spoke form all radii carry the same tag. -/
lemma spoke_tag (hF : ¬ IsFolded n T) {i j : Fin m} (hi : IsRad n (T i)) (hj : IsRad n (T j)) :
    (T i).t = (T j).t := by
  by_cases he : (T i).a = (T j).a
  · by_contra ht
    apply hF
    refine ⟨(T i).a, ?_⟩
    have hbi : (T i).b = (T i).a + n := hi
    have hbj : (T j).b = (T i).a + n := by rw [he]; exact hj
    have ei : T i = ⟨(T i).a, (T i).a + n, (T i).t⟩ := by
      rw [← hbi]
    have ej : T j = ⟨(T i).a, (T i).a + n, (T j).t⟩ := by
      rw [← hbj, he]
    rcases Bool.eq_false_or_eq_true (T i).t with h1 | h1
    · have h2 : (T j).t = false := by
        rcases Bool.eq_false_or_eq_true (T j).t with h2 | h2
        · exact absurd (h1.trans h2.symm) ht
        · exact h2
      exact ⟨⟨j, by rw [ej, h2]⟩, ⟨i, by rw [ei, h1]⟩⟩
    · have h2 : (T j).t = true := by
        rcases Bool.eq_false_or_eq_true (T j).t with h2 | h2
        · exact h2
        · exact absurd (h1.trans h2.symm) ht
      exact ⟨⟨i, by rw [ei, h1]⟩, ⟨j, by rw [ej, h2]⟩⟩
  · exact rad_tag_eq hT hi hj he

/-- **Maximality for spokes**: in the spoke form a point `p` (`n ≤ p < 4n`) inside no finite edge
carries a spoke. -/
theorem spoke_of_free (hF : ¬ IsFolded n T) {r : Fin m} (hr : IsRad n (T r)) {p : ℕ}
    (hp : n ≤ p) (hp2 : p < 4 * n) (h : ∀ u v, EdgeL n T (u, some v) → ¬ (u < p ∧ p < v)) :
    EdgeL n T (p, none) := by
  obtain ⟨t, ht, htp, hpt⟩ : ∃ t, (t = n ∨ t = 2 * n ∨ t = 3 * n) ∧ t ≤ p ∧ p < t + n := by
    by_cases h1 : p < 2 * n
    · exact ⟨n, Or.inl rfl, hp, by omega⟩
    by_cases h2 : p < 3 * n
    · exact ⟨2 * n, Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨3 * n, Or.inr (Or.inr rfl), by omega, by omega⟩
  set z : DArc := ⟨p - t, p - t + n, (T r).t⟩ with hz
  have hzr : IsRad n z := by unfold IsRad; simp [hz]
  have hzv : DValid n z := ⟨by simp [hz]; omega, Or.inr rfl⟩
  obtain ⟨i, hi⟩ := hT.maximal z hzv (fun j hd => by
    have cj := valid_coord hT j
    unfold DIncomp at hd
    rcases hd with ⟨-, rj, -, ht'⟩ | ⟨-, rj, hin⟩ | ⟨h', -⟩ | ⟨h', -⟩
    · exact ht' (by simp only [hz]; exact spoke_tag hT hF hr rj)
    · have hs : ¬ SpokeLab n T (T j) := fun h => rj h.1
      have e1 := h _ _ (Or.inr ⟨j, sits_of_fin hs (s := t) (by unfold Sh; omega)⟩)
      have e2 := h _ _ (Or.inr ⟨j, sits_of_fin hs (s := t - n) (by unfold Sh; omega)⟩)
      unfold Inside at hin; simp only [hz] at hin
      omega
    · exact h' hzr
    · exact h' hzr)
  right; refine ⟨i, ?_⟩
  have hs : SpokeLab n T (T i) := ⟨hi ▸ hzr, hF⟩
  have := sits_of_spoke hs (s := t) (by unfold Sh; omega)
  rw [hi] at this; simp only [hz] at this
  rwa [show p - t + t = p by omega] at this

variable (n) in
/-- A quadrilateral `a < b < c < d` (`d = none` is the puncture) whose four sides are edges. -/
def QuadD (T : Fin m → DArc) (a b c : ℕ) (d : Option ℕ) : Prop :=
  a < b ∧ b < c ∧ (∀ w, d = some w → c < w) ∧ EdgeL n T (a, some b) ∧ EdgeL n T (b, some c) ∧
    EdgeL n T (c, d) ∧ EdgeL n T (a, d)

/-- **The quadrilateral of a peripheral arc** (at its lift by `2n`): inner apex and the inner face of
a minimal containing edge, or the spoke face when no edge contains it. -/
theorem exists_quad_per {k : Fin m} (hk : ¬ IsRad n (T k)) :
    ∃ a b c d, QuadD n T a b c d ∧ n ≤ a ∧ (∀ w, d = some w → w ≤ 4 * n) ∧
      (((T k).a + 2 * n = a ∧ (T k).b + 2 * n = c) ∨ ((T k).a + 2 * n = b ∧ some ((T k).b + 2 * n) = d)) := by
  have ck := valid_coord hT k
  have hs : ¬ SpokeLab n T (T k) := fun h => hk h.1
  set P := (T k).a + 2 * n with hP
  set Q := (T k).b + 2 * n with hQ
  have hPQ : EdgeL n T (P, some Q) := Or.inr ⟨k, sits_of_fin hs (by unfold Sh; omega)⟩
  have hk2 := ck.2.2.2.2 hk
  have hkn : (T k).b < (T k).a + n := by
    have := ck.2.2.1; have := ck.2.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
  obtain ⟨b, hb1, hb2, hPb, hbQ⟩ := exists_inner hT (P := P) (Q := Q) (by omega) (by omega) (by omega) hPQ
  -- containing edges
  set C := ((Finset.Icc (Q - n) P) ×ˢ (Finset.Icc Q (P + n))).filter
    (fun e : ℕ × ℕ => EdgeL n T (e.1, some e.2) ∧ e ≠ (P, Q)) with hC
  by_cases hne : C.Nonempty
  · obtain ⟨⟨u, v⟩, huv, hmin⟩ := C.exists_min_image (fun e => e.2 - e.1) hne
    simp only [hC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at huv hmin
    obtain ⟨⟨⟨hu1, hu2⟩, hv1, hv2⟩, huv, hne'⟩ := huv
    have hl := huv.fin_lt hT
    have hu2' : u + 2 ≤ v := by
      rcases hl.2 with h | h
      · exfalso; apply hne'; ext <;> simp <;> omega
      · exact h.1
    obtain ⟨w, hw1, hw2, huw, hwv⟩ := exists_inner hT (P := u) (Q := v) (by omega) (by omega) hu2' huv
    have c1 := noncross_fin hT hPQ huw
    have c2 := noncross_fin hT huw hPQ
    have c3 := noncross_fin hT hPQ hwv
    have c4 := noncross_fin hT hwv hPQ
    by_cases hw : w ≤ P
    · -- (w, v) contains (P, Q): it is (P, Q)
      have : (w, v) = (P, Q) := by
        by_contra hc
        have := hmin (w, v) ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hwv, hc⟩
        simp only at this; omega
      simp only [Prod.mk.injEq] at this
      refine ⟨u, P, b, some Q, ⟨by omega, hb1, fun w' hw' => by simp at hw'; omega, ?_, hPb, hbQ,
        ?_⟩, by omega, fun w' hw' => by simp at hw'; omega, Or.inr ⟨rfl, rfl⟩⟩
      · rw [← this.1]; exact huw
      · rw [← this.2]; exact huv
    by_cases hw' : Q ≤ w
    · have : (u, w) = (P, Q) := by
        by_contra hc
        have := hmin (u, w) ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, huw, hc⟩
        simp only at this; omega
      simp only [Prod.mk.injEq] at this
      refine ⟨P, b, Q, some v, ⟨hb1, hb2, fun w' hw' => by simp at hw'; omega, hPb, hbQ, ?_, ?_⟩,
        by omega, fun w' hw' => by simp at hw'; omega, Or.inl ⟨rfl, rfl⟩⟩
      · rw [← this.2]; exact hwv
      · rw [← this.1]; exact huv
    · exfalso; apply hne'; ext <;> simp <;> omega
  · -- no containing edge: spokes at both ends
    have hnc : ∀ u v, EdgeL n T (u, some v) → u ≤ P → Q ≤ v → (u, v) = (P, Q) := by
      intro u v he h1 h2
      by_contra hc
      have hl := he.fin_lt hT
      exact hne ⟨(u, v), by
        simp only [hC, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, h1⟩, h2, by omega⟩, he, hc⟩⟩
    have hF : ¬ IsFolded n T := by
      rintro ⟨a, ha⟩
      have hsr' := ha
      obtain ⟨⟨r, hr⟩, -⟩ := hsr'
      have hsr : ¬ SpokeLab n T (T r) := fun h => h.2 ⟨a, ha⟩
      have cr := valid_coord hT r
      have hra : (T r).a = a := by rw [hr]
      have hrb : (T r).b = a + n := by rw [hr]
      by_cases hlo : a + 2 * n ≤ P
      · have he : EdgeL n T (a + 2 * n, some (a + n + 2 * n)) := Or.inr ⟨r, by
          have := sits_of_fin hsr (s := 2 * n) (by unfold Sh; omega)
          rwa [hra, hrb] at this⟩
        have := noncross_fin hT he hPQ
        have := hnc _ _ he (by omega) (by omega)
        simp only [Prod.mk.injEq] at this; omega
      · have he : EdgeL n T (a + n, some (a + n + n)) := Or.inr ⟨r, by
          have := sits_of_fin hsr (s := n) (by unfold Sh; omega)
          rwa [hra, hrb] at this⟩
        have := noncross_fin hT hPQ he
        have := noncross_fin hT he hPQ
        have := hnc _ _ he (by omega) (by omega)
        simp only [Prod.mk.injEq] at this; omega
    obtain ⟨r, hr⟩ := exists_rad hT (by omega)
    have sp : ∀ p, (p = P ∨ p = Q) → EdgeL n T (p, none) := by
      intro p hp
      refine spoke_of_free hT hF hr (by omega) (by omega) (fun u v he huv => ?_)
      have c1 := noncross_fin hT hPQ he
      have c2 := noncross_fin hT he hPQ
      have hl := he.fin_lt hT
      rcases hp with rfl | rfl
      · have := hnc u v he (by omega) (by omega); simp only [Prod.mk.injEq] at this; omega
      · have := hnc u v he (by omega) (by omega); simp only [Prod.mk.injEq] at this; omega
    exact ⟨P, b, Q, none, ⟨hb1, hb2, fun w hw => by simp at hw, hPb, hbQ, sp Q (Or.inr rfl),
      sp P (Or.inl rfl)⟩, by omega, fun w hw => by simp at hw, Or.inl ⟨rfl, rfl⟩⟩

end QuiverMutation.TLP.Punctured
