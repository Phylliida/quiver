import QuiverMutation.TLPSurf.DQuad

/-!
# Arcs compatible with the labels around a quadrilateral (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips".

Constraints on an arc `z` compatible with labels sitting on edges:
* `cz_fin`: the lifts `(z.a + s, z.b + s)` of a peripheral `z` do not cross a finite edge;
* `cz_spoke`: they contain no spoke end;
* `cr_fin`: a radius `z` does not end strictly inside a peripheral label;
* `cr_rad`: a radius compatible with a radius is at the same point or has the same tag.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ} {T : Fin m → DArc} (hT : IsDTri n T)
include hT

lemma cz_fin {z : DArc} (hz : DValid n z) (hzr : ¬ IsRad n z) {i : Fin m} {u v : ℕ}
    (hi : Sits n T i (u, some v)) (hc : ¬ DIncomp n z (T i)) {s : ℕ} (hs : Sh n s) :
    ¬ (z.a + s < u ∧ u < z.b + s ∧ z.b + s < v) ∧ ¬ (u < z.a + s ∧ z.a + s < v ∧ v < z.b + s) := by
  obtain ⟨h1, si, hsi, rfl, rfl⟩ := sits_fin hi
  have ci := valid_coord hT i
  unfold DValid at hz; unfold IsRad at hzr
  unfold Sh at hs hsi
  by_cases ri : IsRad n (T i)
  · have hin : ¬ Inside n (T i).a z := fun h => hc (Or.inr (Or.inr (Or.inl ⟨hzr, ri, h⟩)))
    have := ci.2.2.2.1.2 ri
    unfold Inside at hin
    omega
  · have hp : ¬ PCross n z (T i) := fun h => hc (Or.inr (Or.inr (Or.inr ⟨hzr, ri, h⟩)))
    have := ci.2.2.2.2 ri
    have : ¬ (T i).b = (T i).a + n := fun h => ri (ci.2.2.2.1.1 h)
    unfold PCross Cross at hp
    simp only at hp
    omega

lemma cz_spoke {z : DArc} (hz : DValid n z) (hzr : ¬ IsRad n z) {i : Fin m} {p : ℕ}
    (hi : Sits n T i (p, none)) (hc : ¬ DIncomp n z (T i)) {s : ℕ} (hs : Sh n s) :
    ¬ (z.a + s < p ∧ p < z.b + s) := by
  obtain ⟨h1, si, hsi, rfl⟩ := sits_spoke hi
  have ci := valid_coord hT i
  unfold DValid at hz; unfold IsRad at hzr
  unfold Sh at hs hsi
  have hin : ¬ Inside n (T i).a z := fun h => hc (Or.inr (Or.inr (Or.inl ⟨hzr, h1.1, h⟩)))
  unfold Inside at hin
  omega

lemma cr_fin {z : DArc} (hz : DValid n z) (hzr : IsRad n z) {i : Fin m} {u v : ℕ}
    (hi : Sits n T i (u, some v)) (ri : ¬ IsRad n (T i)) (hc : ¬ DIncomp n z (T i)) {s : ℕ}
    (hs : Sh n s) : ¬ (u < z.a + s ∧ z.a + s < v) := by
  obtain ⟨h1, si, hsi, rfl, rfl⟩ := sits_fin hi
  have ci := valid_coord hT i
  unfold DValid at hz
  unfold Sh at hs hsi
  have hin : ¬ Inside n z.a (T i) := fun h => hc (Or.inr (Or.inl ⟨hzr, ri, h⟩))
  have := ci.2.2.2.2 ri
  have : ¬ (T i).b = (T i).a + n := fun h => ri (ci.2.2.2.1.1 h)
  unfold Inside at hin
  omega

omit hT in
lemma cr_rad {z : DArc} (hzr : IsRad n z) {i : Fin m} (ri : IsRad n (T i))
    (hc : ¬ DIncomp n z (T i)) : z.a = (T i).a ∨ z.t = (T i).t := by
  by_contra h
  push Not at h
  exact hc (Or.inl ⟨hzr, ri, h.1, h.2⟩)

omit hT in
lemma darc_eq {z x : DArc} (ha : z.a = x.a) (hb : z.b = x.b) (ht : z.t = x.t) : z = x := by
  cases z; cases x; simp_all

/-- A finite edge is not crossed by the lifts of a compatible peripheral arc. -/
lemma side_nc {z : DArc} (hz : DValid n z) (hzr : ¬ IsRad n z) {u v : ℕ}
    (he : EdgeL n T (u, some v)) (hc : ∀ i, Sits n T i (u, some v) → ¬ DIncomp n z (T i)) {s : ℕ}
    (hs : Sh n s) :
    ¬ (z.a + s < u ∧ u < z.b + s ∧ z.b + s < v) ∧ ¬ (u < z.a + s ∧ z.a + s < v ∧ v < z.b + s) := by
  rcases he with h | ⟨i, hi⟩
  · simp only [Option.some.injEq] at h; omega
  · exact cz_fin hT hz hzr hi (hc i hi) hs

/-- A finite edge of length `< n` contains no lift of the point of a compatible radius. -/
lemma side_nr {z : DArc} (hz : DValid n z) (hzr : IsRad n z) {u v : ℕ}
    (he : EdgeL n T (u, some v)) (hl : v < u + n)
    (hc : ∀ i, Sits n T i (u, some v) → ¬ DIncomp n z (T i)) {s : ℕ} (hs : Sh n s) :
    ¬ (u < z.a + s ∧ z.a + s < v) := by
  rcases he with h | ⟨i, hi⟩
  · simp only [Option.some.injEq] at h; omega
  · have ri : ¬ IsRad n (T i) := by
      intro r
      obtain ⟨-, si, -, rfl, rfl⟩ := sits_fin hi
      have := (valid_coord hT i).2.2.2.1.2 r
      omega
    exact cr_fin hT hz hzr hi ri (hc i hi) hs

omit hT in
/-- An arc incompatible with a peripheral arc `x` lifted to `(u, v)` (`x.a + sx = u`,
`sx ∈ {n, 2n, 3n}`): a lift of `z` crosses `(u, v)` (peripheral `z`), or a lift of its point lies
strictly inside (radius `z`). -/
lemma incomp_lift {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : ¬ IsRad n x)
    {sx u v : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hu : x.a + sx = u) (hv : x.b + sx = v)
    (h : DIncomp n z x) :
    (¬ IsRad n z ∧ ∃ s, Sh n s ∧ ((z.a + s < u ∧ u < z.b + s ∧ z.b + s < v) ∨
      (u < z.a + s ∧ z.a + s < v ∧ v < z.b + s))) ∨
    (IsRad n z ∧ ∃ s, Sh n s ∧ u < z.a + s ∧ z.a + s < v) := by
  unfold DIncomp at h
  unfold DValid at hz hx; unfold IsRad at hxr
  rcases h with ⟨-, h, -⟩ | ⟨hzr, -, hin⟩ | ⟨-, h, -⟩ | ⟨hzr, -, hp⟩
  · exact absurd h hxr
  · right; refine ⟨hzr, ?_⟩
    unfold Inside at hin
    rcases hin with h | h
    · exact ⟨sx, by unfold Sh; omega, by omega, by omega⟩
    · exact ⟨sx + n, by unfold Sh; omega, by omega, by omega⟩
  · exact absurd h hxr
  · left; refine ⟨hzr, ?_⟩
    unfold PCross Cross at hp; simp only at hp
    unfold IsRad at hzr
    rcases hp with (h | h) | (h | h) | (h | h)
    · exact ⟨sx, by unfold Sh; omega, by omega⟩
    · exact ⟨sx, by unfold Sh; omega, by omega⟩
    · exact ⟨sx - n, by unfold Sh; omega, by omega⟩
    · exact ⟨sx - n, by unfold Sh; omega, by omega⟩
    · exact ⟨sx + n, by unfold Sh; omega, by omega⟩
    · exact ⟨sx + n, by unfold Sh; omega, by omega⟩

/-! ### Finite quadrilaterals -/

section QuadFin

variable {a b c d : ℕ} (hq : QuadD n T a b c (some d)) (ha : n ≤ a) (ha3 : a < 3 * n)
  (hd : d ≤ a + n)
include hq ha ha3 hd

/-- **Two completions, finite quadrilateral, `x = ac`**: an arc incompatible with the arc `x` on
`(a, c)` and compatible with the labels on the four sides lifts to `(b, d)`. -/
theorem compl_fin_ac {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : ¬ IsRad n x)
    {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxa : x.a + sx = a) (hxc : x.b + sx = c)
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, some d) ∨
      Sits n T i (a, some d)) → ¬ DIncomp n z (T i)) :
    ¬ IsRad n z ∧ ∃ s, Sh n s ∧ z.a + s = b ∧ z.b + s = d := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have h3' := h3 d rfl
  rcases incomp_lift hz hx hxr hsx hxa hxc hzx with ⟨hzr, s, hs, hcr⟩ | ⟨hzr, s, hs, hin⟩
  · refine ⟨hzr, s, hs, ?_⟩
    have n1 := side_nc hT hz hzr eab (fun i hi => hcomp i (Or.inl hi)) hs
    have n2 := side_nc hT hz hzr ebc (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    have n3 := side_nc hT hz hzr ecd (fun i hi => hcomp i (Or.inr (Or.inr (Or.inl hi)))) hs
    have n4 := side_nc hT hz hzr ead (fun i hi => hcomp i (Or.inr (Or.inr (Or.inr hi)))) hs
    omega
  · exfalso
    rcases ead with h | ⟨i, hi⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨h1i, si, hsi, hai, hbi⟩ := sits_fin hi
    have ci := valid_coord hT i
    have hci := hcomp i (Or.inr (Or.inr (Or.inr hi)))
    by_cases ri : IsRad n (T i)
    · -- the base of a folded pair: both tags sit on `(a, d)`
      have hF : IsFolded n T := by by_contra hF; exact h1i ⟨ri, hF⟩
      obtain ⟨a0, ha0⟩ := hF
      have e0 := folded_rad hT ha0 ri
      obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := ha0
      have sj : ∀ j, T j = ⟨a0, a0 + n, (T j).t⟩ → Sits n T j (a, some d) := by
        intro j hj
        have hjs : ¬ SpokeLab n T (T j) := fun h => h.2 ⟨a0, ⟨j0, hj0⟩, ⟨j1, hj1⟩⟩
        have hs' := sits_of_fin hjs hsi
        rw [hj] at hs'; simp only at hs'
        have := ci.2.2.2.1.2 ri
        rwa [show a0 + si = a by omega, show a0 + n + si = d by omega] at hs'
      have c0 := cr_rad hzr (i := j0) (by rw [hj0]; rfl)
        (hcomp j0 (Or.inr (Or.inr (Or.inr (sj j0 (by rw [hj0]))))))
      have c1 := cr_rad hzr (i := j1) (by rw [hj1]; rfl)
        (hcomp j1 (Or.inr (Or.inr (Or.inr (sj j1 (by rw [hj1]))))))
      rw [hj0] at c0; rw [hj1] at c1
      simp only at c0 c1
      unfold DValid at hz; unfold Sh at hs hsi
      have := ci.2.2.2.1.2 ri
      rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1
      · omega
      · omega
      · omega
      · rw [c0] at c1; exact Bool.false_ne_true c1
    · have := cr_fin hT hz hzr hi ri hci hs
      omega

/-- **Two completions, finite quadrilateral, `x = bd`**. -/
theorem compl_fin_bd {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : ¬ IsRad n x)
    {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxb : x.a + sx = b) (hxd : x.b + sx = d)
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, some d) ∨
      Sits n T i (a, some d)) → ¬ DIncomp n z (T i)) :
    ¬ IsRad n z ∧ ∃ s, Sh n s ∧ z.a + s = a ∧ z.b + s = c := by
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have h3' := h3 d rfl
  rcases incomp_lift hz hx hxr hsx hxb hxd hzx with ⟨hzr, s, hs, hcr⟩ | ⟨hzr, s, hs, hin⟩
  · refine ⟨hzr, s, hs, ?_⟩
    have n1 := side_nc hT hz hzr eab (fun i hi => hcomp i (Or.inl hi)) hs
    have n2 := side_nc hT hz hzr ebc (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    have n3 := side_nc hT hz hzr ecd (fun i hi => hcomp i (Or.inr (Or.inr (Or.inl hi)))) hs
    have n4 := side_nc hT hz hzr ead (fun i hi => hcomp i (Or.inr (Or.inr (Or.inr hi)))) hs
    omega
  · exfalso
    rcases ead with h | ⟨i, hi⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨h1i, si, hsi, hai, hbi⟩ := sits_fin hi
    have ci := valid_coord hT i
    have hci := hcomp i (Or.inr (Or.inr (Or.inr hi)))
    by_cases ri : IsRad n (T i)
    · have hF : IsFolded n T := by by_contra hF; exact h1i ⟨ri, hF⟩
      obtain ⟨a0, ha0⟩ := hF
      have e0 := folded_rad hT ha0 ri
      obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := ha0
      have sj : ∀ j, T j = ⟨a0, a0 + n, (T j).t⟩ → Sits n T j (a, some d) := by
        intro j hj
        have hjs : ¬ SpokeLab n T (T j) := fun h => h.2 ⟨a0, ⟨j0, hj0⟩, ⟨j1, hj1⟩⟩
        have hs' := sits_of_fin hjs hsi
        rw [hj] at hs'; simp only at hs'
        have := ci.2.2.2.1.2 ri
        rwa [show a0 + si = a by omega, show a0 + n + si = d by omega] at hs'
      have c0 := cr_rad hzr (i := j0) (by rw [hj0]; rfl)
        (hcomp j0 (Or.inr (Or.inr (Or.inr (sj j0 (by rw [hj0]))))))
      have c1 := cr_rad hzr (i := j1) (by rw [hj1]; rfl)
        (hcomp j1 (Or.inr (Or.inr (Or.inr (sj j1 (by rw [hj1]))))))
      rw [hj0] at c0; rw [hj1] at c1
      simp only at c0 c1
      unfold DValid at hz; unfold Sh at hs hsi
      have := ci.2.2.2.1.2 ri
      rcases c0 with c0 | c0 <;> rcases c1 with c1 | c1
      · omega
      · omega
      · omega
      · rw [c0] at c1; exact Bool.false_ne_true c1
    · have := cr_fin hT hz hzr hi ri hci hs
      omega

end QuadFin

/-! ### Quadrilaterals at the puncture -/

section QuadInf

variable {a b c : ℕ} (hq : QuadD n T a b c none) (ha : n ≤ a) (ha3 : a < 3 * n) (hc : c < a + n)
include hq ha ha3 hc

/-- **Two completions, `x = ac` with outer face at the puncture**: an incompatible arc is the radius
at `b` with the tag of the spokes. -/
theorem compl_inf_ac {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : ¬ IsRad n x)
    {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxa : x.a + sx = a) (hxc : x.b + sx = c)
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, none) ∨
      Sits n T i (a, none)) → ¬ DIncomp n z (T i)) :
    IsRad n z ∧ (∃ s, Sh n s ∧ z.a + s = b) ∧ ∀ i, Sits n T i (a, none) → z.t = (T i).t := by
  obtain ⟨h1, h2, -, eab, ebc, ec, ea⟩ := hq
  rcases ec with h | ⟨rc, hrc⟩
  · simp at h
  rcases ea with h | ⟨ra, hra⟩
  · simp at h
  rcases incomp_lift hz hx hxr hsx hxa hxc hzx with ⟨hzr, s, hs, hcr⟩ | ⟨hzr, s, hs, hin⟩
  · exfalso
    have n1 := cz_spoke hT hz hzr hra (hcomp ra (Or.inr (Or.inr (Or.inr hra)))) hs
    have n2 := cz_spoke hT hz hzr hrc (hcomp rc (Or.inr (Or.inr (Or.inl hrc)))) hs
    omega
  · have n1 := side_nr hT hz hzr eab (by omega) (fun i hi => hcomp i (Or.inl hi)) hs
    have n2 := side_nr hT hz hzr ebc (by omega) (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    refine ⟨hzr, ⟨s, hs, by omega⟩, fun i hi => ?_⟩
    obtain ⟨h1i, si, hsi, hai⟩ := sits_spoke hi
    rcases cr_rad hzr h1i.1 (hcomp i (Or.inr (Or.inr (Or.inr hi)))) with e | e
    · exfalso
      have := valid_coord hT i
      unfold DValid at hz; unfold Sh at hs hsi
      omega
    · exact e

/-- **Two completions, a spoke `x` at `b` between spokes at `a`, `c`**: an incompatible arc lifts
to the sector base `(a, c)`. -/
theorem compl_inf_bd {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : IsRad n x)
    {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxb : x.a + sx = b)
    {ra rc : Fin m} (hra : Sits n T ra (a, none)) (hrc : Sits n T rc (c, none))
    (hta : (T ra).t = x.t) (htc : (T rc).t = x.t)
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (a, some b) ∨ Sits n T i (b, some c) ∨ Sits n T i (c, none) ∨
      Sits n T i (a, none)) → ¬ DIncomp n z (T i)) :
    ¬ IsRad n z ∧ ∃ s, Sh n s ∧ z.a + s = a ∧ z.b + s = c := by
  obtain ⟨h1, h2, -, eab, ebc, -, -⟩ := hq
  obtain ⟨h1a, sa, hsa, haa⟩ := sits_spoke hra
  obtain ⟨h1c, sc, hsc, hcc⟩ := sits_spoke hrc
  have ca := valid_coord hT ra
  have cc := valid_coord hT rc
  unfold DIncomp at hzx
  rcases hzx with ⟨hzr, -, hne, ht⟩ | ⟨-, h, -⟩ | ⟨hzr, -, hin⟩ | ⟨-, h, -⟩
  · exfalso
    rcases cr_rad hzr h1a.1 (hcomp ra (Or.inr (Or.inr (Or.inr hra)))) with e1 | e1
    · rcases cr_rad hzr h1c.1 (hcomp rc (Or.inr (Or.inr (Or.inl hrc)))) with e2 | e2
      · unfold Sh at hsa hsc; omega
      · exact ht (e2.trans htc)
    · exact ht (e1.trans hta)
  · exact absurd hxr h
  · refine ⟨hzr, ?_⟩
    unfold Inside at hin
    unfold DValid at hz hx; unfold IsRad at hzr
    obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, Sh n s ∧ z.a + s < b ∧ b < z.b + s := by
      rcases hin with h | h
      · exact ⟨sx, by unfold Sh; omega, by omega, by omega⟩
      · exact ⟨sx - n, by unfold Sh; omega, by omega, by omega⟩
    have hzv : DValid n z := hz
    have hzr' : ¬ IsRad n z := by unfold IsRad; exact hzr
    have n1 := cz_spoke hT hzv hzr' hra (hcomp ra (Or.inr (Or.inr (Or.inr hra)))) hs
    have n2 := cz_spoke hT hzv hzr' hrc (hcomp rc (Or.inr (Or.inr (Or.inl hrc)))) hs
    have n3 := side_nc hT hzv hzr' eab (fun i hi => hcomp i (Or.inl hi)) hs
    have n4 := side_nc hT hzv hzr' ebc (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    exact ⟨s, hs, by omega, by omega⟩
  · exact absurd hxr h

end QuadInf

/-! ### The two-radius configurations -/

/-- **Two completions, two spokes**: next to the spoke `x` at `P` and the spoke label `r` at `a'`
(the only other spoke class, `a' < P < a' + n`), an incompatible arc is the radius at `a'` with the
other tag. -/
theorem compl_S2 {z x : DArc} (hz : DValid n z) (hx : DValid n x) (hxr : IsRad n x)
    {P a' sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n) (hxP : x.a + sx = P)
    (h1 : a' < P) (h2 : P < a' + n)
    {r : Fin m} (hr : Sits n T r (a', none)) (hr' : Sits n T r (a' + n, none)) (hrt : (T r).t = x.t)
    (e1 : EdgeL n T (a', some P)) (e2 : EdgeL n T (P, some (a' + n)))
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (a', some P) ∨ Sits n T i (P, some (a' + n)) ∨ Sits n T i (a', none))
      → ¬ DIncomp n z (T i)) :
    IsRad n z ∧ z.a = (T r).a ∧ z.t ≠ x.t := by
  obtain ⟨h1r, sr, hsr, har⟩ := sits_spoke hr
  unfold DIncomp at hzx
  rcases hzx with ⟨hzr, -, hne, ht⟩ | ⟨-, h, -⟩ | ⟨hzr, -, hin⟩ | ⟨-, h, -⟩
  · refine ⟨hzr, ?_, ht⟩
    rcases cr_rad hzr h1r.1 (hcomp r (Or.inr (Or.inr hr))) with e | e
    · exact e
    · exact absurd (e.trans hrt) ht
  · exact absurd hxr h
  · exfalso
    unfold Inside at hin
    have hzv := hz
    unfold DValid at hz hx
    have hzr' : ¬ IsRad n z := hzr
    unfold IsRad at hzr
    obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, Sh n s ∧ z.a + s < P ∧ P < z.b + s := by
      rcases hin with h | h
      · exact ⟨sx, by unfold Sh; omega, by omega, by omega⟩
      · exact ⟨sx - n, by unfold Sh; omega, by omega, by omega⟩
    have hrc := hcomp r (Or.inr (Or.inr hr))
    have n1 := cz_spoke hT hzv hzr' hr hrc hs
    have n2 := cz_spoke hT hzv hzr' hr' hrc hs
    have n3 := side_nc hT hzv hzr' e1 (fun i hi => hcomp i (Or.inl hi)) hs
    have n4 := side_nc hT hzv hzr' e2 (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    omega
  · exact absurd hxr h

/-- **Two completions, folded pair**: flipping the radius `x` at `a0` (folded, the other tag `x'`
a label), with base face `(A, b, A + n)` (`A = a0 + s0`), an incompatible arc is a radius with the
other tag whose point lifts to `b`. -/
theorem compl_S1 {z x : DArc} (hz : DValid n z) (hxr : IsRad n x) {x' : Fin m}
    (hx' : T x' = ⟨x.a, x.a + n, !x.t⟩)
    {A b s0 : ℕ} (hs0 : s0 = 0 ∨ s0 = n ∨ s0 = 2 * n ∨ s0 = 3 * n) (hA : x.a + s0 = A)
    (h1 : A < b) (h2 : b < A + n) (hxa : x.a < n)
    (e1 : EdgeL n T (A, some b)) (e2 : EdgeL n T (b, some (A + n)))
    (hzx : DIncomp n z x)
    (hcomp : ∀ i, (Sits n T i (A, some b) ∨ Sits n T i (b, some (A + n)) ∨ i = x')
      → ¬ DIncomp n z (T i)) :
    IsRad n z ∧ z.t ≠ x.t ∧ ∃ s, Sh n s ∧ z.a + s = b := by
  unfold DIncomp at hzx
  rcases hzx with ⟨hzr, -, hne, ht⟩ | ⟨-, h, -⟩ | ⟨hzr, -, hin⟩ | ⟨-, h, -⟩
  · refine ⟨hzr, ht, ?_⟩
    have hzv := hz
    unfold DValid at hz
    obtain ⟨s, hs, hs1, hs2⟩ : ∃ s, Sh n s ∧ A < z.a + s ∧ z.a + s < A + n := by
      by_cases hlt : x.a < z.a
      · exact ⟨s0, by unfold Sh; omega, by omega, by omega⟩
      · exact ⟨s0 + n, by unfold Sh; omega, by omega, by omega⟩
    have n1 := side_nr hT hzv hzr e1 (by omega) (fun i hi => hcomp i (Or.inl hi)) hs
    have n2 := side_nr hT hzv hzr e2 (by omega) (fun i hi => hcomp i (Or.inr (Or.inl hi))) hs
    exact ⟨s, hs, by omega⟩
  · exact absurd hxr h
  · exfalso
    apply hcomp x' (Or.inr (Or.inr rfl))
    rw [hx']
    exact Or.inr (Or.inr (Or.inl ⟨hzr, rfl, hin⟩))
  · exact absurd hxr h

end QuiverMutation.TLP.Punctured
