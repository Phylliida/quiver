import QuiverMutation.COQ.Defs

/-!
# Wiggle classes, potentials, and [FN, Thm 2.14]

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

For linear orders `o, o'` of the vertices of `B`, the wrap cochains `η_o` (`eta`, the summands of
the winding number) satisfy: the COQs `(B, o)` and `(B, o')` are wiggle equivalent iff `η_{o'} - η_o`
is a coboundary `g v - g w` on joined pairs (`wEquiv_iff_pot`). One direction is `eta_rotO` (a
rotation adds the coboundary of an indicator) and the invariance of `η` under wiggles; the other is
`moves_of_pot` (`Wiggle.lean`).

**[FN, Thm 2.14]** (`fn_thm_2_14`): `(B, o)` and `(B, o')` are wiggle equivalent iff every cycle of
the underlying graph has the same winding number for `o` and `o'`. This is the order-level form of
`fn_wiggle`, with the converse ([FN, Lemma 3.7]).
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-- `g` is a potential for the pair of linear orders `(o, o')`: `η_{o'} - η_o = δg` on joined
pairs. -/
def IsPot (B : Mat n) (o o' : Equiv.Perm (Fin n)) (g : Fin n → ℤ) : Prop :=
  ∀ v w, B v w ≠ 0 → eta B o' v w - eta B o v w = g v - g w

lemma rot_eq_rotO {m : ℕ} (o : Equiv.Perm (Fin (m + 1))) : rot o = rotO o := rfl

lemma perm_fin_zero_eq (o o' : Equiv.Perm (Fin 0)) : o = o' := Subsingleton.elim _ _

/-- One wiggle keeps the orientation of every joined pair. -/
lemma sameOr_of_swapStep {B : Mat n} (hB : IsSkew B) {o o2 : Equiv.Perm (Fin n)}
    (h : SwapStep B o o2) : SameOr B o o2 := by
  obtain ⟨a, b, hab, h0, rfl⟩ := h
  intro v x hvx
  simp only [opos, swapO, Equiv.symm_trans_apply, Equiv.symm_swap]
  have hpair : ¬ (o.symm v = a ∧ o.symm x = b) := by
    rintro ⟨h1, h2⟩; apply hvx; rw [← o.apply_symm_apply v, ← o.apply_symm_apply x, h1, h2]; exact h0
  have hpair' : ¬ (o.symm v = b ∧ o.symm x = a) := by
    rintro ⟨h1, h2⟩; apply hvx
    rw [← o.apply_symm_apply v, ← o.apply_symm_apply x, h1, h2, hB, h0, neg_zero]
  rw [← Fin.lt_def, ← Fin.lt_def]
  exact (swap_lt_iff hab hpair hpair').symm

lemma eta_rot {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {v w : Fin n} (hvw : B v w ≠ 0) :
    ∃ x : Fin n, eta B (rot o) v w = eta B o v w + ((if v = x then 1 else 0) - (if w = x then 1 else 0)) := by
  rcases n with _ | m
  · exact isEmptyElim v
  · exact ⟨o 0, eta_rotO hB o hvw⟩

/-- Potentials along one move. -/
lemma isPot_of_wMove {B : Mat n} (hB : IsSkew B) {o o2 : Equiv.Perm (Fin n)} (h : WMove B o o2) :
    ∃ g, IsPot B o o2 g := by
  rcases n with _ | m
  · exact ⟨0, fun v => isEmptyElim v⟩
  rcases h with rfl | hs
  · exact ⟨fun v => if v = o 0 then 1 else 0, fun v w hvw => by
      rw [rot_eq_rotO, eta_rotO hB o hvw]; ring⟩
  · exact ⟨0, fun v w hvw => by
      rw [eta_congr_of_sameOr hB (sameOr_of_swapStep hB hs) v w]; simp⟩

lemma IsPot.trans {B : Mat n} {o1 o2 o3 : Equiv.Perm (Fin n)} {g h : Fin n → ℤ}
    (h12 : IsPot B o1 o2 g) (h23 : IsPot B o2 o3 h) : IsPot B o1 o3 (g + h) := by
  intro v w hvw
  have a := h12 v w hvw; have b := h23 v w hvw
  simp only [Pi.add_apply]; linarith

lemma IsPot.symm {B : Mat n} {o1 o2 : Equiv.Perm (Fin n)} {g : Fin n → ℤ} (h : IsPot B o1 o2 g) :
    IsPot B o2 o1 (-g) := by
  intro v w hvw; have a := h v w hvw; simp only [Pi.neg_apply]; linarith

lemma isPot_refl (B : Mat n) (o : Equiv.Perm (Fin n)) : IsPot B o o 0 := by
  intro v w _; simp

/-- Wiggle equivalent orders have a potential. -/
lemma WEquiv.exists_pot {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') :
    ∃ g, IsPot B o o' g := by
  induction h with
  | refl => exact ⟨0, isPot_refl B _⟩
  | tail _ hs ih =>
    obtain ⟨g, hg⟩ := ih
    obtain ⟨g', hg'⟩ := isPot_of_wMove hB hs
    exact ⟨g + g', hg.trans hg'⟩

/-- A potential gives a wiggle equivalence (`moves_of_pot`). -/
lemma wEquiv_of_pot {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} {g : Fin n → ℤ}
    (hg : IsPot B o o' g) : WEquiv B o o' := by
  rcases n with _ | m
  · rw [perm_fin_zero_eq o o']; exact Relation.ReflTransGen.refl
  obtain ⟨v0, -, hv0⟩ := Finset.exists_min_image Finset.univ g ⟨0, Finset.mem_univ _⟩
  set gN : Fin (m + 1) → ℕ := fun v => (g v - g v0).toNat
  have hgN : ∀ v, (gN v : ℤ) = g v - g v0 := fun v =>
    Int.toNat_of_nonneg (by linarith [hv0 v (Finset.mem_univ _)])
  have hmoves := moves_of_pot hB _ o o' gN rfl (fun v w hvw => by
    rw [hgN, hgN, hg v w hvw]; ring)
  exact hmoves.mono fun _ _ h => h

/-- **Coboundary form of wiggle equivalence.** -/
theorem wEquiv_iff_pot {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} :
    WEquiv B o o' ↔ ∃ g, IsPot B o o' g :=
  ⟨fun h => h.exists_pot hB, fun ⟨_, hg⟩ => wEquiv_of_pot hB hg⟩

lemma WEquiv.symm {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') :
    WEquiv B o' o := by
  obtain ⟨g, hg⟩ := h.exists_pot hB
  exact wEquiv_of_pot hB hg.symm

lemma WEquiv.trans {B : Mat n} {o1 o2 o3 : Equiv.Perm (Fin n)} (h12 : WEquiv B o1 o2)
    (h23 : WEquiv B o2 o3) : WEquiv B o1 o3 := Relation.ReflTransGen.trans h12 h23

lemma WEquiv.refl (B : Mat n) (o : Equiv.Perm (Fin n)) : WEquiv B o o := Relation.ReflTransGen.refl

lemma wEquiv_rot (B : Mat n) (o : Equiv.Perm (Fin n)) : WEquiv B o (rot o) :=
  Relation.ReflTransGen.single (Or.inl rfl)

lemma wEquiv_rot_iter (B : Mat n) (o : Equiv.Perm (Fin n)) (p : ℕ) : WEquiv B o (rot^[p] o) := by
  induction p with
  | zero => exact WEquiv.refl B o
  | succ p ih => rw [Function.iterate_succ_apply']; exact ih.trans (wEquiv_rot B _)

/-- A cycle `w 0 - w 1 - ⋯ - w (ℓ-1) - w 0` of the underlying simple graph `K_Q` [FN, Def 1.7],
with its direction of traversal. -/
structure IsCycle (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop where
  three : 3 ≤ ℓ
  inj : Function.Injective w
  adj : ∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0

lemma _root_.QuiverMutation.IsChordlessCycle.isCycle {B : Mat n} {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (h : IsChordlessCycle B w) : COQ.IsCycle B w := ⟨h.three, h.inj, h.adj⟩

/-- The sum of a coboundary around a closed walk vanishes. -/
lemma sum_coboundary_cycle {ℓ : ℕ} (w : Fin ℓ → Fin n) (g : Fin n → ℤ) :
    ∑ i, (g (w i) - g (w (finRotate ℓ i))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact (Equiv.sum_comp (finRotate ℓ) (fun i => g (w i))).symm

/-- Winding numbers along a closed walk with joined consecutive vertices are wiggle invariants
([FN, Lemma 3.7]). -/
lemma wind_eq_of_pot {B : Mat n} {o o' : Equiv.Perm (Fin n)} {g : Fin n → ℤ} (hg : IsPot B o o' g)
    {ℓ : ℕ} (w : Fin ℓ → Fin n) (hadj : ∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0) :
    wind B o' w = wind B o w := by
  rw [wind_eq_sum_eta, wind_eq_sum_eta, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl (fun i _ => hg (w i) (w (finRotate ℓ i)) (hadj i))]
  exact sum_coboundary_cycle w g

/-- **[FN, Lemma 3.7]** The winding number of every cycle is invariant under wiggles (and
rotations). -/
theorem wind_eq_of_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : WEquiv B o o') {ℓ : ℕ} (w : Fin ℓ → Fin n) (hw : IsCycle B w) :
    wind B o w = wind B o' w := by
  obtain ⟨g, hg⟩ := h.exists_pot hB
  exact (wind_eq_of_pot hg w hw.adj).symm

/-- **[FN, Thm 2.14]** Two COQs `(Q, σ)` and `(Q, σ')` on the same quiver are wiggle equivalent if
and only if every cycle `C` of the underlying graph `K_Q`, with either direction of traversal, has
`wind(C, σ) = wind(C, σ')`. -/
theorem fn_thm_2_14 {B : Mat n} (hB : IsSkew B) (o o' : Equiv.Perm (Fin n)) :
    WEquiv B o o' ↔ ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsCycle B w → wind B o w = wind B o' w := by
  refine ⟨fun h ℓ w hw => wind_eq_of_wEquiv hB h w hw, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o' v w - eta B o v w)
    (fun v w => by
      show eta B o' w v - eta B o w v = -(eta B o' v w - eta B o v w)
      rw [eta_anti hB o' v w, eta_anti hB o v w]; ring)
    (fun ℓ w hw => by
      have := h ℓ w hw.isCycle
      rw [wind_eq_sum_eta, wind_eq_sum_eta] at this
      rw [Finset.sum_sub_distrib]; linarith)
  exact wEquiv_of_pot hB hg

/-- Equal winding numbers on chordless cycles suffice ([FN, Rem 2.15]). -/
theorem wEquiv_of_wind_chordless {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → wind B o w = wind B o' w) :
    WEquiv B o o' := by
  obtain ⟨g, hg⟩ := exists_potential hB (f := fun v w => eta B o' v w - eta B o v w)
    (fun v w => by
      show eta B o' w v - eta B o w v = -(eta B o' v w - eta B o v w)
      rw [eta_anti hB o' v w, eta_anti hB o v w]; ring)
    (fun ℓ w hw => by
      have := h ℓ w hw
      rw [wind_eq_sum_eta, wind_eq_sum_eta] at this
      rw [Finset.sum_sub_distrib]; linarith)
  exact wEquiv_of_pot hB hg

/-- `Λ` is a union of wiggle classes. -/
lemma InLambda.of_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : InLambda B o) (he : WEquiv B o o') : InLambda B o' := by
  intro ℓ w hw
  rw [← h ℓ w hw, wind_eq_of_wEquiv hB he w hw.isCycle]

/-- Two orders of `Λ` are wiggle equivalent. -/
lemma wEquiv_of_inLambda {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : InLambda B o) (h' : InLambda B o') : WEquiv B o o' :=
  wEquiv_of_wind_chordless hB fun ℓ w hw => by rw [h ℓ w hw, h' ℓ w hw]

end QuiverMutation.COQ
