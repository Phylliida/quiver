import QuiverMutation.COQ.Congruence
import QuiverMutation.COQ.LambdaProper
import QuiverMutation.UnitAdmissible

/-!
# Further results of [FN]: forests, vortices, admissible companions

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

* **`fn_prop_2_6`** ([FN, Prop 2.6], for forests): if the underlying graph has no cycle (e.g. a tree
  quiver), all cyclic orderings are wiggle equivalent; hence the congruence class of the unipotent
  companion and the Alexander polynomial do not depend on the ordering, and every cyclic ordering is
  proper ([FN, Ex 5.5, Ex 11.10]).
* **`fn_cor_13_3`** ([FN, Cor 13.3]): a quiver that contains a vortex has no proper cyclic ordering.
* **`fn_prop_16_5`** ([FN, Prop 16.5]): if `U` is a unipotent companion of a totally proper COQ, then
  `A_U = U + Uᵀ` is an admissible quasi-Cartan companion.
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### Forests -/

/-- The underlying graph `K_Q` has no cycle (a forest; e.g. a tree quiver [FN, Def 1.6]). -/
def IsForest (B : Mat n) : Prop := ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), ¬ IsCycle B w

/-- **[FN, Prop 2.6]** All cyclic orderings of a tree quiver (more generally, of a quiver whose
underlying graph is a forest) are pairwise wiggle equivalent. -/
theorem fn_prop_2_6 {B : Mat n} (hB : IsSkew B) (hF : IsForest B) (o o' : Equiv.Perm (Fin n)) :
    WEquiv B o o' :=
  (fn_thm_2_14 hB o o').2 fun ℓ w hw => absurd hw (hF ℓ w)

/-- For a forest quiver the unipotent companions of all linear orders are integrally congruent and
the Alexander polynomial does not depend on the ordering ([FN, §10]). -/
theorem forest_companion_congr {B : Mat n} (hB : IsSkew B) (hF : IsForest B)
    (o o' : Equiv.Perm (Fin n)) :
    IntCongr (companionAt B o) (companionAt B o') ∧
      alexPoly (companionAt B o') = alexPoly (companionAt B o) := by
  have h := intCongr_of_wEquiv hB (fn_prop_2_6 hB hF o o')
  exact ⟨h, alexPoly_congr h⟩

/-- [FN, Ex 5.5, Ex 11.10]: every cyclic ordering of a forest quiver is proper. -/
theorem forest_isProperCOQ {B : Mat n} (hB : IsSkew B) (hF : IsForest B) (o : Equiv.Perm (Fin n)) :
    IsProperCOQ B o :=
  isProperCOQ_of_inLambda hB fun ℓ w hw => absurd hw.isCycle (hF ℓ w)

/-! ### Vortices -/

/-- **[FN, Def 13.1]** `B` contains a vortex: four distinct vertices, three of which support an
oriented `3`-cycle `a → b → c → a`, the fourth (the apex `d`) being a source or a sink joined to all
three. -/
def ContainsVortex (B : Mat n) : Prop :=
  ∃ a b c d : Fin n, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ 0 < B a b ∧ 0 < B b c ∧ 0 < B c a ∧
    ((0 < B d a ∧ 0 < B d b ∧ 0 < B d c) ∨ (0 < B a d ∧ 0 < B b d ∧ 0 < B c d))

/-- The cyclic order of three pairwise joined vertices is a wiggle invariant. -/
lemma cycOrd_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o')
    {x y z : Fin n} (hxy : B x y ≠ 0) (hyz : B y z ≠ 0) (hxz : B x z ≠ 0) :
    CycOrd o x y z ↔ CycOrd o' x y z := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih]
    rcases hs with rfl | hsw
    · exact (cycOrd_rot_iff _ x y z).symm
    · have hso := sameOr_of_swapStep hB hsw
      have hyx : B y x ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hxy
      have hzy : B z y ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hyz
      have hzx : B z x ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hxz
      unfold CycOrd
      simp only [hso x y hxy, hso y z hyz, hso z x hzx, hso y x hyx, hso z y hzy, hso x z hxz]

/-- **[FN, Cor 13.3]** A quiver that contains a vortex has no proper cyclic ordering. -/
theorem fn_cor_13_3 {B : Mat n} (hB : IsSkew B) (hV : ContainsVortex B) (o : Equiv.Perm (Fin n)) :
    ¬ IsProperCOQ B o := by
  obtain ⟨a, b, c, d, hda, hdb, hdc, hab, hbc, hca, hd⟩ := hV
  intro hprop
  have nz : ∀ {x y : Fin n}, 0 < B x y → B x y ≠ 0 := fun h => h.ne'
  have nz' : ∀ {x y : Fin n}, 0 < B x y → B y x ≠ 0 := fun {x y} h => by
    rw [hB]; exact neg_ne_zero.2 h.ne'
  -- the cyclic order of a triple at a proper representative transfers to `o`
  have transfer : ∀ (j x y : Fin n), 0 < B x j → 0 < B j y → B x y ≠ 0 → CycOrd o x j y := by
    intro j x y hx hy hxy
    obtain ⟨o', h', hp'⟩ := hprop j
    exact (cycOrd_wEquiv hB h' (nz hx) (nz hy) hxy).2 (hp' x y hx hy)
  have pa := opos_injective' o (ne_of_pos hB hab)
  have pb := opos_injective' o (ne_of_pos hB hbc)
  have pc := opos_injective' o (ne_of_pos hB hca)
  have qa := opos_injective' o hda; have qb := opos_injective' o hdb; have qc := opos_injective' o hdc
  have t1 := transfer b a c hab hbc (nz' hca)
  rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- source apex: right turns `d → a → b`, `d → b → c`, `d → c → a`
    have t2 := transfer a d b h1 hab (nz h2)
    have t3 := transfer b d c h2 hbc (nz h3)
    have t4 := transfer c d a h3 hca (nz h1)
    unfold CycOrd at t1 t2 t3 t4
    omega
  · -- sink apex: right turns `c → a → d`, `a → b → d`, `b → c → d`
    have t2 := transfer a c d hca h1 (nz h3)
    have t3 := transfer b a d hab h2 (nz h1)
    have t4 := transfer c b d hbc h3 (nz h2)
    unfold CycOrd at t1 t2 t3 t4
    omega

/-! ### Admissible quasi-Cartan companions -/

/-- **[FN, Prop 16.5]** If `U` is the unipotent companion of a totally proper COQ `(B, o)`, then
`A_U = U + Uᵀ` (re-indexed by the vertices) is a symmetric admissible quasi-Cartan companion of `B`
[Seven]. -/
theorem fn_prop_16_5 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TotallyProper B o) :
    (∀ i j, (companionAt B o + (companionAt B o)ᵀ) (o.symm i) (o.symm j) =
      (companionAt B o + (companionAt B o)ᵀ) (o.symm j) (o.symm i)) ∧
    Admissible (fun i j => (companionAt B o + (companionAt B o)ᵀ) (o.symm i) (o.symm j)) B := by
  have hΛ : InLambda B o := fn_cor_14_10 hB h
  set U := companionAt B o
  set S : Mat n := fun i j => (U + Uᵀ) (o.symm i) (o.symm j) with hSdef
  have hU : ∀ a b, U a b = if a = b then 1 else if a < b then -B (o a) (o b) else 0 := fun a b => by
    simp only [U, companionAt, companion, relabel, submatrix_apply]
  have hoff : ∀ i j, i ≠ j → S i j = if o.symm i < o.symm j then -B i j else B i j := by
    intro i j hij
    have hne : o.symm i ≠ o.symm j := fun h => hij (o.symm.injective h)
    simp only [hSdef, Matrix.add_apply, Matrix.transpose_apply, hU, if_neg hne, if_neg (Ne.symm hne),
      Equiv.apply_symm_apply]
    by_cases hlt : o.symm i < o.symm j
    · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), if_pos hlt]; ring
    · have hgt : o.symm j < o.symm i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
      rw [if_neg hlt, if_pos hgt, if_neg hlt, hB j i]; ring
  refine ⟨fun i j => by simp only [Matrix.add_apply, Matrix.transpose_apply]; ring, fun i => ?_,
    fun i j hij => ?_, fun ℓ w hw => ?_⟩
  · simp only [hSdef, Matrix.add_apply, Matrix.transpose_apply, hU]; simp
  · show |S i j| = |B i j|
    rw [hoff i j hij]; split_ifs <;> simp [abs_neg]
  · show Odd ((Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))).card) ↔ _
    set f : Fin ℓ → ℤ := fun i =>
      (if 0 < B (w i) (w (finRotate ℓ i)) ∧ opos o (w (finRotate ℓ i)) < opos o (w i) then 1 else 0) -
        (if B (w i) (w (finRotate ℓ i)) < 0 ∧ opos o (w i) < opos o (w (finRotate ℓ i)) then 1 else 0)
    have hwind : wind B o w = ∑ i, f i := rfl
    have hf3 : ∀ i, f i = -1 ∨ f i = 0 ∨ f i = 1 := fun i => by
      simp only [f]
      split_ifs with h1 h2
      · exact absurd (h1.1.trans h2.1) (lt_irrefl _)
      all_goals norm_num
    have hpos : ∀ i, (0 < S (w i) (w (finRotate ℓ i)) ↔ f i ≠ 0) := fun i => by
      have hβ := hw.adj i
      have hne : w i ≠ w (finRotate ℓ i) := fun h => hβ (by
        rw [h]; have := hB (w (finRotate ℓ i)) (w (finRotate ℓ i)); omega)
      have hpq : (o.symm (w i)).val ≠ (o.symm (w (finRotate ℓ i))).val := fun h =>
        hne (o.symm.injective (Fin.ext h))
      rw [hoff _ _ hne]
      simp only [f, opos, Fin.lt_def]
      split_ifs <;> omega
    have hfilter : (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))) =
        Finset.univ.filter fun i => f i ≠ 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hpos i
    rw [hfilter, ← odd_sum_iff f hf3, ← hwind, hΛ ℓ w hw]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp [h1, h2]

end QuiverMutation.COQ
