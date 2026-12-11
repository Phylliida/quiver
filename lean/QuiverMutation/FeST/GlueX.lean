import QuiverMutation.FeST.Exact

/-!
# Re-insertion by gluing (SURF5c)

`GlueX`: a core `A`, a boundary `B` (the rest `D = ¬A ∧ ¬B`), a fibre system `Φ` that is correct on the rows of
`A` (e.g. an explicit small "gadget"), and a fibre system `Ψ` correct on the rows of `D` (e.g. a fibre system of
`S ∖ a`, `a ∈ A`).  The triangles of `Φ` meeting `A` together with the triangles of `Ψ` not meeting `A` form a
fibre system of `S` (`GlueX.glue_mat`), provided

* `X1`, `X2`: triangles of `Φ` resp. `Ψ` meeting `A` lie in `A ∪ B`;
* `C1`: a boundary vertex in triangles of both sides lies in exactly one on each side, in singleton fibres;
* the boundary entries add up (`hB`; `glue_dec` gives the form "the `A`-triangles of `Φ` and of `Ψ` contribute
  the same to `B × B`").

Also: explicit fibre systems with one or two triangles (`FibSys.one`, `FibSys.two`) and the row of a vertex in a
triangle (`FibSys.contrib_row`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

namespace FibSys

variable (Φ : FibSys V)

/-- A fibre system with one triangle. -/
def one (F : Fin 3 → Finset V) (hc : ∀ i, (F i).card ≤ 2) (hd : ∀ i i', i ≠ i' → Disjoint (F i) (F i')) :
    FibSys V where
  J := Unit
  F := fun _ => F
  card_le := fun _ => hc
  disj := fun _ => hd
  single := by intro j j' _ _ _ h; exact absurd rfl h
  three := by intro j1 j2 _ _ _ _ _ h; exact absurd rfl h

/-- A fibre system with two triangles. -/
def two (F G : Fin 3 → Finset V) (hc : ∀ i, (F i).card ≤ 2) (hd : ∀ i i', i ≠ i' → Disjoint (F i) (F i'))
    (hc' : ∀ i, (G i).card ≤ 2) (hd' : ∀ i i', i ≠ i' → Disjoint (G i) (G i'))
    (hs : ∀ v i i', v ∈ F i → v ∈ G i' → (F i).card = 1 ∧ (G i').card = 1) : FibSys V where
  J := Bool
  F := fun b => if b then F else G
  card_le := fun b => by cases b <;> simpa using (by assumption)
  disj := fun b => by cases b <;> simpa using (by assumption)
  single := by
    intro j j' i i' v hjj h1 h2
    cases j <;> cases j'
    · exact absurd rfl hjj
    · exact (hs v i' i h2 h1).2
    · exact (hs v i i' h1 h2).1
    · exact absurd rfl hjj
  three := by
    intro j1 j2 j3 _ _ _ _ h12 h13 h23
    cases j1 <;> cases j2 <;> cases j3 <;> simp_all

variable [Fintype V]

lemma one_mat (F : Fin 3 → Finset V) (hc) (hd) {w : V} {k : Fin 3} (hw : w ∈ F k) (y : V) :
    (one F hc hd).mat w y = ind01 (y ∈ F (k + 1)) - ind01 (y ∈ F (k + 2)) := by
  rw [mat_eq_sum]
  exact (Fintype.sum_eq_single () (fun j hj => absurd rfl hj)).trans ((one F hc hd).contrib_row (j := ()) hw y)

lemma two_mat (F G : Fin 3 → Finset V) (hc hd hc' hd' hs) (w y : V) :
    (two F G hc hd hc' hd' hs).mat w y =
      (two F G hc hd hc' hd' hs).contrib true w y + (two F G hc hd hc' hd' hs).contrib false w y := by
  rw [mat_eq_sum]
  exact Fintype.sum_eq_add true false (by decide) (fun b hb => by cases b <;> simp at hb)

lemma two_contrib_true (F G : Fin 3 → Finset V) (hc hd hc' hd' hs) {w : V} {k : Fin 3} (hw : w ∈ F k)
    (y : V) : (two F G hc hd hc' hd' hs).contrib true w y = ind01 (y ∈ F (k + 1)) - ind01 (y ∈ F (k + 2)) :=
  (two F G hc hd hc' hd' hs).contrib_row (j := true) hw y

lemma two_contrib_false (F G : Fin 3 → Finset V) (hc hd hc' hd' hs) {w : V} {k : Fin 3} (hw : w ∈ G k)
    (y : V) : (two F G hc hd hc' hd' hs).contrib false w y = ind01 (y ∈ G (k + 1)) - ind01 (y ∈ G (k + 2)) :=
  (two F G hc hd hc' hd' hs).contrib_row (j := false) hw y

lemma two_contrib_true_out (F G : Fin 3 → Finset V) (hc hd hc' hd' hs) {w : V} (hw : ∀ k, w ∉ F k)
    (y : V) : (two F G hc hd hc' hd' hs).contrib true w y = 0 :=
  (two F G hc hd hc' hd' hs).contrib_of_not_mem (s := true) hw y

lemma two_contrib_false_out (F G : Fin 3 → Finset V) (hc hd hc' hd' hs) {w : V} (hw : ∀ k, w ∉ G k)
    (y : V) : (two F G hc hd hc' hd' hs).contrib false w y = 0 :=
  (two F G hc hd hc' hd' hs).contrib_of_not_mem (s := false) hw y

end FibSys

/-- Data for gluing the triangles of `Φ` meeting `A` with the triangles of `Ψ` not meeting `A`. -/
structure GlueX (V : Type) [DecidableEq V] where
  A : V → Prop
  B : V → Prop
  Φ : FibSys V
  Ψ : FibSys V
  disjAB : ∀ x, A x → ¬ B x
  X1 : ∀ j, Φ.Meets A j → ∀ i x, x ∈ Φ.F j i → A x ∨ B x
  X2 : ∀ j, Ψ.Meets A j → ∀ i x, x ∈ Ψ.F j i → A x ∨ B x
  C1 : ∀ b j j' i i', Φ.Meets A j → ¬ Ψ.Meets A j' → b ∈ Φ.F j i → b ∈ Ψ.F j' i' →
    (Φ.F j i).card = 1 ∧ (Ψ.F j' i').card = 1 ∧
    (∀ k l, Φ.Meets A k → b ∈ Φ.F k l → k = j) ∧ (∀ k l, ¬ Ψ.Meets A k → b ∈ Ψ.F k l → k = j')

namespace GlueX

variable (G : GlueX V)

/-- The glued fibre system. -/
noncomputable def sys : FibSys V where
  J := {j : G.Φ.J // G.Φ.Meets G.A j} ⊕ {j : G.Ψ.J // ¬ G.Ψ.Meets G.A j}
  F := fun j i => match j with
    | .inl j => G.Φ.F j.1 i
    | .inr j => G.Ψ.F j.1 i
  card_le := fun j i => by cases j <;> apply FibSys.card_le
  disj := fun j i i' h => by cases j <;> exact FibSys.disj _ _ _ _ h
  single := by
    intro j j' i i' v hjj h1 h2
    cases j with
    | inl j => cases j' with
      | inl j' => exact G.Φ.single j.1 j'.1 i i' v (fun h => hjj (congrArg _ (Subtype.ext h))) h1 h2
      | inr j' => exact (G.C1 v j.1 j'.1 i i' j.2 j'.2 h1 h2).1
    | inr j => cases j' with
      | inl j' => exact (G.C1 v j'.1 j.1 i' i j'.2 j.2 h2 h1).2.1
      | inr j' => exact G.Ψ.single j.1 j'.1 i i' v (fun h => hjj (congrArg _ (Subtype.ext h))) h1 h2
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    rcases j1 with j1 | j1 <;> rcases j2 with j2 | j2 <;> rcases j3 with j3 | j3
    · exact G.Φ.three j1.1 j2.1 j3.1 i1 i2 i3 v (fun h => h12 (congrArg _ (Subtype.ext h)))
        (fun h => h13 (congrArg _ (Subtype.ext h))) (fun h => h23 (congrArg _ (Subtype.ext h))) m1 m2 m3
    · exact h12 (congrArg _ (Subtype.ext
        ((G.C1 v j1.1 j3.1 i1 i3 j1.2 j3.2 m1 m3).2.2.1 j2.1 i2 j2.2 m2).symm))
    · exact h13 (congrArg _ (Subtype.ext
        ((G.C1 v j1.1 j2.1 i1 i2 j1.2 j2.2 m1 m2).2.2.1 j3.1 i3 j3.2 m3).symm))
    · exact h23 (congrArg _ (Subtype.ext
        ((G.C1 v j1.1 j2.1 i1 i2 j1.2 j2.2 m1 m2).2.2.2 j3.1 i3 j3.2 m3).symm))
    · exact h23 (congrArg _ (Subtype.ext
        ((G.C1 v j2.1 j1.1 i2 i1 j2.2 j1.2 m2 m1).2.2.1 j3.1 i3 j3.2 m3).symm))
    · exact h13 (congrArg _ (Subtype.ext
        ((G.C1 v j2.1 j1.1 i2 i1 j2.2 j1.2 m2 m1).2.2.2 j3.1 i3 j3.2 m3).symm))
    · exact h12 (congrArg _ (Subtype.ext
        ((G.C1 v j3.1 j1.1 i3 i1 j3.2 j1.2 m3 m1).2.2.2 j2.1 i2 j2.2 m2).symm))
    · exact G.Ψ.three j1.1 j2.1 j3.1 i1 i2 i3 v (fun h => h12 (congrArg _ (Subtype.ext h)))
        (fun h => h13 (congrArg _ (Subtype.ext h))) (fun h => h23 (congrArg _ (Subtype.ext h))) m1 m2 m3

/-- The `Φ`-side of the glued matrix. -/
noncomputable def sideΦ (x y : V) : ℤ := ∑ j : {j : G.Φ.J // G.Φ.Meets G.A j}, G.Φ.contrib j.1 x y
/-- The `Ψ`-side of the glued matrix. -/
noncomputable def sideΨ (x y : V) : ℤ := ∑ j : {j : G.Ψ.J // ¬ G.Ψ.Meets G.A j}, G.Ψ.contrib j.1 x y
/-- The contribution of the triangles of `Ψ` meeting `A`. -/
noncomputable def sideΨA (x y : V) : ℤ := ∑ j : {j : G.Ψ.J // G.Ψ.Meets G.A j}, G.Ψ.contrib j.1 x y

lemma sys_mat (x y : V) : G.sys.mat x y = G.sideΦ x y + G.sideΨ x y :=
  Fintype.sum_sum_type (fun j : {j : G.Φ.J // G.Φ.Meets G.A j} ⊕ {j : G.Ψ.J // ¬ G.Ψ.Meets G.A j} =>
    ∑ i : Fin 3, (ind01 (x ∈ G.sys.F j i) * ind01 (y ∈ G.sys.F j (i + 1)) -
      ind01 (y ∈ G.sys.F j i) * ind01 (x ∈ G.sys.F j (i + 1))))

lemma sideΨ_add (x y : V) : G.sideΨA x y + G.sideΨ x y = G.Ψ.mat x y := by
  unfold sideΨA sideΨ
  rw [Fintype.sum_subtype_add_sum_subtype (G.Ψ.Meets G.A) (fun j => G.Ψ.contrib j x y)]
  rfl

lemma sideΦ_of_A {x : V} (hx : G.A x) (y : V) : G.sideΦ x y = G.Φ.mat x y := by
  unfold sideΦ
  rw [FibSys.mat_eq_sum]
  exact GlueData.sum_sub_of_zero _ (fun j => G.Φ.contrib j x y) (fun j hj =>
    G.Φ.contrib_of_not_mem (G.Φ.not_mem_of_not_meets hj hx) y)

lemma sideΨ_of_A {x : V} (hx : G.A x) (y : V) : G.sideΨ x y = 0 :=
  Finset.sum_eq_zero fun j _ => G.Ψ.contrib_of_not_mem (G.Ψ.not_mem_of_not_meets j.2 hx) y

lemma sideΦ_of_D {x : V} (hA : ¬ G.A x) (hB : ¬ G.B x) (y : V) : G.sideΦ x y = 0 :=
  Finset.sum_eq_zero fun j _ => G.Φ.contrib_of_not_mem (fun i hi => by
    rcases G.X1 j.1 j.2 i x hi with h | h; exacts [hA h, hB h]) y

lemma sideΨ_of_D {x : V} (hA : ¬ G.A x) (hB : ¬ G.B x) (y : V) : G.sideΨ x y = G.Ψ.mat x y := by
  have h0 : G.sideΨA x y = 0 :=
    Finset.sum_eq_zero fun j _ => G.Ψ.contrib_of_not_mem (fun i hi => by
      rcases G.X2 j.1 j.2 i x hi with h | h; exacts [hA h, hB h]) y
  rw [← G.sideΨ_add, h0, zero_add]

/-- **Gluing.** -/
theorem glue_mat (S : Matrix V V ℤ) (hS : ∀ u v, S v u = -S u v)
    (hA : ∀ x y, G.A x → G.Φ.mat x y = S x y) (hD : ∀ x y, ¬ G.A x → ¬ G.B x → G.Ψ.mat x y = S x y)
    (hB : ∀ b b', G.B b → G.B b' → S b b' = G.sideΦ b b' + G.sideΨ b b') : G.sys.mat = S := by
  have rowA : ∀ x y, G.A x → G.sys.mat x y = S x y := by
    intro x y hx
    rw [G.sys_mat, G.sideΦ_of_A hx, G.sideΨ_of_A hx, add_zero, hA x y hx]
  have rowD : ∀ x y, ¬ G.A x → ¬ G.B x → G.sys.mat x y = S x y := by
    intro x y hx hx'
    rw [G.sys_mat, G.sideΦ_of_D hx hx', G.sideΨ_of_D hx hx', zero_add, hD x y hx hx']
  funext x y
  by_cases hxA : G.A x
  · exact rowA x y hxA
  by_cases hxB : G.B x
  · by_cases hyA : G.A y
    · rw [G.sys.mat_skew' y x, rowA y x hyA, hS, neg_neg]
    by_cases hyB : G.B y
    · rw [G.sys_mat]; exact (hB x y hxB hyB).symm
    · rw [G.sys.mat_skew' y x, rowD y x hyA hyB, hS, neg_neg]
  · exact rowD x y hxA hxB

/-- **Gluing ⇒ decomposable**, with the boundary condition in the form "the `A`-triangles of `Φ` and `Ψ`
contribute equally on `B × B`". -/
theorem glue_dec [Fintype V] (S : Matrix V V ℤ) (hS : ∀ u v, S v u = -S u v)
    (hA : ∀ x y, G.A x → G.Φ.mat x y = S x y) (hD : ∀ x y, ¬ G.A x → ¬ G.B x → G.Ψ.mat x y = S x y)
    (hΨB : ∀ b b', G.B b → G.B b' → G.Ψ.mat b b' = S b b')
    (hC2 : ∀ b b', G.B b → G.B b' → G.sideΦ b b' = G.sideΨA b b') : Decomposable S := by
  have := G.glue_mat S hS hA hD (fun b b' hb hb' => by
    rw [← hΨB b b' hb hb', ← G.sideΨ_add, hC2 b b' hb hb'])
  rw [← this]; exact G.sys.decomposable

end GlueX

end QuiverMutation.FeST
