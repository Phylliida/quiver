import QuiverMutation.FeST.Crossing

/-!
# Gluing fibre systems along a separator (SURF4, towards FeST Thm 5.2)

The mechanism of [FeST, Props 4.4, 4.5] in fibre-system form.  The vertex set is split into `A`, `C`, `D`
with no arrows between `A` and `D`.  `Φ` is a fibre system of `S ∖ d` (`d ∈ D`, pushed forward to `V`) and
`Ψ` one of `S ∖ a` (`a ∈ A`).  If no triangle of `Φ` meeting `A` meets `D` and no triangle of `Ψ` meeting `D`
meets `A` (`X1`, `X2`; see the crossing lemma), the triangles of `Φ` meeting `A` together with the triangles of
`Ψ` meeting `D` form a fibre system (`glueSys`), provided every `c ∈ C` lies in at most one such triangle on
each side, in a singleton fibre (`C1Φ`, `C1Ψ`); its matrix is `S` if moreover the entries between vertices of
`C` add up (`glue_mat`).
-/

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

namespace FibSys

/-- The triangle `j` meets the set `P`. -/
def Meets (S : FibSys V) (P : V → Prop) (j : S.J) : Prop := ∃ i x, x ∈ S.F j i ∧ P x

lemma not_mem_of_not_meets (S : FibSys V) {P : V → Prop} {j : S.J} (h : ¬ S.Meets P j) {x : V} (hx : P x)
    (i : Fin 3) : x ∉ S.F j i := fun hm => h ⟨i, x, hm, hx⟩

end FibSys

/-- Data for gluing two fibre systems along `C = (A ∪ D)ᶜ`. -/
structure GlueData (V : Type) [DecidableEq V] where
  A : V → Prop
  D : V → Prop
  Φ : FibSys V
  Ψ : FibSys V
  disjAD : ∀ x, A x → ¬ D x
  X1 : ∀ j, Φ.Meets A j → ¬ Φ.Meets D j
  X2 : ∀ j, Ψ.Meets D j → ¬ Ψ.Meets A j
  C1Φ : ∀ c, ¬ A c → ¬ D c → ∀ j j' i i', Φ.Meets A j → Φ.Meets A j' → c ∈ Φ.F j i → c ∈ Φ.F j' i' →
    j = j' ∧ (Φ.F j i).card = 1
  C1Ψ : ∀ c, ¬ A c → ¬ D c → ∀ j j' i i', Ψ.Meets D j → Ψ.Meets D j' → c ∈ Ψ.F j i → c ∈ Ψ.F j' i' →
    j = j' ∧ (Ψ.F j i).card = 1

namespace GlueData

variable (G : GlueData V)

lemma inC_of_both {v : V} {j : G.Φ.J} {j' : G.Ψ.J} {i i' : Fin 3} (hj : G.Φ.Meets G.A j)
    (hj' : G.Ψ.Meets G.D j') (hv : v ∈ G.Φ.F j i) (hv' : v ∈ G.Ψ.F j' i') : ¬ G.A v ∧ ¬ G.D v :=
  ⟨fun hA => G.X2 j' hj' ⟨i', v, hv', hA⟩, fun hD => G.X1 j hj ⟨i, v, hv, hD⟩⟩

/-- The glued fibre system. -/
noncomputable def sys : FibSys V where
  J := {j : G.Φ.J // G.Φ.Meets G.A j} ⊕ {j : G.Ψ.J // G.Ψ.Meets G.D j}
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
      | inr j' =>
        obtain ⟨hA, hD⟩ := G.inC_of_both j.2 j'.2 h1 h2
        exact (G.C1Φ v hA hD j.1 j.1 i i j.2 j.2 h1 h1).2
    | inr j => cases j' with
      | inl j' =>
        obtain ⟨hA, hD⟩ := G.inC_of_both j'.2 j.2 h2 h1
        exact (G.C1Ψ v hA hD j.1 j.1 i i j.2 j.2 h1 h1).2
      | inr j' => exact G.Ψ.single j.1 j'.1 i i' v (fun h => hjj (congrArg _ (Subtype.ext h))) h1 h2
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    -- if `v` lies on both sides it is in `C`, and two triangles on one side coincide
    have hΦΦ : ∀ (a b : {j : G.Φ.J // G.Φ.Meets G.A j}) (ia ib : Fin 3), ¬ G.A v → ¬ G.D v →
        v ∈ G.Φ.F a.1 ia → v ∈ G.Φ.F b.1 ib → a = b := fun a b ia ib hA hD ha hb =>
      Subtype.ext (G.C1Φ v hA hD a.1 b.1 ia ib a.2 b.2 ha hb).1
    have hΨΨ : ∀ (a b : {j : G.Ψ.J // G.Ψ.Meets G.D j}) (ia ib : Fin 3), ¬ G.A v → ¬ G.D v →
        v ∈ G.Ψ.F a.1 ia → v ∈ G.Ψ.F b.1 ib → a = b := fun a b ia ib hA hD ha hb =>
      Subtype.ext (G.C1Ψ v hA hD a.1 b.1 ia ib a.2 b.2 ha hb).1
    rcases j1 with j1 | j1 <;> rcases j2 with j2 | j2 <;> rcases j3 with j3 | j3
    · exact G.Φ.three j1.1 j2.1 j3.1 i1 i2 i3 v (fun h => h12 (congrArg _ (Subtype.ext h)))
        (fun h => h13 (congrArg _ (Subtype.ext h))) (fun h => h23 (congrArg _ (Subtype.ext h))) m1 m2 m3
    · obtain ⟨hA, hD⟩ := G.inC_of_both j1.2 j3.2 m1 m3
      exact h12 (congrArg _ (hΦΦ j1 j2 i1 i2 hA hD m1 m2))
    · obtain ⟨hA, hD⟩ := G.inC_of_both j1.2 j2.2 m1 m2
      exact h13 (congrArg _ (hΦΦ j1 j3 i1 i3 hA hD m1 m3))
    · obtain ⟨hA, hD⟩ := G.inC_of_both j1.2 j2.2 m1 m2
      exact h23 (congrArg _ (hΨΨ j2 j3 i2 i3 hA hD m2 m3))
    · obtain ⟨hA, hD⟩ := G.inC_of_both j2.2 j1.2 m2 m1
      exact h23 (congrArg _ (hΦΦ j2 j3 i2 i3 hA hD m2 m3))
    · obtain ⟨hA, hD⟩ := G.inC_of_both j2.2 j1.2 m2 m1
      exact h13 (congrArg _ (hΨΨ j1 j3 i1 i3 hA hD m1 m3))
    · obtain ⟨hA, hD⟩ := G.inC_of_both j3.2 j1.2 m3 m1
      exact h12 (congrArg _ (hΨΨ j1 j2 i1 i2 hA hD m1 m2))
    · exact G.Ψ.three j1.1 j2.1 j3.1 i1 i2 i3 v (fun h => h12 (congrArg _ (Subtype.ext h)))
        (fun h => h13 (congrArg _ (Subtype.ext h))) (fun h => h23 (congrArg _ (Subtype.ext h))) m1 m2 m3

/-- The two sides of the glued matrix. -/
noncomputable def sideΦ (x y : V) : ℤ := ∑ j : {j : G.Φ.J // G.Φ.Meets G.A j}, G.Φ.contrib j.1 x y
/-- See `sideΦ`. -/
noncomputable def sideΨ (x y : V) : ℤ := ∑ j : {j : G.Ψ.J // G.Ψ.Meets G.D j}, G.Ψ.contrib j.1 x y

lemma sys_mat (x y : V) : G.sys.mat x y = G.sideΦ x y + G.sideΨ x y :=
  Fintype.sum_sum_type (fun j : {j : G.Φ.J // G.Φ.Meets G.A j} ⊕ {j : G.Ψ.J // G.Ψ.Meets G.D j} =>
    ∑ i : Fin 3, (ind01 (x ∈ G.sys.F j i) * ind01 (y ∈ G.sys.F j (i + 1)) -
      ind01 (y ∈ G.sys.F j i) * ind01 (x ∈ G.sys.F j (i + 1))))

lemma sum_sub_of_zero {ι : Type} [Fintype ι] (P : ι → Prop) (f : ι → ℤ) (h : ∀ j, ¬ P j → f j = 0) :
    ∑ j : {j // P j}, f j.1 = ∑ j, f j := by
  classical
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) f, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rfl
  · exact (h j hj).symm

lemma sideΦ_of_A {x : V} (hx : G.A x) (y : V) : G.sideΦ x y = G.Φ.mat x y := by
  unfold sideΦ
  rw [FibSys.mat_eq_sum]
  exact sum_sub_of_zero _ (fun j => G.Φ.contrib j x y) (fun j hj =>
    G.Φ.contrib_of_not_mem (G.Φ.not_mem_of_not_meets hj hx) y)

lemma sideΨ_of_A {x : V} (hx : G.A x) (y : V) : G.sideΨ x y = 0 := by
  unfold sideΨ
  refine Finset.sum_eq_zero fun j _ => ?_
  exact G.Ψ.contrib_of_not_mem (G.Ψ.not_mem_of_not_meets (G.X2 j.1 j.2) hx) y

lemma sideΨ_of_D {x : V} (hx : G.D x) (y : V) : G.sideΨ x y = G.Ψ.mat x y := by
  unfold sideΨ
  rw [FibSys.mat_eq_sum]
  exact sum_sub_of_zero _ (fun j => G.Ψ.contrib j x y) (fun j hj =>
    G.Ψ.contrib_of_not_mem (G.Ψ.not_mem_of_not_meets hj hx) y)

lemma sideΦ_of_D {x : V} (hx : G.D x) (y : V) : G.sideΦ x y = 0 := by
  unfold sideΦ
  refine Finset.sum_eq_zero fun j _ => ?_
  exact G.Φ.contrib_of_not_mem (G.Φ.not_mem_of_not_meets (G.X1 j.1 j.2) hx) y

/-- **Gluing.** -/
theorem glue_mat (S : Matrix V V ℤ) (hS : ∀ u v, S v u = -S u v) {a d : V} (ha : G.A a) (hd : G.D d)
    (hAD : ∀ x y, G.A x → G.D y → S x y = 0)
    (hΦ : ∀ u v, u ≠ d → v ≠ d → G.Φ.mat u v = S u v) (hΦd : ∀ j i, d ∉ G.Φ.F j i)
    (hΨ : ∀ u v, u ≠ a → v ≠ a → G.Ψ.mat u v = S u v) (hΨa : ∀ j i, a ∉ G.Ψ.F j i)
    (hC2 : ∀ c c', ¬ G.A c → ¬ G.D c → ¬ G.A c' → ¬ G.D c' → S c c' = G.sideΦ c c' + G.sideΨ c c') :
    G.sys.mat = S := by
  have rowA : ∀ x y, G.A x → G.sys.mat x y = S x y := by
    intro x y hx
    rw [G.sys_mat, G.sideΦ_of_A hx, G.sideΨ_of_A hx, add_zero]
    have hxd : x ≠ d := fun h => G.disjAD x hx (h ▸ hd)
    by_cases hyd : y = d
    · subst hyd
      rw [hAD x y hx hd, FibSys.mat_eq_sum]
      exact Finset.sum_eq_zero fun j _ => G.Φ.contrib_of_not_mem' (hΦd j) x
    · exact hΦ x y hxd hyd
  have rowD : ∀ x y, G.D x → G.sys.mat x y = S x y := by
    intro x y hx
    rw [G.sys_mat, G.sideΨ_of_D hx, G.sideΦ_of_D hx, zero_add]
    have hxa : x ≠ a := fun h => G.disjAD a ha (h ▸ hx)
    by_cases hya : y = a
    · subst hya
      rw [hS, hAD y x ha hx, neg_zero, FibSys.mat_eq_sum]
      exact Finset.sum_eq_zero fun j _ => G.Ψ.contrib_of_not_mem' (hΨa j) x
    · exact hΨ x y hxa hya
  funext x y
  by_cases hxA : G.A x
  · exact rowA x y hxA
  by_cases hxD : G.D x
  · exact rowD x y hxD
  by_cases hyA : G.A y
  · rw [G.sys.mat_skew' y x, rowA y x hyA, hS, neg_neg]
  by_cases hyD : G.D y
  · rw [G.sys.mat_skew' y x, rowD y x hyD, hS, neg_neg]
  rw [G.sys_mat]; exact (hC2 x y hxA hxD hyA hyD).symm

end GlueData

end QuiverMutation.FeST
