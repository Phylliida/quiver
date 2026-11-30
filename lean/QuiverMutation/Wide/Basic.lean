import QuiverMutation.ST.Ext1

/-!
# Wide subcategories and perpendicular categories (Route A, Step A)

`docs/lean-ug/ROUTE-A-WIDE-SUBCATEGORIES.md`, §2 Step A. A full subcategory of `Rep k B0` is a
predicate `W : Rep k B0 → Prop`. It is **wide** (`IsWide W`) if it is closed under isomorphism,
kernels, cokernels and extensions. Then it is also closed under images (`IsWide.im`), zero objects
(`IsWide.zero`) and powers `X^p` (`IsWide.pow`).

* `WideGen S`: the smallest wide subcategory containing the objects satisfying `S`
  (`isWide_wideGen`, `WideGen.le`); `wideSpan X` for a family `X : Fin m → Rep k B0`.
* `rperp Z = Z^⊥ = {M : Hom(Z, M) = 0 = Ext¹(Z, M)}` and `lperp Z = ⊥Z`; **Step A**:
  `isWide_rperp`, `isWide_lperp` (from the dimension inequalities of the 6-term sequences; the category
  is hereditary). Intersections of wide subcategories are wide (`IsWide.inf`).
* `IsWProj W G`: `G ∈ W` and `Ext¹(G, N) = 0` for all `N ∈ W` (projective in `W`).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Zero objects and powers -/

/-- A representation is zero if its dimension vector is zero. -/
def IsZeroRep (X : Rep k B0) : Prop := X.dimv = 0

lemma isZeroRep_iff (X : Rep k B0) : IsZeroRep X ↔ ∀ i, Subsingleton (X.V i) := by
  unfold IsZeroRep Rep.dimv
  constructor
  · intro h i
    have := congrFun h i
    simp only [Pi.zero_apply, Nat.cast_eq_zero] at this
    exact Module.finrank_zero_iff.1 this
  · intro h
    funext i
    have := h i
    simp

/-- Zero representations are isomorphic. -/
noncomputable def RepIso.ofZero {X Y : Rep k B0} (hX : IsZeroRep X) (hY : IsZeroRep Y) :
    RepIso X Y where
  e i := @LinearEquiv.ofSubsingleton k _ _ _ _ _ _ _ ((isZeroRep_iff X).1 hX i)
    ((isZeroRep_iff Y).1 hY i)
  comm _ j _ _ := @Subsingleton.elim _ ((isZeroRep_iff Y).1 hY j) _ _

lemma isZeroRep_kerRep_id (X : Rep k B0) : IsZeroRep (kerRep (HomSp.id X)) := by
  rw [isZeroRep_iff]
  intro i
  refine ⟨fun x y => Subtype.ext ?_⟩
  have hx : (x : X.V i) = 0 := x.2
  have hy : (y : X.V i) = 0 := y.2
  rw [hx, hy]

/-- `v ↦ (v, 0)`: the first `p` coordinates of `V^(p+1)`. -/
def snocZero (V : Type) [AddCommGroup V] [Module k V] (p : ℕ) : (Fin p → V) →ₗ[k] (Fin (p + 1) → V) where
  toFun v := Fin.snoc (α := fun _ => V) v 0
  map_add' v w := funext fun c => Fin.lastCases (by simp) (fun c' => by simp) c
  map_smul' r v := funext fun c => Fin.lastCases (by simp) (fun c' => by simp) c

@[simp] lemma snocZero_castSucc (V : Type) [AddCommGroup V] [Module k V] (p : ℕ) (v : Fin p → V)
    (c : Fin p) : snocZero (k := k) V p v (Fin.castSucc c) = v c := by
  simp [snocZero]

@[simp] lemma snocZero_last (V : Type) [AddCommGroup V] [Module k V] (p : ℕ) (v : Fin p → V) :
    snocZero (k := k) V p v (Fin.last p) = 0 := by
  simp [snocZero]

/-- The short exact sequence `0 → X^p → X^(p+1) → X → 0` (first `p` coordinates, last coordinate). -/
def powSuccSES (X : Rep k B0) (p : ℕ) : SES (X.pow p) (X.pow (p + 1)) X where
  f := ⟨fun i => snocZero (k := k) (X.V i) p,
    mem_HomSp.2 fun i j a => LinearMap.ext fun v => funext fun c => by
      refine Fin.lastCases ?_ (fun c' => ?_) c
      · change X.arr i j a (snocZero (k := k) (X.V i) p v (Fin.last p)) =
          snocZero (k := k) (X.V j) p (fun c => X.arr i j a (v c)) (Fin.last p)
        simp
      · change X.arr i j a (snocZero (k := k) (X.V i) p v (Fin.castSucc c')) =
          snocZero (k := k) (X.V j) p (fun c => X.arr i j a (v c)) (Fin.castSucc c')
        simp⟩
  g := ⟨fun _ => LinearMap.proj (Fin.last p), mem_HomSp.2 fun _ _ _ => LinearMap.ext fun _ => rfl⟩
  inj i := by
    intro v w h
    funext c
    have : snocZero (k := k) (X.V i) p v (Fin.castSucc c) =
        snocZero (k := k) (X.V i) p w (Fin.castSucc c) := congrFun h (Fin.castSucc c)
    rwa [snocZero_castSucc, snocZero_castSucc] at this
  surj i := by
    intro x
    refine ⟨Function.update 0 (Fin.last p) x, ?_⟩
    change Function.update (0 : Fin (p + 1) → X.V i) (Fin.last p) x (Fin.last p) = x
    simp
  exact i := by
    intro y
    constructor
    · intro hy
      refine ⟨fun j => y (Fin.castSucc j), funext fun c => ?_⟩
      refine Fin.lastCases ?_ (fun c' => ?_) c
      · change snocZero (k := k) (X.V i) p _ (Fin.last p) = y (Fin.last p)
        rw [snocZero_last]
        exact hy.symm
      · change snocZero (k := k) (X.V i) p _ (Fin.castSucc c') = y (Fin.castSucc c')
        rw [snocZero_castSucc]
    · rintro ⟨v, rfl⟩
      change snocZero (k := k) (X.V i) p v (Fin.last p) = 0
      exact snocZero_last _ _ _

/-! ### Wide subcategories -/

/-- A full subcategory (a predicate on representations) is **wide** if it is closed under
isomorphism, kernels, cokernels and extensions. -/
structure IsWide (W : Rep k B0 → Prop) : Prop where
  iso : ∀ {X Y : Rep k B0}, RepIso X Y → W X → W Y
  ker : ∀ {X Y : Rep k B0} (φ : HomSp X Y), W X → W Y → W (kerRep φ)
  coker : ∀ {X Y : Rep k B0} (φ : HomSp X Y), W X → W Y → W (cokerRep φ)
  ext : ∀ {A B C : Rep k B0}, SES A B C → W A → W C → W B

/-- The image of `φ : X → Y` is `ker (Y → coker φ)`. -/
noncomputable def imIsoKer {X Y : Rep k B0} (φ : HomSp X Y) :
    RepIso (imRep φ) (kerRep (cokerProj φ)) where
  e i := LinearEquiv.ofEq _ _ (Submodule.ker_mkQ (LinearMap.range (φ.1 i))).symm
  comm _ _ _ _ := rfl

namespace IsWide

variable {W : Rep k B0 → Prop} (hW : IsWide W)
include hW

/-- Wide subcategories are closed under images. -/
theorem im {X Y : Rep k B0} (φ : HomSp X Y) (hX : W X) (hY : W Y) : W (imRep φ) :=
  hW.iso (imIsoKer φ).symm (hW.ker _ hY (hW.coker φ hX hY))

/-- A nonempty wide subcategory contains every zero representation. -/
theorem zero {X Z : Rep k B0} (hX : W X) (hZ : IsZeroRep Z) : W Z :=
  hW.iso (RepIso.ofZero (isZeroRep_kerRep_id X) hZ) (hW.ker _ hX hX)

/-- Wide subcategories are closed under powers `X^p`. -/
theorem pow {X : Rep k B0} (hX : W X) (p : ℕ) : W (X.pow p) := by
  induction p with
  | zero =>
    refine hW.zero hX ?_
    rw [isZeroRep_iff]
    intro i
    change Subsingleton (Fin 0 → X.V i)
    infer_instance
  | succ p ih => exact hW.ext (powSuccSES X p) ih hX

/-- The intersection of two wide subcategories is wide. -/
theorem inf {W' : Rep k B0 → Prop} (hW' : IsWide W') : IsWide fun M => W M ∧ W' M where
  iso e h := ⟨hW.iso e h.1, hW'.iso e h.2⟩
  ker φ hX hY := ⟨hW.ker φ hX.1 hY.1, hW'.ker φ hX.2 hY.2⟩
  coker φ hX hY := ⟨hW.coker φ hX.1 hY.1, hW'.coker φ hX.2 hY.2⟩
  ext E hA hC := ⟨hW.ext E hA.1 hC.1, hW'.ext E hA.2 hC.2⟩

end IsWide

/-- The whole category is wide. -/
theorem isWide_top : IsWide (fun _ : Rep k B0 => True) :=
  ⟨fun _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

/-! ### The wide subcategory generated by a class of objects -/

/-- The smallest wide subcategory containing the objects satisfying `S`. -/
inductive WideGen (S : Rep k B0 → Prop) : Rep k B0 → Prop
  | base {X : Rep k B0} : S X → WideGen S X
  | iso {X Y : Rep k B0} : RepIso X Y → WideGen S X → WideGen S Y
  | ker {X Y : Rep k B0} (φ : HomSp X Y) : WideGen S X → WideGen S Y → WideGen S (kerRep φ)
  | coker {X Y : Rep k B0} (φ : HomSp X Y) : WideGen S X → WideGen S Y → WideGen S (cokerRep φ)
  | ext {A B C : Rep k B0} : SES A B C → WideGen S A → WideGen S C → WideGen S B

theorem isWide_wideGen (S : Rep k B0 → Prop) : IsWide (WideGen S) :=
  ⟨WideGen.iso, WideGen.ker, WideGen.coker, WideGen.ext⟩

/-- `WideGen S` is contained in every wide subcategory containing `S`. -/
theorem WideGen.le {S W : Rep k B0 → Prop} (hW : IsWide W) (hSW : ∀ X, S X → W X) {X : Rep k B0}
    (h : WideGen S X) : W X := by
  induction h with
  | base h => exact hSW _ h
  | iso e _ ih => exact hW.iso e ih
  | ker φ _ _ ihX ihY => exact hW.ker φ ihX ihY
  | coker φ _ _ ihX ihY => exact hW.coker φ ihX ihY
  | ext E _ _ ihA ihC => exact hW.ext E ihA ihC

theorem WideGen.mono {S S' : Rep k B0 → Prop} (hSS' : ∀ X, S X → S' X) {X : Rep k B0}
    (h : WideGen S X) : WideGen S' X :=
  WideGen.le (isWide_wideGen S') (fun Y hY => WideGen.base (hSS' Y hY)) h

/-- The wide subcategory `C(X)` generated by a family `X : Fin m → Rep k B0` (and the zero
objects, so that `C(∅) = 0`). -/
def wideSpan {m : ℕ} (X : Fin m → Rep k B0) : Rep k B0 → Prop :=
  WideGen fun M => IsZeroRep M ∨ ∃ a, X a = M

theorem isWide_wideSpan {m : ℕ} (X : Fin m → Rep k B0) : IsWide (wideSpan X) :=
  isWide_wideGen _

theorem mem_wideSpan {m : ℕ} (X : Fin m → Rep k B0) (a : Fin m) : wideSpan X (X a) :=
  WideGen.base (Or.inr ⟨a, rfl⟩)

theorem wideSpan_zero {m : ℕ} (X : Fin m → Rep k B0) {M : Rep k B0} (hM : IsZeroRep M) :
    wideSpan X M :=
  WideGen.base (Or.inl hM)

/-- `C(X)` is the smallest wide subcategory containing `X` and the zero objects. -/
theorem wideSpan_le {m : ℕ} (X : Fin m → Rep k B0) {W : Rep k B0 → Prop} (hW : IsWide W)
    (hz : ∀ M, IsZeroRep M → W M) (hX : ∀ a, W (X a)) {M : Rep k B0} (hM : wideSpan X M) : W M :=
  WideGen.le hW (fun _ h => h.elim (hz _) fun ⟨a, e⟩ => e ▸ hX a) hM

/-! ### Perpendicular categories (Step A) -/

/-- The right perpendicular category `Z^⊥ = {M : Hom(Z, M) = 0 = Ext¹(Z, M)}`. -/
def rperp (Z : Rep k B0) (M : Rep k B0) : Prop := homDim Z M = 0 ∧ extDim1 Z M = 0

/-- The left perpendicular category `⊥Z = {M : Hom(M, Z) = 0 = Ext¹(M, Z)}`. -/
def lperp (Z : Rep k B0) (M : Rep k B0) : Prop := homDim M Z = 0 ∧ extDim1 M Z = 0

/-- **Step A** (right perpendicular): `Z^⊥` is closed under isomorphisms, kernels, cokernels and
extensions. -/
theorem isWide_rperp (Z : Rep k B0) : IsWide (rperp Z) where
  iso e h := by
    unfold rperp
    rw [← homDim_congr (RepIso.refl Z) e, ← extDim1_congr (RepIso.refl Z) e]
    exact h
  ker φ hX hY := by
    have him : homDim Z (imRep φ) = 0 :=
      Nat.le_zero.1 ((homDim_le_of_injective Z (imIncl φ) (imIncl_injective φ)).trans_eq hY.1)
    refine ⟨Nat.le_zero.1 ((homDim_le_of_injective Z (kerIncl φ) (kerIncl_injective φ)).trans_eq hX.1),
      Nat.le_zero.1 ?_⟩
    have := (imSESLeft φ).extDim1_post_A Z
    rw [him, hX.2] at this
    exact this
  coker φ hX hY := by
    have him : extDim1 Z (imRep φ) = 0 :=
      Nat.le_zero.1 ((extDim1_le_of_surjective Z (imProj φ) (imProj_surjective φ)).trans_eq hX.2)
    refine ⟨Nat.le_zero.1 ?_, Nat.le_zero.1 ?_⟩
    · have := (imSESRight φ).homDim_post_C Z
      rw [him, hY.1] at this
      exact this
    · have := (imSESRight φ).extDim1_post_C Z
      rw [hY.2] at this
      exact this
  ext E hA hC := by
    refine ⟨Nat.le_zero.1 ?_, Nat.le_zero.1 ?_⟩
    · have := E.homDim_post_B Z
      rw [hA.1, hC.1] at this
      exact this
    · have := E.extDim1_post_B Z
      rw [hA.2, hC.2] at this
      exact this

/-- **Step A** (left perpendicular): `⊥Z` is closed under isomorphisms, kernels, cokernels and
extensions. -/
theorem isWide_lperp (Z : Rep k B0) : IsWide (lperp Z) where
  iso e h := by
    unfold lperp
    rw [← homDim_congr e (RepIso.refl Z), ← extDim1_congr e (RepIso.refl Z)]
    exact h
  ker φ hX hY := by
    have him : extDim1 (imRep φ) Z = 0 :=
      Nat.le_zero.1 ((extDim1_le_of_injective Z (imIncl φ) (imIncl_injective φ)).trans_eq hY.2)
    refine ⟨Nat.le_zero.1 ?_, Nat.le_zero.1 ?_⟩
    · have := (imSESLeft φ).homDim_pre_A Z
      rw [hX.1, him] at this
      exact this
    · have := (imSESLeft φ).extDim1_pre_A Z
      rw [hX.2] at this
      exact this
  coker φ hX hY := by
    have him : homDim (imRep φ) Z = 0 :=
      Nat.le_zero.1 ((homDim_le_of_surjective Z (imProj φ) (imProj_surjective φ)).trans_eq hX.1)
    refine ⟨Nat.le_zero.1 ?_, Nat.le_zero.1 ?_⟩
    · have := (imSESRight φ).homDim_pre_C Z
      rw [hY.1] at this
      exact this
    · have := (imSESRight φ).extDim1_pre_C Z
      rw [him, hY.2] at this
      exact this
  ext E hA hC := by
    refine ⟨Nat.le_zero.1 ?_, Nat.le_zero.1 ?_⟩
    · have := E.homDim_pre_B Z
      rw [hA.1, hC.1] at this
      exact this
    · have := E.extDim1_pre_B Z
      rw [hA.2, hC.2] at this
      exact this

/-- `(Z_1, …, Z_m)^⊥`: the right perpendicular category of a family. -/
def rperpFam {m : ℕ} (Z : Fin m → Rep k B0) (M : Rep k B0) : Prop := ∀ a, rperp (Z a) M

/-- `⊥(Z_1, …, Z_m)`: the left perpendicular category of a family. -/
def lperpFam {m : ℕ} (Z : Fin m → Rep k B0) (M : Rep k B0) : Prop := ∀ a, lperp (Z a) M

theorem isWide_rperpFam {m : ℕ} (Z : Fin m → Rep k B0) : IsWide (rperpFam Z) where
  iso e h a := (isWide_rperp (Z a)).iso e (h a)
  ker φ hX hY a := (isWide_rperp (Z a)).ker φ (hX a) (hY a)
  coker φ hX hY a := (isWide_rperp (Z a)).coker φ (hX a) (hY a)
  ext E hA hC a := (isWide_rperp (Z a)).ext E (hA a) (hC a)

theorem isWide_lperpFam {m : ℕ} (Z : Fin m → Rep k B0) : IsWide (lperpFam Z) where
  iso e h a := (isWide_lperp (Z a)).iso e (h a)
  ker φ hX hY a := (isWide_lperp (Z a)).ker φ (hX a) (hY a)
  coker φ hX hY a := (isWide_lperp (Z a)).coker φ (hX a) (hY a)
  ext E hA hC a := (isWide_lperp (Z a)).ext E (hA a) (hC a)

/-! ### Projective objects of a subcategory -/

/-- `G` is projective in `W`: `G ∈ W` and `Ext¹(G, N) = 0` for every `N ∈ W`. -/
def IsWProj (W : Rep k B0 → Prop) (G : Rep k B0) : Prop :=
  W G ∧ ∀ N, W N → extDim1 G N = 0

end QuiverMutation.ST
