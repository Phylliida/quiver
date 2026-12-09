import QuiverMutation.Restoring.Free

/-!
# Rank two ⇒ the restoring group is free (RESTO, T6)

Wiki `RESTORING-GROUPS.md`, row "rank 2"; prover Theorem 1, improved-gadget-3.txt lines 5417–5475
(`𝒢(P) ≅ π₁(Γ_P, P)`, the fundamental group of the graph of matrices and commuting panels).

* `TG P`: the groupoid of bijections between frozen-extension sets; `phi` sends a corner–panel edge to the
  canonical flip word; `Psi0 = lift phi : FG P ⥤ TG P`.
* `psi_pathTo`: the image of the path of a word is the action of the word on frozen extensions.
* `hom_shape`: every morphism out of `P` in the free groupoid is the path of a word (possibly followed by one
  edge into a panel).
* `endEquiv`: `End P ≃* restoringGroup P` (surjective by `psi_pathTo`; injective by kernel determination,
  `moves_nil_of_tr`, and `pathTo_moves`).
* **`restoringGroup_isFree`**: for an all-even skew `P` of rank `2` with a strictly positive kernel vector
  with strict budgets, the restoring group is free (Mathlib's Nielsen–Schreier machinery:
  `IsFreeGroupoid.endIsFreeOfConnectedFree`).
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc CategoryTheory

variable {n : ℕ} {P : Mat n}

/-! ### Words acting between extension sets -/

/-- The action of a word from `B` to `C` on frozen extensions. -/
def extMapG {B C : Mat n} (w : List (Fin n)) (h : mutateSeq w B = C) : Ext B → Ext C
  | ⟨m, E, hE⟩ => ⟨m, actW w E, hE.1.gmutateSeq _, by rw [actBlock_gmutateSeq, hE.2]; exact h⟩

lemma rev_target {B C : Mat n} (w : List (Fin n)) (h : mutateSeq w B = C) : mutateSeq w.reverse C = B := by
  rw [← h]; exact mutateSeq_reverse_mutateSeq w B

/-- The bijection of frozen-extension sets induced by a word. -/
def extEquiv {B C : Mat n} (w : List (Fin n)) (h : mutateSeq w B = C) : Ext B ≃ Ext C where
  toFun := extMapG w h
  invFun := extMapG w.reverse (rev_target w h)
  left_inv := by
    rintro ⟨m, E, hE⟩
    exact ext_eq (actW_reverse_actW w E)
  right_inv := by
    rintro ⟨m, E, hE⟩
    exact ext_eq (actW_actW_reverse w E)

/-! ### The target groupoid -/

/-- The matrix of a vertex of the panel graph. -/
def mat : PV P → Mat n
  | Sum.inl B => B.1
  | Sum.inr q => q.1.2

/-- Vertices of the panel graph, with bijections of frozen-extension sets as morphisms. -/
def TG (P : Mat n) : Type := PV P

instance tgGroupoid : Groupoid (TG P) where
  Hom x y := Ext (mat x) ≃ Ext (mat y)
  id x := Equiv.refl _
  comp f g := f.trans g
  id_comp f := Equiv.refl_trans f
  comp_id f := Equiv.trans_refl f
  assoc f g h := Equiv.trans_assoc f g h
  inv f := f.symm
  inv_comp f := Equiv.symm_trans_self f
  comp_inv f := Equiv.self_trans_symm f

/-- A morphism of `TG P` as a bijection. -/
def tgEquiv {x y : TG P} (f : x ⟶ y) : Ext (mat x) ≃ Ext (mat y) := f

/-- Apply a morphism of `TG P`. -/
def tgApp {x y : TG P} (f : x ⟶ y) (a : Ext (mat x)) : Ext (mat y) := tgEquiv f a

lemma tg_comp_apply {x y z : TG P} (f : x ⟶ y) (g : y ⟶ z) (a : Ext (mat x)) :
    tgApp (f ≫ g) a = tgApp g (tgApp f a) := rfl

lemma tg_inv_apply {x y : TG P} (f : x ⟶ y) (a : Ext (mat y)) :
    tgApp (Groupoid.inv f) a = (tgEquiv f).symm a := rfl

lemma tg_id_apply (x : TG P) (a : Ext (mat x)) : tgApp (𝟙 x) a = a := rfl

lemma adjWord {B : Mat n} {q : Finset (Fin n) × Mat n} (h : Adj B q) : mutateSeq (flipList B q.1) B = q.2 := by
  obtain ⟨k, rfl⟩ := h; rfl

/-- The image of an edge. -/
def phiMap : ∀ (x y : PV P), (x ⟶ y) → (Ext (mat x) ≃ Ext (mat y))
  | Sum.inl B, Sum.inr q, e => extEquiv (flipList B.1 q.1.1) (adjWord e.down)
  | Sum.inl _, Sum.inl _, e => PEmpty.elim e
  | Sum.inr _, Sum.inl _, e => PEmpty.elim e
  | Sum.inr _, Sum.inr _, e => PEmpty.elim e

/-- The prefunctor sending an edge to its flip word. -/
def phi : PV P ⥤q TG P where
  obj x := x
  map {x y} e := phiMap x y e

/-- The functor from the free groupoid. -/
def Psi0 : FG P ⥤ TG P := Quiver.FreeGroupoid.lift phi

lemma psi_edge (B : Mat n) (hB : Reach P B) (q : PanelKey P) (h : Adj B q.1) :
    Psi0.map (edge B hB q h) = extEquiv (flipList B q.1.1) (adjWord h) := by
  have := Prefunctor.congr_hom (Quiver.FreeGroupoid.lift_spec (phi (P := P)))
    (X := Sum.inl ⟨B, hB⟩) (Y := Sum.inr q) ⟨h⟩
  simpa using this

lemma count_map_inl' {m : ℕ} (l : List (Fin n)) (i : Fin n) :
    @List.count (Fin n ⊕ Fin m) instBEqOfDecidableEq (Sum.inl i) (l.map Sum.inl) = l.count i := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases h : a = i <;> simp [h]

lemma count_map_inr' {m : ℕ} (l : List (Fin n)) (f : Fin m) :
    @List.count (Fin n ⊕ Fin m) instBEqOfDecidableEq (Sum.inr f) (l.map Sum.inl) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma flip_pair_parity {B : Mat n} (hG : Good2 B) (k i : Fin n) :
    ((flipList B (cls B k)).count i + (flipList (mutate k B) (cls B k)).count i) % 2 = [k].count i % 2 := by
  have hp := count_flip_mutate hG (self_mem_cls hG.skew k) i
  by_cases hik : i = k
  · subst hik
    rw [List.count_cons_self] at hp
    rw [List.count_cons_self, List.count_nil]
    omega
  · rw [List.count_cons_of_ne (Ne.symm hik)] at hp
    rw [List.count_cons_of_ne (Ne.symm hik), List.count_nil]
    omega

section Strict

variable {v : Vec n} (hP : IsStrictSource P v) (hr : P.rank ≤ 2)
include hP hr

/-- The image of a mutation is the mutation acting on frozen extensions. -/
lemma psi_letter (B : Mat n) (hB : Reach P B) (k : Fin n) (B' : Mat n) (hB' : Reach P B')
    (h : mutate k B = B') (a : Ext B) :
    tgApp (Psi0.map (letterHom hP hr B hB k B' hB' h)) a = extMapG [k] h a := by
  have hG := good2_of_reach hP hr hB
  unfold letterHom
  rw [Functor.map_comp, tg_comp_apply, Groupoid.inv_eq_inv, Functor.map_inv, ← Groupoid.inv_eq_inv,
    tg_inv_apply, psi_edge, psi_edge]
  rcases a with ⟨m, E, hE⟩
  simp only [tgEquiv, tgApp, extEquiv, extMapG, panelOf_val, pkey]
  refine ext_eq ?_
  rw [← actW_append]
  -- the parity lemma on the extension
  have hL : PZ E (fun x => ∃ i ∈ cls B k, x = Sum.inl i) := by
    rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
    have := pz_cls hG k i j hi hj
    rw [← hE.2] at this
    exact this
  have hsub : ∀ x ∈ flipList B (cls B k) ++ (flipList B' (cls B k)).reverse, x ∈ cls B k := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact flipList_sub _ _ x hx
    · exact flipList_sub _ _ x (List.mem_reverse.1 hx)
  refine gmutateSeq_parity hL ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact ⟨i, hsub i hi, rfl⟩
  · intro x hx
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
    exact ⟨k, self_mem_cls hG.skew k, hx⟩
  · intro x
    rcases x with i | f
    · rw [count_map_inl', count_map_inl', List.count_append, List.count_reverse, ← h]
      exact flip_pair_parity hG k i
    · rw [count_map_inr', count_map_inr']

/-- The image of the path of a word is the action of the word. -/
theorem psi_pathTo : ∀ (w : List (Fin n)) (B : Mat n) (hB : Reach P B) (C : Mat n) (hC : Reach P C)
    (h : mutateSeq w B = C) (a : Ext B), tgApp (Psi0.map (pathTo hP hr B hB w C hC h)) a = extMapG w h a
  | [], B, hB, C, hC, h, a => by
    change B = C at h
    subst h
    rcases a with ⟨m, E, hE⟩
    simp only [pathTo, eqToHom_refl]
    rfl
  | k :: w, B, hB, C, hC, h, a => by
    simp only [pathTo]
    rw [Functor.map_comp, tg_comp_apply, psi_letter hP hr, psi_pathTo w]
    rcases a with ⟨m, E, hE⟩
    rfl

/-! ### Every loop is the path of a word -/

/-- Telescoping through one panel. -/
lemma pathTo_panel (q : PanelKey P) : ∀ (l : List (Fin n)) (B : Mat n) (hB : Reach P B) (a : Adj B q.1)
    (C : Mat n) (hC : Reach P C) (c : Adj C q.1) (h : mutateSeq l B = C), (∀ x ∈ l, x ∈ q.1.1) →
    pathTo hP hr B hB l C hC h = edge B hB q a ≫ Groupoid.inv (edge C hC q c)
  | [], B, hB, a, C, hC, c, h, _ => by
    change B = C at h
    subst h
    simp [pathTo]
  | x :: l, B, hB, a, C, hC, c, h, hl => by
    obtain ⟨k₀, hk₀⟩ := a
    have hx : x ∈ cls B k₀ := by
      have := hl x (by simp); rw [hk₀] at this; exact this
    have a' : Adj (mutate x B) q.1 := ⟨k₀, by rw [hk₀, pkey_mutate hP hr hB hx]⟩
    have hl' : ∀ y ∈ l, y ∈ q.1.1 := fun y hy => hl y (by simp [hy])
    simp only [pathTo]
    rw [pathTo_panel q l (mutate x B) (hB.mutate x) a' C hC c h hl']
    unfold letterHom
    have ep : panelOf B hB x = q := Subtype.ext (by rw [panelOf_val, hk₀, pkey_eq_of_mem hP hr hB hx])
    simp only [Category.assoc]
    rw [← Category.assoc (Groupoid.inv _), edge_back (hB.mutate x) ep]
    have key : ∀ (q₁ q₂ : PanelKey P) (e : q₁ = q₂) (a₁ : Adj B q₁.1) (a₂ : Adj B q₂.1),
        edge B hB q₁ a₁ ≫ eqToHom (po_congr e) = edge B hB q₂ a₂ := by
      intro q₁ q₂ e a₁ a₂; subst e; simp
    rw [← Category.assoc, key _ _ ep]

/-- Two corners of one panel are joined by the path of a word through that panel. -/
lemma corner_corner (q : PanelKey P) (B : Mat n) (hB : Reach P B) (a : Adj B q.1) (C : Mat n)
    (hC : Reach P C) (c : Adj C q.1) :
    ∃ l h, edge B hB q a ≫ Groupoid.inv (edge C hC q c) = pathTo hP hr B hB l C hC h := by
  obtain ⟨k, hk⟩ := a
  obtain ⟨k', hk'⟩ := c
  have e1 : cls C k' = cls B k := by
    have := congrArg Prod.fst (hk.symm.trans hk'); exact this.symm
  have e2 : can C (cls B k) = can B (cls B k) := by
    have := congrArg Prod.snd (hk.symm.trans hk'); simp only [pkey] at this
    conv_lhs => rw [← e1]
    exact this.symm
  refine ⟨flipList B (cls B k) ++ (flipList C (cls B k)).reverse, ?_, ?_⟩
  · rw [mutateSeq_append]
    change mutateSeq _ (can B (cls B k)) = C
    rw [← e2]; exact mutateSeq_reverse_mutateSeq _ C
  · refine (pathTo_panel hP hr q _ B hB ⟨k, hk⟩ C hC ⟨k', hk'⟩ _ ?_).symm
    intro x hx
    rw [hk]
    rcases List.mem_append.1 hx with hx | hx
    · exact flipList_sub _ _ x hx
    · exact flipList_sub _ _ x (List.mem_reverse.1 hx)

/-- The base vertex. -/
abbrev base (P : Mat n) : FG P := mo P (Reach.refl P)

/-- The shape of a morphism out of the base vertex. -/
def HomShape : (x : PV P) → (base P ⟶ (⟨x⟩ : FG P)) → Prop
  | Sum.inl B, f => ∃ w h, f = pathTo hP hr P (Reach.refl P) w B.1 B.2 h
  | Sum.inr q, f => ∃ (B : Mat n) (hB : Reach P B) (w : List (Fin n)) (h : mutateSeq w P = B) (a : Adj B q.1),
      f = pathTo hP hr P (Reach.refl P) w B hB h ≫ edge B hB q a

omit hP hr in
lemma quot_cons {a y x : PV P}
    (p : @Quiver.Path (Quiver.Symmetrify (PV P)) (Quiver.symmetrifyQuiver (PV P)) a y)
    (e : @Quiver.Hom (Quiver.Symmetrify (PV P)) (Quiver.symmetrifyQuiver (PV P)) y x) :
    @Eq ((⟨a⟩ : FG P) ⟶ (⟨x⟩ : FG P)) (Quot.mk _ (Quiver.Path.cons p e))
      ((Quot.mk _ p : (⟨a⟩ : FG P) ⟶ (⟨y⟩ : FG P)) ≫
        (Quot.mk _ (Quiver.Path.cons Quiver.Path.nil e) : (⟨y⟩ : FG P) ⟶ (⟨x⟩ : FG P))) := rfl

/-- Path induction for `hom_shape`. -/
theorem hom_shape_path : ∀ (x : PV P)
    (p : @Quiver.Path (Quiver.Symmetrify (PV P)) _ (Sum.inl ⟨P, Reach.refl P⟩) x),
    HomShape hP hr x (Quot.mk _ p : base P ⟶ (⟨x⟩ : FG P)) := by
  intro x p
  induction p with
  | nil =>
    refine ⟨[], rfl, ?_⟩
    simp [pathTo]
    rfl
  | cons p e ih =>
    rename_i y x
    erw [quot_cons p e]
    rcases y with B' | q' <;> rcases x with B'' | q'' <;> rcases e with a | a
    · exact a.elim
    · exact a.elim
    · obtain ⟨w, h, hw⟩ := ih
      refine ⟨B'.1, B'.2, w, h, a.down, ?_⟩
      erw [hw]
      rfl
    · exact a.elim
    · exact a.elim
    · obtain ⟨B, hB, w, h, b, hw⟩ := ih
      subst h
      obtain ⟨l, hl, hc⟩ := corner_corner hP hr q' _ hB b B''.1 B''.2 a.down
      refine ⟨w ++ l, by rw [mutateSeq_append]; exact hl, ?_⟩
      erw [hw]
      rw [pathTo_append hP hr w l, ← hc]
      exact Category.assoc _ _ _
    · exact a.elim
    · exact a.elim

/-- **Every morphism out of the base vertex is the path of a word** (followed by one edge if it ends at a
panel). -/
theorem hom_shape : ∀ (x : PV P) (f : base P ⟶ (⟨x⟩ : FG P)), HomShape hP hr x f := by
  intro x f
  rcases f with ⟨p⟩
  exact hom_shape_path hP hr x p

lemma hom_from_base (y : FG P) : Nonempty (base P ⟶ y) := by
  obtain ⟨x⟩ := y
  rcases x with ⟨B, w, hw⟩ | ⟨q, B, k, hB, hq⟩
  · exact ⟨pathTo hP hr P (Reach.refl P) w B ⟨w, hw⟩ hw⟩
  · obtain ⟨u, hu⟩ := hB
    exact ⟨pathTo hP hr P (Reach.refl P) u B ⟨u, hu⟩ hu ≫ edge B ⟨u, hu⟩ ⟨q, B, k, ⟨u, hu⟩, hq⟩ ⟨k, hq⟩⟩

lemma fg_connected : IsConnected (FG P) := by
  haveI : Nonempty (FG P) := ⟨base P⟩
  apply zigzag_isConnected
  intro y₁ y₂
  obtain ⟨f₁⟩ := hom_from_base hP hr y₁
  obtain ⟨f₂⟩ := hom_from_base hP hr y₂
  exact (Zigzag.of_hom f₁).symm.trans (Zigzag.of_hom f₂)

omit hP hr in
/-- The action of loops on frozen extensions. -/
def endHom : End (base P) →* Equiv.Perm (Ext P) where
  toFun f := tgEquiv (Psi0.map f)
  map_one' := by
    show tgEquiv (Psi0.map (𝟙 (base P))) = 1
    rw [CategoryTheory.Functor.map_id]; rfl
  map_mul' f g := by
    show tgEquiv (Psi0.map (g ≫ f)) = _
    rw [CategoryTheory.Functor.map_comp]; rfl

lemma endHom_pathTo (w : List (Fin n)) (h : mutateSeq w P = P) :
    endHom (pathTo hP hr P (Reach.refl P) w P (Reach.refl P) h) = actPerm (show Restores P w from h) := by
  ext1 a
  have := psi_pathTo hP hr w P (Reach.refl P) P (Reach.refl P) h a
  rcases a with ⟨m, E, hE⟩
  exact this

lemma endHom_mem (f : End (base P)) : endHom f ∈ restoringGroup P := by
  obtain ⟨w, h, rfl⟩ := hom_shape hP hr (Sum.inl ⟨P, Reach.refl P⟩) f
  rw [endHom_pathTo hP hr]
  exact actPerm_mem _

/-- Loops at `P` in the free groupoid of the panel graph, onto the restoring group. -/
def endHom' : End (base P) →* restoringGroup P := endHom.codRestrict _ (endHom_mem hP hr)

lemma endHom'_bijective : Function.Bijective (endHom' hP hr) := by
  constructor
  · rw [injective_iff_map_eq_one]
    intro f hf
    obtain ⟨w, h, rfl⟩ := hom_shape hP hr (Sum.inl ⟨P, Reach.refl P⟩) f
    have h1 : actPerm (show Restores P w from h) = actPerm (Restores.nil P) := by
      rw [actPerm_nil, ← endHom_pathTo hP hr]
      exact congrArg Subtype.val hf
    have hv : tr P w v = v := by
      have := tr_eq_of_actPerm_eq hP.skew hP.even _ _ h1 (strict_mem_kerLat hP)
      rw [this]; rfl
    have hm := moves_nil_of_tr hP hv
    rw [pathTo_moves hP hr (Reach.refl P) hm P (Reach.refl P) h rfl]
    simp [pathTo]
  · rintro ⟨σ, w, hw, rfl⟩
    exact ⟨pathTo hP hr P (Reach.refl P) w P (Reach.refl P) hw, Subtype.ext (endHom_pathTo hP hr w hw)⟩

/-- **Rank `≤ 2` ⇒ free.** -/
theorem restoringGroup_isFree_of_rank_le_two : IsFreeGroup (restoringGroup P) := by
  haveI := fg_connected hP hr
  haveI : IsFreeGroup (End (base P)) := IsFreeGroupoid.endIsFreeOfConnectedFree (base P)
  exact IsFreeGroup.ofMulEquiv (MulEquiv.ofBijective (endHom' hP hr) (endHom'_bijective hP hr))

end Strict

/-- **Rank two ⇒ the restoring group is free** (wiki `RESTORING-GROUPS.md`, row "rank 2"; prover Theorem 1,
improved-gadget-3.txt lines 5417–5475). For an all-even skew-symmetric `P` of rank `2` with a positive kernel
vector `v` with strict budgets `S_k(P,v) > 2 v_k`, the labelled restoring group (restoring words acting on all
frozen extensions) is a free group. -/
theorem restoringGroup_isFree {v : Vec n} (hP : IsStrictSource P v) (hr : P.rank = 2) :
    IsFreeGroup (restoringGroup P) :=
  restoringGroup_isFree_of_rank_le_two hP (le_of_eq hr)

end Restoring
