import QuiverMutation.QP.InvolFinal
import QuiverMutation.QP.DWZ

/-!
# Mutation is an involution (DWZ I, Thm 5.7)

* `trivial_part_away`: the trivial summand of `μ̃_v P` has no arrows at `v` (its trivial arrow span is spanned by
  derivatives of `[S]⁽²⁾`, which avoids the arrows at `v`);
* `preMut_sum_away` (**DWZ Prop. 5.1**): `μ̃_v(P₁ ⊕ T) ≅ μ̃_v(P₁) ⊕ T` if `T` has no arrows at `v`;
* `GQP.mutation_involutive` (**DWZ Thm 5.7**, graded).
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section Away

variable {Q : Quiv V} {v : V}

lemma Avoids.cder {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {F : CPA Q₀ k} (hF : Avoids A F) (z : Q₀.Arr) :
    Avoids A (cder z F) := by
  intro q hq x hx
  rw [coeff_cder] at hq
  split_ifs at hq with h
  · obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    have hm : x ∈ (rot^[n] (q.cons z h.1)).w :=
      (mem_w_of_mem_orbit (mem_orbit.mpr ⟨n, rfl⟩)).mpr (List.mem_cons_of_mem _ hx)
    exact hF _ hn x hm
  · exact absurd rfl hq

lemma lenComp_two_delta : lenComp 2 (delta Q v : CPA (preMutQuiv Q v) k) = 0 := by
  ext p
  rw [coeff_lenComp, coeff_zero]
  split_ifs with h
  · by_contra hne
    obtain ⟨z, rfl⟩ := delta_coeff_ne_zero hne
    simp [deltaPath, Path.len] at h
  · rfl

lemma path_tl_of_letters {Q₀ : Quiv V} (p : Path Q₀) (hp : 0 < p.len) : ∃ y ∈ p.w, Q₀.tl y = p.tl := by
  have hl : (p.drop (p.len - 1)).len = 1 := by rw [Path.len_drop]; omega
  obtain ⟨y, hy⟩ := Path.eq_ofArr_of_len_one hl
  refine ⟨y, ?_, ?_⟩
  · have : y ∈ (p.drop (p.len - 1)).w := by rw [hy]; simp [Path.ofArr]
    exact List.mem_of_mem_drop this
  · have := congrArg Path.tl hy
    simpa using this.symm

lemma path_hd_of_letters {Q₀ : Quiv V} (p : Path Q₀) (hp : 0 < p.len) : ∃ x ∈ p.w, Q₀.hd x = p.hd := by
  obtain ⟨x, t, hw⟩ := List.exists_cons_of_length_pos hp
  have hv := p.valid
  rw [hw] at hv
  exact ⟨x, by rw [hw]; exact List.mem_cons_self, hv.1⟩

variable (hQ : Q.NoLoops)

include hQ in
lemma blk_eq_zero_of_avoids {d : (preMutQuiv Q v).Arr → G} {w : CPA (preMutQuiv Q v) k}
    (hw1 : w ∈ (M 1 : Submodule k (CPA (preMutQuiv Q v) k))) (hw2 : Avoids IsStar w) {i j : V} (g : G)
    (hij : i = v ∨ j = v) : blkLin d i j g w = 0 := by
  ext p
  rw [coeff_blkLin, coeff_zero]
  split_ifs with h
  · by_contra hne
    have hlen : 0 < p.len := by
      by_contra h0; exact hne (hw1 p (by omega))
    obtain ⟨y, hy, hyt⟩ := path_tl_of_letters p hlen
    obtain ⟨x, hx, hxh⟩ := path_hd_of_letters p hlen
    have h1 := (sf_hd_tl hQ (hw2 p hne y hy)).2
    have h2 := (sf_hd_tl hQ (hw2 p hne x hx)).1
    rcases hij with rfl | rfl
    · exact h1 (hyt.trans h.2.1)
    · exact h2 (hxh.trans h.1)
  · rfl

variable {r : G}

/-- The blocks at `v` of the trivial arrow span of `μ̃_v P` vanish. -/
lemma tdim_preMut_at (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) {i j : V} (g : G)
    (hij : i = v ∨ j = v) : tdim (P.preMut v h2 ra rb hr) i j g = 0 := by
  rw [tdim_eq_finrank_trivSpan]
  have hbot : (trivSpan (P.preMut v h2 ra rb hr).S).map (blkLin (P.preMut v h2 ra rb hr).d i j g) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    have key : w ∈ (M 1 : Submodule k (CPA (preMutQuiv P.Q v) k)) ∧ Avoids IsStar w := by
      refine Submodule.span_induction (p := fun w _ => w ∈ (M 1 : Submodule k (CPA (preMutQuiv P.Q v) k)) ∧
        Avoids IsStar w) ?_ ⟨Submodule.zero_mem _, fun p hp => absurd rfl hp⟩
        (fun x y _ _ hx hy => ⟨Submodule.add_mem _ hx.1 hy.1, hx.2.add hy.2⟩)
        (fun c x _ hx => ⟨Submodule.smul_mem _ c hx.1, fun p hp => hx.2 p (by
          rw [coeff_smul] at hp; exact right_ne_zero_of_mul hp)⟩) hw
      rintro _ ⟨z, rfl⟩
      have hF : Avoids IsStar (lenComp 2 (P.preMut v h2 ra rb hr).S) := by
        show Avoids IsStar (lenComp 2 (bracket v P.S + delta P.Q v))
        rw [lenComp_add, lenComp_two_delta, add_zero]
        exact Avoids.lenComp 2 (fun p hp x hx => isSF_brk _ p hp x hx)
      exact ⟨cder_mem_M_of (n := 1) (lenComp_mem 2) z, Avoids.cder hF z⟩
    exact blk_eq_zero_of_avoids P.noLoops key.1 key.2 g hij
  rw [hbot, finrank_bot]

/-- The trivial summand of `μ̃_v P` has no arrows at `v`. -/
theorem trivial_part_away (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r)
    {P₁ T : GQP V k G r} (hT : T.IsTrivial) (h₁ : P₁.IsReduced) (e : GRightEquiv (P.preMut v h2 ra rb hr) (P₁.sum T)) :
    ∀ t, T.Q.hd t ≠ v ∧ T.Q.tl t ≠ v := by
  have key : ∀ i j g, (i = v ∨ j = v) → (gArrows T.Q T.d i j).count g = 0 := by
    intro i j g hij
    rw [← tdim_sum hT h₁, ← tdim_eq_of_rightEquiv (e.trans (GRightEquiv.sum_comm _ _)), tdim_preMut_at P h2 ra rb hr g hij]
  intro t
  have hmem : T.d t ∈ gArrows T.Q T.d (T.Q.tl t) (T.Q.hd t) := mem_gArrows.mpr ⟨t, rfl, rfl, rfl⟩
  constructor
  · intro h
    have := key (T.Q.tl t) (T.Q.hd t) (T.d t) (Or.inr h)
    exact (Multiset.count_eq_zero.mp this) hmem
  · intro h
    have := key (T.Q.tl t) (T.Q.hd t) (T.d t) (Or.inl h)
    exact (Multiset.count_eq_zero.mp this) hmem

end Away

section Prop51

variable {v : V} {Q₁ QT : Quiv V}

lemma IsSF.add {Q : Quiv V} {g g' : CPA (preMutQuiv Q v) k} (hg : IsSF g) (hg' : IsSF g') : IsSF (g + g') :=
  fun p hp => by
    rw [coeff_add] at hp
    by_cases h : g.coeff p = 0
    · rw [h, zero_add] at hp; exact hg' p hp
    · exact hg p h

lemma IsNice.add {Q : Quiv V} {f f' : CPA Q k} (hf : IsNice v f) (hf' : IsNice v f') : IsNice v (f + f') :=
  fun p hp => by
    rw [coeff_add] at hp
    by_cases h : f.coeff p = 0
    · rw [h, zero_add] at hp; exact hf' p hp
    · exact hf p h

variable (hT : ∀ t, QT.hd t ≠ v ∧ QT.tl t ≠ v)

/-- The arrows of `μ̃_v(Q₁) ⊕ Q_T` as arrows of `μ̃_v(Q₁ ⊕ Q_T)`. -/
def p51Arr : ((preMutQuiv Q₁ v).sum QT).Arr → (preMutQuiv (Q₁.sum QT) v).Arr
  | Sum.inl (Sum.inl c) => Sum.inl ⟨Sum.inl c.1, c.2⟩
  | Sum.inl (Sum.inr (Sum.inl z)) => Sum.inr (Sum.inl ⟨(Sum.inl z.1.1, Sum.inl z.1.2), z.2⟩)
  | Sum.inl (Sum.inr (Sum.inr (Sum.inl a))) => Sum.inr (Sum.inr (Sum.inl ⟨Sum.inl a.1, a.2⟩))
  | Sum.inl (Sum.inr (Sum.inr (Sum.inr b))) => Sum.inr (Sum.inr (Sum.inr ⟨Sum.inl b.1, b.2⟩))
  | Sum.inr t => Sum.inl ⟨Sum.inr t, hT t⟩

omit hT in
/-- A left inverse of `p51Arr`. -/
def p51Inv : (preMutQuiv (Q₁.sum QT) v).Arr → Option ((preMutQuiv Q₁ v).sum QT).Arr
  | Sum.inl ⟨Sum.inl c, h⟩ => some (Sum.inl (Sum.inl ⟨c, h⟩))
  | Sum.inl ⟨Sum.inr t, _⟩ => some (Sum.inr t)
  | Sum.inr (Sum.inl ⟨(Sum.inl b, Sum.inl a), h⟩) => some (Sum.inl (Sum.inr (Sum.inl ⟨(b, a), h⟩)))
  | Sum.inr (Sum.inr (Sum.inl ⟨Sum.inl a, h⟩)) => some (Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨a, h⟩))))
  | Sum.inr (Sum.inr (Sum.inr ⟨Sum.inl b, h⟩)) => some (Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨b, h⟩))))
  | _ => none

lemma p51Inv_p51Arr (x : ((preMutQuiv Q₁ v).sum QT).Arr) : p51Inv (p51Arr hT x) = some x := by
  rcases x with ((c | z | a | b) | t) <;> rfl

lemma p51Arr_bijective : Function.Bijective (p51Arr (Q₁ := Q₁) hT) := by
  refine ⟨fun x y h => Option.some_injective _ (by rw [← p51Inv_p51Arr hT x, ← p51Inv_p51Arr hT y, h]), ?_⟩
  rintro (⟨(c | t), h⟩ | ⟨⟨(b | t), (a | t')⟩, hb, ha⟩ | ⟨(a | t), ha⟩ | ⟨(b | t), hb⟩)
  · exact ⟨Sum.inl (Sum.inl ⟨c, h⟩), rfl⟩
  · exact ⟨Sum.inr t, rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl ⟨(b, a), hb, ha⟩)), rfl⟩
  · exact absurd ha (hT t').1
  · exact absurd hb (hT t).2
  · exact absurd hb (hT t).2
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩))), rfl⟩
  · exact absurd ha (hT t).1
  · exact ⟨Sum.inl (Sum.inr (Sum.inr (Sum.inr ⟨b, hb⟩))), rfl⟩
  · exact absurd hb (hT t).2

lemma p51Arr_hd (x : ((preMutQuiv Q₁ v).sum QT).Arr) :
    (preMutQuiv (Q₁.sum QT) v).hd (p51Arr hT x) = ((preMutQuiv Q₁ v).sum QT).hd x := by
  rcases x with ((c | z | a | b) | t) <;> rfl

lemma p51Arr_tl (x : ((preMutQuiv Q₁ v).sum QT).Arr) :
    (preMutQuiv (Q₁.sum QT) v).tl (p51Arr hT x) = ((preMutQuiv Q₁ v).sum QT).tl x := by
  rcases x with ((c | z | a | b) | t) <;> rfl

/-- The relabelling substitution of Prop. 5.1. -/
noncomputable def p51D : SubstData ((preMutQuiv Q₁ v).sum QT) (preMutQuiv (Q₁.sum QT) v) k :=
  embData (p51Arr hT) (p51Arr_hd hT) (p51Arr_tl hT)

lemma p51_delta :
    (p51D (k := k) hT).hom ((inlData (preMutQuiv Q₁ v) QT).hom (delta Q₁ v)) = delta (Q₁.sum QT) v := by
  let eB : {b : Q₁.Arr // Q₁.tl b = v} ≃ {b : (Q₁.sum QT).Arr // (Q₁.sum QT).tl b = v} :=
    Equiv.ofBijective (fun b => ⟨Sum.inl b.1, b.2⟩) ⟨fun b b' h => Subtype.ext (Sum.inl_injective
      (congrArg Subtype.val h)), by
      rintro ⟨(b | t), hb⟩
      · exact ⟨⟨b, hb⟩, rfl⟩
      · exact absurd hb (hT t).2⟩
  let eA : {a : Q₁.Arr // Q₁.hd a = v} ≃ {a : (Q₁.sum QT).Arr // (Q₁.sum QT).hd a = v} :=
    Equiv.ofBijective (fun a => ⟨Sum.inl a.1, a.2⟩) ⟨fun a a' h => Subtype.ext (Sum.inl_injective
      (congrArg Subtype.val h)), by
      rintro ⟨(a | t), ha⟩
      · exact ⟨⟨a, ha⟩, rfl⟩
      · exact absurd ha (hT t).1⟩
  rw [delta_eq, delta_eq, ← eB.sum_comp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← eA.sum_comp, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, map_mul, map_mul, hom_arr, hom_arr, hom_arr]
  show (p51D (k := k) hT).hom (arr (Sum.inl _)) * ((p51D (k := k) hT).hom (arr (Sum.inl _)) *
    (p51D (k := k) hT).hom (arr (Sum.inl _))) = _
  rw [hom_arr, hom_arr, hom_arr]
  rfl

variable {S₁ : CPA Q₁ k} {ST : CPA QT k}

include hT in
lemma isNice_of_away (hST : ST.IsPot) : IsNice v ST := by
  intro p hp
  have hc := hST p hp
  obtain ⟨x, hx, hxh⟩ := path_hd_of_letters p hc.2
  have h1 : p.hd ≠ v := hxh ▸ (hT x).1
  exact ⟨h1, hc.1 ▸ h1⟩

variable (hQ₁ : Q₁.NoLoops) (hQs : (Q₁.sum QT).NoLoops)

include hQ₁ hQs in
/-- **The potential of Prop. 5.1**. -/
lemma p51_potential (hS₁ : S₁.IsPot) (hST : ST.IsPot) :
    CycEquiv ((p51D (k := k) hT).hom ((inlData (preMutQuiv Q₁ v) QT).hom (bracket v S₁ + delta Q₁ v) +
      (inrData (preMutQuiv Q₁ v) QT).hom ST))
      (bracket v ((inlData Q₁ QT).hom S₁ + (inrData Q₁ QT).hom ST) + delta (Q₁.sum QT) v) := by
  rw [map_add (p51D (k := k) hT).hom, map_add (inlData (preMutQuiv Q₁ v) QT).hom, map_add (p51D (k := k) hT).hom,
    p51_delta hT, add_right_comm]
  refine CycEquiv.add ?_ (CycEquiv.refl _)
  set S₀ := pushF (rotOff v) S₁
  -- the bracket part equals `brk(ι₁ S₀ + ι_T S_T)`
  have hX : (p51D (k := k) hT).hom ((inlData (preMutQuiv Q₁ v) QT).hom (bracket v S₁)) +
      (p51D (k := k) hT).hom ((inrData (preMutQuiv Q₁ v) QT).hom ST) =
      brk v ((inlData Q₁ QT).hom S₀ + (inrData Q₁ QT).hom ST) := by
    have hsf : IsSF ((p51D (k := k) hT).hom ((inlData (preMutQuiv Q₁ v) QT).hom (bracket v S₁)) +
        (p51D (k := k) hT).hom ((inrData (preMutQuiv Q₁ v) QT).hom ST)) := by
      refine IsSF.add ?_ ?_
      · rw [← AlgHom.comp_apply, ← comp_hom]
        refine IsSF.hom _ (fun x hx => ?_) (isSF_brk _)
        show IsSF ((p51D (k := k) hT).hom (arr (Sum.inl x)))
        rw [hom_arr]
        show IsSF (arr (p51Arr hT (Sum.inl x)))
        refine isSF_arr ?_
        rcases x with (c | z | a | b)
        · simp [p51Arr, IsStar]
        · simp [p51Arr, IsStar]
        · exact absurd trivial hx
        · exact absurd trivial hx
      · rw [← AlgHom.comp_apply, ← comp_hom]
        refine isSF_hom_all _ (fun t => ?_) _
        show IsSF ((p51D (k := k) hT).hom (arr (Sum.inr t)))
        rw [hom_arr]
        exact isSF_arr (by simp [p51Arr, IsStar])
    have h1 : SubstData.comp (expD k (Q₁.sum QT) v) (SubstData.comp (p51D (k := k) hT) (inlData (preMutQuiv Q₁ v) QT)) =
        SubstData.comp (inlData Q₁ QT) (expD k Q₁ v) := by
      ext x : 2
      show (expD k (Q₁.sum QT) v).hom ((p51D (k := k) hT).hom (arr (Sum.inl x))) = (inlData Q₁ QT).hom (expX x)
      rw [hom_arr]
      show (expD k (Q₁.sum QT) v).hom (arr (p51Arr hT (Sum.inl x))) = _
      rw [hom_arr]
      rcases x with (c | z | a | b)
      · show arr (Sum.inl c.1) = (inlData Q₁ QT).hom (arr c.1); rw [hom_arr]; rfl
      · show arr (Sum.inl z.1.1) * arr (Sum.inl z.1.2) = (inlData Q₁ QT).hom (arr z.1.1 * arr z.1.2)
        rw [map_mul, hom_arr, hom_arr]; rfl
      · show (0 : CPA (Q₁.sum QT) k) = (inlData Q₁ QT).hom 0; rw [map_zero]
      · show (0 : CPA (Q₁.sum QT) k) = (inlData Q₁ QT).hom 0; rw [map_zero]
    have h2 : SubstData.comp (expD k (Q₁.sum QT) v) (SubstData.comp (p51D (k := k) hT) (inrData (preMutQuiv Q₁ v) QT)) =
        inrData Q₁ QT := by
      ext t : 2
      show (expD k (Q₁.sum QT) v).hom ((p51D (k := k) hT).hom (arr (Sum.inr t))) = arr (Sum.inr t)
      rw [hom_arr]
      show (expD k (Q₁.sum QT) v).hom (arr (p51Arr hT (Sum.inr t))) = _
      rw [hom_arr]; rfl
    rw [← brk_expD hsf, map_add]
    congr 1
    have e1 := congrArg (fun y : SubstData (preMutQuiv Q₁ v) (Q₁.sum QT) k => y.hom (bracket v S₁)) h1
    have e2 := congrArg (fun y : SubstData QT (Q₁.sum QT) k => y.hom ST) h2
    simp only [comp_hom, AlgHom.comp_apply] at e1 e2
    rw [e1, e2, bracket_eq_brk, expD_brk hQ₁ (isNice_pushF_rotOff hQ₁ hS₁)]
  rw [hX, bracket_eq_brk]
  have hpot : ((inlData Q₁ QT).hom S₁ + (inrData Q₁ QT).hom ST).IsPot := (hS₁.map _).add (hST.map _)
  refine brk_cycEquiv hQs (((hS₁.pushF rotOff_mem_orbit).map _).add (hST.map _)) (hpot.pushF rotOff_mem_orbit)
    ((IsNice.map _ (inlData Q₁ QT).hom_ev (isNice_pushF_rotOff hQ₁ hS₁)).add
      (IsNice.map _ (inrData Q₁ QT).hom_ev (isNice_of_away hT hST)))
    (isNice_pushF_rotOff hQs hpot) ?_
  exact (((cycEquiv_pushF rotOff_mem_orbit hS₁).map _).add (CycEquiv.refl _)).trans
    (cycEquiv_pushF rotOff_mem_orbit hpot).symm

end Prop51

section Thm57

variable {v : V} {r : G}

/-- **DWZ Proposition 5.1** (graded): if `T` has no arrows at `v`, then `μ̃_v(P₁ ⊕ T) ≅ μ̃_v(P₁) ⊕ T`. -/
theorem preMut_sum_away (P₁ T : GQP V k G r) (hT : ∀ t, T.Q.hd t ≠ v ∧ T.Q.tl t ≠ v)
    (h21 : P₁.Q.NoTwoCycleAt v) (h2s : (P₁.sum T).Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    GRightEquiv ((P₁.preMut v h21 ra rb hr).sum T) ((P₁.sum T).preMut v h2s ra rb hr) := by
  refine GRightEquiv.of_relabel (P := (P₁.preMut v h21 ra rb hr).sum T) (P' := (P₁.sum T).preMut v h2s ra rb hr)
    (Equiv.ofBijective _ (p51Arr_bijective hT)) (p51Arr_hd hT) (p51Arr_tl hT) ?_ ?_
  · rintro ((c | z | a | b) | t) <;> rfl
  · exact p51_potential hT P₁.noLoops (P₁.sum T).noLoops P₁.isPot T.isPot

lemma noTwoCycleAt_of_gArrows {Q Q' : Quiv V} {d : Q.Arr → G} {d' : Q'.Arr → G} (h : gArrows Q d = gArrows Q' d')
    (h2 : Q.NoTwoCycleAt v) : Q'.NoTwoCycleAt v := by
  intro a b ha hb hab
  have ma : d' a ∈ gArrows Q' d' (Q'.tl a) v := mem_gArrows.mpr ⟨a, rfl, ha, rfl⟩
  have mb : d' b ∈ gArrows Q' d' v (Q'.hd b) := mem_gArrows.mpr ⟨b, hb, rfl, rfl⟩
  rw [← h] at ma mb
  obtain ⟨a0, h1, h3, -⟩ := mem_gArrows.mp ma
  obtain ⟨b0, h4, h5, -⟩ := mem_gArrows.mp mb
  exact h2 a0 b0 h3 h4 (h1.trans (hab.trans h5.symm))

lemma noTwoCycleAt_left {P₁ T : GQP V k G r} (h : (P₁.sum T).Q.NoTwoCycleAt v) : P₁.Q.NoTwoCycleAt v :=
  fun a b ha hb => h (Sum.inl a) (Sum.inl b) ha hb

/-- DWZ (5.1) holds for every QP-mutation (DWZ, remark after Def. 5.5). -/
theorem noTwoCycleAt_of_mut {P P₁ T₁ : GQP V k G r} (h2 : P.Q.NoTwoCycleAt v) {ra rb : G} {hr : ra + rb = r}
    (e₁ : GRightEquiv (P.preMut v h2 ra rb hr) (P₁.sum T₁)) : P₁.Q.NoTwoCycleAt v :=
  noTwoCycleAt_left (noTwoCycleAt_of_gArrows (gArrows_eq_of_rightEquiv e₁) (preMutQuiv_noTwoCycleAt P.noLoops h2))

/-- **DWZ Theorem 5.7** (graded, AO §6.3; general constants): let `P` be a reduced graded QP satisfying (5.1) at `v`,
`P₁` a reduced part of `μ̃_v P` (constants `ra, rb`), and `P₂` a reduced part of `μ̃_v P₁` with the constants
swapped. Then `P₂` is graded right-equivalent to `P`. -/
theorem mutation_involutive_raw {P P₁ P₂ T₁ T₂ : GQP V k G r} (h2 : P.Q.NoTwoCycleAt v) (ra rb : G)
    (hr : ra + rb = r) (hr' : rb + ra = r) (hP : P.IsReduced) (h₁ : P₁.IsReduced) (hT₁ : T₁.IsTrivial)
    (e₁ : GRightEquiv (P.preMut v h2 ra rb hr) (P₁.sum T₁)) (h21 : P₁.Q.NoTwoCycleAt v) (h₂ : P₂.IsReduced)
    (hT₂ : T₂.IsTrivial) (e₂ : GRightEquiv (P₁.preMut v h21 rb ra hr') (P₂.sum T₂)) : GRightEquiv P₂ P := by
  have hTa := trivial_part_away P h2 ra rb hr hT₁ h₁ e₁
  have h2' : (P.preMut v h2 ra rb hr).Q.NoTwoCycleAt v := preMutQuiv_noTwoCycleAt P.noLoops h2
  have h2s : (P₁.sum T₁).Q.NoTwoCycleAt v := noTwoCycleAt_of_gArrows (gArrows_eq_of_rightEquiv e₁) h2'
  have e3 := e₁.preMut v h2' h2s rb ra hr'
  have e4 := (preMut_sum_away P₁ T₁ hTa h21 h2s rb ra hr').symm
  have e5 : GRightEquiv ((P₁.preMut v h21 rb ra hr').sum T₁) ((T₂.sum T₁).sum P₂) :=
    (e₂.sum (GRightEquiv.refl T₁)).trans ((GRightEquiv.sum_assoc _ _ _).trans (GRightEquiv.sum_comm _ _))
  obtain ⟨C, hC, e7⟩ := preMut_preMut_split P h2 ra rb hr h2' hr'
  have e8 : GRightEquiv (C.sum P) ((T₂.sum T₁).sum P₂) :=
    (GRightEquiv.sum_comm _ _).trans (e7.symm.trans (e3.trans (e4.trans e5)))
  exact (GQP.split_unique hC hP (hT₂.sum hT₁) h₂ e8).2.symm

/-- **DWZ Theorem 5.7 / AO §6.3, [C, Rem. 2.14]** (graded mutation is an involution): if `P` is a reduced graded
QP and `P₁` a left graded QP-mutation of `P` at `v`, then `P₁` satisfies (5.1) at `v` and every right graded
QP-mutation of `P₁` at `v` is graded right-equivalent to `P`. -/
theorem GQP.IsGradedMutL.involutive {P P₁ : GQP V k G r} {h2 : P.Q.NoTwoCycleAt v} (hP : P.IsReduced)
    (h : P.IsGradedMutL v h2 P₁) :
    ∃ h21 : P₁.Q.NoTwoCycleAt v, ∀ P₂, P₁.IsGradedMutR v h21 P₂ → GRightEquiv P₂ P := by
  obtain ⟨h₁, T₁, hT₁, e₁⟩ := h
  refine ⟨noTwoCycleAt_of_mut h2 e₁, fun P₂ ⟨h₂, T₂, hT₂, e₂⟩ => ?_⟩
  exact mutation_involutive_raw h2 r 0 (add_zero r) (zero_add r) hP h₁ hT₁ e₁ _ h₂ hT₂ e₂

/-- **DWZ Theorem 5.7 / [C, Rem. 2.14]** (right then left). -/
theorem GQP.IsGradedMutR.involutive {P P₁ : GQP V k G r} {h2 : P.Q.NoTwoCycleAt v} (hP : P.IsReduced)
    (h : P.IsGradedMutR v h2 P₁) :
    ∃ h21 : P₁.Q.NoTwoCycleAt v, ∀ P₂, P₁.IsGradedMutL v h21 P₂ → GRightEquiv P₂ P := by
  obtain ⟨h₁, T₁, hT₁, e₁⟩ := h
  refine ⟨noTwoCycleAt_of_mut h2 e₁, fun P₂ ⟨h₂, T₂, hT₂, e₂⟩ => ?_⟩
  exact mutation_involutive_raw h2 0 r (zero_add r) (add_zero r) hP h₁ hT₁ e₁ _ h₂ hT₂ e₂

end Thm57

end QuiverMutation.QP
