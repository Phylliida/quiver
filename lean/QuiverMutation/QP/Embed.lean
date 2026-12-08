import QuiverMutation.QP.QP

/-!
# Arrow embeddings, relabellings, direct sums of right-equivalences

* `Path.mapArr ι p`: the image of a path under an arrow map `ι : Q.Arr → Q'.Arr` compatible with heads and tails.
* `embData ι`: the substitution `a ↦ ι a`; for injective `ι` its coefficients are those of `f` transported along
  `Path.mapArr ι` (`coeff_emb_map`, `coeff_emb_of_not_mem`); it commutes with cyclic derivatives and with `lenComp`.
* `relabelEquiv`: the isomorphism `CPA Q k ≃ CPA Q' k` induced by a bijection of arrows.
* `GRightEquiv.sum`: direct sums of graded right-equivalences; `GRightEquiv.sum_assoc`, `GRightEquiv.sum_comm`,
  `GRightEquiv.empty_sum`; the trivial QP `pairQP` (one 2-cycle `a b`); direct sums of trivial QPs are trivial.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

lemma GQP.sum_S {r : G} (P1 P2 : GQP V k G r) :
    (P1.sum P2).S = (inlData P1.Q P2.Q).hom P1.S + (inrData P1.Q P2.Q).hom P2.S := rfl

section MapArr

variable {Q Q' : Quiv V} (ι : Q.Arr → Q'.Arr) (hhd : ∀ a, Q'.hd (ι a) = Q.hd a) (htl : ∀ a, Q'.tl (ι a) = Q.tl a)
include hhd htl

lemma isPath_map {i j : V} {w : List Q.Arr} (h : Q.IsPath i w j) : Q'.IsPath i (w.map ι) j := by
  induction w generalizing i with
  | nil => exact h
  | cons a w ih => exact ⟨(hhd a).trans h.1, by rw [htl]; exact ih h.2⟩

/-- The image of a path under an arrow map. -/
def Path.mapArr (p : Path Q) : Path Q' := ⟨p.hd, p.tl, p.w.map ι, isPath_map ι hhd htl p.valid⟩

lemma Path.mapArr_injective (hι : Function.Injective ι) : Function.Injective (Path.mapArr ι hhd htl) := by
  intro p q h
  have h1 := congrArg Path.hd h; have h2 := congrArg Path.tl h; have h3 := congrArg Path.w h
  simp only [Path.mapArr] at h1 h2 h3
  exact Path.ext h1 h2 (List.map_injective_iff.mpr hι h3)

@[simp] lemma Path.len_mapArr (p : Path Q) : (p.mapArr ι hhd htl).len = p.len := by simp [Path.mapArr, Path.len]

lemma Path.mapArr_isCyc {p : Path Q} : (p.mapArr ι hhd htl).IsCyc ↔ p.IsCyc := by
  simp [Path.IsCyc, Path.mapArr, Path.len]

lemma Path.mapArr_rot (p : Path Q) : (p.mapArr ι hhd htl).rot = p.rot.mapArr ι hhd htl := by
  by_cases hp : p.IsCyc
  · have hp' : (p.mapArr ι hhd htl).IsCyc := (mapArr_isCyc ι hhd htl).mpr hp
    apply hp'.rot_cyc.ext ((mapArr_isCyc ι hhd htl).mpr hp.rot_cyc)
    rw [rot_w hp']
    simp only [Path.mapArr, rot_w hp, List.map_rotate]
  · rw [rot_of_not hp, rot_of_not (fun h => hp ((mapArr_isCyc ι hhd htl).mp h))]

lemma Path.mapArr_iterate (p : Path Q) (n : ℕ) :
    rot^[n] (p.mapArr ι hhd htl) = (rot^[n] p).mapArr ι hhd htl := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, mapArr_rot]

lemma Path.deg_mapArr (d' : Q'.Arr → G) (p : Path Q) : (p.mapArr ι hhd htl).deg d' = p.deg (d' ∘ ι) := by
  simp [Path.deg, Path.mapArr, List.map_map]

/-- The substitution `a ↦ ι a` (an arrow map compatible with heads and tails). -/
noncomputable def embData : SubstData Q Q' k where
  x a := arr (ι a)
  mem a := arr_mem_M_one _
  left a := by rw [← hhd]; exact ev_mul_arr _
  right a := by rw [← htl]; exact arr_mul_ev _

lemma embData_pathImg (p : Path Q) : (embData (k := k) ι hhd htl).pathImg p = single (p.mapArr ι hhd htl) := by
  rw [SubstData.pathImg, ← ev_mul_prod_arr]
  simp [embData, Path.mapArr, List.map_map, Function.comp_def]

lemma embData_single (p : Path Q) :
    (embData (k := k) ι hhd htl).hom (single p) = single (p.mapArr ι hhd htl) := by
  rw [hom_single, embData_pathImg]

lemma coeff_emb (f : CPA Q k) (q : Path Q') :
    ((embData (k := k) ι hhd htl).hom f).coeff q =
      ∑ p ∈ (Path.pathsLT (q.len + 1)).filter (fun p => p.mapArr ι hhd htl = q), f.coeff p := by
  rw [hom_apply, lin'_apply_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [embData_pathImg, coeff_single]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

lemma coeff_emb_of_not_mem (f : CPA Q k) (q : Path Q') (hq : ∀ p : Path Q, p.mapArr ι hhd htl ≠ q) :
    ((embData (k := k) ι hhd htl).hom f).coeff q = 0 := by
  rw [coeff_emb]
  exact Finset.sum_eq_zero fun p hp => absurd (mem_filter.mp hp).2 (hq p)

lemma not_mapArr_of_not_range {q : Path Q'} {c : Q'.Arr} (hc : c ∈ q.w) (hcr : c ∉ Set.range ι) :
    ∀ p : Path Q, p.mapArr ι hhd htl ≠ q := by
  intro p hp
  rw [← hp] at hc
  simp only [Path.mapArr, List.mem_map] at hc
  obtain ⟨a, -, rfl⟩ := hc
  exact hcr ⟨a, rfl⟩

lemma isHomog_emb {d : Q.Arr → G} {d' : Q'.Arr → G} (hd : ∀ a, d' (ι a) = d a) {g : G} {f : CPA Q k}
    (hf : IsHomog d g f) : IsHomog d' g ((embData ι hhd htl).hom f) := by
  have hx : (embData (k := k) ι hhd htl).IsGraded d d' := fun a => by rw [← hd a]; exact isHomog_arr (ι a)
  exact hx.hom _ _ hf

variable (hι : Function.Injective ι)
include hι

lemma coeff_emb_map (f : CPA Q k) (p : Path Q) :
    ((embData (k := k) ι hhd htl).hom f).coeff (p.mapArr ι hhd htl) = f.coeff p := by
  rw [coeff_emb]
  have : (Path.pathsLT ((p.mapArr ι hhd htl).len + 1)).filter
      (fun p' => p'.mapArr ι hhd htl = p.mapArr ι hhd htl) = {p} := by
    ext p'
    simp only [mem_filter, Path.mem_pathsLT, mem_singleton]
    constructor
    · rintro ⟨-, h⟩; exact Path.mapArr_injective ι hhd htl hι h
    · rintro rfl; exact ⟨by simp, rfl⟩
  rw [this, sum_singleton]

omit hι in
/-- A path all of whose arrows lie in the image of an arrow map is the image of a path. -/
lemma exists_mapArr {q : Path Q'} (hq : ∀ c ∈ q.w, c ∈ Set.range ι) : ∃ p : Path Q, p.mapArr ι hhd htl = q := by
  obtain ⟨i, j, w, hv⟩ := q
  simp only at hq
  induction w generalizing i with
  | nil => exact ⟨⟨i, j, [], hv⟩, rfl⟩
  | cons c w ih =>
    obtain ⟨a, rfl⟩ := hq c (by simp)
    obtain ⟨p, hp⟩ := ih (Q'.tl (ι a)) hv.2 (fun c hc => hq c (by simp [hc]))
    have h1 := congrArg Path.hd hp; have h2 := congrArg Path.tl hp; have h3 := congrArg Path.w hp
    simp only [Path.mapArr] at h1 h2 h3
    refine ⟨⟨i, j, a :: p.w, ⟨(hhd a).symm.trans hv.1, ?_⟩⟩, ?_⟩
    · rw [← htl a, ← h1, ← h2]; exact p.valid
    · simp [Path.mapArr, h3]

lemma cder_emb (a : Q.Arr) (f : CPA Q k) :
    cder (ι a) ((embData (k := k) ι hhd htl).hom f) = (embData (k := k) ι hhd htl).hom (cder a f) := by
  ext q
  by_cases hq : ∀ c ∈ q.w, c ∈ Set.range ι
  · obtain ⟨p, rfl⟩ := exists_mapArr ι hhd htl hq
    rw [coeff_emb_map ι hhd htl hι, coeff_cder, coeff_cder]
    by_cases h : Q.tl a = p.hd ∧ p.tl = Q.hd a
    · have h' : Q'.tl (ι a) = (p.mapArr ι hhd htl).hd ∧ (p.mapArr ι hhd htl).tl = Q'.hd (ι a) := by
        rw [htl, hhd]; exact h
      rw [dif_pos h', dif_pos h]
      simp only [Path.len_mapArr]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (p.mapArr ι hhd htl).cons (ι a) h'.1 = (p.cons a h.1).mapArr ι hhd htl := by
        ext <;> simp [Path.cons, Path.mapArr, hhd]
      rw [this, Path.mapArr_iterate, coeff_emb_map ι hhd htl hι]
    · have h' : ¬ (Q'.tl (ι a) = (p.mapArr ι hhd htl).hd ∧ (p.mapArr ι hhd htl).tl = Q'.hd (ι a)) := by
        rw [htl, hhd]; exact h
      rw [dif_neg h', dif_neg h]
  · push Not at hq
    obtain ⟨c, hc, hcr⟩ := hq
    rw [coeff_emb_of_not_mem ι hhd htl _ _ (not_mapArr_of_not_range ι hhd htl hc hcr), coeff_cder]
    split_ifs with h
    · refine Finset.sum_eq_zero fun r _ => ?_
      refine coeff_emb_of_not_mem ι hhd htl _ _ (not_mapArr_of_not_range ι hhd htl (c := c) ?_ hcr)
      rw [iterate_w (isCyc_cons h.2), List.mem_rotate]
      simp [Path.cons, hc]
    · rfl

end MapArr

section NotRange

variable {Q Q' : Quiv V} (ι : Q.Arr → Q'.Arr) (hhd : ∀ a, Q'.hd (ι a) = Q.hd a) (htl : ∀ a, Q'.tl (ι a) = Q.tl a)

lemma cder_emb_of_not_range {c : Q'.Arr} (hc : c ∉ Set.range ι) (f : CPA Q k) :
    cder c ((embData (k := k) ι hhd htl).hom f) = 0 := by
  ext q
  rw [coeff_cder, coeff_zero]
  split_ifs with h
  · refine Finset.sum_eq_zero fun r _ => ?_
    refine coeff_emb_of_not_mem ι hhd htl _ _ (not_mapArr_of_not_range ι hhd htl (c := c) ?_ hc)
    rw [iterate_w (isCyc_cons h.2), List.mem_rotate]
    simp [Path.cons]
  · rfl

lemma lenComp_emb (n : ℕ) (f : CPA Q k) :
    lenComp n ((embData (k := k) ι hhd htl).hom f) = (embData (k := k) ι hhd htl).hom (lenComp n f) := by
  ext q
  rw [coeff_lenComp, coeff_emb, coeff_emb]
  split_ifs with h
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_lenComp, if_pos]
    rw [← h, ← (mem_filter.mp hp).2, Path.len_mapArr]
  · symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [coeff_lenComp, if_neg]
    rw [← (mem_filter.mp hp).2, Path.len_mapArr] at h
    exact h

end NotRange

/-! ### Right-equivalences from substitution data -/

variable {r : G}

/-- A pair of mutually inverse graded substitutions mapping `S` to a potential cyclically equivalent to `S'` is a
graded right-equivalence. -/
theorem GRightEquiv.of_data {P P' : GQP V k G r} (x : SubstData P.Q P'.Q k) (y : SubstData P'.Q P.Q k)
    (hxy : SubstData.comp x y = SubstData.id P'.Q k) (hyx : SubstData.comp y x = SubstData.id P.Q k)
    (hg : x.IsGraded P.d P'.d) (hS : CycEquiv (x.hom P.S) P'.S) : GRightEquiv P P' := by
  have h1 : x.hom.comp y.hom = AlgHom.id k (CPA P'.Q k) := by rw [← comp_hom, hxy, id_hom]
  have h2 : y.hom.comp x.hom = AlgHom.id k (CPA P.Q k) := by rw [← comp_hom, hyx, id_hom]
  refine ⟨AlgEquiv.ofAlgHom x.hom y.hom h1 h2, fun i => x.hom_ev i, hg.hom, hS⟩

/-- A bijective graded substitution mapping `S` to a potential cyclically equivalent to `S'` is a graded
right-equivalence. -/
theorem GRightEquiv.of_bijective {P P' : GQP V k G r} (x : SubstData P.Q P'.Q k) (hx : Function.Bijective x.hom)
    (hg : x.IsGraded P.d P'.d) (hS : CycEquiv (x.hom P.S) P'.S) : GRightEquiv P P' :=
  ⟨AlgEquiv.ofBijective x.hom hx, fun i => x.hom_ev i, hg.hom, hS⟩

/-- Cyclically equivalent potentials on the same graded quiver give right-equivalent QPs. -/
theorem GRightEquiv.of_cycEquiv {P P' : GQP V k G r} (hQ : P.Q = P'.Q) (hd : HEq P.d P'.d) (hS : HEq P.S P'.S) :
    GRightEquiv P P' := by
  obtain ⟨Q, d, S, h1, h2, h3⟩ := P
  obtain ⟨Q', d', S', h1', h2', h3'⟩ := P'
  simp only at hQ hd hS
  subst hQ; subst hd; subst hS
  exact GRightEquiv.refl _

/-! ### Relabelling -/

section Relabel

variable {Q Q' : Quiv V} (e : Q.Arr ≃ Q'.Arr) (hhd : ∀ a, Q'.hd (e a) = Q.hd a) (htl : ∀ a, Q'.tl (e a) = Q.tl a)

omit [Fintype V] [DecidableEq V] in
lemma relabel_symm_hd (hhd : ∀ a, Q'.hd (e a) = Q.hd a) : ∀ b, Q.hd (e.symm b) = Q'.hd b :=
  fun b => by rw [← hhd, e.apply_symm_apply]
omit [Fintype V] [DecidableEq V] in
lemma relabel_symm_tl (htl : ∀ a, Q'.tl (e a) = Q.tl a) : ∀ b, Q.tl (e.symm b) = Q'.tl b :=
  fun b => by rw [← htl, e.apply_symm_apply]

lemma relabel_comp :
    SubstData.comp (embData (k := k) e hhd htl) (embData e.symm (relabel_symm_hd e hhd) (relabel_symm_tl e htl)) =
      SubstData.id Q' k :=
  SubstData.ext (funext fun b => by
    show (embData e hhd htl).hom (arr (e.symm b)) = arr b
    rw [hom_arr]; simp [embData])

lemma relabel_comp' :
    SubstData.comp (embData (k := k) e.symm (relabel_symm_hd e hhd) (relabel_symm_tl e htl)) (embData e hhd htl) =
      SubstData.id Q k :=
  SubstData.ext (funext fun a => by
    show (embData e.symm _ _).hom (arr (e a)) = arr a
    rw [hom_arr]; simp [embData])

/-- Relabelling arrows along a bijection compatible with heads, tails and degrees is a graded right-equivalence
onto the relabelled potential. -/
theorem GRightEquiv.of_relabel {P P' : GQP V k G r} (e : P.Q.Arr ≃ P'.Q.Arr) (hhd : ∀ a, P'.Q.hd (e a) = P.Q.hd a)
    (htl : ∀ a, P'.Q.tl (e a) = P.Q.tl a) (hdeg : ∀ a, P'.d (e a) = P.d a)
    (hS : CycEquiv ((embData e hhd htl).hom P.S) P'.S) : GRightEquiv P P' :=
  GRightEquiv.of_data _ _ (relabel_comp e hhd htl) (relabel_comp' e hhd htl)
    (fun a => by rw [← hdeg a]; exact isHomog_arr (e a)) hS

end Relabel

/-! ### Direct sums of substitutions and of right-equivalences -/

section SumData

variable {Q1 Q2 Q1' Q2' Q1'' Q2'' : Quiv V}

/-- The direct sum of two substitutions. -/
noncomputable def sumData (x1 : SubstData Q1 Q1' k) (x2 : SubstData Q2 Q2' k) : SubstData (Q1.sum Q2) (Q1'.sum Q2') k where
  x := Sum.elim (fun a => (inlData Q1' Q2').hom (x1.x a)) (fun b => (inrData Q1' Q2').hom (x2.x b))
  mem := by
    rintro (a | b)
    · exact hom_mem _ (x1.mem a)
    · exact hom_mem _ (x2.mem b)
  left := by
    rintro (a | b)
    · show ev (Q1.hd a) * (inlData Q1' Q2').hom (x1.x a) = (inlData Q1' Q2').hom (x1.x a)
      rw [← (inlData Q1' Q2').hom_ev, ← map_mul, x1.left]
    · show ev (Q2.hd b) * (inrData Q1' Q2').hom (x2.x b) = (inrData Q1' Q2').hom (x2.x b)
      rw [← (inrData Q1' Q2').hom_ev, ← map_mul, x2.left]
  right := by
    rintro (a | b)
    · show (inlData Q1' Q2').hom (x1.x a) * ev (Q1.tl a) = (inlData Q1' Q2').hom (x1.x a)
      rw [← (inlData Q1' Q2').hom_ev, ← map_mul, x1.right]
    · show (inrData Q1' Q2').hom (x2.x b) * ev (Q2.tl b) = (inrData Q1' Q2').hom (x2.x b)
      rw [← (inrData Q1' Q2').hom_ev, ← map_mul, x2.right]

lemma sumData_inl (x1 : SubstData Q1 Q1' k) (x2 : SubstData Q2 Q2' k) (f : CPA Q1 k) :
    (sumData x1 x2).hom ((inlData Q1 Q2).hom f) = (inlData Q1' Q2').hom (x1.hom f) := by
  have : (sumData x1 x2).hom.comp (inlData Q1 Q2).hom = (inlData Q1' Q2').hom.comp x1.hom :=
    alg_ext (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev])
      (fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hom_arr, hom_arr]
        show (sumData x1 x2).hom (arr (Sum.inl a)) = _
        rw [hom_arr]; rfl)
  exact congrArg (fun φ => φ f) this

lemma sumData_inr (x1 : SubstData Q1 Q1' k) (x2 : SubstData Q2 Q2' k) (f : CPA Q2 k) :
    (sumData x1 x2).hom ((inrData Q1 Q2).hom f) = (inrData Q1' Q2').hom (x2.hom f) := by
  have : (sumData x1 x2).hom.comp (inrData Q1 Q2).hom = (inrData Q1' Q2').hom.comp x2.hom :=
    alg_ext (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev])
      (fun a => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, hom_arr, hom_arr]
        show (sumData x1 x2).hom (arr (Sum.inr a)) = _
        rw [hom_arr]; rfl)
  exact congrArg (fun φ => φ f) this

lemma sumData_comp (y1 : SubstData Q1' Q1'' k) (y2 : SubstData Q2' Q2'' k) (x1 : SubstData Q1 Q1' k)
    (x2 : SubstData Q2 Q2' k) :
    SubstData.comp (sumData y1 y2) (sumData x1 x2) = sumData (SubstData.comp y1 x1) (SubstData.comp y2 x2) := by
  refine SubstData.ext (funext fun c => ?_)
  rcases c with a | b
  · exact sumData_inl y1 y2 (x1.x a)
  · exact sumData_inr y1 y2 (x2.x b)

lemma sumData_id : sumData (SubstData.id Q1 k) (SubstData.id Q2 k) = SubstData.id (Q1.sum Q2) k := by
  refine SubstData.ext (funext fun c => ?_)
  rcases c with a | b
  · show (inlData Q1 Q2).hom (arr a) = arr (Sum.inl a); rw [hom_arr]; rfl
  · show (inrData Q1 Q2).hom (arr b) = arr (Sum.inr b); rw [hom_arr]; rfl

lemma IsGraded.sumData {d1 : Q1.Arr → G} {d2 : Q2.Arr → G} {d1' : Q1'.Arr → G} {d2' : Q2'.Arr → G}
    {x1 : SubstData Q1 Q1' k} {x2 : SubstData Q2 Q2' k} (h1 : x1.IsGraded d1 d1') (h2 : x2.IsGraded d2 d2') :
    (sumData x1 x2).IsGraded (Sum.elim d1 d2) (Sum.elim d1' d2') := by
  rintro (a | b)
  · exact (isGraded_inlData d1' d2').hom _ _ (h1 a)
  · exact (isGraded_inrData d1' d2').hom _ _ (h2 b)

end SumData

lemma GRightEquiv.data {P P' : GQP V k G r} (h : GRightEquiv P P') :
    ∃ (x : SubstData P.Q P'.Q k) (y : SubstData P'.Q P.Q k), SubstData.comp x y = SubstData.id P'.Q k ∧
      SubstData.comp y x = SubstData.id P.Q k ∧ x.IsGraded P.d P'.d ∧ y.IsGraded P'.d P.d ∧
      CycEquiv (x.hom P.S) P'.S := by
  obtain ⟨φ, hφ, hg, hc⟩ := h
  have hφ' : ∀ i, (φ : CPA P.Q k →ₐ[k] CPA P'.Q k) (ev i) = ev i := hφ
  have hψ : ∀ i, (φ.symm : CPA P'.Q k →ₐ[k] CPA P.Q k) (ev i) = ev i := by
    intro i; apply φ.injective; show φ (φ.symm (ev i)) = φ (ev i); rw [AlgEquiv.apply_symm_apply, hφ]
  refine ⟨dataOf _ hφ', dataOf _ hψ, ?_, ?_, isGraded_dataOf _ hφ' hg,
    isGraded_dataOf _ hψ (isGradedMap_symm φ hφ hg), ?_⟩
  · apply ext_of_hom
    rw [comp_hom, ← eq_hom _ hφ', ← eq_hom _ hψ, id_hom]
    exact AlgHom.ext fun f => φ.apply_symm_apply f
  · apply ext_of_hom
    rw [comp_hom, ← eq_hom _ hφ', ← eq_hom _ hψ, id_hom]
    exact AlgHom.ext fun f => φ.symm_apply_apply f
  · rw [← eq_hom _ hφ']; exact hc

/-- Direct sums of graded right-equivalences are graded right-equivalences. -/
theorem GRightEquiv.sum {P1 P2 P1' P2' : GQP V k G r} (h1 : GRightEquiv P1 P1') (h2 : GRightEquiv P2 P2') :
    GRightEquiv (P1.sum P2) (P1'.sum P2') := by
  obtain ⟨x1, y1, hxy1, hyx1, hg1, -, hc1⟩ := h1.data
  obtain ⟨x2, y2, hxy2, hyx2, hg2, -, hc2⟩ := h2.data
  refine GRightEquiv.of_data (sumData x1 x2) (sumData y1 y2) ?_ ?_ (IsGraded.sumData hg1 hg2) ?_
  · have := sumData_comp x1 x2 y1 y2
    rw [hxy1, hxy2, sumData_id] at this
    exact this
  · have := sumData_comp y1 y2 x1 x2
    rw [hyx1, hyx2, sumData_id] at this
    exact this
  · show CycEquiv ((sumData x1 x2).hom ((inlData P1.Q P2.Q).hom P1.S + (inrData P1.Q P2.Q).hom P2.S))
      ((inlData P1'.Q P2'.Q).hom P1'.S + (inrData P1'.Q P2'.Q).hom P2'.S)
    rw [map_add, sumData_inl, sumData_inr]
    exact (hc1.map _).add (hc2.map _)

/-! ### Associativity, commutativity, the empty QP -/

lemma hom_eq_of_arr {Q Q' : Quiv V} {ψ₁ ψ₂ : CPA Q k →ₐ[k] CPA Q' k} (h₁ : ∀ i, ψ₁ (ev i) = ev i)
    (h₂ : ∀ i, ψ₂ (ev i) = ev i) (h : ∀ a, ψ₁ (arr a) = ψ₂ (arr a)) (f : CPA Q k) : ψ₁ f = ψ₂ f :=
  congrArg (fun φ => φ f) (alg_ext h₁ h₂ h)

section AssocComm

variable {Q1 Q2 Q3 : Quiv V}

/-- The relabelling `(Q1 ⊕ Q2) ⊕ Q3 ≅ Q1 ⊕ (Q2 ⊕ Q3)`. -/
noncomputable def assocData (Q1 Q2 Q3 : Quiv V) : SubstData ((Q1.sum Q2).sum Q3) (Q1.sum (Q2.sum Q3)) k :=
  embData (Equiv.sumAssoc Q1.Arr Q2.Arr Q3.Arr) (by rintro ((a | a) | a) <;> rfl) (by rintro ((a | a) | a) <;> rfl)

lemma assoc_inl_inl (f : CPA Q1 k) : (assocData (k := k) Q1 Q2 Q3).hom ((inlData (Q1.sum Q2) Q3).hom ((inlData Q1 Q2).hom f)) =
    (inlData Q1 (Q2.sum Q3)).hom f := by
  refine hom_eq_of_arr (ψ₁ := (assocData (k := k) Q1 Q2 Q3).hom.comp ((inlData (Q1.sum Q2) Q3).hom.comp (inlData Q1 Q2).hom))
    (fun i => by rw [AlgHom.comp_apply, AlgHom.comp_apply, hom_ev, hom_ev, hom_ev]) (fun i => hom_ev _ i)
    (fun a => ?_) f
  simp only [AlgHom.comp_apply, hom_arr, inlData, inrData, assocData, embData]
  rfl

lemma assoc_inl_inr (f : CPA Q2 k) : (assocData (k := k) Q1 Q2 Q3).hom ((inlData (Q1.sum Q2) Q3).hom ((inrData Q1 Q2).hom f)) =
    (inrData Q1 (Q2.sum Q3)).hom ((inlData Q2 Q3).hom f) := by
  refine hom_eq_of_arr (ψ₁ := (assocData (k := k) Q1 Q2 Q3).hom.comp ((inlData (Q1.sum Q2) Q3).hom.comp (inrData Q1 Q2).hom))
    (ψ₂ := (inrData Q1 (Q2.sum Q3)).hom.comp (inlData Q2 Q3).hom)
    (fun i => by rw [AlgHom.comp_apply, AlgHom.comp_apply, hom_ev, hom_ev, hom_ev])
    (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun a => ?_) f
  simp only [AlgHom.comp_apply, hom_arr, inlData, inrData, assocData, embData]
  rfl

lemma assoc_inr (f : CPA Q3 k) : (assocData (k := k) Q1 Q2 Q3).hom ((inrData (Q1.sum Q2) Q3).hom f) =
    (inrData Q1 (Q2.sum Q3)).hom ((inrData Q2 Q3).hom f) := by
  refine hom_eq_of_arr (ψ₁ := (assocData (k := k) Q1 Q2 Q3).hom.comp (inrData (Q1.sum Q2) Q3).hom)
    (ψ₂ := (inrData Q1 (Q2.sum Q3)).hom.comp (inrData Q2 Q3).hom)
    (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev])
    (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun a => ?_) f
  simp only [AlgHom.comp_apply, hom_arr, inlData, inrData, assocData, embData]
  rfl

/-- The relabelling `Q1 ⊕ Q2 ≅ Q2 ⊕ Q1`. -/
noncomputable def commData (Q1 Q2 : Quiv V) : SubstData (Q1.sum Q2) (Q2.sum Q1) k :=
  embData (Equiv.sumComm Q1.Arr Q2.Arr) (by rintro (a | a) <;> rfl) (by rintro (a | a) <;> rfl)

lemma comm_inl (f : CPA Q1 k) : (commData (k := k) Q1 Q2).hom ((inlData Q1 Q2).hom f) = (inrData Q2 Q1).hom f := by
  refine hom_eq_of_arr (ψ₁ := (commData (k := k) Q1 Q2).hom.comp (inlData Q1 Q2).hom)
    (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun i => hom_ev _ i) (fun a => ?_) f
  simp only [AlgHom.comp_apply, hom_arr, inlData, inrData, commData, embData]
  rfl

lemma comm_inr (f : CPA Q2 k) : (commData (k := k) Q1 Q2).hom ((inrData Q1 Q2).hom f) = (inlData Q2 Q1).hom f := by
  refine hom_eq_of_arr (ψ₁ := (commData (k := k) Q1 Q2).hom.comp (inrData Q1 Q2).hom)
    (fun i => by rw [AlgHom.comp_apply, hom_ev, hom_ev]) (fun i => hom_ev _ i) (fun a => ?_) f
  simp only [AlgHom.comp_apply, hom_arr, inlData, inrData, commData, embData]
  rfl

end AssocComm

theorem GRightEquiv.sum_assoc (P1 P2 P3 : GQP V k G r) :
    GRightEquiv ((P1.sum P2).sum P3) (P1.sum (P2.sum P3)) := by
  refine GRightEquiv.of_relabel (P := (P1.sum P2).sum P3) (P' := P1.sum (P2.sum P3))
    (Equiv.sumAssoc P1.Q.Arr P2.Q.Arr P3.Q.Arr) (by rintro ((a | a) | a) <;> rfl) (by rintro ((a | a) | a) <;> rfl)
    (by rintro ((a | a) | a) <;> rfl) ?_
  show CycEquiv ((assocData (k := k) P1.Q P2.Q P3.Q).hom ((inlData (P1.Q.sum P2.Q) P3.Q).hom ((inlData P1.Q P2.Q).hom P1.S +
    (inrData P1.Q P2.Q).hom P2.S) + (inrData (P1.Q.sum P2.Q) P3.Q).hom P3.S))
    ((inlData P1.Q (P2.Q.sum P3.Q)).hom P1.S + (inrData P1.Q (P2.Q.sum P3.Q)).hom
      ((inlData P2.Q P3.Q).hom P2.S + (inrData P2.Q P3.Q).hom P3.S))
  rw [map_add, map_add, map_add, map_add, assoc_inl_inl, assoc_inl_inr, assoc_inr, add_assoc]
  exact CycEquiv.refl _

theorem GRightEquiv.sum_comm (P1 P2 : GQP V k G r) : GRightEquiv (P1.sum P2) (P2.sum P1) := by
  refine GRightEquiv.of_relabel (P := P1.sum P2) (P' := P2.sum P1) (Equiv.sumComm P1.Q.Arr P2.Q.Arr)
    (by rintro (a | a) <;> rfl) (by rintro (a | a) <;> rfl) (by rintro (a | a) <;> rfl) ?_
  show CycEquiv ((commData (k := k) P1.Q P2.Q).hom ((inlData P1.Q P2.Q).hom P1.S + (inrData P1.Q P2.Q).hom P2.S))
    ((inlData P2.Q P1.Q).hom P2.S + (inrData P2.Q P1.Q).hom P1.S)
  rw [map_add, comm_inl, comm_inr, add_comm]
  exact CycEquiv.refl _

/-- The quiver without arrows. -/
def Quiv.empty (V : Type) : Quiv V where
  Arr := Empty
  hd := Empty.elim
  tl := Empty.elim

/-- The empty QP (no arrows, potential `0`); it is trivial and reduced. -/
noncomputable def GQP.empty : GQP V k G r where
  Q := Quiv.empty V
  d := Empty.elim
  S := 0
  noLoops a := a.elim
  isPot := isPot_zero
  homog := isHomog_zero r

lemma GQP.empty_isTrivial : (GQP.empty : GQP V k G r).IsTrivial := by
  haveI : IsEmpty (GQP.empty : GQP V k G r).Q.Arr := (inferInstance : IsEmpty Empty)
  refine ⟨by ext p; simp [GQP.empty], ?_⟩
  have h1 : Set.range (fun a : (GQP.empty : GQP V k G r).Q.Arr => cder a (GQP.empty : GQP V k G r).S) = ∅ :=
    Set.range_eq_empty _
  have h2 : Set.range (arr : (GQP.empty : GQP V k G r).Q.Arr → CPA (GQP.empty : GQP V k G r).Q k) = ∅ :=
    Set.range_eq_empty _
  rw [h1, h2]

lemma GQP.empty_isReduced : (GQP.empty : GQP V k G r).IsReduced := by ext p; simp [GQP.empty]

theorem GRightEquiv.empty_sum (P : GQP V k G r) : GRightEquiv P (GQP.empty.sum P) := by
  refine GRightEquiv.of_relabel (P := P) (P' := GQP.empty.sum P) (Equiv.emptySum Empty P.Q.Arr).symm
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  rw [GQP.sum_S, show (GQP.empty : GQP V k G r).S = 0 from rfl, map_zero, zero_add]
  exact CycEquiv.refl _

/-! ### The trivial QP of a single 2-cycle -/

lemma cder_arr_mul_arr {Q : Quiv V} (x y : Q.Arr) (hxy : x ≠ y) (h1 : Q.tl x = Q.hd y) (h2 : Q.tl y = Q.hd x)
    (c : Q.Arr) :
    cder c (arr x * arr y : CPA Q k) = (if c = x then arr y else 0) + (if c = y then arr x else 0) := by
  set P : Path Q := (Path.ofArr x).comp (Path.ofArr y) h1 with hP
  have hPc : P.IsCyc := ⟨h2.symm, by simp [hP, Path.len_comp]⟩
  have hS : (arr x * arr y : CPA Q k) = single P := by
    rw [arr, arr, single_mul_single, dif_pos (show (Path.ofArr x).tl = (Path.ofArr y).hd from h1)]
  have hcoeffP : ∀ C : Path Q, C.IsCyc → (single P : CPA Q k).coeff C = if C.w = [x, y] then 1 else 0 := by
    intro C hC
    rw [coeff_single]
    by_cases hw : C.w = [x, y]
    · rw [if_pos (hC.ext hPc (by rw [hw]; rfl)), if_pos hw]
    · rw [if_neg (fun h => hw (by rw [h]; rfl)), if_neg hw]
  rw [hS]
  ext q
  rw [coeff_cder, coeff_add]
  by_cases hq : q.len = 1
  · obtain ⟨z, rfl⟩ := Path.eq_ofArr_of_len_one hq
    have hR : (if c = x then (arr y : CPA Q k) else 0).coeff (Path.ofArr z) +
        (if c = y then (arr x : CPA Q k) else 0).coeff (Path.ofArr z) =
        (if c = x ∧ y = z then 1 else 0) + (if c = y ∧ x = z then 1 else 0) := by
      by_cases hcx : c = x <;> by_cases hcy : c = y <;> simp [hcx, hcy, coeff_arr_ofArr, hxy, Ne.symm hxy]
    rw [hR]
    by_cases h : Q.tl c = (Path.ofArr z).hd ∧ (Path.ofArr z).tl = Q.hd c
    · rw [dif_pos h]
      have hC := isCyc_cons (a := c) (q := Path.ofArr z) (h := h.1) h.2
      simp only [Path.len_ofArr, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Function.iterate_zero, id_eq, Function.iterate_one]
      rw [hcoeffP _ hC, hcoeffP _ hC.rot_cyc, rot_w hC]
      simp only [Path.cons, Path.ofArr, List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
        List.cons.injEq, and_true]
      by_cases hcx : c = x <;> by_cases hzy : z = y <;> by_cases hzx : z = x <;> by_cases hcy : c = y <;>
        simp_all [eq_comm]
    · rw [dif_neg h]
      have e1 : ¬ (c = x ∧ y = z) := by
        rintro ⟨rfl, rfl⟩; exact h ⟨h1, h2⟩
      have e2 : ¬ (c = y ∧ x = z) := by
        rintro ⟨rfl, rfl⟩; exact h ⟨h2, h1⟩
      rw [if_neg e1, if_neg e2, add_zero]
  · have hz : ∀ (z : Q.Arr), (arr z : CPA Q k).coeff q = 0 := fun z => by
      rw [arr, coeff_single, if_neg]; rintro rfl; exact hq rfl
    have hR : (if c = x then (arr y : CPA Q k) else 0).coeff q + (if c = y then (arr x : CPA Q k) else 0).coeff q = 0 := by
      split_ifs <;> simp [hz]
    rw [hR]
    split_ifs with h
    · refine Finset.sum_eq_zero fun r _ => ?_
      rw [coeff_single, if_neg]
      intro hc
      have := congrArg Path.len hc
      rw [len_iterate, len_cons, hP, Path.len_comp] at this
      simp at this; exact hq this
    · rfl

end QuiverMutation.QP
