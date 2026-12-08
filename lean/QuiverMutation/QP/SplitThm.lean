import QuiverMutation.QP.Split

/-!
# The splitting theorem, existence (DWZ I, Thm 4.6; AO Thm 6.6)

`GQP.exists_split`: every graded QP is graded right-equivalent to the direct sum of a trivial graded QP and a
reduced graded QP. Proof: split off one trivial pair at a time (`onePair`, DWZ Lemmas 4.7/4.8), relabel
`Q ≅ (pair) ⊕ (remaining arrows)`, and induct on the number of arrows; when all quadratic orbit sums vanish,
`S ~ S - S⁽²⁾` is reduced.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]
  {r : G}

/-! ### Direct sums of trivial QPs -/

lemma inlData_eq (Q1 Q2 : Quiv V) :
    inlData (k := k) Q1 Q2 = embData (Q' := Q1.sum Q2) Sum.inl (fun _ => rfl) (fun _ => rfl) :=
  SubstData.ext rfl

lemma inrData_eq (Q1 Q2 : Quiv V) :
    inrData (k := k) Q1 Q2 = embData (Q' := Q1.sum Q2) Sum.inr (fun _ => rfl) (fun _ => rfl) :=
  SubstData.ext rfl

lemma map_mem_span {Q Q' : Quiv V} (L : CPA Q k →ₗ[k] CPA Q' k) {s : Set (CPA Q k)} {t : Set (CPA Q' k)}
    (h : ∀ x ∈ s, L x ∈ Submodule.span k t) {f : CPA Q k} (hf : f ∈ Submodule.span k s) :
    L f ∈ Submodule.span k t := by
  have : Submodule.span k s ≤ (Submodule.span k t).comap L := Submodule.span_le.mpr fun x hx => h x hx
  exact this hf

lemma lenComp_add {Q : Quiv V} (n : ℕ) (f g : CPA Q k) : lenComp n (f + g) = lenComp n f + lenComp n g := by
  ext p; simp only [coeff_lenComp, coeff_add]; split_ifs <;> simp

lemma lenComp_sub {Q : Quiv V} (n : ℕ) (f g : CPA Q k) : lenComp n (f - g) = lenComp n f - lenComp n g := by
  ext p; simp only [coeff_lenComp, coeff_sub]; split_ifs <;> simp

lemma lenComp_lenComp {Q : Quiv V} (n : ℕ) (f : CPA Q k) : lenComp n (lenComp n f) = lenComp n f := by
  ext p; simp only [coeff_lenComp]; split_ifs <;> simp

theorem isTrivial_sum_aux {Q1 Q2 : Quiv V} {S1 : CPA Q1 k} {S2 : CPA Q2 k}
    (h1 : lenComp 2 S1 = S1 ∧ Submodule.span k (Set.range fun a => cder a S1) = Submodule.span k (Set.range arr))
    (h2 : lenComp 2 S2 = S2 ∧ Submodule.span k (Set.range fun a => cder a S2) = Submodule.span k (Set.range arr)) :
    lenComp 2 ((inlData Q1 Q2).hom S1 + (inrData Q1 Q2).hom S2) = (inlData Q1 Q2).hom S1 + (inrData Q1 Q2).hom S2 ∧
      Submodule.span k (Set.range fun c => cder c ((inlData Q1 Q2).hom S1 + (inrData Q1 Q2).hom S2)) =
        Submodule.span k (Set.range (arr : (Q1.sum Q2).Arr → CPA (Q1.sum Q2) k)) := by
  rw [inlData_eq, inrData_eq]
  have ce1 := fun a f => cder_emb (k := k) (Q' := Q1.sum Q2) Sum.inl (fun _ => rfl) (fun _ => rfl)
    Sum.inl_injective a f
  have ce2 := fun a f => cder_emb (k := k) (Q' := Q1.sum Q2) Sum.inr (fun _ => rfl) (fun _ => rfl)
    Sum.inr_injective a f
  have cz1 := fun (b : Q2.Arr) f => cder_emb_of_not_range (k := k) (Q' := Q1.sum Q2) Sum.inl (fun _ => rfl)
    (fun _ => rfl) (c := Sum.inr b) (by rintro ⟨x, hx⟩; cases hx) f
  have cz2 := fun (a : Q1.Arr) f => cder_emb_of_not_range (k := k) (Q' := Q1.sum Q2) Sum.inr (fun _ => rfl)
    (fun _ => rfl) (c := Sum.inl a) (by rintro ⟨x, hx⟩; cases hx) f
  set e1 := embData (k := k) (Q' := Q1.sum Q2) Sum.inl (fun _ => rfl) (fun _ => rfl)
  set e2 := embData (k := k) (Q' := Q1.sum Q2) Sum.inr (fun _ => rfl) (fun _ => rfl)
  refine ⟨?_, ?_⟩
  · rw [lenComp_add, lenComp_emb, lenComp_emb, h1.1, h2.1]
  · have hcd : ∀ c : (Q1.sum Q2).Arr, cder c (e1.hom S1 + e2.hom S2) =
        Sum.elim (fun a => e1.hom (cder a S1)) (fun b => e2.hom (cder b S2)) c := by
      rintro (a | b)
      · rw [cder_add, ce1, cz2, add_zero]; rfl
      · rw [cder_add, ce2, cz1, zero_add]; rfl
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      simp only
      rw [hcd]
      rcases c with a | b
      · refine map_mem_span e1.hom.toLinearMap (s := Set.range (arr : Q1.Arr → CPA Q1 k)) ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨Sum.inl x, by simp [hom_arr, e1, embData]⟩
        · rw [← h1.2]; exact Submodule.subset_span ⟨a, rfl⟩
      · refine map_mem_span e2.hom.toLinearMap (s := Set.range (arr : Q2.Arr → CPA Q2 k)) ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨Sum.inr x, by simp [hom_arr, e2, embData]⟩
        · rw [← h2.2]; exact Submodule.subset_span ⟨b, rfl⟩
    · rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      rcases c with a | b
      · have : (arr (Sum.inl a : (Q1.sum Q2).Arr) : CPA (Q1.sum Q2) k) = e1.hom (arr a) := by
          rw [hom_arr]; rfl
        rw [this]
        refine map_mem_span e1.hom.toLinearMap (s := Set.range fun a => cder a S1) ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨Sum.inl x, hcd (Sum.inl x)⟩
        · rw [h1.2]; exact Submodule.subset_span ⟨a, rfl⟩
      · have : (arr (Sum.inr b : (Q1.sum Q2).Arr) : CPA (Q1.sum Q2) k) = e2.hom (arr b) := by
          rw [hom_arr]; rfl
        rw [this]
        refine map_mem_span e2.hom.toLinearMap (s := Set.range fun a => cder a S2) ?_ ?_
        · rintro _ ⟨x, rfl⟩
          exact Submodule.subset_span ⟨Sum.inr x, hcd (Sum.inr x)⟩
        · rw [h2.2]; exact Submodule.subset_span ⟨b, rfl⟩

/-- Direct sums of trivial QPs are trivial. -/
theorem GQP.IsTrivial.sum {T1 T2 : GQP V k G r} (h1 : T1.IsTrivial) (h2 : T2.IsTrivial) : (T1.sum T2).IsTrivial :=
  isTrivial_sum_aux h1 h2

/-! ### The trivial QP of one 2-cycle -/

lemma isPot_arr_mul_arr {Q : Quiv V} (x y : Q.Arr) (h1 : Q.tl x = Q.hd y) (h2 : Q.tl y = Q.hd x) :
    (arr x * arr y : CPA Q k).IsPot := by
  rw [arr, arr, single_mul_single, dif_pos (show (Path.ofArr x).tl = (Path.ofArr y).hd from h1)]
  exact isPot_single ⟨h2.symm, by simp [Path.len_comp]⟩

lemma lenComp_arr_mul_arr {Q : Quiv V} (x y : Q.Arr) (h1 : Q.tl x = Q.hd y) :
    lenComp 2 (arr x * arr y : CPA Q k) = arr x * arr y := by
  rw [arr, arr, single_mul_single, dif_pos (show (Path.ofArr x).tl = (Path.ofArr y).hd from h1)]
  ext p; simp only [coeff_lenComp, coeff_single]
  by_cases hp : p = (Path.ofArr x).comp (Path.ofArr y) h1
  · subst hp; simp [Path.len_comp]
  · simp [hp]

/-- The quiver with two arrows `false : j → i` and `true : i → j`. -/
abbrev pairQuiv (i j : V) : Quiv V where
  Arr := Bool
  hd := fun t => if t then j else i
  tl := fun t => if t then i else j

/-- The trivial QP `(a : j → i, b : i → j; S = ab)` with `d a = da`, `d b = db`, `da + db = r`. -/
noncomputable def pairQP (i j : V) (hij : i ≠ j) (da db : G) (hr : da + db = r) : GQP V k G r where
  Q := pairQuiv i j
  d := fun (t : Bool) => if t then db else da
  S := arr false * arr true
  noLoops := by
    intro t; cases t
    · exact hij
    · exact Ne.symm hij
  isPot := isPot_arr_mul_arr (Q := pairQuiv i j) false true rfl rfl
  homog := by
    rw [← hr]
    exact (isHomog_arr (Q := pairQuiv i j) (d := fun (t : Bool) => if t then db else da) false).mul
      (isHomog_arr (Q := pairQuiv i j) (d := fun (t : Bool) => if t then db else da) true)

theorem pairQP_isTrivial (i j : V) (hij : i ≠ j) (da db : G) (hr : da + db = r) :
    (pairQP (k := k) i j hij da db hr).IsTrivial := by
  refine ⟨?_, ?_⟩
  · exact lenComp_arr_mul_arr (Q := pairQuiv i j) false true rfl
  · congr 1
    ext x
    simp only [Set.mem_range]
    have hc : ∀ t : Bool, cder t (pairQP (k := k) i j hij da db hr).S = arr (!t) := by
      intro t
      have := cder_arr_mul_arr (k := k) (Q := pairQuiv i j) false true Bool.false_ne_true rfl rfl t
      show cder t (arr false * arr true : CPA (pairQuiv i j) k) = _
      rw [this]
      cases t <;> simp <;> rfl
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨!t, (hc t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨!t, by rw [hc]; simp⟩

/-! ### Removing a pair of arrows -/

section Erase

variable {Q : Quiv V} (a b : Q.Arr)

/-- The quiver with the arrows `a, b` removed. -/
def Quiv.erase2 (Q : Quiv V) (a b : Q.Arr) : Quiv V where
  Arr := {c : Q.Arr // c ≠ a ∧ c ≠ b}
  hd c := Q.hd c.1
  tl c := Q.tl c.1

/-- The inclusion of the remaining arrows. -/
noncomputable def eraseEmb : SubstData (Q.erase2 a b) Q k :=
  embData (Q := Q.erase2 a b) Subtype.val (fun _ => rfl) (fun _ => rfl)

/-- The restriction of a potential avoiding `a, b` to the remaining arrows. -/
def pullback2 (S : CPA Q k) : CPA (Q.erase2 a b) k :=
  ⟨fun q => S.coeff (q.mapArr (Q := Q.erase2 a b) Subtype.val (fun _ => rfl) (fun _ => rfl))⟩

lemma eraseEmb_pullback2 {S : CPA Q k} (hS : Avoids (fun c => c = a ∨ c = b) S) :
    (eraseEmb (k := k) a b).hom (pullback2 a b S) = S := by
  ext q
  by_cases hq : ∀ c ∈ q.w, c ∈ Set.range (Subtype.val : (Q.erase2 a b).Arr → Q.Arr)
  · obtain ⟨p, rfl⟩ := exists_mapArr (Q := Q.erase2 a b) Subtype.val (fun _ => rfl) (fun _ => rfl) hq
    rw [eraseEmb, coeff_emb_map _ _ _ Subtype.val_injective]
    rfl
  · push Not at hq
    obtain ⟨c, hc, hcr⟩ := hq
    rw [eraseEmb, coeff_emb_of_not_mem _ _ _ _ _ (not_mapArr_of_not_range _ _ _ hc hcr)]
    by_contra hne
    apply hcr
    have := hS q (Ne.symm hne) c hc
    push Not at this
    exact ⟨⟨c, this.1, this.2⟩, rfl⟩

lemma pullback2_isPot {S : CPA Q k} (hS : S.IsPot) : (pullback2 a b S).IsPot := fun q hq => by
  have := hS _ hq
  exact (Path.mapArr_isCyc (Q := Q.erase2 a b) Subtype.val (fun _ => rfl) (fun _ => rfl)).mp this

lemma pullback2_homog {d : Q.Arr → G} {g : G} {S : CPA Q k} (hS : IsHomog d g S) :
    IsHomog (fun c : (Q.erase2 a b).Arr => d c.1) g (pullback2 a b S) := fun q hq => by
  have := hS _ hq
  rw [Path.deg_mapArr] at this
  exact this

omit [Fintype V] in
/-- `Q ≅ pair ⊕ (Q minus a, b)`. -/
def splitEquiv (hab : a ≠ b) : Q.Arr ≃ Bool ⊕ {c : Q.Arr // c ≠ a ∧ c ≠ b} where
  toFun c := if h : c = a then Sum.inl false else if h' : c = b then Sum.inl true else Sum.inr ⟨c, h, h'⟩
  invFun := Sum.elim (fun t => if t then b else a) Subtype.val
  left_inv c := by
    by_cases h : c = a
    · subst h; simp
    · by_cases h' : c = b
      · subst h'; simp [h]
      · simp [h, h']
  right_inv := by
    rintro (t | ⟨c, h1, h2⟩)
    · cases t <;> simp [hab, Ne.symm hab]
    · simp [h1, h2]

omit [Fintype V] in
lemma splitEquiv_a (hab : a ≠ b) : splitEquiv a b hab a = Sum.inl false := by simp [splitEquiv]

omit [Fintype V] in
lemma splitEquiv_b (hab : a ≠ b) : splitEquiv a b hab b = Sum.inl true := by simp [splitEquiv, Ne.symm hab]

omit [Fintype V] in
lemma splitEquiv_other (hab : a ≠ b) {c : Q.Arr} (h1 : c ≠ a) (h2 : c ≠ b) :
    splitEquiv a b hab c = Sum.inr ⟨c, h1, h2⟩ := by simp [splitEquiv, h1, h2]

end Erase

/-- The relabelling `Q ≅ (pair) ⊕ (Q minus a, b)` at the level of quivers. -/
theorem relabel_pair {Q : Quiv V} (d : Q.Arr → G) (a b : Q.Arr) (hab : a ≠ b) (h1 : Q.tl a = Q.hd b)
    (h2 : Q.tl b = Q.hd a) (S'' : CPA Q k) (hS''a : Avoids (fun c => c = a ∨ c = b) S'') :
    ∃ (x : SubstData Q ((pairQuiv (Q.hd a) (Q.tl a)).sum (Q.erase2 a b)) k)
      (y : SubstData ((pairQuiv (Q.hd a) (Q.tl a)).sum (Q.erase2 a b)) Q k),
      SubstData.comp x y = SubstData.id _ k ∧ SubstData.comp y x = SubstData.id Q k ∧
      x.IsGraded d (Sum.elim (fun t : Bool => if t then d b else d a) (fun c : (Q.erase2 a b).Arr => d c.1)) ∧
      x.hom (arr a * arr b + S'') = (inlData (pairQuiv (Q.hd a) (Q.tl a)) (Q.erase2 a b)).hom (arr false * arr true) +
        (inrData (pairQuiv (Q.hd a) (Q.tl a)) (Q.erase2 a b)).hom (pullback2 a b S'') := by
  let Q' := (pairQuiv (Q.hd a) (Q.tl a)).sum (Q.erase2 a b)
  let e : Q.Arr ≃ Q'.Arr := splitEquiv a b hab
  have hhd : ∀ c, Q'.hd (e c) = Q.hd c := by
    intro c
    show Q'.hd (splitEquiv a b hab c) = Q.hd c
    by_cases hca : c = a
    · subst hca; rw [splitEquiv_a]; rfl
    · by_cases hcb : c = b
      · subst hcb; rw [splitEquiv_b]; exact h1
      · rw [splitEquiv_other a b hab hca hcb]; rfl
  have htl : ∀ c, Q'.tl (e c) = Q.tl c := by
    intro c
    show Q'.tl (splitEquiv a b hab c) = Q.tl c
    by_cases hca : c = a
    · subst hca; rw [splitEquiv_a]; rfl
    · by_cases hcb : c = b
      · subst hcb; rw [splitEquiv_b]; exact h2.symm
      · rw [splitEquiv_other a b hab hca hcb]; rfl
  let E := embData (k := k) (Q := Q) (Q' := Q') e hhd htl
  refine ⟨E, embData e.symm (relabel_symm_hd e hhd) (relabel_symm_tl e htl), relabel_comp e hhd htl,
    relabel_comp' e hhd htl, ?_, ?_⟩
  · intro c
    have : Sum.elim (fun t : Bool => if t then d b else d a) (fun c : (Q.erase2 a b).Arr => d c.1) (e c) = d c := by
      show Sum.elim (fun t : Bool => if t then d b else d a) (fun c : (Q.erase2 a b).Arr => d c.1)
        (splitEquiv a b hab c) = d c
      by_cases hca : c = a
      · subst hca; rw [splitEquiv_a]; rfl
      · by_cases hcb : c = b
        · subst hcb; rw [splitEquiv_b]; rfl
        · rw [splitEquiv_other a b hab hca hcb]; rfl
    rw [← this]
    exact isHomog_arr (Q := Q') (e c)
  · have hEc : SubstData.comp E (eraseEmb a b) = inrData (pairQuiv (Q.hd a) (Q.tl a)) (Q.erase2 a b) := by
      refine SubstData.ext (funext fun c => ?_)
      show E.hom (arr (Q := Q) c.1) = arr (Q := Q') (Sum.inr c)
      rw [hom_arr]
      show arr (Q := Q') (splitEquiv a b hab c.1) = _
      rw [splitEquiv_other a b hab c.2.1 c.2.2]
      rfl
    have hES : E.hom S'' = (inrData (pairQuiv (Q.hd a) (Q.tl a)) (Q.erase2 a b)).hom (pullback2 a b S'') := by
      conv_lhs => rw [← eraseEmb_pullback2 a b hS''a]
      rw [← AlgHom.comp_apply, ← comp_hom, hEc]
    have hEab : E.hom (arr a * arr b) =
        (inlData (pairQuiv (Q.hd a) (Q.tl a)) (Q.erase2 a b)).hom (arr false * arr true) := by
      rw [map_mul, map_mul, hom_arr, hom_arr, hom_arr, hom_arr]
      show arr (Q := Q') (splitEquiv a b hab a) * arr (Q := Q') (splitEquiv a b hab b) =
        arr (Q := Q') (Sum.inl false) * arr (Q := Q') (Sum.inl true)
      rw [splitEquiv_a, splitEquiv_b]
      rfl
    rw [map_add, hEab, hES]

/-! ### The splitting theorem (existence) -/

lemma cycEquiv_sub_lenComp_two {Q : Quiv V} {S : CPA Q k} (hS : S.IsPot)
    (h : ∀ p : Path Q, p.IsCyc → p.len = 2 → osum S p = 0) : CycEquiv S (S - lenComp 2 S) := by
  have hL : (lenComp 2 S).IsPot := fun p hp => hS p (coeff_ne_zero_of_lenComp hp)
  rw [cycEquiv_iff_osum hS (hS.sub hL)]
  intro p hp
  rw [osum_sub, eq_comm, sub_eq_self]
  by_cases h2 : p.len = 2
  · rw [← h p hp h2]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [coeff_lenComp, if_pos (by rw [len_of_mem_orbit hq, h2])]
  · refine Finset.sum_eq_zero fun q hq => ?_
    rw [coeff_lenComp, if_neg (by rw [len_of_mem_orbit hq]; exact h2)]

lemma sub_lenComp_isReduced {Q : Quiv V} (S : CPA Q k) : lenComp 2 (S - lenComp 2 S) = 0 := by
  rw [lenComp_sub, lenComp_lenComp, sub_self]

/-- **Standard trivial QPs**: finite direct sums of the pairs `pairQP` (the normal form of DWZ Prop. 4.4). -/
inductive GQP.IsStd : GQP V k G r → Prop
  | empty : GQP.IsStd GQP.empty
  | cons (i j : V) (hij : i ≠ j) (da db : G) (hr : da + db = r) {P : GQP V k G r} :
      GQP.IsStd P → GQP.IsStd ((pairQP i j hij da db hr).sum P)

theorem GQP.IsStd.isTrivial {P : GQP V k G r} (h : P.IsStd) : P.IsTrivial := by
  induction h with
  | empty => exact GQP.empty_isTrivial
  | cons i j hij da db hr _ ih => exact (pairQP_isTrivial i j hij da db hr).sum ih

/-- **Splitting theorem, existence, with standard trivial part** (DWZ Thm 4.6 + Prop. 4.4, AO Thm 6.6): every
graded QP is graded right-equivalent to the direct sum of a standard trivial graded QP (a sum of pairs `ab`) and a
reduced graded QP. -/
theorem GQP.exists_split_std (P : GQP V k G r) :
    ∃ Pt Pr : GQP V k G r, Pt.IsStd ∧ Pr.IsReduced ∧ GRightEquiv P (Pt.sum Pr) := by
  induction h : Fintype.card P.Q.Arr using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hq : ∀ p : Path P.Q, p.IsCyc → p.len = 2 → osum P.S p = 0
  · -- base case: S ~ S - S⁽²⁾ is reduced
    let Pr : GQP V k G r := ⟨P.Q, P.d, P.S - lenComp 2 P.S, P.noLoops,
      P.isPot.sub (fun p hp => P.isPot p (coeff_ne_zero_of_lenComp hp)), P.homog.sub (isHomog_lenComp 2 P.homog)⟩
    refine ⟨GQP.empty, Pr, GQP.IsStd.empty, sub_lenComp_isReduced P.S, ?_⟩
    have h1 : GRightEquiv P Pr := GRightEquiv.of_bijective (P := P) (P' := Pr) (SubstData.id P.Q k)
      (by rw [id_hom]; exact Function.bijective_id) (isGraded_id P.d)
      (by rw [id_hom]; exact cycEquiv_sub_lenComp_two P.isPot hq)
    exact h1.trans (GRightEquiv.empty_sum Pr)
  · push Not at hq
    obtain ⟨p, hpc, hp2, hpS⟩ := hq
    obtain ⟨a, b, hw⟩ := List.length_eq_two.mp hp2
    have hv := p.valid
    rw [hw] at hv
    obtain ⟨ha, hb, hbt⟩ := hv
    simp only [isPath_nil] at hbt
    have h1 : P.Q.tl a = P.Q.hd b := hb.symm
    have h2 : P.Q.tl b = P.Q.hd a := by rw [hbt, ← hpc.1, ha]
    have hab : a ≠ b := by rintro rfl; exact P.noLoops a h2.symm
    have hpAB : pathAB h1 = p := (pathAB_isCyc h1 h2).ext hpc (by rw [hw]; rfl)
    have hr : P.d a + P.d b = r := by
      obtain ⟨q, hq, hqS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpS
      have hdeg := P.homog q hqS
      obtain ⟨m, hm⟩ := mem_orbit.mp hq
      have hqp : q.deg P.d = p.deg P.d := by
        rw [← hm]
        clear hm hdeg hqS hq
        induction m with
        | zero => rfl
        | succ m ihm => rw [Function.iterate_succ_apply', deg_rot, ihm]
      rw [hqp] at hdeg
      simpa [Path.deg, hw] using hdeg
    obtain ⟨ψ, hψb, hψg, S'', hS''p, hS''a, hS''g, hcyc⟩ :=
      onePair P.noLoops hab h1 h2 hr P.isPot P.homog (by rw [hpAB]; exact hpS)
    let P1 : GQP V k G r := ⟨P.Q, P.d, arr a * arr b + S'', P.noLoops,
      (isPot_arr_mul_arr a b h1 h2).add hS''p, (hr ▸ (isHomog_arr a).mul (isHomog_arr b)).add hS''g⟩
    have e1 : GRightEquiv P P1 := GRightEquiv.of_bijective (P := P) (P' := P1) ψ hψb hψg hcyc
    let P'' : GQP V k G r := ⟨P.Q.erase2 a b, fun c => P.d c.1, pullback2 a b S'', fun c => P.noLoops c.1,
      pullback2_isPot a b hS''p, pullback2_homog a b hS''g⟩
    let T : GQP V k G r := pairQP (P.Q.hd a) (P.Q.tl a) (P.noLoops a) (P.d a) (P.d b) hr
    have hcard : Fintype.card P''.Q.Arr < n := by
      rw [← h]
      have := Fintype.card_congr (splitEquiv a b hab)
      rw [Fintype.card_sum, Fintype.card_bool] at this
      show Fintype.card {c : P.Q.Arr // c ≠ a ∧ c ≠ b} < _
      omega
    obtain ⟨Pt'', Pr'', hPt'', hPr'', e3⟩ := ih _ hcard P'' rfl
    obtain ⟨x, y, hxy, hyx, hxg, hxS⟩ := relabel_pair (k := k) P.d a b hab h1 h2 S'' hS''a
    have hc : CycEquiv (x.hom (arr a * arr b + S''))
        ((inlData (pairQuiv (P.Q.hd a) (P.Q.tl a)) (P.Q.erase2 a b)).hom (arr false * arr true) +
          (inrData (pairQuiv (P.Q.hd a) (P.Q.tl a)) (P.Q.erase2 a b)).hom (pullback2 a b S'')) := by
      rw [hxS]; exact CycEquiv.refl _
    have e2 : GRightEquiv P1 (T.sum P'') := GRightEquiv.of_data (P := P1) (P' := T.sum P'') x y hxy hyx hxg hc
    refine ⟨T.sum Pt'', Pr'', GQP.IsStd.cons _ _ _ _ _ hr hPt'', hPr'', ?_⟩
    exact e1.trans (e2.trans (((GRightEquiv.refl T).sum e3).trans (GRightEquiv.sum_assoc T Pt'' Pr'').symm))

/-- **Splitting theorem, existence** (DWZ Thm 4.6, AO Thm 6.6; graded, for the generalized QPs of `GQP`): every
graded QP is graded right-equivalent to the direct sum of a trivial graded QP and a reduced graded QP. -/
theorem GQP.exists_split (P : GQP V k G r) :
    ∃ Pt Pr : GQP V k G r, Pt.IsTrivial ∧ Pr.IsReduced ∧ GRightEquiv P (Pt.sum Pr) := by
  obtain ⟨Pt, Pr, h1, h2, h3⟩ := P.exists_split_std
  exact ⟨Pt, Pr, h1.isTrivial, h2, h3⟩

end QuiverMutation.QP
