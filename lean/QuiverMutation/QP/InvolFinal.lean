import QuiverMutation.QP.InvolSteps

/-!
# Mutation is an involution (DWZ I, Thm 5.7) — assembly of Steps 1–3

`preMut_preMut_equiv`: the double pre-mutation `μ̃_v μ̃_v P` (constants `(ra, rb)` then `(rb, ra)`) is graded
right-equivalent to `P♯ = (Q̃̃, ι(S) + Σ [ba][a*b*])`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

lemma hom_hom_of_comp_id {Q Q' : Quiv V} {x : SubstData Q' Q k} {y : SubstData Q Q' k}
    (h : SubstData.comp x y = SubstData.id Q k) (g : CPA Q k) : x.hom (y.hom g) = g := by
  rw [← AlgHom.comp_apply, ← comp_hom, h, id_hom]; rfl

lemma comp3_eq_id {Q : Quiv V} {x1 y1 x2 y2 x3 y3 : SubstData Q Q k}
    (h1 : SubstData.comp x1 y1 = SubstData.id Q k) (h2 : SubstData.comp x2 y2 = SubstData.id Q k)
    (h3 : SubstData.comp x3 y3 = SubstData.id Q k) :
    SubstData.comp (SubstData.comp x3 (SubstData.comp x2 x1)) (SubstData.comp y1 (SubstData.comp y2 y3)) =
      SubstData.id Q k := by
  apply ext_of_hom
  rw [comp_hom, comp_hom, comp_hom, comp_hom, comp_hom, id_hom]
  refine AlgHom.ext fun f => ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply]
  rw [hom_hom_of_comp_id h1, hom_hom_of_comp_id h2, hom_hom_of_comp_id h3]

section Graded2

variable {Q : Quiv V} {v : V} (d : Q.Arr → G) (ra rb : G)

/-- The grading of the double pre-mutation (constants `(ra, rb)` then `(rb, ra)`). -/
abbrev d2 : (QQ Q v).Arr → G := pmDeg (preMutQuiv Q v) v (pmDeg Q v d ra rb) rb ra

lemma oldEmb_isGraded : (oldEmb (k := k) (Q := Q) (v := v)).IsGraded (pmDeg Q v d ra rb) (d2 d ra rb) := by
  intro x
  by_cases h : (preMutQuiv Q v).hd x ≠ v ∧ (preMutQuiv Q v).tl x ≠ v
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x x = arr (Sum.inl ⟨x, h⟩) := dif_pos h
    rw [e]; exact isHomog_arr (Q := QQ Q v) (d := d2 d ra rb) (Sum.inl ⟨x, h⟩)
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x x = 0 := dif_neg h
    rw [e]; exact isHomog_zero _

lemma iotaD_isGraded : (iotaD (k := k) (Q := Q) (v := v)).IsGraded d (d2 d ra rb) := by
  intro c
  show IsHomog _ (d c) (arr (iotaArr c))
  have h := isHomog_arr (Q := QQ Q v) (k := k) (d := d2 d ra rb) (iotaArr c)
  convert h using 1
  unfold iotaArr
  split_ifs with h1 h2
  · rfl
  · show d c = ra - (ra - d c); abel
  · show d c = rb - (rb - d c); abel

lemma g2_homog (x : (QQ Q v).Arr) : IsHomog (d2 d ra rb) (d2 d ra rb x) (g2 (k := k) x) := by
  rcases x with (⟨(c | z | a | b), h⟩ | y | x | y)
  case inl.inr.inl =>
    have := (isHomog_arr (Q := QQ Q v) (k := k) (d := d2 d ra rb) (OB ⟨z.1.1, z.2.1⟩)).mul
      (isHomog_arr (Q := QQ Q v) (k := k) (d := d2 d ra rb) (OA ⟨z.1.2, z.2.2⟩))
    convert this using 1
    show d z.1.1 + d z.1.2 = rb - (rb - d z.1.1) + (ra - (ra - d z.1.2))
    abel
  all_goals exact isHomog_zero _

lemma phi2_isGraded : (phi2 (k := k) (Q := Q) (v := v)).IsGraded (d2 d ra rb) (d2 d ra rb) :=
  isGraded_addData _ _ _ (g2_homog d ra rb)

variable {r : G} (hr : ra + rb = r)

lemma Gpot_homog {S : CPA Q k} (hS : IsHomog d r S) : IsHomog (d2 d ra rb) r (Gpot (v := v) S) :=
  (((phi2_isGraded d ra rb).comp (oldEmb_isGraded d ra rb)).hom _ _ (bracket_homog d ra rb hS)).sub
    ((iotaD_isGraded d ra rb).hom _ _ (hS.pushF (deg_rotOff d)))

include hr in
lemma g3_homog (hQ : Q.NoLoops) {F : CPA (QQ Q v) k} (hFh : IsHomog (d2 d ra rb) r F) (x : (QQ Q v).Arr) :
    IsHomog (d2 d ra rb) (d2 d ra rb x) (g3 hQ F x) := by
  refine isHomog_sum _ _ fun p _ => ?_
  split_ifs with h
  · subst h
    have := (fDec_homog (fun c => isOBA c = true) hFh (oBA hQ p)).neg
    convert this using 1
    show ra - d p.2.1 + (rb - d p.1.1) = r - (d p.1.1 + d p.2.1)
    rw [← hr]; abel
  · exact isHomog_zero _

end Graded2

section Main

variable {v : V} {r : G}

lemma QQ_noLoops {Q : Quiv V} (hQ : Q.NoLoops) (h2 : Q.NoTwoCycleAt v) : (QQ Q v).NoLoops :=
  preMutQuiv_noLoops (preMutQuiv_noLoops hQ h2) (preMutQuiv_noTwoCycleAt hQ h2)

/-- `P♯ = (Q̃̃, ι(S) + Σ [ba][a*b*])`. -/
noncomputable def Psharp (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    GQP V k G r where
  Q := QQ P.Q v
  d := d2 P.d ra rb
  S := (iotaD (Q := P.Q) (v := v)).hom P.S + ∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
    arr (Q := QQ P.Q v) (OBA P.noLoops b a) * arr (Q := QQ P.Q v) (ST b a)
  noLoops := QQ_noLoops P.noLoops h2
  isPot := (P.isPot.map _).add (isPot_sum _ _ fun b _ => isPot_sum _ _ fun a _ =>
    isPot_arr_mul_arr (Q := QQ P.Q v) _ _ rfl rfl)
  homog := ((iotaD_isGraded P.d ra rb).hom _ _ P.homog).add (isHomog_sum _ _ fun b _ => isHomog_sum _ _ fun a _ => by
    have := (isHomog_arr (Q := QQ P.Q v) (k := k) (d := d2 P.d ra rb) (OBA P.noLoops b a)).mul
      (isHomog_arr (Q := QQ P.Q v) (k := k) (d := d2 P.d ra rb) (ST b a))
    convert this using 1
    show r = P.d b.1 + P.d a.1 + (ra - P.d a.1 + (rb - P.d b.1))
    have e : P.d b.1 + P.d a.1 + (ra - P.d a.1 + (rb - P.d b.1)) = ra + rb := by abel
    rw [e, hr])

/-- **The double pre-mutation** (DWZ, proof of Thm 5.7, Steps 1–3; graded): `μ̃_v μ̃_v P ≅ P♯`. -/
theorem preMut_preMut_equiv (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r)
    (h2' : (P.preMut v h2 ra rb hr).Q.NoTwoCycleAt v) (hr' : rb + ra = r) :
    GRightEquiv ((P.preMut v h2 ra rb hr).preMut v h2' rb ra hr') (Psharp P h2 ra rb hr) := by
  have hQ := P.noLoops
  have hQQ := QQ_noLoops hQ h2
  have hF : (Gpot (v := v) P.S).IsPot := Gpot_isPot P.isPot
  have hFa := Gpot_avoids (v := v) P.S
  have hFh := Gpot_homog (v := v) P.d ra rb P.homog
  refine GRightEquiv.of_data (P := (P.preMut v h2 ra rb hr).preMut v h2' rb ra hr') (P' := Psharp P h2 ra rb hr)
    (SubstData.comp (phi3 hQ hF hQQ) (SubstData.comp phi2 phi1))
    (SubstData.comp phi1 (SubstData.comp phi2inv (phi3inv hQ hF hQQ)))
    (comp3_eq_id (negData_comp _) phi2_comp (phi3_comp hQ hF hQQ hFa))
    (comp3_eq_id (phi3inv_comp hQ hF hQQ hFa) phi2inv_comp (negData_comp _))
    (show (SubstData.comp (phi3 hQ hF hQQ) (SubstData.comp phi2 phi1)).IsGraded (d2 P.d ra rb) (d2 P.d ra rb) from
      (isGraded_addData _ _ _ (g3_homog P.d ra rb hr hQ hFh)).comp
        ((phi2_isGraded P.d ra rb).comp (isGraded_negData (fun x => isOB x = true))))
    ?_
  have eS : @Eq (CPA (QQ P.Q v) k) ((P.preMut v h2 ra rb hr).preMut v h2' rb ra hr').S
      ((oldEmb (Q := P.Q) (v := v)).hom (bracket v P.S) +
      ∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
        arr (Q := QQ P.Q v) (OBA hQ b a) * arr (Q := QQ P.Q v) (ST b a) +
      ∑ a : {a : P.Q.Arr // P.Q.hd a = v}, ∑ b : {b : P.Q.Arr // P.Q.tl b = v},
        arr (Q := QQ P.Q v) (ST b a) * (arr (Q := QQ P.Q v) (OB b) * arr (Q := QQ P.Q v) (OA a))) :=
    preMut_preMut_S hQ h2 P.isPot
  rw [eS, comp_hom, comp_hom, AlgHom.comp_apply, AlgHom.comp_apply]
  have s1 := ((cycEquiv_step1 hQ P.S).map phi2).map (phi3 hQ hF hQQ)
  have s2 := (cycEquiv_step2 hQ P.isPot).map (phi3 hQ hF hQQ)
  rw [phi3_X2 hQ hF hQQ hFa _ (avoids_iotaD _)] at s2
  refine s1.trans (s2.trans ?_)
  exact ((cycEquiv_pushF rotOff_mem_orbit P.isPot).map iotaD).add (CycEquiv.refl _)

end Main

section Csplit

variable {v : V} {r : G}

/-- The quiver of the trivial summand of `μ̃_v μ̃_v`: the arrows `[ba]` and `[a*b*]`. -/
def QC (Q : Quiv V) (v : V) : Quiv V where
  Arr := {x : (QQ Q v).Arr // isOBA x = true ∨ isST x = true}
  hd x := (QQ Q v).hd x.1
  tl x := (QQ Q v).tl x.1

lemma classify_QC {Q : Quiv V} (hQ : Q.NoLoops) (c : (QC Q v).Arr) :
    (∃ b a, c.1 = OBA hQ b a) ∨ (∃ b a, c.1 = ST b a) := by
  obtain ⟨x, hx⟩ := c
  rcases hx with hx | hx
  · obtain ⟨⟨b, a⟩, h⟩ := isOBA_range hQ x hx; exact Or.inl ⟨b, a, h.symm⟩
  · right
    rcases x with (_ | ⟨⟨y, x'⟩, hy, hx'⟩ | _ | _)
    case inr.inl =>
      obtain ⟨a, ha⟩ := (starA hQ).surjective ⟨y, hy⟩
      obtain ⟨b, hb⟩ := (starB hQ).surjective ⟨x', hx'⟩
      have ha' := congrArg Subtype.val ha
      have hb' := congrArg Subtype.val hb
      rw [starA_apply] at ha'
      rw [starB_apply] at hb'
      subst ha' hb'
      exact ⟨b, a, rfl⟩
    all_goals simp [isST] at hx

lemma iota_cases {Q : Quiv V} (hQ : Q.NoLoops) (c : Q.Arr) :
    (∃ h : Q.hd c ≠ v ∧ Q.tl c ≠ v, (iotaArr c : (QQ Q v).Arr) = Sum.inl ⟨Sum.inl ⟨c, h⟩, h⟩) ∨
    (∃ h : Q.hd c = v, (iotaArr c : (QQ Q v).Arr) = OA ⟨c, h⟩) ∨
    (∃ h : Q.tl c = v, (iotaArr c : (QQ Q v).Arr) = OB ⟨c, h⟩) := by
  by_cases h : Q.hd c ≠ v ∧ Q.tl c ≠ v
  · exact Or.inl ⟨h, iotaArr_old c h⟩
  · by_cases ha : Q.hd c = v
    · exact Or.inr (Or.inl ⟨ha, iotaArr_a ⟨c, ha⟩⟩)
    · have hb : Q.tl c = v := by push Not at h; exact h ha
      exact Or.inr (Or.inr ⟨hb, iotaArr_b hQ ⟨c, hb⟩⟩)

/-- A left inverse of `iotaArr`. -/
def iotaInv {Q : Quiv V} : (QQ Q v).Arr → Option Q.Arr
  | Sum.inl ⟨Sum.inl c, _⟩ => some c.1
  | Sum.inr (Sum.inr (Sum.inl ⟨Sum.inr (Sum.inr (Sum.inr b)), _⟩)) => some b.1
  | Sum.inr (Sum.inr (Sum.inr ⟨Sum.inr (Sum.inr (Sum.inl a)), _⟩)) => some a.1
  | _ => none

lemma iotaInv_iotaArr {Q : Quiv V} (hQ : Q.NoLoops) (c : Q.Arr) : iotaInv (iotaArr c : (QQ Q v).Arr) = some c := by
  rcases iota_cases hQ c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> rfl

lemma iotaArr_injective {Q : Quiv V} (hQ : Q.NoLoops) : Function.Injective (iotaArr (Q := Q) (v := v)) := by
  intro c c' h
  have := congrArg iotaInv h
  rw [iotaInv_iotaArr hQ, iotaInv_iotaArr hQ] at this
  exact Option.some_injective _ this

lemma iotaArr_not {Q : Quiv V} (hQ : Q.NoLoops) (c : Q.Arr) :
    isOBA (iotaArr c : (QQ Q v).Arr) = false ∧ isST (iotaArr c : (QQ Q v).Arr) = false := by
  rcases iota_cases hQ c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩

lemma d2_iotaArr {Q : Quiv V} (hQ : Q.NoLoops) (d : Q.Arr → G) (ra rb : G) (c : Q.Arr) :
    d2 d ra rb (iotaArr c : (QQ Q v).Arr) = d c := by
  rcases iota_cases hQ c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e]
  · rfl
  · show ra - (ra - d c) = d c; abel
  · show rb - (rb - d c) = d c; abel

/-- The trivial summand `C = (A e_v A ⊕ A* e_v A*, Σ [ba][a*b*])` of `μ̃_v μ̃_v P`. -/
noncomputable def CGQP (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) : GQP V k G r where
  Q := QC P.Q v
  d x := d2 P.d ra rb x.1
  S := ∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
    arr (Q := QC P.Q v) ⟨OBA P.noLoops b a, Or.inl rfl⟩ * arr (Q := QC P.Q v) ⟨ST b a, Or.inr rfl⟩
  noLoops x := QQ_noLoops P.noLoops h2 x.1
  isPot := isPot_sum _ _ fun b _ => isPot_sum _ _ fun a _ => isPot_arr_mul_arr (Q := QC P.Q v) _ _ rfl rfl
  homog := isHomog_sum _ _ fun b _ => isHomog_sum _ _ fun a _ => by
    have := (isHomog_arr (Q := QC P.Q v) (k := k) (d := fun x => d2 P.d ra rb x.1) ⟨OBA P.noLoops b a, Or.inl rfl⟩).mul
      (isHomog_arr (Q := QC P.Q v) (k := k) (d := fun x => d2 P.d ra rb x.1) ⟨ST b a, Or.inr rfl⟩)
    convert this using 1
    show r = P.d b.1 + P.d a.1 + (ra - P.d a.1 + (rb - P.d b.1))
    have e : P.d b.1 + P.d a.1 + (ra - P.d a.1 + (rb - P.d b.1)) = ra + rb := by abel
    rw [e, hr]

lemma CGQP_isTrivial (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    (CGQP (k := k) P h2 ra rb hr).IsTrivial := by
  set hQ := P.noLoops
  let o1 : {b : P.Q.Arr // P.Q.tl b = v} → {a : P.Q.Arr // P.Q.hd a = v} → (QC P.Q v).Arr :=
    fun b a => ⟨OBA hQ b a, Or.inl rfl⟩
  let o2 : {b : P.Q.Arr // P.Q.tl b = v} → {a : P.Q.Arr // P.Q.hd a = v} → (QC P.Q v).Arr :=
    fun b a => ⟨ST b a, Or.inr rfl⟩
  have hne : ∀ b a b' a', o1 b a ≠ o2 b' a' := fun b a b' a' h => by
    have := congrArg (fun x : (QC P.Q v).Arr => isST x.1) h
    simp [o1, o2, OBA, ST, isST] at this
  have hi1 : ∀ b a b' a', o1 b a = o1 b' a' → b = b' ∧ a = a' := fun b a b' a' h => by
    have h' : oBA hQ (b, a) = oBA hQ (b', a') := congrArg Subtype.val h
    have := oBA_injective hQ h'
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have hi2 : ∀ b a b' a', o2 b a = o2 b' a' → b = b' ∧ a = a' := fun b a b' a' h =>
    ST_inj (congrArg Subtype.val h)
  have hcd : ∀ (c : (QC P.Q v).Arr) b a, cder c (arr (o1 b a) * arr (o2 b a) : CPA (QC P.Q v) k) =
      (if c = o1 b a then arr (o2 b a) else 0) + (if c = o2 b a then arr (o1 b a) else 0) :=
    fun c b a => cder_arr_mul_arr _ _ (hne b a b a) rfl rfl c
  have hS : (CGQP (k := k) P h2 ra rb hr).S = ∑ b, ∑ a, arr (o1 b a) * arr (o2 b a) := rfl
  have hsum : ∀ (c : (QC P.Q v).Arr) {ι : Type} (s : Finset ι) (f : ι → CPA (QC P.Q v) k),
      cder c (∑ i ∈ s, f i) = ∑ i ∈ s, cder c (f i) := fun c _ s f => map_sum (cderLin (k := k) c) f s
  have c1 : ∀ b a, cder (o1 b a) (CGQP (k := k) P h2 ra rb hr).S = arr (o2 b a) := by
    intro b a
    show cder (o1 b a) (∑ b, ∑ a, arr (o1 b a) * arr (o2 b a) : CPA (QC P.Q v) k) = _
    rw [hsum, Finset.sum_eq_single b]
    · rw [hsum, Finset.sum_eq_single a]
      · rw [hcd, if_pos rfl, if_neg (hne b a b a), add_zero]
      · intro a' _ ha'
        rw [hcd, if_neg (fun h => ha' (hi1 _ _ _ _ h).2.symm), if_neg (hne _ _ _ _), add_zero]
      · simp
    · intro b' _ hb'
      rw [hsum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [hcd, if_neg (fun h => hb' (hi1 _ _ _ _ h).1.symm), if_neg (hne _ _ _ _), add_zero]
    · simp
  have c2 : ∀ b a, cder (o2 b a) (CGQP (k := k) P h2 ra rb hr).S = arr (o1 b a) := by
    intro b a
    show cder (o2 b a) (∑ b, ∑ a, arr (o1 b a) * arr (o2 b a) : CPA (QC P.Q v) k) = _
    rw [hsum, Finset.sum_eq_single b]
    · rw [hsum, Finset.sum_eq_single a]
      · rw [hcd, if_neg (fun h => hne b a b a h.symm), if_pos rfl, zero_add]
      · intro a' _ ha'
        rw [hcd, if_neg (fun h => hne _ _ _ _ h.symm), if_neg (fun h => ha' (hi2 _ _ _ _ h).2.symm), add_zero]
      · simp
    · intro b' _ hb'
      rw [hsum]
      refine Finset.sum_eq_zero fun a' _ => ?_
      rw [hcd, if_neg (fun h => hne _ _ _ _ h.symm), if_neg (fun h => hb' (hi2 _ _ _ _ h).1.symm), add_zero]
    · simp
  have hcl : ∀ c : (QC P.Q v).Arr, (∃ b a, c = o1 b a) ∨ (∃ b a, c = o2 b a) := fun c => by
    rcases classify_QC hQ c with ⟨b, a, h⟩ | ⟨b, a, h⟩
    · exact Or.inl ⟨b, a, Subtype.ext h⟩
    · exact Or.inr ⟨b, a, Subtype.ext h⟩
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · have hl : ∀ {ι : Type} (s : Finset ι) (f : ι → CPA (QC P.Q v) k),
        lenComp 2 (∑ i ∈ s, f i) = ∑ i ∈ s, lenComp 2 (f i) := fun s f => map_sum (lenCompLin 2) f s
    show lenComp 2 (∑ b, ∑ a, arr (o1 b a) * arr (o2 b a) : CPA (QC P.Q v) k) = ∑ b, ∑ a, arr (o1 b a) * arr (o2 b a)
    rw [hl]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hl]
    exact Finset.sum_congr rfl fun a _ => lenComp_arr_mul_arr _ _ rfl
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rcases hcl c with ⟨b, a, rfl⟩ | ⟨b, a, rfl⟩
    · have hm : arr (o2 b a) ∈ Submodule.span k (Set.range (arr : (QC P.Q v).Arr → CPA (QC P.Q v) k)) :=
        Submodule.subset_span ⟨o2 b a, rfl⟩
      rw [← c1 b a] at hm; exact hm
    · have hm : arr (o1 b a) ∈ Submodule.span k (Set.range (arr : (QC P.Q v).Arr → CPA (QC P.Q v) k)) :=
        Submodule.subset_span ⟨o1 b a, rfl⟩
      rw [← c2 b a] at hm; exact hm
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    rcases hcl c with ⟨b, a, rfl⟩ | ⟨b, a, rfl⟩
    · exact (c2 b a) ▸ Submodule.subset_span ⟨o2 b a, rfl⟩
    · exact (c1 b a) ▸ Submodule.subset_span ⟨o1 b a, rfl⟩

end Csplit

section Relabel

variable {v : V} {r : G}

/-- The relabelling `Q ⊕ C ≃ μ̃_v μ̃_v Q`. -/
noncomputable def eC {Q : Quiv V} (hQ : Q.NoLoops) : (Q.sum (QC Q v)).Arr ≃ (QQ Q v).Arr :=
  Equiv.ofBijective (Sum.elim iotaArr Subtype.val) ⟨by
    rintro (c | y) (c' | y') h
    · exact congrArg Sum.inl (iotaArr_injective hQ h)
    · exfalso; have := iotaArr_not (v := v) hQ c
      rcases y'.2 with h' | h' <;> simp_all
    · exfalso; have := iotaArr_not (v := v) hQ c'
      rcases y.2 with h' | h' <;> simp_all
    · exact congrArg Sum.inr (Subtype.ext h), by
    intro x
    by_cases hx : isOBA x = true ∨ isST x = true
    · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    · rcases x with (⟨(c | z | a | b), h⟩ | y | ⟨x', hx'⟩ | ⟨y', hy'⟩)
      · exact ⟨Sum.inl c.1, iotaArr_old c.1 c.2⟩
      · exact absurd (Or.inl rfl) hx
      · exact absurd rfl h.2
      · exact absurd rfl h.1
      · exact absurd (Or.inr rfl) hx
      · obtain ⟨b, hb⟩ := (starB hQ).surjective ⟨x', hx'⟩
        refine ⟨Sum.inl b.1, ?_⟩
        show iotaArr b.1 = _
        rw [iotaArr_b hQ b]
        show Sum.inr (Sum.inr (Sum.inl (starB hQ b))) = _
        rw [hb]
      · obtain ⟨a, ha⟩ := (starA hQ).surjective ⟨y', hy'⟩
        refine ⟨Sum.inl a.1, ?_⟩
        show iotaArr a.1 = _
        rw [iotaArr_a a]
        show Sum.inr (Sum.inr (Sum.inr (starA hQ a))) = _
        rw [ha]⟩

lemma eC_inl {Q : Quiv V} (hQ : Q.NoLoops) (c : Q.Arr) : eC (v := v) hQ (Sum.inl c) = iotaArr c := rfl
lemma eC_inr {Q : Quiv V} (hQ : Q.NoLoops) (y : (QC Q v).Arr) : eC hQ (Sum.inr y) = y.1 := rfl

lemma eC_hd {Q : Quiv V} (hQ : Q.NoLoops) (x : (Q.sum (QC Q v)).Arr) : (QQ Q v).hd (eC hQ x) = (Q.sum (QC Q v)).hd x := by
  rcases x with c | y
  · exact iotaArr_hd c
  · rfl

lemma eC_tl {Q : Quiv V} (hQ : Q.NoLoops) (x : (Q.sum (QC Q v)).Arr) : (QQ Q v).tl (eC hQ x) = (Q.sum (QC Q v)).tl x := by
  rcases x with c | y
  · exact iotaArr_tl c
  · rfl

/-- The relabelling substitution. -/
noncomputable def eCD {Q : Quiv V} (hQ : Q.NoLoops) : SubstData (Q.sum (QC Q v)) (QQ Q v) k :=
  embData (eC hQ) (eC_hd hQ) (eC_tl hQ)

lemma eCD_inl {Q : Quiv V} (hQ : Q.NoLoops) (f : CPA Q k) :
    (eCD (v := v) hQ).hom ((inlData Q (QC Q v)).hom f) = (iotaD (Q := Q) (v := v)).hom f := by
  have e1 : SubstData.comp (eCD (k := k) (v := v) hQ) (inlData Q (QC Q v)) = iotaD (Q := Q) (v := v) := by
    ext c : 2
    show (eCD (k := k) (v := v) hQ).hom (arr (Sum.inl c)) = arr (iotaArr c)
    rw [hom_arr]; rfl
  rw [← AlgHom.comp_apply, ← comp_hom, e1]

/-- `P ⊕ C ≅ P♯` (relabelling). -/
theorem sum_C_equiv_Psharp (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    GRightEquiv (P.sum (CGQP P h2 ra rb hr)) (Psharp P h2 ra rb hr) := by
  refine GRightEquiv.of_relabel (P := P.sum (CGQP P h2 ra rb hr)) (P' := Psharp P h2 ra rb hr) (eC P.noLoops)
    (eC_hd P.noLoops) (eC_tl P.noLoops) ?_ ?_
  · rintro (c | y)
    · exact d2_iotaArr P.noLoops P.d ra rb c
    · rfl
  · show CycEquiv ((eCD (k := k) (v := v) P.noLoops).hom ((inlData P.Q (QC P.Q v)).hom P.S +
      (inrData P.Q (QC P.Q v)).hom (∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
        arr (Q := QC P.Q v) ⟨OBA P.noLoops b a, Or.inl rfl⟩ * arr (Q := QC P.Q v) ⟨ST b a, Or.inr rfl⟩)))
      ((iotaD (Q := P.Q) (v := v)).hom P.S + ∑ b : {b : P.Q.Arr // P.Q.tl b = v},
        ∑ a : {a : P.Q.Arr // P.Q.hd a = v}, arr (Q := QQ P.Q v) (OBA P.noLoops b a) * arr (Q := QQ P.Q v) (ST b a))
    have e3 : (eCD (k := k) (v := v) P.noLoops).hom ((inrData P.Q (QC P.Q v)).hom
        (∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
          arr (Q := QC P.Q v) ⟨OBA P.noLoops b a, Or.inl rfl⟩ * arr (Q := QC P.Q v) ⟨ST b a, Or.inr rfl⟩)) =
        ∑ b : {b : P.Q.Arr // P.Q.tl b = v}, ∑ a : {a : P.Q.Arr // P.Q.hd a = v},
          arr (Q := QQ P.Q v) (OBA P.noLoops b a) * arr (Q := QQ P.Q v) (ST b a) := by
      rw [← AlgHom.comp_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, AlgHom.comp_apply, AlgHom.comp_apply, hom_arr, hom_arr]
      show (eCD (k := k) (v := v) P.noLoops).hom (arr (Sum.inr _)) * (eCD (k := k) (v := v) P.noLoops).hom
        (arr (Sum.inr _)) = _
      rw [hom_arr, hom_arr]; rfl
    erw [map_add, eCD_inl, e3]
    exact CycEquiv.refl _

/-- **The double pre-mutation splits** (DWZ, proof of Thm 5.7): `μ̃_v μ̃_v P ≅ P ⊕ C` with `C` trivial. -/
theorem preMut_preMut_split (P : GQP V k G r) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r)
    (h2' : (P.preMut v h2 ra rb hr).Q.NoTwoCycleAt v) (hr' : rb + ra = r) :
    ∃ C : GQP V k G r, C.IsTrivial ∧ GRightEquiv ((P.preMut v h2 ra rb hr).preMut v h2' rb ra hr') (P.sum C) :=
  ⟨CGQP P h2 ra rb hr, CGQP_isTrivial P h2 ra rb hr,
    (preMut_preMut_equiv P h2 ra rb hr h2' hr').trans (sum_C_equiv_Psharp P h2 ra rb hr).symm⟩

end Relabel

end QuiverMutation.QP
