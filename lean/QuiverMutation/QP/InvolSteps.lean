import QuiverMutation.QP.InvolMain

/-!
# Mutation is an involution (DWZ I, Thm 5.7) — Steps 1–3 of DWZ's proof

On `μ̃_v μ̃_v Q`: Step 1 negates the arrows `(b*)*`; Step 2 sends `[ba] ↦ [ba] + (b*)*(a*)*`; Step 3 sends
`[a*b*] ↦ [a*b*] - f(a,b)`. The result is `ι(S) + Σ [ba][a*b*]`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section Step1

variable {Q : Quiv V} {v : V}

/-- Step 1: negate the arrows `(b*)*`. -/
noncomputable def phi1 : SubstData (QQ Q v) (QQ Q v) k := negData (fun x => isOB x = true)

lemma phi1_arr (x : (QQ Q v).Arr) : (phi1 (k := k)).hom (arr x) = if isOB x = true then -arr x else arr x := by
  rw [hom_arr]; rfl

lemma phi1_oldEmb : SubstData.comp (phi1 (k := k) (Q := Q) (v := v)) oldEmb = oldEmb := by
  ext x : 2
  show (phi1 (k := k)).hom (oldEmb.x x) = oldEmb.x x
  by_cases h : (preMutQuiv Q v).hd x ≠ v ∧ (preMutQuiv Q v).tl x ≠ v
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x x = arr (Sum.inl ⟨x, h⟩) := dif_pos h
    rw [e, phi1_arr]; rfl
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x x = 0 := dif_neg h
    rw [e, map_zero]

variable (hQ : Q.NoLoops)

lemma cycEquiv_step1 (S : CPA Q k) :
    CycEquiv ((phi1 (k := k)).hom ((oldEmb (Q := Q) (v := v)).hom (bracket v S) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) +
      ∑ a : {a : Q.Arr // Q.hd a = v}, ∑ b : {b : Q.Arr // Q.tl b = v},
        arr (Q := QQ Q v) (ST b a) * (arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a))))
      ((oldEmb (Q := Q) (v := v)).hom (bracket v S) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        (arr (Q := QQ Q v) (OBA hQ b a) - arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) *
          arr (Q := QQ Q v) (ST b a)) := by
  rw [map_add, map_add, ← AlgHom.comp_apply, ← comp_hom, phi1_oldEmb]
  simp only [map_sum, map_mul, phi1_arr]
  simp only [show ∀ b a, isOB (OBA (v := v) hQ b a) = true ↔ False from fun _ _ => by simp [isOB, OBA],
    show ∀ b a, isOB (ST (Q := Q) (v := v) b a) = true ↔ False from fun _ _ => by simp [isOB, ST],
    show ∀ b, isOB (OB (Q := Q) (v := v) b) = true ↔ True from fun _ => by simp [isOB, OB],
    show ∀ a, isOB (OA (Q := Q) (v := v) a) = true ↔ False from fun _ => by simp [isOB, OA], if_true, if_false]
  have key : CycEquiv (∑ a : {a : Q.Arr // Q.hd a = v}, ∑ b : {b : Q.Arr // Q.tl b = v},
      arr (Q := QQ Q v) (k := k) (ST b a) * (-arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)))
      (∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        -(arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) * arr (Q := QQ Q v) (ST b a)) := by
    rw [Finset.sum_comm]
    refine CycEquiv.sum' _ fun b _ => CycEquiv.sum' _ fun a _ => ?_
    have hc1 : IsCorner (Q.tl a.1) (Q.hd b.1) (arr (Q := QQ Q v) (k := k) (ST b a)) := isCorner_arr _
    have hc2 : IsCorner (Q.hd b.1) (Q.tl a.1)
        (-(arr (Q := QQ Q v) (k := k) (OB b) * arr (Q := QQ Q v) (OA a))) := by
      have := (isCorner_arr (Q := QQ Q v) (k := k) (OB b)).mul (isCorner_arr (Q := QQ Q v) (k := k) (OA a))
      intro p hp; exact this p (by simpa using hp)
    have := cycEquiv_mul_comm hc1 hc2 (arr_mem_M_one _)
    simp only [neg_mul, mul_neg] at this ⊢; exact this
  have eq : ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
      (arr (Q := QQ Q v) (k := k) (OBA hQ b a) - arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) *
        arr (Q := QQ Q v) (ST b a) =
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        arr (Q := QQ Q v) (k := k) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        -(arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) * arr (Q := QQ Q v) (ST b a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_mul, sub_eq_add_neg, neg_mul]
  rw [eq, ← add_assoc]
  exact (CycEquiv.refl _).add key

end Step1

section Step2

variable {Q : Quiv V} {v : V}

/-- `g₂ : [ba] ↦ (b*)*(a*)*`. -/
noncomputable def g2 : (QQ Q v).Arr → CPA (QQ Q v) k
  | Sum.inl ⟨Sum.inr (Sum.inl z), _⟩ => arr (OB ⟨z.1.1, z.2.1⟩) * arr (OA ⟨z.1.2, z.2.2⟩)
  | _ => 0

lemma g2_spec (x : (QQ Q v).Arr) : (g2 (k := k) x ∈ (M 1 : Submodule k (CPA (QQ Q v) k))) ∧
    (ev ((QQ Q v).hd x) * g2 (k := k) x = g2 x ∧ g2 (k := k) x * ev ((QQ Q v).tl x) = g2 x) ∧
    (isOBA x = false → g2 (k := k) x = 0) ∧ Avoids (fun c => isOBA c = true) (g2 (k := k) x) ∧
    Avoids (fun c => isST c = true) (g2 (k := k) x) := by
  rcases x with (⟨(c | z | a | b), h⟩ | y | x | y)
  case inl.inr.inl =>
    refine ⟨mul_mem_M_right _ (arr_mem_M_one _), ⟨?_, ?_⟩, fun h' => absurd h' (by simp [isOBA]),
      avoids_arr_mul_arr (by simp [isOBA, OB]) (by simp [isOBA, OA]),
      avoids_arr_mul_arr (by simp [isST, OB]) (by simp [isST, OA])⟩
    · show ev (Q.hd z.1.1) * (arr (OB ⟨z.1.1, z.2.1⟩) * arr (OA ⟨z.1.2, z.2.2⟩)) = _
      rw [← mul_assoc, show (ev (Q.hd z.1.1) : CPA (QQ Q v) k) * arr (OB ⟨z.1.1, z.2.1⟩) =
        arr (OB ⟨z.1.1, z.2.1⟩) from ev_mul_arr (Q := QQ Q v) (k := k) (OB ⟨z.1.1, z.2.1⟩)]
      rfl
    · show arr (OB ⟨z.1.1, z.2.1⟩) * arr (OA ⟨z.1.2, z.2.2⟩) * ev (Q.tl z.1.2) = _
      rw [mul_assoc, show arr (OA ⟨z.1.2, z.2.2⟩) * (ev (Q.tl z.1.2) : CPA (QQ Q v) k) =
        arr (OA ⟨z.1.2, z.2.2⟩) from arr_mul_ev (Q := QQ Q v) (k := k) (OA ⟨z.1.2, z.2.2⟩)]
      rfl
  all_goals exact ⟨Submodule.zero_mem _, ⟨mul_zero _, zero_mul _⟩, fun _ => rfl, fun p hp => absurd rfl hp,
    fun p hp => absurd rfl hp⟩

/-- Step 2: `[ba] ↦ [ba] + (b*)*(a*)*`. -/
noncomputable def phi2 : SubstData (QQ Q v) (QQ Q v) k :=
  addData g2 (fun x => (g2_spec x).1) (fun x => (g2_spec x).2.1)

/-- The inverse of step 2. -/
noncomputable def phi2inv : SubstData (QQ Q v) (QQ Q v) k :=
  addData (fun x => -g2 x) (fun x => Submodule.neg_mem _ (g2_spec x).1)
    (fun x => ⟨by rw [mul_neg, (g2_spec x).2.1.1], by rw [neg_mul, (g2_spec x).2.1.2]⟩)

lemma phi2_comp : SubstData.comp (phi2 (k := k) (Q := Q) (v := v)) phi2inv = SubstData.id _ k :=
  addData_comp_neg (fun c => isOBA c = true) g2 _ _ (fun c hc => (g2_spec c).2.2.1 (by simpa using hc))
    (fun c => (g2_spec c).2.2.2.1)

lemma phi2inv_comp : SubstData.comp (phi2inv (k := k) (Q := Q) (v := v)) phi2 = SubstData.id _ k := by
  have := addData_comp_neg (k := k) (fun c => isOBA c = true) (fun x => -g2 (Q := Q) (v := v) x)
    (fun x => Submodule.neg_mem _ (g2_spec x).1)
    (fun x => ⟨by rw [mul_neg, (g2_spec x).2.1.1], by rw [neg_mul, (g2_spec x).2.1.2]⟩)
    (fun c hc => by show -g2 c = 0; rw [(g2_spec c).2.2.1 (by simpa using hc), neg_zero])
    (fun c => (g2_spec c).2.2.2.1.neg)
  convert this using 2
  ext x : 2
  show arr x + g2 x = arr x + - -g2 x
  rw [neg_neg]

lemma phi2_arr (x : (QQ Q v).Arr) : (phi2 (k := k)).hom (arr x) = arr x + g2 x := by rw [hom_arr]; rfl

/-- The killing of the `[ba]`. -/
noncomputable abbrev Kba : SubstData (QQ Q v) (QQ Q v) k := killData (fun x => isOBA x = true)

lemma Kba_arr (x : (QQ Q v).Arr) : (Kba (k := k)).hom (arr x) = if isOBA x = true then 0 else arr x := by
  rw [hom_arr]; rfl

variable (hQ : Q.NoLoops)

include hQ in
/-- `K ∘ φ₂ ∘ oldEmb = ι ∘ expD`. -/
lemma comp_K_R : SubstData.comp (Kba (k := k) (Q := Q) (v := v)) (SubstData.comp phi2 oldEmb) =
    SubstData.comp iotaD (expD k Q v) := by
  ext x : 2
  show (Kba (k := k)).hom ((phi2 (k := k)).hom (oldEmb.x x)) = (iotaD (k := k)).hom (expX x)
  rcases x with (c | z | a | b)
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x (Sum.inl c) = arr (Sum.inl ⟨Sum.inl c, c.2⟩) := dif_pos c.2
    rw [e, phi2_arr]
    show (Kba (k := k)).hom (arr _ + 0) = (iotaD (k := k)).hom (arr c.1)
    rw [add_zero, Kba_arr, hom_arr]
    show _ = arr (iotaArr c.1)
    rw [iotaArr_old c.1 c.2]; rfl
  · have h1 : (preMutQuiv Q v).hd (Sum.inr (Sum.inl z)) ≠ v ∧ (preMutQuiv Q v).tl (Sum.inr (Sum.inl z)) ≠ v :=
      ⟨fun h => hQ z.1.1 (h.trans z.2.1.symm), fun h => hQ z.1.2 (z.2.2.trans h.symm)⟩
    have e : (oldEmb (k := k) (Q := Q) (v := v)).x (Sum.inr (Sum.inl z)) =
        arr (Sum.inl ⟨Sum.inr (Sum.inl z), h1⟩) := dif_pos h1
    rw [e, phi2_arr]
    show (Kba (k := k)).hom (arr _ + arr (OB ⟨z.1.1, z.2.1⟩) * arr (OA ⟨z.1.2, z.2.2⟩)) =
      (iotaD (k := k)).hom (arr z.1.1 * arr z.1.2)
    rw [map_add, map_mul, Kba_arr, Kba_arr, Kba_arr, map_mul, hom_arr, hom_arr]
    show (if isOBA (Sum.inl ⟨Sum.inr (Sum.inl z), h1⟩ : (QQ Q v).Arr) = true then 0 else _) +
      (if isOBA (OB (Q := Q) (v := v) ⟨z.1.1, z.2.1⟩) = true then 0 else _) *
      (if isOBA (OA (Q := Q) (v := v) ⟨z.1.2, z.2.2⟩) = true then 0 else _) = arr (iotaArr z.1.1) * arr (iotaArr z.1.2)
    rw [iotaArr_b hQ ⟨z.1.1, z.2.1⟩, iotaArr_a ⟨z.1.2, z.2.2⟩]
    simp [isOBA, OB, OA]
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x (Sum.inr (Sum.inr (Sum.inl a))) = 0 :=
      dif_neg (fun h => h.2 rfl)
    rw [e, map_zero, map_zero]
    show (0 : CPA (QQ Q v) k) = (iotaD (k := k)).hom 0
    rw [map_zero]
  · have e : (oldEmb (k := k) (Q := Q) (v := v)).x (Sum.inr (Sum.inr (Sum.inr b))) = 0 :=
      dif_neg (fun h => h.1 rfl)
    rw [e, map_zero, map_zero]
    show (0 : CPA (QQ Q v) k) = (iotaD (k := k)).hom 0
    rw [map_zero]

end Step2

section Step23

variable {Q : Quiv V} {v : V} (hQ : Q.NoLoops)

/-- `G = φ₂([S]) - ι(S₀)`, supported on paths through some `[ba]`. -/
noncomputable def Gpot (S : CPA Q k) : CPA (QQ Q v) k :=
  (SubstData.comp phi2 oldEmb).hom (bracket v S) - (iotaD (Q := Q) (v := v)).hom (pushF (rotOff v) S)

include hQ in
lemma Gpot_eq {S : CPA Q k} (hS : S.IsPot) :
    Gpot S = (SubstData.comp phi2 oldEmb).hom (bracket v S) -
      (Kba (k := k)).hom ((SubstData.comp phi2 oldEmb).hom (bracket v S)) := by
  have key := congrArg (fun y : SubstData (preMutQuiv Q v) (QQ Q v) k => y.hom (bracket v S)) (comp_K_R hQ)
  simp only [comp_hom, AlgHom.comp_apply] at key
  rw [Gpot, comp_hom, AlgHom.comp_apply, key, bracket_eq_brk, expD_brk hQ (isNice_pushF_rotOff hQ hS)]

include hQ in
lemma Gpot_support {S : CPA Q k} (hS : S.IsPot) {p : Path (QQ Q v)} (hp : (Gpot S).coeff p ≠ 0) :
    ∃ c ∈ p.w, isOBA c = true := by
  rw [Gpot_eq hQ hS] at hp
  exact sub_killData_support _ _ hp

lemma Gpot_isPot {S : CPA Q k} (hS : S.IsPot) : (Gpot (v := v) S).IsPot :=
  ((bracket_isPot hS).map _).sub ((hS.pushF rotOff_mem_orbit).map _)

lemma Gpot_avoids (S : CPA Q k) : Avoids (fun c => isST c = true) (Gpot (v := v) S) := by
  refine (avoids_hom _ (fun c => ?_) _).sub (avoids_hom _ (fun c => ?_) _)
  · show Avoids _ ((phi2 (k := k)).hom ((oldEmb (Q := Q) (v := v)).x c))
    show Avoids _ ((phi2 (k := k)).hom (if h : _ then arr (Sum.inl ⟨c, h⟩) else 0))
    split_ifs with h
    · rw [phi2_arr]
      refine Avoids.add ?_ (g2_spec _).2.2.2.2
      intro p hp x hx
      rw [arr, coeff_single] at hp
      split_ifs at hp with he
      · subst he; simp only [Path.ofArr, List.mem_singleton] at hx; subst hx; simp [isST]
      · exact absurd rfl hp
    · rw [map_zero]; intro p hp; exact absurd rfl hp
  · show Avoids _ (arr (iotaArr c))
    intro p hp x hx
    rw [arr, coeff_single] at hp
    split_ifs at hp with he
    · subst he; simp only [Path.ofArr, List.mem_singleton] at hx; subst hx
      unfold iotaArr; split_ifs <;> simp [isST, OA, OB]
    · exact absurd rfl hp

include hQ in
lemma phi2_X1 (S : CPA Q k) :
    (phi2 (k := k)).hom ((oldEmb (Q := Q) (v := v)).hom (bracket v S) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        (arr (Q := QQ Q v) (OBA hQ b a) - arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) *
          arr (Q := QQ Q v) (ST b a)) =
    (iotaD (Q := Q) (v := v)).hom (pushF (rotOff v) S) + Gpot S +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) := by
  rw [map_add, ← AlgHom.comp_apply (phi2 (k := k)).hom, ← comp_hom, Gpot, add_sub_cancel]
  congr 1
  simp only [map_sum, map_mul, map_sub, phi2_arr]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [(g2_spec (OB b)).2.2.1 rfl, (g2_spec (OA a)).2.2.1 rfl, (g2_spec (ST b a)).2.2.1 rfl]
  show (arr (OBA hQ b a) + (arr (OB b) * arr (OA a)) - (arr (OB b) + 0) * (arr (OA a) + 0)) * (arr (ST b a) + 0) = _
  simp only [add_zero, add_sub_cancel_right]

/-- The arrows `[ba]` as a family indexed by `B × A`. -/
def oBA (p : {b : Q.Arr // Q.tl b = v} × {a : Q.Arr // Q.hd a = v}) : (QQ Q v).Arr := OBA hQ p.1 p.2

lemma oBA_injective : Function.Injective (oBA (v := v) hQ) := by
  rintro ⟨b, a⟩ ⟨b', a'⟩ h
  have h1 := congrArg Subtype.val (Sum.inl_injective h)
  have h4 := congrArg Subtype.val (Sum.inl_injective (Sum.inr_injective h1))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h4)) (Subtype.ext (congrArg Prod.snd h4))

lemma isOBA_range (x : (QQ Q v).Arr) (hx : isOBA x = true) : x ∈ Set.range (oBA hQ) := by
  rcases x with (⟨(c | z | a | b), h⟩ | y | x | y)
  case inl.inr.inl => exact ⟨(⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩), rfl⟩
  all_goals simp [isOBA] at hx

include hQ in
/-- **Step 2**: `φ₂(X₁) ~ ι(S₀) + Σ [ba] f(a,b) + Σ [ba][a*b*]`. -/
lemma cycEquiv_step2 {S : CPA Q k} (hS : S.IsPot) :
    CycEquiv ((phi2 (k := k)).hom ((oldEmb (Q := Q) (v := v)).hom (bracket v S) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        (arr (Q := QQ Q v) (OBA hQ b a) - arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) *
          arr (Q := QQ Q v) (ST b a)))
      ((iotaD (Q := Q) (v := v)).hom (pushF (rotOff v) S) +
        ∑ p, arr (oBA hQ p) * fDec (fun c => isOBA c = true) (Gpot S) (oBA hQ p) +
        ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
          arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a)) := by
  rw [phi2_X1 hQ]
  refine ((CycEquiv.refl _).add ?_).add (CycEquiv.refl _)
  exact decomp_first _ (oBA hQ) (oBA_injective hQ) (isOBA_range hQ) (Gpot_isPot hS) (fun p hp => Gpot_support hQ hS hp)

end Step23

section Step3

variable {Q : Quiv V} {v : V} (hQ : Q.NoLoops)

lemma ST_inj {b b' : {b : Q.Arr // Q.tl b = v}} {a a' : {a : Q.Arr // Q.hd a = v}}
    (h : (ST b a : (QQ Q v).Arr) = ST b' a') : b = b' ∧ a = a' := by
  have h1 := congrArg Subtype.val (Sum.inl_injective (Sum.inr_injective h))
  have ha := Sum.inl_injective (Sum.inr_injective (Sum.inr_injective (congrArg Prod.fst h1)))
  have hb := Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (congrArg Prod.snd h1)))
  exact ⟨hb, ha⟩

lemma avoids_arr {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {x : Q₀.Arr} (hx : ¬ A x) : Avoids A (arr x : CPA Q₀ k) := by
  intro p hp c hc
  rw [arr, coeff_single] at hp
  split_ifs at hp with he
  · subst he; simp only [Path.ofArr, List.mem_singleton] at hc; subst hc; exact hx
  · exact absurd rfl hp

lemma avoids_iotaD (g : CPA Q k) : Avoids (fun c => isST c = true) ((iotaD (Q := Q) (v := v)).hom g) := by
  refine avoids_hom _ (fun c => avoids_arr ?_) _
  show ¬ isST (iotaArr c) = true
  unfold iotaArr; split_ifs <;> simp [isST, OA, OB]

/-- `g₃ : [a*b*] ↦ -f(a,b)`. -/
noncomputable def g3 (F : CPA (QQ Q v) k) (x : (QQ Q v).Arr) : CPA (QQ Q v) k :=
  ∑ p : {b : Q.Arr // Q.tl b = v} × {a : Q.Arr // Q.hd a = v},
    if x = ST p.1 p.2 then -fDec (fun c => isOBA c = true) F (oBA hQ p) else 0

lemma g3_ST (F : CPA (QQ Q v) k) (b : {b : Q.Arr // Q.tl b = v}) (a : {a : Q.Arr // Q.hd a = v}) :
    g3 hQ F (ST b a) = -fDec (fun c => isOBA c = true) F (oBA hQ (b, a)) := by
  unfold g3
  rw [Finset.sum_eq_single (b, a)]
  · rw [if_pos rfl]
  · intro p _ hp
    rw [if_neg]
    intro h
    obtain ⟨h1, h2⟩ := ST_inj h
    exact hp (Prod.ext h1.symm h2.symm)
  · simp

lemma g3_not_ST (F : CPA (QQ Q v) k) (x : (QQ Q v).Arr) (hx : ¬ isST x = true) : g3 hQ F x = 0 :=
  Finset.sum_eq_zero fun p _ => if_neg (by rintro rfl; simp [isST, ST] at hx)

variable {F : CPA (QQ Q v) k} (hF : F.IsPot) (hQQ : (QQ Q v).NoLoops)

include hF hQQ in
lemma g3_mem (x : (QQ Q v).Arr) : g3 hQ F x ∈ (M 1 : Submodule k (CPA (QQ Q v) k)) :=
  Submodule.sum_mem _ fun p _ => by
    split_ifs
    · exact Submodule.neg_mem _ (fDec_mem (fun c => isOBA c = true) hQQ hF _)
    · exact Submodule.zero_mem _

include hF in
lemma g3_corner (x : (QQ Q v).Arr) :
    ev ((QQ Q v).hd x) * g3 hQ F x = g3 hQ F x ∧ g3 hQ F x * ev ((QQ Q v).tl x) = g3 hQ F x := by
  constructor
  · rw [g3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · subst h; rw [mul_neg]; congr 1; exact (fDec_corner (fun c => isOBA c = true) hF (oBA hQ p)).1
    · rw [mul_zero]
  · rw [g3, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · subst h; rw [neg_mul]; congr 1; exact (fDec_corner (fun c => isOBA c = true) hF (oBA hQ p)).2
    · rw [zero_mul]

lemma g3_avoids (hFa : Avoids (fun c => isST c = true) F) (x : (QQ Q v).Arr) :
    Avoids (fun c => isST c = true) (g3 hQ F x) := by
  intro q hq
  rw [g3, coeff_sum] at hq
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  split_ifs at hp
  · exact (fDec_avoids (fun c => isOBA c = true) hFa _).neg q hp
  · exact absurd rfl hp

/-- Step 3: `[a*b*] ↦ [a*b*] - f(a,b)`. -/
noncomputable def phi3 : SubstData (QQ Q v) (QQ Q v) k :=
  addData (g3 hQ F) (g3_mem hQ hF hQQ) (g3_corner hQ hF)

/-- The inverse of step 3. -/
noncomputable def phi3inv : SubstData (QQ Q v) (QQ Q v) k :=
  addData (fun x => -g3 hQ F x) (fun x => Submodule.neg_mem _ (g3_mem hQ hF hQQ x))
    (fun x => ⟨by rw [mul_neg, (g3_corner hQ hF x).1], by rw [neg_mul, (g3_corner hQ hF x).2]⟩)

variable (hFa : Avoids (fun c => isST c = true) F)

include hFa in
lemma phi3_comp : SubstData.comp (phi3 hQ hF hQQ) (phi3inv hQ hF hQQ) = SubstData.id _ k :=
  addData_comp_neg (fun c => isST c = true) (g3 hQ F) _ _ (fun c hc => g3_not_ST hQ F c hc)
    (fun c => g3_avoids hQ hFa c)

include hFa in
lemma phi3inv_comp : SubstData.comp (phi3inv hQ hF hQQ) (phi3 hQ hF hQQ) = SubstData.id _ k := by
  have := addData_comp_neg (k := k) (fun c => isST c = true) (fun x => -g3 hQ F x)
    (fun x => Submodule.neg_mem _ (g3_mem hQ hF hQQ x))
    (fun x => ⟨by rw [mul_neg, (g3_corner hQ hF x).1], by rw [neg_mul, (g3_corner hQ hF x).2]⟩)
    (fun c hc => by show -g3 hQ F c = 0; rw [g3_not_ST hQ F c hc, neg_zero]) (fun c => (g3_avoids hQ hFa c).neg)
  convert this using 2
  ext x : 2
  show arr x + g3 hQ F x = arr x + - -g3 hQ F x
  rw [neg_neg]

lemma phi3_fix {y : CPA (QQ Q v) k} (hy : Avoids (fun c => isST c = true) y) : (phi3 hQ hF hQQ).hom y = y :=
  hom_eq_self_of_avoids _ (fun c hc => by show arr c + g3 hQ F c = arr c; rw [g3_not_ST hQ F c hc, add_zero]) hy

lemma phi3_ST (b : {b : Q.Arr // Q.tl b = v}) (a : {a : Q.Arr // Q.hd a = v}) :
    (phi3 hQ hF hQQ).hom (arr (ST b a)) = arr (ST b a) - fDec (fun c => isOBA c = true) F (oBA hQ (b, a)) := by
  rw [hom_arr]; show arr (ST b a) + g3 hQ F (ST b a) = _; rw [g3_ST, sub_eq_add_neg]

include hFa in
/-- **Step 3**: `φ₃(X₂) = ι(S₀) + Σ [ba][a*b*]`. -/
lemma phi3_X2 (Y : CPA (QQ Q v) k) (hY : Avoids (fun c => isST c = true) Y) :
    (phi3 hQ hF hQQ).hom (Y + ∑ p, arr (oBA hQ p) * fDec (fun c => isOBA c = true) F (oBA hQ p) +
        ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
          arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a)) =
      Y + ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
          arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) := by
  have hfa : ∀ p, Avoids (fun c => isST c = true)
      (arr (oBA hQ p) * fDec (fun c => isOBA c = true) F (oBA hQ p)) := fun p =>
    (avoids_arr (by simp [oBA, OBA, isST])).mul (fDec_avoids (fun c => isOBA c = true) hFa _)
  rw [map_add, map_add, phi3_fix hQ hF hQQ hY, map_sum, Finset.sum_congr rfl fun p _ => phi3_fix hQ hF hQQ (hfa p)]
  simp only [map_sum, map_mul]
  simp only [show ∀ b a, (phi3 hQ hF hQQ).hom (arr (Q := QQ Q v) (OBA hQ b a)) = arr (OBA hQ b a) from
    fun b a => phi3_fix hQ hF hQQ (avoids_arr (by simp [OBA, isST])), phi3_ST, mul_sub, Finset.sum_sub_distrib]
  rw [Fintype.sum_prod_type]
  simp only [oBA]
  abel

end Step3

end QuiverMutation.QP
