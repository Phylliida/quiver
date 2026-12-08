import QuiverMutation.QP.Invol

/-!
# Mutation is an involution (DWZ I, Thm 5.7) — the double pre-mutation

Arrows of `μ̃_v μ̃_v Q` (`QQ Q v`): old arrows `c`, old arrows `[ba]` (`OBA`), composites `[a*b*]` (`ST`), and the
double stars `(b*)*` (`OB`, identified with `b`) and `(a*)*` (`OA`, identified with `a`). This file computes the
potential of the double pre-mutation (DWZ (5.10)):
`S̃̃ = [S] + Σ [ba][a*b*] + Σ [a*b*] (b*)* (a*)*`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section Arrows2

variable {Q : Quiv V} {v : V}

/-- DWZ (5.1) is inherited by `μ̃_v Q`. -/
lemma preMutQuiv_noTwoCycleAt (hQ : Q.NoLoops) (h2 : Q.NoTwoCycleAt v) : (preMutQuiv Q v).NoTwoCycleAt v := by
  intro x y hx hy
  rcases x with (c | z | a | b)
  · exact absurd hx c.2.1
  · exact absurd hx (fun h => hQ z.1.1 (h.trans z.2.1.symm))
  · exact absurd hx (fun h => hQ a.1 (a.2.trans h.symm))
  · rcases y with (c' | z' | a' | b')
    · exact absurd hy c'.2.2
    · exact absurd hy (fun h => hQ z'.1.2 (z'.2.2.trans h.symm))
    · exact fun h => h2 a'.1 b.1 a'.2 b.2 h.symm
    · exact absurd hy (fun h => hQ b'.1 (h.trans b'.2.symm))

variable (Q v) in
/-- The quiver of the double pre-mutation. -/
abbrev QQ : Quiv V := preMutQuiv (preMutQuiv Q v) v

/-- `a*`. -/
def aStar (a : {a : Q.Arr // Q.hd a = v}) : (preMutQuiv Q v).Arr := Sum.inr (Sum.inr (Sum.inl a))
/-- `b*`. -/
def bStar (b : {b : Q.Arr // Q.tl b = v}) : (preMutQuiv Q v).Arr := Sum.inr (Sum.inr (Sum.inr b))
/-- `(b*)*`. -/
def OB (b : {b : Q.Arr // Q.tl b = v}) : (QQ Q v).Arr := Sum.inr (Sum.inr (Sum.inl ⟨bStar b, rfl⟩))
/-- `(a*)*`. -/
def OA (a : {a : Q.Arr // Q.hd a = v}) : (QQ Q v).Arr := Sum.inr (Sum.inr (Sum.inr ⟨aStar a, rfl⟩))
/-- `[a*b*]`. -/
def ST (b : {b : Q.Arr // Q.tl b = v}) (a : {a : Q.Arr // Q.hd a = v}) : (QQ Q v).Arr :=
  Sum.inr (Sum.inl ⟨(aStar a, bStar b), rfl, rfl⟩)

variable (hQ : Q.NoLoops)

/-- The old arrow `[ba]` of `μ̃_v μ̃_v Q`. -/
def OBA (b : {b : Q.Arr // Q.tl b = v}) (a : {a : Q.Arr // Q.hd a = v}) : (QQ Q v).Arr :=
  Sum.inl ⟨Sum.inr (Sum.inl ⟨(b.1, a.1), b.2, a.2⟩), fun h => hQ b.1 (h.trans b.2.symm),
    fun h => hQ a.1 (a.2.trans h.symm)⟩

/-- The identification of the arrows of `Q` with arrows of `μ̃_v μ̃_v Q`. -/
def iotaArr (c : Q.Arr) : (QQ Q v).Arr :=
  if h : Q.hd c ≠ v ∧ Q.tl c ≠ v then Sum.inl ⟨Sum.inl ⟨c, h⟩, h⟩
  else if ha : Q.hd c = v then OA ⟨c, ha⟩ else OB ⟨c, by push Not at h; exact h ha⟩

omit hQ in
lemma iotaArr_hd (c : Q.Arr) : (QQ Q v).hd (iotaArr c) = Q.hd c := by
  unfold iotaArr; split_ifs with h ha
  · rfl
  · exact ha.symm
  · rfl

omit hQ in
lemma iotaArr_tl (c : Q.Arr) : (QQ Q v).tl (iotaArr c) = Q.tl c := by
  unfold iotaArr; split_ifs with h ha
  · rfl
  · rfl
  · push Not at h; exact (h ha).symm

/-- The embedding `ι : R⟨⟨A⟩⟩ → R⟨⟨Ã̃⟩⟩`. -/
noncomputable def iotaD : SubstData Q (QQ Q v) k := embData iotaArr iotaArr_hd iotaArr_tl

omit hQ in
lemma iotaArr_old (c : Q.Arr) (h : Q.hd c ≠ v ∧ Q.tl c ≠ v) : (iotaArr c : (QQ Q v).Arr) = Sum.inl ⟨Sum.inl ⟨c, h⟩, h⟩ := by
  unfold iotaArr; rw [dif_pos h]

omit hQ in
lemma iotaArr_a (a : {a : Q.Arr // Q.hd a = v}) : (iotaArr a.1 : (QQ Q v).Arr) = OA a := by
  unfold iotaArr; rw [dif_neg (fun h => h.1 a.2), dif_pos a.2]

include hQ in
lemma iotaArr_b (b : {b : Q.Arr // Q.tl b = v}) : (iotaArr b.1 : (QQ Q v).Arr) = OB b := by
  unfold iotaArr; rw [dif_neg (fun h => h.2 b.2), dif_neg (fun h => hQ b.1 (h.trans b.2.symm))]

/-- `x ↦ x` on arrows of `μ̃_v Q` not incident to `v` (old arrows of `μ̃_v μ̃_v Q`), `0` otherwise. -/
noncomputable def oldEmb : SubstData (preMutQuiv Q v) (QQ Q v) k where
  x x := if h : (preMutQuiv Q v).hd x ≠ v ∧ (preMutQuiv Q v).tl x ≠ v then arr (Sum.inl ⟨x, h⟩) else 0
  mem x := by
    split_ifs
    · exact arr_mem_M_one _
    · exact Submodule.zero_mem _
  left x := by
    split_ifs with h
    · exact ev_mul_arr (Q := QQ Q v) (Sum.inl ⟨x, h⟩)
    · exact mul_zero _
  right x := by
    split_ifs with h
    · exact arr_mul_ev (Q := QQ Q v) (Sum.inl ⟨x, h⟩)
    · exact zero_mul _

end Arrows2

section Step0

variable {Q : Quiv V} {v : V}

lemma pushF_rotOff_eq {F : CPA Q k} (hF : ∀ p, F.coeff p ≠ 0 → p.hd ≠ v) : pushF (rotOff v) F = F := by
  ext q
  show ∑ p ∈ (Path.pathsLT (q.len + 1)).filter (fun p => rotOff v p = q), F.coeff p = F.coeff q
  by_cases hq : F.coeff q = 0
  · rw [hq]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.mem_filter] at hp
    by_contra hne
    have : rotOff v p = p := by unfold rotOff; rw [if_neg (hF p hne)]
    rw [this] at hp; rw [hp.2] at hne; exact hne hq
  · rw [Finset.sum_eq_single q]
    · intro p hp hpq
      rw [Finset.mem_filter] at hp
      by_contra hne
      have : rotOff v p = p := by unfold rotOff; rw [if_neg (hF p hne)]
      exact hpq (this.symm.trans hp.2)
    · intro h; exfalso; apply h
      rw [Finset.mem_filter, Path.mem_pathsLT]
      exact ⟨by omega, by unfold rotOff; rw [if_neg (hF q hq)]⟩

lemma isSF_hom_all {Q₀ : Quiv V} (y : SubstData Q₀ (preMutQuiv Q v) k) (hy : ∀ c, IsSF (y.x c)) (g : CPA Q₀ k) :
    IsSF (y.hom g) := by
  intro q hq
  rw [hom_apply, lin'_apply_coeff] at hq
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h2 : IsSF (y.pathImg p) := IsSF.mul_prod _ (isSF_ev _) (fun z hz => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    exact hy x)
  exact h2 q (right_ne_zero_of_mul hp)

variable (hQ : Q.NoLoops)

lemma comp_expD_oldEmb : SubstData.comp (expD k (preMutQuiv Q v) v) (oldEmb (Q := Q) (v := v)) =
    killData (fun x : (preMutQuiv Q v).Arr => (preMutQuiv Q v).hd x = v ∨ (preMutQuiv Q v).tl x = v) := by
  ext x : 2
  show (expD k (preMutQuiv Q v) v).hom (oldEmb.x x) = (killData _).x x
  by_cases h : (preMutQuiv Q v).hd x ≠ v ∧ (preMutQuiv Q v).tl x ≠ v
  · have e1 : (oldEmb (k := k) (Q := Q) (v := v)).x x = arr (Sum.inl ⟨x, h⟩) := dif_pos h
    have e2 : (killData (k := k) (fun x : (preMutQuiv Q v).Arr =>
        (preMutQuiv Q v).hd x = v ∨ (preMutQuiv Q v).tl x = v)).x x = arr x := if_neg (by tauto)
    rw [e1, e2, hom_arr]; rfl
  · have e1 : (oldEmb (k := k) (Q := Q) (v := v)).x x = 0 := dif_neg h
    have e2 : (killData (k := k) (fun x : (preMutQuiv Q v).Arr =>
        (preMutQuiv Q v).hd x = v ∨ (preMutQuiv Q v).tl x = v)).x x = 0 := if_pos (by tauto)
    rw [e1, e2, map_zero]

lemma isSF_oldEmb_x (x : (preMutQuiv Q v).Arr) : IsSF ((oldEmb (k := k) (Q := Q) (v := v)).x x) := by
  show IsSF (if h : _ then _ else 0)
  split_ifs with h
  · exact isSF_arr (Q := preMutQuiv Q v) (v := v) (x := Sum.inl ⟨x, h⟩) (by simp [IsStar])
  · intro p hp; exact absurd rfl hp

include hQ in
/-- On elements avoiding the arrows at `v`, the bracket of `μ̃_v` is the old-arrow embedding. -/
lemma brk_of_avoids {g : CPA (preMutQuiv Q v) k}
    (hg : Avoids (fun x => (preMutQuiv Q v).hd x = v ∨ (preMutQuiv Q v).tl x = v) g) :
    brk v g = (oldEmb (Q := Q) (v := v)).hom g := by
  have h1 : (expD k (preMutQuiv Q v) v).hom ((oldEmb (Q := Q) (v := v)).hom g) = g := by
    rw [← AlgHom.comp_apply, ← comp_hom, comp_expD_oldEmb]
    exact hom_eq_self_of_avoids _ (fun c hc => if_neg hc) hg
  conv_lhs => rw [← h1]
  exact brk_expD (isSF_hom_all _ isSF_oldEmb_x _)

include hQ in
lemma avoids_bracket (S : CPA Q k) :
    Avoids (fun x => (preMutQuiv Q v).hd x = v ∨ (preMutQuiv Q v).tl x = v) (bracket v S) := by
  intro p hp x hx hxv
  have := sf_hd_tl hQ (isSF_brk _ p hp x hx)
  tauto

lemma delta_coeff_ne_zero {p : Path (preMutQuiv Q v)} (hp : (delta Q v : CPA (preMutQuiv Q v) k).coeff p ≠ 0) :
    ∃ z, p = deltaPath z := by
  unfold delta at hp
  rw [coeff_sum] at hp
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [coeff_single] at hz
  split_ifs at hz with h
  · exact ⟨z, h⟩
  · exact absurd rfl hz

include hQ in
lemma preMut_S_hd {S : CPA Q k} {p : Path (preMutQuiv Q v)}
    (hp : (bracket v S + delta Q v : CPA (preMutQuiv Q v) k).coeff p ≠ 0) (hS : S.IsPot) : p.hd ≠ v := by
  rw [coeff_add] at hp
  by_cases h1 : (bracket v S).coeff p = 0
  · rw [h1, zero_add] at hp
    obtain ⟨z, rfl⟩ := delta_coeff_ne_zero hp
    exact fun h => hQ z.1.1 (h.trans z.2.1.symm)
  · have hc := bracket_isPot hS p h1
    obtain ⟨x, t, hw⟩ := List.exists_cons_of_length_pos hc.2
    have hv := p.valid
    rw [hw] at hv
    rw [← hv.1]
    exact (sf_hd_tl hQ (isSF_brk _ p (by rwa [bracket_eq_brk] at h1) x (by rw [hw]; exact List.mem_cons_self))).1

include hQ in
/-- The bracket of `Δ_v(A)` in `μ̃_v μ̃_v`: `Σ [ba][a*b*]`. -/
lemma brk_delta (h2 : Q.NoTwoCycleAt v) : brk v (delta Q v : CPA (preMutQuiv Q v) k) =
    ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
      arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) := by
  have hQ' : (preMutQuiv Q v).NoLoops := preMutQuiv_noLoops hQ h2
  rw [delta_eq, brk_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [brk_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hb1 : Q.hd b.1 ≠ v := fun h => hQ b.1 (h.trans b.2.symm)
  have ha1 : Q.tl a.1 ≠ v := fun h => hQ a.1 (a.2.trans h.symm)
  show brk v (arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inl ⟨(b.1, a.1), b.2, a.2⟩)) *
    (arr (aStar a) * arr (bStar b))) = _
  rw [brk_mul hQ' (isNice_arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inl ⟨(b.1, a.1), b.2, a.2⟩)) hb1 ha1)
      (isNice_arr_mul_arr (Q := preMutQuiv Q v) (aStar a) (bStar b) ha1 hb1),
    brk_arr_old (Q := preMutQuiv Q v) (Sum.inr (Sum.inl ⟨(b.1, a.1), b.2, a.2⟩)) hb1 ha1,
    brk_arr_mul_arr (Q := preMutQuiv Q v) (v := v) (aStar a) (bStar b) rfl rfl]
  rfl

end Step0

section Step0b

variable {Q : Quiv V} {v : V} (hQ : Q.NoLoops)

/-- `a ↦ a*` identifies the arrows into `v` with the arrows of `μ̃_v Q` out of `v`. -/
noncomputable def starA : {a : Q.Arr // Q.hd a = v} ≃ {y : (preMutQuiv Q v).Arr // (preMutQuiv Q v).tl y = v} :=
  Equiv.ofBijective (fun a => ⟨aStar a, rfl⟩) ⟨fun a a' h => by
    simp only [Subtype.mk.injEq, aStar] at h; exact Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h)), by
    rintro ⟨y, hy⟩
    rcases y with (c | z | a | b)
    · exact absurd hy c.2.2
    · exact absurd hy (fun h => hQ z.1.2 (z.2.2.trans h.symm))
    · exact ⟨a, rfl⟩
    · exact absurd hy (fun h => hQ b.1 (h.trans b.2.symm))⟩

/-- `b ↦ b*` identifies the arrows out of `v` with the arrows of `μ̃_v Q` into `v`. -/
noncomputable def starB : {b : Q.Arr // Q.tl b = v} ≃ {x : (preMutQuiv Q v).Arr // (preMutQuiv Q v).hd x = v} :=
  Equiv.ofBijective (fun b => ⟨bStar b, rfl⟩) ⟨fun b b' h => by
    simp only [Subtype.mk.injEq, bStar] at h; exact Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h)), by
    rintro ⟨x, hx⟩
    rcases x with (c | z | a | b)
    · exact absurd hx c.2.1
    · exact absurd hx (fun h => hQ z.1.1 (h.trans z.2.1.symm))
    · exact absurd hx (fun h => hQ a.1 (a.2.trans h.symm))
    · exact ⟨b, rfl⟩⟩

lemma starA_apply (a : {a : Q.Arr // Q.hd a = v}) : (starA hQ a).1 = aStar a := rfl
lemma starB_apply (b : {b : Q.Arr // Q.tl b = v}) : (starB hQ b).1 = bStar b := rfl

include hQ in
/-- `Δ_v(μ̃_v A) = Σ [a*b*] (b*)* (a*)*`. -/
lemma delta2_eq : (delta (preMutQuiv Q v) v : CPA (QQ Q v) k) =
    ∑ a : {a : Q.Arr // Q.hd a = v}, ∑ b : {b : Q.Arr // Q.tl b = v},
      arr (Q := QQ Q v) (ST b a) * (arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) := by
  rw [delta_eq, ← (starA hQ).sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (starB hQ).sum_comp]
  rfl

end Step0b

section Step0c

variable {v : V}

/-- **The potential of the double pre-mutation** (DWZ (5.10)). -/
lemma preMut_preMut_S {Q : Quiv V} (hQ : Q.NoLoops) (h2 : Q.NoTwoCycleAt v) {S : CPA Q k} (hS : S.IsPot) :
    (bracket v (bracket v S + delta Q v) + delta (preMutQuiv Q v) v : CPA (QQ Q v) k) =
      (oldEmb (Q := Q) (v := v)).hom (bracket v S) +
      ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        arr (Q := QQ Q v) (OBA hQ b a) * arr (Q := QQ Q v) (ST b a) +
      ∑ a : {a : Q.Arr // Q.hd a = v}, ∑ b : {b : Q.Arr // Q.tl b = v},
        arr (Q := QQ Q v) (ST b a) * (arr (Q := QQ Q v) (OB b) * arr (Q := QQ Q v) (OA a)) := by
  rw [bracket_eq_brk (S := bracket v S + delta Q v), pushF_rotOff_eq (fun p hp => preMut_S_hd hQ hp hS),
    brk_add, brk_of_avoids hQ (avoids_bracket hQ _), brk_delta hQ h2, delta2_eq hQ]

end Step0c

section Preds

variable {Q : Quiv V} {v : V}

/-- The double stars `(b*)*` (third slot). -/
def isOB : (QQ Q v).Arr → Bool
  | Sum.inr (Sum.inr (Sum.inl _)) => true
  | _ => false

/-- The old arrows `[ba]`. -/
def isOBA : (QQ Q v).Arr → Bool
  | Sum.inl ⟨Sum.inr (Sum.inl _), _⟩ => true
  | _ => false

/-- The composites `[a*b*]`. -/
def isST : (QQ Q v).Arr → Bool
  | Sum.inr (Sum.inl _) => true
  | _ => false

lemma avoids_arr_mul_arr {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {x y : Q₀.Arr} (hx : ¬ A x) (hy : ¬ A y) :
    Avoids A (arr x * arr y : CPA Q₀ k) := by
  intro p hp c hc
  rw [arr, arr, single_mul_single] at hp
  split_ifs at hp with h
  · rw [coeff_single] at hp
    split_ifs at hp with he
    · subst he
      simp only [Path.comp_w, Path.ofArr, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact hx
      · exact hy
    · exact absurd rfl hp
  · exact absurd rfl hp

lemma Avoids.add {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {f g : CPA Q₀ k} (hf : Avoids A f) (hg : Avoids A g) :
    Avoids A (f + g) := fun p hp => by
  rw [coeff_add] at hp
  by_cases h : f.coeff p = 0
  · rw [h, zero_add] at hp; exact hg p hp
  · exact hf p h

lemma Avoids.neg {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {f : CPA Q₀ k} (hf : Avoids A f) : Avoids A (-f) :=
  fun p hp => hf p (by simpa using hp)

lemma Avoids.sub {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {f g : CPA Q₀ k} (hf : Avoids A f) (hg : Avoids A g) :
    Avoids A (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Avoids.mul {Q₀ : Quiv V} {A : Q₀.Arr → Prop} {f g : CPA Q₀ k} (hf : Avoids A f) (hg : Avoids A g) :
    Avoids A (f * g) := by
  intro p hp c hc
  rw [coeff_mul] at hp
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [← List.take_append_drop i p.w] at hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hf _ (left_ne_zero_of_mul hi) c hc
  · exact hg _ (right_ne_zero_of_mul hi) c hc

lemma avoids_ev {Q₀ : Quiv V} {A : Q₀.Arr → Prop} (i : V) : Avoids A (ev i : CPA Q₀ k) := by
  intro p hp c hc
  rw [ev, coeff_single] at hp
  split_ifs at hp with h
  · subst h; simp [Path.vtx] at hc
  · exact absurd rfl hp

/-- A substitution whose arrow images avoid `B` has image avoiding `B`. -/
lemma avoids_hom {Q₀ Q₁ : Quiv V} {B : Q₁.Arr → Prop} (y : SubstData Q₀ Q₁ k) (hy : ∀ c, Avoids B (y.x c))
    (g : CPA Q₀ k) : Avoids B (y.hom g) := by
  intro q hq
  rw [hom_apply, lin'_apply_coeff] at hq
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h2 : ∀ (l : List (CPA Q₁ k)) (z : CPA Q₁ k), Avoids B z → (∀ w ∈ l, Avoids B w) → Avoids B (z * l.prod) := by
    intro l
    induction l with
    | nil => intro z hz _; rwa [List.prod_nil, mul_one]
    | cons w t ih =>
      intro z hz hl
      rw [List.prod_cons, ← mul_assoc]
      exact ih _ (hz.mul (hl w List.mem_cons_self)) (fun w' hw' => hl w' (List.mem_cons_of_mem _ hw'))
  have h3 : Avoids B (y.pathImg p) := h2 _ _ (avoids_ev _) (fun w hw => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact hy x)
  exact h3 q (right_ne_zero_of_mul hp)

end Preds

end QuiverMutation.QP
