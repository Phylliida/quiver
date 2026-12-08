import QuiverMutation.QP.QP

/-!
# Pre-mutation of (graded) quivers with potentials (DWZ I, §5; AO §6.3)

For a vertex `v` on no oriented 2-cycle (DWZ (5.1)) the pre-mutation `μ̃_v(Q, S)` has the arrows
* `c` for every arrow not incident to `v`;
* a composite arrow `[ba] : tl a → hd b` for every pair `a : _ → v`, `b : v → _`;
* `a* : v → tl a` for every arrow `a` into `v`, and `b* : hd b → v` for every arrow `b` out of `v`
(DWZ (5.3)–(5.6)), and the potential `μ̃_v(S) = [S] + Δ_v`, `Δ_v = Σ [ba] a* b*` (DWZ (5.7), (5.8)), where `[S]` is
obtained by substituting `[a_p a_{p+1}]` for every factor `a_p a_{p+1}` through `v` of the cyclic paths of a
cyclically equivalent potential with no cyclic path starting at `v` (DWZ (5.2)). Gradings (AO Def. 6.?): `[ba]`
has degree `d b + d a`; for the left pre-mutation `a*` has degree `r - d a`, `b*` degree `-d b`; for the right one
`a*` has degree `-d a`, `b*` degree `r - d b`. We write `ra, rb` for these two constants (`ra + rb = r`).

`[S]` is defined coefficientwise: `[S]_p̃ = S₀_{expand p̃}` where `expand` replaces each `[ba]` by `b a`, for
paths `p̃` avoiding the starred arrows, and `S₀` is `S` with its cyclic paths at `v` rotated once.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

/-- DWZ (5.1): the vertex `v` lies on no oriented 2-cycle (`A_{i,v} = 0` or `A_{v,i} = 0` for every `i`). -/
def Quiv.NoTwoCycleAt (Q : Quiv V) (v : V) : Prop := ∀ a b : Q.Arr, Q.hd a = v → Q.tl b = v → Q.tl a ≠ Q.hd b

section Arrows

variable (Q : Quiv V) (v : V)

/-- The arrows of `μ̃_v Q`: old arrows, composites `[ba]` (stored as `(b, a)`), `a*`, `b*`. -/
abbrev PreMutArr : Type :=
  {c : Q.Arr // Q.hd c ≠ v ∧ Q.tl c ≠ v} ⊕
    ({ba : Q.Arr × Q.Arr // Q.tl ba.1 = v ∧ Q.hd ba.2 = v} ⊕ ({a : Q.Arr // Q.hd a = v} ⊕ {b : Q.Arr // Q.tl b = v}))

/-- Heads in `μ̃_v Q`. -/
def pmHd : PreMutArr Q v → V
  | Sum.inl c => Q.hd c.1
  | Sum.inr (Sum.inl x) => Q.hd x.1.1
  | Sum.inr (Sum.inr (Sum.inl a)) => Q.tl a.1
  | Sum.inr (Sum.inr (Sum.inr _)) => v

/-- Tails in `μ̃_v Q`. -/
def pmTl : PreMutArr Q v → V
  | Sum.inl c => Q.tl c.1
  | Sum.inr (Sum.inl x) => Q.tl x.1.2
  | Sum.inr (Sum.inr (Sum.inl _)) => v
  | Sum.inr (Sum.inr (Sum.inr b)) => Q.hd b.1

/-- The quiver of the pre-mutation `μ̃_v` (DWZ (5.3)–(5.6)). -/
def preMutQuiv : Quiv V where
  Arr := PreMutArr Q v
  hd := pmHd Q v
  tl := pmTl Q v

/-- The grading of the pre-mutation with constants `ra` (for `a*`) and `rb` (for `b*`) (AO Def. 6.?). -/
def pmDeg (d : Q.Arr → G) (ra rb : G) : (preMutQuiv Q v).Arr → G
  | Sum.inl c => d c.1
  | Sum.inr (Sum.inl x) => d x.1.1 + d x.1.2
  | Sum.inr (Sum.inr (Sum.inl a)) => ra - d a.1
  | Sum.inr (Sum.inr (Sum.inr b)) => rb - d b.1

variable {Q v}

lemma preMutQuiv_noLoops (hQ : Q.NoLoops) (h2 : Q.NoTwoCycleAt v) : (preMutQuiv Q v).NoLoops := by
  rintro (c | x | a | b)
  · exact hQ c.1
  · exact fun h => h2 x.1.2 x.1.1 x.2.2 x.2.1 h.symm
  · show Q.tl a.1 ≠ v
    exact fun h => hQ a.1 (a.2.trans h.symm)
  · show v ≠ Q.hd b.1
    exact fun h => hQ b.1 (h.symm.trans b.2.symm)

end Arrows

section Bracket

variable {Q : Quiv V} {v : V}

/-- The expansion of an arrow of `μ̃_v Q` into a word of `Q` (`[ba] ↦ b a`; starred arrows ↦ junk `[]`). -/
def expandArr : (preMutQuiv Q v).Arr → List Q.Arr
  | Sum.inl c => [c.1]
  | Sum.inr (Sum.inl x) => [x.1.1, x.1.2]
  | Sum.inr (Sum.inr _) => []

/-- The starred arrows `a*, b*`. -/
def IsStar : (preMutQuiv Q v).Arr → Prop
  | Sum.inr (Sum.inr _) => True
  | _ => False

instance (x : (preMutQuiv Q v).Arr) : Decidable (IsStar x) := by
  rcases x with (c | x | a | b) <;> simp only [IsStar] <;> infer_instance

lemma isPath_expand {i j : V} {w : List (preMutQuiv Q v).Arr} (hw : (preMutQuiv Q v).IsPath i w j)
    (hns : ∀ x ∈ w, ¬ IsStar x) : Q.IsPath i (w.flatMap expandArr) j := by
  induction w generalizing i with
  | nil => exact hw
  | cons x w ih =>
    obtain ⟨hx, hw'⟩ := hw
    have ih' := ih hw' (fun y hy => hns y (by simp [hy]))
    rcases x with (c | x | a | b)
    · exact ⟨hx, ih'⟩
    · exact ⟨hx, x.2.2.trans x.2.1.symm, ih'⟩
    · exact ((hns (Sum.inr (Sum.inr (Sum.inl a))) List.mem_cons_self) trivial).elim
    · exact ((hns (Sum.inr (Sum.inr (Sum.inr b))) List.mem_cons_self) trivial).elim

/-- The expansion of a path avoiding the starred arrows. -/
def expandPath (p : Path (preMutQuiv Q v)) (h : ∀ x ∈ p.w, ¬ IsStar x) : Path Q :=
  ⟨p.hd, p.tl, p.w.flatMap expandArr, isPath_expand p.valid h⟩

lemma deg_expand (d : Q.Arr → G) (ra rb : G) {w : List (preMutQuiv Q v).Arr} (hns : ∀ x ∈ w, ¬ IsStar x) :
    ((w.flatMap expandArr).map d).sum = (w.map (pmDeg Q v d ra rb)).sum := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have ih' := ih (fun y hy => hns y (by simp [hy]))
    rcases x with (c | x | a | b)
    · simp [expandArr, pmDeg, ih']
    · simp only [List.flatMap_cons, expandArr, List.map_append, List.sum_append, ih', List.map_cons,
        List.sum_cons, pmDeg, List.map_nil, List.sum_nil, add_zero]
    · exact ((hns (Sum.inr (Sum.inr (Sum.inl a))) List.mem_cons_self) trivial).elim
    · exact ((hns (Sum.inr (Sum.inr (Sum.inr b))) List.mem_cons_self) trivial).elim

/-- Rotate cyclic paths starting at `v` once (making `S` satisfy DWZ (5.2) when `Q` has no loops). -/
def rotOff (v : V) (p : Path Q) : Path Q := if p.hd = v then p.rot else p

lemma rotOff_mem_orbit (p : Path Q) : rotOff v p ∈ p.orbit := by
  unfold rotOff
  split_ifs
  · exact rot_mem_orbit p
  · exact self_mem_orbit p

lemma deg_rotOff (d : Q.Arr → G) (p : Path Q) : (rotOff v p).deg d = p.deg d := by
  unfold rotOff
  split_ifs
  · exact deg_rot d p
  · rfl

/-- `[S]` (DWZ (5.7)): coefficientwise pull-back of `S₀` along the expansion of paths avoiding starred arrows. -/
noncomputable def bracket (v : V) (S : CPA Q k) : CPA (preMutQuiv Q v) k :=
  ⟨fun p => if h : ∀ x ∈ p.w, ¬ IsStar x then (pushF (rotOff v) S).coeff (expandPath p h) else 0⟩

lemma bracket_isPot {S : CPA Q k} (hS : S.IsPot) : (bracket v S).IsPot := by
  intro p hp
  simp only [bracket] at hp
  split_ifs at hp with h
  · have := hS.pushF rotOff_mem_orbit _ hp
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only [expandPath, Path.len] at h2 ⊢
    rcases hw : p.w with _ | ⟨x, w⟩
    · rw [hw] at h2; simp at h2
    · simp
  · exact absurd rfl hp

lemma bracket_homog (d : Q.Arr → G) (ra rb : G) {g : G} {S : CPA Q k} (hS : IsHomog d g S) :
    IsHomog (pmDeg Q v d ra rb) g (bracket v S) := by
  intro p hp
  simp only [bracket] at hp
  split_ifs at hp with h
  · have := (hS.pushF (deg_rotOff d)) _ hp
    simp only [Path.deg, expandPath] at this
    rw [deg_expand d ra rb h] at this
    exact this
  · exact absurd rfl hp

/-- The cyclic path `[ba] a* b*`. -/
def deltaPath (x : {ba : Q.Arr × Q.Arr // Q.tl ba.1 = v ∧ Q.hd ba.2 = v}) : Path (preMutQuiv Q v) :=
  ⟨Q.hd x.1.1, Q.hd x.1.1,
    [Sum.inr (Sum.inl x), Sum.inr (Sum.inr (Sum.inl ⟨x.1.2, x.2.2⟩)), Sum.inr (Sum.inr (Sum.inr ⟨x.1.1, x.2.1⟩))],
    ⟨rfl, rfl, rfl, rfl⟩⟩

/-- `Δ_v = Σ_{a, b} [ba] a* b*` (DWZ (5.8)). -/
noncomputable def delta (Q : Quiv V) (v : V) : CPA (preMutQuiv Q v) k := ∑ x, single (deltaPath x)

lemma delta_isPot : (delta Q v : CPA (preMutQuiv Q v) k).IsPot :=
  isPot_sum _ _ fun x _ => isPot_single ⟨rfl, by simp [deltaPath, Path.len]⟩

lemma delta_homog (d : Q.Arr → G) (ra rb : G) :
    IsHomog (pmDeg Q v d ra rb) (ra + rb) (delta Q v : CPA (preMutQuiv Q v) k) := by
  refine isHomog_sum _ _ fun x _ => ?_
  have := isHomog_single (k := k) (d := pmDeg Q v d ra rb) (deltaPath x)
  convert this using 1
  simp only [Path.deg, deltaPath, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pmDeg, add_zero]
  abel

end Bracket

namespace GQP

variable {r : G}

/-- The **pre-mutation** `μ̃_v P` of a graded QP (DWZ §5, AO §6.3), with constants `ra, rb` for the degrees of the
starred arrows (`ra + rb = r`). -/
noncomputable def preMut (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    GQP V k G r where
  Q := preMutQuiv P.Q v
  d := pmDeg P.Q v P.d ra rb
  S := bracket v P.S + delta P.Q v
  noLoops := preMutQuiv_noLoops P.noLoops h2
  isPot := (bracket_isPot P.isPot).add delta_isPot
  homog := (bracket_homog P.d ra rb P.homog).add (hr ▸ delta_homog P.d ra rb)

/-- The **left graded pre-mutation** `μ̃^L_v` (AO Def. 6.?, [C, Def. 2.13]): `d(a*) = r - d a`, `d(b*) = -d b`. -/
noncomputable def preMutL (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) : GQP V k G r :=
  P.preMut v h2 r 0 (add_zero r)

/-- The **right graded pre-mutation** `μ̃^R_v` (AO, [C, Rem. 2.14]): `d(a*) = -d a`, `d(b*) = r - d b`. -/
noncomputable def preMutR (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) : GQP V k G r :=
  P.preMut v h2 0 r (zero_add r)

/-- `P'` is a **left graded QP-mutation** of `P` at `v` (AO Def. 6.8, [C, Def. 2.13]; DWZ Def. 5.5 for the zero
grading): `P'` is reduced and `μ̃^L_v P` is graded right-equivalent to `P' ⊕ T` for a trivial graded QP `T`. -/
def IsGradedMutL (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) (P' : GQP V k G r) : Prop :=
  P'.IsReduced ∧ ∃ T : GQP V k G r, T.IsTrivial ∧ GRightEquiv (P.preMutL v h2) (P'.sum T)

/-- `P'` is a **right graded QP-mutation** of `P` at `v` ([C, Rem. 2.14]). -/
def IsGradedMutR (P : GQP V k G r) (v : V) (h2 : P.Q.NoTwoCycleAt v) (P' : GQP V k G r) : Prop :=
  P'.IsReduced ∧ ∃ T : GQP V k G r, T.IsTrivial ∧ GRightEquiv (P.preMutR v h2) (P'.sum T)

end GQP

/-! ### Graded arrow multisets of the pre-mutation -/

section Count

variable {Q : Quiv V} (v : V)

lemma count_gArrows_eq_sum (Q : Quiv V) (d : Q.Arr → G) (i j : V) (g : G) :
    (gArrows Q d i j).count g = ∑ a, if (Q.tl a, Q.hd a, d a) = (i, j, g) then 1 else 0 := by
  rw [count_gArrows, Finset.card_filter]

lemma map_product_map {α β : Type} (s : Multiset α) (t : Multiset β) (f : α → G) (f' : β → G) :
    (s.map f ×ˢ t.map f').map (fun p => p.1 + p.2) = (s ×ˢ t).map (fun p => f p.1 + f' p.2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.cons_product, Multiset.cons_product, Multiset.map_add, Multiset.map_add, ih,
      Multiset.map_map, Multiset.map_map, Multiset.map_map]
    rfl

/-- The graded arrow multisets of the pre-mutation (EULER-NOTE Lemma 2.2(6)). -/
theorem gArrows_preMut (hQ : Q.NoLoops) (d : Q.Arr → G) (ra rb : G) (i j : V) :
    gArrows (preMutQuiv Q v) (pmDeg Q v d ra rb) i j =
      if i = v then (gArrows Q d j v).map (fun x => ra - x)
      else if j = v then (gArrows Q d v i).map (fun x => rb - x)
      else gArrows Q d i j + (gArrows Q d i v ×ˢ gArrows Q d v j).map (fun p => p.1 + p.2) := by
  ext g
  rw [count_gArrows_eq_sum]
  show (∑ x : PreMutArr Q v, if (pmTl Q v x, pmHd Q v x, pmDeg Q v d ra rb x) = (i, j, g) then 1 else 0) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsub : ∀ (P : Q.Arr → Prop) [DecidablePred P] {_ : Fintype {c // P c}} (F : Q.Arr → ℕ),
      ∑ c : {c // P c}, F c.1 = ∑ c, if P c then F c else 0 := by
    intro P _ _ F
    rw [← Finset.sum_subtype (univ.filter P) (by simp) F, Finset.sum_filter]
  have hsub2 : ∀ (P : Q.Arr × Q.Arr → Prop) [DecidablePred P] {_ : Fintype {c // P c}}
      (F : Q.Arr × Q.Arr → ℕ), ∑ c : {c // P c}, F c.1 = ∑ b, ∑ a, if P (b, a) then F (b, a) else 0 := by
    intro P _ _ F
    rw [← Finset.sum_subtype (univ.filter P) (by simp) F, Finset.sum_filter, Fintype.sum_prod_type]
  have e1 : (∑ x : {c : Q.Arr // Q.hd c ≠ v ∧ Q.tl c ≠ v},
      if (pmTl Q v (Sum.inl x), pmHd Q v (Sum.inl x), pmDeg Q v d ra rb (Sum.inl x)) = (i, j, g) then 1 else 0) =
      ∑ c, if Q.hd c ≠ v ∧ Q.tl c ≠ v then (if (Q.tl c, Q.hd c, d c) = (i, j, g) then 1 else 0) else 0 :=
    hsub (fun c => Q.hd c ≠ v ∧ Q.tl c ≠ v) (fun c => if (Q.tl c, Q.hd c, d c) = (i, j, g) then 1 else 0)
  have e2 : (∑ x : {ba : Q.Arr × Q.Arr // Q.tl ba.1 = v ∧ Q.hd ba.2 = v},
      if (pmTl Q v (Sum.inr (Sum.inl x)), pmHd Q v (Sum.inr (Sum.inl x)),
        pmDeg Q v d ra rb (Sum.inr (Sum.inl x))) = (i, j, g) then 1 else 0) =
      ∑ b, ∑ a, if Q.tl b = v ∧ Q.hd a = v then
        (if (Q.tl a, Q.hd b, d b + d a) = (i, j, g) then 1 else 0) else 0 :=
    hsub2 (fun ba => Q.tl ba.1 = v ∧ Q.hd ba.2 = v)
      (fun ba => if (Q.tl ba.2, Q.hd ba.1, d ba.1 + d ba.2) = (i, j, g) then 1 else 0)
  have e3 : (∑ x : {a : Q.Arr // Q.hd a = v},
      if (pmTl Q v (Sum.inr (Sum.inr (Sum.inl x))), pmHd Q v (Sum.inr (Sum.inr (Sum.inl x))),
        pmDeg Q v d ra rb (Sum.inr (Sum.inr (Sum.inl x)))) = (i, j, g) then 1 else 0) =
      ∑ a, if Q.hd a = v then (if (v, Q.tl a, ra - d a) = (i, j, g) then 1 else 0) else 0 :=
    hsub (fun a => Q.hd a = v) (fun a => if (v, Q.tl a, ra - d a) = (i, j, g) then 1 else 0)
  have e4 : (∑ x : {b : Q.Arr // Q.tl b = v},
      if (pmTl Q v (Sum.inr (Sum.inr (Sum.inr x))), pmHd Q v (Sum.inr (Sum.inr (Sum.inr x))),
        pmDeg Q v d ra rb (Sum.inr (Sum.inr (Sum.inr x)))) = (i, j, g) then 1 else 0) =
      ∑ b, if Q.tl b = v then (if (Q.hd b, v, rb - d b) = (i, j, g) then 1 else 0) else 0 :=
    hsub (fun b => Q.tl b = v) (fun b => if (Q.hd b, v, rb - d b) = (i, j, g) then 1 else 0)
  rw [e1, e2, e3, e4]
  have key : ∀ (c x : G), c - x = g ↔ x = c - g :=
    fun c x => ⟨fun h => by rw [← h, sub_sub_cancel], fun h => by rw [h, sub_sub_cancel]⟩
  by_cases hi : i = v
  · rw [if_pos hi]
    have hc := Multiset.count_map_eq_count' (fun x => ra - x) (gArrows Q d j v) sub_right_injective (ra - g)
    simp only [sub_sub_cancel] at hc
    rw [hc, count_gArrows_eq_sum]
    have z1 : (∑ c : Q.Arr, if Q.hd c ≠ v ∧ Q.tl c ≠ v then
        (if (Q.tl c, Q.hd c, d c) = (i, j, g) then 1 else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun c _ => by
        split_ifs with h1 h2
        · exact absurd ((congrArg Prod.fst h2).trans hi) h1.2
        · rfl
        · rfl
    have z2 : (∑ b : Q.Arr, ∑ a : Q.Arr, if Q.tl b = v ∧ Q.hd a = v then
        (if (Q.tl a, Q.hd b, d b + d a) = (i, j, g) then 1 else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => by
        split_ifs with h1 h2
        · exact absurd (h1.2.trans ((congrArg Prod.fst h2).trans hi).symm) (hQ a)
        · rfl
        · rfl
    have z4 : (∑ b : Q.Arr, if Q.tl b = v then
        (if (Q.hd b, v, rb - d b) = (i, j, g) then 1 else 0) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ => by
        split_ifs with h1 h2
        · exact absurd (((congrArg Prod.fst h2).trans hi).trans h1.symm) (hQ b)
        · rfl
        · rfl
    rw [z1, z2, z4, zero_add, zero_add, add_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    subst hi
    by_cases h1 : Q.hd a = i <;> by_cases h2 : Q.tl a = j <;> simp [h1, h2, key]
  · rw [if_neg hi]
    by_cases hj : j = v
    · rw [if_pos hj]
      have hc := Multiset.count_map_eq_count' (fun x => rb - x) (gArrows Q d v i) sub_right_injective (rb - g)
      simp only [sub_sub_cancel] at hc
      rw [hc, count_gArrows_eq_sum]
      have z1 : (∑ c : Q.Arr, if Q.hd c ≠ v ∧ Q.tl c ≠ v then
          (if (Q.tl c, Q.hd c, d c) = (i, j, g) then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun c _ => by
          split_ifs with h1 h2
          · exact absurd ((congrArg (fun p => p.2.1) h2).trans hj) h1.1
          · rfl
          · rfl
      have z2 : (∑ b : Q.Arr, ∑ a : Q.Arr, if Q.tl b = v ∧ Q.hd a = v then
          (if (Q.tl a, Q.hd b, d b + d a) = (i, j, g) then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => by
          split_ifs with h1 h2
          · exact absurd (((congrArg (fun p => p.2.1) h2).trans hj).trans h1.1.symm) (hQ b)
          · rfl
          · rfl
      have z3 : (∑ a : Q.Arr, if Q.hd a = v then
          (if (v, Q.tl a, ra - d a) = (i, j, g) then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          split_ifs with h1 h2
          · exact absurd (congrArg Prod.fst h2).symm hi
          · rfl
          · rfl
      rw [z1, z2, z3, zero_add, zero_add, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      subst hj
      by_cases h1 : Q.tl b = j <;> by_cases h2 : Q.hd b = i <;> simp [h1, h2, key]
    · rw [if_neg hj, Multiset.count_add, count_gArrows_eq_sum]
      unfold gArrows
      rw [map_product_map, Multiset.count_map]
      have z3 : (∑ a : Q.Arr, if Q.hd a = v then
          (if (v, Q.tl a, ra - d a) = (i, j, g) then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          split_ifs with h1 h2
          · exact absurd (congrArg Prod.fst h2).symm hi
          · rfl
          · rfl
      have z4 : (∑ b : Q.Arr, if Q.tl b = v then
          (if (Q.hd b, v, rb - d b) = (i, j, g) then 1 else 0) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => by
          split_ifs with h1 h2
          · exact absurd (congrArg (fun p => p.2.1) h2).symm hj
          · rfl
          · rfl
      rw [z3, z4, add_zero, add_zero]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h1 : Q.tl c = i <;> by_cases h2 : Q.hd c = j
        · rw [if_pos ⟨h2 ▸ hj, h1 ▸ hi⟩]
        · rw [ite_eq_right_iff.mpr (fun _ => by simp [h2])]; simp [h2]
        · rw [ite_eq_right_iff.mpr (fun _ => by simp [h1])]; simp [h1]
        · rw [ite_eq_right_iff.mpr (fun _ => by simp [h1])]; simp [h1]
      · rw [← Finset.product_val, ← Finset.filter_val, Finset.card_val, Finset.card_filter, Finset.sum_product,
          Finset.sum_comm]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : Q.tl a = i ∧ Q.hd a = v
        · rw [if_pos ha]
          refine Finset.sum_congr rfl fun b _ => ?_
          have hg : (g = d a + d b) ↔ (d b + d a = g) := by rw [add_comm, eq_comm]
          by_cases h2 : Q.tl b = v <;> by_cases h3 : Q.hd b = j <;> simp [ha.1, ha.2, h2, h3, hg]
        · rw [if_neg ha]
          refine Finset.sum_eq_zero fun b _ => ?_
          split_ifs with h1 h2
          · exact absurd ⟨congrArg Prod.fst h2, h1.2⟩ ha
          · rfl
          · rfl

end Count

end QuiverMutation.QP
