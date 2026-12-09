import QuiverMutation.WordProblem.AffineBase
import QuiverMutation.WordProblem.Tower
import QuiverMutation.WordProblem.TwoGen

/-!
# Affine graph connectivity as a finitely presented word problem

A rule consists of two affine embeddings of `ℤ^r` into `ℤ^d`. It contributes a
stable letter, `r` relations on translations and one relation on the zero label.
A final letter centralizes the rule letters and the label at the goal.
-/

namespace WordProblem.AffineReach

open Multiplicative

/-- An edge between the image points of two embeddings, parametrized by a common lattice. -/
structure Rule (d : ℕ) where
  rank : ℕ
  src : Embedding rank d
  dst : Embedding rank d

variable {d : ℕ}

def Step (rules : List (Rule d)) (p q : Vec d) : Prop :=
  ∃ r ∈ rules, ∃ v, p = r.src.point v ∧ q = r.dst.point v

abbrev Connected (rules : List (Rule d)) := Relation.EqvGen (Step rules)

/-- Connectivity is preserved across each rule. -/
theorem connected_rule {rules : List (Rule d)} {r : Rule d} (hr : r ∈ rules) (v : Vec r.rank) :
    Connected rules (r.src.point v) (r.dst.point v) :=
  Relation.EqvGen.rel _ _ ⟨r, hr, v, rfl, rfl⟩

/-! ### The finite presentation -/

abbrev Gens (d n : ℕ) := d + (n + 2)

def gTrans {n : ℕ} (i : Fin d) : Fin (Gens d n) := Fin.castAdd (n + 2) i

def gLabel (d n : ℕ) : Fin (Gens d n) := Fin.natAdd d ⟨0, by omega⟩

def gRule {n : ℕ} (d : ℕ) (i : Fin n) : Fin (Gens d n) := Fin.natAdd d ⟨i.val + 1, by omega⟩

def gGoal (d n : ℕ) : Fin (Gens d n) := Fin.natAdd d ⟨n + 1, by omega⟩

def genAssign {Q : Type*} {n : ℕ} (a : Fin d → Q) (b : Q) (s : Fin n → Q) (c : Q) :
    Fin (Gens d n) → Q := Fin.append a fun i =>
  if i.val = 0 then b else if h : i.val - 1 < n then s ⟨i.val - 1, h⟩ else c

@[simp] theorem genAssign_trans {Q : Type*} {n : ℕ} (a : Fin d → Q) (b : Q) (s : Fin n → Q) (c : Q)
    (i : Fin d) : genAssign a b s c (gTrans i) = a i := Fin.append_left _ _ _

@[simp] theorem genAssign_label {Q : Type*} {n : ℕ} (a : Fin d → Q) (b : Q) (s : Fin n → Q) (c : Q) :
    genAssign a b s c (gLabel d n) = b := by simp [genAssign, gLabel]

@[simp] theorem genAssign_rule {Q : Type*} {n : ℕ} (a : Fin d → Q) (b : Q) (s : Fin n → Q) (c : Q)
    (i : Fin n) : genAssign a b s c (gRule d i) = s i := by
  rw [gRule, genAssign, Fin.append_right]
  simp [i.isLt]

@[simp] theorem genAssign_goal {Q : Type*} {n : ℕ} (a : Fin d → Q) (b : Q) (s : Fin n → Q) (c : Q) :
    genAssign a b s c (gGoal d n) = c := by
  rw [gGoal, genAssign, Fin.append_right]
  simp

/-- The word of a translation in the coordinate generators in increasing order. -/
def transWord (n : ℕ) (v : Vec d) : Word (Gens d n) :=
  (List.finRange d).flatMap fun i => List.replicate (v i).natAbs (gTrans i, decide (0 ≤ v i))

/-- The label at `v` is the conjugate of the zero label by the inverse translation. -/
def labelWord (n : ℕ) (v : Vec d) : Word (Gens d n) :=
  invWord (transWord n v) ++ [(gLabel d n, true)] ++ transWord n v

def relTrans (n : ℕ) (i j : Fin d) : Word (Gens d n) :=
  conjW (gTrans i) [(gTrans j, true)] [(gTrans j, true)]

def relBasis (rules : List (Rule d)) (j : Fin rules.length) (i : Fin (rules.get j).rank) :
    Word (Gens d rules.length) :=
  conjW (gRule d j) (transWord _ ((rules.get j).src.linear (basis i)))
    (transWord _ ((rules.get j).dst.linear (basis i)))

def relLabel (rules : List (Rule d)) (j : Fin rules.length) : Word (Gens d rules.length) :=
  conjW (gRule d j) (labelWord _ (rules.get j).src.offset) (labelWord _ (rules.get j).dst.offset)

def relCentral {n : ℕ} (j : Fin n) : Word (Gens d n) :=
  conjW (gGoal d n) [(gRule d j, true)] [(gRule d j, true)]

/-- Query word. The centralizer letter commutes with this label exactly in the goal component. -/
def queryWord (n : ℕ) (p : Vec d) : Word (Gens d n) := conjW (gGoal d n) (labelWord n p) (labelWord n p)

/-- Only the rank of an edge's parameter lattice governs how many relators it contributes. -/
def rels (rules : List (Rule d)) (goal : Vec d) : List (Word (Gens d rules.length)) :=
  ((List.finRange d).flatMap fun i => ((List.finRange d).filter (i < ·)).map (relTrans _ i)) ++
  ((List.finRange rules.length).flatMap fun j =>
    (List.finRange (rules.get j).rank).map (relBasis rules j) ++ [relLabel rules j, relCentral j]) ++
  [queryWord rules.length goal]

section Eval

variable {Q : Type*} [Group Q] {n : ℕ} (g : Fin (Gens d n) → Q)

private theorem evalW_flatMap {α : Type*} (l : List α) (w : α → Word (Gens d n)) :
    evalW g (l.flatMap w) = (l.map fun i => evalW g (w i)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih]

private theorem evalW_pow (i : Fin (Gens d n)) (z : ℤ) :
    evalW g (List.replicate z.natAbs (i, decide (0 ≤ z))) = g i ^ z := by
  cases z <;> simp [zpow_negSucc]

theorem evalW_transWord (a : Multiplicative (Vec d) →* Q)
    (ha : ∀ i, a (ofAdd (basis i)) = g (gTrans i)) (v : Vec d) :
    evalW g (transWord n v) = a (ofAdd v) := by
  rw [transWord, evalW_flatMap]
  have he (i : Fin d) : g (gTrans i) ^ v i = a (ofAdd (v i • basis i)) := by
    rw [ofAdd_zsmul, map_zpow, ha]
  have hprod (l : List (Fin d)) :
      (l.map fun i => a (ofAdd (v i • basis i))).prod = a (ofAdd ((l.map fun i => v i • basis i).sum)) := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, ofAdd_add, map_mul]
  simp only [evalW_pow, he, hprod]
  congr 2
  rw [← List.sum_toFinset _ (List.nodup_finRange d)]
  simpa only [List.toFinset_finRange] using sum_basis v

theorem evalW_labelWord (f : Base d →* Q) (hb : f (label 0) = g (gLabel d n))
    (ha : ∀ i, f (trans (basis i)) = g (gTrans i)) (v : Vec d) :
    evalW g (labelWord n v) = f (label v) := by
  have h := evalW_transWord g (f.comp SemidirectProduct.inr) ha v
  change evalW g (transWord n v) = f (trans v) at h
  rw [label_eq v]
  simp [labelWord, h, hb, mul_assoc]

theorem evalW_conj_iff (i : Fin (Gens d n)) (u v : Word (Gens d n)) :
    evalW g (conjW i u v) = 1 ↔ g i * evalW g u = evalW g v * g i := by
  rw [evalW_conjW, mul_inv_eq_one, mul_inv_eq_iff_eq_mul]

end Eval

/-! ### Forward direction inside the presented group -/

variable (rules : List (Rule d)) (goal : Vec d)

abbrev Pres := PresentedGroup (relSet (rels rules goal))

private theorem rel_trivial (r : Word (Gens d rules.length)) (hr : r ∈ rels rules goal) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) r = 1 := by
  rw [evalW_of]
  exact mk_relator_eq_one hr

private theorem pg_trans_comm : Pairwise fun i j : Fin d =>
    Commute (PresentedGroup.of (gTrans (n := rules.length) i) : Pres rules goal)
      (PresentedGroup.of (gTrans j)) := by
  have h (i j : Fin d) (hij : i < j) :
      Commute (PresentedGroup.of (gTrans (n := rules.length) i) : Pres rules goal)
        (PresentedGroup.of (gTrans j)) := by
    have hmem : relTrans rules.length i j ∈ rels rules goal := by
      unfold rels
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_map.mpr ⟨j, by simp [hij], rfl⟩⟩
    simpa only [relTrans, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one] using
      rel_trivial rules goal _ hmem
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim (h i j) fun hji => (h j i hji).symm

noncomputable def presBase : Base d →* Pres rules goal :=
  lift (PresentedGroup.of (gLabel d rules.length)) (transLift (fun i => PresentedGroup.of (gTrans i))
    (pg_trans_comm rules goal))

@[simp] theorem presBase_label_zero :
    presBase rules goal (label 0) = PresentedGroup.of (gLabel d rules.length) := by
  simp [presBase]

@[simp] theorem presBase_trans_basis (i : Fin d) :
    presBase rules goal (trans (basis i)) = PresentedGroup.of (gTrans i) := by
  simp [presBase, transLift_basis]

private theorem pres_evalTrans (p : Vec d) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) (transWord rules.length p) =
      presBase rules goal (trans p) :=
  evalW_transWord _ ((presBase rules goal).comp SemidirectProduct.inr) (presBase_trans_basis rules goal) p

private theorem pres_evalLabel (p : Vec d) :
    evalW (fun i => (PresentedGroup.of i : Pres rules goal)) (labelWord rules.length p) =
      presBase rules goal (label p) :=
  evalW_labelWord _ _ (presBase_label_zero rules goal) (presBase_trans_basis rules goal) p

private theorem rule_rel_in_rels (j : Fin rules.length) {w : Word (Gens d rules.length)}
    (h : w ∈ (List.finRange (rules.get j).rank).map (relBasis rules j) ++
      [relLabel rules j, relCentral j]) : w ∈ rels rules goal := by
  unfold rels
  apply List.mem_append_left
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, by simp, h⟩)

/-- All affine edge instances follow from the finitely many conjugation relations. -/
private theorem pres_rule (j : Fin rules.length) (p : Vec (rules.get j).rank) :
    let r := rules.get j
    let s : Pres rules goal := PresentedGroup.of (gRule d j)
    s * presBase rules goal (label (r.src.point p)) = presBase rules goal (label (r.dst.point p)) * s := by
  let r := rules.get j
  let s : Pres rules goal := PresentedGroup.of (gRule d j)
  have h : (MulAut.conj s).toMonoidHom.comp ((presBase rules goal).comp r.src.hom) =
      (presBase rules goal).comp r.dst.hom := by
    apply hom_ext
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Embedding.hom_label, Embedding.point_zero, mul_inv_eq_iff_eq_mul]
      have hv := rel_trivial rules goal (relLabel rules j)
        (rule_rel_in_rels rules goal j (List.mem_append_right _ (by simp)))
      simpa only [relLabel, evalW_conj_iff, pres_evalLabel] using hv
    · intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Embedding.hom_trans,
        mul_inv_eq_iff_eq_mul]
      have hv := rel_trivial rules goal _ (rule_rel_in_rels rules goal j
        (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
      simpa only [relBasis, evalW_conj_iff, pres_evalTrans] using hv
  have hs := DFunLike.congr_fun h (label p)
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Embedding.hom_label,
    mul_inv_eq_iff_eq_mul] using hs

private theorem query_iff_commute (p : Vec d) : IsTrivial (rels rules goal) (queryWord rules.length p) ↔
    Commute (PresentedGroup.of (gGoal d rules.length) : Pres rules goal) (presBase rules goal (label p)) := by
  rw [isTrivial_iff_mk, ← evalW_of, queryWord, evalW_conj_iff, pres_evalLabel]
  rfl

theorem trivial_of_connected {p : Vec d} (hp : Connected rules p goal) :
    IsTrivial (rels rules goal) (queryWord rules.length p) := by
  let c : Pres rules goal := PresentedGroup.of (gGoal d rules.length)
  have congrConn : ∀ {x y}, Connected rules x y →
      (Commute c (presBase rules goal (label x)) ↔ Commute c (presBase rules goal (label y))) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨r, hr, v, rfl, rfl⟩ := h
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hr
      have hr := pres_rule rules goal j v
      let s : Pres rules goal := PresentedGroup.of (gRule d j)
      have hc : Commute c s := by
        have hv := rel_trivial rules goal (relCentral j)
          (rule_rel_in_rels rules goal j (List.mem_append_right _ (by simp)))
        simpa only [relCentral, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one] using hv
      have he : presBase rules goal (label ((rules.get j).dst.point v)) =
          s * presBase rules goal (label ((rules.get j).src.point v)) * s⁻¹ := by
        rw [hr, mul_inv_cancel_right]
      rw [he]
      exact ⟨fun h => (hc.mul_right h).mul_right hc.inv_right, fun h => by
        have hh := (hc.inv_right.mul_right h).mul_right hc
        simpa only [← mul_assoc, inv_mul_cancel_left, inv_mul_cancel_right, inv_mul_cancel, one_mul, mul_one] using hh⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply (query_iff_commute rules goal p).2
  apply (congrConn hp).2
  apply (query_iff_commute rules goal goal).1
  rw [isTrivial_iff_mk]
  exact mk_relator_eq_one (by simp [rels])

/-! ### A model for the reverse direction -/

noncomputable def Rule.datum (r : Rule d) : HNNData (Base d) :=
  ⟨r.src.hom.range, r.dst.hom.range,
    (MonoidHom.ofInjective r.src.hom_inj).symm.trans (MonoidHom.ofInjective r.dst.hom_inj)⟩

theorem Rule.datum_apply (r : Rule d) (g : Base r.rank) (h : r.src.hom g ∈ r.datum.H) :
    (r.datum.φ ⟨r.src.hom g, h⟩ : Base d) = r.dst.hom g := by
  have e : (⟨r.src.hom g, h⟩ : r.datum.H) = MonoidHom.ofInjective r.src.hom_inj g := Subtype.ext rfl
  rw [e]
  change ((MonoidHom.ofInjective r.dst.hom_inj)
    ((MonoidHom.ofInjective r.src.hom_inj).symm ((MonoidHom.ofInjective r.src.hom_inj) g)) : Base d) = _
  rw [MulEquiv.symm_apply_apply, MonoidHom.ofInjective_apply]

noncomputable def stepsTower : Tower (Base d) := tower _ (rules.map Rule.datum)

private theorem stepsTower_rel (j : Fin rules.length) (g : Base (rules.get j).rank) :
    let r := rules.get j
    (stepsTower rules).letter j * (stepsTower rules).emb (r.src.hom g) =
      (stepsTower rules).emb (r.dst.hom g) * (stepsTower rules).letter j := by
  let data := rules.map Rule.datum
  have hj : j.val < data.length := by simp [data]
  have hd : data[j.val] = (rules.get j).datum := by simp [data]
  have key : ∀ (a : HNNData (Base d)), data[j.val] = a → ∀ h : a.H,
      (stepsTower rules).letter j * (stepsTower rules).emb h =
        (stepsTower rules).emb (a.φ h) * (stepsTower rules).letter j := by
    rintro a rfl h
    exact tower_letter_rel data j hj h
  have hg := key _ hd ⟨(rules.get j).src.hom g, ⟨g, rfl⟩⟩
  rwa [Rule.datum_apply] at hg

noncomputable def marked : Subgroup (stepsTower rules).P := Subgroup.closure
  ({(stepsTower rules).emb (label goal)} ∪ {x | x ∈ (stepsTower rules).letters})

abbrev Model := HNNExtension (stepsTower rules).P (marked rules goal) (marked rules goal) (MulEquiv.refl _)

noncomputable def modelBase : Base d →* Model rules goal := HNNExtension.of.comp (stepsTower rules).emb

noncomputable def modelGens : Fin (Gens d rules.length) → Model rules goal := genAssign
  (fun i => modelBase rules goal (trans (basis i))) (modelBase rules goal (label 0))
  (fun j => HNNExtension.of ((stepsTower rules).letter j)) HNNExtension.t

private theorem model_evalTrans (p : Vec d) :
    evalW (modelGens rules goal) (transWord rules.length p) = modelBase rules goal (trans p) :=
  evalW_transWord _ ((modelBase rules goal).comp SemidirectProduct.inr) (by simp [modelGens, trans]) p

private theorem model_evalLabel (p : Vec d) :
    evalW (modelGens rules goal) (labelWord rules.length p) = modelBase rules goal (label p) :=
  evalW_labelWord _ _ (by simp [modelGens]) (by simp [modelGens]) p

private theorem model_rule (j : Fin rules.length) (g : Base (rules.get j).rank) :
    (modelGens rules goal (gRule d j)) * modelBase rules goal ((rules.get j).src.hom g) =
      modelBase rules goal ((rules.get j).dst.hom g) * modelGens rules goal (gRule d j) := by
  simpa only [modelGens, genAssign_rule, modelBase, MonoidHom.comp_apply, map_mul] using
    congrArg (HNNExtension.of : (stepsTower rules).P →* Model rules goal) (stepsTower_rel rules j g)

private theorem model_query (p : Vec d) :
    evalW (modelGens rules goal) (queryWord rules.length p) = 1 ↔
      (stepsTower rules).emb (label p) ∈ marked rules goal := by
  rw [queryWord, evalW_conj_iff, model_evalLabel]
  simpa only [modelGens, genAssign_goal, modelBase, MonoidHom.comp_apply] using
    t_comm_iff (marked rules goal) ((stepsTower rules).emb (label p))

private theorem model_relators (w : Word (Gens d rules.length)) (hw : w ∈ rels rules goal) :
    evalW (modelGens rules goal) w = 1 := by
  unfold rels at hw
  rcases List.mem_append.mp hw with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, -, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp h
      have hcomm := (commute_trans (basis i) (basis j)).map (modelBase rules goal)
      simpa only [relTrans, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one, modelGens,
        genAssign_trans] using hcomm.eq
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp h
      rcases List.mem_append.mp hj with h | h
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
        simpa only [relBasis, evalW_conj_iff, model_evalTrans, Embedding.hom_trans] using
          model_rule rules goal j (trans (basis i))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl
        · simpa only [relLabel, evalW_conj_iff, model_evalLabel, Embedding.hom_label,
            Embedding.point_zero] using model_rule rules goal j (label 0)
        · have hmem : (stepsTower rules).letter j ∈ marked rules goal :=
            Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by
              rw [stepsTower, tower_letters_length, List.length_map]; exact j.isLt)))
          simpa only [relCentral, evalW_conj_iff, evalW_cons, evalW_nil, cond_true, mul_one, modelGens,
            genAssign_goal, genAssign_rule] using (t_comm_iff (marked rules goal) _).2 hmem
  · rw [List.mem_singleton.mp h, model_query]
    exact Subgroup.subset_closure (Or.inl rfl)

/-- Labels in a subset of the lattice generate a subgroup of the base group. -/
private def labels {d : ℕ} (S : Set (Vec d)) : Subgroup (Base d) :=
  (Subgroup.closure (FreeGroup.of '' S)).map SemidirectProduct.inl

private theorem label_mem {S : Set (Vec d)} {p : Vec d} : label p ∈ labels S ↔ p ∈ S := by
  classical
  refine ⟨?_, fun hp => ⟨_, Subgroup.subset_closure ⟨p, hp, rfl⟩, rfl⟩⟩
  rintro ⟨w, hw, he⟩
  change SemidirectProduct.inl w = SemidirectProduct.inl (FreeGroup.of p) at he
  have hw' : w = FreeGroup.of p := congrArg SemidirectProduct.left he
  rw [hw'] at hw
  by_contra hp
  let f : FreeGroup (Vec d) →* FreeGroup (Vec d) := FreeGroup.lift fun v => if v ∈ S then 1 else FreeGroup.of v
  have hle : Subgroup.closure (FreeGroup.of '' S) ≤ f.ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    simp [f, hv]
  have hker := hle hw
  simp [f, hp] at hker

/-- An embedding pulls back the subgroup generated by a set of labels to the subgroup on its preimage. -/
private theorem hom_mem_labels {e : ℕ} (f : Embedding d e) (S : Set (Vec e)) (g : Base d) :
    f.hom g ∈ labels S ↔ g ∈ labels (f.point ⁻¹' S) := by
  classical
  let mask (k : ℕ) (U : Set (Vec k)) : FreeGroup (Vec k) →* FreeGroup (Vec k) :=
    FreeGroup.lift fun p => if p ∈ U then FreeGroup.of p else 1
  have mask_iff {k : ℕ} (U : Set (Vec k)) (w : FreeGroup (Vec k)) :
      w ∈ Subgroup.closure (FreeGroup.of '' U) ↔ mask k U w = w := by
    refine ⟨?_, ?_⟩
    · have hle : Subgroup.closure (FreeGroup.of '' U) ≤
          MonoidHom.eqLocus (mask k U) (MonoidHom.id _) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨p, hp, rfl⟩
        change mask k U (FreeGroup.of p) = FreeGroup.of p
        simp [mask, hp]
      exact fun h => hle h
    · have mem : mask k U w ∈ Subgroup.closure (FreeGroup.of '' U) := by
        induction w using FreeGroup.induction_on with
        | C1 => simp
        | of p =>
          by_cases hp : p ∈ U
          · simpa [mask, hp] using (Subgroup.subset_closure ⟨p, hp, rfl⟩ : FreeGroup.of p ∈ Subgroup.closure (FreeGroup.of '' U))
          · simp [mask, hp]
        | inv_of p ih => rw [map_inv]; exact inv_mem ih
        | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
      intro h
      exact h ▸ mem
  have hm : (mask e S).comp (FreeGroup.map f.point) = (FreeGroup.map f.point).comp (mask d (f.point ⁻¹' S)) := by
    apply FreeGroup.ext_hom
    intro p
    by_cases hp : f.point p ∈ S <;> simp [mask, hp]
  have mem_iff {k : ℕ} (U : Set (Vec k)) (w : Base k) :
      w ∈ labels U ↔ w.right = 1 ∧ mask k U w.left = w.left := by
    rw [← mask_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨rfl, hx⟩
    · rintro ⟨hr, hl⟩
      exact ⟨w.left, hl, SemidirectProduct.ext rfl hr.symm⟩
  rw [mem_iff, mem_iff]
  change (f.linear.toMultiplicative g.right = 1 ∧
    mask e S (FreeGroup.map f.point g.left) = FreeGroup.map f.point g.left) ↔ _
  have ht : Function.Injective f.linear.toMultiplicative := f.inj
  have hmask := DFunLike.congr_fun hm g.left
  simp only [MonoidHom.comp_apply] at hmask
  rw [hmask, (FreeGroup.map_injective f.point_inj).eq_iff, ← map_one f.linear.toMultiplicative, ht.eq_iff]

theorem connected_of_trivial {p : Vec d} (hp : IsTrivial (rels rules goal) (queryWord rules.length p)) :
    Connected rules p goal := by
  let S : Set (Vec d) := {x | Connected rules x goal}
  have hmarked : marked rules goal ≤ (stepsTower rules).closure (labels S) := by
    rw [marked, Subgroup.closure_le]
    rintro x (rfl | hx)
    · exact Subgroup.subset_closure (Or.inl ⟨_, label_mem.mpr (Relation.EqvGen.refl _), rfl⟩)
    · exact Subgroup.subset_closure (Or.inr hx)
  have hgood : ∀ a ∈ rules.map Rule.datum, ∀ g : a.H, (g : Base d) ∈ labels S ↔ (a.φ g : Base d) ∈ labels S := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    rintro ⟨_, g, rfl⟩
    rw [Rule.datum_apply, hom_mem_labels, hom_mem_labels]
    have hpre : r.src.point ⁻¹' S = r.dst.point ⁻¹' S := by
      ext v
      have he := connected_rule hr v
      exact ⟨he.symm.trans, he.trans⟩
    rw [hpre]
  let f : Pres rules goal →* Model rules goal := PresentedGroup.toGroup (f := modelGens rules goal) (by
    rintro _ ⟨w, hw, rfl⟩
    rw [lift_mk_eq_evalW]
    exact model_relators rules goal w hw)
  have he := congrArg f ((isTrivial_iff_mk _ _).1 hp)
  rw [toGroup_mk, map_one] at he
  exact (label_mem (S := S) (p := p)).mp ((tower_good (rules.map Rule.datum) (labels S) hgood _).mp
    (hmarked ((model_query rules goal p).mp he)))

/-- An explicit presentation decides exactly the undirected reachability query. -/
theorem trivial_iff_connected (p : Vec d) :
    IsTrivial (rels rules goal) (queryWord rules.length p) ↔ Connected rules p goal :=
  ⟨connected_of_trivial rules goal, trivial_of_connected rules goal⟩

end WordProblem.AffineReach
