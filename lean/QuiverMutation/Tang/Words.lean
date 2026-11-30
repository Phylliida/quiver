import QuiverMutation.Tang.PingPong
import QuiverMutation.WordProblem.Defs

/-!
# Computable word data for the reflection normals (Track Q, milestone Q8, part 2)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §2–§3 (the set `𝒯`, the
list `g_1, …, g_m`, the commutator `w = [x, u]`). See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.8.5.

* Computable data on words: `substW` (`a_i ↦ t_i s_i`), `invW`, `commW u` (the word of `[x, subst u]`),
  `allGens`, `TW` (Tang's `𝒯`: generators, substituted relators, generator·relator), `gList = [] :: TW`,
  `mT`, `wmat` (the matrix of a word; uses `adj2`, not `Matrix.adjugate`), `vT` (the normals).
* Bridges: `mk_substW`, `mk_invW`, `mk_commW`, `wmat_eq_phi`, `det_wmat`, `wmat_gamma4`.
* `frameHyp_vT`: the normals satisfy `FrameHyp`; positions 0–3 of `gList` are the fixed words
  `[]`, `x`, `pad 0`, `pad 1`, which give the spanning condition.

The group commutator `⁅·, ·⁆` needs `open scoped commutatorElement`.
-/

namespace Tang

open Matrix
open scoped commutatorElement

/-! ### Computable word data -/

/-- Words on the generators of `F`. -/
abbrev GWord (k : ℕ) := List (Gen k × Bool)

/-- Substitution `a_i ↦ t_i s_i` on words. -/
def substW {k : ℕ} (u : WordProblem.Word k) : GWord k :=
  u.flatMap fun p => if p.2 then [(.t p.1, true), (.s p.1, true)] else [(.s p.1, false), (.t p.1, false)]

/-- The formal inverse of a word. -/
def invW {k : ℕ} (w : GWord k) : GWord k := (w.map fun q => (q.1, !q.2)).reverse

/-- The commutator word `[x, subst u] = x · subst u · x⁻¹ · (subst u)⁻¹`. -/
def commW {k : ℕ} (u : WordProblem.Word k) : GWord k :=
  [(.x, true)] ++ substW u ++ [(.x, false)] ++ invW (substW u)

/-- All generators, starting with `x, pad 0, pad 1`. -/
def allGens (k : ℕ) : List (Gen k) :=
  [.x, .pad 0, .pad 1] ++ (List.finRange k).flatMap fun i => [.t i, .s i]

/-- Tang's set `𝒯` as words: generators, substituted relators, and generator·relator. -/
def TW {k : ℕ} (rels : List (WordProblem.Word k)) : List (GWord k) :=
  (allGens k).map (fun q => [(q, true)]) ++ rels.map substW ++
    (allGens k).flatMap (fun q => (rels.map substW).map ((q, true) :: ·))

/-- The list `g_0 = 1, g_1, …` of reflection normals (as words). -/
def gList {k : ℕ} (rels : List (WordProblem.Word k)) : List (GWord k) := [] :: TW rels

/-- The number of reflection normals. -/
def mT {k : ℕ} (rels : List (WordProblem.Word k)) : ℕ := (gList rels).length

/-- The matrix of a letter. -/
def wletter {k : ℕ} (q : Gen k × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if q.2 then gmat q.1.idx else adj2 (gmat q.1.idx)

/-- The matrix of a word (computable). -/
def wmat {k : ℕ} (w : GWord k) : Matrix (Fin 2) (Fin 2) ℤ := (w.map wletter).prod

/-- The reflection normals `v_i = vec (g_i)`. -/
def vT {k : ℕ} (rels : List (WordProblem.Word k)) (i : Fin (mT rels)) : V4 → ℤ :=
  fun q => wmat ((gList rels).get i) q.1 q.2

/-- The substitution homomorphism `a_i ↦ t_i s_i`. -/
def subst (k : ℕ) : FreeGroup (Fin k) →* FreeGroup (Gen k) :=
  FreeGroup.lift fun i => FreeGroup.of (.t i) * FreeGroup.of (.s i)

/-! ### Bridge lemmas -/

lemma mk_false {α : Type*} (a : α) : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
  rw [show FreeGroup.of a = FreeGroup.mk [(a, true)] from rfl, FreeGroup.inv_mk]; rfl

lemma mk_cons {α : Type*} (p : α × Bool) (l : List (α × Bool)) :
    FreeGroup.mk (p :: l) = FreeGroup.mk [p] * FreeGroup.mk l := by
  rw [FreeGroup.mul_mk]; rfl

theorem mk_substW {k : ℕ} (u : WordProblem.Word k) :
    FreeGroup.mk (substW u) = subst k (FreeGroup.mk u) := by
  induction u with
  | nil => exact (map_one (subst k)).symm
  | cons p u ih =>
    rw [mk_cons p u, map_mul, ← ih]
    simp only [substW, List.flatMap_cons]
    rw [← FreeGroup.mul_mk]
    congr 1
    rcases p with ⟨i, b⟩
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [mk_false, map_inv, subst, FreeGroup.lift_apply_of, mk_cons, mk_false, mk_false,
        _root_.mul_inv_rev]
    · simp only [if_true]
      rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, subst, FreeGroup.lift_apply_of,
        mk_cons]
      rfl

theorem mk_invW {k : ℕ} (w : GWord k) : FreeGroup.mk (invW w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

theorem mk_commW {k : ℕ} (u : WordProblem.Word k) :
    FreeGroup.mk (commW u) = ⁅FreeGroup.of (Gen.x : Gen k), subst k (FreeGroup.mk u)⁆ := by
  rw [commutatorElement_def, commW, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    mk_invW, mk_substW, mk_false]
  rfl

lemma coe_phi_mk_single {k : ℕ} (q : Gen k × Bool) :
    ((phi k (FreeGroup.mk [q]) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      wletter q := by
  rcases q with ⟨g, b⟩
  cases b
  · rw [mk_false, map_inv, phi, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_inv,
      wletter, ← adj2_eq_adjugate]
    rfl
  · rw [show FreeGroup.mk [(g, true)] = FreeGroup.of g from rfl, phi, FreeGroup.lift_apply_of]
    rfl

theorem wmat_eq_phi {k : ℕ} (w : GWord k) :
    wmat w = ((phi k (FreeGroup.mk w) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : GWord k) = 1 from rfl, map_one]
    rfl
  | cons q w ih =>
    rw [mk_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, coe_phi_mk_single, ← ih]
    simp [wmat]

theorem det_wmat {k : ℕ} (w : GWord k) : (wmat w).det = 1 := by
  rw [wmat_eq_phi]; exact Matrix.SpecialLinearGroup.det_coe _

lemma wmat_append {k : ℕ} (w w' : GWord k) : wmat (w ++ w') = wmat w * wmat w' := by
  simp [wmat, List.prod_append]

lemma wmat_gamma4 {k : ℕ} (w : GWord k) :
    ((wmat w 0 0 : ℤ) : ZMod 4) = 1 ∧ ((wmat w 0 1 : ℤ) : ZMod 4) = 0 ∧
      ((wmat w 1 0 : ℤ) : ZMod 4) = 0 ∧ ((wmat w 1 1 : ℤ) : ZMod 4) = 1 := by
  rw [wmat_eq_phi]
  exact CongruenceSubgroup.Gamma_mem.1 (phi_mem_gamma4 k _)

/-! ### `FrameHyp` for the instance -/

lemma bil_self_vec (g : Matrix (Fin 2) (Fin 2) ℤ) :
    bil (fun q => g q.1 q.2) (fun q => g q.1 q.2) = 2 * g.det := by
  simp only [bil, det_fin_two]; ring

lemma mT_ge {k : ℕ} (rels : List (WordProblem.Word k)) : 4 ≤ mT rels := by
  simp only [mT, gList, TW, allGens, List.length_cons, List.length_append, List.length_map]
  omega

lemma gList_head {k : ℕ} (rels : List (WordProblem.Word k)) :
    ∃ L, gList rels = [] :: [(.x, true)] :: [(.pad 0, true)] :: [(.pad 1, true)] :: L :=
  ⟨_, rfl⟩

lemma vT_small {k : ℕ} (rels : List (WordProblem.Word k)) :
    vT rels ⟨0, by have := mT_ge rels; omega⟩ = (fun q => (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) ∧
    vT rels ⟨1, by have := mT_ge rels; omega⟩ = (fun q => gmat 1 q.1 q.2) ∧
    vT rels ⟨2, by have := mT_ge rels; omega⟩ = (fun q => gmat 2 q.1 q.2) ∧
    vT rels ⟨3, by have := mT_ge rels; omega⟩ = (fun q => gmat 3 q.1 q.2) := by
  obtain ⟨L, hL⟩ := gList_head rels
  unfold vT
  simp only [List.get_eq_getElem]
  simp only [hL, List.getElem_cons_zero, List.getElem_cons_succ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext q <;> simp [wmat, wletter, Gen.idx]

theorem frameHyp_vT {k : ℕ} (rels : List (WordProblem.Word k)) : FrameHyp (mT rels) (vT rels) where
  two := by have := mT_ge rels; omega
  norm i := by
    unfold vT
    rw [bil_self_vec, det_wmat]; norm_num
  mod4 i j := by
    obtain ⟨a1, a2, a3, a4⟩ := wmat_gamma4 ((gList rels).get i)
    obtain ⟨b1, b2, b3, b4⟩ := wmat_gamma4 ((gList rels).get j)
    have h : ((bil (vT rels i) (vT rels j) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
      unfold bil vT
      push_cast
      rw [a1, a2, a3, a4, b1, b2, b3, b4]
      norm_num
    rw [ZMod.intCast_eq_intCast_iff'] at h
    simpa using h
  span z hz := by
    obtain ⟨h0, h1, h2, h3⟩ := vT_small rels
    have e0 := hz ⟨0, by have := mT_ge rels; omega⟩
    have e1 := hz ⟨1, by have := mT_ge rels; omega⟩
    have e2 := hz ⟨2, by have := mT_ge rels; omega⟩
    have e3 := hz ⟨3, by have := mT_ge rels; omega⟩
    rw [h0] at e0; rw [h1] at e1; rw [h2] at e2; rw [h3] at e3
    simp [bil, gmat] at e0 e1 e2 e3
    funext q
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega

end Tang
