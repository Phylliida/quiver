import QuiverMutation.Gabriel.LeafDich
import QuiverMutation.FiniteType.Connect

/-!
# Classification: a connected quiver is Dynkin or has infinitely many indecomposables (GAB)

`classify`: a connected skew-symmetric quiver `B` either is an orientation of a simply-laced Dynkin diagram
(`IsDynOrient B`) or has, over every field, infinitely many indecomposables with pairwise distinct dimension
vectors (`InfType B`).

Proof by induction on the number of vertices, deleting a non-cut vertex
(`FiniteType.exists_relabel_connected_restrict`): the rest `H` is Dynkin (else done by extension by zero). The
new vertex `v` is then
* joined to some vertex by `≥ 2` arrows, or to two vertices of `H`: some arrow is not a bridge, and the Jordan
  family on the whole quiver gives infinite type (`jordan_multi`, `jordan_two_nbrs`);
* a leaf: by `leaf_dich` the quiver is Dynkin, or contains a Euclidean full subquiver, and the defect argument
  applies (`hasIndecSeq_of_embed`; the quiver is acyclic by `isAcyclic_addLeaf`).
-/

namespace QuiverMutation.Gabriel

open Matrix FiniteType ST

variable {n : ℕ}

/-- `B` is an orientation of a Dynkin diagram `X_n` (after relabelling). -/
def IsDynOrient (B : Mat n) : Prop :=
  ∃ X : DynkinFamily, X.Valid n ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j|

/-- Over every field, infinitely many indecomposables (pairwise distinct dimension vectors). -/
def InfType (B : Mat n) : Prop := ∀ (k : Type) [Field k], HasIndecSeq k B

lemma IsDynOrient.of_relabel {B : Mat n} (σ0 : Equiv.Perm (Fin n)) (h : IsDynOrient (relabel σ0 B)) :
    IsDynOrient B := by
  obtain ⟨X, hX, σ, hσ⟩ := h
  exact ⟨X, hX, σ.trans σ0, fun i j => hσ i j⟩

lemma InfType.of_submatrix {m : ℕ} {B : Mat n} {f : Fin m → Fin n} (hf : Function.Injective f)
    (h : InfType (B.submatrix f f)) : InfType B := fun k _ => (h k).of_submatrix hf

/-! ### Arrows -/

section Arrows

variable {m : ℕ} {C : Mat m}

lemma exists_arrow (hC : IsSkew C) {x y : Fin m} (h : C x y ≠ 0) :
    ∃ p : Arrow C, (p.1 = x ∧ p.2.1 = y) ∨ (p.1 = y ∧ p.2.1 = x) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : 0 < C y x := by rw [hC]; omega
    exact ⟨⟨y, x, ⟨0, by omega⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨⟨x, y, ⟨0, by omega⟩⟩, Or.inl ⟨rfl, rfl⟩⟩

lemma ndadj_of_arrow (d : Arrow C) {x y : Fin m} (p : Arrow C)
    (hp : (p.1 = x ∧ p.2.1 = y) ∨ (p.1 = y ∧ p.2.1 = x)) (hne : p ≠ d) : NDAdj C d x y :=
  ⟨p, hne, hp⟩

lemma ndadj_symm (d : Arrow C) {x y : Fin m} (h : NDAdj C d x y) : NDAdj C d y x := by
  obtain ⟨p, hp, h⟩ := h
  exact ⟨p, hp, h.symm⟩

lemma reach_symm (d : Arrow C) {x y : Fin m} (h : Relation.ReflTransGen (NDAdj C d) x y) :
    Relation.ReflTransGen (NDAdj C d) y x :=
  Relation.ReflTransGen.symmetric (fun _ _ => ndadj_symm d) h

/-- An arrow whose endpoints are not those of `d` is not `d`. -/
lemma arrow_ne {d p : Arrow C} (h : ¬ (p.1 = d.1 ∧ p.2.1 = d.2.1)) : p ≠ d := by
  rintro rfl; exact h ⟨rfl, rfl⟩

/-- **Two arrows between the same vertices**: Jordan family on the whole quiver. -/
theorem jordan_multi (hC : IsSkew C) (hconn : IsConnected C) {x y : Fin m} (hxy : 2 ≤ C x y)
    (k : Type) [Field k] : HasIndecSeq k C := by
  have h2 : 2 ≤ (C x y).toNat := by omega
  let d : Arrow C := ⟨x, y, ⟨0, by omega⟩⟩
  let e : Arrow C := ⟨x, y, ⟨1, by omega⟩⟩
  have hed : e ≠ d := by
    intro h
    simp only [e, d, Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h
    omega
  refine hasIndecSeq_jordan C d fun l => ?_
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) (hconn x l)
  obtain ⟨p, hp⟩ := exists_arrow hC hab
  by_cases hpd : p = d
  · refine ⟨e, hed, ?_⟩
    subst hpd
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  · exact ⟨p, hpd, hp⟩

end Arrows

/-! ### Extending a relabelling by the last vertex -/

/-- `σ` on `Fin n`, extended to `Fin (n+1)` by fixing the last vertex. -/
def extLast (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.lastCases (Fin.last n) (fun a => Fin.castSucc (σ a))
  invFun := Fin.lastCases (Fin.last n) (fun a => Fin.castSucc (σ.symm a))
  left_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast a => simp
  right_inv i := by
    induction i using Fin.lastCases with
    | last => simp
    | cast a => simp

@[simp] lemma extLast_last (σ : Equiv.Perm (Fin n)) : extLast σ (Fin.last n) = Fin.last n := by
  simp [extLast]

@[simp] lemma extLast_castSucc (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    extLast σ (Fin.castSucc a) = Fin.castSucc (σ a) := by
  simp [extLast]

lemma leafQ_cs_last (X : DynkinFamily) (u a : Fin n) :
    leafQ X n u (Fin.castSucc a) (Fin.last n) = if a = u then 1 else 0 := by
  simp [leafQ, Fin.ext_iff]

lemma leafQ_last_cs (X : DynkinFamily) (u b : Fin n) :
    leafQ X n u (Fin.last n) (Fin.castSucc b) = if b = u then -1 else 0 := by
  simp [leafQ, Fin.ext_iff]

lemma leafQ_last_last (X : DynkinFamily) (u : Fin n) : leafQ X n u (Fin.last n) (Fin.last n) = 0 := by
  simp [leafQ]

/-! ### Two neighbours of the new vertex -/

/-- **The new vertex has two neighbours in the connected rest**: Jordan family on the whole quiver. -/
theorem jordan_two_nbrs {B1 : Mat (n + 1)} (hB : IsSkew B1) (hH : IsConnected (dropLast B1))
    {a b : Fin n} (hab : a ≠ b) (ha : B1 (Fin.last n) (Fin.castSucc a) ≠ 0)
    (hb : B1 (Fin.last n) (Fin.castSucc b) ≠ 0) (k : Type) [Field k] : HasIndecSeq k B1 := by
  obtain ⟨d, hd⟩ := exists_arrow hB ha
  have hdlast : d.1 = Fin.last n ∨ d.2.1 = Fin.last n := by
    rcases hd with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  -- arrows inside `H` are not `d`
  have hH' : ∀ c c', Relation.ReflTransGen (NDAdj B1 d) (Fin.castSucc c) (Fin.castSucc c') := by
    intro c c'
    have := hH c c'
    induction this with
    | refl => exact .refl
    | tail _ hadj ih =>
      refine ih.tail ?_
      obtain ⟨p, hp⟩ := exists_arrow hB hadj
      refine ⟨p, arrow_ne fun h => ?_, hp⟩
      rcases hdlast with hl | hl <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      all_goals
        first
        | exact Fin.castSucc_ne_last _ (h1.symm.trans (h.1.trans hl))
        | exact Fin.castSucc_ne_last _ (h2.symm.trans (h.2.trans hl))
  -- the vertex `last` reaches everything
  have hlast_b : NDAdj B1 d (Fin.last n) (Fin.castSucc b) := by
    obtain ⟨p, hp⟩ := exists_arrow hB hb
    refine ⟨p, arrow_ne fun h => ?_, hp⟩
    have hcb : Fin.castSucc b ≠ Fin.castSucc a := fun h' => hab (Fin.castSucc_injective n h').symm
    rcases hd with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcb (h2.symm.trans (h.2.trans d2))
    · exact Fin.castSucc_ne_last _ (h1.symm.trans (h.1.trans d1))
    · exact Fin.castSucc_ne_last _ (h2.symm.trans (h.2.trans d2))
    · exact hcb (h1.symm.trans (h.1.trans d1))
  have hreach : ∀ l, Relation.ReflTransGen (NDAdj B1 d) (Fin.last n) l := by
    intro l
    induction l using Fin.lastCases with
    | last => exact .refl
    | cast c => exact Relation.ReflTransGen.head hlast_b (hH' b c)
  refine hasIndecSeq_jordan B1 d fun l => ?_
  rcases hd with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1]; exact hreach l
  · rw [h1]; exact (reach_symm d (hreach _)).trans (hreach l)

/-! ### The induction -/

lemma isDynOrient_one (B : Mat 1) (hB : IsSkew B) : IsDynOrient B := by
  refine ⟨.A, le_rfl, 1, fun i j => ?_⟩
  fin_cases i; fin_cases j
  have : B 0 0 = 0 := by have := hB 0 0; omega
  simp [this, DynkinFamily.quiver, FPSTData.dynA]

/-- **Classification**: a connected skew-symmetric quiver is an orientation of a Dynkin diagram, or it has
infinitely many indecomposables over every field. -/
theorem classify : ∀ (n : ℕ) (B : Mat (n + 1)), IsSkew B → IsConnected B → IsDynOrient B ∨ InfType B := by
  intro n
  induction n with
  | zero => intro B hB _; exact Or.inl (isDynOrient_one B hB)
  | succ n ih =>
    intro B hB hconn
    obtain ⟨σ0, hσ0⟩ := exists_relabel_connected_restrict hB hconn (by omega)
    set B1 := relabel σ0 B with hB1def
    have hB1 : IsSkew B1 := fun i j => hB _ _
    have hconn1 : IsConnected B1 := isConnected_relabel hconn σ0
    have hH : IsSkew (dropLast B1) := fun i j => hB1 _ _
    suffices h : IsDynOrient B1 ∨ InfType B1 by
      rcases h with h | h
      · exact Or.inl (h.of_relabel σ0)
      · exact Or.inr (InfType.of_submatrix σ0.injective h)
    rcases ih (dropLast B1) hH hσ0 with ⟨X, hX, σ, hσ⟩ | hinf
    swap
    · exact Or.inr (InfType.of_submatrix (Fin.castSucc_injective _) hinf)
    set r : Fin (n + 1) → ℤ := fun a => B1 (Fin.last (n + 1)) (Fin.castSucc a) with hr
    -- (b1) a multiple edge at the new vertex
    by_cases hmult : ∃ a, 2 ≤ |r a|
    · obtain ⟨a, ha⟩ := hmult
      right
      intro k _
      rcases le_or_gt 0 (r a) with h0 | h0
      · rw [abs_of_nonneg h0] at ha
        exact jordan_multi hB1 hconn1 ha k
      · rw [abs_of_neg h0] at ha
        exact jordan_multi hB1 hconn1 (x := Fin.castSucc a) (y := Fin.last (n + 1))
          (by rw [hB1]; simp only [hr] at ha; omega) k
    push Not at hmult
    -- (b2) two neighbours
    by_cases htwo : ∃ a b, a ≠ b ∧ r a ≠ 0 ∧ r b ≠ 0
    · obtain ⟨a, b, hab, ha, hb⟩ := htwo
      right
      intro k _
      exact jordan_two_nbrs hB1 hσ0 hab ha hb k
    push Not at htwo
    -- (b3) a leaf
    obtain ⟨u, hu⟩ : ∃ u, r u ≠ 0 := by
      have h := hconn1 (Fin.last (n + 1)) (Fin.castSucc 0)
      rcases Relation.ReflTransGen.cases_head h with h0 | ⟨y, hy, -⟩
      · exact absurd h0 (Fin.castSucc_ne_last 0).symm
      · induction y using Fin.lastCases with
        | last => exact absurd hy (by have := hB1 (Fin.last (n + 1)) (Fin.last (n + 1)); unfold Adj; omega)
        | cast c => exact ⟨c, hy⟩
    have hother : ∀ a, a ≠ u → r a = 0 := fun a ha => by
      by_contra h; exact hu (htwo a u ha h)
    have hu1 : |r u| = 1 := by
      have := hmult u
      have : r u ≠ 0 := hu
      rcases lt_or_gt_of_ne this with h | h
      · rw [abs_of_neg h]; rw [abs_of_neg h] at *; omega
      · rw [abs_of_pos h]; rw [abs_of_pos h] at *; omega
    -- acyclicity
    have hacH : IsAcyclic (dropLast B1) := isAcyclic_of_orientation hH hX σ hσ
    have hac : IsAcyclic B1 := isAcyclic_addLeaf hB1 hacH u hother
    -- the leaf quiver
    have hleaf : ∀ i j, |B1 (extLast σ i) (extLast σ j)| = |leafQ X (n + 1) (σ.symm u) i j| := by
      intro i j
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last =>
          rw [extLast_last, leafQ_last_last]
          have := hB1 (Fin.last (n + 1)) (Fin.last (n + 1)); simp; omega
        | cast b =>
          rw [extLast_last, extLast_castSucc, leafQ_last_cs]
          change |r (σ b)| = _
          by_cases hb : σ b = u
          · rw [hb, hu1, if_pos (by rw [← hb, Equiv.symm_apply_apply])]; simp
          · rw [hother _ hb, if_neg (fun h => hb (by rw [h, Equiv.apply_symm_apply]))]
      | cast a =>
        induction j using Fin.lastCases with
        | last =>
          rw [extLast_last, extLast_castSucc, leafQ_cs_last, hB1, abs_neg]
          change |r (σ a)| = _
          by_cases ha : σ a = u
          · rw [ha, hu1, if_pos (by rw [← ha, Equiv.symm_apply_apply])]; simp
          · rw [hother _ ha, if_neg (fun h => ha (by rw [h, Equiv.apply_symm_apply]))]
        | cast b =>
          rw [extLast_castSucc, extLast_castSucc, leafQ_castSucc]
          exact hσ a b
    rcases leaf_dich X (n + 1) hX (σ.symm u) with ⟨Y, hY, τ, hτ⟩ | ⟨m, hm, E, hE, f, hf, habs⟩
    · left
      exact ⟨Y, hY, τ.trans (extLast σ), fun i j => by
        rw [Equiv.trans_apply, Equiv.trans_apply, hleaf]; exact hτ i j⟩
    · right
      intro k _
      exact hasIndecSeq_of_embed hB1 hac hm hE ((extLast σ).injective.comp hf)
        (fun i j => by rw [habs]; exact (hleaf _ _).symm)

end QuiverMutation.Gabriel
