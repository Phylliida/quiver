import QuiverMutation.IceComp.Lattice

/-!
# The central extension: `N`-membership from `K`-membership (`ICEC-PROOF.md` Lemma 8.4 (a), (e))

`E = F/N`, `K = ⟨⟨R_J⟩⟩ ⊇ N`, and the images of `R_J` are central in `E` (`RJ_central`). A word `v ∈ K` is a
product of conjugates `∏ g_j r_j^{±1} g_j⁻¹` (an *expression* `e`); in `E` it equals `ψ(c(e))`, where `c(e)` is the
exponent vector and `ψ : ℤ^{R_J} → Z(E)`. Hence `v ∈ N ⟺ c(e) ∈ Λ := ker ψ`, a fixed subgroup of `ℤ^{R_J}` with a
primitive recursive membership test (`addSubgroup_dec`).

**`nmem_le_kmem`**: ask the oracle whether `v ∈ K`; if not, `v ∉ N`; if so, find an expression by unbounded
search (equality in `F` is tested through the faithful matrix representation) and test `c(e) ∈ Λ`.
-/

namespace IceComp

open QuiverMutation Tang

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- The number of relators of `J`. -/
abbrev nR : ℕ := (RJ R).length

/-- The `i`-th relator of `J`. -/
def rwJ (i : Fin (nR R)) : LW k := (RJ R).get i

/-- Expressions: `(g, i, ε)` stands for `g r_i^ε g⁻¹`. -/
abbrev Exs := List (LW k × Fin (nR R) × Bool)

/-- The word of one factor. -/
def exW (x : LW k × Fin (nR R) × Bool) : LW k :=
  x.1 ++ (if x.2.2 then rwJ R x.2.1 else invA (rwJ R x.2.1)) ++ invA x.1

/-- The word of an expression. -/
def prodE (e : Exs R) : LW k := e.flatMap (exW R)

/-- The exponent vector of an expression. -/
def cvec (e : Exs R) : Fin (nR R) → ℤ := (e.map fun x => bs x.2.2 • Pi.single x.2.1 (1 : ℤ)).sum

/-- The inverse expression. -/
def einv (e : Exs R) : Exs R := (e.map fun x => (x.1, x.2.1, !x.2.2)).reverse

variable {R}

lemma mk_exW_flip (x : LW k × Fin (nR R) × Bool) :
    FreeGroup.mk (exW R (x.1, x.2.1, !x.2.2)) = (FreeGroup.mk (exW R x))⁻¹ := by
  obtain ⟨g, i, b⟩ := x
  cases b <;> simp only [exW, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true, mk_append,
    mk_invA] <;> group

lemma mk_prodE_cons (x : LW k × Fin (nR R) × Bool) (e : Exs R) :
    FreeGroup.mk (prodE R (x :: e)) = FreeGroup.mk (exW R x) * FreeGroup.mk (prodE R e) := by
  rw [prodE, List.flatMap_cons, mk_append]; rfl

lemma mk_prodE_append (e e' : Exs R) :
    FreeGroup.mk (prodE R (e ++ e')) = FreeGroup.mk (prodE R e) * FreeGroup.mk (prodE R e') := by
  rw [prodE, List.flatMap_append, mk_append]; rfl

lemma mk_prodE_einv : ∀ e : Exs R, FreeGroup.mk (prodE R (einv R e)) = (FreeGroup.mk (prodE R e))⁻¹
  | [] => by simp [einv, prodE]
  | x :: e => by
    rw [einv, List.map_cons, List.reverse_cons, mk_prodE_append, ← einv, mk_prodE_einv e,
      mk_prodE_cons x e, mk_prodE_cons (x.1, x.2.1, !x.2.2) [],
      show FreeGroup.mk (prodE R []) = 1 from rfl, mul_one, mk_exW_flip, mul_inv_rev]

variable (R)

/-- Every element of `K` is the value of an expression. -/
theorem exists_expr {v : FreeGroup (Ltr k)} (hv : v ∈ KJ R) : ∃ e : Exs R, FreeGroup.mk (prodE R e) = v := by
  change v ∈ Subgroup.closure (Group.conjugatesOfSet (RJset R)) at hv
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ⟨r, hr, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨c, rfl⟩ := isConj_iff.1 hconj
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hr
    refine ⟨[(c.toWord, i, true)], ?_⟩
    simp [prodE, exW, rwJ, mk_append, mk_invA, FreeGroup.mk_toWord, mul_assoc]
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e, rfl⟩ := hx; obtain ⟨e', rfl⟩ := hy
    exact ⟨e ++ e', mk_prodE_append e e'⟩
  | inv x _ hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨einv R e, mk_prodE_einv e⟩

/-- `θ` is trivial in `J`. -/
lemma mkJ_theta (g : FreeGroup (Ltr k)) : mkJ R (thetaA g) = mkJ R g := by
  have : (QuotientGroup.mk' (KJ R)).comp thetaA = QuotientGroup.mk' (KJ R) := FreeGroup.ext_hom _ _ fun q => by
    simp only [MonoidHom.comp_apply, thetaA_of, QuotientGroup.mk'_apply, QuotientGroup.mk_inv]
    exact sJ_inv R q
  exact DFunLike.congr_fun this g

/-- `N ≤ K`. -/
theorem N_le_K : NsubJ (TL R) ≤ KJ R := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g, ⟨t, ht, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, ← mkJ_eq_one_iff, mkJ_mul, mkJ_theta]
  rcases List.mem_append.1 ht with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      exact sJ_sq R q
    · rw [mkJ_RJ R h, one_mul]
  · obtain ⟨q, -, h⟩ := List.mem_flatMap.1 h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    rw [mk_cons, mkJ_mul, mkJ_RJ R hr, mul_one]
    exact sJ_sq R q

/-! ### The homomorphism `ψ : ℤ^{R_J} → Z(E)` -/

/-- The quotient map `F → E`. -/
def mkE (g : FreeGroup (Ltr k)) : EQ R := QuotientGroup.mk g

/-- The centre of `E`. -/
abbrev ZE := Subgroup.center (EQ R)

instance : CommGroup (ZE R) :=
  { (Subgroup.center (EQ R)).toGroup with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 b.2 a) }

/-- The central element of a relator. -/
def zr (i : Fin (nR R)) : ZE R :=
  ⟨mkE R (FreeGroup.mk (rwJ R i)), RJ_central R (List.get_mem _ _)⟩

/-- `ψ`. -/
def psi : (Fin (nR R) → ℤ) →+ Additive (ZE R) where
  toFun c := ∑ i, c i • Additive.ofMul (zr R i)
  map_zero' := by simp
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]

lemma psi_single (b : ℤ) (i : Fin (nR R)) :
    psi R (b • Pi.single i (1 : ℤ)) = b • Additive.ofMul (zr R i) := by
  show ∑ j, (b • (Pi.single i (1 : ℤ) : Fin (nR R) → ℤ)) j • Additive.ofMul (zr R j) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

lemma central_conj {z : EQ R} (hz : z ∈ Subgroup.center (EQ R)) (g : EQ R) : g * z * g⁻¹ = z := by
  rw [Subgroup.mem_center_iff] at hz
  rw [hz g, mul_assoc, mul_inv_cancel, mul_one]

lemma mkE_exW (x : LW k × Fin (nR R) × Bool) :
    mkE R (FreeGroup.mk (exW R x)) =
      ((Additive.toMul (psi R (bs x.2.2 • Pi.single x.2.1 (1 : ℤ))) : ZE R) : EQ R) := by
  rw [psi_single, toMul_zsmul, toMul_ofMul]
  obtain ⟨g, i, b⟩ := x
  have hc := (zr R i).2
  have hc' := Subgroup.inv_mem _ hc
  cases b
  · simp only [exW, Bool.false_eq_true, if_false, mk_append, mk_invA, mkE, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, bs]
    rw [zpow_neg, zpow_one, Subgroup.coe_inv]
    exact central_conj R hc' _
  · simp only [exW, if_true, mk_append, mk_invA, mkE, QuotientGroup.mk_mul, QuotientGroup.mk_inv, bs]
    rw [zpow_one]
    exact central_conj R hc _

lemma cvec_cons (x : LW k × Fin (nR R) × Bool) (e : Exs R) :
    cvec R (x :: e) = bs x.2.2 • Pi.single x.2.1 (1 : ℤ) + cvec R e := by
  simp [cvec]

lemma mkE_prodE : ∀ e : Exs R,
    mkE R (FreeGroup.mk (prodE R e)) = ((Additive.toMul (psi R (cvec R e)) : ZE R) : EQ R)
  | [] => by
    show mkE R 1 = ((Additive.toMul (psi R 0) : ZE R) : EQ R)
    rw [map_zero, toMul_zero]; rfl
  | x :: e => by
    rw [mk_prodE_cons, mkE, QuotientGroup.mk_mul, ← mkE, ← mkE, mkE_exW, mkE_prodE e, cvec_cons, map_add,
      toMul_add, Subgroup.coe_mul]

/-- `v ∈ N ⟺ c(e) ∈ Λ` for any expression `e` of `v`. -/
theorem nmem_iff {w : LW k} {e : Exs R} (he : FreeGroup.mk (prodE R e) = FreeGroup.mk w) :
    FreeGroup.mk w ∈ NsubJ (TL R) ↔ cvec R e ∈ (psi R).ker := by
  rw [← QuotientGroup.eq_one_iff, ← he, show (QuotientGroup.mk (FreeGroup.mk (prodE R e)) : EQ R) =
    mkE R (FreeGroup.mk (prodE R e)) from rfl, mkE_prodE, AddMonoidHom.mem_ker, OneMemClass.coe_eq_one]
  exact ⟨fun h => by rw [← ofMul_toMul (psi R (cvec R e)), h]; rfl,
    fun h => by rw [h]; rfl⟩

end IceComp
