import QuiverMutation.IceComp.Lower
import QuiverMutation.IceComp.Oracle
import QuiverMutation.Tang.REMutEquiv

/-!
# The lower bound `WP(P) ≤_T IceReach(f_P, B_P)` (`ICEC-PROOF.md` Theorem A, lower bound)

* `primrec_queries`: for fixed `P = (k, R)`, the query map `u ↦ queries R u` (the `2^m` targets
  `Base(o⁰ ⊙ τ(π), ev Z_u)` on `Fin (8m+1)`) is primitive recursive (`Z_u = φ(x) M_u φ(x)⁻¹ M_u⁻¹ X` with
  `M_u = φ(ι(u))` a left fold of `2×2` integer matrices over the word `u`).
* **`wp_le_iceReach`**: for every finite presentation `P = (k, R)`,
  `chiP (IsTrivial R) ≤ᵀ chiP (IceReach (Fin.last (8 m_P)) B_P)` (Mathlib's `TuringReducible`, `CEFam.chiP`).
-/

namespace IceComp

open Matrix Tang QuiverMutation

section Prim

variable {α σ : Type*} [Primcodable α] [Primcodable σ]

lemma primrec_finFun {n : ℕ} {f : α → Fin n → σ} (h : ∀ i, Primrec fun a => f a i) : Primrec f := by
  rw [Primrec.fin_curry]
  exact (Primrec.fin_curry₁.2 h).comp Primrec.snd Primrec.fst

lemma pr_ent {F : α → Mat 2} (hF : Primrec F) (i j : Fin 2) : Primrec fun a => F a i j :=
  primrec_mat_entry hF (Primrec.const i) (Primrec.const j)

lemma pr_of_ent {F : α → Mat 2} (h : ∀ i j, Primrec fun a => F a i j) : Primrec F :=
  primrec_finFun fun i => primrec_finFun fun j => h i j

lemma pr_mul {F G : α → Mat 2} (hF : Primrec F) (hG : Primrec G) : Primrec fun a => F a * G a := by
  refine pr_of_ent fun i j => ?_
  refine (((pr_ent hF i 0).int_mul (pr_ent hG 0 j)).int_add ((pr_ent hF i 1).int_mul (pr_ent hG 1 j))).of_eq
    fun a => ?_
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma pr_adj2 {F : α → Mat 2} (hF : Primrec F) : Primrec fun a => (adj2 (F a) : Mat 2) := by
  refine pr_of_ent fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact (pr_ent hF 1 1).of_eq fun a => rfl
  · exact (pr_ent hF 0 1).int_neg.of_eq fun a => rfl
  · exact (pr_ent hF 1 0).int_neg.of_eq fun a => rfl
  · exact (pr_ent hF 0 0).of_eq fun a => rfl

end Prim

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- The matrix of the image of a signed generator of `G`. -/
def Bl (p : Fin k × Bool) : Mat 2 := (Rk k).wmat (if p.2 then alw p.1 else invA (alw p.1))

/-- `M_u = φ(ι(u))` as a left fold. -/
def Mu (u : WordProblem.Word k) : Mat 2 := u.foldl (fun M p => M * Bl p) 1

lemma foldl_Bl (u : WordProblem.Word k) : ∀ M : Mat 2,
    u.foldl (fun M p => M * Bl p) M = M * (Rk k).wmat (subst u) := by
  induction u with
  | nil => intro M; simp [subst, RepJ.wmat]
  | cons p u ih =>
    intro M
    rw [List.foldl_cons, ih, show subst (p :: u) = (if p.2 then alw p.1 else invA (alw p.1)) ++ subst u from rfl,
      RepJ.wmat_append, Bl, Matrix.mul_assoc]

lemma Mu_eq (u : WordProblem.Word k) : Mu u = (Rk k).wmat (subst u) := by
  rw [Mu, foldl_Bl, Matrix.one_mul]

lemma Zu_eq (u : WordProblem.Word k) :
    Zu u = (Rk k).wmat (xw k) * Mu u * adj2 ((Rk k).wmat (xw k)) * adj2 (Mu u) * Xm := by
  rw [Zu, wu, commA, RepJ.wmat_append, RepJ.wmat_append, RepJ.wmat_append, RepJ.wmat_invA, RepJ.wmat_invA, Mu_eq]

lemma primrec_Mu : Primrec (Mu (k := k)) := by
  have hstep : Primrec₂ fun (_ : WordProblem.Word k) (s : Mat 2 × (Fin k × Bool)) => s.1 * Bl s.2 :=
    pr_mul (Primrec.fst.comp Primrec.snd) ((Primrec.dom_finite Bl).comp (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl Primrec.id (Primrec.const (1 : Mat 2)) hstep).of_eq fun u => rfl

lemma primrec_Zu : Primrec (Zu (k := k)) := by
  have hM := primrec_Mu (k := k)
  have h := pr_mul (pr_mul (pr_mul (pr_mul (Primrec.const ((Rk k).wmat (xw k) : Mat 2)) hM)
    (Primrec.const (adj2 ((Rk k).wmat (xw k)) : Mat 2))) (pr_adj2 hM)) (Primrec.const (Xm : Mat 2))
  exact h.of_eq fun u => (Zu_eq u).symm

lemma primrec_ev (j : Fin (mP R)) : Primrec fun u : WordProblem.Word k => evP R (vec2 (Zu u)) j := by
  have hZ := primrec_Zu (k := k)
  have h := ((((pr_ent hZ 0 0).int_mul (Primrec.const (nv R j (1, 1)))).int_sub
    ((pr_ent hZ 0 1).int_mul (Primrec.const (nv R j (1, 0))))).int_sub
    ((pr_ent hZ 1 0).int_mul (Primrec.const (nv R j (0, 1))))).int_add
    ((pr_ent hZ 1 1).int_mul (Primrec.const (nv R j (0, 0))))
  exact h.of_eq fun u => rfl

/-- Each target map is primitive recursive. -/
theorem primrec_tgt (π : Fin (mP R) → Bool) : Primrec (tgt R π) := by
  refine primrec_finFun fun i => primrec_finFun fun j => ?_
  show Primrec fun u => baseM (AP R) (LP R) (oπ (oP (mP R)) π) (evP R (vec2 (Zu u)))
    ((eqv (mP R)).symm i) ((eqv (mP R)).symm j)
  generalize (eqv (mP R)).symm i = p
  generalize (eqv (mP R)).symm j = q
  rcases p with _ | ⟨i1, a⟩ <;> rcases q with _ | ⟨j1, b⟩
  · exact Primrec.const 0
  · exact ((primrec_ev R j1).int_mul (Primrec.const (uu b))).of_eq fun u => rfl
  · exact ((primrec_ev R i1).int_mul (Primrec.const (uu a))).int_neg.of_eq fun u => rfl
  · exact Primrec.const _

/-- The query map is primitive recursive. -/
theorem primrec_queries : Primrec (queries R) := by
  show Primrec fun u => (allBits (mP R)).map fun π => tgt R π u
  generalize allBits (mP R) = l
  induction l with
  | nil => exact Primrec.const []
  | cons π l ih => exact (Primrec.list_cons.comp (primrec_tgt R π) ih).of_eq fun u => rfl

/-- **Theorem A, lower bound** (`ICEC-PROOF.md` §9): for every finite presentation `P = (k, R)` the word problem of
`P` is Turing reducible to the labelled one-frozen-vertex orbit of `B_P` (frozen index `8 m_P`, the last one, all
other indices mutable, arbitrary target). -/
theorem wp_le_iceReach (k : ℕ) (R : List (WordProblem.Word k)) :
    TuringReducible (CEFam.chiP (WordProblem.IsTrivial R))
      (CEFam.chiP (IceSlice.IceReach (Fin.last (8 * mP R)) (BP R))) :=
  turing_of_or (primrec_queries R) (trivial_iff_reach R)

end IceComp
