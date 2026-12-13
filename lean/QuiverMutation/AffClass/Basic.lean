import QuiverMutation.Gabriel.Classify
import QuiverMutation.CKFin.Graph
import QuiverMutation.FiniteType.DynkinPD

/-!
# AFFCLASS: basic tools for the Cartan form of a quiver

For a skew-symmetric `B : Mat n`, `cartan B` is the symmetric generalized Cartan matrix (`2` on the diagonal,
`-|b_ij|` off it). This file collects:

* `push f y`: the extension of `y : Vec m` along `f : Fin m → Fin n` (zero off the image), with
  `bil S (push f y) (push f z) = bil (S.submatrix f f) y z` (`bil_push`);
* `cartan_submatrix`, `cartan_congr_abs`: the Cartan matrix of a full subquiver, and of a quiver with the same
  weights;
* `posDef_submatrix`, `psd_submatrix`, `posDef_relabel_iff`: restriction and relabelling;
* `bil_push_one`: `bil (cartan B) (push f 1) (push f 1) = 2m − Σ_{i,j} |b_{f i, f j}|`;
* `two_mul_le_sum_abs`: a connected quiver on `n + 1` vertices has `Σ_{i,j} |b_ij| ≥ 2n` (edge count of a
  connected graph, with multiplicity);
* `sum_abs_split`: the edge sum splits into the part on the first `n` vertices and the last row.
-/

namespace QuiverMutation.AffClass

open Matrix FiniteType

variable {n m : ℕ}

/-! ### Extension by zero -/

/-- The extension of `y` along `f`: `(push f y) a = Σ_{f i = a} y i`. -/
def push (f : Fin m → Fin n) (y : Vec m) : Vec n := fun a => ∑ i, if f i = a then y i else 0

lemma push_apply_of_inj {f : Fin m → Fin n} (hf : Function.Injective f) (y : Vec m) (i : Fin m) :
    push f y (f i) = y i := by
  unfold push
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; rw [if_neg (fun h => hb (hf h))]
  · simp

lemma push_apply_of_notMem {f : Fin m → Fin n} (y : Vec m) {a : Fin n} (ha : ∀ i, f i ≠ a) :
    push f y a = 0 := by
  unfold push
  exact Finset.sum_eq_zero fun i _ => by rw [if_neg (ha i)]

lemma push_ne_zero {f : Fin m → Fin n} (hf : Function.Injective f) {y : Vec m} (hy : y ≠ 0) :
    push f y ≠ 0 := by
  intro h
  apply hy
  funext i
  have := congrFun h (f i)
  rwa [push_apply_of_inj hf] at this

/-- **Bilinear form of an extension by zero.** -/
lemma bil_push (S : Mat n) (f : Fin m → Fin n) (y z : Vec m) :
    bil S (push f y) (push f z) = bil (S.submatrix f f) y z := by
  rw [bil_eq_sum, bil_eq_sum]
  set G : Fin n → Fin n → Fin m → Fin m → ℤ :=
    fun a b i j => (if f i = a then y i else 0) * S a b * (if f j = b then z j else 0) with hG
  calc ∑ a, ∑ b, push f y a * S a b * push f z b = ∑ a, ∑ b, ∑ i, ∑ j, G a b i j := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [hG, push, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, G a b i j := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, ∑ a, ∑ b, G a b i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, y i * S.submatrix f f i j * z j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_eq_single (f i), Finset.sum_eq_single (f j)]
        · simp [hG]
        · intro b _ hb; simp [hG, Ne.symm hb]
        · simp
        · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [hG, Ne.symm ha]
        · simp


/-! ### Cartan matrices of full subquivers -/

lemma cartan_submatrix {f : Fin m → Fin n} (hf : Function.Injective f) (B : Mat n) :
    (cartan B).submatrix f f = cartan (B.submatrix f f) := by
  ext i j
  simp only [submatrix_apply, cartan]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (hf.ne h), if_neg h]

lemma cartan_congr_abs {B C : Mat n} (h : ∀ i j, |B i j| = |C i j|) : cartan B = cartan C := by
  ext i j; simp only [cartan, h]

lemma cartan_eq_sub {B : Mat n} (hB : IsSkew B) (i j : Fin n) :
    cartan B i j = (if i = j then 2 else 0) - |B i j| := by
  unfold cartan
  by_cases h : i = j
  · subst h; have := hB i i; rw [if_pos rfl, if_pos rfl]; rw [show B i i = 0 by omega]; simp
  · rw [if_neg h, if_neg h]; ring

lemma relabel_symm_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : relabel σ.symm (relabel σ B) = B := by
  ext i j; simp [relabel]

/-- Restriction of a positive definite Cartan form to a full subquiver. -/
lemma posDef_submatrix {B : Mat n} (hpd : FiniteType.PosDef (cartan B)) {f : Fin m → Fin n}
    (hf : Function.Injective f) : FiniteType.PosDef (cartan (B.submatrix f f)) := fun y hy => by
  rw [← cartan_submatrix hf, ← bil_push]; exact hpd _ (push_ne_zero hf hy)

/-- Restriction of a positive semidefinite Cartan form to a full subquiver. -/
lemma psd_submatrix {B : Mat n} (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan B) x x) {f : Fin m → Fin n}
    (hf : Function.Injective f) : ∀ y : Vec m, 0 ≤ bil (cartan (B.submatrix f f)) y y := fun y => by
  rw [← cartan_submatrix hf, ← bil_push]; exact hpsd _

lemma posDef_relabel_iff {B : Mat n} (σ : Equiv.Perm (Fin n)) :
    FiniteType.PosDef (cartan (relabel σ B)) ↔ FiniteType.PosDef (cartan B) := by
  constructor
  · intro h
    have := posDef_submatrix h σ.symm.injective
    rwa [show (relabel σ B).submatrix σ.symm σ.symm = relabel σ.symm (relabel σ B) from rfl,
      relabel_symm_relabel] at this
  · intro h; exact posDef_submatrix h σ.injective

lemma psd_relabel_iff {B : Mat n} (σ : Equiv.Perm (Fin n)) :
    (∀ x : Vec n, 0 ≤ bil (cartan (relabel σ B)) x x) ↔ ∀ x : Vec n, 0 ≤ bil (cartan B) x x := by
  constructor
  · intro h
    have := psd_submatrix h σ.symm.injective
    rwa [show (relabel σ B).submatrix σ.symm σ.symm = relabel σ.symm (relabel σ B) from rfl,
      relabel_symm_relabel] at this
  · intro h; exact psd_submatrix h σ.injective

/-! ### Indicator vectors and the edge count -/

/-- `bil (cartan B) 𝟙_S 𝟙_S = 2|S| − Σ_{i,j ∈ S} |b_ij|` for `S` the image of `f`. -/
lemma bil_push_one {B : Mat n} (hB : IsSkew B) {f : Fin m → Fin n} (hf : Function.Injective f) :
    bil (cartan B) (push f 1) (push f 1) = 2 * m - ∑ i, ∑ j, |B (f i) (f j)| := by
  rw [bil_push, cartan_submatrix hf, bil_eq_sum]
  have hC : IsSkew (B.submatrix f f) := fun i j => hB _ _
  simp only [Pi.one_apply, one_mul, mul_one, cartan_eq_sub hC, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    submatrix_apply]
  simp [mul_comm]

lemma sum_abs_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) :
    ∑ i, ∑ j, |relabel σ B i j| = ∑ i, ∑ j, |B i j| := by
  simp only [relabel, submatrix_apply]
  rw [Equiv.sum_comp σ (fun i => ∑ j, |B i (σ j)|)]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => |B i j|)

/-- The edge sum splits into the first `n` vertices and the last row. -/
lemma sum_abs_split {B : Mat (n + 1)} (hB : IsSkew B) :
    ∑ i, ∑ j, |B i j| = ∑ a, ∑ b, |dropLast B a b| + 2 * ∑ a, |B (Fin.last n) (Fin.castSucc a)| := by
  simp only [Fin.sum_univ_castSucc, dropLast, submatrix_apply, Finset.sum_add_distrib]
  have h1 : ∀ a, |B (Fin.castSucc a) (Fin.last n)| = |B (Fin.last n) (Fin.castSucc a)| := fun a => by
    rw [hB, abs_neg]
  have h2 : B (Fin.last n) (Fin.last n) = 0 := by have := hB (Fin.last n) (Fin.last n); omega
  simp only [h1, h2, abs_zero, add_zero]
  ring

/-- In a connected quiver on `n + 2` vertices the last vertex has a neighbour. -/
lemma exists_last_adj {B : Mat (n + 2)} (hB : IsSkew B) (hconn : IsConnected B) :
    ∃ a : Fin (n + 1), B (Fin.last (n + 1)) (Fin.castSucc a) ≠ 0 := by
  have h := hconn (Fin.last (n + 1)) (Fin.castSucc 0)
  rcases Relation.ReflTransGen.cases_head h with h0 | ⟨y, hy, -⟩
  · exact absurd h0 (Fin.castSucc_ne_last 0).symm
  · induction y using Fin.lastCases with
    | last => exact absurd hy (by have := hB (Fin.last (n + 1)) (Fin.last (n + 1)); unfold Adj; omega)
    | cast c => exact ⟨c, hy⟩

/-- **Edge count of a connected quiver**: on `n + 1` vertices, `Σ_{i,j} |b_ij| ≥ 2n`. -/
theorem two_mul_le_sum_abs : ∀ (n : ℕ) (B : Mat (n + 1)), IsSkew B → IsConnected B →
    2 * (n : ℤ) ≤ ∑ i, ∑ j, |B i j| := by
  intro n
  induction n with
  | zero => intro B _ _; simp only [CharP.cast_eq_zero, mul_zero]; positivity
  | succ n ih =>
    intro B hB hconn
    obtain ⟨σ0, hσ0⟩ := exists_relabel_connected_restrict hB hconn (by omega)
    set B1 := relabel σ0 B
    have hB1 : IsSkew B1 := fun i j => hB _ _
    have hconn1 : IsConnected B1 := isConnected_relabel hconn σ0
    rw [← sum_abs_relabel σ0 B, sum_abs_split hB1]
    have h1 := ih (dropLast B1) (fun i j => hB1 _ _) hσ0
    obtain ⟨a, ha⟩ := exists_last_adj hB1 hconn1
    have h2 : 1 ≤ ∑ a, |B1 (Fin.last (n + 1)) (Fin.castSucc a)| := by
      calc (1 : ℤ) ≤ |B1 (Fin.last (n + 1)) (Fin.castSucc a)| := Int.one_le_abs ha
        _ ≤ _ := Finset.single_le_sum (f := fun a => |B1 (Fin.last (n + 1)) (Fin.castSucc a)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    push_cast
    linarith

end QuiverMutation.AffClass
