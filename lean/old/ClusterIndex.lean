import QuiverMutation.ClusterMut
import QuiverMutation.FKChain
import QuiverMutation.Sizes

/-!
# Indices in the cluster category, and Lemma D

**Index data** (`IndexData`, a field of `ClusterModel` in `ClusterCat.lean`), literature facts about the cluster category `C = C_Q` with its
cluster structure (complements unique, [BMRRT, Thm 5.1]):
* `ind T X` is the index of `X` with respect to the cluster-tilting object `T` [Palu, §2.1],
  [DK, §1]: `[T_0] - [T_1]` for a triangle `T_1 → T_0 → X → ΣT_1` with `T_0, T_1 ∈ add T`, in
  coordinates with respect to the summands of `T`;
* `ind_self`: `ind_T T_i = [T_i]` [Palu, Lemma 2.1(3)];
* `quiv T` is the antisymmetric matrix `B(T)` of the quiver of `add T` (arrows `T_i → T_j` for the
  irreducible maps) [FK, §2.3, §6.1]; `quiv_mut`: `Q(μ_k T) = μ_k Q(T)` [BIRS, cluster structure
  (4)], which holds for cluster categories of acyclic quivers [FK, §2.3; BIRS, §II.1];
* `quiv_proj`: `B(kQ) = -B⁰`: by [BMRRT, Prop. 1.7(d)] `Hom_C(P_i, P_j) = Hom_{kQ}(P_i, P_j)`, and an
  arrow `a → b` of `Q` (`b⁰_ab > 0`, our modules being representations of `Q`: `dim Ext¹(S_a, S_b) =
  b⁰_ab`, the Euler form is `companion B⁰`) gives the irreducible map `P_b → P_a`. (This is the
  convention of [FK, §6.2, Example]: there the quiver of `B(T)` for `T = kQ` is `Q` with
  `kQ`-modules representations of `Q^op`; here `Q^op` is the quiver of `B⁰`.)
* `ind_mut` is **[DK, Thm 3.1]**: for `T' = μ_k T` with exchange triangles `T_k^* → E → T_k → ΣT_k^*`
  and `T_k → E' → T_k^* → ΣT_k`, and `X` rigid, `ind_{T'} X = φ_±(ind_T X)` according to the sign
  of `[ind_T X : T_k]`, where `φ_+(T_k) = [E] - [T_k^*]`, `φ_-(T_k) = [E'] - [T_k^*]`; the
  multiplicity of `T_j` in `E` (resp. `E'`) is the number of arrows `T_j → T_k` (resp. `T_k → T_j`)
  of `Q(T)` [DK, §4, cluster structure (3)], [FK, Lemma 2.2(b)]. In coordinates this is `dkPhi`, the
  formula displayed in [DK, §3].
* `ind_proj`: with respect to `kQ = ⊕ P_i`, the index of a module `M` is `[P^0] - [P^1]` for its
  projective resolution `0 → P^1 → P^0 → M → 0` (a triangle `P^1 → P^0 → M → ΣP^1` of `D^b`, hence
  of `C`), so it has coordinates `U₀ᵀ[M]` (`U₀ᵀ[P_i] = e_i`); and `ind ΣP_i = -[P_i]`
  [Palu, Lemma 2.1(3)]. So `ind_{kQ} X = U₀ᵀ [X]` on the fundamental domain.

**Lemma D** (`lemmaD_of_index`): the right `χ₀`-dual basis of the `c`-vectors of `seedOf B⁰ ks`
is minus the classes of `ctOf ks`. Proof: `ctOf ks` is reached from `kQ` along `srcRound n ++ ks`
(the round takes `kQ` to `kQ[1]`, `foldl_srcRound_P`). By [DK, Thm 3.1] (`ind_backFrom`) the
index of its `k`-th summand with respect to `kQ` is `backFrom dkPhi (-B⁰) (srcRound n ++ ks) e_k`,
and by [FK, Thm 6.3(e)] this is `-gmat B⁰ ks e_k` (`backFrom_neg_round`); finally `ind_proj` and
`U₀ᵀ d_k = g_k`.

[BMRRT] A. Buan, R. Marsh, M. Reineke, I. Reiten, G. Todorov, *Tilting theory and cluster
combinatorics*, Adv. Math. 204 (2006) (`docs/papers/bmrrt-math0402054`).
[BIRS] A. Buan, O. Iyama, I. Reiten, J. Scott, *Cluster structures for 2-Calabi-Yau categories
and unipotent groups*, Compos. Math. 145 (2009).
[DK] R. Dehy, B. Keller, *On the combinatorics of rigid objects in 2-Calabi-Yau categories*,
IMRN 2008 (`docs/papers/dehy-keller-0709.0882`, theorem `thm:index-transform`, §3–4).
[FK] C. Fu, B. Keller, Trans. AMS 362 (2010) (`docs/papers/fu-keller-0710.3152`).
[Palu] Y. Palu, *Cluster characters for 2-Calabi-Yau triangulated categories*, Ann. Inst. Fourier
58 (2008) (`docs/papers/palu-math0703540`, Lemma `lem:ppties`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

lemma dkPhi_eq_gMut {b : Mat n} (hb : IsSkew b) (k : Fin n) (g : Vec n) :
    dkPhi b k g = gMut b k g := by
  ext j
  unfold dkPhi gMut
  by_cases hj : j = k
  · simp [hj]
  · rw [if_neg hj, if_neg hj]
    by_cases hg : 0 ≤ g k
    · rw [if_pos hg, min_eq_right hg]; ring
    · rw [if_neg hg, min_eq_left (by omega), hb j k]
      have : pos (-b j k) = pos (b j k) - b j k := by unfold pos; omega
      rw [this]; ring

lemma backFrom_dkPhi {B : Mat n} (hB : IsSkew B) (p : List (Fin n)) (v : Vec n) :
    backFrom dkPhi B p v = backFrom gMut B p v := by
  induction p generalizing B with
  | nil => rfl
  | cons k p ih =>
    simp only [backFrom]
    rw [ih (mutate_isSkew hB), dkPhi_eq_gMut (mutate_isSkew hB)]

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

/-! ### The cluster-tilting object `kQ` and the round -/

lemma hom_P_sh_P (a b : Fin n) : D.hom (D.P a) (D.sh (D.P b)) = 0 := by
  rw [D.serre]
  have hI := D.T_shmod 1 a le_rfl
  simp only [zpow_one] at hI
  have e : D.tau (D.P a) = (D.sh ^ (-1 : ℤ)) (D.sh (D.tau (D.P a))) := by
    simp [_root_.zpow_neg, zpow_one]
  rw [e]
  exact D.hom_mod_vanish _ _ (-1) (D.P_mod b) hI (by norm_num) (by norm_num)

lemma hom_P_P (a b : Fin n) : (D.hom (D.P a) (D.P b) : ℤ) = projClass B0 b a := by
  have h := D.euler (D.P a) (D.P b) (D.P_mod a) (D.P_mod b)
  rw [D.cls_P, D.cls_P, bil_projClass, hom_P_sh_P] at h
  simp at h; exact h.symm

lemma projClass_lt {a b : Fin n} (h : a < b) : projClass B0 b a = 0 := by
  simp only [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact companionInv_lower B0 h

lemma projClass_self (a : Fin n) : projClass B0 a a = 1 := by
  simp only [projClass, mulVec, dotProduct, transpose_apply, simple, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact companionInv_diag B0 a

lemma sh_P_ne_P (a b : Fin n) : D.sh (D.P a) ≠ D.P b := by
  intro h
  have h1 := congrArg D.cls h
  rw [D.cls_sh, D.cls_P, D.cls_P] at h1
  have h2 := congrFun h1 a
  have h3 := D.cls_mod_nonneg _ (D.P_mod b)
  rw [D.cls_P] at h3
  have := h3 a
  simp only [Pi.neg_apply, projClass_self] at h2
  omega

lemma extC_comm (X Y : D.Obj) : D.extC X Y = D.extC Y X := by
  unfold extC; ring

/-- `kQ` is cluster-tilting. -/
theorem isCT_P : D.IsCT D.P where
  fd i := Or.inl (D.P_mod i)
  inj := D.P_injective
  rigid i j := by simp only [extC, hom_P_sh_P, add_zero]

/-- The cluster-tilting object after mutating `kQ` at `0, …, m-1`: `P_i[1]` for `i < m`. -/
def roundCT (D : DerivedModel B0) (m : ℕ) : Fin n → D.Obj := fun i =>
  if (i : ℕ) < m then D.sh (D.P i) else D.P i

theorem isCT_roundCT (m : ℕ) : D.IsCT (D.roundCT m) where
  fd i := by
    unfold roundCT; split_ifs
    · exact Or.inr ⟨i, rfl⟩
    · exact Or.inl (D.P_mod i)
  inj a b h := by
    unfold roundCT at h
    split_ifs at h with ha hb hb
    · exact D.P_injective (D.sh.injective h)
    · exact absurd h (sh_P_ne_P a b)
    · exact absurd h.symm (sh_P_ne_P b a)
    · exact D.P_injective h
  rigid a b := by
    have hsh2 : ∀ X, D.sh (D.sh X) = (D.sh ^ (2 : ℤ)) X := fun X => by
      rw [zpow_two, Equiv.Perm.mul_apply]
    have mixed : ∀ a b : Fin n, (a : ℕ) < m → ¬ (b : ℕ) < m →
        D.extC (D.sh (D.P a)) (D.P b) = 0 := by
      intro a b ha hb
      unfold extC
      rw [D.hom_sh, hsh2, D.hom_mod_vanish _ _ 2 (D.P_mod b) (D.P_mod a) (by norm_num)
        (by norm_num), add_zero]
      have := hom_P_P (D := D) a b
      rw [projClass_lt (Fin.lt_def.2 (by omega))] at this
      exact_mod_cast this
    unfold roundCT
    split_ifs with ha hb hb
    · unfold extC; simp only [D.hom_sh, hom_P_sh_P, add_zero]
    · exact mixed a b ha hb
    · rw [extC_comm]; exact mixed b a hb ha
    · unfold extC; simp only [hom_P_sh_P, add_zero]

lemma mutCT_roundCT (hc : D.ComplementUnique) {m : ℕ} (hm : m < n) :
    (mutCT hc ⟨D.roundCT m, isCT_roundCT m⟩ ⟨m, hm⟩).1 = D.roundCT (m + 1) := by
  have hupd : Function.update (D.roundCT m) ⟨m, hm⟩ (D.sh (D.P ⟨m, hm⟩)) = D.roundCT (m + 1) := by
    funext i
    by_cases hi : i = ⟨m, hm⟩
    · subst hi; simp [roundCT]
    · rw [Function.update_of_ne hi]
      have : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
      simp only [roundCT]
      split_ifs <;> first | rfl | omega
  rw [mutCT_eq hc _ ⟨m, hm⟩ (Or.inr ⟨_, rfl⟩) ?_ (by rw [hupd]; exact isCT_roundCT (m + 1)), hupd]
  simp only [roundCT, lt_irrefl, if_false]
  exact sh_P_ne_P _ _

lemma foldl_srcPrefix_P (hc : D.ComplementUnique) :
    ∀ m, m ≤ n → (srcPrefix n m).foldl (mutCT hc) ⟨D.P, isCT_P⟩ =
      ⟨D.roundCT m, isCT_roundCT m⟩ := by
  intro m
  induction m with
  | zero =>
    intro _; apply Subtype.ext; funext i; simp [srcPrefix, roundCT]
  | succ m ih =>
    intro hm1
    have hm : m < n := hm1
    rw [srcPrefix_succ hm, List.foldl_append, ih hm.le, List.foldl_cons, List.foldl_nil]
    exact Subtype.ext (mutCT_roundCT hc hm)

/-- **The round takes `kQ` to `kQ[1]`.** -/
theorem foldl_srcRound_P (hc : D.ComplementUnique) :
    (srcRound n).foldl (mutCT hc) ⟨D.P, isCT_P⟩ = ⟨D.initCT, D.initCT_isCT⟩ := by
  rw [srcRound, foldl_srcPrefix_P hc n le_rfl]
  apply Subtype.ext; funext i; simp [roundCT, initCT, i.isLt]

/-! ### Lemma D -/

/-- **[DK, Thm 3.1] along a path**: `ind_{T_0} X = backFrom dkPhi B(T_0) p (ind_{T_p} X)`. -/
theorem ind_backFrom {hc : D.ComplementUnique} (I : IndexData D hc) :
    ∀ (p : List (Fin n)) (T0 : {T : Fin n → D.Obj // D.IsCT T}) (X : D.Obj), D.IsFD X →
      D.extC X X = 0 →
      I.ind T0.1 X = backFrom dkPhi (I.quiv T0.1) p (I.ind (p.foldl (mutCT hc) T0).1 X) := by
  intro p
  induction p with
  | nil => intro T0 X _ _; rfl
  | cons k p ih =>
    intro T0 X hX hXr
    rw [List.foldl_cons]
    have hih := ih (mutCT hc T0 k) X hX hXr
    rw [I.quiv_mut T0 k] at hih
    have h := I.ind_mut (mutCT hc T0 k) k X hX hXr
    rw [mutCT_mutCT, I.quiv_mut T0 k, hih] at h
    rw [h]; rfl

/-- **Lemma D** (writeup Lemma `dual`, strong form), from the index data. -/
theorem lemmaD_of_index {hc : D.ComplementUnique} (I : IndexData D hc) (hskew : IsSkew B0)
    (hup : UpperLabelled B0) (ks : List (Fin n)) (k : Fin n) :
    dvec B0 ks k = -D.cls ((ctOf hc ks).1 k) := by
  set H : {T : Fin n → D.Obj // D.IsCT T} := ⟨D.P, isCT_P⟩
  have hct : ctOf hc ks = (srcRound n ++ ks).foldl (mutCT hc) H := by
    rw [List.foldl_append, foldl_srcRound_P hc]; rfl
  set X := (ctOf hc ks).1 k
  have hX : D.IsFD X := (ctOf hc ks).2.fd k
  have hXr : D.extC X X = 0 := (ctOf hc ks).2.rigid k k
  have h1 := ind_backFrom I (srcRound n ++ ks) H X hX hXr
  rw [← hct, I.ind_self _ (ctOf hc ks).2 k] at h1
  change I.ind D.P X = backFrom dkPhi (I.quiv D.P) _ _ at h1
  rw [I.quiv_proj, backFrom_dkPhi (isSkew_neg hskew), backFrom_neg_round hskew hup ks k,
    I.ind_proj X hX] at h1
  apply companion_transpose_mulVec_injective B0
  rw [companion_transpose_mulVec_dvec, mulVec_neg, h1]
  ext i; simp [gvec]

/-- **Lemma D** in the cluster model: `d_k = -[ctOf ks k]`. Axioms: `fuKeller_gvec_mutation`,
`speyerThomas` (and the cluster model). -/
theorem ClusterModel.lemmaD (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (k : Fin n) : dvec B0 ks k = -D.cls ((ctOf C.complement ks).1 k) :=
  lemmaD_of_index C.idx hskew hup ks k

end DerivedModel

end QuiverMutation
