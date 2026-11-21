import QuiverMutation.LeftEnd
import QuiverMutation.ClusterStab
import Mathlib.Data.Fin.Tuple.Sort
import QuiverMutation.Sizes

/-!
# Lemma D at the roots of a partial source round

The root `r_j` is the seed reached from the initial seed by the first `j` mutations of the source
round (`srcPrefix n j`); its exchange matrix `R_j` is `B⁰` with the arrows between `{0, …, j-1}` and
the rest reversed, and its cluster-tilting object is `Σ_j[1]` for the section
`Σ_j = {τP_b : b < j} ∪ {P_b : b ≥ j}`. We prove Lemma D for the pattern rooted at `r_j`:
the right `χ₀`-dual basis of the `c`-vectors relative to `r_j` (as classes in `K₀`, via the
`C`-matrix `Γ_j` of `r_j`) is minus the classes of the lifts of the cluster-tilting object to the
fundamental domain of `Σ_j`. These lifts differ from the lifts to `mod H ∨ H[1]` only at
`P_b[1]` (`b < j`), which lifts to `τP_b`. The induction on `j` uses the left-end formula
(`LeftEnd.lean`); all its hypotheses come from Lemma D at `r_j` and from relabelling.

This file: relabelling of seeds, and the hypotheses of the left-end formula at acyclic roots.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Relabelling seeds -/

/-- Relabelling commutes with seeds. -/
lemma seedOf_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) (ks : List (Fin n)) :
    seedOf (relabel σ B) (ks.map σ.symm) =
      ⟨relabel σ (seedOf B ks).B, relabel σ (seedOf B ks).C⟩ := by
  induction ks using List.reverseRecOn with
  | nil =>
    simp only [List.map_nil, seedOf, List.foldl_nil]
    congr 1
    ext i j; simp [relabel, one_apply, σ.injective.eq_iff]
  | append_singleton ks k ih =>
    rw [List.map_append, List.map_singleton, seedOf_append_singleton, seedOf_append_singleton, ih]
    simp only [Seed.mutate]
    congr 1
    · rw [show (σ.symm k) = σ.symm k from rfl, ← relabel_mutate σ (σ.symm k), Equiv.apply_symm_apply]
    · ext i j
      simp only [relabel_apply, Equiv.apply_symm_apply]
      by_cases hj : j = σ.symm k
      · rw [if_pos hj, if_pos (by rw [hj, Equiv.apply_symm_apply])]
      · rw [if_neg hj, if_neg (fun h => hj (by rw [← h, Equiv.symm_apply_apply]))]

lemma relabel_mul (σ : Equiv.Perm (Fin n)) (X Y : Mat n) :
    relabel σ (X * Y) = relabel σ X * relabel σ Y := by
  simp only [relabel]; exact (Matrix.submatrix_mul_equiv X Y σ σ σ).symm

lemma relabel_transpose (σ : Equiv.Perm (Fin n)) (X : Mat n) :
    relabel σ Xᵀ = (relabel σ X)ᵀ := by
  ext i j; rfl

lemma relabel_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (relabel σ) := by
  intro X Y h
  ext i j
  have := congrFun (congrFun h (σ.symm i)) (σ.symm j)
  simpa [relabel] using this

/-- Sign-coherence of `c`-vectors for an acyclic root (relabelled to be upper labelled). -/
lemma cvec_signCoherent_of_relabel {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) (a : Fin n) :
    (∀ i, 0 ≤ (seedOf B ks).C i a) ∨ ∀ i, (seedOf B ks).C i a ≤ 0 := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  have h := cvec_signCoherent hBs hup (ks.map σ.symm) (σ.symm a)
  rw [seedOf_relabel] at h
  rcases h with h | h
  · left; intro i; have := h (σ.symm i); simpa [Seed.cvec, relabel] using this
  · right; intro i; have := h (σ.symm i); simpa [Seed.cvec, relabel] using this

/-- The exchange formula `B_t = C_tᵀ B C_t` for an acyclic root. -/
lemma exchange_of_relabel {B : Mat n} (hB : IsSkew B) {σ : Equiv.Perm (Fin n)}
    (hup : UpperLabelled (relabel σ B)) (ks : List (Fin n)) :
    (seedOf B ks).B = (seedOf B ks).Cᵀ * B * (seedOf B ks).C := by
  have hBs : IsSkew (relabel σ B) := fun i j => hB (σ i) (σ j)
  have h := exchange_eq_cT_mul_mul_c (relabel σ B) hBs hup (ks.map σ.symm)
  rw [seedOf_relabel] at h
  simp only at h
  apply relabel_injective σ
  rw [h, relabel_mul, relabel_mul, relabel_transpose]

/-- Upper labelling by sorting along an injective key compatible with the arrows. -/
lemma upper_of_key {B : Mat n} (key : Fin n → ℕ) (hinj : Function.Injective key)
    (h : ∀ v w, key v < key w → 0 ≤ B v w) : UpperLabelled (relabel (Tuple.sort key) B) := by
  intro a b hab
  have hmono := Tuple.monotone_sort key hab.le
  have hne : key (Tuple.sort key a) ≠ key (Tuple.sort key b) := fun he =>
    hab.ne ((Tuple.sort key).injective (hinj he))
  exact h _ _ (lt_of_le_of_ne hmono hne)

/-- The rotation key of the `j`-th root: `j, …, n-1, 0, …, j-1`. -/
def rotKey (j : ℕ) (v : Fin n) : ℕ := if (v : ℕ) < j then v + n else v

lemma rotKey_injective (j : ℕ) : Function.Injective (rotKey (n := n) j) := by
  intro v w h
  simp only [rotKey] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The `j`-th root matrix is acyclic: upper labelled in the rotated order. -/
lemma upper_rot {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j ≤ n) :
    UpperLabelled (relabel (Tuple.sort (rotKey j)) (seedOf B0 (srcPrefix n j)).B) := by
  rw [(srcPrefix_inv hskew hup j hj).1]
  refine upper_of_key _ (rotKey_injective j) fun v w hvw => ?_
  simp only [rotKey, flipSign] at hvw ⊢
  have hvw' : v ≠ w := fun h => by subst h; omega
  by_cases hv : (v : ℕ) < j <;> by_cases hw : (w : ℕ) < j <;>
    simp only [hv, hw, if_true, if_false] at hvw ⊢
  · have : v < w := Fin.lt_def.2 (by omega)
    have := hup v w this; nlinarith
  · omega
  · have hwv : w < v := Fin.lt_def.2 (by omega)
    have h1 := hup w v hwv; have h2 := hskew w v; have h3 := hskew v w; nlinarith
  · have : v < w := Fin.lt_def.2 (by omega)
    have := hup v w this; nlinarith

/-- The vertex `j` is a source of the `j`-th root. -/
lemma source_rot {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    (c : Fin n) : 0 ≤ (seedOf B0 (srcPrefix n j)).B ⟨j, hj⟩ c := by
  rw [(srcPrefix_inv hskew hup j hj.le).1]
  simp only [flipSign, lt_irrefl, if_false, one_mul]
  by_cases hc : (c : ℕ) < j
  · rw [if_pos hc]
    have hcj : c < ⟨j, hj⟩ := Fin.lt_def.2 hc
    have h1 := hup c ⟨j, hj⟩ hcj; have h2 := hskew c ⟨j, hj⟩; have h3 := hskew ⟨j, hj⟩ c
    linarith
  · rw [if_neg hc]
    rcases eq_or_lt_of_le (show (⟨j, hj⟩ : Fin n) ≤ c from Fin.le_def.2 (by simp; omega)) with h | h
    · subst h; have := hskew ⟨j, hj⟩ ⟨j, hj⟩; simp; omega
    · simpa using hup _ _ h

/-! ### `Hom(P_k, M) = (dim M)_k` -/

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

include D in
lemma hom_P_mod (hskew : IsSkew B0) (hup : UpperLabelled B0) {M : D.Obj} (hM : D.IsMod M)
    (k : Fin n) : (D.hom (D.P k) M : ℤ) = D.cls M k := by
  have he := D.euler (D.P k) M (D.P_mod k) hM
  rw [D.cls_P, bil_projClass] at he
  have hN : D.IsMod (D.sh (D.tau (D.P k))) := by
    have := D.T_shmod 1 k le_rfl; simpa using this
  have hv : D.hom (D.P k) (D.sh M) = 0 := by
    rw [D.serre]
    have := D.hom_mod_vanish M (D.sh (D.tau (D.P k))) (-1) hM hN (by norm_num) (by norm_num)
    simpa [_root_.zpow_neg, zpow_one] using this
  rw [he, hv]; simp

include D in
/-- `[τP_b] = -U₀⁻¹ e_b`. -/
lemma cls_tauP (hskew : IsSkew B0) (hup : UpperLabelled B0) (b : Fin n) :
    D.cls (D.tau (D.P b)) = -(companionInv B0 *ᵥ simple b) := by
  rw [D.cls_tau, D.cls_P]
  have hUΦ := companion_mul_coxeter hskew hup
  have hQU : companionInv B0 * companion B0 = 1 := companionInv_mul B0
  have e : companion B0 *ᵥ (-(coxeter B0 *ᵥ projClass B0 b)) = simple b := by
    rw [mulVec_neg, mulVec_mulVec, hUΦ, neg_mulVec, neg_neg, companion_transpose_mulVec_projClass]
  rw [← neg_neg (coxeter B0 *ᵥ projClass B0 b), ← e, mulVec_mulVec, hQU, one_mulVec]

/-- The lift to the fundamental domain of `Σ_j`: `P_b[1] ↦ τP_b` for `b < j`. -/
noncomputable def liftP (j : ℕ) (X : D.Obj) : D.Obj := by
  classical
  exact if h : ∃ b : Fin n, (b : ℕ) < j ∧ X = D.sh (D.P b) then D.tau (D.P h.choose) else X

lemma liftP_shP {j : ℕ} {b : Fin n} (hb : (b : ℕ) < j) : D.liftP j (D.sh (D.P b)) = D.tau (D.P b) := by
  have h : ∃ b' : Fin n, (b' : ℕ) < j ∧ D.sh (D.P b) = D.sh (D.P b') := ⟨b, hb, rfl⟩
  simp only [liftP, dif_pos h]
  have hc := h.choose_spec.2
  have hb : h.choose = b := (D.P_injective (D.sh.injective hc)).symm
  exact congrArg (fun x => D.tau (D.P x)) hb

lemma liftP_of_not {j : ℕ} {X : D.Obj} (h : ∀ b : Fin n, (b : ℕ) < j → X ≠ D.sh (D.P b)) :
    D.liftP j X = X := by
  simp only [liftP]
  rw [dif_neg]; rintro ⟨b, hb, hX⟩; exact h b hb hX

variable {D}

/-- **APR tilting** for a partial source round. -/
theorem ctOf_srcPrefix (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ}
    (hj : j ≤ n) (a : Fin n) :
    (ctOf C.complement (srcPrefix n j)).1 a =
      if (a : ℕ) < j then D.sh (D.tau (D.P a)) else D.sh (D.P a) := by
  have hdual := (srcPrefix_inv hskew hup j hj).2.2
  have hcls : D.cls ((ctOf C.complement (srcPrefix n j)).1 a) =
      -dvec B0 (srcPrefix n j) a := by rw [C.lemmaD hskew hup, neg_neg]
  split_ifs with ha
  · have hX : D.sh (D.tau (D.P a)) = D.tauC (D.initCT a) := (tauC_initCT a).symm
    rw [hX]
    have hfd := C.tauC_fd _ (D.initCT_isCT.fd a)
    have hrig : D.hom (D.tauC (D.initCT a)) (D.sh (D.tauC (D.initCT a))) = 0 := by
      have := C.tauC_ext _ _ (D.initCT_isCT.fd a) (D.initCT_isCT.fd a)
      rw [D.initCT_isCT.rigid a a] at this
      simp only [extC] at this; omega
    refine C.cls_inj _ _ (ctOf_fd C _ a) hfd (ctOf_rigid C _ a) hrig ?_
    rw [hcls, ← hX, D.cls_sh, D.cls_tauP hskew hup, neg_neg]
    ext i
    simp only [dvec, hdual, ha, if_true, Pi.neg_apply, neg_neg]
    rw [← col_eq_mulVec_simple' (companionInv B0) a]
  · have hrig : D.hom (D.initCT a) (D.sh (D.initCT a)) = 0 := by
      have := D.initCT_isCT.rigid a a
      simp only [extC] at this; omega
    refine C.cls_inj _ _ (ctOf_fd C _ a) (D.initCT_isCT.fd a) (ctOf_rigid C _ a) hrig ?_
    rw [hcls]
    show _ = D.cls (D.sh (D.P a))
    rw [D.cls_sh, D.cls_P]
    ext i
    simp only [dvec, hdual, ha, if_false, Pi.neg_apply, projClass, mulVec, dotProduct,
      transpose_apply, simple, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]

/-- Minus the classes of the lifts to the fundamental domain of `Σ_j`. -/
noncomputable def Dmat (C : D.ClusterModel) (j : ℕ) (ks : List (Fin n)) : Mat n :=
  fun i a => -D.cls (D.liftP j ((ctOf C.complement (srcPrefix n j ++ ks)).1 a)) i

end DerivedModel

/-! ### Linear algebra at the root `r_j` -/

lemma companion_eq_sub {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    B0 = (companion B0)ᵀ - companion B0 := by
  ext a b
  simp only [sub_apply, transpose_apply, companion]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [if_neg h.ne', if_neg (not_lt.2 h.le), if_neg h.ne, if_pos h]; ring
  · have := hskew a a; simp; omega
  · rw [if_neg h.ne, if_pos h, if_neg h.ne', if_neg (not_lt.2 h.le)]
    have := hskew a b; linarith

/-- Column `j` of `U₀ Γ_j` is `e_j`. -/
lemma prefix_UΓ_col {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    (i : Fin n) :
    (companion B0 * (seedOf B0 (srcPrefix n j)).C) i ⟨j, hj⟩ = if i = ⟨j, hj⟩ then 1 else 0 := by
  set k : Fin n := ⟨j, hj⟩
  have hspec := dualBasis_spec hskew hup (srcPrefix n j)
  have hinv : (companion B0 * (seedOf B0 (srcPrefix n j)).C) * (dualBasis B0 (srcPrefix n j))ᵀ = 1 :=
    mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hspec)
  have hrow : ∀ c, dualBasis B0 (srcPrefix n j) k c = if c = k then 1 else 0 := by
    intro c
    rw [(srcPrefix_inv hskew hup j hj.le).2.2]
    dsimp only
    by_cases hc : (c : ℕ) < j
    · rw [if_pos hc, companionInv_lower B0 (show c < k from Fin.lt_def.2 hc),
        if_neg (fun h => by rw [h] at hc; simp [k] at hc)]; simp
    · rw [if_neg hc]
      by_cases hck : c = k
      · rw [hck, if_pos rfl, companionInv_diag]
      · rw [if_neg hck, companionInv_lower B0 (show k < c from Fin.lt_def.2 (by
          have : (c : ℕ) ≠ j := fun h => hck (Fin.ext h); simp [k]; omega))]
  have := congrFun (congrFun hinv i) k
  rw [mul_apply] at this
  simp only [transpose_apply, hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, one_apply] at this
  exact this

/-- Column `j` of `Γ_j` is `U₀⁻¹ e_j` (the injective class). -/
lemma prefix_Γ_col {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    (i : Fin n) : (seedOf B0 (srcPrefix n j)).C i ⟨j, hj⟩ = companionInv B0 i ⟨j, hj⟩ := by
  have h : (seedOf B0 (srcPrefix n j)).C = companionInv B0 * (companion B0 *
      (seedOf B0 (srcPrefix n j)).C) := by
    rw [← Matrix.mul_assoc, companionInv_mul, Matrix.one_mul]
  rw [h, mul_apply]
  simp only [prefix_UΓ_col hskew hup hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- Row `j` of the root matrix `R_j` is row `j` of `(1 - U₀^{-T} U₀) Γ_j`. -/
lemma prefix_R_row {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    (c : Fin n) : (seedOf B0 (srcPrefix n j)).B ⟨j, hj⟩ c =
      ((1 - (companionInv B0)ᵀ * companion B0) * (seedOf B0 (srcPrefix n j)).C) ⟨j, hj⟩ c := by
  set Γ := (seedOf B0 (srcPrefix n j)).C
  have hex := exchange_eq_cT_mul_mul_c B0 hskew hup (srcPrefix n j)
  have hQ : (1 - (companionInv B0)ᵀ * companion B0) = (companionInv B0)ᵀ * B0 := by
    rw [show (companionInv B0)ᵀ * B0 = (companionInv B0)ᵀ * ((companion B0)ᵀ - companion B0) by
      rw [← companion_eq_sub hskew hup], Matrix.mul_sub, ← transpose_mul,
      mul_eq_one_comm.1 (companionInv_mul B0), transpose_one]
  rw [hex, hQ, Matrix.mul_assoc, Matrix.mul_assoc, mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [transpose_apply, transpose_apply, prefix_Γ_col hskew hup hj]

/-! ### The `j`-coordinates of the lifts -/

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

lemma liftP_succ_ne {j : ℕ} (hj : j < n) {X : D.Obj} (hX : X ≠ D.sh (D.P ⟨j, hj⟩)) :
    D.liftP (j + 1) X = D.liftP j X := by
  classical
  by_cases h : ∃ b : Fin n, (b : ℕ) < j ∧ X = D.sh (D.P b)
  · obtain ⟨b, hb, rfl⟩ := h
    rw [D.liftP_shP hb, D.liftP_shP (by omega)]
  · push Not at h
    rw [D.liftP_of_not h, D.liftP_of_not fun b hb hXb => ?_]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · exact h b hb hXb
    · exact hX (by rw [hXb]; congr; exact Fin.ext hb)

lemma liftP_self {j : ℕ} (hj : j < n) : D.liftP j (D.sh (D.P ⟨j, hj⟩)) = D.sh (D.P ⟨j, hj⟩) :=
  D.liftP_of_not fun b hb h => by
    have := D.P_injective (D.sh.injective h); rw [← this] at hb; simp at hb

lemma negcls_liftP_self (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n) :
    -D.cls (D.liftP j (D.sh (D.P ⟨j, hj⟩))) ⟨j, hj⟩ = 1 := by
  rw [D.liftP_self hj, D.cls_sh, D.cls_P]
  simp [projClass, mulVec, dotProduct, simple, Pi.single_apply, companionInv_diag]

/-- For `X ≠ P_j[1]` in the fundamental domain, the `j`-coordinate of `-[lift X]` is `≤ 0`, and
`0` unless `X` is a module. -/
lemma negcls_liftP_le (hskew : IsSkew B0) (hup : UpperLabelled B0) {j : ℕ} (hj : j < n)
    {X : D.Obj} (hfd : D.IsFD X) (hX : X ≠ D.sh (D.P ⟨j, hj⟩)) :
    (D.IsMod X ∧ D.liftP j X = X) ∨ -D.cls (D.liftP j X) ⟨j, hj⟩ = 0 := by
  rcases hfd with hM | ⟨b, rfl⟩
  · left
    exact ⟨hM, D.liftP_of_not fun b _ h => sh_ne_mod_of_mod (D.P_mod b) hM h.symm⟩
  · right
    by_cases hb : (b : ℕ) < j
    · rw [D.liftP_shP hb, D.cls_tauP hskew hup]
      simp only [Pi.neg_apply, neg_neg, mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact companionInv_lower B0 (Fin.lt_def.2 hb)
    · rw [D.liftP_of_not fun b' hb' h => by
        have := D.P_injective (D.sh.injective h); rw [this] at hb; exact hb hb',
        D.cls_sh, D.cls_P]
      simp only [Pi.neg_apply, neg_neg, projClass, mulVec, dotProduct, transpose_apply, simple,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hbk : (⟨j, hj⟩ : Fin n) < b := by
        refine Fin.lt_def.2 ?_
        have : (b : ℕ) ≠ j := fun h => hX (by congr; exact Fin.ext h)
        simp; omega
      exact companionInv_lower B0 hbk

/-- **Lemma D at the root `r_j`** of a partial source round: the right `χ₀`-dual basis of the
`c`-vectors relative to `r_j`, as classes in `K₀` (via `Γ_j`), is minus the classes of the lifts of
the cluster-tilting object to the fundamental domain of `Σ_j`. -/
theorem lemmaD_prefix (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0) :
    ∀ j, j ≤ n → ∀ ks : List (Fin n), (Dmat C j ks)ᵀ * companion B0 *
      ((seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B ks).C) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _ ks
    have h0 : srcPrefix n 0 = [] := by simp [srcPrefix]
    have hD : Dmat C 0 ks = dualBasis B0 ks := by
      ext i a
      simp only [Dmat, h0, List.nil_append]
      rw [D.liftP_of_not (fun b hb => absurd hb (Nat.not_lt_zero _))]
      show (-D.cls _) i = _
      rw [← C.lemmaD hskew hup]; rfl
    rw [hD, h0, show seedOf B0 [] = ⟨B0, 1⟩ from rfl]
    simp only [Matrix.one_mul]
    exact dualBasis_spec hskew hup ks
  | succ j ih =>
    intro hj ks
    have hjn : j < n := by omega
    set k : Fin n := ⟨j, hjn⟩ with hkdef
    set Γ := (seedOf B0 (srcPrefix n j)).C with hΓ
    set R := (seedOf B0 (srcPrefix n j)).B with hR
    set U := companion B0
    set Q := companionInv B0
    have hQU : Q * U = 1 := companionInv_mul B0
    have hUQ : U * Q = 1 := mul_eq_one_comm.1 hQU
    have hRskew : IsSkew R := by rw [hR, seedOf_B]; exact mutateSeq_isSkew _ hskew
    have hupR := upper_rot hskew hup hjn.le
    have hsrc : srcPrefix n (j + 1) = srcPrefix n j ++ [k] := srcPrefix_succ hjn
    have hR' : (seedOf B0 (srcPrefix n (j + 1))).B = mutate k R := by
      rw [hsrc, seedOf_append_singleton]; rfl
    have hupR' : UpperLabelled (relabel (Tuple.sort (rotKey (j + 1))) (mutate k R)) := by
      rw [← hR']; exact upper_rot hskew hup hj
    have hΓ' : (seedOf B0 (srcPrefix n (j + 1))).C = Γ * (1 + rowE 1 k R) := by
      rw [hsrc, seedOf_append_singleton]
      exact mutate_C_eq_mul _ k (Or.inl rfl) (fun i => by
        rw [one_mul]; exact (srcPrefix_inv hskew hup j hjn.le).2.1 i k (le_refl j))
    have hT : srcPrefix n (j + 1) ++ ks = srcPrefix n j ++ k :: ks := by
      rw [hsrc, List.append_assoc]; rfl
    -- the family `G` and its row `k`
    set G : List (Fin n) → Mat n := fun ks => Γᵀ * Uᵀ * Dmat C j (k :: ks) with hGdef
    have hG : ∀ ks, (G ks)ᵀ * (seedOf R (k :: ks)).C = 1 := by
      intro ks
      have := ih hjn.le (k :: ks)
      simp only [G, transpose_mul, transpose_transpose]
      rw [← this]; simp only [Matrix.mul_assoc]
    have hGrow : ∀ ks a, G ks k a = Dmat C j (k :: ks) k a := by
      intro ks a
      simp only [G]
      rw [mul_apply]
      have hrowUΓ : ∀ i, (Γᵀ * Uᵀ) k i = if i = k then 1 else 0 := fun i => by
        rw [← transpose_mul, transpose_apply, prefix_UΓ_col hskew hup hjn i]
      simp only [hrowUΓ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hrow : ∀ ks, (∀ a, 0 ≤ G ks k a) ∨ ∀ a, G ks k a ≤ 0 := by
      intro ks
      set T := ctOf C.complement (srcPrefix n j ++ k :: ks) with hTdef
      by_cases hP : ∃ a0, T.1 a0 = D.sh (D.P k)
      · obtain ⟨a0, ha0⟩ := hP
        left; intro a
        rw [hGrow]
        simp only [Dmat]
        by_cases ha : T.1 a = D.sh (D.P k)
        · rw [← hTdef, ha, negcls_liftP_self hskew hup hjn]; norm_num
        · rcases negcls_liftP_le hskew hup hjn (T.2.fd a) ha with ⟨hM, hl⟩ | h0
          · rw [← hTdef, hl]
            have hrig := T.2.rigid a0 a
            simp only [extC, ha0] at hrig
            have h1 : D.hom (D.sh (D.P k)) (D.sh (T.1 a)) = 0 := by omega
            rw [D.hom_sh] at h1
            have := D.hom_P_mod hskew hup hM k
            rw [h1] at this
            simp only [Pi.neg_apply, ← this]; norm_num
          · rw [← hTdef, h0]
      · right; intro a
        push Not at hP
        rw [hGrow]; simp only [Dmat]
        rcases negcls_liftP_le hskew hup hjn (T.2.fd a) (hP a) with ⟨hM, hl⟩ | h0
        · rw [← hTdef, hl]; have := D.cls_mod_nonneg _ hM k; linarith
        · rw [← hTdef, h0]
    have hsc : ∀ ks a, (∀ i, 0 ≤ (seedOf R (k :: ks)).C i a) ∨
        ∀ i, (seedOf R (k :: ks)).C i a ≤ 0 :=
      fun ks a => cvec_signCoherent_of_relabel hRskew hupR (k :: ks) a
    have hsc1 : ∀ ks a, (∀ i, 0 ≤ (seedOf (mutate k R) ks).C i a) ∨
        ∀ i, (seedOf (mutate k R) ks).C i a ≤ 0 :=
      fun ks a => cvec_signCoherent_of_relabel (mutate_isSkew hRskew) hupR' ks a
    have hexch : ∀ ks, (seedOf R (k :: ks)).B =
        ((seedOf R (k :: ks)).C)ᵀ * R * (seedOf R (k :: ks)).C :=
      fun ks => exchange_of_relabel hRskew hupR (k :: ks)
    obtain ⟨ε, hε, hεG, hCrel⟩ :=
      leftEnd hRskew (source_rot hskew hup hjn) G hG hrow hsc hsc1 hexch ks
    -- the comparison
    set T := ctOf C.complement (srcPrefix n j ++ k :: ks) with hTdef
    set Crel := (seedOf R (k :: ks)).C
    set X := Γ * Crel with hX
    set Dm := Dmat C j (k :: ks) with hDm
    set Dm' := Dmat C (j + 1) ks with hDm'
    have hIH : Dmᵀ * U * X = 1 := ih hjn.le (k :: ks)
    have hDm'_eq : ∀ i a, Dm' i a = -D.cls (D.liftP (j + 1) (T.1 a)) i := by
      intro i a; simp only [Dm', Dmat, hT]; rfl
    rw [hΓ', hR', hCrel]
    rcases hε with rfl | rfl
    · -- `ε = 1`: the summand `P_j[1]` moves to `τP_j`
      obtain ⟨a0, ha0⟩ : ∃ a0, T.1 a0 = D.sh (D.P k) := by
        have hCG : Crel * (G ks)ᵀ = 1 := mul_eq_one_comm.1 (hG ks)
        have hkk := congrFun (congrFun hCG k) k
        rw [mul_apply, one_apply, if_pos rfl] at hkk
        obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, Crel k a * (G ks)ᵀ a k ≠ 0 := by
          by_contra hno; push Not at hno
          rw [Finset.sum_eq_zero hno] at hkk; exact zero_ne_one hkk
        have hGa : G ks k a ≠ 0 := fun h => ha (by rw [transpose_apply, h, mul_zero])
        refine ⟨a, ?_⟩
        by_contra hne
        have hpos : 0 < G ks k a := lt_of_le_of_ne (by simpa using hεG a) (Ne.symm hGa)
        rw [hGrow] at hpos
        simp only [Dmat] at hpos
        rcases negcls_liftP_le hskew hup hjn (T.2.fd a) hne with ⟨hM, hl⟩ | h0
        · rw [← hTdef, hl] at hpos
          have := D.cls_mod_nonneg _ hM k; linarith
        · rw [← hTdef, h0] at hpos; exact lt_irrefl _ hpos
      have hcol_ne : ∀ a, a ≠ a0 → ∀ i, Dm' i a = Dm i a := by
        intro a ha i
        have hne : T.1 a ≠ D.sh (D.P k) := fun h => ha (T.2.inj (h.trans ha0.symm))
        rw [hDm'_eq, liftP_succ_ne hjn hne]; rfl
      have hcol0 : ∀ i, Dm' i a0 = Q i k := by
        intro i
        rw [hDm'_eq, ha0, D.liftP_shP (show ((k : Fin n) : ℕ) < j + 1 by simp [k]),
          D.cls_tauP hskew hup]
        simp only [Pi.neg_apply, neg_neg, mulVec, dotProduct, simple, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rfl
      have hD0 : ∀ i, Dm i a0 = Q k i := by
        intro i
        simp only [Dm, Dmat]
        rw [← hTdef, ha0, D.liftP_self hjn, D.cls_sh, D.cls_P]
        simp only [Pi.neg_apply, neg_neg, projClass, mulVec, dotProduct, transpose_apply, simple,
          Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
          if_true]
        rfl
      have hDk : ∀ a, Dm k a = if a = a0 then 1 else 0 := by
        intro a
        by_cases ha : a = a0
        · subst ha; rw [if_pos rfl, hD0]; exact companionInv_diag _ _
        · rw [if_neg ha]
          have hge := hεG a; rw [hGrow] at hge
          have hne : T.1 a ≠ D.sh (D.P k) := fun h => ha (T.2.inj (h.trans ha0.symm))
          simp only [Dm, Dmat] at hge ⊢
          rcases negcls_liftP_le hskew hup hjn (T.2.fd a) hne with ⟨hM, hl⟩ | h0
          · rw [← hTdef, hl] at hge ⊢
            have := D.cls_mod_nonneg _ hM k; linarith
          · rw [← hTdef, h0]
      -- the product of the two `E`-matrices
      set r : Fin n → ℤ := fun c => ((1 - Qᵀ * U) * X) k c with hr
      have hE : (1 + rowE 1 k R) * leftE 1 k R =
          1 + Matrix.of fun i c => if i = k then R k c else 0 := by
        ext i c
        rw [mul_one_add_rowE_apply, add_apply, add_apply, add_apply, one_apply, one_apply, of_apply]
        simp only [rowE]
        have hsrc' : ∀ c, 0 ≤ R k c := source_rot hskew hup hjn
        have hRkk : R k k = 0 := by have := hRskew k k; omega
        by_cases hi : i = k
        · rw [hi]
          by_cases hc : c = k
          · rw [hc]; simp [hRkk]
          · have h1 : pos (-1 * R k c) = 0 := by unfold pos; have := hsrc' c; omega
            have h2 : pos (1 * R k c) = R k c := by unfold pos; have := hsrc' c; simp; omega
            have h3 : pos (R k c) = R k c := by simpa using h2
            have h4 : pos (-R k c) = 0 := by simpa using h1
            simp [hc, Ne.symm hc, h3, h4]
        · simp [hi, Ne.symm hi]
      have hX' : Γ * (1 + rowE 1 k R) * (leftE 1 k R * Crel) =
          X + Matrix.of fun i c => Q i k * r c := by
        rw [show Γ * (1 + rowE 1 k R) * (leftE 1 k R * Crel) =
          Γ * ((1 + rowE 1 k R) * leftE 1 k R) * Crel by simp only [Matrix.mul_assoc], hE,
          Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
        congr 1
        ext i c
        have hGEk : ∀ l, (Γ * Matrix.of fun i c => if i = k then R k c else 0) i l =
            Γ i k * R k l := by
          intro l
          rw [mul_apply]
          simp only [of_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [mul_apply]
        simp only [hGEk, of_apply]
        have hΓik : Γ i k = Q i k := prefix_Γ_col hskew hup hjn i
        rw [hΓik]
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        have hRrow : ∀ l, R k l = ((1 - Qᵀ * U) * Γ) k l := prefix_R_row hskew hup hjn
        simp only [hr]
        rw [show X = Γ * Crel from rfl, ← Matrix.mul_assoc, mul_apply]
        exact Finset.sum_congr rfl fun l _ => by rw [hRrow l]
      rw [hX']
      ext a c
      have hUY : ∀ i, (U * Matrix.of fun i c => Q i k * r c) i c = (if i = k then 1 else 0) * r c := by
        intro i
        rw [mul_apply, ← one_apply, ← hUQ, mul_apply, Finset.sum_mul]
        try simp only [of_apply]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hsplit : (Dm'ᵀ * U * (X + Matrix.of fun i c => Q i k * r c)) a c =
          (Dm'ᵀ * U * X) a c + Dm' k a * r c := by
        rw [Matrix.mul_add, add_apply]
        congr 1
        rw [Matrix.mul_assoc, mul_apply, Finset.sum_congr rfl fun i _ => by rw [hUY i]]
        simp only [transpose_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hsplit]
      by_cases ha : a = a0
      · subst ha
        have h1 : (Dm'ᵀ * U * X) a c = (Qᵀ * U * X) k c := by
          simp only [Matrix.mul_assoc, mul_apply, transpose_apply, hcol0]
        have h2 : (Dmᵀ * U * X) a c = (Q * U * X) k c := by
          simp only [Matrix.mul_assoc, mul_apply, transpose_apply, hD0]
        have h3 := congrFun (congrFun hIH a) c
        rw [h2, hQU, Matrix.one_mul] at h3
        rw [h1, hcol0, show Q k k = 1 from companionInv_diag B0 k, one_mul, one_apply]
        simp only [hr, sub_mul, Matrix.one_mul, sub_apply]
        rw [h3, one_apply]; ring
      · have h1 : (Dm'ᵀ * U * X) a c = (Dmᵀ * U * X) a c := by
          simp only [Matrix.mul_assoc, mul_apply, transpose_apply, hcol_ne a ha]
        rw [h1, hIH, hcol_ne a ha, hDk, if_neg ha, zero_mul, add_zero]
    · -- `ε = -1`: nothing moves
      have hDeq : Dm' = Dm := by
        ext i a
        rw [hDm'_eq]
        by_cases hPa : T.1 a = D.sh (D.P k)
        · exfalso
          have := hεG a
          rw [hGrow] at this
          simp only [Dmat] at this
          rw [← hTdef, hPa, negcls_liftP_self hskew hup hjn] at this
          norm_num at this
        · rw [liftP_succ_ne hjn hPa]; rfl
      rw [hDeq, show leftE (-1) k R = 1 + rowE 1 k R by simp [leftE],
        show Γ * (1 + rowE 1 k R) * ((1 + rowE 1 k R) * Crel) =
          Γ * ((1 + rowE 1 k R) * (1 + rowE 1 k R)) * Crel by simp only [Matrix.mul_assoc],
        one_add_rowE_sq, Matrix.mul_one]
      exact hIH

end DerivedModel

end QuiverMutation
