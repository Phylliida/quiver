import QuiverMutation.FiniteType.Basic
import QuiverMutation.Laurent.CoeffFree

/-!
# Finitely many cluster variables ⇒ 2-finite (FZFT, Theorem 2a)

[FZII, Thm 1.8, (ii) ⇒ (iii)] (S. Fomin, A. Zelevinsky, *Cluster algebras II*, Invent. Math. 154 (2003),
arXiv:math/0208229; there via [FZ I, Thm 6.1]), for skew-symmetric `B⁰`, for the coefficient-free cluster
pattern (`Laurent.cfClusOf`, cluster variables `Laurent.IsCFClusterVar`) and for principal coefficients
(`clusOf`, `IsClusterVar`): if there are finitely many cluster variables, then `B⁰` is 2-finite
(`twoFinite_of_finite_cf`, `twoFinite_of_finite_prin`).

Proof. If some mutation `B = μ_{ks} B⁰` has `|b_ij| = b ≥ 2`, mutate alternately at `i` and `j`; the cluster
variables `u₀ = x_i, u₁ = x_j, u₂, …` satisfy `u_{m+2} u_m = P_m + Q_m` with `P_m, Q_m` monomials in the
current cluster, one of them divisible by `u_{m+1}^b`. Every cluster variable is a Laurent polynomial with
positive augmentation `aug` (value at `x = y = 1`; `Laurent.cf_specialise`), so `a_m = aug(u_m) ≥ 1` and
`a_{m+2} a_m ≥ a_{m+1}^2 + 1`. Starting from the larger of `x_i, x_j` the `a_m` increase strictly, so the
`u_m` are pairwise distinct.
-/

namespace QuiverMutation

namespace FiniteType

open Laurent AddMonoidAlgebra

variable {n : ℕ}

/-! ### Growth of positive integer sequences -/

/-- If `a_{m+2} a_m ≥ a_{m+1}² + 1`, `a_m ≥ 1` and `a₀ ≤ a₁`, then `a_{m+1}` increases strictly. -/
lemma growth {a : ℕ → ℤ} (hpos : ∀ m, 1 ≤ a m) (hrec : ∀ m, a (m + 1) ^ 2 + 1 ≤ a (m + 2) * a m)
    (h01 : a 0 ≤ a 1) : StrictMono fun m => a (m + 1) := by
  have key : ∀ m, a m ≤ a (m + 1) ∧ a (m + 1) < a (m + 2) := by
    intro m
    induction m with
    | zero =>
      refine ⟨h01, ?_⟩
      have h1 := hrec 0; have p0 := hpos 0; have p1 := hpos 1
      by_contra hc; push Not at hc
      nlinarith
    | succ m ih =>
      refine ⟨ih.2.le, ?_⟩
      have h1 := hrec (m + 1); have p0 := hpos (m + 1); have p1 := hpos (m + 2)
      by_contra hc; push Not at hc
      nlinarith [ih.2]
  exact strictMono_nat_of_lt_succ fun m => (key m).2

/-- Products of powers of positive integers dominate each factor. -/
lemma prod_pow_ge {c : Fin n → ℤ} (hc : ∀ l, 1 ≤ c l) (e : Fin n → ℕ) (o : Fin n) :
    c o ^ e o ≤ ∏ l, c l ^ e l ∧ 1 ≤ ∏ l, c l ^ e l := by
  have hle : ∀ l, (if l = o then c l ^ e l else 1) ≤ c l ^ e l := fun l => by
    split_ifs
    · exact le_rfl
    · exact one_le_pow₀ (hc l)
  have h0 : ∀ l ∈ Finset.univ, (0 : ℤ) ≤ (if l = o then c l ^ e l else 1) := fun l _ => by
    split_ifs
    · exact pow_nonneg (by linarith [hc l]) _
    · exact zero_le_one
  have := Finset.prod_le_prod h0 (fun l _ => hle l)
  rw [Finset.prod_ite_eq' Finset.univ o (fun l => c l ^ e l)] at this
  simp only [Finset.mem_univ, if_true] at this
  exact ⟨this, (one_le_pow₀ (hc o)).trans this⟩

/-! ### The alternating mutation sequence -/

/-- `[i, j, i, j, …]` of length `m`. -/
def altSeq (i j : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | m + 1 => altSeq i j m ++ [if m % 2 = 0 then i else j]

/-- The vertex mutated at step `m`. -/
def altP (i j : Fin n) (m : ℕ) : Fin n := if m % 2 = 0 then i else j

/-- The other vertex. -/
def altQ (i j : Fin n) (m : ℕ) : Fin n := if m % 2 = 0 then j else i

lemma altP_succ (i j : Fin n) (m : ℕ) : altP i j (m + 1) = altQ i j m := by
  unfold altP altQ; split_ifs <;> omega

lemma altQ_succ (i j : Fin n) (m : ℕ) : altQ i j (m + 1) = altP i j m := by
  unfold altP altQ; split_ifs <;> omega

lemma altP_ne_altQ {i j : Fin n} (hij : i ≠ j) (m : ℕ) : altP i j m ≠ altQ i j m := by
  unfold altP altQ; split_ifs
  · exact hij
  · exact Ne.symm hij

lemma altSeq_succ (i j : Fin n) (m : ℕ) : altSeq i j (m + 1) = altSeq i j m ++ [altP i j m] := rfl

/-- Along the alternating sequence the weight `|b_ij|` does not change. -/
lemma abs_altSeq (B : Mat n) {i j : Fin n} (ks : List (Fin n)) (m : ℕ) :
    |mutateSeq (ks ++ altSeq i j m) B i j| = |mutateSeq ks B i j| := by
  induction m with
  | zero => simp [altSeq]
  | succ m ih =>
    rw [altSeq_succ, ← List.append_assoc, mutateSeq_append]
    simp only [mutateSeq_cons, mutateSeq_nil]
    unfold altP
    split_ifs
    · rw [mutate_apply_k_left, abs_neg, ih]
    · rw [mutate_apply_k_right, abs_neg, ih]

lemma abs_symm_of_skew {B : Mat n} (hB : IsSkew B) (i j : Fin n) : |B j i| = |B i j| := by
  rw [hB i j, abs_neg]

/-! ### Coefficient-free pattern -/

section CF

lemma iX_injective : Function.Injective (iX (n := n)) := fun _ _ h =>
  mapDomain_injective (f := (xincl (n := n))) (fun a b hab => congrArg Prod.fst hab) (iS_injective h)

/-- The augmentation of an element of `ℤ[x^{±1}]` (zero elsewhere). -/
noncomputable def augOf (z : Amb n) : ℤ :=
  haveI := Classical.propDecidable (∃ g, iX g = z)
  if h : ∃ g, iX g = z then augX (Classical.choose h) else 0

lemma augOf_eq {g : XZ n} {z : Amb n} (h : iX g = z) : augOf z = augX g := by
  have hex : ∃ g, iX g = z := ⟨g, h⟩
  unfold augOf
  rw [dif_pos hex]
  congr 1
  exact iX_injective ((Classical.choose_spec hex).trans h.symm)

/-- Laurent representatives with positive augmentation. -/
lemma cf_rep {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ g : XZ n, iX g = (cfClusOf B0 ks).x l ∧ 1 ≤ augX g := by
  obtain ⟨g, -, hg, hpos⟩ := cf_specialise hB0 ks l
  exact ⟨rho g, hg, by rw [augX_rho]; omega⟩

lemma augOf_cf_pos {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    1 ≤ augOf ((cfClusOf B0 ks).x l) := by
  obtain ⟨g, hg, hpos⟩ := cf_rep hB0 ks l
  rw [augOf_eq hg]; exact hpos

/-- **The exchange inequality** at a seed, mutating at `k`, for another vertex `o`. -/
lemma cf_exchange_aug {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k o : Fin n) :
    augOf ((cfClusOf B0 ks).x o) ^ (|mutateSeq ks B0 o k|).toNat + 1 ≤
      augOf ((cfClusOf B0 (ks ++ [k])).x k) * augOf ((cfClusOf B0 ks).x k) := by
  set t := cfClusOf B0 ks
  set B := mutateSeq ks B0
  choose g hg hgpos using fun l => cf_rep hB0 ks l
  obtain ⟨g', hg', -⟩ := cf_rep hB0 (ks ++ [k]) k
  have hxk : t.x k ≠ 0 := by
    obtain ⟨g0, -, hg0, hpos0⟩ := cf_specialise hB0 ks k
    rw [← hg0]; exact iX_ne_zero_of_aug hpos0.ne'
  -- the exchange relation in `ℤ[x^{±1}]`
  set GP : XZ n := ∏ l, g l ^ (pos (B l k)).toNat
  set GQ : XZ n := ∏ l, g l ^ (pos (-B l k)).toNat
  have hrel : g' * g k = GP + GQ := by
    apply iX_injective
    rw [map_mul, hg', hg k, cfClusOf_append_singleton_x, Function.update_self, map_add]
    simp only [GP, GQ, map_prod, map_pow, hg, zpow_pos_eq]
    rw [div_mul_cancel₀ _ hxk]
  have haug := congrArg augX hrel
  simp only [map_mul, map_add, GP, GQ, map_prod, map_pow] at haug
  rw [augOf_eq hg', augOf_eq (hg k), augOf_eq (hg o), haug]
  have hc : ∀ l, 1 ≤ augX (g l) := hgpos
  obtain ⟨p1, p1'⟩ := prod_pow_ge hc (fun l => (pos (B l k)).toNat) o
  obtain ⟨q1, q1'⟩ := prod_pow_ge hc (fun l => (pos (-B l k)).toNat) o
  rcases lt_trichotomy (B o k) 0 with hneg | hzero | hpos
  · have e : (|B o k|).toNat = (pos (-B o k)).toNat := by
      rw [abs_of_neg hneg]; unfold pos; congr 1; omega
    rw [e]; linarith
  · rw [hzero]; simp; linarith
  · have e : (|B o k|).toNat = (pos (B o k)).toNat := by
      rw [abs_of_pos hpos]; unfold pos; congr 1; omega
    rw [e]; linarith

end CF

/-! ### The infinite alternating sequence (coefficient-free) -/

section CFSeq

variable {B0 : Mat n} (hB0 : IsSkew B0)
include hB0

omit hB0 in
lemma cfClusOf_x_append_ne' (ks : List (Fin n)) {k l : Fin n} (h : l ≠ k) :
    (cfClusOf B0 (ks ++ [k])).x l = (cfClusOf B0 ks).x l := by
  rw [cfClusOf_append_singleton]; simp only [CSeed.mutate, Function.update_of_ne h]

/-- The alternating sequence of cluster variables is injective once it starts upwards. -/
lemma cf_alt_injective (ks : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hb : 2 ≤ |mutateSeq ks B0 i j|)
    (h01 : augOf ((cfClusOf B0 ks).x i) ≤ augOf ((cfClusOf B0 ks).x j)) :
    Function.Injective fun m => (cfClusOf B0 (ks ++ altSeq i j (m + 1))).x (altP i j (m + 1)) := by
  set u : ℕ → Amb n := fun m => (cfClusOf B0 (ks ++ altSeq i j m)).x (altP i j m) with hu
  set a : ℕ → ℤ := fun m => augOf (u m) with ha
  have hpos : ∀ m, 1 ≤ a m := fun m => augOf_cf_pos hB0 _ _
  have hseq : ∀ m, ks ++ altSeq i j (m + 1) = (ks ++ altSeq i j m) ++ [altP i j m] := fun m => by
    rw [altSeq_succ, List.append_assoc]
  -- the other vertex carries `u (m+1)`
  have hq : ∀ m, (cfClusOf B0 (ks ++ altSeq i j m)).x (altQ i j m) = u (m + 1) := fun m => by
    simp only [hu, hseq, altP_succ]
    rw [cfClusOf_x_append_ne' _ (Ne.symm (altP_ne_altQ hij m))]
  have hnew : ∀ m, (cfClusOf B0 ((ks ++ altSeq i j m) ++ [altP i j m])).x (altP i j m) = u (m + 2) :=
    fun m => by
      simp only [hu]
      rw [hseq (m + 1), hseq m, altP_succ, show altP i j (m + 2) = altP i j m by
        rw [altP_succ, altQ_succ], cfClusOf_x_append_ne' _ (altP_ne_altQ hij m)]
  have hw : ∀ m, |mutateSeq (ks ++ altSeq i j m) B0 (altQ i j m) (altP i j m)| = |mutateSeq ks B0 i j| :=
    fun m => by
      have hs := mutateSeq_isSkew (ks ++ altSeq i j m) hB0
      unfold altP altQ
      split_ifs
      · rw [abs_symm_of_skew hs, abs_altSeq]
      · rw [abs_altSeq]
  have hrec : ∀ m, a (m + 1) ^ 2 + 1 ≤ a (m + 2) * a m := fun m => by
    have h := cf_exchange_aug hB0 (ks ++ altSeq i j m) (altP i j m) (altQ i j m)
    rw [hq, hnew, hw] at h
    have hb' : 2 ≤ (|mutateSeq ks B0 i j|).toNat := by omega
    have hmono : a (m + 1) ^ 2 ≤ a (m + 1) ^ (|mutateSeq ks B0 i j|).toNat :=
      pow_le_pow_right₀ (hpos (m + 1)) hb'
    simp only [ha]; linarith
  have h01' : a 0 ≤ a 1 := by
    simp only [ha, hu]
    have e0 : altSeq i j 0 = [] := rfl
    have e1 : altSeq i j 1 = [i] := rfl
    rw [e0, e1, List.append_nil, show altP i j 0 = i from rfl, show altP i j 1 = j from rfl,
      cfClusOf_x_append_ne' _ (Ne.symm hij)]
    exact h01
  have hmono := growth hpos hrec h01'
  intro m m' he
  apply hmono.injective
  simp only [ha]
  exact congrArg augOf he

end CFSeq

/-- **Theorem 2a (coefficient-free)** ([FZII, Thm 1.8 (ii) ⇒ (iii)], quivers): if the coefficient-free cluster
pattern of a skew-symmetric `B⁰` has finitely many cluster variables, then `B⁰` is 2-finite. -/
theorem twoFinite_of_finite_cf {B0 : Mat n} (hB0 : IsSkew B0) (hfin : {z | IsCFClusterVar B0 z}.Finite) :
    TwoFinite B0 := by
  by_contra h
  unfold TwoFinite at h
  push Not at h
  obtain ⟨ks, i, j, hb⟩ := h
  have hb2 : 2 ≤ |mutateSeq ks B0 i j| := by omega
  have hij : i ≠ j := fun e => by
    subst e; have := mutateSeq_isSkew ks hB0 i i; rw [show mutateSeq ks B0 i i = 0 by omega] at hb2
    simp at hb2
  have hsk := mutateSeq_isSkew ks hB0
  -- start from the larger of the two variables
  have hinj : ∃ (i' j' : Fin n), Function.Injective fun m =>
      (cfClusOf B0 (ks ++ altSeq i' j' (m + 1))).x (altP i' j' (m + 1)) := by
    rcases le_total (augOf ((cfClusOf B0 ks).x i)) (augOf ((cfClusOf B0 ks).x j)) with hle | hle
    · exact ⟨i, j, cf_alt_injective hB0 ks hij hb2 hle⟩
    · exact ⟨j, i, cf_alt_injective hB0 ks (Ne.symm hij) (by rw [abs_symm_of_skew hsk]; exact hb2) hle⟩
  obtain ⟨i', j', hinj⟩ := hinj
  apply Set.infinite_range_of_injective hinj
  refine hfin.subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨_, _, rfl⟩

/-! ### Principal coefficients -/

section Prin

/-- The augmentation `x, y ↦ 1` of an element of `ℤ[x^{±1}; y]` (zero elsewhere). -/
noncomputable def augOfS (z : Amb n) : ℤ :=
  haveI := Classical.propDecidable (∃ g, iS g = z)
  if h : ∃ g, iS g = z then aug (Classical.choose h) else 0

lemma augOfS_eq {g : SZ n} {z : Amb n} (h : iS g = z) : augOfS z = aug g := by
  have hex : ∃ g, iS g = z := ⟨g, h⟩
  unfold augOfS
  rw [dif_pos hex]
  congr 1
  exact iS_injective ((Classical.choose_spec hex).trans h.symm)

lemma prin_rep {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ g : SZ n, iS g = (clusOf B0 ks).x l ∧ 1 ≤ aug g := by
  obtain ⟨g, hg, -, hpos⟩ := cf_specialise hB0 ks l
  exact ⟨g, hg, by omega⟩

lemma augOfS_pos {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    1 ≤ augOfS ((clusOf B0 ks).x l) := by
  obtain ⟨g, hg, hpos⟩ := prin_rep hB0 ks l
  rw [augOfS_eq hg]; exact hpos

/-- **The exchange inequality** with principal coefficients. -/
lemma prin_exchange_aug {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (k o : Fin n) :
    augOfS ((clusOf B0 ks).x o) ^ (|mutateSeq ks B0 o k|).toNat + 1 ≤
      augOfS ((clusOf B0 (ks ++ [k])).x k) * augOfS ((clusOf B0 ks).x k) := by
  set t := clusOf B0 ks
  set B := mutateSeq ks B0
  choose g hg hgpos using fun l => prin_rep hB0 ks l
  obtain ⟨g', hg', -⟩ := prin_rep hB0 (ks ++ [k]) k
  have hxk : t.x k ≠ 0 := FK.clusOf_x_ne_zero hB0 ks k
  have hrel : g' * g k = exchSZ t.s g k := by
    apply iS_injective
    rw [map_mul, hg', hg k, iS_exchSZ t g hg k, clusOf_append_singleton]
    simp only [CSeed.mutate, Function.update_self]
    rw [div_mul_cancel₀ _ hxk]
  have haug := congrArg aug hrel
  simp only [exchSZ, map_mul, map_add, map_prod, map_pow, aug_yS, one_mul] at haug
  have hsB : t.s.B = B := by rw [clusOf_s, seedOf_B]
  rw [hsB] at haug
  rw [augOfS_eq hg', augOfS_eq (hg k), augOfS_eq (hg o), haug]
  have hc : ∀ l, 1 ≤ aug (g l) := hgpos
  obtain ⟨p1, p1'⟩ := prod_pow_ge hc (fun l => (pos (B l k)).toNat) o
  obtain ⟨q1, q1'⟩ := prod_pow_ge hc (fun l => (pos (-B l k)).toNat) o
  rcases lt_trichotomy (B o k) 0 with hneg | hzero | hpos
  · have e : (|B o k|).toNat = (pos (-B o k)).toNat := by
      rw [abs_of_neg hneg]; unfold pos; congr 1; omega
    rw [e]; linarith
  · rw [hzero]; simp; linarith
  · have e : (|B o k|).toNat = (pos (B o k)).toNat := by
      rw [abs_of_pos hpos]; unfold pos; congr 1; omega
    rw [e]; linarith

lemma clusOf_x_append_ne {B0 : Mat n} (ks : List (Fin n)) {k l : Fin n} (h : l ≠ k) :
    (clusOf B0 (ks ++ [k])).x l = (clusOf B0 ks).x l := by
  rw [clusOf_append_singleton]; simp only [CSeed.mutate, Function.update_of_ne h]

lemma prin_alt_injective {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) {i j : Fin n} (hij : i ≠ j)
    (hb : 2 ≤ |mutateSeq ks B0 i j|)
    (h01 : augOfS ((clusOf B0 ks).x i) ≤ augOfS ((clusOf B0 ks).x j)) :
    Function.Injective fun m => (clusOf B0 (ks ++ altSeq i j (m + 1))).x (altP i j (m + 1)) := by
  set u : ℕ → Amb n := fun m => (clusOf B0 (ks ++ altSeq i j m)).x (altP i j m) with hu
  set a : ℕ → ℤ := fun m => augOfS (u m) with ha
  have hpos : ∀ m, 1 ≤ a m := fun m => augOfS_pos hB0 _ _
  have hseq : ∀ m, ks ++ altSeq i j (m + 1) = (ks ++ altSeq i j m) ++ [altP i j m] := fun m => by
    rw [altSeq_succ, List.append_assoc]
  have hq : ∀ m, (clusOf B0 (ks ++ altSeq i j m)).x (altQ i j m) = u (m + 1) := fun m => by
    simp only [hu, hseq, altP_succ]
    rw [clusOf_x_append_ne _ (Ne.symm (altP_ne_altQ hij m))]
  have hnew : ∀ m, (clusOf B0 ((ks ++ altSeq i j m) ++ [altP i j m])).x (altP i j m) = u (m + 2) :=
    fun m => by
      simp only [hu]
      rw [hseq (m + 1), hseq m, altP_succ, show altP i j (m + 2) = altP i j m by
        rw [altP_succ, altQ_succ], clusOf_x_append_ne _ (altP_ne_altQ hij m)]
  have hw : ∀ m, |mutateSeq (ks ++ altSeq i j m) B0 (altQ i j m) (altP i j m)| = |mutateSeq ks B0 i j| :=
    fun m => by
      have hs := mutateSeq_isSkew (ks ++ altSeq i j m) hB0
      unfold altP altQ
      split_ifs
      · rw [abs_symm_of_skew hs, abs_altSeq]
      · rw [abs_altSeq]
  have hrec : ∀ m, a (m + 1) ^ 2 + 1 ≤ a (m + 2) * a m := fun m => by
    have h := prin_exchange_aug hB0 (ks ++ altSeq i j m) (altP i j m) (altQ i j m)
    rw [hq, hnew, hw] at h
    have hb' : 2 ≤ (|mutateSeq ks B0 i j|).toNat := by omega
    have hmono : a (m + 1) ^ 2 ≤ a (m + 1) ^ (|mutateSeq ks B0 i j|).toNat :=
      pow_le_pow_right₀ (hpos (m + 1)) hb'
    simp only [ha]; linarith
  have h01' : a 0 ≤ a 1 := by
    simp only [ha, hu]
    have e0 : altSeq i j 0 = [] := rfl
    have e1 : altSeq i j 1 = [i] := rfl
    rw [e0, e1, List.append_nil, show altP i j 0 = i from rfl, show altP i j 1 = j from rfl,
      clusOf_x_append_ne _ (Ne.symm hij)]
    exact h01
  have hmono := growth hpos hrec h01'
  intro m m' he
  apply hmono.injective
  simp only [ha]
  exact congrArg augOfS he

/-- **Theorem 2a (principal coefficients)** ([FZII, Thm 1.8 (ii) ⇒ (iii)], quivers): if the cluster algebra
with principal coefficients at a skew-symmetric `B⁰` has finitely many cluster variables, then `B⁰` is
2-finite. -/
theorem twoFinite_of_finite_prin {B0 : Mat n} (hB0 : IsSkew B0) (hfin : {z | IsClusterVar B0 z}.Finite) :
    TwoFinite B0 := by
  by_contra h
  unfold TwoFinite at h
  push Not at h
  obtain ⟨ks, i, j, hb⟩ := h
  have hb2 : 2 ≤ |mutateSeq ks B0 i j| := by omega
  have hij : i ≠ j := fun e => by
    subst e; have := mutateSeq_isSkew ks hB0 i i; rw [show mutateSeq ks B0 i i = 0 by omega] at hb2
    simp at hb2
  have hsk := mutateSeq_isSkew ks hB0
  have hinj : ∃ (i' j' : Fin n), Function.Injective fun m =>
      (clusOf B0 (ks ++ altSeq i' j' (m + 1))).x (altP i' j' (m + 1)) := by
    rcases le_total (augOfS ((clusOf B0 ks).x i)) (augOfS ((clusOf B0 ks).x j)) with hle | hle
    · exact ⟨i, j, prin_alt_injective hB0 ks hij hb2 hle⟩
    · exact ⟨j, i, prin_alt_injective hB0 ks (Ne.symm hij) (by rw [abs_symm_of_skew hsk]; exact hb2) hle⟩
  obtain ⟨i', j', hinj⟩ := hinj
  apply Set.infinite_range_of_injective hinj
  refine hfin.subset ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨_, _, rfl⟩

end Prin

end FiniteType

end QuiverMutation
