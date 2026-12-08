import QuiverMutation.Kac.NonBrick
import QuiverMutation.Kac.KacLemma
import QuiverMutation.Kac.Reflect

/-!
# Counting bricks over `F_q` (KAC-PROOF.md §5.2, Theorem 5.6)

For a loop-free quiver and `β ∈ K` primitive, the number of non-bricks in `Rep_β(F_q)` is at most
`C(β) q^{R − 1}` (`R = dim Rep_β`), via `nonbrick_witness`, the counts of idempotent/square-zero tuples
(`card_sq_le`), the intertwiner bounds (`card_inter_idem`, `card_inter_sqzero`), the exponent identity
`2Σγᵢγ'ᵢ + Σ_a (γγ + γ'γ') = R + (γ, γ')` and Kac's lemma `(γ, β − γ) ≤ −1`.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix Kac

variable {n : ℕ} {B0 : Mat n} {F : Type} [Field F] [Fintype F] [DecidableEq F] {β : Fin n → ℕ}

local notation "q" => Fintype.card F

/-- `R(β) = dim Rep_β`. -/
def repDim (B0 : Mat n) (β : Fin n → ℕ) : ℕ := ∑ p : ST.Arrow B0, β p.2.1 * β p.1

lemma card_MR : Fintype.card (MR F B0 β) = q ^ repDim B0 β := by
  rw [Fintype.card_pi, repDim, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun p _ => ?_
  change Fintype.card (Fin (β p.2.1) → Fin (β p.1) → F) = _
  simp only [Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

/-- Matrices with `N * N = c • N` of rank `r`. -/
noncomputable def sqSet (c : F) (m r : ℕ) : Finset (Matrix (Fin m) (Fin m) F) :=
  Finset.univ.filter fun N => N * N = c • N ∧ N.rank = r

lemma card_sqSet_le (c : F) (m r : ℕ) : (sqSet c m r).card ≤ 2 ^ r * q ^ (2 * r * (m - r)) := by
  by_cases hrm : r ≤ m
  · have h1 := card_sq_le (m := m) c r
    have h2 := card_GL_ge (F := F) r
    have hq : 0 < q := Fintype.card_pos
    have hexp : q ^ (m * r) * q ^ (r * (m - r)) = q ^ (r * r) * q ^ (2 * r * (m - r)) := by
      rw [← pow_add, ← pow_add]; congr 1
      obtain ⟨k, rfl⟩ : ∃ k, m = r + k := ⟨m - r, by omega⟩
      rw [Nat.add_sub_cancel_left]; ring
    have : (sqSet c m r).card * q ^ (r * r) ≤ 2 ^ r * q ^ (2 * r * (m - r)) * q ^ (r * r) := by
      calc (sqSet c m r).card * q ^ (r * r) ≤ (sqSet c m r).card * (2 ^ r * Nat.card (GL (Fin r) F)) :=
            Nat.mul_le_mul_left _ h2
        _ = 2 ^ r * ((sqSet c m r).card * Nat.card (GL (Fin r) F)) := by ring
        _ ≤ 2 ^ r * (q ^ (m * r) * q ^ (r * (m - r))) := Nat.mul_le_mul_left _ h1
        _ = 2 ^ r * q ^ (2 * r * (m - r)) * q ^ (r * r) := by rw [hexp]; ring
    exact Nat.le_of_mul_le_mul_right this (pow_pos hq _)
  · have : sqSet c m r = ∅ := by
      ext N
      simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨-, hN⟩
      have := Matrix.rank_le_width N
      omega
    rw [this]; simp

/-- Tuples of such matrices with rank vector `γ`. -/
noncomputable def tupSet (c : F) (β γ : Fin n → ℕ) : Finset (VM F β β) :=
  Fintype.piFinset fun i => sqSet c (β i) (γ i)

lemma card_tupSet_le (c : F) (γ : Fin n → ℕ) :
    (tupSet c β γ).card ≤ ∏ i, 2 ^ γ i * q ^ (2 * γ i * (β i - γ i)) := by
  rw [tupSet, Fintype.card_piFinset]
  exact Finset.prod_le_prod' fun i _ => card_sqSet_le c (β i) (γ i)

/-- Representations having `e` as an endomorphism. -/
noncomputable def Yset (B0 : Mat n) (e : VM F β β) : Finset (MR F B0 β) := by
  classical
  exact Finset.univ.filter fun x => IsHomM x x e

lemma Yset_eq (e : VM F β β) :
    Yset B0 e = Fintype.piFinset fun p : ST.Arrow B0 =>
      Finset.univ.filter fun M : Matrix (Fin (β p.2.1)) (Fin (β p.1)) F => e p.2.1 * M = M * e p.1 := by
  classical
  ext x
  simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
  rfl

/-- The exponent `γ_t γ_s + γ'_t γ'_s` of an arrow. -/
def arrowExp (β γ : Fin n → ℕ) (p : ST.Arrow B0) : ℕ :=
  γ p.2.1 * γ p.1 + (β p.2.1 - γ p.2.1) * (β p.1 - γ p.1)

lemma card_Yset_le {c : F} (hc : c = 0 ∨ c = 1) {γ : Fin n → ℕ} {e : VM F β β} (he : e ∈ tupSet c β γ) :
    (Yset B0 e).card ≤ ∏ p : ST.Arrow B0, q ^ arrowExp β γ p := by
  rw [Yset_eq, Fintype.card_piFinset]
  refine Finset.prod_le_prod' fun p _ => ?_
  have hp : ∀ i, e i ∈ sqSet c (β i) (γ i) := fun i => Fintype.mem_piFinset.1 he i
  have hs := Finset.mem_filter.1 (hp p.1)
  have ht := Finset.mem_filter.1 (hp p.2.1)
  rcases hc with rfl | rfl
  · rw [zero_smul] at hs ht
    have := card_inter_sqzero hs.2.1 ht.2.1 hs.2.2 ht.2.2
    simp only [arrowExp]
    convert this using 2; ring
  · rw [one_smul] at hs ht
    have := card_inter_idem hs.2.1 ht.2.1 hs.2.2 ht.2.2
    simp only [arrowExp, pow_add]
    exact this

/-! ### The exponent identity -/

lemma sum_arrow (g : Fin n → Fin n → ℤ) :
    ∑ p : ST.Arrow B0, g p.1 p.2.1 = ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * g i j := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

lemma gcm_eq (hl : LoopFree B0) (i j : Fin n) :
    gcm B0 i j = (if i = j then 2 else 0) - ((B0 i j).toNat : ℤ) - ((B0 j i).toNat : ℤ) := by
  by_cases h : i = j
  · subst h; simp [gcm, hl i]
  · simp [gcm, ucount, h]; ring

/-- `2Σγᵢγ'ᵢ + Σ_a (γ_tγ_s + γ'_tγ'_s) = R(β) + (γ, β − γ)`. -/
theorem exponent_identity (hl : LoopFree B0) {γ : Fin n → ℕ} (hγ : γ ≤ β) :
    ((2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p : ℕ) : ℤ) =
      (repDim B0 β : ℤ) + bil (gcm B0) (toZ γ) (toZ β - toZ γ) := by
  set G : Fin n → ℤ := fun i => (γ i : ℤ)
  set H : Fin n → ℤ := fun i => (β i : ℤ) - γ i
  have hH : ∀ i, ((β i - γ i : ℕ) : ℤ) = H i := fun i => by simp [H, Nat.cast_sub (hγ i)]
  have hβ : ∀ i, (β i : ℤ) = G i + H i := fun i => by simp [G, H]
  push_cast
  simp only [arrowExp, repDim]
  push_cast
  simp only [hH]
  rw [sum_arrow (fun i j => G j * G i + H j * H i), sum_arrow (fun i j => (β j : ℤ) * β i)]
  simp only [bil, dotProduct, mulVec, gcm_eq hl, Pi.sub_apply, toZ]
  -- the swapped term
  have hswap : ∑ i, G i * ∑ j, ((B0 j i).toNat : ℤ) * H j = ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (G j * H i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hexp : ∀ i, (γ i : ℤ) * ∑ j, ((if i = j then 2 else 0) - ((B0 i j).toNat : ℤ) - ((B0 j i).toNat : ℤ)) *
      ((β j : ℤ) - γ j) =
      2 * (G i * H i) - ∑ j, ((B0 i j).toNat : ℤ) * (G i * H j) - G i * ∑ j, ((B0 j i).toNat : ℤ) * H j := by
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mul_sub, Finset.mul_sum]
    simp only [G, H, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
  simp only [hβ]
  have : ∀ i j, ((B0 i j).toNat : ℤ) * (G j * G i + H j * H i) =
      ((B0 i j).toNat : ℤ) * ((G j + H j) * (G i + H i)) - ((B0 i j).toNat : ℤ) * (G i * H j) -
        ((B0 i j).toNat : ℤ) * (G j * H i) := by intro i j; ring
  simp only [this, Finset.sum_sub_distrib]
  ring

/-! ### Counting non-bricks -/

/-- Rank vectors strictly between `0` and `β`. -/
noncomputable def gamSet (β : Fin n → ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun i => Finset.range (β i + 1)).filter fun γ => γ ≠ 0 ∧ γ ≠ β

lemma card_gamSet_le : (gamSet β).card ≤ ∏ i, (β i + 1) :=
  (Finset.card_filter_le _ _).trans (by rw [Fintype.card_piFinset]; simp)

lemma le_of_mem_gamSet {γ : Fin n → ℕ} (h : γ ∈ gamSet β) : γ ≤ β := by
  intro i
  exact Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 h).1 i))

/-- The exponent bound from Kac's lemma. -/
lemma exp_le (hl : LoopFree B0) (hβ : IsFund (gcm B0) (toZ β)) (hp : Primitive (toZ β))
    {γ : Fin n → ℕ} (hγ : γ ∈ gamSet β) :
    2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p + 1 ≤ repDim B0 β := by
  have hle := le_of_mem_gamSet hγ
  have hid := exponent_identity hl hle
  have hk := kac_lemma_prim (isCartanLike_gcm B0) (gcm_neg B0) hβ hp (γ := toZ γ)
    (fun i => by simp [toZ]) (fun i => by simp [toZ]; exact_mod_cast hle i)
    (fun h => (Finset.mem_filter.1 hγ).2.1 (toZ_injective (by rw [h]; rfl)))
    (fun h => (Finset.mem_filter.1 hγ).2.2 (toZ_injective h))
  have : ((2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p : ℕ) : ℤ) + 1 ≤ repDim B0 β := by
    rw [hid]; linarith
  exact_mod_cast this

lemma rank_smul_of_ne {m : ℕ} {c : F} (hc : c ≠ 0) (A : Matrix (Fin m) (Fin m) F) :
    (c • A).rank = A.rank := by
  rw [show c • A = (c • (1 : Matrix (Fin m) (Fin m) F)) * A by simp]
  apply Matrix.rank_mul_eq_right_of_isUnit_det
  simp [Matrix.det_smul, hc]

/-- The non-brick sets. -/
noncomputable def T1set (B0 : Mat n) (β γ : Fin n → ℕ) : Finset (MR F B0 β) := by
  classical
  exact Finset.univ.filter fun x => ∃ e ∈ tupSet (1 : F) β γ, IsHomM x x e

noncomputable def T2set (B0 : Mat n) (β γ : Fin n → ℕ) : Finset (MR F B0 β) := by
  classical
  exact Finset.univ.filter fun x => ∃ e ∈ tupSet (0 : F) β γ, e ≠ 0 ∧ IsHomM x x e

lemma prod_bound (γ : Fin n → ℕ) :
    (∏ i, 2 ^ γ i * q ^ (2 * γ i * (β i - γ i))) * ∏ p : ST.Arrow B0, q ^ arrowExp β γ p =
      2 ^ (∑ i, γ i) * q ^ (2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p) := by
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, pow_add, Finset.mul_sum]
  simp only [mul_assoc]

lemma card_T1_le (γ : Fin n → ℕ) :
    (T1set (F := F) B0 β γ).card ≤
      2 ^ (∑ i, γ i) * q ^ (2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p) := by
  classical
  have hsub : T1set (F := F) B0 β γ ⊆ (tupSet (1 : F) β γ).biUnion (Yset B0) := by
    intro x hx
    simp only [T1set, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨e, he, hxe⟩ := hx
    rw [Finset.mem_biUnion]
    exact ⟨e, he, by simp [Yset, hxe]⟩
  calc (T1set (F := F) B0 β γ).card ≤ ∑ e ∈ tupSet (1 : F) β γ, (Yset B0 e).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ tupSet (1 : F) β γ, ∏ p : ST.Arrow B0, q ^ arrowExp β γ p :=
        Finset.sum_le_sum fun e he => card_Yset_le (Or.inr rfl) he
    _ = (tupSet (1 : F) β γ).card * ∏ p : ST.Arrow B0, q ^ arrowExp β γ p := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (∏ i, 2 ^ γ i * q ^ (2 * γ i * (β i - γ i))) * ∏ p : ST.Arrow B0, q ^ arrowExp β γ p :=
        Nat.mul_le_mul_right _ (card_tupSet_le 1 γ)
    _ = _ := prod_bound γ

lemma card_T2_le (γ : Fin n → ℕ) :
    (T2set (F := F) B0 β γ).card * (q - 1) ≤
      2 ^ (∑ i, γ i) * q ^ (2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p) := by
  classical
  have hwit : ∀ x ∈ T2set (F := F) B0 β γ, ∃ e ∈ tupSet (0 : F) β γ, e ≠ 0 ∧ IsHomM x x e := by
    intro x hx
    simp only [T2set, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact hx
  choose! ew hew using hwit
  set P := (tupSet (0 : F) β γ).sigma fun e => Yset B0 e
  have hinj : (T2set (F := F) B0 β γ ×ˢ (Finset.univ.filter fun c : F => c ≠ 0)).card ≤ P.card := by
    apply Finset.card_le_card_of_injOn (fun xc => (⟨xc.2 • ew xc.1, xc.1⟩ : Σ _e : VM F β β, MR F B0 β))
    · intro xc hxc
      obtain ⟨hx, hc⟩ := Finset.mem_product.1 hxc
      have hc' : xc.2 ≠ 0 := (Finset.mem_filter.1 hc).2
      obtain ⟨he, hne, hxe⟩ := hew xc.1 hx
      simp only [P, Finset.coe_sigma, Set.mem_sigma_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_coe]
        rw [tupSet, Fintype.mem_piFinset] at he ⊢
        intro i
        have := Finset.mem_filter.1 (he i)
        simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_smul] at this ⊢
        refine ⟨?_, ?_⟩
        · change (xc.2 • ew xc.1 i) * (xc.2 • ew xc.1 i) = 0
          rw [Matrix.smul_mul, Matrix.mul_smul, this.1, smul_zero, smul_zero]
        · change (xc.2 • ew xc.1 i).rank = γ i
          rw [rank_smul_of_ne hc', this.2]
      · rw [Finset.mem_coe]
        simp only [Yset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact isHomM_smul _ hxe
    · intro xc hxc yc hyc hxy
      obtain ⟨hx, hc⟩ := Finset.mem_product.1 hxc
      obtain ⟨hy, hd⟩ := Finset.mem_product.1 hyc
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      have hne := (hew xc.1 hx).2.1
      rw [h2] at h1
      have : (xc.2 - yc.2) • ew yc.1 = 0 := by rw [sub_smul, h1, sub_self]
      have h3 := (smul_eq_zero.1 this).resolve_right (by rw [← h2]; exact hne)
      exact Prod.ext h2 (sub_eq_zero.1 h3)
  have hcard : (Finset.univ.filter fun c : F => c ≠ 0).card = q - 1 := by
    rw [Finset.filter_ne' Finset.univ (0 : F), Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]
  rw [Finset.card_product, hcard] at hinj
  calc (T2set (F := F) B0 β γ).card * (q - 1) ≤ P.card := hinj
    _ = ∑ e ∈ tupSet (0 : F) β γ, (Yset B0 e).card := Finset.card_sigma _ _
    _ ≤ ∑ _e ∈ tupSet (0 : F) β γ, ∏ p : ST.Arrow B0, q ^ arrowExp β γ p :=
        Finset.sum_le_sum fun e he => card_Yset_le (Or.inl rfl) he
    _ = (tupSet (0 : F) β γ).card * ∏ p : ST.Arrow B0, q ^ arrowExp β γ p := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (∏ i, 2 ^ γ i * q ^ (2 * γ i * (β i - γ i))) * ∏ p : ST.Arrow B0, q ^ arrowExp β γ p :=
        Nat.mul_le_mul_right _ (card_tupSet_le 0 γ)
    _ = _ := prod_bound γ

/-- The constant `C(β) = 2 Π(βᵢ + 1) 2^{|β|}`. -/
def cBeta (β : Fin n → ℕ) : ℕ := 2 * (∏ i, (β i + 1)) * 2 ^ (∑ i, β i)

open Classical in
/-- **Few non-bricks**: `#{x : x not a brick} ≤ C(β) q^{R − 1}`. -/
theorem card_nonbrick_le (hl : LoopFree B0) (hβ : IsFund (gcm B0) (toZ β)) (hp : Primitive (toZ β)) :
    (Finset.univ.filter fun x : MR F B0 β => ¬ IsBrick x).card * q ≤ cBeta β * q ^ repDim B0 β := by
  classical
  have hβ0 : β ≠ 0 := fun h => hβ.2.1 (by rw [h]; rfl)
  have hpN : ∀ d : ℕ, 1 < d → ¬ ∀ i, d ∣ β i := fun d hd hall =>
    hp d hd fun i => by simpa [toZ] using Int.natCast_dvd_natCast.2 (hall i)
  have hq : 2 ≤ q := Fintype.one_lt_card
  -- each `T`-set is small
  have hT : ∀ γ ∈ gamSet β, ((T1set (F := F) B0 β γ).card + (T2set (F := F) B0 β γ).card) * q ≤
      2 * 2 ^ (∑ i, β i) * q ^ repDim B0 β := by
    intro γ hγ
    have hexp := exp_le hl hβ hp hγ
    set E := 2 * ∑ i, γ i * (β i - γ i) + ∑ p : ST.Arrow B0, arrowExp β γ p
    have h2 : 2 ^ (∑ i, γ i) ≤ 2 ^ (∑ i, β i) :=
      Nat.pow_le_pow_right (by norm_num) (Finset.sum_le_sum fun i _ => le_of_mem_gamSet hγ i)
    have hqE : q ^ E * q ≤ q ^ repDim B0 β := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hexp
    have h1 := card_T1_le (F := F) (B0 := B0) (β := β) γ
    have h3 := card_T2_le (F := F) (B0 := B0) (β := β) γ
    -- `|T2| q ≤ 2 |T2| (q - 1)`
    have h4 : (T2set (F := F) B0 β γ).card * q ≤ 2 * ((T2set (F := F) B0 β γ).card * (q - 1)) := by
      have : q ≤ 2 * (q - 1) := by omega
      nlinarith
    have hA : (T1set (F := F) B0 β γ).card * q ≤ 2 ^ (∑ i, γ i) * q ^ E * q := Nat.mul_le_mul_right q h1
    have hB : (T2set (F := F) B0 β γ).card * q ≤ 2 ^ (∑ i, γ i) * q ^ E * q := by
      refine h4.trans ((Nat.mul_le_mul_left 2 h3).trans ?_)
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left _ hq
    have hC : 2 ^ (∑ i, γ i) * q ^ E * q ≤ 2 ^ (∑ i, β i) * q ^ repDim B0 β := by
      rw [mul_assoc]; exact Nat.mul_le_mul h2 hqE
    calc ((T1set (F := F) B0 β γ).card + (T2set (F := F) B0 β γ).card) * q
        = (T1set (F := F) B0 β γ).card * q + (T2set (F := F) B0 β γ).card * q := by ring
      _ ≤ 2 ^ (∑ i, β i) * q ^ repDim B0 β + 2 ^ (∑ i, β i) * q ^ repDim B0 β :=
        Nat.add_le_add (hA.trans hC) (hB.trans hC)
      _ = 2 * 2 ^ (∑ i, β i) * q ^ repDim B0 β := by ring
  -- non-bricks lie in the union
  have hsub : (Finset.univ.filter fun x : MR F B0 β => ¬ IsBrick x) ⊆
      (gamSet β).biUnion fun γ => T1set (F := F) B0 β γ ∪ T2set (F := F) B0 β γ := by
    intro x hx
    have hnb := (Finset.mem_filter.1 hx).2
    obtain ⟨e, he, hr0, hrβ, hcase⟩ := nonbrick_witness hβ0 hpN x hnb
    rw [Finset.mem_biUnion]
    have hγ : rkV e ∈ gamSet β := by
      simp only [gamSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      exact ⟨fun i => Nat.lt_succ_of_le (rkV_le e i), hr0, hrβ⟩
    refine ⟨rkV e, hγ, ?_⟩
    rcases hcase with hidem | ⟨hsq, hne⟩
    · apply Finset.mem_union_left
      simp only [T1set, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨e, ?_, he⟩
      rw [tupSet, Fintype.mem_piFinset]
      intro i
      simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and, one_smul]
      exact ⟨hidem i, rfl⟩
    · apply Finset.mem_union_right
      simp only [T2set, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨e, ?_, hne, he⟩
      rw [tupSet, Fintype.mem_piFinset]
      intro i
      simp only [sqSet, Finset.mem_filter, Finset.mem_univ, true_and, zero_smul]
      exact ⟨hsq i, rfl⟩
  calc (Finset.univ.filter fun x : MR F B0 β => ¬ IsBrick x).card * q
      ≤ (∑ γ ∈ gamSet β, ((T1set (F := F) B0 β γ).card + (T2set (F := F) B0 β γ).card)) * q := by
        apply Nat.mul_le_mul_right
        exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun γ _ => Finset.card_union_le _ _))
    _ = ∑ γ ∈ gamSet β, ((T1set (F := F) B0 β γ).card + (T2set (F := F) B0 β γ).card) * q :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _γ ∈ gamSet β, 2 * 2 ^ (∑ i, β i) * q ^ repDim B0 β := Finset.sum_le_sum hT
    _ = (gamSet β).card * (2 * 2 ^ (∑ i, β i) * q ^ repDim B0 β) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (∏ i, (β i + 1)) * (2 * 2 ^ (∑ i, β i) * q ^ repDim B0 β) :=
        Nat.mul_le_mul_right _ card_gamSet_le
    _ = cBeta β * q ^ repDim B0 β := by simp only [cBeta]; ring

/-! ### Many pairwise non-isomorphic bricks -/

/-- `(β, β) = 2 Σ βᵢ² − 2 R(β)`. -/
lemma bil_self_eq (hl : LoopFree B0) :
    bil (gcm B0) (toZ β) (toZ β) = 2 * ∑ i, (β i : ℤ) ^ 2 - 2 * (repDim B0 β : ℤ) := by
  simp only [repDim]
  push_cast
  rw [sum_arrow (fun i j => (β j : ℤ) * β i)]
  simp only [bil, dotProduct, mulVec, gcm_eq hl, toZ]
  have : ∀ i, (β i : ℤ) * ∑ j, ((if i = j then 2 else 0) - ((B0 i j).toNat : ℤ) - ((B0 j i).toNat : ℤ)) *
      (β j : ℤ) = 2 * (β i : ℤ) ^ 2 - ∑ j, ((B0 i j).toNat : ℤ) * ((β j : ℤ) * β i) -
        ∑ j, ((B0 j i).toNat : ℤ) * ((β i : ℤ) * β j) := by
    intro i
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, mul_sub, Finset.mul_sum]
    ring_nf
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => ((B0 j i).toNat : ℤ) * ((β i : ℤ) * β j))]
  ring

lemma sum_sq_le_repDim (hl : LoopFree B0) (hβ : IsFund (gcm B0) (toZ β)) :
    ∑ i, β i ^ 2 ≤ repDim B0 β := by
  have h1 := bil_self_nonpos_of_fund hβ
  rw [bil_self_eq hl] at h1
  have : ((∑ i, β i ^ 2 : ℕ) : ℤ) ≤ repDim B0 β := by push_cast; linarith
  exact_mod_cast this

lemma card_GLα_le : Fintype.card (GLα F β) ≤ q ^ ∑ i, β i ^ 2 := by
  rw [Fintype.card_pi, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun i _ => ?_
  calc Fintype.card (GL (Fin (β i)) F) ≤ Fintype.card (Matrix (Fin (β i)) (Fin (β i)) F) :=
        Fintype.card_le_of_injective _ Units.val_injective
    _ = q ^ β i ^ 2 := by
        change Fintype.card (Fin (β i) → Fin (β i) → F) = _
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [← pow_mul, sq]

/-- Scalars stabilize every representation. -/
lemma card_stab_ge (hβ0 : β ≠ 0) (x : MR F B0 β) :
    q - 1 ≤ Fintype.card (MulAction.stabilizer (GLα F β) (x : RepSp F B0 β)) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
    by_contra hc; push Not at hc; exact hβ0 (funext hc)
  let sc : Fˣ → MulAction.stabilizer (GLα F β) (x : RepSp F B0 β) := fun c =>
    ⟨fun i => ⟨(c : F) • 1, ((c⁻¹ : Fˣ) : F) • 1, by simp, by simp⟩, by
      rw [MulAction.mem_stabilizer_iff]
      funext a
      rw [rep_smul_apply]
      simp [gm, gmi, Matrix.smul_mul, Matrix.mul_smul, smul_smul]⟩
  have hsc : Function.Injective sc := by
    intro c d h
    have := congrArg (fun g : MulAction.stabilizer (GLα F β) (x : RepSp F B0 β) =>
      ((g.1 i0 : GL (Fin (β i0)) F) : Matrix (Fin (β i0)) (Fin (β i0)) F) ⟨0, Nat.pos_of_ne_zero hi0⟩
        ⟨0, Nat.pos_of_ne_zero hi0⟩) h
    simp [sc] at this
    exact Units.ext this
  have := Fintype.card_le_of_injective sc hsc
  rwa [Fintype.card_units] at this

open Classical in
/-- **Many bricks**: for `q` large there are `N` pairwise non-isomorphic bricks of dimension `β`. -/
theorem exists_bricks (hl : LoopFree B0) (hβ : IsFund (gcm B0) (toZ β)) (hp : Primitive (toZ β)) (N : ℕ)
    (hq1 : 2 * cBeta β ≤ q) (hq2 : 2 * N + 2 ≤ q) :
    ∃ V : Fin N → MR F B0 β, (∀ j, IsBrick (V j)) ∧
      ∀ j j', Nonempty (RepIso (ofM (V j)) (ofM (V j'))) → j = j' := by
  have hβ0 : β ≠ 0 := fun h => hβ.2.1 (by rw [h]; rfl)
  set R := repDim B0 β
  set Br := Finset.univ.filter fun x : MR F B0 β => IsBrick x
  set NB := Finset.univ.filter fun x : MR F B0 β => ¬ IsBrick x
  have hq : 2 ≤ q := Fintype.one_lt_card
  -- at least half of the points are bricks
  have hsplit : Br.card + NB.card = q ^ R := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, card_MR]
  have hNB := card_nonbrick_le hl hβ hp (F := F)
  have hBr : q ^ R ≤ 2 * Br.card := by
    have h1 : NB.card * q ≤ cBeta β * q ^ R := hNB
    have h2 : 2 * (NB.card * q) ≤ q ^ R * q := by
      calc 2 * (NB.card * q) ≤ 2 * (cBeta β * q ^ R) := Nat.mul_le_mul_left 2 h1
        _ = (2 * cBeta β) * q ^ R := by ring
        _ ≤ q * q ^ R := Nat.mul_le_mul_right _ hq1
        _ = q ^ R * q := by ring
    have h3 : 2 * NB.card ≤ q ^ R :=
      Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact h2) (by omega)
    omega
  -- orbit sizes
  let f : MR F B0 β → MulAction.orbitRel.Quotient (GLα F β) (RepSp F B0 β) := fun x => Quotient.mk _ x
  set nO := Fintype.card (GLα F β) / (q - 1)
  have hfib : ∀ o ∈ Br.image f, (Br.filter fun x => f x = o).card ≤ nO := by
    intro o ho
    obtain ⟨x0, -, rfl⟩ := Finset.mem_image.1 ho
    have hsub : (Br.filter fun x => f x = f x0) ⊆
        (MulAction.orbit (GLα F β) (x0 : RepSp F B0 β)).toFinset := by
      intro x hx
      have := (Finset.mem_filter.1 hx).2
      rw [Set.mem_toFinset]
      exact (Quotient.exact this : _)
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (GLα F β) (x0 : RepSp F B0 β)
    have hst := card_stab_ge hβ0 x0
    refine (Finset.card_le_card hsub).trans ?_
    rw [Set.toFinset_card]
    apply (Nat.le_div_iff_mul_le (by omega)).2
    calc Fintype.card (MulAction.orbit (GLα F β) (x0 : RepSp F B0 β)) * (q - 1)
        ≤ Fintype.card (MulAction.orbit (GLα F β) (x0 : RepSp F B0 β)) *
          Fintype.card (MulAction.stabilizer (GLα F β) (x0 : RepSp F B0 β)) := Nat.mul_le_mul_left _ hst
      _ = Fintype.card (GLα F β) := horb
  have hcard := Finset.card_le_mul_card_image Br nO hfib
  have hnO : nO * (q - 1) ≤ q ^ R := by
    calc nO * (q - 1) ≤ Fintype.card (GLα F β) := Nat.div_mul_le_self _ _
      _ ≤ q ^ ∑ i, β i ^ 2 := card_GLα_le
      _ ≤ q ^ R := Nat.pow_le_pow_right (by omega) (sum_sq_le_repDim hl hβ)
  -- hence at least `N` orbits contain bricks
  have himg : N ≤ (Br.image f).card := by
    by_contra hlt
    push Not at hlt
    have h1 : Br.card * (q - 1) ≤ nO * (q - 1) * (Br.image f).card := by
      calc Br.card * (q - 1) ≤ nO * (Br.image f).card * (q - 1) := Nat.mul_le_mul_right _ hcard
        _ = nO * (q - 1) * (Br.image f).card := by ring
    have h2 : nO * (q - 1) * (Br.image f).card ≤ q ^ R * (N - 1) :=
      Nat.mul_le_mul hnO (by omega)
    have hpos : 0 < q ^ R := pow_pos (by omega) R
    have h3 : q ^ R * (q - 1) ≤ 2 * (q ^ R * (N - 1)) := by
      calc q ^ R * (q - 1) ≤ 2 * Br.card * (q - 1) := Nat.mul_le_mul_right _ hBr
        _ = 2 * (Br.card * (q - 1)) := by ring
        _ ≤ 2 * (q ^ R * (N - 1)) := Nat.mul_le_mul_left 2 (h1.trans h2)
    have : q - 1 ≤ 2 * (N - 1) := by
      have h4 : q ^ R * (q - 1) ≤ q ^ R * (2 * (N - 1)) := by rw [mul_left_comm]; exact h3
      exact Nat.le_of_mul_le_mul_left h4 hpos
    omega
  -- choose `N` distinct orbits
  obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq himg
  have hmem : ∀ o ∈ t, ∃ x ∈ Br, f x = o := fun o ho => Finset.mem_image.1 (ht ho)
  choose! V hV using hmem
  let e := t.equivFin.symm
  refine ⟨fun j => V (e (Fin.cast htc.symm j)), fun j => ?_, fun j j' hiso => ?_⟩
  · exact (Finset.mem_filter.1 (hV _ (e (Fin.cast htc.symm j)).2).1).2
  · have h1 := (hV _ (e (Fin.cast htc.symm j)).2).2
    have h2 := (hV _ (e (Fin.cast htc.symm j')).2).2
    obtain ⟨g, hg⟩ := (ofMat_iso_iff (V (e (Fin.cast htc.symm j))) (V (e (Fin.cast htc.symm j')))).1 hiso
    have : f (V (e (Fin.cast htc.symm j))) = f (V (e (Fin.cast htc.symm j'))) :=
      Quotient.sound (MulAction.mem_orbit_iff.2 ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩)
    rw [h1, h2] at this
    have := e.injective (Subtype.ext this)
    exact Fin.cast_injective _ this

end QuiverMutation.KacThm
