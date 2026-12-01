import QuiverMutation.NoStuck
import QuiverMutation.Lin28.Local

/-!
# Log 28, local layer: input (I2), the PE bound in imaginary-cone form

In the Accel setting (`B` skew, a target chamber `w₀` with `PosSys B φ = WPos B w₀`), let `K` be a nonempty
pattern: roots `σ_i ∈ P` (`i ∈ K`) with pairwise pairings `≤ 0` and a witness `v` (`v_i ≥ 1`,
`Σ_{i ∈ K} v_i ⟨σ_i, σ_j⟩ ≤ −1` for `j ∈ K`). Put `z_K = Σ_{i ∈ K} v_i σ_i`. Then
* `pe_bound_W`: `h(g z_K) > 0` for every `g ∈ W`;
* `pe_bound` (**I2**): `⟨ρ, z_K⟩ h(ρ) < h(z_K)` for every real root `ρ` (take `g = s_ρ`);
* `PK_lt_of_tall` (log 28 §3): if `y ∈ P` and `h(y) ≥ max_K h(σ_i)`, then `P_K(y) = ⟨y, z_K⟩ < 2310`.

Proof (numbers game on the Gram matrix, no Dyer theory, no linear independence of `K`):
* `ev_pos_of_antidominant`: for a symmetric GCM `G' = cartan B'` (`B'` skew), a generic functional `μ` with finite
  inversion set and `v ≥ 0`, `v ≠ 0`, `G'v ≤ 0`, we have `μ(v) > 0`. Induction on `|Inv(μ)|` as in `tits`: if some
  simple `α_i` has `μ(α_i) < 0`, then `μ' = μ ∘ s_i` has `|Inv(μ')| = |Inv(μ)| − 1` (`invSet_precomp`) and
  `μ(v) = μ'(v) + (G'v)_i μ(α_i) ≥ μ'(v)`.
* Transfer along `L : ℤ^r → ℤⁿ`, `e_i ↦ σ_i` (`comb`): the Gram matrix is `cartan (skewOf G')`, `L` intertwines the
  simple reflections with the `s_{σ_i}`, so it maps real roots to real roots and positive ones into `P`. With
  `μ = h ∘ g ∘ L`, `Inv(μ)` lies in `{α ≥ 0 : L α ∈ F}`, `F = {β ∈ P : g β ∉ P}` finite (`posSys_inv_finite`), a
  bounded box since every `h(σ_i) > 0`.
-/

namespace QuiverMutation.Lin28

open Matrix

variable {n : ℕ}

/-! ### Genericity from the target chamber -/

/-- A functional with a target chamber is generic. -/
lemma generic_of_chamber {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n}
    (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) : Generic B φ := by
  intro v hv
  have hS := isCartanLike_cartan hB
  obtain ⟨N, hN, -, hwN⟩ := hw0.exists_inv hS
  have hu : IsRealRoot (cartan B) (N *ᵥ v) := hN.isRealRoot hv
  have hback : w0 *ᵥ (N *ᵥ v) = v := by rw [mulVec_mulVec, hwN, one_mulVec]
  rcases realRoot_nonneg_or_nonpos B hB hu with h | h
  · have : v ∈ PosSys B φ := by rw [hP]; exact ⟨_, ⟨hu, h⟩, hback.symm⟩
    exact this.2.ne'
  · have : -v ∈ PosSys B φ := by
      rw [hP]
      refine ⟨-(N *ᵥ v), ⟨hu.neg hS, fun i => by simpa using h i⟩, ?_⟩
      rw [mulVec_neg, hback]
    have := this.2
    rw [ev_neg] at this
    exact (neg_pos.1 this).ne

/-! ### The abstract lemma -/

lemma ev_sub_smul_simple {r : ℕ} (μ : Fin r → ℝ) (x : Vec r) (c : ℤ) (i : Fin r) :
    ev μ (x - c • simple i) = ev μ x - c * μ i := by
  rw [sub_eq_add_neg, ev_add, ev_neg, ev_smul, ev_simple]; ring

/-- **Antidominant vectors are positive** on a generic functional with finite inversion set. -/
theorem ev_pos_of_antidominant {r : ℕ} {B' : Mat r} (hB' : IsSkew B') :
    ∀ (k : ℕ) (μ : Fin r → ℝ), Generic B' μ → (InvSet B' μ).Finite → (InvSet B' μ).ncard = k →
      ∀ v : Vec r, Nonneg v → v ≠ 0 → (∀ i, (cartan B' *ᵥ v) i ≤ 0) → 0 < ev μ v
  | 0, μ, hgen, hfin, hk, v, hv, hne, _ => by
    have hinv : InvSet B' μ = ∅ := (Set.ncard_eq_zero hfin).1 hk
    exact ev_pos_of_nonneg (posSys_eq_of_invSet_empty hB' hgen hinv).1 hv hne
  | k + 1, μ, hgen, hfin, hk, v, hv, hne, hG => by
    have hS := isCartanLike_cartan hB'
    -- some simple root is inverted
    obtain ⟨i, hi⟩ : ∃ i, ev μ (simple i) < 0 := by
      by_contra hcon
      push Not at hcon
      have hφ : ∀ i, 0 < μ i := fun i => by
        have := hcon i; rw [ev_simple] at this
        exact lt_of_le_of_ne this (fun h => hgen _ (.simple i) (by rw [ev_simple]; exact h.symm))
      have : InvSet B' μ = ∅ := Set.eq_empty_of_forall_notMem fun x ⟨⟨hr, hnn⟩, hneg⟩ =>
        absurd hneg (not_lt.2 (ev_pos_of_nonneg hφ hnn (realRoot_ne_zero hB' hr)).le)
      rw [this, Set.ncard_empty] at hk; omega
    set s := reflMat (cartan B') (simple i)
    have hmem : simple i ∈ InvSet B' μ := ⟨⟨.simple i, fun j => by
      simp [simple, Pi.single_apply]; split_ifs <;> norm_num⟩, hi⟩
    have hinv' := invSet_precomp hB' hi
    have hinj : Function.Injective (s *ᵥ · : Vec r → Vec r) := fun a b h => by
      have := congrArg (s *ᵥ ·) h; simp only at this
      rwa [reflSimple_reflSimple hS, reflSimple_reflSimple hS] at this
    have hfin' : (InvSet B' (precomp μ s)).Finite := by rw [hinv']; exact (hfin.diff).image _
    have hk' : (InvSet B' (precomp μ s)).ncard = k := by
      rw [hinv', Set.ncard_image_of_injective _ hinj, Set.ncard_diff_singleton_of_mem hmem, hk]; rfl
    have ih := ev_pos_of_antidominant hB' k (precomp μ s) (generic_precomp hgen (isW_simple i)) hfin'
      hk' v hv hne hG
    rw [ev_precomp, reflMat_mulVec, bil_simple_left, ev_sub_smul_simple] at ih
    rw [ev_simple] at hi
    have h1 : ((cartan B' *ᵥ v) i : ℝ) ≤ 0 := by exact_mod_cast hG i
    nlinarith

/-! ### A symmetric GCM is the Cartan matrix of a skew matrix -/

/-- The skew matrix with `cartan (skewOf G) = G` for a generalized Cartan matrix `G`. -/
def skewOf {r : ℕ} (G : Mat r) : Mat r := fun i j => if i < j then G i j else if j < i then -G i j else 0

lemma skewOf_isSkew {r : ℕ} {G : Mat r} (hsymm : ∀ i j, G j i = G i j) : IsSkew (skewOf G) := by
  intro i j
  rcases lt_trichotomy i j with h | h | h
  · simp [skewOf, h, h.not_gt, hsymm i j]
  · subst h; simp [skewOf]
  · simp [skewOf, h, h.not_gt, hsymm j i]

lemma cartan_skewOf {r : ℕ} {G : Mat r} (hdiag : ∀ i, G i i = 2) (hoff : ∀ i j, i ≠ j → G i j ≤ 0) :
    cartan (skewOf G) = G := by
  ext i j
  unfold cartan skewOf
  by_cases h : i = j
  · subst h; simp [hdiag]
  · rw [if_neg h]
    have := hoff i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [if_pos h', abs_of_nonpos this, neg_neg]
    · rw [if_neg h'.not_gt, if_pos h', abs_neg, abs_of_nonpos this, neg_neg]

/-! ### The transfer map `L : e_i ↦ σ_i` -/

/-- `L x = Σ_i x_i σ_i`. -/
def comb {r : ℕ} (σ : Fin r → Vec n) (x : Vec r) : Vec n := ∑ i, x i • σ i

/-- The Gram matrix `⟨σ_i, σ_j⟩`. -/
def gram (B : Mat n) {r : ℕ} (σ : Fin r → Vec n) : Mat r := fun i j => bil (cartan B) (σ i) (σ j)

lemma comb_simple {r : ℕ} (σ : Fin r → Vec n) (i : Fin r) : comb σ (simple i) = σ i := by
  simp [comb, simple, Pi.single_apply]

lemma comb_sub_smul {r : ℕ} (σ : Fin r → Vec n) (x : Vec r) (c : ℤ) (i : Fin r) :
    comb σ (x - c • simple i) = comb σ x - c • σ i := by
  have h1 : comb σ (x - c • simple i) = comb σ x - c • comb σ (simple i) := by
    simp only [comb, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_smul, Finset.sum_sub_distrib,
      Finset.smul_sum, SemigroupAction.mul_smul]
  rw [h1, comb_simple]

lemma bil_comb (S : Mat n) (a : Vec n) {r : ℕ} (σ : Fin r → Vec n) (x : Vec r) :
    bil S a (comb σ x) = ∑ j, x j * bil S a (σ j) := by
  simp only [comb, bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]

/-- `h(Σ_{i ∈ s} c_i v_i) = Σ_{i ∈ s} c_i h(v_i)`. -/
lemma ev_finset_sum_smul {ι : Type*} (φ : Fin n → ℝ) (s : Finset ι) (c : ι → ℤ) (v : ι → Vec n) :
    ev φ (∑ i ∈ s, c i • v i) = ∑ i ∈ s, (c i : ℝ) * ev φ (v i) := by
  simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ev_mulVec_comb (φ : Fin n → ℝ) (g : Mat n) {r : ℕ} (σ : Fin r → Vec n) (x : Vec r) :
    ev φ (g *ᵥ comb σ x) = ev (fun i => ev φ (g *ᵥ σ i)) x := by
  rw [comb, mulVec_sum]
  simp only [mulVec_smul]
  rw [ev_finset_sum_smul, ev]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

section Transfer

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0)

include hB in
/-- `L` maps real roots of the Gram matrix to real roots. -/
lemma comb_isRealRoot {r : ℕ} {σ : Fin r → Vec n} (hσ : ∀ i, IsRealRoot (cartan B) (σ i)) {B' : Mat r}
    (hB' : cartan B' = gram B σ) {x : Vec r} (hx : IsRealRoot (cartan B') x) :
    IsRealRoot (cartan B) (comb σ x) := by
  have hS := isCartanLike_cartan hB
  induction hx with
  | simple i => rw [comb_simple]; exact hσ i
  | @reflect i x _ ih =>
    rw [reflMat_mulVec, bil_simple_left, comb_sub_smul]
    have h : (cartan B' *ᵥ x) i = bil (cartan B) (σ i) (comb σ x) := by
      rw [bil_comb, hB']
      simp only [mulVec, dotProduct, gram]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h, ← reflMat_mulVec]
    exact ((hσ i).reflMat_isW hS).isRealRoot ih

include hB hw0 hP in
/-- **The PE bound over `Fin r`**: for target-positive roots `σ_i` with pairwise pairings `≤ 0` and `v ≥ 0`,
`v ≠ 0`, antidominant (`Σ_j ⟨σ_i, σ_j⟩ v_j ≤ 0`), we have `h(g Σ v_i σ_i) > 0` for every `g ∈ W`. -/
theorem pe_core {r : ℕ} (σ : Fin r → Vec n) (hσ : ∀ i, σ i ∈ PosSys B φ)
    (hobt : ∀ i j, i ≠ j → bil (cartan B) (σ i) (σ j) ≤ 0) (v : Vec r) (hv : Nonneg v) (hne : v ≠ 0)
    (hanti : ∀ i, ∑ j, bil (cartan B) (σ i) (σ j) * v j ≤ 0) {g : Mat n} (hg : IsW (cartan B) g) :
    0 < ev φ (g *ᵥ comb σ v) := by
  have hS := isCartanLike_cartan hB
  have hgen := generic_of_chamber hB hw0 hP
  have hsymm : ∀ i j, gram B σ j i = gram B σ i j := fun i j => bil_comm hS _ _
  have hdiag : ∀ i, gram B σ i i = 2 := fun i => (hσ i).1.bil_self hS
  have hB' : IsSkew (skewOf (gram B σ)) := skewOf_isSkew hsymm
  have hcart : cartan (skewOf (gram B σ)) = gram B σ := cartan_skewOf hdiag hobt
  set B' := skewOf (gram B σ)
  set μ : Fin r → ℝ := fun i => ev φ (g *ᵥ σ i)
  have hev : ∀ x, ev μ x = ev φ (g *ᵥ comb σ x) := fun x => (ev_mulVec_comb φ g σ x).symm
  have hroot : ∀ x, IsRealRoot (cartan B') x → IsRealRoot (cartan B) (comb σ x) :=
    fun x hx => comb_isRealRoot hB (fun i => (hσ i).1) hcart hx
  have hgen' : Generic B' μ := fun x hx => by rw [hev]; exact hgen _ (hg.isRealRoot (hroot x hx))
  -- the inversion set of `μ` lies in a box
  have hF := posSys_inv_finite hB hw0 hP hg
  obtain ⟨C, hC⟩ := (hF.image (ev φ)).bddAbove
  have hσpos : ∀ i, 0 < ev φ (σ i) := fun i => (hσ i).2
  have hevc : ∀ x, ev φ (comb σ x) = ∑ i, (x i : ℝ) * ev φ (σ i) :=
    fun x => ev_finset_sum_smul φ Finset.univ x σ
  have hfin : (InvSet B' μ).Finite := by
    refine (Finset.finite_toSet (Fintype.piFinset fun i : Fin r =>
      Finset.Icc (0 : ℤ) ((⌈C / ev φ (σ i)⌉₊ : ℕ) : ℤ))).subset ?_
    rintro α ⟨⟨hr, hnn⟩, hneg⟩
    have hLα : comb σ α ∈ PosSys B φ := by
      refine ⟨hroot α hr, ?_⟩
      rw [hevc]
      have := ev_pos_of_nonneg (φ := fun i => ev φ (σ i)) hσpos hnn (realRoot_ne_zero hB' hr)
      rwa [ev_eq_sum_simple] at this
    have hmemF : comb σ α ∈ {β | β ∈ PosSys B φ ∧ g *ᵥ β ∉ PosSys B φ} := ⟨hLα, fun h => by
      have := h.2; rw [← hev] at this; linarith⟩
    have hle : ev φ (comb σ α) ≤ C := hC ⟨_, hmemF, rfl⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    refine ⟨hnn i, ?_⟩
    have h1 : (α i : ℝ) * ev φ (σ i) ≤ C := by
      refine le_trans ?_ (hevc α ▸ hle)
      exact Finset.single_le_sum (f := fun j => (α j : ℝ) * ev φ (σ j))
        (fun j _ => mul_nonneg (by exact_mod_cast hnn j) (hσpos j).le) (Finset.mem_univ i)
    have h2 : (α i : ℝ) ≤ C / ev φ (σ i) := by rw [le_div_iff₀ (hσpos i)]; exact h1
    have h3 : (α i : ℝ) ≤ ((⌈C / ev φ (σ i)⌉₊ : ℕ) : ℝ) := h2.trans (Nat.le_ceil _)
    exact_mod_cast h3
  have hanti' : ∀ i, (cartan B' *ᵥ v) i ≤ 0 := by
    intro i; rw [hcart]; simpa [mulVec, dotProduct, gram] using hanti i
  have := ev_pos_of_antidominant hB' _ μ hgen' hfin rfl v hv hne hanti'
  rwa [hev] at this

end Transfer

/-! ### The pattern form -/

section Pattern

variable {κ : Type*}

/-- `z_K = Σ_{i ∈ K} v_i σ_i`. -/
def zK (K : Finset κ) (v : κ → ℤ) (σ : κ → Vec n) : Vec n := ∑ i ∈ K, v i • σ i

/-- The pairings `⟨y, σ_i⟩` of a root `y` with the pattern roots. -/
def pairs (B : Mat n) (σ : κ → Vec n) (y : Vec n) : κ → ℤ := fun i => bil (cartan B) y (σ i)

/-- `P_K(y) = ⟨y, z_K⟩`. -/
lemma PK_pairs (B : Mat n) (K : Finset κ) (v : κ → ℤ) (σ : κ → Vec n) (y : Vec n) :
    PK K v (pairs B σ y) = bil (cartan B) y (zK K v σ) := by
  simp only [PK, UGCharge.L, pairs, zK, bil, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul,
    smul_eq_mul]

lemma ev_zK (φ : Fin n → ℝ) (K : Finset κ) (v : κ → ℤ) (σ : κ → Vec n) :
    ev φ (zK K v σ) = ∑ i ∈ K, (v i : ℝ) * ev φ (σ i) :=
  ev_finset_sum_smul φ K v σ

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0)

include hB hw0 hP in
/-- **The PE bound, `W` form**: for a nonempty pattern `K` realized by target-positive roots `σ` (Gram matrix `G`
on `K`, obtuse, witness `v`), `h(g z_K) > 0` for every `g ∈ W`. -/
theorem pe_bound_W {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, σ i ∈ PosSys B φ) (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {g : Mat n} (hg : IsW (cartan B) g) : 0 < ev φ (g *ᵥ zK K v σ) := by
  have hS := isCartanLike_cartan hB
  let e : Fin K.card ≃ K := K.equivFin.symm
  have hz : zK K v σ = comb (fun j => σ (e j)) (fun j => v (e j)) := by
    unfold zK comb
    rw [← Finset.sum_coe_sort K]
    exact (Equiv.sum_comp e (fun i : K => v i • σ i)).symm
  rw [hz]
  refine pe_core hB hw0 hP (fun j => σ (e j)) (fun j => hσ _ (e j).2) (fun i j hij => ?_)
    (fun j => v (e j)) (fun j => ?_) ?_ (fun i => ?_) hg
  · rw [← hG _ (e i).2 _ (e j).2]
    exact hoff _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
  · show 0 ≤ v (e j); linarith [hW.pos _ (e j).2]
  · obtain ⟨i0, hi0⟩ := hK
    intro h0
    have h1 := congrFun h0 (e.symm ⟨i0, hi0⟩)
    simp only [Equiv.apply_symm_apply, Pi.zero_apply] at h1
    linarith [hW.pos i0 hi0]
  · have hcol := hW.col (e i) (e i).2
    have h : ∑ j, bil (cartan B) (σ (e i)) (σ (e j)) * v (e j) = ∑ k ∈ K, v k * G k (e i) := by
      rw [← Finset.sum_coe_sort K, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hG _ (e j).2 _ (e i).2, bil_comm hS (σ (e j)) (σ (e i))]
      ring
    rw [h]; linarith

include hB hw0 hP in
/-- **(I2) The PE bound**: `⟨ρ, z_K⟩ h(ρ) < h(z_K)` for every real root `ρ`, i.e. `h(s_ρ z_K) > 0`. -/
theorem pe_bound {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hσ : ∀ i ∈ K, σ i ∈ PosSys B φ) (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B) (σ i) (σ j))
    (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M) (hK : K.Nonempty)
    {ρ : Vec n} (hρ : IsRealRoot (cartan B) ρ) :
    (bil (cartan B) ρ (zK K v σ) : ℝ) * ev φ ρ < ev φ (zK K v σ) := by
  have h := pe_bound_W hB hw0 hP hσ hG hoff hW hK (hρ.reflMat_isW (isCartanLike_cartan hB))
  rw [reflMat_mulVec, sub_eq_add_neg, ev_add, ev_neg, ev_smul] at h
  linarith

include hB hw0 hP in
/-- **Log 28 §3, the PE consequence**: if `y ∈ P` and `h(y) ≥ h(σ_i)` for all `i ∈ K`, then
`P_K(y) < Σ_K v_i ≤ 2310`. -/
theorem PK_lt_of_tall {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hPat : PatOK G K v) (hσ : ∀ i ∈ K, σ i ∈ PosSys B φ)
    (hG : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B) (σ i) (σ j)) (hK : K.Nonempty) {y : Vec n}
    (hy : y ∈ PosSys B φ) (htall : ∀ i ∈ K, ev φ (σ i) ≤ ev φ y) :
    PK K v (pairs B σ y) < 2310 := by
  have hpe := pe_bound hB hw0 hP hσ hG hPat.off hPat.wit hK hy.1
  rw [ev_zK] at hpe
  have hsum : ∑ i ∈ K, (v i : ℝ) * ev φ (σ i) ≤ (∑ i ∈ K, (v i : ℝ)) * ev φ y := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (htall i hi) (by exact_mod_cast (by linarith [hPat.wit.pos i hi] : (0 : ℤ) ≤ v i))
  have hlt : (bil (cartan B) y (zK K v σ) : ℝ) < ∑ i ∈ K, (v i : ℝ) := by
    have := hy.2
    by_contra hcon
    push Not at hcon
    nlinarith
  have hv : ∑ i ∈ K, v i ≤ 2310 := by
    calc ∑ i ∈ K, v i ≤ ∑ _i ∈ K, (231 : ℤ) := Finset.sum_le_sum fun i hi => hPat.wit.le i hi
      _ = 231 * K.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 2310 := by have := hPat.card; omega
  have hlt' : bil (cartan B) y (zK K v σ) < ∑ i ∈ K, v i := by exact_mod_cast hlt
  rw [PK_pairs]; omega

end Pattern

end QuiverMutation.Lin28
