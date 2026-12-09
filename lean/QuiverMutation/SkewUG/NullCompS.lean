import QuiverMutation.SkewUG.FoldSoundS
import QuiverMutation.SkewUG.PeriodS

/-!
# The null vector of an affine component is computed exactly (SKEWAFF)

On affine data `AffDataS R e δ0` with `δ0` primitive (Bézout vector `c0`):
* `inj_subA`, `inj_subAT`: the principal submatrix (indices `< m - 1`) and its transpose are injective;
* `nullQ_eq`: `nullQ R = δ0 / δ0_last`;
* **`nullV_eq`**: `nullV R = δ0`;
* `sum_delta_le`: `Σ δ0 ≤ 13 (m+1)^{10}` (a root string `e_a + p δ0` with `p ≤ 4(m+1)^{10}` has a greedy descent of
  length `≥ (p Σδ0 - 1)/4` inside the box `(p+1) δ0`);
* `nullOK_eq`: the checks pass.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ}

/-! ### Denominators and gcds -/

lemma denL_foldl (v : Fin m → ℚ) : ∀ (L : List (Fin m)) (acc : ℕ), 0 < acc →
    0 < L.foldl (fun acc a => Nat.lcm acc (v a).den) acc ∧
      acc ∣ L.foldl (fun acc a => Nat.lcm acc (v a).den) acc ∧
      ∀ a ∈ L, (v a).den ∣ L.foldl (fun acc a => Nat.lcm acc (v a).den) acc := by
  intro L
  induction L with
  | nil => intro acc h; exact ⟨h, dvd_rfl, by simp⟩
  | cons a L ih =>
    intro acc h
    have h' : 0 < Nat.lcm acc (v a).den := Nat.lcm_pos h (v a).den_pos
    obtain ⟨h1, h2, h3⟩ := ih _ h'
    refine ⟨h1, (Nat.dvd_lcm_left _ _).trans h2, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact (Nat.dvd_lcm_right _ _).trans h2
    · exact h3 b hb'

lemma denL_pos (v : Fin m → ℚ) : 0 < denL v := (denL_foldl v _ 1 one_pos).1

lemma den_dvd_denL (v : Fin m → ℚ) (a : Fin m) : (v a).den ∣ denL v :=
  (denL_foldl v _ 1 one_pos).2.2 a (List.mem_finRange a)

lemma clearD_cast (v : Fin m → ℚ) (a : Fin m) : ((clearD v a : ℤ) : ℚ) = v a * denL v := by
  have hd := den_dvd_denL v a
  have hd' : ((v a).den : ℤ) ∣ (denL v : ℤ) := Int.natCast_dvd_natCast.2 hd
  have hne : (((v a).den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (v a).den_nz
  simp only [clearD]
  push_cast
  rw [Int.cast_div hd' hne]
  push_cast
  conv_rhs => rw [← Rat.num_div_den (v a)]
  field_simp

lemma foldl_gcd_dvd (v : Fin m → ℤ) : ∀ (L : List (Fin m)) (acc : ℤ),
    L.foldl (fun acc a => (Int.gcd acc (v a) : ℤ)) acc ∣ acc := by
  intro L
  induction L with
  | nil => intro acc; exact dvd_rfl
  | cons z L ih => intro acc; exact (ih _).trans (Int.gcd_dvd_left _ _)

lemma gcdL_foldl (v : Fin m → ℤ) : ∀ (L : List (Fin m)) (acc : ℤ), 0 ≤ acc →
    0 ≤ L.foldl (fun acc a => (Int.gcd acc (v a) : ℤ)) acc ∧
      (∀ a ∈ L, L.foldl (fun acc a => (Int.gcd acc (v a) : ℤ)) acc ∣ v a) ∧
      ∀ r : ℤ, r ∣ acc → (∀ a ∈ L, r ∣ v a) → r ∣ L.foldl (fun acc a => (Int.gcd acc (v a) : ℤ)) acc := by
  intro L
  induction L with
  | nil => intro acc h; exact ⟨h, by simp, fun r hr _ => hr⟩
  | cons a L ih =>
    intro acc h
    obtain ⟨h1, h2, h3⟩ := ih (Int.gcd acc (v a)) (by positivity)
    refine ⟨h1, fun b hb => ?_, fun r hr hrv => h3 r (Int.dvd_coe_gcd hr (hrv a (by simp)))
      fun b hb => hrv b (List.mem_cons_of_mem _ hb)⟩
    rcases List.mem_cons.1 hb with rfl | hb'
    · exact (foldl_gcd_dvd v L _).trans (Int.gcd_dvd_right _ _)
    · exact h2 b hb'

lemma gcdL_spec (v : Fin m → ℤ) :
    0 ≤ gcdL v ∧ (∀ a, gcdL v ∣ v a) ∧ ∀ r : ℤ, (∀ a, r ∣ v a) → r ∣ gcdL v := by
  obtain ⟨h1, h2, h3⟩ := gcdL_foldl v (List.finRange m) 0 le_rfl
  exact ⟨h1, fun a => h2 a (List.mem_finRange a), fun r hr => h3 r (dvd_zero r) fun a _ => hr a⟩

lemma primV_eq {v δ0 c0 : Fin m → ℤ} {r : ℤ} (hr : 0 < r) (hv : ∀ a, v a = r * δ0 a)
    (hc : ∑ a, c0 a * δ0 a = 1) : primV v = δ0 := by
  obtain ⟨g0, gd, gmax⟩ := gcdL_spec v
  have h1 : r ∣ gcdL v := gmax r fun a => ⟨δ0 a, hv a⟩
  have h2 : gcdL v ∣ r := by
    have : gcdL v ∣ ∑ a, c0 a * v a := Finset.dvd_sum fun a _ => (gd a).mul_left _
    have e : ∑ a, c0 a * v a = r := by
      rw [show (∑ a, c0 a * v a) = r * ∑ a, c0 a * δ0 a by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [hv a]; ring, hc, mul_one]
    rwa [e] at this
  have hg : gcdL v = r := Int.dvd_antisymm g0 hr.le h2 h1
  funext a
  simp only [primV, hg, hv a]
  exact Int.mul_ediv_cancel_left _ hr.ne'

/-! ### Injectivity -/

lemma inj_of_int {k : ℕ} (N : Fin k → Fin k → ℤ)
    (h : ∀ y : Fin k → ℤ, (∀ i, ∑ j, N i j * y j = 0) → y = 0) : Inj fun i j => (N i j : ℚ) := by
  intro x hx
  set L := denL x
  have hL : (0 : ℚ) < L := by exact_mod_cast denL_pos x
  have hy := h (clearD x) fun i => by
    have : ((∑ j, N i j * clearD x j : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [clearD_cast]
      rw [show (∑ j, (N i j : ℚ) * (x j * L)) = (∑ j, (N i j : ℚ) * x j) * L by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring, hx i, zero_mul]
    exact_mod_cast this
  funext j
  have := clearD_cast x j
  rw [hy] at this
  simp only [Pi.zero_apply, Int.cast_zero] at this
  rcases mul_eq_zero.1 this.symm with h0 | h0
  · exact h0
  · exact absurd h0 hL.ne'

lemma inj_iff_det {k : ℕ} (N : Fin k → Fin k → ℚ) : Inj N ↔ (Matrix.of N).det ≠ 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro hN ⟨v, hv, hMv⟩
    exact hv (hN v fun i => by have := congr_fun hMv i; simpa [Matrix.mulVec, dotProduct] using this)
  · intro hN x hx
    by_contra hne
    exact hN ⟨x, hne, funext fun i => by simpa [Matrix.mulVec, dotProduct] using hx i⟩

lemma inj_transpose {k : ℕ} {N : Fin k → Fin k → ℚ} (h : Inj N) : Inj fun i j => N j i := by
  rw [inj_iff_det] at h ⊢
  have : Matrix.of (fun i j => N j i) = (Matrix.of N).transpose := rfl
  rw [this, Matrix.det_transpose]; exact h

/-! ### Sums over the first `m - 1` indices -/

lemma emb_val {i : Fin (m - 1)} : ((emb i : Fin m) : ℕ) = i.val := rfl

lemma emb_injective : Function.Injective (emb : Fin (m - 1) → Fin m) := fun i j h => by
  ext; have := congr_arg Fin.val h; simpa [emb_val] using this

lemma sum_emb {α : Type*} [AddCommMonoid α] (f : Fin m → α) (hf : ∀ b : Fin m, m - 1 ≤ b.val → f b = 0) :
    ∑ b, f b = ∑ j : Fin (m - 1), f (emb j) := by
  symm
  refine Finset.sum_of_injOn emb (emb_injective.injOn) (fun _ _ => Finset.mem_univ _) ?_ (fun _ _ => rfl)
  intro b _ hb
  apply hf
  by_contra hlt; push Not at hlt
  exact hb ⟨⟨b.val, hlt⟩, Finset.mem_coe.2 (Finset.mem_univ _), Fin.ext rfl⟩

/-- The last index. -/
def lastF (hm : 0 < m) : Fin m := ⟨m - 1, by omega⟩

lemma sum_split {α : Type*} [AddCommMonoid α] (hm : 0 < m) (f : Fin m → α) :
    ∑ b, f b = ∑ j : Fin (m - 1), f (emb j) + f (lastF hm) := by
  have h1 : ∑ b, f b = ∑ b, (if b = lastF hm then 0 else f b) + f (lastF hm) := by
    have : ∀ b, f b = (if b = lastF hm then 0 else f b) + (if b = lastF hm then f b else 0) := by
      intro b; split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun b _ => this b), Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [h1, sum_emb (fun b => if b = lastF hm then 0 else f b)]
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [if_neg]
    intro h
    have := congr_arg Fin.val h
    simp only [emb_val, lastF] at this
    have := j.isLt
    omega
  · intro b hb
    rw [if_pos (Fin.ext (by simp only [lastF]; have := b.isLt; omega))]

/-! ### The null vector on affine data -/

section Aff

variable {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

lemma lastCol_eq (hm : 0 < m) (a : Fin m) : lastCol R a = R a (lastF hm) := by
  unfold lastCol
  rw [Finset.sum_eq_single (lastF hm)]
  · rw [if_pos (by simp [lastF])]
  · intro b _ hb
    rw [if_neg]
    intro h'
    exact hb (Fin.ext (by simp only [lastF]; have := b.isLt; omega))
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- The extension by zero at the last index. -/
def extL (y : Fin (m - 1) → ℤ) : Fin m → ℤ := fun b => if h : b.val < m - 1 then y ⟨b.val, h⟩ else 0

lemma extL_emb (y : Fin (m - 1) → ℤ) (j : Fin (m - 1)) : extL y (emb j) = y j := by
  simp only [extL, emb_val, dif_pos j.isLt]

lemma inj_subA (hA : AffDataS R e δ0) (hm : 0 < m) : Inj (subA R) := by
  refine inj_of_int (fun i j => R (emb i) (emb j)) fun y hy => ?_
  set z := extL y with hz
  have hpair : ∀ b : Fin m, b.val < m - 1 → ∑ j, R b j * z j = 0 := by
    intro b hb
    rw [sum_emb (fun j => R b j * z j) (fun j hj => by simp [hz, extL, show ¬ j.val < m - 1 by omega])]
    have e1 : b = emb ⟨b.val, hb⟩ := Fin.ext rfl
    rw [e1]
    simp only [hz, extL_emb]
    exact hy ⟨b.val, hb⟩
  have hQ : Q (DA R e) z z = 0 := by
    rw [Q_e_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b.val < m - 1
    · rw [hpair b hb]; ring
    · simp [hz, extL, hb]
  by_contra hne
  have hz0 : z ≠ 0 := by
    intro h0; apply hne; funext j
    have := congr_fun h0 (emb j); rw [hz, extL_emb] at this; exact this
  have := hA.proper z hz0 ⟨lastF hm, by simp [hz, extL, lastF]⟩
  omega

lemma inj_subAT (hA : AffDataS R e δ0) (hm : 0 < m) : Inj (subAT R) :=
  inj_transpose (inj_subA hA hm)

lemma nullQ_eq (hA : AffDataS R e δ0) (hm : 0 < m) (a : Fin m) :
    nullQ R a = (δ0 a : ℚ) / δ0 (lastF hm) := by
  have hl : (δ0 (lastF hm) : ℚ) ≠ 0 := by have := hA.pos (lastF hm); exact_mod_cast this.ne'
  set s := gsolve (m - 1) (subA R) (fun i => -(lastCol R (emb i) : ℚ)) with hs
  have hspec : ∀ i, ∑ j, subA R i j * s j = -(lastCol R (emb i) : ℚ) :=
    gsolve_spec (m - 1) (subA R) (fun i => -(lastCol R (emb i) : ℚ)) (inj_subA hA hm)
  set s' : Fin (m - 1) → ℚ := fun j => (δ0 (emb j) : ℚ) / δ0 (lastF hm) with hs'
  have hspec' : ∀ i, ∑ j, subA R i j * s' j = -(lastCol R (emb i) : ℚ) := by
    intro i
    have hn := hA.null (emb i)
    rw [sum_split hm] at hn
    have hn' : ((∑ j : Fin (m - 1), R (emb i) (emb j) * δ0 (emb j) : ℤ) : ℚ) =
        -((R (emb i) (lastF hm) * δ0 (lastF hm) : ℤ) : ℚ) := by
      rw [← Int.cast_neg]; congr 1; linarith
    push_cast at hn'
    rw [lastCol_eq hm]
    simp only [subA, hs']
    rw [show (∑ j : Fin (m - 1), (R (emb i) (emb j) : ℚ) * ((δ0 (emb j) : ℚ) / δ0 (lastF hm))) =
        (∑ j : Fin (m - 1), (R (emb i) (emb j) : ℚ) * δ0 (emb j)) / δ0 (lastF hm) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring, hn']
    field_simp
  have heq : s = s' := by
    have := inj_subA hA hm (s - s') fun i => by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hspec i, hspec' i, sub_self]
    exact sub_eq_zero.1 this
  unfold nullQ
  simp only [← hs]
  by_cases ha : a.val < m - 1
  · rw [dif_pos ha, heq]
    simp only [hs']
    congr 3 <;> exact Fin.ext rfl
  · rw [dif_neg ha]
    have : a = lastF hm := Fin.ext (by simp only [lastF]; have := a.isLt; omega)
    rw [this, div_self hl]

/-- **The computed null vector is the primitive null vector.** -/
theorem nullV_eq (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) : nullV R = δ0 := by
  set v := nullQ R
  set L := denL v
  have hL : (0 : ℚ) < L := by exact_mod_cast denL_pos v
  have hl : (0 : ℚ) < δ0 (lastF hm) := by exact_mod_cast hA.pos (lastF hm)
  have hcl : ∀ a, ((clearD v a : ℤ) : ℚ) = δ0 a * (L / δ0 (lastF hm)) := by
    intro a; rw [clearD_cast]; show nullQ R a * _ = _; rw [nullQ_eq hA hm]; ring
  set r : ℤ := ∑ a, c0 a * clearD v a with hr
  have hrq : (r : ℚ) = L / δ0 (lastF hm) := by
    rw [hr]; push_cast
    simp only [hcl]
    rw [show (∑ a, (c0 a : ℚ) * ((δ0 a : ℚ) * (L / δ0 (lastF hm)))) =
        ((∑ a, c0 a * δ0 a : ℤ) : ℚ) * (L / δ0 (lastF hm)) by
      push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring, hc]
    simp
  have hrpos : 0 < r := by
    have : (0 : ℚ) < r := by rw [hrq]; exact div_pos hL hl
    exact_mod_cast this
  have hv : ∀ a, clearD v a = r * δ0 a := by
    intro a
    have : ((clearD v a : ℤ) : ℚ) = ((r * δ0 a : ℤ) : ℚ) := by rw [hcl, Int.cast_mul, hrq]; ring
    exact_mod_cast this
  exact primV_eq hrpos hv hc

/-- **The null vector is small.** -/
theorem sum_delta_le (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) :
    ∑ a, δ0 a ≤ 13 * (m + 1) ^ 10 := by
  have h := hA.sgcm
  set a0 := lastF hm
  obtain ⟨p, hp0, hp⟩ := root_string_periodS hA hc (IsRR.simple (C := R) a0)
  have hple := period_le hA hc (IsRR.simple (C := R) a0) hp0 hp
  simp only [Fintype.card_fin] at hple
  set S := ∑ a, δ0 a with hS
  have hS1 : 1 ≤ S := by
    have := Finset.single_le_sum (fun a _ => (hA.pos a).le) (Finset.mem_univ a0)
    have := hA.pos a0; rw [hS]; linarith
  set u := UGFinite.e a0 + p • δ0 with hu
  have hur : IsRR R u := (hp p).2 dvd_rfl
  have hu0 : ∀ k, 0 ≤ u k := fun k => by
    simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := e_nonneg a0 k; have := hA.pos k; nlinarith
  have hhtu : ht u = 1 + p * S := by
    simp only [ht, hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i, UGFinite.e a0 i) = ht (UGFinite.e a0) from rfl, ht_e]
  set T0 := ((p * S - 1) / 4).toNat with hT0
  have hpS : 1 ≤ p * S := by nlinarith
  have hT0' : (T0 : ℤ) = (p * S - 1) / 4 := Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) (by norm_num))
  have hlt : 4 * (T0 : ℤ) + 1 < ht u := by rw [hhtu, hT0']; omega
  obtain ⟨xs, js, h0, hg⟩ := exists_greedy hA T0 u hur hu0 hlt
  have hbox : ∀ k, xs 0 k ≤ ((p + 1).toNat : ℤ) * δ0 k := by
    intro k
    rw [h0, Int.toNat_of_nonneg (by omega)]
    simp only [hu, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : UGFinite.e a0 k ≤ δ0 k := by
      rw [e_apply]; split_ifs
      · exact hA.pos k
      · exact (hA.pos k).le
    nlinarith
  have hlen := descent_length_box hA hc (p + 1).toNat hg (h0 ▸ hur) (h0 ▸ hu0) hbox
  simp only [Fintype.card_fin] at hlen
  have hlen' : (T0 : ℤ) + 1 ≤ ((p + 1).toNat + 1 : ℤ) * (m + 1) ^ 10 := by exact_mod_cast hlen
  have hpn : ((p + 1).toNat : ℤ) = p + 1 := Int.toNat_of_nonneg (by omega)
  rw [hpn] at hlen'
  have h4 : p * S ≤ 4 * T0 + 4 := by rw [hT0']; omega
  set M : ℤ := (m + 1) ^ 10 with hMdef
  have hM : (0 : ℤ) < M := by positivity
  have h6 : p * S ≤ 4 * (p + 2) * M := by nlinarith
  have h7 : p * S ≤ p * (12 * M) := by nlinarith
  have h8 : S ≤ 12 * M := le_of_mul_le_mul_left h7 hp0
  linarith

lemma nullOK_eq (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (hm : 0 < m) : nullOK R (nullV R) = true := by
  rw [nullV_eq hA hc hm]
  simp only [nullOK, decide_eq_true_eq]
  refine ⟨hA.pos, hA.null, ?_⟩
  have := sum_delta_le hA hc hm
  simp only [Dcap]; push_cast; exact this

end Aff

end SkewUG

end QuiverMutation
