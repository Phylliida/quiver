import QuiverMutation.SimpleDesc.SData
import QuiverMutation.LinN.RootCount

/-!
# SDESC: marks of kinds I and III (indefinite) (§§6–8)

For an abstract stretch (`SF`):

* `SF.mark_sum`, `SF.mark_sumP`: marks with pivot `i` inside an interval contribute to `T_i` and to `P`;
* `SF.lemma61` (**Lemma 6.1**): ordinary steps with pivots in a positive definite set number at most `4|F|²`
  (`LinN.play_length_sq`);
* `SF.last_fire` (**(E3)**): after a block of ordinary steps, every fired label `c` has `p_c ≥ −max R`;
* `SF.kindI_bound`, `SF.kindIII_indef_bound`: the number of marks of one key (§8, kinds I and III indefinite).
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SF

variable {D : SD ι} {μ : ℤ} {ℓ : ℕ} (hF : SF D μ ℓ)
include hF

lemma a_le_R {ρ : ℕ} (hρ : ρ < ℓ) : D.a ρ ≤ D.R ρ := by
  rcases (show D.k ρ = 0 ∨ 1 ≤ D.k ρ by have := hF.k0 ρ hρ; omega) with hk | hk
  · rw [hF.ord ρ hρ hk]
  · obtain ⟨ha, hL, -⟩ := hF.shift ρ hρ hk; nlinarith

/-- Marks with pivot `i` in `[s₀, s₁)` contribute to `T_i`. -/
lemma mark_sum {J : Finset ι} {i : ι} (hi : i ∈ J) {s₀ s₁ : ℕ} (hs₁ : s₁ ≤ ℓ) (M : Finset ℕ)
    (hM : ∀ τ ∈ M, s₀ ≤ τ ∧ τ < s₁ ∧ D.piv τ = i) : ∑ τ ∈ M, D.a τ ≤ D.Tv J s₀ s₁ i := by
  have hsub : M ⊆ Ico s₀ s₁ := fun τ hτ => mem_Ico.2 ⟨(hM τ hτ).1, (hM τ hτ).2.1⟩
  calc ∑ τ ∈ M, D.a τ = ∑ τ ∈ M, if D.piv τ ∈ J ∧ D.piv τ = i then D.a τ else 0 :=
        Finset.sum_congr rfl fun τ hτ => by rw [if_pos ⟨(hM τ hτ).2.2 ▸ hi, (hM τ hτ).2.2⟩]
    _ ≤ D.Tv J s₀ s₁ i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ => by
        split_ifs
        · have := hF.a_pos (ρ := τ) (by have := (mem_Ico.1 hτ).2; omega); omega
        · exact le_rfl

lemma mark_sumP {J : Finset ι} {s₀ s₁ : ℕ} (hs₁ : s₁ ≤ ℓ) (M : Finset ℕ)
    (hM : ∀ τ ∈ M, s₀ ≤ τ ∧ τ < s₁ ∧ D.piv τ ∈ J) :
    ∑ τ ∈ M, D.a τ * (D.R τ - D.a τ) ≤ D.Pv J s₀ s₁ := by
  have hsub : M ⊆ Ico s₀ s₁ := fun τ hτ => mem_Ico.2 ⟨(hM τ hτ).1, (hM τ hτ).2.1⟩
  calc ∑ τ ∈ M, D.a τ * (D.R τ - D.a τ) = ∑ τ ∈ M, if D.piv τ ∈ J then D.a τ * (D.R τ - D.a τ) else 0 :=
        Finset.sum_congr rfl fun τ hτ => by rw [if_pos (hM τ hτ).2.2]
    _ ≤ D.Pv J s₀ s₁ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun τ hτ _ => by
        split_ifs
        · have hτ' : τ < ℓ := by have := (mem_Ico.1 hτ).2; omega
          exact mul_nonneg (by have := hF.a_pos hτ'; omega) (by have := hF.a_le_R hτ'; omega)
        · exact le_rfl

/-- An ordinary step at `c` leaves `p_c = −R`. -/
lemma ord_self {ρ : ℕ} (hρ : ρ < ℓ) (hk : D.k ρ = 0) : D.p (ρ + 1) (D.piv ρ) = -D.R ρ := by
  have hG := hF.gcm
  rw [hF.pstep ρ hρ _ (hF.piv_mem ρ hρ)]
  simp only [SD.t, hk, zero_smul, add_zero, gv_smul, gv_single, hG.diag, hF.ord ρ hρ hk]
  simp only [SD.R]; ring

/-- An ordinary step elsewhere does not lower `p_c`. -/
lemma ord_other {ρ : ℕ} (hρ : ρ < ℓ) (hk : D.k ρ = 0) {c : ι} (hc : c ∈ D.S) (hcp : D.piv ρ ≠ c) :
    D.p ρ c ≤ D.p (ρ + 1) c := by
  have hG := hF.gcm
  rw [hF.pstep ρ hρ c hc]
  simp only [SD.t, hk, zero_smul, add_zero, gv_smul, gv_single]
  have := hG.off c (D.piv ρ) (Ne.symm hcp)
  have := hF.a_pos hρ
  nlinarith

/-- **(E3)** After a block `[s₀, s₁)` of ordinary steps, a label `c` fired in the block has
`p_{s₁}(c) ≥ −R_τ` for some step `τ` of the block with pivot `c`. -/
lemma last_fire {s₀ s₁ : ℕ} (hs₁ : s₁ ≤ ℓ) (hord : ∀ ρ, s₀ ≤ ρ → ρ < s₁ → D.k ρ = 0) {c : ι}
    {τ : ℕ} (hτ : s₀ ≤ τ ∧ τ < s₁ ∧ D.piv τ = c) :
    ∃ τ', s₀ ≤ τ' ∧ τ' < s₁ ∧ D.piv τ' = c ∧ -D.R τ' ≤ D.p s₁ c := by
  classical
  set M := (Ico s₀ s₁).filter fun ρ => D.piv ρ = c
  have hne : M.Nonempty := ⟨τ, mem_filter.2 ⟨mem_Ico.2 ⟨hτ.1, hτ.2.1⟩, hτ.2.2⟩⟩
  set τ' := M.max' hne
  have hτ' := mem_filter.1 (M.max'_mem hne)
  have hτ'1 := mem_Ico.1 hτ'.1
  have hcS : c ∈ D.S := hτ'.2 ▸ hF.piv_mem τ' (by omega)
  refine ⟨τ', hτ'1.1, hτ'1.2, hτ'.2, ?_⟩
  have key : ∀ ρ, τ' + 1 ≤ ρ → ρ ≤ s₁ → -D.R τ' ≤ D.p ρ c := by
    intro ρ h1 h2
    induction ρ, h1 using Nat.le_induction with
    | base =>
      have := hF.ord_self (ρ := τ') (by omega) (hord τ' hτ'1.1 hτ'1.2)
      rw [hτ'.2] at this; omega
    | succ ρ hρ ih =>
      refine (ih (by omega)).trans (hF.ord_other (by omega) (hord ρ (by omega) (by omega)) hcS ?_)
      intro e
      have : ρ ∈ M := mem_filter.2 ⟨mem_Ico.2 ⟨by omega, by omega⟩, e⟩
      have := M.le_max' ρ this
      omega
  exact key s₁ (by omega) le_rfl

/-! ### Lemma 6.1 -/

omit hF in
lemma sum_subtype_eq {F : Finset ι} (f : ι → ℤ) (hf : ∀ c, c ∉ F → f c = 0) :
    ∑ c, f c = ∑ c : F, f c := by
  rw [← Finset.sum_subset (subset_univ F) (fun c _ hc => hf c hc), Finset.sum_coe_sort F f]

omit hF in
lemma gcm_sub {G : Matrix ι ι ℤ} (hG : GCM G) (F : Finset ι) : GCM (fun a b : F => G a b) where
  diag a := hG.diag a
  off a b h := hG.off a b (fun e => h (Subtype.ext e))
  symm a b := hG.symm a b

omit hF in
lemma posDef_sub {G : Matrix ι ι ℤ} {F : Finset ι} (hpd : PDon G F) : PosDefZ (fun a b : F => G a b) := by
  intro x hx
  classical
  set x' : ι → ℤ := fun c => if h : c ∈ F then x ⟨c, h⟩ else 0
  have hx' : ∀ c, c ∉ F → x' c = 0 := fun c hc => by simp [x', hc]
  have hne : x' ≠ 0 := by
    intro h0; apply hx; funext a
    have := congrFun h0 a; simpa [x', a.2] using this
  have := hpd x' hx' hne
  have e : Q G x' x' = Q (fun a b : F => G a b) x x := by
    unfold Q
    rw [sum_subtype_eq (F := F) (fun i => ∑ j, x' i * G i j * x' j) (fun c hc => by simp [hx' c hc])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_subtype_eq (F := F) (fun j => x' a * G a j * x' j) (fun c hc => by simp [hx' c hc])]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [x', a.2, b.2]
  rwa [e] at this

/-- **Lemma 6.1.** A block of `m` ordinary steps whose pivots form a positive definite set `F` has
`m ≤ 4|F|²`. -/
lemma lemma61 {s₀ m : ℕ} (hs : s₀ + m ≤ ℓ) (hord : ∀ ρ, s₀ ≤ ρ → ρ < s₀ + m → D.k ρ = 0) {F : Finset ι}
    (hFS : F ⊆ D.S) (hpiv : ∀ ρ, s₀ ≤ ρ → ρ < s₀ + m → D.piv ρ ∈ F) (hpd : PDon D.G F) :
    m ≤ 4 * F.card ^ 2 := by
  have hG := hF.gcm
  rcases Nat.eq_zero_or_pos m with hm | hm
  · rw [hm]; exact Nat.zero_le _
  have := LinN.play_length_sq (gcm_sub hG F) (posDef_sub hpd)
    (p := fun t (a : F) => D.p (s₀ + t) a)
    (j := fun t => ⟨D.piv (s₀ + min t (m - 1)), hpiv _ (by omega) (by omega)⟩)
    (T := m) (fun t ht => ?_) (fun t ht => ?_)
  · simpa using this
  · have hmin : min t (m - 1) = t := Nat.min_eq_left (by omega)
    funext a
    have hρ : s₀ + t < ℓ := by omega
    have hk := hord (s₀ + t) (by omega) (by omega)
    simp only [UGCharge.fire, hmin]
    rw [show s₀ + (t + 1) = s₀ + t + 1 by ring, hF.pstep _ hρ a (hFS a.2)]
    simp only [SD.t, hk, zero_smul, add_zero, gv_smul, gv_single, hF.ord _ hρ hk, SD.R]
    ring
  · have hmin : min t (m - 1) = t := Nat.min_eq_left (by omega)
    simp only [hmin]
    exact hF.Rpos _ (by omega)

/-! ### Chunks -/

omit [Fintype ι] [DecidableEq ι] hF in
lemma chunk_lt {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch) {q q' : ℕ}
    (h : q < q') : σ q < σ q' := by
  have h1 := (hσ q).2; have h2 := (hσ q').1
  have : (q + 1) * ch ≤ q' * ch := Nat.mul_le_mul_right _ h
  omega

omit [Fintype ι] [DecidableEq ι] hF in
/-- Marks of distinct chunks are distinct steps. -/
lemma marks_card {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch) (Qs : Finset ℕ) :
    ((Qs).image σ).card = Qs.card := by
  refine card_image_of_injOn fun q _ q' _ h => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := chunk_lt hσ h'; simp only at h; omega
  · have := chunk_lt hσ h'; simp only at h; omega

/-! ### Kind I -/

/-- **§8, kind I.** Marks of one key `(I, i, s)` (with `r = 2^s ≤ R < 2r`) number at most
`1 + 4 (2310 N + N²)(K + 1)`. -/
lemma kindI_bound {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch) {Qs : Finset ℕ}
    (hQℓ : ∀ q ∈ Qs, σ q < ℓ) (hI : ∀ q ∈ Qs, ¬ PSDJ D.G (D.C (σ q))) {i : ι}
    (hpiv : ∀ q ∈ Qs, D.piv (σ q) = i) {r : ℤ} (hr : 1 ≤ r) (hR : ∀ q ∈ Qs, r ≤ D.R (σ q) ∧ D.R (σ q) < 2 * r)
    (hK : 1 ≤ D.K) :
    (Qs.card : ℤ) ≤ 1 + 4 * (2310 * Fintype.card ι + Fintype.card ι ^ 2) * (D.K + 1) := by
  classical
  rcases Nat.lt_or_ge Qs.card 2 with hc | hc
  · have : (Qs.card : ℤ) ≤ 1 := by exact_mod_cast (show Qs.card ≤ 1 by omega)
    have : (0 : ℤ) ≤ 4 * (2310 * Fintype.card ι + Fintype.card ι ^ 2) * (D.K + 1) := by positivity
    linarith
  have hne : Qs.Nonempty := card_pos.1 (by omega)
  set q₁ := Qs.min' hne
  set qm := Qs.max' hne
  have hq₁ := Qs.min'_mem hne
  have hqm := Qs.max'_mem hne
  have hlt : q₁ < qm := Finset.min'_lt_max'_of_card Qs (by omega)
  set s₀ := σ q₁
  set s₁ := σ qm
  have hs01 : s₀ < s₁ := chunk_lt hσ hlt
  have hs₁ : s₁ ≤ ℓ := (hQℓ qm hqm).le
  set J := D.C s₀
  have hJne : J.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    apply hI q₁ hq₁
    rw [show D.C (σ q₁) = J from rfl, h]
    intro x hx
    have : x = 0 := funext fun c => hx c (by simp)
    subst this; simp [Q]
  obtain ⟨c0, hc0⟩ := hJne
  have hpivV : D.piv s₀ ∈ D.V s₀ := by
    have := mem_filter.1 hc0
    by_contra hni
    rcases Relation.ReflTransGen.cases_head this.2 with h | ⟨b, hb, -⟩
    · exact hni (h ▸ this.1)
    · exact hni hb.1
  have hiJ : i ∈ J := by rw [← hpiv q₁ hq₁]; exact mem_comp_self hpivV
  have hJV : J ⊆ D.V s₀ := comp_subset _ _ _
  have hJS : J ⊆ D.S := hJV.trans (filter_subset _ _)
  set T := D.Tv J s₀ s₁
  have hT0 : ∀ c, 0 ≤ T c := hF.Tv_nonneg hs₁
  have hTs : ∀ c, c ∉ J → T c = 0 := fun c hc => SF.Tv_supp hc
  set b := 2 * (D.K + 1) * r
  have hlow : ∀ l ∈ J, -b ≤ gv D.G T l := by
    intro l hl
    have h1 := hF.qmono hJS le_rfl hs01.le hs₁ l hl
    rw [Tv_self] at h1
    have hz : gv D.G (0 : ι → ℤ) l = 0 := by simp [gv]
    rw [hz] at h1
    have h2 : -D.K * D.R s₀ ≤ D.p s₀ l := (mem_filter.1 (hJV hl)).2.2
    have h3 : D.p s₁ l ≤ D.R s₁ := hF.Rmax s₁ (hQℓ qm hqm) l (hJS hl)
    have h4 := hR q₁ hq₁; have h5 := hR qm hqm
    have : D.K * D.R s₀ ≤ D.K * (2 * r) := mul_le_mul_of_nonneg_left h4.2.le (by omega)
    simp only [b]; nlinarith
  have hb0 : 0 ≤ b := by simp only [b]; positivity
  have hcon : CutConn D.G J := comp_cutConn (fun a c => hF.gcm.symm a c) _ _
  have hup := path_bound hF.gcm hcon (hI q₁ hq₁) hT0 hTs hb0 hlow i hiJ
  -- lower bound from the marks
  set M := (Qs.erase qm).image σ
  have hMcard : M.card = Qs.card - 1 := by rw [marks_card hσ, card_erase_of_mem hqm]
  have hM : ∀ τ ∈ M, s₀ ≤ τ ∧ τ < s₁ ∧ D.piv τ = i := by
    intro τ hτ
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
    obtain ⟨hqne, hqQ⟩ := mem_erase.1 hq
    have hqlt : q < qm := lt_of_le_of_ne (Qs.le_max' q hqQ) hqne
    refine ⟨?_, chunk_lt hσ hqlt, hpiv q hqQ⟩
    rcases eq_or_lt_of_le (Qs.min'_le q hqQ) with h | h
    · rw [← h]
    · exact (chunk_lt hσ h).le
  have hsum := hF.mark_sum hiJ hs₁ M hM
  have hlow2 : (M.card : ℤ) * r ≤ 2 * ∑ τ ∈ M, D.a τ := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun τ hτ => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
    have := hF.aR (σ q) (hQℓ q (mem_erase.1 hq).2)
    have := (hR q (mem_erase.1 hq).2).1
    omega
  have hJc : J.card ≤ Fintype.card ι := card_le_univ J
  have hJc' : (2310 * (J.card : ℤ) + J.card ^ 2) ≤ 2310 * Fintype.card ι + Fintype.card ι ^ 2 := by
    have : (J.card : ℤ) ≤ Fintype.card ι := by exact_mod_cast hJc
    have h0 : (0 : ℤ) ≤ J.card := Nat.cast_nonneg _
    nlinarith
  have hMc : (M.card : ℤ) = Qs.card - 1 := by
    rw [hMcard, Nat.cast_sub (by omega : 1 ≤ Qs.card)]; simp
  have : (M.card : ℤ) * r ≤ 2 * ((2310 * Fintype.card ι + Fintype.card ι ^ 2) * b) := by
    have := mul_le_mul_of_nonneg_right hJc' hb0
    nlinarith
  rw [hMc] at this
  simp only [b] at this
  have hP : (0 : ℤ) ≤ 2310 * Fintype.card ι + Fintype.card ι ^ 2 := by positivity
  nlinarith

/-! ### Kind III, indefinite -/

/-- Hypotheses on the marks of kind III chunks. -/
structure KIII (D : SD ι) (ℓ ch : ℕ) (σ : ℕ → ℕ) (Jq : ℕ → Finset ι) (Qs : Finset ℕ) (i : ι) (r : ℤ) :
    Prop where
  full : ∀ q ∈ Qs, (q + 1) * ch ≤ ℓ
  ord : ∀ q ∈ Qs, ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.k ρ = 0
  fired : ∀ q ∈ Qs, ∀ c ∈ Jq q, ∃ ρ, q * ch ≤ ρ ∧ ρ < (q + 1) * ch ∧ D.piv ρ = c
  sub : ∀ q ∈ Qs, Jq q ⊆ D.S
  conn : ∀ q ∈ Qs, CutConn D.G (Jq q)
  mem : ∀ q ∈ Qs, D.piv (σ q) ∈ Jq q
  max : ∀ q ∈ Qs, ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.piv ρ ∈ Jq q → D.R ρ ≤ D.R (σ q)
  piv : ∀ q ∈ Qs, D.piv (σ q) = i
  R : ∀ q ∈ Qs, r ≤ D.R (σ q) ∧ D.R (σ q) < 2 * r

/-- Common setup of kind III: with `e₁` the end of the first chunk, `p_{e₁} ≥ −2r` on `J`, and the middle marks
give `(|Qs| − 2) r ≤ T_i`. -/
lemma kindIII_setup {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch) {Jq : ℕ → Finset ι}
    {Qs : Finset ℕ} {i : ι} {r : ℤ} (h3 : KIII D ℓ ch σ Jq Qs i r) (hc : 2 ≤ Qs.card) :
    ∃ q₁ ∈ Qs, (∀ q ∈ Qs, q₁ ≤ q) ∧ ∃ qm ∈ Qs, q₁ < qm ∧ (q₁ + 1) * ch ≤ σ qm ∧ σ qm < ℓ ∧
      (∀ l ∈ Jq q₁, -(2 * r) < D.p ((q₁ + 1) * ch) l) ∧
      ((Qs.card : ℤ) - 2) * r ≤ D.Tv (Jq q₁) ((q₁ + 1) * ch) (σ qm) i := by
  have hne : Qs.Nonempty := card_pos.1 (by omega)
  set q₁ := Qs.min' hne
  set qm := Qs.max' hne
  have hq₁ := Qs.min'_mem hne
  have hqm := Qs.max'_mem hne
  have hlt : q₁ < qm := Finset.min'_lt_max'_of_card Qs (by omega)
  have he1 : (q₁ + 1) * ch ≤ σ qm := le_trans (Nat.mul_le_mul_right _ hlt) (hσ qm).1
  have hs₁ : σ qm < ℓ := by have := (hσ qm).2; have := h3.full qm hqm; omega
  refine ⟨q₁, hq₁, fun q hq => Qs.min'_le q hq, qm, hqm, hlt, he1, hs₁, fun l hl => ?_, ?_⟩
  · obtain ⟨ρ, h1, h2, h3'⟩ := h3.fired q₁ hq₁ l hl
    obtain ⟨τ', a1, a2, a3, a4⟩ := hF.last_fire (h3.full q₁ hq₁) (h3.ord q₁ hq₁) ⟨h1, h2, h3'⟩
    have := h3.max q₁ hq₁ τ' a1 a2 (a3 ▸ hl)
    have := (h3.R q₁ hq₁).2
    omega
  · have hiJ : i ∈ Jq q₁ := h3.piv q₁ hq₁ ▸ h3.mem q₁ hq₁
    set M := ((Qs.erase qm).erase q₁).image σ
    have hMcard : M.card = Qs.card - 2 := by
      rw [marks_card hσ, card_erase_of_mem (mem_erase.2 ⟨ne_of_lt hlt, hq₁⟩), card_erase_of_mem hqm]
      omega
    have hM : ∀ τ ∈ M, (q₁ + 1) * ch ≤ τ ∧ τ < σ qm ∧ D.piv τ = i := by
      intro τ hτ
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
      obtain ⟨hq1, hq⟩ := mem_erase.1 hq
      obtain ⟨hqm', hqQ⟩ := mem_erase.1 hq
      have a1 : q₁ < q := lt_of_le_of_ne (Qs.min'_le q hqQ) (Ne.symm hq1)
      have a2 : q < qm := lt_of_le_of_ne (Qs.le_max' q hqQ) hqm'
      exact ⟨le_trans (Nat.mul_le_mul_right _ a1) (hσ q).1, chunk_lt hσ a2, h3.piv q hqQ⟩
    have hsum := hF.mark_sum hiJ hs₁.le M hM
    have hlow : (M.card : ℤ) * r ≤ ∑ τ ∈ M, D.a τ := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun τ hτ => ?_
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hτ
      have hqQ := (mem_erase.1 (mem_erase.1 hq).2).2
      have hρ : σ q < ℓ := by have := (hσ q).2; have := h3.full q hqQ; omega
      rw [hF.ord _ hρ (h3.ord q hqQ _ (hσ q).1 (hσ q).2)]
      exact (h3.R q hqQ).1
    have hMc : (M.card : ℤ) = Qs.card - 2 := by
      rw [hMcard, Nat.cast_sub (by omega : 2 ≤ Qs.card)]; simp
    rw [← hMc]; linarith

/-- **§8, kind III, indefinite.** -/
lemma kindIII_indef_bound {ch : ℕ} {σ : ℕ → ℕ} (hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch)
    {Jq : ℕ → Finset ι} {Qs : Finset ℕ} {i : ι} {r : ℤ} (hr : 1 ≤ r) (h3 : KIII D ℓ ch σ Jq Qs i r)
    (hind : ∀ q₁ ∈ Qs, (∀ q ∈ Qs, q₁ ≤ q) → ¬ PSDJ D.G (Jq q₁)) :
    (Qs.card : ℤ) ≤ 2 + 4 * (2310 * Fintype.card ι + Fintype.card ι ^ 2) := by
  rcases Nat.lt_or_ge Qs.card 3 with hc | hc
  · have : (Qs.card : ℤ) ≤ 2 := by exact_mod_cast (show Qs.card ≤ 2 by omega)
    have : (0 : ℤ) ≤ 4 * (2310 * Fintype.card ι + Fintype.card ι ^ 2) := by positivity
    linarith
  obtain ⟨q₁, hq₁, hmin, qm, hqm, hlt, he1, hs₁, hp1, hT⟩ := hF.kindIII_setup hσ h3 (by omega)
  set J := Jq q₁
  have hJS := h3.sub q₁ hq₁
  have hiJ : i ∈ J := h3.piv q₁ hq₁ ▸ h3.mem q₁ hq₁
  set T := D.Tv J ((q₁ + 1) * ch) (σ qm)
  have hlow : ∀ l ∈ J, -(4 * r) ≤ gv D.G T l := by
    intro l hl
    have h1 := hF.qmono hJS le_rfl he1 hs₁.le l hl
    rw [Tv_self] at h1
    have hz : gv D.G (0 : ι → ℤ) l = 0 := by simp [gv]
    rw [hz] at h1
    have h2 := hF.Rmax (σ qm) hs₁ l (hJS hl)
    have h4 := (h3.R qm hqm).2
    have h5 := hp1 l hl
    linarith
  have hup := path_bound hF.gcm (h3.conn q₁ hq₁) (hind q₁ hq₁ hmin) (hF.Tv_nonneg hs₁.le)
    (fun c hc => SF.Tv_supp hc) (by omega : (0 : ℤ) ≤ 4 * r) hlow i hiJ
  have hJc : (J.card : ℤ) ≤ Fintype.card ι := by exact_mod_cast card_le_univ J
  have h0 : (0 : ℤ) ≤ J.card := Nat.cast_nonneg _
  have hJc' : (2310 * (J.card : ℤ) + J.card ^ 2) ≤ 2310 * Fintype.card ι + Fintype.card ι ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hJc' (by omega : (0 : ℤ) ≤ 4 * r)
  nlinarith

end SF

end QuiverMutation.SimpleDesc
