import QuiverMutation.SimpleDesc.KindsAff

/-!
# SDESC: the length of a stretch (§§6–8 assembled)

`SF.stretch_bound`: a stretch of `ℓ` steps (abstract form `SF`, eligibility constant `K`, null-vector entries
`≤ μ`, heights `< 2^Z`) has `ℓ ≤ (4N² + 1)(3 N Z · Mk + 1)` with `N = |ι|` and
`Mk = 2 + 4(2310N + N²)(K + 1) + 278 N K² + 81 μ N K²` (the marks per key, §8). Every full chunk of `4N² + 1`
steps carries a mark of one of three kinds (`chunk_mark`, using Lemma 6.1 for kind III).
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Marks per key. -/
def Mk (N : ℕ) (K μ : ℤ) : ℤ := 2 + 4 * (2310 * N + N ^ 2) * (K + 1) + 278 * N * K ^ 2 + 81 * μ * N * K ^ 2

namespace SF

variable {D : SD ι} {μ : ℤ} {ℓ : ℕ} (hF : SF D μ ℓ)
include hF

/-- The mark of a chunk: kind `0` (I), `1` (II) or `2` (III) with its properties. -/
def MarkP (D : SD ι) (ℓ ch q : ℕ) (t : Fin 3) (s : ℕ) (J : Finset ι) : Prop :=
  q * ch ≤ s ∧ s < (q + 1) * ch ∧ ((q + 1) * ch ≤ ℓ →
    (t = 0 ∧ ¬ PSDJ D.G (D.C s)) ∨
    (t = 1 ∧ 1 ≤ D.k s ∧ ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → PSDJ D.G (D.C ρ)) ∨
    (t = 2 ∧ (∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.k ρ = 0 ∧ PSDJ D.G (D.C ρ)) ∧
      (∀ c ∈ J, ∃ ρ, q * ch ≤ ρ ∧ ρ < (q + 1) * ch ∧ D.piv ρ = c) ∧ J ⊆ D.S ∧ CutConn D.G J ∧
      ¬ PDon D.G J ∧ D.piv s ∈ J ∧
      ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.piv ρ ∈ J → D.R ρ ≤ D.R s))

/-- **§6.** Every chunk of `4N² + 1` steps has a mark. -/
lemma chunk_mark (q : ℕ) :
    ∃ t s J, MarkP D ℓ (4 * Fintype.card ι ^ 2 + 1) q t s J := by
  classical
  set ch := 4 * Fintype.card ι ^ 2 + 1
  by_cases hfull : (q + 1) * ch ≤ ℓ
  swap
  · exact ⟨0, q * ch, ∅, le_rfl, by nlinarith, fun h => absurd h hfull⟩
  by_cases hI : ∃ ρ, q * ch ≤ ρ ∧ ρ < (q + 1) * ch ∧ ¬ PSDJ D.G (D.C ρ)
  · obtain ⟨ρ, h1, h2, h3⟩ := hI
    exact ⟨0, ρ, ∅, h1, h2, fun _ => Or.inl ⟨rfl, h3⟩⟩
  push_neg at hI
  by_cases hII : ∃ ρ, q * ch ≤ ρ ∧ ρ < (q + 1) * ch ∧ 1 ≤ D.k ρ
  · obtain ⟨ρ, h1, h2, h3⟩ := hII
    exact ⟨1, ρ, ∅, h1, h2, fun _ => Or.inr (Or.inl ⟨rfl, h3, hI⟩)⟩
  push_neg at hII
  have hord : ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.k ρ = 0 := fun ρ h1 h2 => by
    have := hII ρ h1 h2; have := hF.k0 ρ (by nlinarith); omega
  set F := (Ico (q * ch) ((q + 1) * ch)).image D.piv
  have hFS : F ⊆ D.S := fun c hc => by
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hc
    exact hF.piv_mem ρ (by have := (mem_Ico.1 hρ).2; nlinarith)
  have hnpd : ¬ PDon D.G F := by
    intro hpd
    have := hF.lemma61 (s₀ := q * ch) (m := ch) (by nlinarith) (fun ρ h1 h2 => hord ρ h1 (by nlinarith))
      hFS (fun ρ h1 h2 => mem_image.2 ⟨ρ, mem_Ico.2 ⟨h1, by nlinarith⟩, rfl⟩) hpd
    have hFc : F.card ≤ Fintype.card ι := card_le_univ F
    have : F.card ^ 2 ≤ Fintype.card ι ^ 2 := Nat.pow_le_pow_left hFc 2
    omega
  obtain ⟨J, hJF, hJne, hJnpd, hJcon⟩ := exists_conn_nonPD (fun a b => hF.gcm.symm a b) hnpd
  set M := (Ico (q * ch) ((q + 1) * ch)).filter fun ρ => D.piv ρ ∈ J
  have hMne : M.Nonempty := by
    obtain ⟨c, hc⟩ := hJne
    obtain ⟨ρ, hρ, hρc⟩ := mem_image.1 (hJF hc)
    exact ⟨ρ, mem_filter.2 ⟨hρ, hρc ▸ hc⟩⟩
  obtain ⟨s, hsM, hsmax⟩ := M.exists_max_image D.R hMne
  obtain ⟨hs1, hs2⟩ := mem_filter.1 hsM
  refine ⟨2, s, J, (mem_Ico.1 hs1).1, (mem_Ico.1 hs1).2, fun _ => Or.inr (Or.inr ⟨rfl,
    fun ρ h1 h2 => ⟨hord ρ h1 h2, hI ρ h1 h2⟩, fun c hc => ?_, hJF.trans hFS, hJcon, hJnpd, hs2,
    fun ρ h1 h2 h3 => hsmax ρ (mem_filter.2 ⟨mem_Ico.2 ⟨h1, h2⟩, h3⟩)⟩)⟩
  obtain ⟨ρ, hρ, hρc⟩ := mem_image.1 (hJF hc)
  exact ⟨ρ, (mem_Ico.1 hρ).1, (mem_Ico.1 hρ).2, hρc⟩

/-- **The stretch bound (§§6–8).** -/
theorem stretch_bound {Z : ℕ} (hZ : D.H 0 < 2 ^ Z) (hμ : 1 ≤ μ) (hK : 1 ≤ D.K) :
    (ℓ : ℤ) ≤ (4 * Fintype.card ι ^ 2 + 1) * (3 * Fintype.card ι * Z * Mk (Fintype.card ι) D.K μ + 1) := by
  classical
  set N := Fintype.card ι
  set ch := 4 * N ^ 2 + 1 with hch
  choose t σ Jq hm using hF.chunk_mark
  have hσ : ∀ q, q * ch ≤ σ q ∧ σ q < (q + 1) * ch := fun q => ⟨(hm q).1, (hm q).2.1⟩
  set Q := range (ℓ / ch)
  have hfull : ∀ q ∈ Q, (q + 1) * ch ≤ ℓ := fun q hq => by
    have h1 : q + 1 ≤ ℓ / ch := mem_range.1 hq
    exact le_trans (Nat.mul_le_mul_right ch h1) (Nat.div_mul_le_self ℓ ch)
  have hσℓ : ∀ q ∈ Q, σ q < ℓ := fun q hq => lt_of_lt_of_le (hσ q).2 (hfull q hq)
  set sc : ℕ → ℕ := fun q => Nat.log 2 (D.R (σ q)).toNat
  have hRsc : ∀ q ∈ Q, (2 : ℤ) ^ sc q ≤ D.R (σ q) ∧ D.R (σ q) < 2 * 2 ^ sc q ∧ sc q < Z := by
    intro q hq
    have hR0 := hF.Rpos (σ q) (hσℓ q hq)
    have hne : (D.R (σ q)).toNat ≠ 0 := by omega
    have h1 := Nat.pow_log_le_self 2 hne
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (D.R (σ q)).toNat
    have hc : (((D.R (σ q)).toNat : ℕ) : ℤ) = D.R (σ q) := Int.toNat_of_nonneg hR0.le
    have hlt : D.R (σ q) < 2 ^ Z := by
      have := (hF.R_lt_H (hσℓ q hq)).1
      have := hF.H_anti (Nat.zero_le (σ q)) (hσℓ q hq).le
      have := hF.Hpos 0 (Nat.zero_le _)
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [← hc]; exact_mod_cast h1
    · rw [← hc]; have : (D.R (σ q)).toNat < 2 * 2 ^ sc q := by rw [← pow_succ']; exact h2
      exact_mod_cast this
    · refine Nat.log_lt_of_lt_pow hne ?_
      have : ((D.R (σ q)).toNat : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by rw [hc]; push_cast; exact hlt
      exact_mod_cast this
  set key : ℕ → Fin 3 × ι × ℕ := fun q => (t q, D.piv (σ q), sc q)
  have hMk0 : 0 ≤ 4 * (2310 * (N : ℤ) + N ^ 2) * (D.K + 1) := by positivity
  have hMk1 : 0 ≤ 278 * (N : ℤ) * D.K ^ 2 := by positivity
  have hMk2 : 0 ≤ 81 * μ * (N : ℤ) * D.K ^ 2 := by
    have : (0 : ℤ) ≤ μ := by omega
    positivity
  -- the marks of one key
  have hfib : ∀ κ : Fin 3 × ι × ℕ, ((Q.filter fun q => key q = κ).card : ℤ) ≤ Mk N D.K μ := by
    rintro ⟨t₀, i, s₀⟩
    set Qs := Q.filter fun q => key q = (t₀, i, s₀)
    have hQs : ∀ q ∈ Qs, q ∈ Q ∧ t q = t₀ ∧ D.piv (σ q) = i ∧ sc q = s₀ := fun q hq => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hq
      simp only [key, Prod.mk.injEq] at h2
      exact ⟨h1, h2.1, h2.2.1, h2.2.2⟩
    have hr : (1 : ℤ) ≤ 2 ^ s₀ := one_le_pow₀ (by norm_num)
    have hR : ∀ q ∈ Qs, (2 : ℤ) ^ s₀ ≤ D.R (σ q) ∧ D.R (σ q) < 2 * 2 ^ s₀ := fun q hq => by
      obtain ⟨h1, -, -, h4⟩ := hQs q hq
      obtain ⟨a, b, -⟩ := hRsc q h1
      rw [h4] at a b; exact ⟨a, b⟩
    have hpiv : ∀ q ∈ Qs, D.piv (σ q) = i := fun q hq => (hQs q hq).2.2.1
    have hQℓ : ∀ q ∈ Qs, σ q < ℓ := fun q hq => hσℓ q (hQs q hq).1
    have hmk : ∀ q ∈ Qs, _ := fun q hq => (hm q).2.2 (hfull q (hQs q hq).1)
    fin_cases t₀
    · -- kind I
      have hI : ∀ q ∈ Qs, ¬ PSDJ D.G (D.C (σ q)) := fun q hq => by
        rcases hmk q hq with h | h | h
        · exact h.2
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
      have := hF.kindI_bound hσ hQℓ hI hpiv hr hR hK
      unfold Mk; linarith
    · -- kind II
      have hII : ∀ q ∈ Qs, 1 ≤ D.k (σ q) ∧ PSDJ D.G (D.C (σ q)) := fun q hq => by
        rcases hmk q hq with h | h | h
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
        · exact ⟨h.2.1, h.2.2 _ (hσ q).1 (hσ q).2⟩
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
      have := hF.kindII_bound hσ hQℓ (fun q hq => (hII q hq).1) (fun q hq => (hII q hq).2) hpiv hr hR
      unfold Mk; linarith
    · -- kind III
      have h3d : ∀ q ∈ Qs, (∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.k ρ = 0 ∧ PSDJ D.G (D.C ρ)) ∧
          (∀ c ∈ Jq q, ∃ ρ, q * ch ≤ ρ ∧ ρ < (q + 1) * ch ∧ D.piv ρ = c) ∧ Jq q ⊆ D.S ∧
          CutConn D.G (Jq q) ∧ ¬ PDon D.G (Jq q) ∧ D.piv (σ q) ∈ Jq q ∧
          ∀ ρ, q * ch ≤ ρ → ρ < (q + 1) * ch → D.piv ρ ∈ Jq q → D.R ρ ≤ D.R (σ q) := fun q hq => by
        rcases hmk q hq with h | h | h
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
        · exact absurd ((hQs q hq).2.1.symm.trans h.1) (by decide)
        · exact h.2
      have h3 : KIII D ℓ ch σ Jq Qs i (2 ^ s₀) :=
        { full := fun q hq => hfull q (hQs q hq).1
          ord := fun q hq ρ h1 h2 => ((h3d q hq).1 ρ h1 h2).1
          fired := fun q hq => (h3d q hq).2.1
          sub := fun q hq => (h3d q hq).2.2.1
          conn := fun q hq => (h3d q hq).2.2.2.1
          mem := fun q hq => (h3d q hq).2.2.2.2.2.1
          max := fun q hq => (h3d q hq).2.2.2.2.2.2
          piv := hpiv
          R := hR }
      rcases Qs.eq_empty_or_nonempty with he | hne
      · rw [he]; unfold Mk; simp; linarith
      have hminq : ∀ q₁ ∈ Qs, (∀ q ∈ Qs, q₁ ≤ q) → q₁ = Qs.min' hne := fun q₁ h1 h2 =>
        le_antisymm (h2 _ (Qs.min'_mem hne)) (Qs.min'_le _ h1)
      by_cases hps : PSDJ D.G (Jq (Qs.min' hne))
      · have := hF.kindIII_aff_bound hσ hr h3
          (fun q hq => ((h3d q hq).1 (σ q) (hσ q).1 (hσ q).2).2) hμ (fun q₁ h1 h2 => by
            rw [hminq q₁ h1 h2]
            have hq := Qs.min'_mem hne
            exact exists_affB hF.gcm ((h3d _ hq).2.2.2.1) hps ((h3d _ hq).2.2.2.2.1))
        unfold Mk; linarith
      · have := hF.kindIII_indef_bound hσ hr h3 (fun q₁ h1 h2 => by rw [hminq q₁ h1 h2]; exact hps)
        have : (0 : ℤ) ≤ 4 * (2310 * (N : ℤ) + N ^ 2) * D.K := by positivity
        unfold Mk; nlinarith
  -- counting the full chunks
  have hcount : ((Q.card : ℕ) : ℤ) ≤ 3 * N * Z * Mk N D.K μ := by
    rw [card_eq_sum_card_image key Q]
    push_cast
    have himg : Q.image key ⊆ (univ : Finset (Fin 3)) ×ˢ (univ : Finset ι) ×ˢ range Z := by
      intro κ hκ
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hκ
      simp only [key, mem_product, mem_univ, mem_range, true_and]
      exact (hRsc q hq).2.2
    have hcard : ((Q.image key).card : ℤ) ≤ 3 * N * Z := by
      have := card_le_card himg
      simp only [card_product, card_univ, Fintype.card_fin, card_range] at this
      have : ((Q.image key).card : ℤ) ≤ ((3 * N * Z : ℕ) : ℤ) := by exact_mod_cast (by linarith)
      push_cast at this; exact this
    calc ∑ κ ∈ Q.image key, (((Q.filter fun q => key q = κ).card : ℕ) : ℤ)
        ≤ ∑ κ ∈ Q.image key, Mk N D.K μ := Finset.sum_le_sum fun κ _ => hfib κ
      _ = (Q.image key).card * Mk N D.K μ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * N * Z * Mk N D.K μ := by
          have : 0 ≤ Mk N D.K μ := by unfold Mk; linarith
          exact mul_le_mul_of_nonneg_right hcard this
  have hQc : Q.card = ℓ / ch := card_range _
  have hlt : ℓ < ch * (ℓ / ch + 1) := Nat.lt_mul_div_succ ℓ (by omega)
  have hlt' : (ℓ : ℤ) < (ch : ℤ) * ((ℓ / ch : ℕ) + 1) := by exact_mod_cast hlt
  rw [hQc] at hcount
  have hch : ((ch : ℕ) : ℤ) = 4 * (N : ℤ) ^ 2 + 1 := by simp [ch]
  rw [hch] at hlt'
  have : (4 * (N : ℤ) ^ 2 + 1) * (((ℓ / ch : ℕ) : ℤ) + 1) ≤
      (4 * (N : ℤ) ^ 2 + 1) * (3 * N * Z * Mk N D.K μ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

end SF

end QuiverMutation.SimpleDesc
