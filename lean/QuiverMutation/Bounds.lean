import QuiverMutation.TheoremB
import QuiverMutation.Lorentz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Decidability with bounds (writeup §6): elementary lemmas

* Lemma `candidate`: a seed order `σ` of `B` for the cluster pattern of an acyclic quiver `Q` gives a
  candidate: `charpoly(c_{U(B,σ)}) = Cox(Q)` and `Σ_{i<j} b_ij(Q)² ≤ n + tr c_{U(B,σ)}`.
* Lemma `goods`: among the `2n+1` values `log u_j = log r - jℓ/(2n+1)`, at least `n + 1` are
  `δ`-good (at distance `≥ δ = ℓ/(4(2n+1))` from all walls `mℓ + b_i`).
* Lemma `descentbound` (counting part): in a positive system `wΔ⁺` whose simple roots have height
  `≥ h > 0`, at most `(1 + H/h)ⁿ` roots have height `≤ H`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Lemma `candidate` -/

lemma trace_eq_of_charpoly_eq {X Y : Mat n} (h : X.charpoly = Y.charpoly) : trace X = trace Y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [trace]
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [trace_eq_neg_charpoly_coeff, trace_eq_neg_charpoly_coeff, h]

/-- **Lemma `candidate`.** If `B` is (up to relabelling) the exchange matrix of a seed of the
cluster pattern of an upper labelled acyclic quiver `Q`, then at the seed order `σ` the Coxeter
polynomial of `c_{U(B,σ)}` is that of `Q`, and `Σ_{i<j} b_ij(Q)² ≤ n + tr c_{U(B,σ)}`. -/
theorem candidate {Q B : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (hks : mutateSeq ks Q = relabel π B) :
    ∃ σ : Equiv.Perm (Fin n),
      (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple).charpoly = (coxeter Q).charpoly ∧
      ∑ i, ∑ j, (if i < j then Q i j ^ 2 else 0) ≤
        n + trace (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) := by
  have htB : (seedOf Q ks).B = relabel π B := by rw [seedOf_B, hks]
  obtain ⟨σ0, hgram0, -, -, -, -⟩ := seedOrder hskew hup ks
  set σ := σ0.trans π
  have hU : companionAt (seedOf Q ks).B σ0 = companionAt B σ := by
    rw [htB]; simp only [companionAt, relabel_relabel]; rfl
  set U := companionAt B σ
  set L := colMat fun a => (seedOf Q ks).cvec (σ0 a)
  have hUunit : IsUnitri U := companion_isUnitri _
  have hgram : Lᵀ * companion Q * L = U := by
    ext a b; rw [transpose_colMat_mul_mul_apply, ← hU]; exact hgram0 a b
  have hcox : coxeter Q * L = L * reflProd (U + Uᵀ) simple := by
    have := transport_coxeter hskew hup hgram0; rwa [hU] at this
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  have hcharp : (reflProd (U + Uᵀ) simple).charpoly = (coxeter Q).charpoly :=
    (charpoly_eq_of_conj hdetL hcox).symm
  refine ⟨σ, hcharp, ?_⟩
  rw [trace_eq_of_charpoly_eq hcharp]
  exact sum_sq_le_trace hskew hup

/-! ### Lemma `goods` -/

open Classical in
/-- **Lemma `goods`** (in logarithmic coordinates). Let `ℓ > 0`, `N = 2n + 1`, `δ = ℓ/(4N)`, and let
the walls be `mℓ + b_i` (`m ∈ ℤ`, one residue class `b_i` per `τ`-orbit). For every `a`, at least
`n + 1` of the points `a - jℓ/N` (`0 ≤ j ≤ 2n`) are at distance `≥ δ` from every wall. -/
theorem goods {ℓ : ℝ} (hℓ : 0 < ℓ) (b : Fin n → ℝ) (a : ℝ) :
    n + 1 ≤ ((Finset.range (2 * n + 1)).filter fun j : ℕ => ∀ (m : ℤ) (i : Fin n),
      ℓ / (4 * (2 * n + 1)) ≤ |a - j * ℓ / (2 * n + 1) - (m * ℓ + b i)|).card := by
  set N : ℝ := 2 * n + 1
  have hN : 0 < N := by positivity
  set δ := ℓ / (4 * N)
  set bad : Fin n → Finset ℕ := fun i => (Finset.range (2 * n + 1)).filter fun j : ℕ =>
    ∃ m : ℤ, |a - j * ℓ / N - (m * ℓ + b i)| < δ
  -- each orbit spoils at most one point
  have hbad : ∀ i, (bad i).card ≤ 1 := by
    intro i
    rw [Finset.card_le_one]
    intro j hj j' hj'
    simp only [bad, Finset.mem_filter, Finset.mem_range] at hj hj'
    obtain ⟨hj, m, hm⟩ := hj
    obtain ⟨hj', m', hm'⟩ := hj'
    -- `|(j' - j)/N + (m' - m)| < 1/(2N) · N`, so `j' - j + (m' - m) N = 0`
    have h2 : |((j' : ℝ) - j) / N + ((m' : ℝ) - m)| * ℓ < 2 * δ := by
      have : ((j' : ℝ) - j) / N + ((m' : ℝ) - m) =
          ((a - j * ℓ / N - (m * ℓ + b i)) - (a - j' * ℓ / N - (m' * ℓ + b i))) / ℓ := by
        field_simp; ring
      rw [this, abs_div, abs_of_pos hℓ, div_mul_cancel₀ _ hℓ.ne']
      calc _ ≤ |a - j * ℓ / N - (m * ℓ + b i)| + |a - j' * ℓ / N - (m' * ℓ + b i)| := abs_sub _ _
        _ < δ + δ := add_lt_add hm hm'
        _ = 2 * δ := by ring
    have h3 : |((j' : ℝ) - j) + ((m' : ℝ) - m) * N| < 1 / 2 := by
      have e : ((j' : ℝ) - j) + ((m' : ℝ) - m) * N = (((j' : ℝ) - j) / N + ((m' : ℝ) - m)) * N := by
        field_simp
      rw [e, abs_mul, abs_of_pos hN]
      have : |((j' : ℝ) - j) / N + ((m' : ℝ) - m)| < 1 / (2 * N) := by
        have h2' := h2
        simp only [δ] at h2'
        rw [lt_div_iff₀ (by positivity)]
        have : 2 * (ℓ / (4 * N)) = ℓ / (2 * N) := by ring
        rw [this, lt_div_iff₀ (by positivity)] at h2'
        nlinarith
      calc |((j' : ℝ) - j) / N + ((m' : ℝ) - m)| * N < 1 / (2 * N) * N :=
            mul_lt_mul_of_pos_right this hN
        _ = 1 / 2 := by field_simp
    -- an integer of absolute value `< 1/2` is `0`
    set z : ℤ := (j' : ℤ) - j + (m' - m) * (2 * n + 1)
    have hz : |(z : ℝ)| < 1 / 2 := by
      have : (z : ℝ) = ((j' : ℝ) - j) + ((m' : ℝ) - m) * N := by simp [z, N]
      rw [this]; exact h3
    have hz0 : z = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(z : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      linarith
    -- `|j' - j| ≤ 2n < N` forces `m = m'` and `j = j'`
    have : (m' - m) * (2 * (n : ℤ) + 1) = (j : ℤ) - j' := by simp only [z] at hz0; linarith
    have hmm : m' - m = 0 := by
      by_contra hne
      have h1 : (2 * (n : ℤ) + 1) ≤ |(m' - m) * (2 * (n : ℤ) + 1)| := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 * n + 1)]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hne)
      rw [this] at h1
      have : |(j : ℤ) - j'| ≤ 2 * n := by rw [abs_le]; constructor <;> omega
      linarith
    rw [hmm, zero_mul] at this
    omega
  -- the good points are the complement of the union of the bad sets
  have hunion : ((Finset.range (2 * n + 1)).filter fun j : ℕ => ∀ (m : ℤ) (i : Fin n),
      δ ≤ |a - j * ℓ / N - (m * ℓ + b i)|) = Finset.range (2 * n + 1) \ Finset.univ.biUnion bad := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
      bad, not_exists, not_and, not_lt]
    constructor
    · rintro ⟨hj, h⟩; exact ⟨hj, fun i _ m => h m i⟩
    · rintro ⟨hj, h⟩; exact ⟨hj, fun m i => h i hj m⟩
  have hcard : (Finset.univ.biUnion bad).card ≤ n := by
    calc (Finset.univ.biUnion bad).card ≤ ∑ i, (bad i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => hbad i
      _ = n := by simp
  rw [hunion]
  have := Finset.le_card_sdiff (Finset.univ.biUnion bad) (Finset.range (2 * n + 1))
  simp only [Finset.card_range] at this
  omega

/-! ### Lemma `descentbound` -/

/-- In a positive system `wΔ⁺` whose simple roots `w e_i` have height `≥ h > 0`, the roots of height
`≤ H` lie in an explicit finite set with at most `(1 + H/h)ⁿ` elements. -/
theorem card_wpos_le {B w : Mat n} {φ : Fin n → ℝ} {h H : ℝ} (hh : 0 < h) (hH : 0 ≤ H)
    (hsimple : ∀ i, h ≤ ev φ (w *ᵥ simple i)) :
    ∃ F : Finset (Vec n), (∀ β ∈ WPos B w, ev φ β ≤ H → β ∈ F) ∧
      (F.card : ℝ) ≤ (1 + H / h) ^ n := by
  classical
  set K := ⌊H / h⌋₊
  set box : Finset (Vec n) := (Fintype.piFinset fun _ : Fin n => Finset.range (K + 1)).image
    fun f i => (f i : ℤ)
  refine ⟨box.image (w *ᵥ ·), ?_, ?_⟩
  · rintro β ⟨u, ⟨-, hu⟩, rfl⟩ hβ
    have hev : ev φ (w *ᵥ u) = ∑ i, (u i : ℝ) * ev φ (w *ᵥ simple i) := by
      rw [mulVec_eq_sum_simple, ev_sum_smul]
    have hsum : h * ∑ i, (u i : ℝ) ≤ H := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hev ▸ hβ)
      rw [mul_comm h]
      exact mul_le_mul_of_nonneg_left (hsimple i) (by exact_mod_cast hu i)
    have hui : ∀ i, (u i : ℝ) ≤ H / h := by
      intro i
      rw [le_div_iff₀ hh, mul_comm]
      refine le_trans ?_ hsum
      apply mul_le_mul_of_nonneg_left _ hh.le
      exact Finset.single_le_sum (f := fun i => (u i : ℝ))
        (fun j _ => by simp only; exact_mod_cast hu j) (Finset.mem_univ i)
    refine Finset.mem_image.2 ⟨u, Finset.mem_image.2 ⟨fun i => (u i).toNat, ?_, ?_⟩, rfl⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_range]
      intro i
      have h1 : (u i).toNat ≤ K := by
        rw [Nat.le_floor_iff (div_nonneg hH hh.le)]
        have : ((u i).toNat : ℝ) = (u i : ℝ) := by
          have := Int.toNat_of_nonneg (hu i); exact_mod_cast this
        rw [this]; exact hui i
      omega
    · funext i; exact Int.toNat_of_nonneg (hu i)
  · calc (((box.image (w *ᵥ ·)).card : ℕ) : ℝ) ≤ (box.card : ℝ) := by
          exact_mod_cast Finset.card_image_le
      _ ≤ ((K + 1) ^ n : ℕ) := by
          have : box.card ≤ (K + 1) ^ n := by
            refine Finset.card_image_le.trans ?_
            simp [Fintype.card_piFinset]
          exact_mod_cast this
      _ ≤ (1 + H / h) ^ n := by
          push_cast
          apply pow_le_pow_left₀ (by positivity)
          have := Nat.floor_le (div_nonneg hH hh.le)
          linarith

/-- A descent whose vectors stay in a finite set `F` makes at most `n |F|` steps. -/
theorem descent_steps_le {S : Mat n} {φ : Fin n → ℝ} (F : Finset (Vec n)) {N : ℕ}
    (chain : ℕ → (Fin n → Vec n)) (hF : ∀ k ≤ N, ∀ l, chain k l ∈ F)
    (hstep : ∀ k < N, DStep S φ (chain k) (chain (k + 1))) : N ≤ n * F.card := by
  classical
  set P : (Fin n → Vec n) → ℕ := fun Γ => ∑ l, (F.filter fun v => ev φ v < ev φ (Γ l)).card
  have hdec : ∀ k < N, P (chain (k + 1)) + 1 ≤ P (chain k) := by
    intro k hk
    have hst := hstep k hk
    have hFk := hF k hk.le
    have hFk1 := hF (k + 1) hk
    generalize chain (k + 1) = Γ' at hst hFk1 ⊢
    generalize chain k = Γ at hst hFk ⊢
    cases hst with
    | step i j hij hα hdec =>
      set new := normPos φ (Γ i - bil S (Γ i) (Γ j) • Γ j)
      have hnew : ev φ new < ev φ (Γ i) := by
        simp only [new]; rw [ev_normPos, ev_reflect_sub]; exact hdec
      have hlt : (F.filter fun v => ev φ v < ev φ new).card <
          (F.filter fun v => ev φ v < ev φ (Γ i)).card := by
        apply Finset.card_lt_card
        refine ⟨fun v hv => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.trans hnew⟩
        · have hmem : new ∈ F.filter fun v => ev φ v < ev φ (Γ i) := by
            simp only [Finset.mem_filter]
            refine ⟨?_, hnew⟩
            have := hFk1 i; simp only [Function.update_self] at this; exact this
          have := hsub hmem
          simp only [Finset.mem_filter] at this
          exact lt_irrefl _ this.2
      simp only [P]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : ∑ l ∈ Finset.univ.erase i,
          (F.filter fun v => ev φ v < ev φ (Function.update Γ i new l)).card =
          ∑ l ∈ Finset.univ.erase i, (F.filter fun v => ev φ v < ev φ (Γ l)).card := by
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
      rw [hrest, Function.update_self]
      omega
  have hP0 : P (chain 0) ≤ n * F.card := by
    calc P (chain 0) ≤ ∑ _l : Fin n, F.card :=
          Finset.sum_le_sum fun l _ => Finset.card_filter_le _ _
      _ = n * F.card := by simp
  have : ∀ k ≤ N, P (chain k) + k ≤ P (chain 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := hdec k (by omega)
      have := ih (by omega)
      omega
  have := this N le_rfl
  omega

/-! ### Lemma `window` -/

/-- `Certify` succeeds at the exponent `m`. -/
def CertifyAt (B : Mat n) (σ π : Equiv.Perm (Fin n)) (Γ : Fin n → Vec n) (m : ℤ) : Prop :=
  ∃ (g' : ℤ) (r : Fin n → Vec n), (g' = 1 ∨ g' = -1) ∧
    (∀ k, colMat (Γ ∘ π) *ᵥ r k = g' • (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) ∧
    (∀ k, r k ≠ 0) ∧ (∀ k, Nonneg (r k) ∨ Nonpos (r k)) ∧
    StOk (companionAt B σ) (fun k => if Nonneg (r k) then 1 else -1)

/-- If the coordinates `P⁻¹ c^m e_k` are strictly signed by `ε_k` at two exponents, `Certify`
succeeds at one iff at the other. -/
lemma certifyAt_transfer {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n} {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G) (hG1 : IsUnitri G)
    (hn : 0 < n) {ε : Fin n → ℤ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) {m m' : ℤ}
    (hm : ∀ k i, 0 < ε k * ((colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) i)
    (hm' : ∀ k i, 0 < ε k * ((colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m' *ᵥ simple k)) i)
    (h : CertifyAt B σ π Γ m) : CertifyAt B σ π Γ m' := by
  obtain ⟨g', r, hg', hr, -, -, hst⟩ := h
  set P := colMat (Γ ∘ π)
  have hUu : IsUnitri (companionAt B σ) := companion_isUnitri _
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hUu, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P hdetP
  have hgg : g' * g' = 1 := by rcases hg' with rfl | rfl <;> norm_num
  have hrk : ∀ k, r k = g' • (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k)) := by
    intro k
    have := congrArg (P⁻¹ *ᵥ ·) (hr k)
    simp only [mulVec_mulVec, hPiP, one_mulVec, mulVec_smul] at this
    rw [mulVec_mulVec]; exact this
  have hpm : ∀ k, g' * ε k = 1 ∨ g' * ε k = -1 := by
    intro k; rcases hg' with rfl | rfl <;> rcases hε k with h | h <;> simp [h]
  set r' : Fin n → Vec n := fun k =>
    g' • (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) m' *ᵥ simple k))
  have hsign : ∀ (v : Fin n → Vec n) (mm : ℤ),
      (∀ k i, 0 < ε k * (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) mm *ᵥ simple k)) i) →
      (∀ k, v k = g' • (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) mm *ᵥ simple k))) →
      ∀ k i, 0 < (g' * ε k) * v k i := by
    intro v mm hmm hv k i
    rw [hv k, Pi.smul_apply, smul_eq_mul]
    have : g' * ε k * (g' * (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) mm *ᵥ simple k)) i) =
        (g' * g') * (ε k * (P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) mm *ᵥ simple k)) i) := by
      ring
    rw [this, hgg, one_mul]; exact hmm k i
  have h1 := hsign r m hm hrk
  have h2 := hsign r' m' hm' (fun k => rfl)
  refine ⟨g', r', hg', fun k => ?_, fun k => (sign_facts hn (hpm k) (h2 k)).1,
    fun k => (sign_facts hn (hpm k) (h2 k)).2.1, ?_⟩
  · show P *ᵥ r' k = _
    simp only [r', mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hPPi, Matrix.one_mul]
  · have e1 : (fun k => if Nonneg (r k) then (1 : ℤ) else -1) = fun k => g' * ε k :=
      funext fun k => (sign_facts hn (hpm k) (h1 k)).2.2
    have e2 : (fun k => if Nonneg (r' k) then (1 : ℤ) else -1) = fun k => g' * ε k :=
      funext fun k => (sign_facts hn (hpm k) (h2 k)).2.2
    rw [e2, ← e1]; exact hst

lemma sign_facts' {v : Vec n} {e : ℤ} (he : e = 1 ∨ e = -1) (hv : v ≠ 0) (h : Nonneg (e • v)) :
    (Nonneg v ∨ Nonpos v) ∧ (if Nonneg v then (1 : ℤ) else -1) = e := by
  rcases he with rfl | rfl
  · have hnn : Nonneg v := fun i => by simpa using h i
    exact ⟨Or.inl hnn, by simp [hnn]⟩
  · have hnp : Nonpos v := fun i => by have := h i; simp at this; omega
    have hnn : ¬ Nonneg v := fun h' => hv (funext fun i => le_antisymm (hnp i) (h' i))
    exact ⟨Or.inr hnp, by simp [hnn]⟩

/-- `certifyAt_transfer` with weak signs: it suffices that `ε_k P⁻¹ c^m e_k` is nonnegative and
nonzero at both exponents. -/
lemma certifyAt_transfer' {B : Mat n} {σ π : Equiv.Perm (Fin n)} {Γ : Fin n → Vec n} {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G) (hG1 : IsUnitri G)
    {ε : Fin n → ℤ} (hε : ∀ k, ε k = 1 ∨ ε k = -1) {m m' : ℤ}
    (hm : ∀ k, Nonneg (ε k • ((colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k))) ∧ (colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m *ᵥ simple k) ≠ 0)
    (hm' : ∀ k, Nonneg (ε k • ((colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m' *ᵥ simple k))) ∧ (colMat (Γ ∘ π))⁻¹ *ᵥ
      (coxPow (companion_isUnitri (relabel σ B)) m' *ᵥ simple k) ≠ 0)
    (h : CertifyAt B σ π Γ m) : CertifyAt B σ π Γ m' := by
  obtain ⟨g', r, hg', hr, -, -, hst⟩ := h
  set P := colMat (Γ ∘ π)
  have hUu : IsUnitri (companionAt B σ) := companion_isUnitri _
  have hdetP : IsUnit P.det := by
    have h1 : G.det = 1 := det_eq_one_of_unitri hG1
    rw [← hGdef, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hUu, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hPPi : P * P⁻¹ = 1 := mul_nonsing_inv P hdetP
  have hPiP : P⁻¹ * P = 1 := nonsing_inv_mul P hdetP
  have hgg : g' * g' = 1 := by rcases hg' with rfl | rfl <;> norm_num
  set X : ℤ → Fin n → Vec n := fun mm k =>
    P⁻¹ *ᵥ (coxPow (companion_isUnitri (relabel σ B)) mm *ᵥ simple k)
  have hrk : ∀ k, r k = g' • X m k := by
    intro k
    have := congrArg (P⁻¹ *ᵥ ·) (hr k)
    simp only [mulVec_mulVec, hPiP, one_mulVec, mulVec_smul] at this
    simp only [X]; rw [mulVec_mulVec]; exact this
  have hpm : ∀ k, g' * ε k = 1 ∨ g' * ε k = -1 := by
    intro k; rcases hg' with rfl | rfl <;> rcases hε k with h | h <;> simp [h]
  have hsign : ∀ (v : Fin n → Vec n) (mm : ℤ),
      (∀ k, Nonneg (ε k • X mm k) ∧ X mm k ≠ 0) → (∀ k, v k = g' • X mm k) →
      ∀ k, (Nonneg (v k) ∨ Nonpos (v k)) ∧ (if Nonneg (v k) then (1 : ℤ) else -1) = g' * ε k ∧
        v k ≠ 0 := by
    intro v mm hmm hv k
    have hv0 : v k ≠ 0 := by
      rw [hv k]; intro h0; apply (hmm k).2
      have := congrArg (g' • ·) h0
      simp only [smul_smul, hgg, one_smul, smul_zero] at this
      exact this
    have hnn : Nonneg ((g' * ε k) • v k) := by
      rw [hv k, smul_smul, show g' * ε k * g' = ε k by
        rw [mul_comm g' (ε k), mul_assoc, hgg, mul_one]]
      exact (hmm k).1
    exact ⟨(sign_facts' (hpm k) hv0 hnn).1, (sign_facts' (hpm k) hv0 hnn).2, hv0⟩
  have h1 := hsign r m hm hrk
  set r' : Fin n → Vec n := fun k => g' • X m' k
  have h2 := hsign r' m' hm' (fun k => rfl)
  refine ⟨g', r', hg', fun k => ?_, fun k => (h2 k).2.2, fun k => (h2 k).1, ?_⟩
  · show P *ᵥ r' k = _
    simp only [r', X, mulVec_smul, mulVec_mulVec, ← Matrix.mul_assoc, hPPi, Matrix.one_mul]
  · have e1 : (fun k => if Nonneg (r k) then (1 : ℤ) else -1) = fun k => g' * ε k :=
      funext fun k => (h1 k).2.1
    have e2 : (fun k => if Nonneg (r' k) then (1 : ℤ) else -1) = fun k => g' * ε k :=
      funext fun k => (h2 k).2.1
    rw [e2, ← e1]; exact hst

/-- **Lemma `window`.** Let `Γ` (in the order `π`) have triangular Euler Gram matrix with connected
wild quiver, and let `λ±(e_k) ≠ 0`. There is `m₀` such that, if `Certify` succeeds at some `m`, it
succeeds at some `m'` with `|m'| ≤ m₀`. -/
theorem window {B : Mat n} (σ : Equiv.Perm (Fin n)) {Γ : Fin n → Vec n}
    (π : Equiv.Perm (Fin n)) {G : Mat n}
    (hGdef : (colMat (Γ ∘ π))ᵀ * companionAt B σ * colMat (Γ ∘ π) = G)
    (hG1 : IsUnitri G) (hG2 : ∀ a b, a < b → G a b ≤ 0)
    (hconnQ : IsConnected (quiverOfGram G)) (hwildQ : IsWild (quiverOfGram G))
    (sdQ : SpectralData (quiverOfGram G)) {lp lm : Fin n → ℝ}
    (hlp : ∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ * (lp ⬝ᵥ x))
    (hlm : ∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B σ + (companionAt B σ)ᵀ) simple) *ᵥ x) =
      sdQ.ρ⁻¹ * (lm ⬝ᵥ x))
    (hnzp : ∀ k, lp k ≠ 0) (hnzm : ∀ k, lm k ≠ 0) :
    ∃ m0 : ℕ, ∀ m : ℤ, CertifyAt B σ π Γ m → ∃ m' : ℤ, |m'| ≤ m0 ∧ CertifyAt B σ π Γ m' := by
  have hn : 0 < n := pos_of_spectralData sdQ
  obtain ⟨mp, sp, hsp, hwp⟩ := window_plus σ π hGdef hG1 hG2 hconnQ hwildQ sdQ hlp hnzp
  obtain ⟨mm, sm, hsm, hwm⟩ := window_minus σ π hGdef hG1 hG2 hconnQ hwildQ sdQ hlm hnzm
  have hεp : ∀ k, sp * sgnZ (lp k) = 1 ∨ sp * sgnZ (lp k) = -1 := by
    intro k; rcases hsp with rfl | rfl <;> rcases sgnZ_pm (lp k) with h | h <;> simp [h]
  have hεm : ∀ k, sm * sgnZ (lm k) = 1 ∨ sm * sgnZ (lm k) = -1 := by
    intro k; rcases hsm with rfl | rfl <;> rcases sgnZ_pm (lm k) with h | h <;> simp [h]
  refine ⟨max mp mm, fun m hm => ?_⟩
  by_cases hsmall : |m| ≤ (max mp mm : ℕ)
  · exact ⟨m, hsmall, hm⟩
  push Not at hsmall
  rcases le_or_gt 0 m with h0 | h0
  · -- `m ≥ m₊`: move to `m₊`
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k := ⟨m.toNat, by omega⟩
    have hk : mp ≤ k := by rw [abs_of_nonneg h0] at hsmall; push_cast at hsmall; omega
    refine ⟨mp, by simp, ?_⟩
    exact certifyAt_transfer hGdef hG1 hn hεp (hwp k hk) (hwp mp le_rfl) hm
  · -- `m ≤ -m₋`: move to `-m₋`
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
    have hk : mm ≤ k := by rw [abs_neg, abs_of_nonneg (by omega)] at hsmall; push_cast at hsmall; omega
    refine ⟨-(mm : ℤ), by simp, ?_⟩
    exact certifyAt_transfer hGdef hG1 hn hεm (hwm k hk) (hwm mm le_rfl) hm

/-! ### Lemma `heights` (first part) -/

/-- `log w - log v ≤ (w - v)/√(wv)` for `0 < v ≤ w` (that is, `t ≤ 2 sinh(t/2)`). -/
lemma log_sub_le_div_sqrt {v w : ℝ} (hv : 0 < v) (hvw : v ≤ w) :
    Real.log w - Real.log v ≤ (w - v) / (Real.sqrt w * Real.sqrt v) := by
  have hw : 0 < w := lt_of_lt_of_le hv hvw
  set a := Real.sqrt w
  set b := Real.sqrt v
  have ha : 0 < a := Real.sqrt_pos.2 hw
  have hb : 0 < b := Real.sqrt_pos.2 hv
  have hab : b ≤ a := Real.sqrt_le_sqrt hvw
  have hwa : w = a ^ 2 := (Real.sq_sqrt hw.le).symm
  have hvb : v = b ^ 2 := (Real.sq_sqrt hv.le).symm
  have hlog : Real.log w - Real.log v = 2 * Real.log (a / b) := by
    rw [hwa, hvb, Real.log_pow, Real.log_pow, Real.log_div ha.ne' hb.ne']; push_cast; ring
  have ht : 0 ≤ Real.log (a / b) := Real.log_nonneg (by rw [le_div_iff₀ hb]; linarith)
  have hsinh := Real.self_le_sinh_iff.2 ht
  rw [Real.sinh_log (div_pos ha hb)] at hsinh
  rw [hlog, hwa, hvb]
  have : (a ^ 2 - b ^ 2) / (a * b) = a / b - (a / b)⁻¹ := by field_simp
  rw [this]; linarith

namespace DerivedModel

variable {B : Mat n} (D : DerivedModel B)

/-- **Lemma `heights`** (first part). If `u` is `δ`-good (`|log u - log u(X)| ≥ δ` for all
`X ∈ T`), every positive root `β` of the chamber of `φ_u` (in particular every simple root) has
`φ_u(β)/√u ≥ min(δ, 2) √|p(β) q(β)|`. -/
theorem heights [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {u δ : ℝ} (hu : 0 < u)
    (hgood : ∀ x, δ ≤ |Real.log u - Real.log (D.uT sd x)|) {β : Vec n}
    (hβ : β ∈ PosSys B (phiU sd u)) :
    min δ 2 * Real.sqrt |ev (pF sd) β * ev (qF sd) β| ≤ ev (phiU sd u) β / Real.sqrt u := by
  obtain ⟨hr, hpos⟩ := hβ
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
  -- on `±[X]`, `X ∈ T`: `√|pq| = q √u(X)`
  have hT : ∀ x, Real.sqrt |ev (pF sd) (D.cls (D.tobj x)) * ev (qF sd) (D.cls (D.tobj x))| =
      ev (qF sd) (D.cls (D.tobj x)) * Real.sqrt (D.uT sd x) := by
    intro x
    have hq : 0 < ev (qF sd) (D.cls (D.tobj x)) := D.qv_tobj_pos sd hskew hup x
    have hpu : ev (pF sd) (D.cls (D.tobj x)) = D.uT sd x * ev (qF sd) (D.cls (D.tobj x)) := by
      simp only [uT, pv, qv]; field_simp
    rw [hpu, show D.uT sd x * ev (qF sd) (D.cls (D.tobj x)) * ev (qF sd) (D.cls (D.tobj x)) =
      D.uT sd x * ev (qF sd) (D.cls (D.tobj x)) ^ 2 by ring,
      abs_of_nonneg (by have := D.uT_pos sd hskew hup x; positivity),
      Real.sqrt_mul (D.uT_pos sd hskew hup x).le, Real.sqrt_sq hq.le, mul_comm]
  rcases D.realRoot_cases hskew hup hr with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨R, hR, rfl⟩ | ⟨R, hR, rfl⟩
  · -- `β = [X]` with `u(X) < u`
    have hq : 0 < ev (qF sd) (D.cls (D.tobj x)) := D.qv_tobj_pos sd hskew hup x
    have hφ := D.ev_phiU_tobj hskew hup sd u x
    simp only [qv] at hφ
    rw [hφ] at hpos ⊢
    have hux : D.uT sd x < u := by nlinarith
    have hux0 := D.uT_pos sd hskew hup x
    have hlog : δ ≤ Real.log u - Real.log (D.uT sd x) := by
      have := hgood x
      rwa [abs_of_nonneg (by linarith [Real.log_lt_log hux0 hux])] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hux0 hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (D.uT sd x) ≤ (u - D.uT sd x) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsu hsx)] at key
      rw [le_div_iff₀ hsu]; nlinarith
    calc min δ 2 * (ev (qF sd) (D.cls (D.tobj x)) * Real.sqrt (D.uT sd x))
        ≤ δ * (ev (qF sd) (D.cls (D.tobj x)) * Real.sqrt (D.uT sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qF sd) (D.cls (D.tobj x)) * (δ * Real.sqrt (D.uT sd x)) := by ring
      _ ≤ ev (qF sd) (D.cls (D.tobj x)) * ((u - D.uT sd x) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = ev (qF sd) (D.cls (D.tobj x)) * (u - D.uT sd x) / Real.sqrt u := by ring
  · -- `β = -[X]` with `u(X) > u`
    have hq : 0 < ev (qF sd) (D.cls (D.tobj x)) := D.qv_tobj_pos sd hskew hup x
    have hφ := D.ev_phiU_tobj hskew hup sd u x
    simp only [qv] at hφ
    rw [ev_neg, hφ] at hpos
    simp only [ev_neg]
    rw [hφ, neg_mul_neg]
    have hux : u < D.uT sd x := by nlinarith
    have hux0 := D.uT_pos sd hskew hup x
    have hlog : δ ≤ Real.log (D.uT sd x) - Real.log u := by
      have := hgood x
      rwa [abs_of_nonpos (by linarith [Real.log_lt_log hu hux]), neg_sub] at this
    have key := le_trans hlog (log_sub_le_div_sqrt hu hux.le)
    rw [hT x]
    have hsx := Real.sqrt_pos.2 hux0
    have h1 : δ * Real.sqrt (D.uT sd x) ≤ (D.uT sd x - u) / Real.sqrt u := by
      rw [le_div_iff₀ (mul_pos hsx hsu)] at key
      rw [le_div_iff₀ hsu]
      have hsq : Real.sqrt (D.uT sd x) * Real.sqrt (D.uT sd x) = D.uT sd x :=
        Real.mul_self_sqrt hux0.le
      nlinarith
    calc min δ 2 * (ev (qF sd) (D.cls (D.tobj x)) * Real.sqrt (D.uT sd x))
        ≤ δ * (ev (qF sd) (D.cls (D.tobj x)) * Real.sqrt (D.uT sd x)) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = ev (qF sd) (D.cls (D.tobj x)) * (δ * Real.sqrt (D.uT sd x)) := by ring
      _ ≤ ev (qF sd) (D.cls (D.tobj x)) * ((D.uT sd x - u) / Real.sqrt u) :=
          mul_le_mul_of_nonneg_left h1 hq.le
      _ = -(ev (qF sd) (D.cls (D.tobj x)) * (u - D.uT sd x)) / Real.sqrt u := by ring
  · -- `β = [R]`, `R` regular: AM-GM
    obtain ⟨hp, hq⟩ := D.perron_regular hskew hup hconn hwild sd i0 hR
    rw [ev_phiU]
    set P := ev (pF sd) (D.cls R)
    set Q := ev (qF sd) (D.cls R)
    have habs : |P * Q| = (Real.sqrt u * Q) * (-P / Real.sqrt u) := by
      rw [abs_of_neg (mul_neg_of_neg_of_pos hp hq)]; field_simp
    have hx : 0 ≤ Real.sqrt u * Q := by positivity
    have hy : 0 ≤ -P / Real.sqrt u := div_nonneg (by linarith) hsu.le
    have hamgm : 2 * Real.sqrt |P * Q| ≤ Real.sqrt u * Q + -P / Real.sqrt u := by
      rw [habs, Real.sqrt_mul hx]
      nlinarith [sq_nonneg (Real.sqrt (Real.sqrt u * Q) - Real.sqrt (-P / Real.sqrt u)),
        Real.sq_sqrt hx, Real.sq_sqrt hy]
    have he : (u * Q - P) / Real.sqrt u = Real.sqrt u * Q + -P / Real.sqrt u := by
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
      field_simp; nlinarith [hsq]
    rw [he]
    calc min δ 2 * Real.sqrt |P * Q| ≤ 2 * Real.sqrt |P * Q| :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
      _ ≤ _ := hamgm
  · -- `β = -[R]` is not positive
    exfalso
    have := D.ev_phiU_regular hskew hup hconn hwild sd hu i0 hR
    rw [ev_neg] at hpos; linarith

include D in
/-- **Lemma `scale`.** At a seed order (transport map `L`, `Lᵀ U₀ L = U`), let `z±` be the vectors
with `χ_U(z±, -) = λ±`. Then `χ_U(z₊, z₋) = κ₊κ₋ χ₀(y⁻, y⁺)`, and the axis functional
`sλ₊ + s⁻¹λ₋ = η (φ_{u(s)} ∘ L)` has `|η| = √(|κ₊κ₋| / u(s))`. -/
theorem scale (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hcox : coxeter B * L = L * reflProd (U + Uᵀ) simple) {lp lm : Fin n → ℝ}
    (hp : ∀ x, lp ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ * (lp ⬝ᵥ x))
    (hm : ∀ x, lm ⬝ᵥ (toReal (reflProd (U + Uᵀ) simple) *ᵥ x) = sd.ρ⁻¹ * (lm ⬝ᵥ x))
    {x0 : Fin n → ℝ} (hx0 : ∀ z, (lp + lm) ⬝ᵥ z = chiR U x0 z) (hpos : 0 < chiR U x0 x0)
    {zp zm : Fin n → ℝ} (hzp : ∀ v, chiR U zp v = lp ⬝ᵥ v) (hzm : ∀ v, chiR U zm v = lm ⬝ᵥ v) :
    ∃ κp κm : ℝ, κp * κm < 0 ∧ (∀ z, lp ⬝ᵥ z = κp * (ellP sd ⬝ᵥ (toReal L *ᵥ z))) ∧
      (∀ z, lm ⬝ᵥ z = κm * (ellM sd ⬝ᵥ (toReal L *ᵥ z))) ∧
      chiR U zp zm = κp * κm * chiR (companion B) sd.ym sd.yp ∧
      ∀ s : ℝ, 0 < s → |s * κp| = Real.sqrt (|κp * κm| / (-κm / (κp * s ^ 2))) := by
  obtain ⟨κp, κm, hκ, hlp, hlm⟩ :=
    D.transport hskew hup hconn hwild sd i0 hgram hU hcox hp hm hx0 hpos
  refine ⟨κp, κm, hκ, hlp, hlm, ?_, fun s hs => ?_⟩
  · have hdetL := det_isUnit_of_gram (companion_isUnitri B) hU hgram
    have hLLi : L * L⁻¹ = 1 := mul_nonsing_inv L hdetL
    have hR : ∀ (M N : Mat n) (z : Fin n → ℝ), toReal M *ᵥ (toReal N *ᵥ z) =
        toReal (M * N) *ᵥ z := by
      intro M N z; rw [mulVec_mulVec, toReal_mul]
    have hiso : ∀ a b, chiR U a b = chiR (companion B) (toReal L *ᵥ a) (toReal L *ᵥ b) := by
      intro a b
      simp only [chiR]
      rw [← hgram, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
      conv_lhs => rw [dotProduct_mulVec, vecMul_transpose]
    -- `L z₊ = κ₊ y⁻` and `L z₋ = κ₋ y⁺`
    have hLz : ∀ (z : Fin n → ℝ) (l : Fin n → ℝ) (y : Fin n → ℝ) (κ : ℝ),
        (∀ v, chiR U z v = l ⬝ᵥ v) → (∀ v, l ⬝ᵥ v = κ * chiR (companion B) y (toReal L *ᵥ v)) →
        toReal L *ᵥ z = κ • y := by
      intro z l y κ hz hl
      have : toReal L *ᵥ z - κ • y = 0 := by
        apply eq_zero_of_chiR_forall
        intro y'
        have h1 := hz (toReal L⁻¹ *ᵥ y')
        rw [hiso, hl, hR, hLLi, toReal_one, one_mulVec] at h1
        simp only [chiR, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
        linarith
      exact sub_eq_zero.1 this
    have h1 := hLz zp lp sd.ym κp hzp fun v => by rw [hlp, ellP_dot]
    have h2 := hLz zm lm sd.yp κm hzm fun v => by rw [hlm, ellM_dot]
    rw [hiso, h1, h2]
    simp only [chiR, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  · have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
    have hκm : κm ≠ 0 := fun h => by rw [h, mul_zero] at hκ; exact lt_irrefl _ hκ
    have : |κp * κm| / (-κm / (κp * s ^ 2)) = (s * κp) ^ 2 := by
      rw [abs_of_neg hκ]; field_simp
    rw [this, Real.sqrt_sq_eq_abs]

/-- **Lemma `descentbound`.** In the setting of Proposition `descent` (a seed order, the
functional `ψ = η (φ_u ∘ L)`), if the simple roots of the chamber of `φ_u` have `φ_u`-height at
least `h > 0` and the initial heights `|ψ(e_a)|` are at most `H₀`, then every run of the descent
makes at most `n (1 + H₀/(η h))ⁿ` steps. (In the writeup `h = h(u) ≥ √u g_*`, Lemma `gstar`.) -/
theorem descentbound [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin n) {L U : Mat n}
    (hgram : Lᵀ * companion B * L = U) (hU : IsUnitri U)
    (hroots : ∀ a, IsRealRoot (cartan B) (L *ᵥ simple a))
    (hgen : ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k)))
    {ψ : Fin n → ℝ} {η u : ℝ} (hη : 0 < η) (hu : 0 < u) (hugen : ∀ x, D.uT sd x ≠ u)
    (hψ : ∀ v : Vec n, ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) {w : Mat n}
    (hP : PosSys B (phiU sd u) = WPos B w) {h H0 : ℝ} (hh : 0 < h) (hH0 : 0 ≤ H0)
    (hsimple : ∀ i, h ≤ ev (phiU sd u) (w *ᵥ simple i)) (hinit : ∀ a, |ev ψ (simple a)| ≤ H0)
    {N : ℕ} (chain : ℕ → (Fin n → Vec n)) (h0 : chain 0 = fun a => normPos ψ (simple a))
    (hstep : ∀ k < N, DStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) :
    (N : ℝ) ≤ n * (1 + H0 / (η * h)) ^ n := by
  have hiso : Lᵀ * cartan B * L = U + Uᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  have hφgen := D.phiU_generic hskew hup hconn hwild sd hu i0 hugen
  have hinv0 := D.descent_start_inv hskew hup hconn hwild sd i0 hgram hU hroots hgen hη hu hugen hψ
  have hinv : ∀ k ≤ N, DInv B (phiU sd u) (fun l => L *ᵥ chain k l) := by
    intro k
    induction k with
    | zero => intro _; rw [h0]; exact hinv0
    | succ k ih =>
      intro hk
      exact (dstep_transport hiso hη hψ (hstep k (by omega))).inv hskew hφgen (ih (by omega))
  have hheight : ∀ k ≤ N, ∀ l, ev ψ (chain k l) ≤ H0 := by
    intro k
    induction k with
    | zero => intro _ l; rw [h0]; simp only; rw [ev_normPos]; exact hinit l
    | succ k ih =>
      intro hk l
      exact (dstep_ev_le (hstep k (by omega)) l).trans (ih (by omega) l)
  obtain ⟨F, hF, hcard⟩ := card_wpos_le (B := B) (w := w) hh (div_nonneg hH0 hη.le) hsimple
    (H := H0 / η)
  have hmem : ∀ k ≤ N, ∀ l, L *ᵥ chain k l ∈ F := by
    intro k hk l
    refine hF _ (hP ▸ (hinv k hk).pos l) ?_
    rw [le_div_iff₀ hη, mul_comm, ← hψ]; exact hheight k hk l
  have hN := descent_steps_le F (fun k l => L *ᵥ chain k l) hmem
    (fun k hk => dstep_transport hiso hη hψ (hstep k hk))
  calc (N : ℝ) ≤ n * F.card := by exact_mod_cast hN
    _ ≤ n * (1 + H0 / η / h) ^ n := mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = n * (1 + H0 / (η * h)) ^ n := by rw [div_div]

end DerivedModel

end QuiverMutation
