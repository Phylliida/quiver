import QuiverMutation.FPSTDec.Loops

/-!
# The conjugation lemma and the order invariant `o(B)`

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §C–D; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §1).

* **`conj_mu`** (conjugation lemma): if a loop `f` at `B` is `σ·id` on the nonnegative orthant `P`
  (`σ = ±1`), then so is the conjugated loop `h f h⁻¹` at `μ_k B` (`h` the tropical mutation map).
* `conj_path`: the same along any path map.
* **`HasOrd B k`**: some loop at `B` is `-id` on `P`, and `k` is the least positive integer with `f^k = id` on
  `P`. `HasOrd.unique`: `k` does not depend on `f`; **`HasOrd.of_pathMap`**: it is a mutation invariant.
-/

namespace QuiverMutation.FPSTDec

open Matrix QuiverMutation

variable {n : ℕ}

/-- `g = σ·id` on the nonnegative orthant. -/
def SigP (σ : ℤ) (g : (Fin n → ℤ) → (Fin n → ℤ)) : Prop := ∀ x, NN x → g x = σ • x

lemma nn_single (i : Fin n) : NN (Pi.single i (1 : ℤ)) := fun j => by
  simp only [Pi.single_apply]; split_ifs <;> simp

lemma single_k {i k : Fin n} (h : i ≠ k) : (Pi.single i (1 : ℤ) : Fin n → ℤ) k = 0 := by
  simp [Pi.single_apply, Ne.symm h]

lemma matP_sigP {σ : ℤ} {g : (Fin n → ℤ) → (Fin n → ℤ)} (h : SigP σ g) : matP g = σ • (1 : Mat n) := by
  ext c i
  simp only [matP, of_apply, h _ (nn_single i), Pi.smul_apply, smul_apply, Pi.single_apply, one_apply,
    smul_eq_mul]
  try (by_cases hci : c = i <;> simp [hci])

/-- `det` of a matrix that equals `σ·1` outside column `k`. -/
lemma det_of_col (σ : ℤ) (G : Mat n) (k : Fin n)
    (hG : ∀ c i, i ≠ k → G c i = if c = i then σ else 0) : G.det = σ ^ (n - 1) * G k k := by
  rw [Matrix.twoBlockTriangular_det G (fun j => j ≠ k) (fun i hi j hj => by
    rw [hG i j hj, if_neg (by push_neg at hi; rw [hi]; exact Ne.symm hj)])]
  have h1 : Matrix.toSquareBlockProp G (fun j => j ≠ k) = σ • (1 : Matrix {j // j ≠ k} {j // j ≠ k} ℤ) := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Matrix.toSquareBlockProp_def, smul_apply, one_apply, Subtype.mk.injEq, smul_eq_mul,
      Matrix.of_apply]
    rw [hG a b hb]; split_ifs <;> simp
  rw [h1, det_smul, det_one, mul_one]
  have hcard : Fintype.card {j : Fin n // j ≠ k} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]; simp
  rw [hcard]
  congr 1
  haveI : Unique {j : Fin n // ¬ (j ≠ k)} := ⟨⟨⟨k, by simp⟩⟩, fun ⟨j, hj⟩ => by push_neg at hj; subst hj; rfl⟩
  rw [det_unique]
  show G (default : {j : Fin n // ¬ (j ≠ k)}).1 (default : {j : Fin n // ¬ (j ≠ k)}).1 = G k k
  have hd : (default : {j : Fin n // ¬ (j ≠ k)}).1 = k := not_not.mp (default : {j : Fin n // ¬ (j ≠ k)}).2
  rw [hd]

/-- **The conjugation lemma** (astraprover, §1). -/
theorem conj_mu {B : Mat n} (hB : IsSkew B) {f : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ} (hf : PathMap B B f ε)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (hfP : SigP σ f) (k : Fin n) :
    SigP σ (trop B k ∘ f ∘ trop (mutate k B) k) := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set B' := mutate k B
  have hB' : IsSkew B' := mutate_isSkew hB
  obtain ⟨finv, hfinv, hfi, hif⟩ := hf.inv
  have hh : PathMap B' B (trop B' k) (-1) := by
    have := PathMap.mu B' k; rwa [mutate_mutate] at this
  have hg : PathMap B' B' (trop B k ∘ f ∘ trop B' k) ε := by
    have := (hh.comp hf).comp (PathMap.mu B k); rwa [show -1 * ε * -1 = ε by ring] at this
  have hg' : PathMap B' B' (trop B k ∘ finv ∘ trop B' k) ε := by
    have := (hh.comp hfinv).comp (PathMap.mu B k); rwa [show -1 * ε * -1 = ε by ring] at this
  set g := trop B k ∘ f ∘ trop B' k
  set g' := trop B k ∘ finv ∘ trop B' k
  have t1 : ∀ y, trop B' k (trop B k y) = y := trop_trop B k
  have t2 : ∀ y, trop B k (trop B' k y) = y := by
    intro y; have := trop_trop B' k y; rwa [show mutate k B' = B from mutate_mutate k B] at this
  have hgg : ∀ x, g' (g x) = x := by
    intro x; simp only [g, g', Function.comp_apply, t1, hfi, t2]
  -- `g e_i = σ e_i` for `i ≠ k`
  have hgi : ∀ i, i ≠ k → g (Pi.single i 1) = σ • Pi.single i 1 := by
    intro i hi
    simp only [g, Function.comp_apply]
    rw [trop_fix B' k (single_k hi), hfP _ (nn_single i), trop_fix B k (by simp [single_k hi])]
  have hGcol : ∀ c i, i ≠ k → (matP g) c i = if c = i then σ else 0 := by
    intro c i hi
    simp only [matP, of_apply, hgi i hi, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : c = i <;> simp [h]
  have hdet : (matP g).det = σ ^ n := by
    rw [hg.det hB', ← hf.det hB, matP_sigP hfP, det_smul, det_one, mul_one, Fintype.card_fin]
  have hGkk : (matP g) k k = σ := by
    have := det_of_col σ (matP g) k hGcol
    rw [hdet] at this
    have hpow : σ ^ n = σ ^ (n - 1) * σ := by
      rw [← pow_succ]; congr 1; have := k.2; omega
    have h2 : σ ^ (n - 1) * ((matP g) k k - σ) = 0 := by
      rw [hpow] at this; linear_combination -this
    have h3 : σ ^ (n - 1) ≠ 0 := pow_ne_zero _ (by rcases hσ with rfl | rfl <;> norm_num)
    have h4 := (mul_eq_zero.mp h2).resolve_left h3
    linarith
  -- `g x = σ x + x_k u` on `P`
  have hgx : ∀ x, NN x → ∀ c, g x c = σ * x c + (if c = k then 0 else (matP g) c k * x k) := by
    intro x hx c
    rw [hg.linear hB' hx]
    simp only [mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, (matP g) c i * x i = if c = k then 0 else σ * x c := by
      rw [Finset.sum_congr rfl (fun i hi => by rw [hGcol c i (Finset.ne_of_mem_erase hi)])]
      by_cases hc : c = k
      · subst hc
        rw [if_pos rfl]
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hi))]; simp
      · rw [if_neg hc, Finset.sum_eq_single c]
        · simp
        · intro i _ hi; rw [if_neg (Ne.symm hi)]; simp
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩) h
    rw [hrest]
    by_cases hc : c = k
    · simp [hc, hGkk]
    · simp [hc]; ring
  -- the off-diagonal entries of column `k` vanish
  have hzero : ∀ d, d ≠ k → (matP g) d k = 0 := by
    intro d hd
    have hGdd : (matP g) d d = σ := by rw [hGcol d d hd, if_pos rfl]
    have hsum : ∀ (M : Mat n) (v : Fin n → ℤ) (τ : ℤ), (∀ e i, i ≠ k → M e i = if e = i then τ else 0) →
        (M *ᵥ v) d = M d k * v k + τ * v d := by
      intro M v τ hM
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.sum_eq_single d]
      · rw [hM d d hd, if_pos rfl]
      · intro i hi hid; rw [hM d i (Finset.ne_of_mem_erase hi), if_neg (Ne.symm hid)]; simp
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hd, Finset.mem_univ d⟩) h
    rcases hσ with rfl | rfl
    · -- `σ = 1`
      have hpos : 0 ≤ (matP g) d k := by
        rcases hg.row_sc hB' d with h | h
        · exact h k
        · have := h d; omega
      have hgnn : ∀ x, NN x → NN (g x) := by
        intro x hx c; rw [hgx x hx c]
        have := hx c; have := hx k
        split_ifs with hc
        · simp; omega
        · have hck : 0 ≤ (matP g) c k := by
            rcases hg.row_sc hB' c with h | h
            · exact h k
            · have h1 := h c; rw [hGcol c c hc, if_pos rfl] at h1; omega
          nlinarith
      have hG'col : ∀ e i, i ≠ k → (matP g') e i = if e = i then 1 else 0 := by
        intro e i hi
        have h1 := hgg (Pi.single i 1)
        rw [hgi i hi, one_smul] at h1
        simp only [matP, of_apply, h1, Pi.single_apply]
      have hk := hgg (Pi.single k 1)
      rw [hg'.linear hB' (hgnn _ (nn_single k))] at hk
      have hk' := congrFun hk d
      rw [hsum (matP g') _ 1 hG'col] at hk'
      have e1 : g (Pi.single k 1) k = 1 := by rw [hgx _ (nn_single k)]; simp
      have e2 : g (Pi.single k 1) d = (matP g) d k := by rw [hgx _ (nn_single k)]; simp [hd, Ne.symm hd]
      rw [e1, e2] at hk'
      simp only [Pi.single_apply, if_neg hd, mul_one, one_mul] at hk'
      have hG'dk : 0 ≤ (matP g') d k := by
        rcases hg'.row_sc hB' d with h | h
        · exact h k
        · have := h d; rw [hG'col d d hd, if_pos rfl] at this; omega
      omega
    · -- `σ = -1`
      have hneg : (matP g) d k ≤ 0 := by
        rcases hg.row_sc hB' d with h | h
        · have := h d; omega
        · exact h k
      have hgnp : ∀ x, NN x → NN (-g x) := by
        intro x hx c; simp only [Pi.neg_apply]; rw [hgx x hx c]
        have := hx c; have := hx k
        split_ifs with hc
        · simp; omega
        · have hck : (matP g) c k ≤ 0 := by
            rcases hg.row_sc hB' c with h | h
            · have h1 := h c; rw [hGcol c c hc, if_pos rfl] at h1; omega
            · exact h k
          nlinarith
      have hB'n : IsSkew (-B') := fun i j => by simp [hB' i j]
      have hgn := hg'.neg
      have hlin := fun y (hy : NN y) => hgn.linear hB'n hy
      have hG''col : ∀ e i, i ≠ k → (matP (fun y => -g' (-y))) e i = if e = i then -1 else 0 := by
        intro e i hi
        have h1 := hgg (Pi.single i 1)
        rw [hgi i hi] at h1
        simp only [matP, of_apply]
        have : -(Pi.single i (1 : ℤ) : Fin n → ℤ) = (-1 : ℤ) • (Pi.single i (1 : ℤ) : Fin n → ℤ) := by simp
        rw [this, h1, Pi.neg_apply, Pi.single_apply]
        split_ifs <;> simp
      have hk := hgg (Pi.single k 1)
      have hk2 : -g' (-(-g (Pi.single k 1))) = -Pi.single k 1 := by
        rw [neg_neg, hk]
      rw [hlin _ (hgnp _ (nn_single k))] at hk2
      have hk' := congrFun hk2 d
      rw [hsum (matP (fun y => -g' (-y))) _ (-1) hG''col] at hk'
      have e1 : (-g (Pi.single k 1)) k = 1 := by
        simp only [Pi.neg_apply]; rw [hgx _ (nn_single k)]; simp
      have e2 : (-g (Pi.single k 1)) d = -(matP g) d k := by
        simp only [Pi.neg_apply]; rw [hgx _ (nn_single k)]; simp [hd, Ne.symm hd]
      rw [e1, e2] at hk'
      simp only [Pi.neg_apply, Pi.single_apply, if_neg hd, neg_zero, mul_one] at hk'
      have hG''dk : (matP (fun y => -g' (-y))) d k ≤ 0 := by
        rcases hgn.row_sc hB'n d with h | h
        · have := h d; rw [hG''col d d hd, if_pos rfl] at this; omega
        · exact h k
      omega
  intro x hx
  funext c
  rw [hgx x hx c]
  by_cases hc : c = k
  · simp [hc]
  · simp [hc, hzero c hc]

lemma PathMap.eps_sq {B B' : Mat n} {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ} (h : PathMap B B' φ ε) :
    ε * ε = 1 := by
  obtain ⟨ks, π, -, -, hε⟩ := h
  rw [hε]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;>
    rcases neg_one_pow_eq_or ℤ ks.length with h' | h' <;> rw [h'] <;> norm_num

lemma PathMap.skew_end {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (h : PathMap B B' φ ε) : IsSkew B' := by
  obtain ⟨ks, π, hB', -, -⟩ := h
  have hs := mutateSeq_isSkew ks hB
  rw [hB'] at hs
  intro i j
  have := hs (π.symm i) (π.symm j)
  simpa using this

/-- Conjugation along a mutation sequence. -/
lemma conj_seq {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : ∀ (ks : List (Fin n)) (B : Mat n), IsSkew B →
    ∀ (f : (Fin n → ℤ) → (Fin n → ℤ)) (εf : ℤ), PathMap B B f εf → SigP σ f →
      SigP σ (tropSeq B ks ∘ f ∘ tropSeq (mutateSeq ks B) ks.reverse) ∧
      PathMap (mutateSeq ks B) (mutateSeq ks B) (tropSeq B ks ∘ f ∘ tropSeq (mutateSeq ks B) ks.reverse) εf
  | [], B, hB, f, εf, hf, hfP => ⟨hfP, hf⟩
  | k :: ks, B, hB, f, εf, hf, hfP => by
    set B1 := mutate k B
    have hB1 : IsSkew B1 := mutate_isSkew hB
    have hh : PathMap B1 B (trop B1 k) (-1) := by
      have := PathMap.mu B1 k; rwa [mutate_mutate] at this
    have hf1 : PathMap B1 B1 (trop B k ∘ f ∘ trop B1 k) εf := by
      have := (hh.comp hf).comp (PathMap.mu B k); rwa [show -1 * εf * -1 = εf by ring] at this
    obtain ⟨ih1, ih2⟩ := conj_seq hσ ks B1 hB1 _ εf hf1 (conj_mu hB hf hσ hfP k)
    have e1 : tropSeq B (k :: ks) = tropSeq B1 ks ∘ trop B k := rfl
    have e2 : tropSeq (mutateSeq (k :: ks) B) (k :: ks).reverse =
        trop B1 k ∘ tropSeq (mutateSeq ks B1) ks.reverse := by
      funext y
      rw [List.reverse_cons, tropSeq_append]
      simp only [mutateSeq_cons, Function.comp_apply, tropSeq_cons, tropSeq_nil, mutateSeq_reverse]
      rfl
    rw [e1, e2]
    exact ⟨ih1, ih2⟩

/-- **Conjugation along a path map.** -/
theorem conj_path {B B' : Mat n} (hB : IsSkew B) {φ ψ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (hφ : PathMap B B' φ ε) (hψφ : ∀ x, ψ (φ x) = x) (hφψ : ∀ y, φ (ψ y) = y)
    {f : (Fin n → ℤ) → (Fin n → ℤ)} {εf : ℤ} (hf : PathMap B B f εf) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hfP : SigP σ f) : SigP σ (φ ∘ f ∘ ψ) ∧ PathMap B' B' (φ ∘ f ∘ ψ) εf := by
  obtain ⟨ψ', hψ', -, hφψ'⟩ := hφ.inv
  have hψeq : ψ = ψ' := by funext y; rw [← hφψ' y, hψφ, hφψ']
  subst hψeq
  refine ⟨?_, ?_⟩
  · obtain ⟨ks, π, hB', hφx, -⟩ := hφ
    obtain ⟨h1, -⟩ := conj_seq hσ ks B hB f εf hf hfP
    intro y hy
    have hψy : ψ y = tropSeq (mutateSeq ks B) ks.reverse (y ∘ π) := by
      have := tropSeq_reverse (mutateSeq ks B) ks.reverse (y ∘ π)
      rw [List.reverse_reverse, mutateSeq_reverse] at this
      have h2 : φ (tropSeq (mutateSeq ks B) ks.reverse (y ∘ π)) = y := by
        rw [hφx, this]; funext c; simp
      have h3 := hψφ (tropSeq (mutateSeq ks B) ks.reverse (y ∘ π))
      rw [h2] at h3; exact h3
    have hyπ : NN (y ∘ π) := fun i => hy (π i)
    simp only [Function.comp_apply, hψy, hφx]
    have := h1 _ hyπ
    simp only [Function.comp_apply] at this
    rw [this]; funext c; simp
  · have := (hψ'.comp hf).comp hφ
    rwa [show ε * εf * ε = εf * (ε * ε) by ring, hφ.eps_sq, mul_one] at this

/-! ### The order invariant -/

/-- `HasOrd B k`: some loop at `B` is `-id` on `P`, and `k` is the least positive integer with `f^k = id` on
`P` (astraprover's `o(B)`). -/
def HasOrd (B : Mat n) (k : ℕ) : Prop :=
  0 < k ∧ ∃ (f : (Fin n → ℤ) → (Fin n → ℤ)) (ε : ℤ), PathMap B B f ε ∧ SigP (-1) f ∧ SigP 1 (f^[k]) ∧
    ∀ j, 0 < j → j < k → ¬ SigP 1 (f^[j])

lemma PathMap.iterate {B : Mat n} {f : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ} (hf : PathMap B B f ε) :
    ∀ j : ℕ, PathMap B B (f^[j]) (ε ^ j)
  | 0 => by simpa using PathMap.refl B
  | j + 1 => by
    rw [Function.iterate_succ, pow_succ]
    have := hf.comp (PathMap.iterate hf j)
    rwa [mul_comm] at this

lemma sigP_one_comp {g w : (Fin n → ℤ) → (Fin n → ℤ)} (hw : SigP 1 w) : SigP 1 (g ∘ w) ↔ SigP 1 g := by
  constructor
  · intro h x hx; have := h x hx; simp only [Function.comp_apply, hw x hx, one_smul] at this ⊢; exact this
  · intro h x hx; simp only [Function.comp_apply, hw x hx, one_smul]; simpa using h x hx

lemma iterate_inv {f g : (Fin n → ℤ) → (Fin n → ℤ)} (h : ∀ x, f (g x) = x) :
    ∀ (j : ℕ) (x : Fin n → ℤ), f^[j] (g^[j] x) = x
  | 0, x => rfl
  | j + 1, x => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply', h, iterate_inv h j x]

/-- Two loops that are `-id` on `P` have the same order modulo loops that are `id` on `P`. -/
theorem iff_of_negLoops {B : Mat n} (hB : IsSkew B) {f f' : (Fin n → ℤ) → (Fin n → ℤ)} {ε ε' : ℤ}
    (hf : PathMap B B f ε) (hf' : PathMap B B f' ε') (hfP : SigP (-1) f) (hfP' : SigP (-1) f') (j : ℕ) :
    SigP 1 (f'^[j]) ↔ SigP 1 (f^[j]) := by
  obtain ⟨finv, hfinv, hfi, hif⟩ := hf.inv
  set u := finv ∘ f'
  have hu : PathMap B B u (ε' * ε) := hf'.comp hfinv
  have huP : SigP 1 u := by
    intro x hx
    simp only [u, Function.comp_apply, hfP' x hx, one_smul]
    have := hfi x; rw [hfP x hx] at this; simpa using this
  have hfu : f' = f ∘ u := by funext x; simp [u, hif]
  have key : ∀ j : ℕ, ∃ w ε'', PathMap B B w ε'' ∧ SigP 1 w ∧ f'^[j] = f^[j] ∘ w := by
    intro j
    induction j with
    | zero => exact ⟨id, 1, PathMap.refl B, fun x _ => by simp, by simp⟩
    | succ j ih =>
      obtain ⟨w, εw, hw, hwP, hwe⟩ := ih
      -- `v = f^{-j} u f^j`
      have hfj := hf.iterate j
      have hfinvj := hfinv.iterate j
      have hinv1 : ∀ x, f^[j] (finv^[j] x) = x := iterate_inv hif j
      have hinv2 : ∀ x, finv^[j] (f^[j] x) = x := iterate_inv hfi j
      obtain ⟨hvP, hv⟩ := conj_path hB hfinvj hinv1 hinv2 hu (Or.inl rfl) huP
      refine ⟨(finv^[j] ∘ u ∘ f^[j]) ∘ w, _, hw.comp hv, ?_, ?_⟩
      · intro x hx; simp only [Function.comp_apply, hwP x hx, one_smul]
        simpa using hvP x hx
      · funext x
        rw [Function.iterate_succ_apply', hwe]
        simp only [Function.comp_apply, Function.iterate_succ_apply', hfu, hinv1]
  obtain ⟨w, εw, -, hwP, hwe⟩ := key j
  rw [hwe, sigP_one_comp hwP]

theorem HasOrd.unique {B : Mat n} (hB : IsSkew B) {k k' : ℕ} (h : HasOrd B k) (h' : HasOrd B k') : k = k' := by
  obtain ⟨hk, f, ε, hf, hfP, hfk, hmin⟩ := h
  obtain ⟨hk', f', ε', hf', hfP', hfk', hmin'⟩ := h'
  have hiff := iff_of_negLoops hB hf hf' hfP hfP'
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd ((hiff k).mpr hfk) (hmin' k hk hlt)
  · exact heq
  · exact absurd ((hiff k').mp hfk') (hmin k' hk' hgt)

/-- **Invariance of the order** under path maps (mutation equivalence). -/
theorem HasOrd.of_pathMap {B B' : Mat n} (hB : IsSkew B) {φ : (Fin n → ℤ) → (Fin n → ℤ)} {ε : ℤ}
    (hφ : PathMap B B' φ ε) {k : ℕ} (h : HasOrd B k) : HasOrd B' k := by
  obtain ⟨hk, f, εf, hf, hfP, hfk, hmin⟩ := h
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := hφ.inv
  have hB' := hφ.skew_end hB
  have hit : ∀ j : ℕ, (φ ∘ f ∘ ψ)^[j] = φ ∘ f^[j] ∘ ψ := by
    intro j; induction j with
    | zero => funext x; simp [hφψ]
    | succ j ih => rw [Function.iterate_succ', ih, Function.iterate_succ']; funext x; simp [hψφ]
  have hback : ∀ j : ℕ, ψ ∘ (φ ∘ f^[j] ∘ ψ) ∘ φ = f^[j] := by
    intro j; funext x; simp [hψφ]
  obtain ⟨hnegP, hloop⟩ := conj_path hB hφ hψφ hφψ hf (Or.inr rfl) hfP
  refine ⟨hk, φ ∘ f ∘ ψ, εf, hloop, hnegP, ?_, fun j hj hjk => ?_⟩
  · rw [hit]; exact (conj_path hB hφ hψφ hφψ (hf.iterate k) (Or.inl rfl) hfk).1
  · intro hP
    rw [hit] at hP
    have hloopj : PathMap B' B' (φ ∘ f^[j] ∘ ψ) (ε * εf ^ j * ε) := (hψ.comp (hf.iterate j)).comp hφ
    have := (conj_path hB' hψ hφψ hψφ hloopj (Or.inl rfl) hP).1
    rw [hback j] at this
    exact hmin j hj hjk this

/-- `o` is an invariant of mutation equivalence (relabelling allowed). -/
theorem HasOrd.of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') {k : ℕ} (hk : HasOrd B k) :
    HasOrd B' k := by
  obtain ⟨ks, π, hks⟩ := h
  have hφ : PathMap B B' (fun x => (tropSeq B ks x) ∘ π.symm) ((Equiv.Perm.sign π : ℤ) * (-1) ^ ks.length) :=
    ⟨ks, π, hks, fun x => rfl, rfl⟩
  exact hk.of_pathMap hB hφ

end QuiverMutation.FPSTDec
