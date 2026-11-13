import QuiverMutation.IgusaSchiffler
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Seed orders (writeup Proposition `seedorder`)

For a seed `t` of the cluster pattern of an upper labelled acyclic `B⁰`, let `σ` list the `c`-vectors
in the Speyer–Thomas order (positive ones first, product of reflections `= Φ`), and `w_a` the
`c`-vector in position `a`. Then
* (a) `(χ₀(w_a, w_b))_{a,b} = U(B^t, σ)` (`seedGram`, i.e. Igusa–Schiffler, and `B^t = C_tᵀB⁰C_t`);
* (b) `StOk(U(B^t, σ), ε)` for the signs `ε_a` of the `w_a`;
* (c) the reflections `s_{w_a}` generate `W` (Baumeister–Dyer–Stump–Wegener).

Consequently the *transport map* `L : e_a ↦ w_a` is an isometry `χ_U → χ₀` with `L c_U = Φ L`
(`transport_coxeter`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A skew matrix is `Uᵀ - U` for its companion `U = U(B, id)`. -/
lemma skew_eq_companion {B : Mat n} (hB : IsSkew B) : B = (companion B)ᵀ - companion B := by
  ext a b
  simp only [companion, sub_apply, transpose_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h]
  · have := hB a a; simp; omega
  · simp [ne_of_lt h, ne_of_gt h, h, not_lt_of_gt h, hB b a]

lemma bil_cartan_eq (hskew : ∀ {B : Mat n}, IsSkew B → UpperLabelled B →
    cartan B = companion B + (companion B)ᵀ) {B : Mat n} (hB : IsSkew B) (hup : UpperLabelled B)
    (x y : Vec n) :
    bil (cartan B) x y = bil (companion B) x y + bil (companion B) y x := by
  rw [hskew hB hup]
  simp only [bil, add_mulVec, dotProduct_add]
  congr 1
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

/-- `c`-vectors under mutation: `c'_k = -c_k`, and `c'_j = c_j + [ε b_kj]₊ c_k` for `j ≠ k`,
where `ε` is the sign of `c_k`. -/
lemma cvec_mutate_ne {t : Seed n} {k j : Fin n} (hjk : j ≠ k) :
    (Nonneg (t.cvec k) → (t.mutate k).cvec j = t.cvec j + pos (t.B k j) • t.cvec k) ∧
    (Nonpos (t.cvec k) → (t.mutate k).cvec j = t.cvec j + pos (-t.B k j) • t.cvec k) := by
  constructor
  · intro h; ext i
    have hi := h i
    simp only [Seed.cvec, Seed.mutate, if_neg hjk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Seed.cvec] at hi
    rw [show pos (t.C i k) = t.C i k from max_eq_left hi,
      show pos (-t.C i k) = 0 from max_eq_right (by linarith)]
    ring
  · intro h; ext i
    have hi := h i
    simp only [Seed.cvec, Seed.mutate, if_neg hjk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [Seed.cvec] at hi
    rw [show pos (t.C i k) = 0 from max_eq_right hi,
      show pos (-t.C i k) = -t.C i k from max_eq_left (by linarith)]
    ring

lemma cvec_mutate_self {t : Seed n} {k : Fin n} : (t.mutate k).cvec k = -t.cvec k := by
  ext i; simp [Seed.cvec, Seed.mutate]

lemma castAdd_lt_iff (a b : Fin n) : Fin.castAdd n a < Fin.castAdd n b ↔ a < b := by
  simp only [Fin.lt_def, Fin.coe_castAdd]

lemma companion_bigQ_cc {B0 : Mat n} {w : ℤ} (a b : Fin n) :
    companion (bigQ B0 w) (Fin.castAdd n a) (Fin.castAdd n b) = companion B0 a b := by
  simp only [companion, (Fin.castAdd_injective n n).eq_iff, castAdd_lt_iff, bigQ_cc]

/-- **Igusa–Schiffler for seeds** (formerly the axiom `igusaSchiffler`): the `c`-vectors of a seed
can be ordered with the positive ones first so that `χ₀(c_{τ b}, c_{τ a}) = 0` for `a < b`. For a
nondegenerate Cartan matrix this is `igusaSchiffler_nondeg` applied to the Speyer–Thomas order; in
general the seed is a block of a seed of `bigQ B⁰ w` (nondegenerate), and the order is induced. -/
theorem seedGram {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ a b, a < b → bil (companion B0) ((seedOf B0 ks).cvec (τ b)) ((seedOf B0 ks).cvec (τ a)) = 0) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (τ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (τ b)))) := by
  set N := ∑ a, ∑ b, |cartan B0 a b| with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _
  set w : ℤ := 4 * N + 1 with hw
  have hBs : IsSkew (bigQ B0 w) := bigQ_skew hskew
  have hBu : UpperLabelled (bigQ B0 w) := bigQ_upper hup (by omega)
  have hBd := cartan_bigQ_det_ne (w := w) hskew (by omega)
  set t := seedOf B0 ks with ht
  set t' := seedOf (bigQ B0 w) (ks.map (Fin.castAdd n)) with ht'
  obtain ⟨hroots', -, τ', hpos', hcox'⟩ :=
    (speyerThomas (bigQ B0 w) hBs hBu t'.cvec).1 ⟨ks.map (Fin.castAdd n), 1, fun _ => rfl⟩
  have hIS' := igusaSchiffler_nondeg (bigQ B0 w) hBs hBu (fun a => t'.cvec (τ' a))
    (fun a => hroots' (τ' a)) hcox' hBd
  obtain ⟨-, hC, hC0⟩ := bigQ_seed (B0 := B0) (w := w) ks
  have e1 : ∀ p i, t'.cvec (Fin.castAdd n p) (Fin.castAdd n i) = t.cvec p i := fun p i => hC i p
  have e0 : ∀ p i, t'.cvec (Fin.castAdd n p) (Fin.natAdd n i) = 0 := fun p i => hC0 i p
  have hnn : ∀ p, Nonneg (t'.cvec (Fin.castAdd n p)) ↔ Nonneg (t.cvec p) := fun p => by
    constructor
    · intro h i
      have := h (Fin.castAdd n i)
      rwa [e1] at this
    · intro h i
      induction i using Fin.addCases with
      | left i => rw [e1]; exact h i
      | right i => rw [e0]
  have hnp : ∀ p, Nonpos (t'.cvec (Fin.castAdd n p)) ↔ Nonpos (t.cvec p) := fun p => by
    constructor
    · intro h i
      have := h (Fin.castAdd n i)
      rwa [e1] at this
    · intro h i
      induction i using Fin.addCases with
      | left i => rw [e1]; exact h i
      | right i => rw [e0]
  have hbil : ∀ p q, bil (companion (bigQ B0 w)) (t'.cvec (Fin.castAdd n p))
      (t'.cvec (Fin.castAdd n q)) = bil (companion B0) (t.cvec p) (t.cvec q) := fun p q => by
    simp only [bil, dotProduct, mulVec, Fin.sum_univ_add, e1, e0, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, companion_bigQ_cc]
  -- the induced order
  set f : Fin n → ℕ := fun v => (τ'.symm (Fin.castAdd n v) : ℕ) with hf
  have hfi : Function.Injective f := fun v v' h =>
    Fin.castAdd_injective n n (τ'.symm.injective (Fin.ext h))
  set σ := Tuple.sort f with hσ
  set ps : Fin n → Fin (n + n) := fun a => τ'.symm (Fin.castAdd n (σ a)) with hps
  have hpsσ : ∀ a, τ' (ps a) = Fin.castAdd n (σ a) := fun a => by simp [hps]
  have hpslt : ∀ a b, a < b → ps a < ps b := by
    intro a b h
    have h1 := Tuple.monotone_sort f h.le
    simp only [Function.comp, hf] at h1
    have hne : f (σ a) ≠ f (σ b) := fun e => h.ne (σ.injective (hfi e))
    exact Fin.lt_def.2 (lt_of_le_of_ne h1 hne)
  refine ⟨σ, fun a b hab => ?_, fun a b hab => ?_⟩
  · have := hIS' (ps a) (ps b) (hpslt a b hab)
    simp only [hpsσ] at this
    rw [hbil] at this
    exact this
  · have := hpos' (ps a) (ps b) (hpslt a b hab)
    simpa only [hpsσ, hnn, hnp] using this

/-- Along a mutation at `k`, every `c`-vector `c_j` (`j ≠ k`) is either unchanged or replaced by
`s_{c_k}(c_j)` (from the order of `seedGram` and `B^t = C_tᵀB⁰C_t`). -/
lemma cvec_mutate_mem {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) {k j : Fin n} (hjk : j ≠ k) :
    ((seedOf B0 ks).mutate k).cvec j = (seedOf B0 ks).cvec j ∨
      ((seedOf B0 ks).mutate k).cvec j =
        reflMat (cartan B0) ((seedOf B0 ks).cvec k) *ᵥ (seedOf B0 ks).cvec j := by
  set t := seedOf B0 ks
  have hS := isCartanLike_cartan hskew
  obtain ⟨hroots, hob, -⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩
  obtain ⟨τ, hIS, hpos⟩ := seedGram hskew hup ks
  have hbc := bil_cartan_eq (fun h1 h2 => cartan_eq_companion_add h1 h2) hskew hup
  -- `b_kj = χ(c_j, c_k) - χ(c_k, c_j)`
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  have hB0 := skew_eq_companion hskew
  have hb : t.B k j = bil (companion B0) (t.cvec j) (t.cvec k) -
      bil (companion B0) (t.cvec k) (t.cvec j) := by
    rw [hNZ, transpose_mul_mul_apply]
    change t.cvec k ⬝ᵥ (B0 *ᵥ t.cvec j) = _
    calc t.cvec k ⬝ᵥ (B0 *ᵥ t.cvec j)
        = t.cvec k ⬝ᵥ ((companion B0)ᵀ *ᵥ t.cvec j) -
          t.cvec k ⬝ᵥ (companion B0 *ᵥ t.cvec j) := by
          conv_lhs => rw [hB0]
          rw [sub_mulVec, dotProduct_sub]
      _ = _ := by
          simp only [bil]
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  -- positions in the Speyer–Thomas order
  set p := τ.symm k
  set q := τ.symm j
  have hτp : τ p = k := Equiv.apply_symm_apply τ k
  have hτq : τ q = j := Equiv.apply_symm_apply τ j
  have hpq : p ≠ q := fun h => hjk (by rw [← hτq, ← hτp, h])
  have hISkj : q < p → bil (companion B0) (t.cvec k) (t.cvec j) = 0 := fun h => by
    have := hIS q p h; simp only [hτp, hτq] at this; exact this
  have hISjk : p < q → bil (companion B0) (t.cvec j) (t.cvec k) = 0 := fun h => by
    have := hIS p q h; simp only [hτp, hτq] at this; exact this
  have hxor := fun a => realRoot_nonneg_xor hskew (hroots a)
  have hrefl : reflMat (cartan B0) (t.cvec k) *ᵥ t.cvec j =
      t.cvec j - bil (cartan B0) (t.cvec k) (t.cvec j) • t.cvec k := reflMat_mulVec _ _ _
  have hcomm : bil (cartan B0) (t.cvec j) (t.cvec k) = bil (cartan B0) (t.cvec k) (t.cvec j) :=
    bil_comm hS _ _
  rcases (hxor k).1 with hk | hk
  · have hc := (cvec_mutate_ne hjk).1 hk
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `c_k` before `c_j`
      have h0 := hISjk hlt
      by_cases hbpos : 0 < t.B k j
      · right
        rw [hc, hrefl, show pos (t.B k j) = t.B k j from max_eq_left hbpos.le, hb, h0, hbc]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h0]; ring
      · left
        rw [hc, show pos (t.B k j) = 0 from max_eq_right (not_lt.1 hbpos), zero_smul, add_zero]
    · -- `c_j` before `c_k`: both positive, and `b_kj = (c_j, c_k) ≤ 0`
      left
      have h0 := hISkj hlt
      have hj : Nonneg (t.cvec j) := by
        have := hpos q p hlt
        rw [hτp, hτq] at this
        rcases (hxor j).1 with h | h
        · exact h
        · exact absurd ⟨h, hk⟩ this
      have hle : bil (cartan B0) (t.cvec j) (t.cvec k) ≤ 0 := hob j k hjk (Or.inl ⟨hj, hk⟩)
      have hbk : t.B k j ≤ 0 := by rw [hb, h0, sub_zero]; rw [hbc, h0] at hle; linarith
      rw [hc, show pos (t.B k j) = 0 from max_eq_right hbk, zero_smul, add_zero]
  · have hc := (cvec_mutate_ne hjk).2 hk
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `c_k` before `c_j`: both negative, and `b_kj = -(c_k, c_j) ≥ 0`
      left
      have h0 := hISjk hlt
      have hj : Nonpos (t.cvec j) := by
        have := hpos p q hlt
        rw [hτp, hτq] at this
        rcases (hxor j).1 with h | h
        · exact absurd ⟨hk, h⟩ this
        · exact h
      have hle : bil (cartan B0) (t.cvec k) (t.cvec j) ≤ 0 := hob k j (Ne.symm hjk) (Or.inr ⟨hk, hj⟩)
      have hbk : 0 ≤ t.B k j := by rw [hb, h0]; rw [hbc, h0] at hle; linarith
      rw [hc, show pos (-t.B k j) = 0 from max_eq_right (by linarith), zero_smul, add_zero]
    · -- `c_j` before `c_k`
      have h0 := hISkj hlt
      by_cases hbneg : t.B k j < 0
      · right
        rw [hc, hrefl, show pos (-t.B k j) = -t.B k j from max_eq_left (by linarith), hb, h0,
          ← hcomm, hbc, h0]
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      · left
        rw [hc, show pos (-t.B k j) = 0 from max_eq_right (by linarith), zero_smul, add_zero]

lemma IsWgen.mono {S : Mat n} {gs gs' : Fin n → Vec n} {M : Mat n} (h : IsWgen S gs M)
    (hsub : ∀ a, IsWgen S gs' (reflMat S (gs a))) : IsWgen S gs' M := by
  induction h with
  | one => exact .one
  | mul a _ ih => exact (hsub a).comp ih

lemma IsWgen.exists_list {S : Mat n} {gs : Fin n → Vec n} {M : Mat n} (h : IsWgen S gs M)
    (τ : Equiv.Perm (Fin n)) : ∃ L : List (Fin n), M = (L.map fun a => reflMat S (gs (τ a))).prod := by
  induction h with
  | one => exact ⟨[], by simp⟩
  | @mul a M _ ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨τ.symm a :: L, ?_⟩
    rw [List.map_cons, List.prod_cons, ← hL, Equiv.apply_symm_apply]

/-- **The reflections in the `c`-vectors of any seed generate `W`** (the consequence of
Baumeister–Dyer–Stump–Wegener that is used; proved by induction along mutations). -/
theorem cvec_generate {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) (i : Fin n) :
    IsWgen (cartan B0) (seedOf B0 ks).cvec (reflMat (cartan B0) (simple i)) := by
  have hS := isCartanLike_cartan hskew
  induction ks using List.reverseRecOn generalizing i with
  | nil =>
    have : (seedOf B0 []).cvec = simple := by
      funext a; ext j; simp [Seed.cvec, simple, Pi.single_apply, one_apply, eq_comm]
    rw [this]; exact IsWgen.gen i
  | append_singleton ks k ih =>
    rw [seedOf_append_singleton]
    set t := seedOf B0 ks
    have hroots : ∀ a, IsRealRoot (cartan B0) (t.cvec a) :=
      ((speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩).1
    -- every `s_{c_a}` lies in the group generated by the new reflections
    have hsub : ∀ a, IsWgen (cartan B0) (t.mutate k).cvec (reflMat (cartan B0) (t.cvec a)) := by
      intro a
      have hk' : reflMat (cartan B0) ((t.mutate k).cvec k) = reflMat (cartan B0) (t.cvec k) := by
        rw [cvec_mutate_self, reflMat_neg]
      by_cases hak : a = k
      · subst hak; rw [← hk']; exact IsWgen.gen a
      · rcases cvec_mutate_mem hskew hup ks hak with h | h
        · rw [← h]; exact IsWgen.gen a
        · -- `s_{c_a} = s_{c_k} s_{c'_a} s_{c_k}`
          have hkk := (hroots k).bil_self hS
          have hW := (hroots k).reflMat_isW hS
          have hss := reflMat_mul_self hkk
          have hconj := reflMat_mulVec_conj hS hW hss hss (t.cvec a)
          rw [← h] at hconj
          have : reflMat (cartan B0) (t.cvec a) = reflMat (cartan B0) (t.cvec k) *
              reflMat (cartan B0) ((t.mutate k).cvec a) * reflMat (cartan B0) (t.cvec k) := by
            rw [hconj]
            simp only [← Matrix.mul_assoc]
            rw [hss, Matrix.one_mul, Matrix.mul_assoc, hss, Matrix.mul_one]
          rw [this, ← hk']
          exact ((IsWgen.gen k).comp (IsWgen.gen a)).comp (IsWgen.gen k)
    exact (ih i).mono hsub

/-- **Proposition `seedorder`.** -/
theorem seedOrder {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (ks : List (Fin n)) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ a b, bil (companion B0) ((seedOf B0 ks).cvec (σ a)) ((seedOf B0 ks).cvec (σ b)) =
        companionAt (seedOf B0 ks).B σ a b) ∧
      StOk (companionAt (seedOf B0 ks).B σ)
        (fun a => if Nonneg ((seedOf B0 ks).cvec (σ a)) then 1 else -1) ∧
      (∀ i, ∃ L : List (Fin n), reflMat (cartan B0) (simple i) =
        (L.map fun a => reflMat (cartan B0) ((seedOf B0 ks).cvec (σ a))).prod) ∧
      (∀ a b, a < b → ¬ (Nonpos ((seedOf B0 ks).cvec (σ a)) ∧
        Nonneg ((seedOf B0 ks).cvec (σ b)))) ∧
      (∀ a, IsRealRoot (cartan B0) ((seedOf B0 ks).cvec (σ a))) := by
  set t := seedOf B0 ks
  have hS := isCartanLike_cartan hskew
  obtain ⟨hroots, hob, -⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun _ => rfl⟩
  obtain ⟨τ, hIS, hpos⟩ := seedGram hskew hup ks
  have hwroot : ∀ a, IsRealRoot (cartan B0) (t.cvec (τ a)) := fun a => hroots (τ a)
  have hbc := bil_cartan_eq (fun h1 h2 => cartan_eq_companion_add h1 h2) hskew hup
  have hdiag : ∀ a, bil (companion B0) (t.cvec (τ a)) (t.cvec (τ a)) = 1 := by
    intro a
    have := (hwroot a).bil_self hS
    rw [hbc] at this; omega
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  have hB0 := skew_eq_companion hskew
  have hB : ∀ a b, t.B (τ a) (τ b) = bil (companion B0) (t.cvec (τ b)) (t.cvec (τ a)) -
      bil (companion B0) (t.cvec (τ a)) (t.cvec (τ b)) := by
    intro a b
    rw [hNZ, transpose_mul_mul_apply]
    change t.cvec (τ a) ⬝ᵥ (B0 *ᵥ t.cvec (τ b)) = _
    calc t.cvec (τ a) ⬝ᵥ (B0 *ᵥ t.cvec (τ b))
        = t.cvec (τ a) ⬝ᵥ ((companion B0)ᵀ *ᵥ t.cvec (τ b)) -
          t.cvec (τ a) ⬝ᵥ (companion B0 *ᵥ t.cvec (τ b)) := by
          conv_lhs => rw [hB0]
          rw [sub_mulVec, dotProduct_sub]
      _ = _ := by
          simp only [bil]
          rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  have hsgn : ∀ c, (Nonneg (t.cvec (τ c)) ∨ Nonpos (t.cvec (τ c))) :=
    fun c => (realRoot_nonneg_xor hskew (hwroot c)).1
  refine ⟨τ, fun a b => ?_, fun a b hab => ⟨fun heq => ?_, fun ha hb => ?_⟩, fun i => ?_,
    hpos, hwroot⟩
  · -- (a)
    simp only [companionAt, companion, relabel_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg (ne_of_lt h), if_pos h]
      have := hB a b; rw [hIS a b h] at this
      linarith
    · simp only [if_true]; exact hdiag a
    · rw [if_neg (ne_of_gt h), if_neg (not_lt_of_gt h)]
      exact hIS b a h
  · -- (b), same signs
    simp only [companionAt, companion, relabel_apply, if_neg (ne_of_lt hab), if_pos hab]
    have hgram : -t.B (τ a) (τ b) = bil (cartan B0) (t.cvec (τ a)) (t.cvec (τ b)) := by
      rw [hB a b, hbc, hIS a b hab]; ring
    rw [hgram]
    refine hob (τ a) (τ b) (τ.injective.ne (ne_of_lt hab)) ?_
    by_cases ha : Nonneg (t.cvec (τ a))
    · have hb : Nonneg (t.cvec (τ b)) := by
        by_contra hb; simp only [if_pos ha, if_neg hb] at heq; norm_num at heq
      exact Or.inl ⟨ha, hb⟩
    · have hb : ¬ Nonneg (t.cvec (τ b)) := by
        intro hb; simp only [if_neg ha, if_pos hb] at heq; norm_num at heq
      exact Or.inr ⟨(hsgn a).resolve_left ha, (hsgn b).resolve_left hb⟩
  · -- (b), negative before positive: impossible in the Speyer–Thomas order
    exfalso
    have hna : ¬ Nonneg (t.cvec (τ a)) := by
      intro h; simp only [if_pos h] at ha; norm_num at ha
    have hpb : Nonneg (t.cvec (τ b)) := by
      by_contra h; simp only [if_neg h] at hb; norm_num at hb
    exact hpos a b hab ⟨(hsgn a).resolve_left hna, hpb⟩
  · -- (c)
    exact (cvec_generate hskew hup ks i).exists_list τ

/-- If `Pᵀ V P = W` for upper unitriangular `V, W` (and hence `P` is invertible), then the Coxeter
matrices satisfy `c_V P = P c_W`. -/
lemma coxeter_conj_of_gram {V W P : Mat n} (hV : IsUnitri V) (hW : IsUnitri W)
    (hgram : Pᵀ * V * P = W) :
    reflProd (V + Vᵀ) simple * P = P * reflProd (W + Wᵀ) simple := by
  have hdetP : IsUnit P.det := by
    have h1 : W.det = 1 := det_eq_one_of_unitri hW
    rw [← hgram, det_mul, det_mul, det_transpose, det_eq_one_of_unitri hV, mul_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  set Pinv := P⁻¹
  have hPP : P * Pinv = 1 := mul_nonsing_inv P hdetP
  have hVc : V * reflProd (V + Vᵀ) simple = -Vᵀ := mul_reflProd_simple hV
  have hWc : W * reflProd (W + Wᵀ) simple = -Wᵀ := mul_reflProd_simple hW
  have hdetV : IsUnit V.det := by rw [det_eq_one_of_unitri hV]; exact isUnit_one
  have hL : (V⁻¹ * Pinvᵀ) * (Pᵀ * V) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Pinvᵀ, ← transpose_mul, hPP, transpose_one,
      Matrix.one_mul, nonsing_inv_mul V hdetV]
  have heq : (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) =
      (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
    calc (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) = Pᵀ * (V * reflProd (V + Vᵀ) simple) * P := by
          simp only [Matrix.mul_assoc]
      _ = -Wᵀ := by rw [hVc, ← hgram]; simp [transpose_mul, Matrix.mul_assoc]
      _ = W * reflProd (W + Wᵀ) simple := hWc.symm
      _ = (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
          rw [← hgram]; simp only [Matrix.mul_assoc]
  calc reflProd (V + Vᵀ) simple * P
      = (V⁻¹ * Pinvᵀ) * (Pᵀ * V) * (reflProd (V + Vᵀ) simple * P) := by rw [hL, Matrix.one_mul]
    _ = (V⁻¹ * Pinvᵀ) * (Pᵀ * V) * (P * reflProd (W + Wᵀ) simple) := by
        rw [Matrix.mul_assoc _ (Pᵀ * V), heq, ← Matrix.mul_assoc]
    _ = P * reflProd (W + Wᵀ) simple := by rw [hL, Matrix.one_mul]

/-- **Transport at a seed order**: with `L = colMat w`, `L c_U = Φ L` for `U = U(B^t, σ)`. -/
lemma transport_coxeter {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {t : Seed n} {σ : Equiv.Perm (Fin n)}
    (hgram : ∀ a b, bil (companion B0) (t.cvec (σ a)) (t.cvec (σ b)) = companionAt t.B σ a b) :
    coxeter B0 * colMat (fun a => t.cvec (σ a)) =
      colMat (fun a => t.cvec (σ a)) * reflProd (companionAt t.B σ + (companionAt t.B σ)ᵀ) simple := by
  have hG : (colMat fun a => t.cvec (σ a))ᵀ * companion B0 * colMat (fun a => t.cvec (σ a)) =
      companionAt t.B σ := by
    ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram a b
  have := coxeter_conj_of_gram (companion_isUnitri B0) (companion_isUnitri _) hG
  rw [coxeter, cartan_eq_companion_add hskew hup]
  exact this

end QuiverMutation
