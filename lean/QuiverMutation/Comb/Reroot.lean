import QuiverMutation.Comb.RerootA

/-!
# Re-rooting by a source round (axiom-removal milestone M-A3, Theorem F2)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.2. Let `B⁰` be skew-symmetric and upper labelled,
`U = companion B⁰`, `Φ = coxeter B⁰`, `[P_i] = projClass B⁰ i`, `[I_i] = injClass B⁰ i`. For a path
`ks` write `d_a(ks) = dvec B⁰ ks a` (the right `χ₀`-dual basis of the `c`-vectors).

**Theorem F2.**
* (TS+) `dvec_srcRound_append`: `d_a(srcRound ++ ks) = tauD B⁰ (d_a(ks))`, where `tauD v = Φ v`
  unless `v = -[P_i]`, and `tauD (-[P_i]) = [P_i]` (the class-level `τ_C`);
* (TS) `dvec_revRound_append`: `d_a(srcRound.reverse ++ ks) = tauInvD B⁰ (d_a(ks))`, where
  `tauInvD v = Φ⁻¹ v` unless `v = [P_i]`, and `tauInvD [P_i] = -[P_i]` (the class-level `τ_C⁻¹`);
* iterated: `dvec_srcRep_append`, `dvec_revRep_append` (for `srcRep' n m`, `m` rounds);
* on `d`-vectors `tauD` and `tauInvD` are mutually inverse (`tauD_tauInvD_dvec`,
  `tauInvD_tauD_dvec`).

No hypothesis beyond `IsSkew B⁰`, `UpperLabelled B⁰` is needed (in particular neither connectivity
nor wildness).

**Proof.** `dual_at_prefix` is the class-level form of `PrefixRoot.lemmaD_prefix`: at the root `r_j`
(`C`-matrix `Γ_j`, exchange matrix `R_j`), the right `χ₀`-dual basis of `Γ_j C^{R_j}_{ks}` consists
of the lifts `liftD B⁰ j (d_a(srcPrefix n j ++ ks))`, where `liftD j` replaces `[P_b]` by `[I_b]`
for `b < j`. Induction on `j`: each step is the left-end formula (`LeftEnd.leftEnd`) at the source
`j` of `R_j`, with the family `G ks = gmat R_j (j :: ks)`; its hypotheses are Theorem F1 at `r_j`
(`RerootA.lean`). The left-end sign `ε` is read off from Theorem F1 (∗) at the initial root
(`liftD_dvec_apply`): row `j` of `G` is row `j` of the lifted dual basis, which is `≤ 0` except at
a `d`-vector `[P_j]`, where it is `1`. At `j = n`, `Γ_n = Φ` and `R_n = B⁰`, so the lifted dual
basis is `Φ d(ks)` (`liftD_dvec_srcRound_append`); undoing `liftD n` with (∗) gives (TS+). (TS) is
(TS+) for the path `srcRound.reverse ++ ks`, since `srcRound ++ srcRound.reverse` cancels
(`seedOf_append_reverse_append`), and `tauD` is inverted on `d`-vectors by `tauInvD`: a `d`-vector
`w` with `Φ w = [P_k]` is some `-[P_i]` (by (∗) and the inversion set of `Φ⁻¹`,
`exists_eq_neg_projClass_of_coxeter_eq`).

Also: the left-end signs along the round (check S9 of the blueprint), `gmat_root_row_pos_iff_round`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Class-level lifts and `τ_C^{±1}` -/

/-- The lift to the fundamental domain of the slice `Σ_j = {τP_b : b < j} ∪ {P_b : b ≥ j}`, on
classes: `[P_b] ↦ [I_b]` for `b < j` (that is, `-[P_b[1]] ↦ -[τP_b]`), the identity otherwise.
Replaces `PrefixRoot.liftP`. -/
noncomputable def liftD (B0 : Mat n) (j : ℕ) (v : Vec n) : Vec n :=
  if h : ∃ b : Fin n, (b : ℕ) < j ∧ v = projClass B0 b then injClass B0 h.choose else v

/-- The class-level `τ_C`: `Φ`, except `-[P_i] ↦ [P_i]` (blueprint `Θ⁻¹`). -/
noncomputable def tauD (B0 : Mat n) (v : Vec n) : Vec n :=
  if ∃ i, v = -projClass B0 i then -v else coxeter B0 *ᵥ v

/-- The class-level `τ_C⁻¹`: `Φ⁻¹`, except `[P_i] ↦ -[P_i]` (blueprint `Θ`). -/
noncomputable def tauInvD (B0 : Mat n) (v : Vec n) : Vec n :=
  if ∃ i, v = projClass B0 i then -v else coxPow (companion_isUnitri B0) (-1) *ᵥ v

lemma tauD_neg_projClass (B0 : Mat n) (i : Fin n) : tauD B0 (-projClass B0 i) = projClass B0 i := by
  rw [tauD, if_pos ⟨i, rfl⟩, neg_neg]

lemma tauD_of_not {B0 : Mat n} {v : Vec n} (h : ∀ i, v ≠ -projClass B0 i) :
    tauD B0 v = coxeter B0 *ᵥ v := by
  rw [tauD, if_neg fun ⟨i, hi⟩ => h i hi]

lemma tauInvD_projClass (B0 : Mat n) (i : Fin n) :
    tauInvD B0 (projClass B0 i) = -projClass B0 i := by
  rw [tauInvD, if_pos ⟨i, rfl⟩]

lemma tauInvD_of_not {B0 : Mat n} {v : Vec n} (h : ∀ i, v ≠ projClass B0 i) :
    tauInvD B0 v = coxPow (companion_isUnitri B0) (-1) *ᵥ v := by
  rw [tauInvD, if_neg fun ⟨i, hi⟩ => h i hi]

lemma simple_injective : Function.Injective (simple : Fin n → Vec n) := by
  intro i j h
  have := congrFun h i
  by_contra hij
  simp [simple, hij] at this

lemma projClass_injective (B : Mat n) : Function.Injective (projClass B) := by
  intro i j h
  apply simple_injective
  rw [← companion_transpose_mulVec_projClass B i, h, companion_transpose_mulVec_projClass]

lemma injClass_injective (B : Mat n) : Function.Injective (injClass B) := by
  intro i j h
  apply simple_injective
  rw [← companion_mulVec_injClass B i, h, companion_mulVec_injClass]

lemma liftD_projClass {B0 : Mat n} {j : ℕ} {b : Fin n} (hb : (b : ℕ) < j) :
    liftD B0 j (projClass B0 b) = injClass B0 b := by
  have h : ∃ b' : Fin n, (b' : ℕ) < j ∧ projClass B0 b = projClass B0 b' := ⟨b, hb, rfl⟩
  rw [liftD, dif_pos h, ← projClass_injective B0 h.choose_spec.2]

lemma liftD_of_not {B0 : Mat n} {j : ℕ} {v : Vec n}
    (h : ∀ b : Fin n, (b : ℕ) < j → v ≠ projClass B0 b) : liftD B0 j v = v := by
  rw [liftD, dif_neg]
  rintro ⟨b, hb, hv⟩
  exact h b hb hv

lemma liftD_zero (B0 : Mat n) (v : Vec n) : liftD B0 0 v = v :=
  liftD_of_not fun _ hb => absurd hb (Nat.not_lt_zero _)

lemma liftD_succ_of_ne {B0 : Mat n} {j : ℕ} (hj : j < n) {v : Vec n}
    (hv : v ≠ projClass B0 ⟨j, hj⟩) : liftD B0 (j + 1) v = liftD B0 j v := by
  by_cases h : ∃ b : Fin n, (b : ℕ) < j ∧ v = projClass B0 b
  · obtain ⟨b, hb, rfl⟩ := h
    rw [liftD_projClass hb, liftD_projClass (by omega)]
  · push Not at h
    rw [liftD_of_not h, liftD_of_not fun b hb hvb => ?_]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · exact h b hb hvb
    · exact hv (by rw [hvb]; congr; exact Fin.ext hb)

/-! ### Consequences of Theorem F1 at the initial root -/

section F1

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

lemma isRealRoot_projClass (i : Fin n) : IsRealRoot (cartan B0) (projClass B0 i) := by
  have hW : IsW (cartan B0) (coxPow (companion_isUnitri B0) (-1)) := by
    rw [cartan_eq_companion_add hskew hup]; exact isW_coxPow (companion_isUnitri B0) (-1)
  have := (hW.isRealRoot (injClass_isRealRoot hskew hup i)).neg (isCartanLike_cartan hskew)
  rwa [coxPow_neg_one_mulVec_injClass hskew hup, neg_neg] at this

omit hup in
/-- The `d`-vectors of a seed are pairwise distinct. -/
lemma dvec_injective (hup : UpperLabelled B0) (ks : List (Fin n)) :
    Function.Injective (dvec B0 ks) := by
  intro a b h
  by_contra hab
  have h1 := bil_dvec_cvec hskew hup ks a b
  rw [if_neg hab, h, bil_dvec_cvec hskew hup ks b b, if_pos rfl] at h1
  exact one_ne_zero h1

/-- The `d`-vectors depend only on the seed. -/
theorem dvec_eq_of_seedOf_eq {ks ks' : List (Fin n)} (h : seedOf B0 ks = seedOf B0 ks') :
    dvec B0 ks = dvec B0 ks' := by
  funext a
  symm
  apply eq_dvec_of_bil hskew hup ks
  intro b
  rw [h]
  exact bil_dvec_cvec hskew hup ks' a b

/-- **The value of a lifted `d`-vector at `j`.** If `d_a = [P_j]` then `(liftD j d_a)_j = 1`;
otherwise `(liftD j d_a)_j ≤ 0`. (From (∗): `d_a ≤ 0`, or `d_a = [P_i]`, lifted to `[I_i]` if
`i < j`; and `[I_i]_j = 0` for `i < j`, `[P_i]_j = 0` for `i > j`.) -/
theorem liftD_dvec_apply {j : ℕ} (hj : j < n) (ks : List (Fin n)) (a : Fin n) :
    (dvec B0 ks a = projClass B0 ⟨j, hj⟩ ∧ liftD B0 j (dvec B0 ks a) ⟨j, hj⟩ = 1) ∨
      (dvec B0 ks a ≠ projClass B0 ⟨j, hj⟩ ∧ liftD B0 j (dvec B0 ks a) ⟨j, hj⟩ ≤ 0) := by
  set k : Fin n := ⟨j, hj⟩ with hk
  rcases dvec_sign hskew hup ks a with hn | ⟨i, hi⟩
  · have hne : ∀ b, dvec B0 ks a ≠ projClass B0 b := fun b h => by
      have := hn b; rw [h, projClass_self] at this; omega
    exact Or.inr ⟨hne k, by rw [liftD_of_not fun b _ => hne b]; exact hn k⟩
  · rw [hi]
    rcases lt_trichotomy i k with h | rfl | h
    · refine Or.inr ⟨(projClass_injective B0).ne (ne_of_lt h), ?_⟩
      rw [liftD_projClass (show (i : ℕ) < j from h), injClass_of_lt B0 h]
    · refine Or.inl ⟨rfl, ?_⟩
      rw [liftD_of_not fun b hb e => absurd (projClass_injective B0 e)
        (fun e' => by rw [← e'] at hb; simp [k] at hb), projClass_self]
    · refine Or.inr ⟨(projClass_injective B0).ne (ne_of_gt h), ?_⟩
      rw [liftD_of_not fun b hb e => absurd (projClass_injective B0 e)
        (fun e' => by
          rw [← e'] at hb; exact absurd (Fin.lt_def.1 h) (by simp [k]; omega)),
        projClass_of_lt B0 h]

/-- A `d`-vector `w` with `Φ w = [P_k]` is some `-[P_i]`: by (∗), either `w ≤ 0`, and then
`w = Φ⁻¹[P_k] ≤ 0` forces `[P_k] = [I_i]` (inversion set of `Φ⁻¹`), so `w = -[P_i]`; or
`w = [P_i]`, but `Φ[P_i] = -[I_i] ≤ 0`. -/
theorem exists_eq_neg_projClass_of_coxeter_eq {ks : List (Fin n)} {a k : Fin n}
    (h : coxeter B0 *ᵥ dvec B0 ks a = projClass B0 k) : ∃ i, dvec B0 ks a = -projClass B0 i := by
  have hw : dvec B0 ks a = coxPow (companion_isUnitri B0) (-1) *ᵥ projClass B0 k := by
    rw [← h, mulVec_mulVec, coxPow_neg_one_mul_coxeter hskew hup, one_mulVec]
  rcases dvec_sign hskew hup ks a with hn | ⟨i, hi⟩
  · rw [hw] at hn
    obtain ⟨i, hi⟩ := (coxeter_inv_nonpos_iff hskew hup (isRealRoot_projClass hskew hup k)
      (projClass_nonneg hup k)).1 hn
    exact ⟨i, by rw [hw, hi, coxPow_neg_one_mulVec_injClass hskew hup]⟩
  · exfalso
    rw [hi, coxeter_mulVec_projClass hskew hup] at h
    have h1 := congrFun h k
    rw [projClass_self, Pi.neg_apply] at h1
    have := injClass_nonneg hup i k
    omega

end F1

/-! ### Seeds of `l ++ l.reverse ++ ks` -/

lemma foldl_mutate_append_reverse (l : List (Fin n)) (t : Seed n) :
    (l ++ l.reverse).foldl (fun t k => t.mutate k) t = t := by
  induction l generalizing t with
  | nil => rfl
  | cons k l ih =>
    rw [List.reverse_cons, List.cons_append, List.foldl_cons, ← List.append_assoc,
      List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Seed.mutate_mutate]

/-- A path followed by its reverse cancels. -/
theorem seedOf_append_reverse_append (B0 : Mat n) (l ks : List (Fin n)) :
    seedOf B0 (l ++ l.reverse ++ ks) = seedOf B0 ks := by
  unfold seedOf
  rw [List.foldl_append, foldl_mutate_append_reverse]

/-! ### The class-level Lemma D at the roots `r_j` -/

section Prefix

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

/-- Row `j` of the `G`-matrix relative to `r_j` is row `j` of any left dual `Dm` of
`Γ_j C^{R_j}_{j :: ks}` (since row `j` of `Γ_jᵀ U₀ᵀ` is `e_jᵀ`). -/
lemma gmat_root_row_of_dual {j : ℕ} (hj : j < n) {ks : List (Fin n)} {Dm : Mat n}
    (h : Dmᵀ * companion B0 * ((seedOf B0 (srcPrefix n j)).C *
      (seedOf (seedOf B0 (srcPrefix n j)).B (⟨j, hj⟩ :: ks)).C) = 1) (a : Fin n) :
    gmat (seedOf B0 (srcPrefix n j)).B (⟨j, hj⟩ :: ks) ⟨j, hj⟩ a = Dm ⟨j, hj⟩ a := by
  set Γ := (seedOf B0 (srcPrefix n j)).C
  have hGeq : gmat (seedOf B0 (srcPrefix n j)).B (⟨j, hj⟩ :: ks) = Γᵀ * (companion B0)ᵀ * Dm := by
    refine leftInv_unique (gmat_root_transpose_mul_cmat hskew hup hj.le (⟨j, hj⟩ :: ks)) ?_
    rw [← h]; simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hGeq, mul_apply]
  have hrowUΓ : ∀ i, (Γᵀ * (companion B0)ᵀ) ⟨j, hj⟩ i = if i = ⟨j, hj⟩ then 1 else 0 := fun i => by
    rw [← transpose_mul, transpose_apply, prefix_UΓ_col' hskew hup hj i]
  simp only [hrowUΓ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Lemma D at the roots `r_j`, class-level** (port of `PrefixRoot.lemmaD_prefix`): the right
`χ₀`-dual basis of the `c`-vectors relative to `r_j`, taken to `K₀` by `Γ_j`, consists of the lifts
`liftD B0 j (d_a(srcPrefix n j ++ ks))`. -/
theorem dual_at_prefix : ∀ j, j ≤ n → ∀ ks : List (Fin n),
    (colMat fun a => liftD B0 j (dvec B0 (srcPrefix n j ++ ks) a))ᵀ * companion B0 *
      ((seedOf B0 (srcPrefix n j)).C * (seedOf (seedOf B0 (srcPrefix n j)).B ks).C) = 1 := by
  intro j
  induction j with
  | zero =>
    intro _ ks
    have h0 : srcPrefix n 0 = [] := by simp [srcPrefix]
    have hD : (colMat fun a => liftD B0 0 (dvec B0 (srcPrefix n 0 ++ ks) a)) = dualBasis B0 ks := by
      ext i a
      simp only [colMat, of_apply, h0, List.nil_append, liftD_zero]
      rfl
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
    have hRskew : IsSkew R := root_isSkew hskew j
    have hsrc : srcPrefix n (j + 1) = srcPrefix n j ++ [k] := srcPrefix_succ hjn
    have hR' : (seedOf B0 (srcPrefix n (j + 1))).B = mutate k R := by
      rw [hsrc, seedOf_append_singleton]; rfl
    have hΓ' : (seedOf B0 (srcPrefix n (j + 1))).C = Γ * (1 + rowE 1 k R) := by
      rw [hsrc, seedOf_append_singleton]
      exact mutate_C_eq_mul _ k (Or.inl rfl) (fun i => by
        rw [one_mul]; exact (srcPrefix_inv' hskew hup j hjn.le).2.1 i k (le_refl j))
    have hT : srcPrefix n j ++ k :: ks = srcPrefix n (j + 1) ++ ks := by
      rw [hsrc, List.append_assoc]; rfl
    -- the two lifted dual bases
    have hIH := ih hjn.le (k :: ks)
    rw [hT] at hIH
    generalize hDm : (colMat fun a => liftD B0 j (dvec B0 (srcPrefix n (j + 1) ++ ks) a)) = Dm
      at hIH
    generalize hDm' : (colMat fun a => liftD B0 (j + 1) (dvec B0 (srcPrefix n (j + 1) ++ ks) a))
      = Dm'
    have hDm_apply : ∀ i a, Dm i a = liftD B0 j (dvec B0 (srcPrefix n (j + 1) ++ ks) a) i := by
      intro i a; rw [← hDm]; rfl
    have hDm'_apply : ∀ i a,
        Dm' i a = liftD B0 (j + 1) (dvec B0 (srcPrefix n (j + 1) ++ ks) a) i := by
      intro i a; rw [← hDm']; rfl
    -- the left-end formula at the source `k` of `R`, with `G ks = gmat R (k :: ks)`
    set G : List (Fin n) → Mat n := fun ks => gmat R (k :: ks) with hGdef
    have hG : ∀ ks, (G ks)ᵀ * (seedOf R (k :: ks)).C = 1 :=
      fun ks => gmat_root_transpose_mul_cmat hskew hup hjn.le (k :: ks)
    have hrow : ∀ ks, (∀ a, 0 ≤ G ks k a) ∨ ∀ a, G ks k a ≤ 0 :=
      fun ks => gmat_root_row_signCoherent hskew hup hjn (k :: ks)
    have hsc : ∀ ks a, (∀ i, 0 ≤ (seedOf R (k :: ks)).C i a) ∨
        ∀ i, (seedOf R (k :: ks)).C i a ≤ 0 :=
      fun ks a => cvec_signCoherent_root hskew hup hjn.le (k :: ks) a
    have hsc1 : ∀ ks a, (∀ i, 0 ≤ (seedOf (mutate k R) ks).C i a) ∨
        ∀ i, (seedOf (mutate k R) ks).C i a ≤ 0 := by
      intro ks a; rw [← hR']; exact cvec_signCoherent_root hskew hup hj ks a
    have hexch : ∀ ks, (seedOf R (k :: ks)).B =
        ((seedOf R (k :: ks)).C)ᵀ * R * (seedOf R (k :: ks)).C :=
      fun ks => exchange_root hskew hup hjn.le (k :: ks)
    obtain ⟨ε, hε, hεG, hCrel⟩ :=
      leftEnd hRskew (source_rot' hskew hup hjn) G hG hrow hsc hsc1 hexch ks
    -- row `k` of `G` is row `k` of `Dm`
    have hGrow : ∀ a, G ks k a = Dm k a := gmat_root_row_of_dual hskew hup hjn hIH
    -- the comparison
    set Crel := (seedOf R (k :: ks)).C
    set X := Γ * Crel with hX
    change Dm'ᵀ * U * ((seedOf B0 (srcPrefix n (j + 1))).C *
      (seedOf (seedOf B0 (srcPrefix n (j + 1))).B ks).C) = 1
    rw [hΓ', hR', hCrel]
    rcases hε with rfl | rfl
    · -- `ε = 1`: the column with `d_{a0} = [P_k]` moves from `[P_k]` to `[I_k]`
      obtain ⟨a0, ha0⟩ : ∃ a0, dvec B0 (srcPrefix n (j + 1) ++ ks) a0 = projClass B0 k := by
        have hCG : Crel * (G ks)ᵀ = 1 := mul_eq_one_comm.1 (hG ks)
        have hkk := congrFun (congrFun hCG k) k
        rw [mul_apply, one_apply, if_pos rfl] at hkk
        obtain ⟨a, -, ha⟩ : ∃ a ∈ Finset.univ, Crel k a * (G ks)ᵀ a k ≠ 0 := by
          by_contra hno; push Not at hno
          rw [Finset.sum_eq_zero hno] at hkk; exact zero_ne_one hkk
        have hGa : G ks k a ≠ 0 := fun h => ha (by rw [transpose_apply, h, mul_zero])
        have hpos : 0 < G ks k a := lt_of_le_of_ne (by simpa using hεG a) (Ne.symm hGa)
        rw [hGrow, hDm_apply] at hpos
        refine ⟨a, ?_⟩
        rcases liftD_dvec_apply hskew hup hjn (srcPrefix n (j + 1) ++ ks) a with ⟨h, -⟩ | ⟨-, hle⟩
        · exact h
        · exact absurd hle (not_le.2 hpos)
      have hne : ∀ a, a ≠ a0 → dvec B0 (srcPrefix n (j + 1) ++ ks) a ≠ projClass B0 k :=
        fun a ha h => ha (dvec_injective hskew hup _ (h.trans ha0.symm))
      have hcol_ne : ∀ a, a ≠ a0 → ∀ i, Dm' i a = Dm i a := by
        intro a ha i
        rw [hDm'_apply, hDm_apply, liftD_succ_of_ne hjn (hne a ha)]
      have hcol0 : ∀ i, Dm' i a0 = Q i k := by
        intro i
        rw [hDm'_apply, ha0, liftD_projClass (show ((k : Fin n) : ℕ) < j + 1 by simp [k]),
          injClass_apply]
      have hD0 : ∀ i, Dm i a0 = Q k i := by
        intro i
        rw [hDm_apply, ha0, liftD_of_not fun b hb e => absurd (projClass_injective B0 e)
          (fun e' => by rw [← e'] at hb; simp [k] at hb), projClass_apply]
      have hDk : ∀ a, Dm k a = if a = a0 then 1 else 0 := by
        intro a
        by_cases ha : a = a0
        · subst ha; rw [if_pos rfl, hD0]; exact companionInv_diag _ _
        · rw [if_neg ha]
          have hge := hεG a
          rw [hGrow] at hge
          rcases liftD_dvec_apply hskew hup hjn (srcPrefix n (j + 1) ++ ks) a with
            ⟨h, -⟩ | ⟨-, hle⟩
          · exact absurd h (hne a ha)
          · rw [hDm_apply] at hge ⊢; linarith
      -- the product of the two `E`-matrices
      set r : Fin n → ℤ := fun c => ((1 - Qᵀ * U) * X) k c with hr
      have hE : (1 + rowE 1 k R) * leftE 1 k R =
          1 + Matrix.of fun i c => if i = k then R k c else 0 := by
        ext i c
        rw [mul_one_add_rowE_apply, add_apply, add_apply, add_apply, one_apply, one_apply, of_apply]
        simp only [rowE]
        have hsrc' : ∀ c, 0 ≤ R k c := source_rot' hskew hup hjn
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
        · simp [hi]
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
        have hΓik : Γ i k = Q i k := prefix_Γ_col' hskew hup hjn i
        rw [hΓik]
        simp only [mul_assoc, ← Finset.mul_sum]
        congr 1
        have hRrow : ∀ l, R k l = ((1 - Qᵀ * U) * Γ) k l := prefix_R_row' hskew hup hjn
        simp only [hr]
        rw [show X = Γ * Crel from rfl, ← Matrix.mul_assoc, mul_apply]
        exact Finset.sum_congr rfl fun l _ => by rw [hRrow l]
      rw [hX']
      ext a c
      have hUY : ∀ i, (U * Matrix.of fun i c => Q i k * r c) i c =
          (if i = k then 1 else 0) * r c := by
        intro i
        rw [mul_apply, ← one_apply, ← hUQ, mul_apply, Finset.sum_mul]
        try simp only [of_apply]
        exact Finset.sum_congr rfl fun l _ => by ring
      have hsplit : (Dm'ᵀ * U * (X + Matrix.of fun i c => Q i k * r c)) a c =
          (Dm'ᵀ * U * X) a c + Dm' k a * r c := by
        rw [Matrix.mul_add, add_apply]
        congr 1
        rw [Matrix.mul_assoc, mul_apply, Finset.sum_congr rfl fun i _ => by rw [hUY i]]
        simp only [transpose_apply, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [hsplit]
      by_cases ha : a = a0
      · subst ha
        have h1 : (Dm'ᵀ * U * X) a c = (Qᵀ * U * X) k c := by
          simp only [mul_apply, transpose_apply, hcol0]
        have h2 : (Dmᵀ * U * X) a c = (Q * U * X) k c := by
          simp only [mul_apply, transpose_apply, hD0]
        have h3 := congrFun (congrFun hIH a) c
        rw [h2, hQU, Matrix.one_mul] at h3
        rw [h1, hcol0, show Q k k = 1 from companionInv_diag B0 k, one_mul, one_apply]
        simp only [hr, sub_mul, Matrix.one_mul, sub_apply]
        rw [h3, one_apply]; ring
      · have h1 : (Dm'ᵀ * U * X) a c = (Dmᵀ * U * X) a c := by
          simp only [mul_apply, transpose_apply, hcol_ne a ha]
        rw [h1, hIH, hcol_ne a ha, hDk, if_neg ha, zero_mul, add_zero]
    · -- `ε = -1`: no `d`-vector is `[P_k]`, nothing moves
      have hDeq : Dm' = Dm := by
        ext i a
        rw [hDm'_apply, hDm_apply]
        rcases liftD_dvec_apply hskew hup hjn (srcPrefix n (j + 1) ++ ks) a with
          ⟨-, h1⟩ | ⟨h, -⟩
        · exfalso
          have := hεG a
          rw [hGrow, hDm_apply, h1] at this
          norm_num at this
        · rw [liftD_succ_of_ne hjn h]
      rw [hDeq, show leftE (-1) k R = 1 + rowE 1 k R by simp [leftE],
        show Γ * (1 + rowE 1 k R) * ((1 + rowE 1 k R) * Crel) =
          Γ * ((1 + rowE 1 k R) * (1 + rowE 1 k R)) * Crel by simp only [Matrix.mul_assoc],
        one_add_rowE_sq, Matrix.mul_one]
      exact hIH

/-- Row `j` of the `G`-matrix relative to `r_j`: `G_{j a} = (liftD j d_a)_j` for the seed
`srcPrefix n (j+1) ++ ks`. -/
theorem gmat_root_row_eq {j : ℕ} (hj : j < n) (ks : List (Fin n)) (a : Fin n) :
    gmat (seedOf B0 (srcPrefix n j)).B (⟨j, hj⟩ :: ks) ⟨j, hj⟩ a =
      liftD B0 j (dvec B0 (srcPrefix n (j + 1) ++ ks) a) ⟨j, hj⟩ := by
  have h := dual_at_prefix hskew hup j hj.le (⟨j, hj⟩ :: ks)
  rw [gmat_root_row_of_dual hskew hup hj h a]
  simp only [colMat, of_apply]
  rw [srcPrefix_succ hj, List.append_assoc]
  rfl

/-- **The left-end sign at `r_j`**, in classes: row `j` of the `G`-matrix relative to `r_j` has a
positive entry iff `[P_j]` is a `d`-vector of the seed `srcPrefix n (j+1) ++ ks`. -/
theorem gmat_root_row_pos_iff {j : ℕ} (hj : j < n) (ks : List (Fin n)) :
    (∃ b, 0 < gmat (seedOf B0 (srcPrefix n j)).B (⟨j, hj⟩ :: ks) ⟨j, hj⟩ b) ↔
      ∃ a, dvec B0 (srcPrefix n (j + 1) ++ ks) a = projClass B0 ⟨j, hj⟩ := by
  simp only [gmat_root_row_eq hskew hup hj]
  constructor
  · rintro ⟨b, hb⟩
    rcases liftD_dvec_apply hskew hup hj (srcPrefix n (j + 1) ++ ks) b with ⟨h, -⟩ | ⟨-, hle⟩
    · exact ⟨b, h⟩
    · exact absurd hle (not_le.2 hb)
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rcases liftD_dvec_apply hskew hup hj (srcPrefix n (j + 1) ++ ks) a with ⟨-, h1⟩ | ⟨h, -⟩
    · rw [h1]; norm_num
    · exact absurd ha h

end Prefix

/-! ### Theorem F2 -/

section F2

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hskew hup

/-- `dual_at_prefix` at `j = n`: since `Γ_n = Φ`, `R_n = B⁰` and `Φ` preserves `χ₀`,
`liftD n (d_a(srcRound ++ ks)) = Φ d_a(ks)`. -/
theorem liftD_dvec_srcRound_append (ks : List (Fin n)) (a : Fin n) :
    liftD B0 n (dvec B0 (srcRound n ++ ks) a) = coxeter B0 *ᵥ dvec B0 ks a := by
  have h := dual_at_prefix hskew hup n le_rfl ks
  have hR : (seedOf B0 (srcPrefix n n)).B = B0 := by
    rw [seedOf_B]; exact mutateSeq_srcRound' hskew hup
  have hΓ : (seedOf B0 (srcPrefix n n)).C = coxeter B0 := cmat_srcRound hskew hup
  rw [hR, hΓ] at h
  have h2 : (colMat fun a => coxeter B0 *ᵥ dvec B0 ks a)ᵀ * companion B0 *
      (coxeter B0 * (seedOf B0 ks).C) = 1 := by
    have hcol : (colMat fun a => coxeter B0 *ᵥ dvec B0 ks a) = coxeter B0 * dualBasis B0 ks := by
      ext i a; simp [colMat, mulVec, dotProduct, mul_apply, dvec]
    have hpres : (coxeter B0)ᵀ * companion B0 * coxeter B0 = companion B0 := by
      rw [coxeter_eq_coxPow_one hskew hup]; exact coxPow_preserves _ 1
    rw [hcol, transpose_mul]
    calc (dualBasis B0 ks)ᵀ * (coxeter B0)ᵀ * companion B0 * (coxeter B0 * (seedOf B0 ks).C)
        = (dualBasis B0 ks)ᵀ * ((coxeter B0)ᵀ * companion B0 * coxeter B0) *
            (seedOf B0 ks).C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hpres]; exact dualBasis_spec hskew hup ks
  have := eq_of_transpose_mul_eq_one (M := companion B0 * (coxeter B0 * (seedOf B0 ks).C))
    (by rw [← Matrix.mul_assoc]; exact h) (by rw [← Matrix.mul_assoc]; exact h2)
  funext i
  have := congrFun (congrFun this i) a
  simpa [colMat, srcRound] using this

/-- **(TS+) Theorem F2, forward**: the source round acts on `d`-vectors as the class-level `τ_C`:
`d_a(srcRound ++ ks) = tauD B0 (d_a(ks))`. -/
theorem dvec_srcRound_append (ks : List (Fin n)) (a : Fin n) :
    dvec B0 (srcRound n ++ ks) a = tauD B0 (dvec B0 ks a) := by
  have h := liftD_dvec_srcRound_append hskew hup ks a
  have hs := dvec_sign hskew hup (srcRound n ++ ks) a
  generalize dvec B0 (srcRound n ++ ks) a = v at h hs ⊢
  generalize dvec B0 ks a = w at h ⊢
  by_cases hw : ∃ i, w = -projClass B0 i
  · obtain ⟨i, rfl⟩ := hw
    rw [tauD_neg_projClass]
    rw [mulVec_neg, coxeter_mulVec_projClass hskew hup, neg_neg] at h
    by_cases hv : ∃ b : Fin n, v = projClass B0 b
    · obtain ⟨b, rfl⟩ := hv
      rw [liftD_projClass b.isLt] at h
      rw [injClass_injective B0 h]
    · push Not at hv
      rw [liftD_of_not fun b _ => hv b] at h
      exfalso
      rcases hs with hn | ⟨i', hi'⟩
      · have := hn i; rw [h, injClass_self] at this; omega
      · exact hv i' hi'
  · push Not at hw
    rw [tauD_of_not hw]
    have hv : ∀ b : Fin n, (b : ℕ) < n → v ≠ projClass B0 b := by
      intro b _ hb
      rw [hb, liftD_projClass b.isLt] at h
      apply hw b
      have := congrArg (fun x => coxPow (companion_isUnitri B0) (-1) *ᵥ x) h
      simp only [mulVec_mulVec, coxPow_neg_one_mul_coxeter hskew hup, one_mulVec,
        coxPow_neg_one_mulVec_injClass hskew hup] at this
      exact this.symm
    rw [← h, liftD_of_not hv]

/-- **(TS) Theorem F2, backward**: the reversed source round acts on `d`-vectors as the class-level
`τ_C⁻¹`: `d_a(srcRound.reverse ++ ks) = tauInvD B0 (d_a(ks))`. -/
theorem dvec_revRound_append (ks : List (Fin n)) (a : Fin n) :
    dvec B0 ((srcRound n).reverse ++ ks) a = tauInvD B0 (dvec B0 ks a) := by
  have h := dvec_srcRound_append hskew hup ((srcRound n).reverse ++ ks) a
  rw [← List.append_assoc,
    dvec_eq_of_seedOf_eq hskew hup (seedOf_append_reverse_append B0 (srcRound n) ks)] at h
  have hc : ∀ k, coxeter B0 *ᵥ dvec B0 ((srcRound n).reverse ++ ks) a = projClass B0 k →
      ∃ i, dvec B0 ((srcRound n).reverse ++ ks) a = -projClass B0 i :=
    fun _ hk => exists_eq_neg_projClass_of_coxeter_eq hskew hup hk
  generalize dvec B0 ((srcRound n).reverse ++ ks) a = w at h hc ⊢
  rw [h]
  by_cases hw : ∃ i, w = -projClass B0 i
  · obtain ⟨i, rfl⟩ := hw
    rw [tauD_neg_projClass, tauInvD_projClass]
  · push Not at hw
    rw [tauD_of_not hw, tauInvD_of_not fun k hk => by
        obtain ⟨i, hi⟩ := hc k hk; exact hw i hi,
      mulVec_mulVec, coxPow_neg_one_mul_coxeter hskew hup, one_mulVec]

/-- **The left-end signs along the source round** (blueprint check S9): for the seed
`srcRound ++ ks`, reached from the root `r_j` by `(srcRound n).drop j ++ ks`, row `j` of the
`G`-matrix relative to `r_j` has a positive entry iff `-[P_j]` is a `d`-vector of `ks`. -/
theorem gmat_root_row_pos_iff_round {j : ℕ} (hj : j < n) (ks : List (Fin n)) :
    (∃ b, 0 < gmat (seedOf B0 (srcPrefix n j)).B ((srcRound n).drop j ++ ks) ⟨j, hj⟩ b) ↔
      ∃ a, dvec B0 ks a = -projClass B0 ⟨j, hj⟩ := by
  have hlen : j < (srcRound n).length := by simp [srcRound, srcPrefix, hj]
  have hdrop : (srcRound n).drop j = ⟨j, hj⟩ :: (srcRound n).drop (j + 1) := by
    rw [List.drop_eq_getElem_cons hlen]
    congr 1
    simp [srcRound, srcPrefix]
  have hpre : srcPrefix n (j + 1) ++ ((srcRound n).drop (j + 1) ++ ks) = srcRound n ++ ks := by
    have htake : srcPrefix n (j + 1) = (srcRound n).take (j + 1) := by
      simp only [srcRound, srcPrefix, List.take_take]
      congr 1
      omega
    rw [← List.append_assoc, htake, List.take_append_drop]
  rw [hdrop, List.cons_append, gmat_root_row_pos_iff hskew hup hj, hpre]
  simp only [dvec_srcRound_append hskew hup]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    by_cases hw : ∃ i, dvec B0 ks a = -projClass B0 i
    · obtain ⟨i, hi⟩ := hw
      rw [hi, tauD_neg_projClass] at ha
      rw [hi, projClass_injective B0 ha]
    · push Not at hw
      rw [tauD_of_not hw] at ha
      obtain ⟨i, hi⟩ := exists_eq_neg_projClass_of_coxeter_eq hskew hup ha
      exact absurd hi (hw i)
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, tauD_neg_projClass]⟩

/-! ### Iterated rounds -/

/-- `m` source rounds (copy of `ClusterRound.srcRep`). -/
def srcRep' (n m : ℕ) : List (Fin n) := (List.replicate m (srcRound n)).flatten

omit hskew hup in
lemma srcRep'_succ (m : ℕ) : srcRep' n (m + 1) = srcRound n ++ srcRep' n m := by
  simp [srcRep', List.replicate_succ]

omit hskew hup in
lemma srcRep'_succ' (m : ℕ) : srcRep' n (m + 1) = srcRep' n m ++ srcRound n := by
  simp [srcRep', List.replicate_succ']

/-- `m` source rounds return `B⁰` (copy of `ClusterRound.mutateSeq_srcRep`). -/
theorem mutateSeq_srcRep' (m : ℕ) : mutateSeq (srcRep' n m) B0 = B0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [srcRep'_succ, mutateSeq_append, mutateSeq_srcRound' hskew hup, ih]

/-- (TS+) iterated: `d_a(srcRep' m ++ ks) = tauD^m (d_a(ks))`. -/
theorem dvec_srcRep_append (m : ℕ) (ks : List (Fin n)) (a : Fin n) :
    dvec B0 (srcRep' n m ++ ks) a = (tauD B0)^[m] (dvec B0 ks a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [srcRep'_succ, List.append_assoc, dvec_srcRound_append hskew hup, ih,
      Function.iterate_succ_apply']

/-- (TS) iterated: `d_a((srcRep' m).reverse ++ ks) = tauInvD^m (d_a(ks))`. -/
theorem dvec_revRep_append (m : ℕ) (ks : List (Fin n)) (a : Fin n) :
    dvec B0 ((srcRep' n m).reverse ++ ks) a = (tauInvD B0)^[m] (dvec B0 ks a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [srcRep'_succ', List.reverse_append, List.append_assoc, dvec_revRound_append hskew hup, ih,
      Function.iterate_succ_apply']

/-- The exchange matrix does not change along `(srcRep' m).reverse`. -/
theorem seedOf_revRep_append_B (m : ℕ) (ks : List (Fin n)) :
    (seedOf B0 ((srcRep' n m).reverse ++ ks)).B = (seedOf B0 ks).B := by
  rw [seedOf_B, seedOf_B, mutateSeq_append]
  congr 1
  have h := mutateSeq_reverse (srcRep' n m) B0
  rwa [mutateSeq_srcRep' hskew hup] at h

/-- `tauD` undoes `tauInvD` on `d`-vectors. -/
theorem tauD_tauInvD_dvec (ks : List (Fin n)) (a : Fin n) :
    tauD B0 (tauInvD B0 (dvec B0 ks a)) = dvec B0 ks a := by
  rw [← dvec_revRound_append hskew hup, ← dvec_srcRound_append hskew hup, ← List.append_assoc,
    dvec_eq_of_seedOf_eq hskew hup (seedOf_append_reverse_append B0 (srcRound n) ks)]

/-- `tauInvD` undoes `tauD` on `d`-vectors. -/
theorem tauInvD_tauD_dvec (ks : List (Fin n)) (a : Fin n) :
    tauInvD B0 (tauD B0 (dvec B0 ks a)) = dvec B0 ks a := by
  have h := seedOf_append_reverse_append B0 (srcRound n).reverse ks
  rw [List.reverse_reverse] at h
  rw [← dvec_srcRound_append hskew hup, ← dvec_revRound_append hskew hup, ← List.append_assoc,
    dvec_eq_of_seedOf_eq hskew hup h]

end F2

end QuiverMutation
