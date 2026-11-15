import QuiverMutation.ClusterRound

/-!
# Stabilization of `c`-vectors under re-rooting, and Lemma `tau-shift`

The transjective objects of the cluster category have lifts `cT x` (`x ∈ ℤ × Fin n`):
`τ^{x₁} P_{x₂}` for `x₁ ≤ 0` (preprojective), `(τ^{x₁-1} P_{x₂})[1]` for `x₁ ≥ 1` (`P_i[1]` and the
preinjectives); `τ_C (cT x) = cT (x₁ + 1, x₂)`. Every lift is transjective or a regular module
(`fd_cases`), and `τ_C` acts on regular modules by `τ`.

Re-rooting the cluster pattern by `m` source rounds turns the cluster-tilting object of a seed into
`τ_C^{-m}` of it (`ctOf_srcRep_append`, `foldl_append_reverse`). For `m` large all transjective
summands are preprojective, so by Lemma D the classes `Φ^m d` of the dual basis, hence `Φ^m C`,
stop depending on `m` (`stable_C`). This is the proof of Lemma `tau-shift` in the writeup
(Section `sec:tauproof`), and `tauShift_of_cluster` is the lemma.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} (D : DerivedModel B0)

/-- The lift of the transjective object `τ^{x₁} P_{x₂}` of the cluster category. -/
def cT (x : ℤ × Fin n) : D.Obj := if x.1 ≤ 0 then D.tobj x else D.sh (D.tobj (x.1 - 1, x.2))

variable {D}

lemma tau_tobj (x : ℤ × Fin n) : D.tau (D.tobj x) = D.tobj (x.1 + 1, x.2) := by
  simp only [tobj]; rw [add_comm, _root_.zpow_add, zpow_one, Equiv.Perm.mul_apply]

lemma tobj_zero (i : Fin n) : D.tobj (0, i) = D.P i := by simp [tobj]

lemma cT_fd (x : ℤ × Fin n) : D.IsFD (D.cT x) := by
  unfold cT
  split_ifs with h
  · exact Or.inl (D.T_mod x.1 x.2 h)
  · by_cases h1 : x.1 = 1
    · right; exact ⟨x.2, by rw [h1]; simp [tobj]⟩
    · left; have := D.T_shmod (x.1 - 1) x.2 (by omega); exact this

lemma cls_cT (hskew : IsSkew B0) (hup : UpperLabelled B0) (x : ℤ × Fin n) :
    D.cls (D.cT x) = if x.1 ≤ 0 then tclass B0 x.1 x.2 else -tclass B0 (x.1 - 1) x.2 := by
  unfold cT
  split_ifs
  · exact D.cls_tobj hskew hup x
  · rw [D.cls_sh, D.cls_tobj hskew hup]

lemma tauC_cT (x : ℤ × Fin n) : D.tauC (D.cT x) = D.cT (x.1 + 1, x.2) := by
  by_cases h0 : x.1 = 0
  · have hx : D.cT x = D.P x.2 := by
      unfold cT; rw [if_pos (by omega), show x = (0, x.2) from Prod.ext h0 rfl, tobj_zero]
    rw [hx, tauC_of_P]
    unfold cT; rw [if_neg (by simp [h0]), h0, zero_add, sub_self, tobj_zero]
  by_cases hneg : x.1 < 0
  · have hx : D.cT x = D.tobj x := by unfold cT; rw [if_pos hneg.le]
    have hnP : ∀ j, D.tobj x ≠ D.P j := fun j h => by
      rw [← tobj_zero] at h; have := D.tobj_injective h; rw [this] at hneg; simp at hneg
    rw [hx, tauC_of_not_P hnP, tau_tobj]
    unfold cT; rw [if_pos (by simp; omega)]
  · have hx : D.cT x = D.sh (D.tobj (x.1 - 1, x.2)) := by unfold cT; rw [if_neg (by omega)]
    have hnP : ∀ j, D.sh (D.tobj (x.1 - 1, x.2)) ≠ D.P j := fun j h => by
      rw [← tobj_zero] at h; exact D.tobj_ne_sh_tobj _ _ h.symm
    rw [hx, tauC_of_not_P hnP, ← D.sh_tau, tau_tobj]
    unfold cT; rw [if_neg (by simp; omega)]; simp

lemma cT_ne_regular (x : ℤ × Fin n) : ¬ D.IsRegular (D.cT x) := by
  rintro ⟨-, h1, h2⟩
  unfold cT at h1 h2
  split_ifs at h1 h2
  · exact h1 x rfl
  · exact h2 _ rfl

lemma cT_injective {x y : ℤ × Fin n} (h : D.cT x = D.cT y) : x = y := by
  unfold cT at h
  split_ifs at h with hx hy hy
  · exact D.tobj_injective h
  · exact absurd h (D.tobj_ne_sh_tobj _ _)
  · exact absurd h.symm (D.tobj_ne_sh_tobj _ _)
  · have := D.tobj_injective (D.sh.injective h)
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (by omega) this.2

lemma tobj_mod_le' {x : ℤ × Fin n} (hx : D.IsMod (D.tobj x)) : x.1 ≤ 0 := by
  by_contra h; push Not at h
  have h2 := D.T_shmod x.1 x.2 h
  have := D.mod_unique (D.tobj x) (D.sh (D.tobj x)) 1 0 hx h2 (by simp [tobj])
  omega

/-- Every lift is transjective or a regular module. -/
lemma fd_cases {X : D.Obj} (hX : D.IsFD X) : (∃ x, X = D.cT x) ∨ D.IsRegular X := by
  rcases hX with hm | ⟨i, rfl⟩
  · by_cases h1 : ∃ x, X = D.tobj x
    · obtain ⟨x, rfl⟩ := h1
      exact Or.inl ⟨x, by unfold cT; rw [if_pos (tobj_mod_le' hm)]⟩
    by_cases h2 : ∃ y, X = D.sh (D.tobj y)
    · obtain ⟨y, rfl⟩ := h2
      have hy : 1 ≤ y.1 := by
        by_contra hy; push Not at hy
        exact sh_ne_mod_of_mod (D.T_mod y.1 y.2 (by omega)) hm rfl
      exact Or.inl ⟨(y.1 + 1, y.2), by unfold cT; rw [if_neg (by simp; omega)]; simp⟩
    · push Not at h1 h2
      exact Or.inr ⟨hm, h1, h2⟩
  · exact Or.inl ⟨(1, i), by unfold cT; rw [if_neg (by norm_num)]; simp [tobj_zero]⟩

/-- `τ_C` acts on regular modules by `τ`, and keeps them regular. -/
lemma tauC_regular (C : D.ClusterModel) {R : D.Obj} (hR : D.IsRegular R) :
    D.tauC R = D.tau R ∧ D.IsRegular (D.tau R) := by
  have hnP : ∀ j, R ≠ D.P j := fun j h => hR.2.1 (0, j) (by rw [h, tobj_zero])
  have e := tauC_of_not_P hnP
  refine ⟨e, ?_⟩
  have hfd : D.IsFD (D.tau R) := e ▸ C.tauC_fd R (Or.inl hR.1)
  rcases fd_cases hfd with ⟨x, hx⟩ | hreg
  · exfalso
    have h1 : D.tauC (D.cT (x.1 - 1, x.2)) = D.tauC R := by rw [tauC_cT, e, hx]; simp
    have := tauC_injOn (cT_fd _) (Or.inl hR.1) h1
    exact cT_ne_regular _ (this ▸ hR)
  · exact hreg

lemma tauC_iter_cT (m : ℕ) (x : ℤ × Fin n) :
    (D.tauC)^[m] (D.cT x) = D.cT (x.1 + m, x.2) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, tauC_cT]; push_cast; ring_nf

lemma tauC_iter_regular (C : D.ClusterModel) (m : ℕ) {R : D.Obj} (hR : D.IsRegular R) :
    D.IsRegular ((D.tauC)^[m] R) ∧ D.cls ((D.tauC)^[m] R) = coxeter B0 ^ m *ᵥ D.cls R := by
  induction m with
  | zero => simp [hR]
  | succ m ih =>
    obtain ⟨hreg, hcls⟩ := ih
    obtain ⟨e, hreg'⟩ := tauC_regular C hreg
    rw [Function.iterate_succ_apply', e]
    exact ⟨hreg', by rw [D.cls_tau, hcls, mulVec_mulVec, ← pow_succ']⟩

lemma iter_tauCT_val (C : D.ClusterModel) (m : ℕ) (T : {T : Fin n → D.Obj // D.IsCT T})
    (i : Fin n) : ((tauCT C)^[m] T).1 i = (D.tauC)^[m] (T.1 i) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl

/-- The cluster-tilting object of the re-rooted seed: `τ_C^m (ctOf (rev(srcRep m) ++ ks)) = ctOf ks`. -/
lemma iter_ctOf_reroot (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0) (m : ℕ)
    (ks : List (Fin n)) (i : Fin n) :
    (D.tauC)^[m] ((ctOf C.complement ((srcRep n m).reverse ++ ks)).1 i) =
      (ctOf C.complement ks).1 i := by
  rw [← iter_tauCT_val C, ← ctOf_srcRep_append C hskew hup]
  unfold ctOf
  rw [← List.append_assoc, List.foldl_append, foldl_append_reverse]

/-- The classes `Φ^m d` of the dual basis at the re-rooted seeds stop depending on `m`. -/
theorem stable_dvec (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : ∃ (M : ℕ) (w : Fin n → Vec n), ∀ m, M ≤ m → ∀ i,
      coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ((srcRep n m).reverse ++ ks) i = w i := by
  have hcase : ∀ i, ∃ (b : ℕ) (v : Vec n), ∀ m, b ≤ m →
      coxPow (companion_isUnitri B0) (m : ℤ) *ᵥ dvec B0 ((srcRep n m).reverse ++ ks) i = v := by
    intro i
    set Y := (ctOf C.complement ks).1 i
    rcases fd_cases (ctOf_fd C ks i) with ⟨y, hy⟩ | hreg
    · refine ⟨y.1.toNat, -tclass B0 y.1 y.2, fun m hm => ?_⟩
      set X := (ctOf C.complement ((srcRep n m).reverse ++ ks)).1 i
      have hiter := iter_ctOf_reroot C hskew hup m ks i
      rcases fd_cases (ctOf_fd C _ i) with ⟨x, hx⟩ | hxr
      · rw [hx, tauC_iter_cT, hy] at hiter
        have hxy := cT_injective hiter
        have hx1 : x.1 = y.1 - m := by have := congrArg Prod.fst hxy; simp at this; omega
        have hx2 : x.2 = y.2 := by have := congrArg Prod.snd hxy; simpa using this
        rw [C.lemmaD hskew hup, hx, cls_cT hskew hup, if_pos (by omega), mulVec_neg,
          coxPow_mulVec_tclass, hx1, hx2]
        congr 2; ring
      · exfalso
        have := (tauC_iter_regular C m hxr).1
        rw [hiter, hy] at this
        exact cT_ne_regular _ this
    · refine ⟨0, -D.cls Y, fun m _ => ?_⟩
      have hiter := iter_ctOf_reroot C hskew hup m ks i
      rcases fd_cases (ctOf_fd C _ i) with ⟨x, hx⟩ | hxr
      · exfalso
        rw [hx, tauC_iter_cT] at hiter
        exact cT_ne_regular _ (hiter ▸ hreg)
      · have h2 := (tauC_iter_regular C m hxr).2
        rw [hiter] at h2
        rw [C.lemmaD hskew hup, mulVec_neg, coxPow_natCast_eq hskew hup, ← h2]
  choose b v hbv using hcase
  refine ⟨Finset.univ.sup b, v, fun m hm i => hbv i m (le_trans (Finset.le_sup (Finset.mem_univ i)) hm)⟩

/-- The `C`-matrices at the re-rooted seeds satisfy `Φ^m C = const` for large `m`. -/
theorem stable_C (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : ∃ M : ℕ, ∀ m, M ≤ m →
      coxPow (companion_isUnitri B0) (m : ℤ) * (seedOf B0 ((srcRep n m).reverse ++ ks)).C =
        coxPow (companion_isUnitri B0) (M : ℤ) * (seedOf B0 ((srcRep n M).reverse ++ ks)).C := by
  obtain ⟨M, w, hw⟩ := stable_dvec C hskew hup ks
  refine ⟨M, fun m hm => ?_⟩
  set U := companion B0
  -- `V_m := Φ^m D_m` does not depend on `m ≥ M`
  have hV : ∀ m', M ≤ m' → coxPow (companion_isUnitri B0) (m' : ℤ) *
      dualBasis B0 ((srcRep n m').reverse ++ ks) = Matrix.of fun r i => w i r := by
    intro m' hm'
    ext r i
    have := congrFun (hw m' hm' i) r
    rw [Matrix.of_apply, ← this]
    simp [mulVec, dotProduct, mul_apply, dvec]
  have hkey : ∀ m', M ≤ m' → (Matrix.of fun r i => w i r)ᵀ * U *
      (coxPow (companion_isUnitri B0) (m' : ℤ) * (seedOf B0 ((srcRep n m').reverse ++ ks)).C) = 1 := by
    intro m' hm'
    rw [← hV m' hm', transpose_mul]
    have hpres := coxPow_preserves (companion_isUnitri B0) (m' : ℤ)
    calc (dualBasis B0 ((srcRep n m').reverse ++ ks))ᵀ * (coxPow (companion_isUnitri B0) m')ᵀ * U *
          (coxPow (companion_isUnitri B0) m' * (seedOf B0 ((srcRep n m').reverse ++ ks)).C)
        = (dualBasis B0 ((srcRep n m').reverse ++ ks))ᵀ *
          ((coxPow (companion_isUnitri B0) m')ᵀ * U * coxPow (companion_isUnitri B0) m') *
          (seedOf B0 ((srcRep n m').reverse ++ ks)).C := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hpres]; exact dualBasis_spec hskew hup _
  set A := (Matrix.of fun r i => w i r)ᵀ * U
  have h1 := hkey m hm
  have h2 := hkey M le_rfl
  have h2' := mul_eq_one_comm.1 h2
  calc coxPow (companion_isUnitri B0) (m : ℤ) * (seedOf B0 ((srcRep n m).reverse ++ ks)).C
      = (coxPow (companion_isUnitri B0) (M : ℤ) * (seedOf B0 ((srcRep n M).reverse ++ ks)).C * A) *
        (coxPow (companion_isUnitri B0) (m : ℤ) * (seedOf B0 ((srcRep n m).reverse ++ ks)).C) := by
        rw [h2', Matrix.one_mul]
    _ = coxPow (companion_isUnitri B0) (M : ℤ) * (seedOf B0 ((srcRep n M).reverse ++ ks)).C := by
        rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- **Lemma `tau-shift`** (writeup Section `sec:tauproof`), from the cluster category. -/
theorem tauShift_of_cluster (C : D.ClusterModel) (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) :
    ∃ (ks' : List (Fin n)) (π : Equiv.Perm (Fin n)),
      (seedOf B0 ks').B = relabel π (seedOf B0 ks).B ∧
      ∀ k : ℕ, ∃ ksk : List (Fin n),
        (seedOf B0 ksk).C = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ks').C ∧
        (seedOf B0 ksk).B = (seedOf B0 ks').B := by
  obtain ⟨M, hM⟩ := stable_C C hskew hup ks
  have hBre : ∀ m, (seedOf B0 ((srcRep n m).reverse ++ ks)).B = (seedOf B0 ks).B := by
    intro m
    rw [seedOf_B, seedOf_B, mutateSeq_append]
    congr 1
    have h := mutateSeq_reverse (srcRep n m) B0
    rwa [mutateSeq_srcRep hskew hup] at h
  refine ⟨(srcRep n M).reverse ++ ks, 1, by rw [hBre, relabel_one], fun k => ?_⟩
  refine ⟨(srcRep n (M + k)).reverse ++ ks, ?_, by rw [hBre, hBre]⟩
  have h := hM (M + k) (by omega)
  have hinv := (coxPow_inv (companion_isUnitri B0) ((M + k : ℕ) : ℤ)).1
  calc (seedOf B0 ((srcRep n (M + k)).reverse ++ ks)).C
      = coxPow (companion_isUnitri B0) (-((M + k : ℕ) : ℤ)) *
        (coxPow (companion_isUnitri B0) ((M + k : ℕ) : ℤ) *
          (seedOf B0 ((srcRep n (M + k)).reverse ++ ks)).C) := by
        rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
    _ = coxPow (companion_isUnitri B0) (-(k : ℤ)) * (seedOf B0 ((srcRep n M).reverse ++ ks)).C := by
        rw [h, ← Matrix.mul_assoc, coxPow_mul_coxPow]
        congr 2; push_cast; ring

end DerivedModel

end QuiverMutation
