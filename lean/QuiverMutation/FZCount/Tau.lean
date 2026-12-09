import QuiverMutation.FZCount.Star

/-!
# FZCOUNT, the star theorem for every `d`-vector (re-rooting by source rounds)

`Q` skew-symmetric, upper labelled, positive definite Cartan form.

* `seed_srcRep_of_perm`, `seed_revRep_of_perm`: seeds at `srcRound^k ++ p` (resp. `(srcRound^k)ʳ ++ p`)
  are functions of the seed at `p` (TS+/TS of `Comb/Reroot.lean` and `seed_eq_perm_of_dvec`).
* `eq_zero_of_coxeter_fixed`: `Φ` has no nonzero fixed vector (`UΦ = -Uᵀ`, positive definiteness).
* `exists_revRep_projClass`: for every realized `d = d_l(p)` some `τ_D^{-j} d` is an initial class `[P_i]`
  (the `τ_D^{-1}`-orbit is finite, and a period of nonpositive vectors would sum to a `Φ`-fixed vector).
* **`star_connect`**: two (seed, position) pairs with the same `d`-vector are joined, by mutations avoiding
  the position, to the same seed `seedOf Q (srcRep' k)` at the same position `i`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

section General

variable {n : ℕ} {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
include hQ hup

lemma cvec_nil (b : Fin n) : (seedOf Q []).cvec b = simple b := by
  funext r; simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply]

/-- `d_i` of the initial seed is `[P_i]`. -/
lemma dvec_nil (i : Fin n) : dvec Q [] i = projClass Q i := by
  symm; apply eq_dvec_of_bil hQ hup; intro b
  rw [cvec_nil hQ hup, bil, dotProduct_mulVec, ← mulVec_transpose, companion_transpose_mulVec_projClass]
  simp [simple, dotProduct, Pi.single_apply, eq_comm]

lemma seed_srcRep_of_perm {p p' : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (h : seedOf Q p = (seedOf Q p').perm π) (k : ℕ) :
    seedOf Q (srcRep' n k ++ p) = (seedOf Q (srcRep' n k ++ p')).perm π :=
  seed_eq_perm_of_dvec hQ hup fun a => by
    rw [dvec_srcRep_append hQ hup, dvec_srcRep_append hQ hup, dvec_of_seed_eq_perm hQ hup h]

lemma seed_revRep_of_perm {p p' : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (h : seedOf Q p = (seedOf Q p').perm π) (k : ℕ) :
    seedOf Q ((srcRep' n k).reverse ++ p) = (seedOf Q ((srcRep' n k).reverse ++ p')).perm π :=
  seed_eq_perm_of_dvec hQ hup fun a => by
    rw [dvec_revRep_append hQ hup, dvec_revRep_append hQ hup, dvec_of_seed_eq_perm hQ hup h]

lemma tauD_iter_tauInvD_iter (j : ℕ) (p : List (Fin n)) (a : Fin n) :
    (tauD Q)^[j] ((tauInvD Q)^[j] (dvec Q p a)) = dvec Q p a := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ← dvec_revRep_append hQ hup,
      tauD_tauInvD_dvec hQ hup, dvec_revRep_append hQ hup, ih]

variable (hpd : FiniteType.PosDef (cartan Q))
include hpd

/-- `Φ` has no nonzero fixed vector. -/
lemma eq_zero_of_coxeter_fixed {s : Vec n} (h : coxeter Q *ᵥ s = s) : s = 0 := by
  have hU := companion_mul_coxeter hQ hup
  have h0 : cartan Q *ᵥ s = 0 := by
    rw [cartan_eq_companion_add hQ hup, add_mulVec]
    have : companion Q *ᵥ s = -((companion Q)ᵀ *ᵥ s) := by
      conv_lhs => rw [← h]
      rw [mulVec_mulVec, hU, neg_mulVec]
    rw [this, neg_add_cancel]
  by_contra hne
  have := hpd s hne
  rw [bil, h0, dotProduct_zero] at this
  exact lt_irrefl 0 this

/-- The realized `d`-vectors form a finite set (they are real roots). -/
lemma realized_finite : {d : Vec n | ∃ p a, dvec Q p a = d}.Finite := by
  have hS := isCartanLike_cartan hQ
  refine (CKFin.finite_of_posDefOn Finset.univ (cartan Q) (fun i j => (hS.symm i j).symm)
    (fun z _ hz => hpd z hz) 2).subset ?_
  rintro d ⟨p, a, rfl⟩
  exact ⟨fun i hi => absurd (Finset.mem_univ i) hi, le_of_eq ((dvec_isRealRoot hQ hup p a).bil_self hS)⟩

/-- **Every realized `d`-vector is `τ_D^j [P_i]`**: some `τ_D^{-j} d` is an initial class. -/
theorem exists_revRep_projClass (p : List (Fin n)) (a : Fin n) :
    ∃ j i, (tauInvD Q)^[j] (dvec Q p a) = projClass Q i := by
  set d := dvec Q p a with hd
  set seq : ℕ → Vec n := fun j => (tauInvD Q)^[j] d with hseq
  have hseqd : ∀ j, seq j = dvec Q ((srcRep' n j).reverse ++ p) a := fun j =>
    (dvec_revRep_append hQ hup j p a).symm
  obtain ⟨j1, j2, hlt, heq⟩ := (realized_finite hQ hup hpd).exists_lt_map_eq_of_forall_mem (f := seq)
    fun j => show seq j ∈ {d : Vec n | ∃ p a, dvec Q p a = d} from ⟨_, a, (hseqd j).symm⟩
  set P := j2 - j1 with hP
  have hP1 : 1 ≤ P := by omega
  have hper : seq P = d := by
    have e1 : (tauD Q)^[j1] (seq j1) = d := tauD_iter_tauInvD_iter hQ hup j1 p a
    have e2 : seq j2 = (tauInvD Q)^[j1] (seq P) := by
      simp only [hseq]; rw [← Function.iterate_add_apply]; congr 1; omega
    rw [heq, e2, hseqd P, tauD_iter_tauInvD_iter hQ hup] at e1
    rw [hseqd P]; exact e1
  by_contra hno
  push Not at hno
  have hnot : ∀ j, ∀ i, seq j ≠ projClass Q i := fun j i h => hno j i h
  have hstep : ∀ j, seq (j + 1) = coxPow (companion_isUnitri Q) (-1) *ᵥ seq j := fun j => by
    simp only [hseq]; rw [Function.iterate_succ_apply', tauInvD_of_not (hnot j)]
  have hnp : ∀ j, Nonpos (seq j) := fun j => by
    rcases dvec_sign hQ hup ((srcRep' n j).reverse ++ p) a with h | ⟨i, hi⟩
    · rw [hseqd]; exact h
    · exact absurd (by rw [hseqd]; exact hi) (hnot j i)
  set s := ∑ j ∈ Finset.range P, seq j with hs
  have hfix : coxPow (companion_isUnitri Q) (-1) *ᵥ s = s := by
    rw [hs, Matrix.mulVec_sum]
    simp_rw [← hstep]
    have h1 := Finset.sum_range_succ' seq P
    have h2 := Finset.sum_range_succ seq P
    rw [h2, hper] at h1
    have h0 : seq 0 = d := rfl
    rw [h0] at h1
    exact (add_right_cancel h1).symm
  have hfix' : coxeter Q *ᵥ s = s := by
    conv_lhs => rw [← hfix]
    rw [mulVec_mulVec, coxeter_mul_coxPow_neg_one hQ hup, one_mulVec]
  have hs0 := eq_zero_of_coxeter_fixed hQ hup hpd hfix'
  have hd0 : d = 0 := by
    funext r
    have h := congrFun hs0 r
    rw [hs, Finset.sum_apply] at h
    have := (Finset.sum_eq_zero_iff_of_nonpos fun j _ => hnp j r).1 h 0 (by simp; omega)
    simpa [hseq] using this
  have := (dvec_isRealRoot hQ hup p a).bil_self (isCartanLike_cartan hQ)
  rw [← hd, hd0] at this; simp [bil] at this

end General

section Star

variable {m : ℕ} {Q : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q)
  (hpd : FiniteType.PosDef (cartan Q))
include hQ hup hpd

/-- A pair with `τ_D^{-j} d_l = [P_i]` is joined, avoiding `l`, to `(srcRep' j, i)`. -/
theorem star_to_srcRep (P : List (Fin (m + 1))) (l i : Fin (m + 1)) (j : ℕ)
    (hji : (tauInvD Q)^[j] (dvec Q P l) = projClass Q i) :
    ∃ w : List (Fin (m + 1)), (∀ x ∈ w, x ≠ l) ∧ ∃ π : Equiv.Perm (Fin (m + 1)),
      seedOf Q (P ++ w) = (seedOf Q (srcRep' (m + 1) j)).perm π ∧ π l = i := by
  have hd : dvec Q ((srcRep' (m + 1) j).reverse ++ P) l = projClass Q i := by
    rw [dvec_revRep_append hQ hup, hji]
  obtain ⟨w, hw, π, hπ, hπl⟩ := star_projClass hQ hup hpd _ l i hd
  refine ⟨w, hw, π, ?_, hπl⟩
  have h := seed_srcRep_of_perm hQ hup hπ j
  simp only [List.append_assoc, List.append_nil] at h
  rw [← List.append_assoc (srcRep' (m + 1) j), seedOf_append_reverse_append] at h
  exact h

/-- **The star theorem**: two pairs with the same `d`-vector are joined, by mutations avoiding the
respective positions, to a common seed at a common position. -/
theorem star_connect {P P' : List (Fin (m + 1))} {l l' : Fin (m + 1)}
    (h : dvec Q P l = dvec Q P' l') :
    ∃ (T : List (Fin (m + 1))) (i : Fin (m + 1)) (w w' : List (Fin (m + 1)))
      (π π' : Equiv.Perm (Fin (m + 1))), (∀ x ∈ w, x ≠ l) ∧ (∀ x ∈ w', x ≠ l') ∧
      seedOf Q (P ++ w) = (seedOf Q T).perm π ∧ seedOf Q (P' ++ w') = (seedOf Q T).perm π' ∧
      π l = i ∧ π' l' = i := by
  obtain ⟨j, i, hji⟩ := exists_revRep_projClass hQ hup hpd P l
  obtain ⟨w, hw, π, hπ, hπl⟩ := star_to_srcRep hQ hup hpd P l i j hji
  obtain ⟨w', hw', π', hπ', hπl'⟩ := star_to_srcRep hQ hup hpd P' l' i j (by rw [← h]; exact hji)
  exact ⟨_, i, w, w', π, π', hw, hw', hπ, hπ', hπl, hπl'⟩

end Star

end QuiverMutation.FZCount
