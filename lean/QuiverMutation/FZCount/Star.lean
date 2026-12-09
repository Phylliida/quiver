import QuiverMutation.FZCount.Restrict

/-!
# FZCOUNT, the star theorem for an initial `d`-vector

`Q : Mat (m+1)` skew-symmetric, upper labelled, with positive definite Cartan form.

* `green_walk`: from any seed, green mutations at positions `≠ l` reach a seed where every `c_j`, `j ≠ l`,
  is nonpositive (termination: the green potential `greenPot`, `FiniteType/Potential.lean`).
* **`star_projClass`**: if `d_l(P) = [P_i]`, then mutations at positions `≠ l` lead from `seedOf Q P` to the
  initial seed `(Q; I)` (up to relabelling `π` with `π l = i`).

Proof (blueprint §2): at the end `N` of a green walk avoiding `l`, `c_l ≥ 0` (otherwise `d_l ≤ 0`), the Gram
order puts `l` first, so `c_l` is the left dual vector `e_l = -Φ d_l = -Φ [P_i] = [I_i]`, and every other
`c_j` vanishes at `i`. By `exists_res_seed` the restriction of `N` is a seed of `Q ∖ i`; undoing its path
gives a seed whose `c_j` (`j ≠ l`) are unit vectors, and `(c_l)_i = 1`, Speyer–Thomas (2), `(c_l, c_l) = 2`
and positive definiteness force `c_l = e_i`.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

section Walk

variable {n : ℕ} {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
include hQ hup hpd

/-- **Green walk avoiding `l`.** -/
theorem green_walk (l : Fin n) (P : List (Fin n)) :
    ∃ w : List (Fin n), (∀ x ∈ w, x ≠ l) ∧ ∀ j, j ≠ l → ¬ Nonneg ((seedOf Q (P ++ w)).cvec j) := by
  induction h : greenPot Q (seedOf Q P).C using Nat.strong_induction_on generalizing P with
  | _ N ih =>
    by_cases hex : ∃ j, j ≠ l ∧ Nonneg ((seedOf Q P).cvec j)
    · obtain ⟨j, hj, hg⟩ := hex
      have hlt := greenPot_lt hQ hup hpd P j fun r => hg r
      rw [h] at hlt
      obtain ⟨w, hw, hsink⟩ := ih _ hlt (P ++ [j]) rfl
      refine ⟨j :: w, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hj
        · exact hw x hx
      · simpa [List.append_assoc] using hsink
    · push Not at hex
      exact ⟨[], by simp, by simpa using hex⟩

end Walk

lemma foldl_mutate_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : List (Fin n)) (t : Seed n) :
    L.foldl (fun t k => t.mutate k) (t.perm σ) = ((L.map σ).foldl (fun t k => t.mutate k) t).perm σ := by
  induction L generalizing t with
  | nil => rfl
  | cons k L ih => simp only [List.foldl_cons, List.map_cons, Seed.mutate_perm, ih]

variable {m : ℕ} {Q : Mat (m + 1)} (hQ : IsSkew Q) (hup : UpperLabelled Q)
  (hpd : FiniteType.PosDef (cartan Q))
include hQ hup hpd

/-- At a seed with `d_l = [P_i]`, every `c_j` (`j ≠ l`) vanishes at `i` and `(c_l)_i = 1`. -/
lemma C_row_of_dvec (P : List (Fin (m + 1))) {l i : Fin (m + 1)} (hd : dvec Q P l = projClass Q i)
    (j : Fin (m + 1)) : (seedOf Q P).C i j = if l = j then 1 else 0 := by
  have h := leftDual_neg_coxeter hQ hup P l j
  rw [hd, coxeter_mulVec_projClass hQ hup, neg_neg, bil_companion_injClass] at h
  exact h

/-- **A seed of the star of `[P_i]` whose restriction to `Q ∖ i` is initial is initial.** -/
theorem seed_eq_init_of_res (P : List (Fin (m + 1))) (l i : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (hd : dvec Q P l = projClass Q i) (hres : resSeed i l (seedOf Q P) = (seedOf (Qdel Q i) []).perm σ) :
    ∃ π : Equiv.Perm (Fin (m + 1)), seedOf Q P = (seedOf Q []).perm π ∧ π l = i := by
  have hrow := C_row_of_dvec hQ hup hpd P hd
  have hcol : ∀ c : Fin m, (seedOf Q P).cvec (l.succAbove c) = simple (i.succAbove (σ c)) := by
    intro c; funext r
    rcases Fin.eq_self_or_eq_succAbove i r with rfl | ⟨r', rfl⟩
    · simp only [Seed.cvec]
      rw [hrow, if_neg (Fin.succAbove_ne l c).symm]
      simp [simple, Pi.single_apply, (Fin.succAbove_ne r (σ c)).symm]
    · have := congrArg (fun t : Seed m => t.C r' c) hres
      simp only [resSeed, Seed.perm_C, seedOf_nil] at this
      simp only [Seed.cvec, this, simple, Pi.single_apply, Fin.succAbove_right_inj, Matrix.one_apply]
  -- `c_l = e_i`
  obtain ⟨h1, h2, -⟩ := (speyerThomas' Q hQ hup (seedOf Q P).cvec).1 ⟨P, 1, fun a => rfl⟩
  have hS := isCartanLike_cartan hQ
  have hclP : (seedOf Q P).cvec l = simple i := by
    set c := (seedOf Q P).cvec l with hc
    have hci : c i = 1 := by simp only [hc, Seed.cvec]; rw [hrow, if_pos rfl]
    have hcpos : Nonneg c := by
      rcases ST.cvec_signCoherent' hQ hup P l with h | h
      · exact h
      · exfalso; have h' : c i ≤ 0 := h i; omega
    set a := c - simple i with ha
    have hai : a i = 0 := by simp [ha, hci, simple]
    have ha0 : Nonneg a := by
      intro k
      by_cases hk : k = i
      · rw [hk, hai]
      · simp [ha, simple, Pi.single_apply, hk]; exact hcpos k
    have hck : ∀ k, k ≠ i → bil (cartan Q) c (simple k) ≤ 0 := by
      intro k hk
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      have e := hcol (σ.symm k')
      rw [σ.apply_symm_apply] at e
      rw [← e]
      refine h2 _ _ (fun h => Fin.succAbove_ne l (σ.symm k') h.symm) (Or.inl ⟨hcpos, ?_⟩)
      rw [e]; intro r; simp [simple, Pi.single_apply]; split_ifs <;> omega
    have hca : bil (cartan Q) c a ≤ 0 := by
      have e : bil (cartan Q) c a = ∑ k, a k * bil (cartan Q) c (simple k) := by
        rw [bil_comm hS c a, bil, dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [bil_comm hS c (simple k), bil_simple_left]
      rw [e]
      refine Finset.sum_nonpos fun k _ => ?_
      by_cases hk : k = i
      · rw [hk, hai, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (ha0 k) (hck k hk)
    have hcc : bil (cartan Q) c c = 2 := (h1 l).bil_self hS
    have hcdef : c = simple i + a := by rw [ha]; abel
    have e1 : bil (cartan Q) c c =
        2 + 2 * bil (cartan Q) a (simple i) + bil (cartan Q) a a := by
      rw [hcdef, bil_add_left, bil_add_right, bil_add_right, bil_simple_simple hS,
        bil_comm hS (simple i) a]; ring
    have e2 : bil (cartan Q) c a = bil (cartan Q) a (simple i) + bil (cartan Q) a a := by
      rw [hcdef, bil_add_left, bil_comm hS (simple i) a]
    have ha00 : a = 0 := by
      by_contra hne; have := hpd a hne; omega
    rw [hcdef, ha00, add_zero]
  -- the relabelling `π`
  have hex : ∀ b, ∃ k, (seedOf Q P).cvec b = simple k := by
    intro b
    rcases Fin.eq_self_or_eq_succAbove l b with rfl | ⟨c, rfl⟩
    · exact ⟨i, hclP⟩
    · exact ⟨_, hcol c⟩
  choose f hf using hex
  have finj : Function.Injective f := by
    intro a b hab
    exact cvec_injective hQ hup P (by rw [hf, hf, hab])
  set π := Equiv.ofBijective f (Finite.injective_iff_bijective.1 finj) with hπ
  refine ⟨π, ?_, ?_⟩
  · apply seed_eq_perm_of_C hQ hup
    intro r j
    have := congrFun (hf j) r
    simp only [Seed.cvec] at this
    rw [this, seedOf_nil]
    simp [simple, Pi.single_apply, Matrix.one_apply, hπ]
  · have e := (hf l).symm.trans hclP
    have := congrFun e i
    simp only [simple, Pi.single_apply, if_pos rfl] at this
    show f l = i
    by_contra hne; rw [if_neg (Ne.symm hne)] at this; exact zero_ne_one this

/-- **The star theorem for `[P_i]`.** -/
theorem star_projClass (P : List (Fin (m + 1))) (l i : Fin (m + 1)) (hd : dvec Q P l = projClass Q i) :
    ∃ w : List (Fin (m + 1)), (∀ x ∈ w, x ≠ l) ∧ ∃ π : Equiv.Perm (Fin (m + 1)),
      seedOf Q (P ++ w) = (seedOf Q []).perm π ∧ π l = i := by
  obtain ⟨w1, hw1, hsink⟩ := green_walk hQ hup hpd l P
  set N := P ++ w1 with hN
  have hdN : dvec Q N l = projClass Q i := (dvec_append_avoid hQ hup P w1 hw1).trans hd
  have hneg : ∀ j, j ≠ l → Nonpos ((seedOf Q N).cvec j) := fun j hj =>
    (ST.cvec_signCoherent' hQ hup N j).resolve_left (hsink j hj)
  have hpos : Nonneg ((seedOf Q N).cvec l) := by
    rcases ST.cvec_signCoherent' hQ hup N l with h | h
    · exact h
    · exfalso
      have := dvec_nonpos_of_cvec_nonpos hQ hup N h i
      rw [hdN, projClass_self] at this; omega
  -- the Gram order puts `l` first
  obtain ⟨τ, hτ⟩ := exists_isGramOrder hQ hup N
  have hτ0 : τ 0 = l := by
    by_contra hne
    have hb : 0 < τ.symm l := by
      rw [Fin.pos_iff_ne_zero]; intro h; apply hne; rw [← h, τ.apply_symm_apply]
    exact hτ.posFirst 0 (τ.symm l) hb ⟨hneg _ hne, by rw [τ.apply_symm_apply]; exact hpos⟩
  have hG := IsGramOrder.cgram_isUnitri hQ hup N hτ
  have hX : cgram Q N τ * (cgram Q N τ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (by rw [det_eq_one_of_unitri hG]; exact isUnit_one)
  have he : -(coxeter Q *ᵥ dvec Q N l) = (seedOf Q N).cvec l := by
    ext r
    have := leftDual_perm_apply hQ hup N hG 0 r
    rw [hτ0] at this
    rw [this, Finset.sum_eq_single 0]
    · rw [unitri_inv_diag hG hX, mul_one, hτ0]
    · intro b _ hb; rw [unitri_inv_lower hG hX b 0 (Fin.pos_iff_ne_zero.2 hb), mul_zero]
    · simp
  have hcl : (seedOf Q N).cvec l = injClass Q i := by
    rw [← he, hdN, coxeter_mulVec_projClass hQ hup, neg_neg]
  have hsupp : ∀ j, j ≠ l → (seedOf Q N).C i j = 0 := fun j hj => by
    rw [C_row_of_dvec hQ hup hpd N hdN, if_neg (Ne.symm hj)]
  obtain ⟨ks, σ, hres⟩ := exists_res_seed hQ hup hpd N l i hcl hneg hsupp
  -- undo the path of `Q ∖ i`
  set q := ks.reverse.map σ.symm with hq
  set w2 := q.map l.succAbove with hw2
  have hw2l : ∀ x ∈ w2, x ≠ l := by
    intro x hx; rw [hw2, List.mem_map] at hx; obtain ⟨a, -, rfl⟩ := hx; exact Fin.succAbove_ne l a
  set N2 := N ++ w2 with hN2
  have hres2 : resSeed i l (seedOf Q N2) = (seedOf (Qdel Q i) []).perm σ := by
    rw [hN2, seedOf_append', hw2, resSeed_foldl, hres, foldl_mutate_perm, hq, List.map_map]
    have e : (σ ∘ σ.symm) = id := by funext a; simp
    rw [e, List.map_id, ← seedOf_append', ← seedOf_append_reverse_append (Qdel Q i) ks [],
      List.append_nil]
  have hdN2 : dvec Q N2 l = projClass Q i := (dvec_append_avoid hQ hup N w2 hw2l).trans hdN
  obtain ⟨π, hπ1, hπ2⟩ := seed_eq_init_of_res hQ hup hpd N2 l i σ hdN2 hres2
  refine ⟨w1 ++ w2, ?_, π, ?_, hπ2⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hw1 x h
    · exact hw2l x h
  · rw [← List.append_assoc]; exact hπ1

end QuiverMutation.FZCount
