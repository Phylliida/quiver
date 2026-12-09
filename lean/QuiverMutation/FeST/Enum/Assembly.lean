import QuiverMutation.FeST.Enum.ExtExc
import QuiverMutation.FeST.MinNonDec

/-!
# Assembly of the certified enumerations (SURF4)

* `isExceptionalType_of_excT`: quivers mutation equivalent to one of our exceptional representatives are of
  exceptional type.
* `small_excT`: a connected mutation-finite non-decomposable quiver of order `3 ≤ k ≤ 7` is mutation
  equivalent to an exceptional representative ([FeST, Thm 5.11 / Cor 5.12], certified).
* `decomposable_of_card_le_two`: quivers on at most two vertices with entries in `[-2, 2]` are decomposable.
* **`exceptional_of_nondec_sub`** ([FeST, §6]): a connected mutation-finite quiver containing a connected
  non-decomposable full subquiver on `3 ≤ k ≤ 7` vertices is mutation equivalent to one of the eleven
  exceptional quivers.
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

theorem isExceptionalType_of_excT {n : ℕ} {S : Mat n} (h : ExcT excR S) : IsExceptionalType S := by
  obtain ⟨c, hc, he⟩ := h
  have key : ∀ (excs : List ℕ), (∀ c ∈ excs, ∃ Q : Mat n, (⟨n, Q⟩ : Σ m, Mat m) ∈ exceptional ∧
      MutEquiv (dec n c) Q) → c ∈ excs → IsExceptionalType S := by
    intro excs hok hcm
    obtain ⟨Q, hQ, hQe⟩ := hok c hcm
    exact isExceptionalType_of hQ (he.trans hQe)
  by_cases h6 : n = 6
  · subst h6; exact key exc6 exc6_ok (by simpa [excR] using hc)
  by_cases h7 : n = 7
  · subst h7; exact key exc7 exc7_ok (by simpa [excR] using hc)
  by_cases h8 : n = 8
  · subst h8; exact key exc8 exc8_ok (by simpa [excR] using hc)
  by_cases h9 : n = 9
  · subst h9; exact key exc9 exc9_ok (by simpa [excR] using hc)
  by_cases h10 : n = 10
  · subst h10; exact key exc10 exc10_ok (by simpa [excR] using hc)
  simp [excR, h6, h7, h8, h9, h10] at hc

lemma excT_of_classified {k : ℕ} (hk : 3 ≤ k) {decs : List (ℕ × List Tri)} {excs : List ℕ}
    (hcl : Classified k (decs.map Prod.fst ++ excs)) (hdec : decs.all (fun p => fibOK k p.1 p.2) = true)
    (hex : excs = excR k) {T : Mat k} (hT : IsSkew T) (hc : QConn T) (hf : MutFinite T)
    (hnd : ¬ Decomposable T) : ExcT excR T := by
  obtain ⟨c, hcm, he⟩ := hcl T hT hc (abs_le_two_of_mutFinite hT hc hk hf) hf
  rcases List.mem_append.1 hcm with h | h
  · exfalso
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact hnd (me_decomposable he (decomposable_of_fibOK (List.all_eq_true.1 hdec p hp)))
  · exact ⟨c, hex ▸ h, he⟩

/-- Connected mutation-finite non-decomposable quivers of order `3..7` are of type `ExcT`. -/
theorem small_excT {k : ℕ} (hk3 : 3 ≤ k) (hk7 : k ≤ 7) {T : Mat k} (hT : IsSkew T) (hc : QConn T)
    (hf : MutFinite T) (hnd : ¬ Decomposable T) : ExcT excR T := by
  interval_cases k
  · exact excT_of_classified (by norm_num) classified3 dec3_ok (by simp [exc3, excR]) hT hc hf hnd
  · exact excT_of_classified (by norm_num) classified4 dec4_ok (by simp [exc4, excR]) hT hc hf hnd
  · exact excT_of_classified (by norm_num) classified5 dec5_ok (by simp [exc5, excR]) hT hc hf hnd
  · exact excT_of_classified (by norm_num) classified6 dec6_ok (by simp [excR]) hT hc hf hnd
  · exact excT_of_classified (by norm_num) classified7 dec7_ok (by simp [excR]) hT hc hf hnd

/-! ### Small orders -/

/-- The zero quiver is decomposable (empty fibre system). -/
lemma decomposable_zero {V : Type} [DecidableEq V] [Fintype V] : Decomposable (0 : Matrix V V ℤ) := by
  let S : FibSys V := ⟨Empty, fun j => j.elim, fun j => j.elim, fun j => j.elim, fun j => j.elim,
    fun j => j.elim⟩
  have : S.mat = 0 := by funext v w; simp [FibSys.mat, S]
  rw [← this]; exact S.decomposable

theorem decomposable_of_card_le_two {V : Type} [DecidableEq V] [Fintype V] (S : Matrix V V ℤ)
    (hS : ∀ v w, S w v = -S v w) (h2 : ∀ v w, |S v w| ≤ 2) (hc : Fintype.card V ≤ 2) : Decomposable S := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k := ⟨_, rfl⟩
  let e : Fin k ≃ V := (Fintype.equivFinOfCardEq hk).symm
  set S' : Mat k := S.submatrix e e with hS'
  have back : S = S'.submatrix e.symm e.symm := by funext v w; simp [hS']
  suffices h : Decomposable S' by rw [back]; exact h.reindex_equiv e.symm
  have hS's : IsSkew S' := fun i j => hS _ _
  have hS'2 : ∀ i j, |S' i j| ≤ 2 := fun i j => h2 _ _
  have hk2 : k ≤ 2 := hk ▸ hc
  interval_cases k
  · have : S' = 0 := by funext i; exact i.elim0
    rw [this]; exact decomposable_zero
  · have : S' = 0 := by
      funext i j
      have hij : i = j := Subsingleton.elim i j
      subst hij; have := hS's i i; simp; omega
    rw [this]; exact decomposable_zero
  · have hb := abs_le.1 (hS'2 0 1)
    have cases : S' 0 1 = -2 ∨ S' 0 1 = -1 ∨ S' 0 1 = 0 ∨ S' 0 1 = 1 ∨ S' 0 1 = 2 := by omega
    have cert : ∀ c : ℕ, ∀ ts : List Tri, fibOK 2 c ts = true → S' 0 1 = dec 2 c 0 1 → Decomposable S' := by
      intro c ts h he
      have hsk : IsSkew (dec 2 c) := by
        have := fibOfCert_mat 2 c ts h
        intro i j; rw [← this]
        simp only [FibSys.mat]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun _ _ => ?_)
        ring
      rw [mat2_ext he hS's hsk]; exact decomposable_of_fibOK h
    rcases cases with h | h | h | h | h
    · exact cert 1282 [([1], [0], []), ([1], [0], [])] (by decide) (by rw [h]; decide)
    · exact cert 1226 [([1], [0], [])] (by decide) (by rw [h]; decide)
    · exact cert 1170 [] (by decide) (by rw [h]; decide)
    · exact cert 1114 [([0], [1], [])] (by decide) (by rw [h]; decide)
    · exact cert 1058 [([0], [1], []), ([0], [1], [])] (by decide) (by rw [h]; decide)

/-! ### The §6 consequence -/

lemma connOn_of_qconn_restr {n : ℕ} {S : Mat n} {U : Finset (Fin n)} (h : QConn (restr S U)) : ConnOn S U := by
  intro a ha b hb
  have := h ⟨a, ha⟩ ⟨b, hb⟩
  have key : ∀ y : U, Relation.ReflTransGen (fun x y : U => restr S U x y ≠ 0) ⟨a, ha⟩ y →
      Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ S x y ≠ 0) a y.1 := by
    intro y hy
    induction hy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z _ hyz ih => exact Relation.ReflTransGen.tail ih ⟨y.2, z.2, hyz⟩
  exact key ⟨b, hb⟩ this

/-- **[FeST, §6]**: a connected mutation-finite quiver containing a connected non-decomposable full subquiver
on `3..7` vertices is mutation equivalent to one of the eleven exceptional quivers. -/
theorem exceptional_of_nondec_sub {n : ℕ} (S : Mat n) (hS : IsSkew S) (hc : QConn S) (hf : MutFinite S)
    (U : Finset (Fin n)) (hU3 : 3 ≤ U.card) (hU7 : U.card ≤ 7) (hUc : QConn (restr S U))
    (hUd : ¬ Decomposable (restr S U)) : IsExceptionalType S := by
  set k := U.card with hk
  let e : Fin k ↪ Fin n := (U.orderEmbOfFin rfl).toEmbedding
  have he : ∀ i, (e i : Fin n) = (U.orderIsoOfFin rfl i : Fin n) := fun i =>
    (Finset.coe_orderIsoOfFin_apply U rfl i).symm
  have hrange : ∀ x, x ∈ U ↔ ∃ i, e i = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (U.orderIsoOfFin rfl).surjective ⟨x, hx⟩
      exact ⟨i, by rw [he, hi]⟩
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem U rfl i
  set T : Mat k := S.submatrix e e with hT
  have hTs : IsSkew T := fun i j => hS _ _
  have hTc : QConn T := qconn_of_connOn (connOn_of_qconn_restr hUc) e e.injective hrange
  have hTf : MutFinite T := hf.submatrix e
  have hTd : ¬ Decomposable T := by
    intro hd
    apply hUd
    have := hd.reindex_equiv (U.orderIsoOfFin rfl).symm.toEquiv
    convert this using 1
    funext x y
    simp only [hT, Matrix.submatrix_apply, restr]
    rw [he, he]
    simp
  have hex := small_excT hU3 hU7 hTs hTc hTf hTd
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by
    have := Finset.card_le_univ U; simpa using this
  exact isExceptionalType_of_excT (grow extendsExc_all S hS hc hf (n - k) k hk1 (by omega) U e hrange
    (connOn_of_qconn_restr hUc) hex)

end QuiverMutation.FeST.Enum
