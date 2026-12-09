import QuiverMutation.FeST.Enum.Frame

/-!
# Growing an exceptional subquiver (SURF4, FeST §6)

For a family `excR k` of representative codes, `ExcT excR T` says `T` is mutation equivalent to one of the
representatives of its order.  If every connected mutation-finite one-vertex extension of a representative
of order `k` is mutation equivalent to a representative of order `k + 1` (`ExtendsExc`), then a connected
mutation-finite quiver containing a connected full subquiver of type `ExcT` is itself of type `ExcT`
(`grow`): add one neighbouring vertex at a time ([FeST, Lemma 6.4] = `transport`).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-- Mutation equivalent to a representative. -/
def ExcT (excR : ℕ → List ℕ) {m : ℕ} (T : Mat m) : Prop := ∃ c ∈ excR m, MutEquiv T (dec m c)

/-- Certified extensions of the representatives of order `k`. -/
def ExtendsExc (excR : ℕ → List ℕ) (k : ℕ) : Prop :=
  ∀ c ∈ excR k, ∀ B : Mat (k + 1), IsSkew B → QConn B → (∀ i j : Fin k, B i.castSucc j.castSucc = dec k c i j) →
    MutFinite B → ∃ cT ∈ excR (k + 1), MutEquiv B (dec (k + 1) cT)

lemma ExcT.of_mutEquiv {excR : ℕ → List ℕ} {m : ℕ} {T T' : Mat m} (h : MutEquiv T T') (hT' : ExcT excR T') :
    ExcT excR T := by
  obtain ⟨c, hc, he⟩ := hT'
  exact ⟨c, hc, h.trans he⟩

/-- Extension of an embedding by a new last vertex. -/
def embSnoc {k n : ℕ} (e : Fin k ↪ Fin n) (w : Fin n) (hw : ∀ i, e i ≠ w) : Fin (k + 1) ↪ Fin n :=
  ⟨fun i => if h : i.1 < k then e ⟨i.1, h⟩ else w, by
    intro i j hij
    simp only at hij
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, dif_pos, dif_neg] at hij
    · exact Fin.ext (by have := e.injective hij; simpa using this)
    · exact absurd hij (hw _)
    · exact absurd hij.symm (hw _)
    · exact Fin.ext (by omega)⟩

lemma embSnoc_castSucc {k n : ℕ} (e : Fin k ↪ Fin n) (w : Fin n) (hw : ∀ i, e i ≠ w) (i : Fin k) :
    embSnoc e w hw i.castSucc = e i := by
  simp [embSnoc]

lemma embSnoc_last {k n : ℕ} (e : Fin k ↪ Fin n) (w : Fin n) (hw : ∀ i, e i ≠ w) :
    embSnoc e w hw (Fin.last k) = w := by
  simp [embSnoc]

/-- **Growth.** -/
theorem grow {excR : ℕ → List ℕ} (hext : ∀ k, ExtendsExc excR k) {n : ℕ} (S : Mat n) (hS : IsSkew S)
    (hc : QConn S) (hf : MutFinite S) :
    ∀ d k, 1 ≤ k → n = k + d → ∀ (U : Finset (Fin n)) (e : Fin k ↪ Fin n), (∀ x, x ∈ U ↔ ∃ i, e i = x) →
      ConnOn S U → ExcT excR (S.submatrix e e) → ExcT excR S := by
  intro d
  induction d with
  | zero =>
    intro k _ hk U e _ _ hT
    have hk' : k = n := by omega
    subst hk'
    have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2 ⟨e.injective, rfl⟩
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective e hbij
    have : S.submatrix e e = relabel π S := rfl
    rw [this] at hT
    exact ExcT.of_mutEquiv (mutEquiv_relabel S π) hT
  | succ d ih =>
    intro k hk1 hk U e hU hconn hT
    have hb : ∃ b, b ∉ U := by
      by_contra h
      push_neg at h
      have hsurj : Function.Surjective e := fun x => (hU x).1 (h x)
      have := Fintype.card_le_of_surjective e hsurj
      simp only [Fintype.card_fin] at this
      omega
    obtain ⟨b, hbU⟩ := hb
    have ha : e ⟨0, hk1⟩ ∈ U := (hU _).2 ⟨_, rfl⟩
    obtain ⟨u, w, hu, hwU, huw⟩ := exists_edge_out hc (· ∈ U) ha hbU
    have hw : ∀ i, e i ≠ w := fun i h => hwU ((hU w).2 ⟨i, h⟩)
    set e' := embSnoc e w hw with he'
    have hU' : ∀ x, x ∈ insert w U ↔ ∃ i, e' i = x := by
      intro x
      rw [Finset.mem_insert, hU]
      constructor
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨Fin.last k, embSnoc_last e _ hw⟩
        · exact ⟨i.castSucc, embSnoc_castSucc e w hw i⟩
      · rintro ⟨i, rfl⟩
        by_cases hi : i.1 < k
        · right; refine ⟨⟨i.1, hi⟩, ?_⟩
          exact (by simp [he', embSnoc, hi] : e' i = e ⟨i.1, hi⟩).symm
        · left
          have : i = Fin.last k := Fin.ext (by have := i.2; simp; omega)
          rw [this, embSnoc_last]
    have hconn' : ConnOn S (insert w U) := hconn.add hS hu huw
    set T' : Mat (k + 1) := S.submatrix e' e' with hT'
    have hinit : init T' = S.submatrix e e := by
      funext i j
      show S (e' i.castSucc) (e' j.castSucc) = S (e i) (e j)
      rw [he', embSnoc_castSucc, embSnoc_castSucc]
    obtain ⟨c, hcm, hce⟩ := hT
    rw [← hinit] at hce
    obtain ⟨T'', e2, hT''⟩ := transport hce
    have hTs : IsSkew T' := fun i j => hS _ _
    have hTc : QConn T' := qconn_of_connOn hconn' e' e'.injective hU'
    have hTf : MutFinite T' := hf.submatrix e'
    obtain ⟨cT, hcT, e3⟩ := hext k c hcm T'' (me_isSkew e2 hTs) (me_qconn e2 hTc)
      (fun i j => congrFun (congrFun hT'' i) j) (me_mutFinite e2 hTf)
    exact ih (k + 1) (by omega) (by omega) (insert w U) e' hU' hconn' ⟨cT, hcT, e2.trans e3⟩

end QuiverMutation.FeST.Enum
