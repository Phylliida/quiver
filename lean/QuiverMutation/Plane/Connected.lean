import QuiverMutation.Plane.Rank
import QuiverMutation.DyadicDecide.Complete
/-! A reverse real-root certificate over a connected matrix cannot split.
No assumption about heights or positivity of any of the roots is needed. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ}

lemma root_color {S : Mat n} (P : Fin n → Prop)
    (mono : ∀ i j, S i j ≠ 0 → (P i ↔ P j)) {x : Vec n} (r : IsRealRoot S x) :
    ∃ p : Prop, ∀ i, x i ≠ 0 → (P i ↔ p) := by
  induction r with
  | simple i =>
    refine ⟨P i,fun j h => ?_⟩
    by_cases e : j = i
    · rw [e]
    · simp [simple,e] at h
  | @reflect i v h ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p, fun j hj => ?_⟩
    by_cases he : v j = 0
    · rw [reflMat_mulVec,Pi.sub_apply,he,Pi.smul_apply] at hj
      by_cases e : j = i
      · subst j
        by_contra hn
        have hzero : bil S (simple i) v = 0 := by
          have hz : ∀ k, S i k * v k = 0 := by
            intro k; by_cases hk : v k = 0
            · rw [hk,mul_zero]
            · have : S i k = 0 := by by_contra q; exact hn ((mono _ _ q).trans (hp k hk))
              rw [this,zero_mul]
          simp [bil,mulVec,dotProduct,simple,Pi.single_apply,hz]
        simp [hzero] at hj
      · simp [simple,e] at hj
    · exact hp j he

lemma cert_connected {U V : Mat n} (hU : IsUnitri U) (c : Cert U V) (hu : IsConnected (Uᵀ-U)) :
    Dyadic.isConnectedB (V+Vᵀ) = true := by
  obtain ⟨ht,_,L,hg,hr⟩ := c
  let S := V+Vᵀ
  have sym : ∀ i j, S i j ≠ 0 → S j i ≠ 0 := by
    intro i j; simp [S,add_comm]
  apply (Dyadic.isConnectedB_iff sym).mpr
  intro i j
  let P := Relation.ReflTransGen (QuiverMutation.Adj S) i
  have mono : ∀ k l, S k l ≠ 0 → (P k ↔ P l) := fun k l h =>
    ⟨fun p => p.tail h,fun p => p.tail (sym k l h)⟩
  have rc (k : Fin n) : ∃ p : Prop, ∀ l, L l k ≠ 0 → (P l ↔ p) := by
    have rr := hr k
    rw [← col_eq_mulVec_simple] at rr
    exact root_color P mono rr
  choose color hc using rc
  have ve {k l} (h : V k l ≠ 0) : S k l ≠ 0 := by
    simp only [S,add_apply,transpose_apply]
    rcases lt_trichotomy k l with hl|rfl|hl
    · rw [ht.lower l k hl,add_zero]; exact h
    · rw [ht.diag]; norm_num
    · exact absurd (ht.lower k l hl) h
  have uc {k l} (h : U k l ≠ 0) : color k ↔ color l := by
    by_contra hn
    apply h;rw [←hg, Matrix.mul_apply]
    apply Finset.sum_eq_zero; intro a _
    rw [Matrix.mul_apply,Finset.sum_mul]
    apply Finset.sum_eq_zero; intro d _
    rw [transpose_apply]
    by_cases hd : L d k = 0
    · simp [hd]
    by_cases ha : L a l = 0
    · simp [ha]
    have he : V d a = 0 := by
      by_contra h'; exact hn ((hc k d hd).symm.trans ((mono d a (ve h')).trans (hc l a ha)))
    simp [he]
  have same (k l : Fin n) : color k ↔ color l := by
    induction hu k l with
    | refl => rfl
    | @tail a d _ h ih =>
      refine ih.trans ?_
      by_cases e : U a d = 0
      · exact (uc (show U d a ≠ 0 by simpa [QuiverMutation.Adj,e] using h)).symm
      · exact uc e
  have nz (l : Fin n) : ∃ k, L l k ≠ 0 := by
    by_contra! he
    have det := det_eq_zero_of_row_eq_zero l he
    have d : IsUnit L.det := by
      exact det_isUnit_of_gram ht hU hg
    exact d.ne_zero det
  obtain ⟨k,hk⟩ := nz i
  obtain ⟨l,hl⟩ := nz j
  exact (hc l j hl).mpr ((same k l).mp ((hc k i hk).mp .refl))

end QuiverMutation.Plane
