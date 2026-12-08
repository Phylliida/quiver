import QuiverMutation.TangNP.Endpoint

/-!
# Row gcds identify the vertex classes (Tang §9)

Tang (hexagon:2611.00163), §9: "The row gcd is invariant under mutation as shown in Section 7. At both
endpoints the row greatest common divisors are `2` (controls), `a/2` (clones), `a` (`q`), `2M` (data
vertices), `G` (new cycle vertices) ... The five values are distinct. Thus the final permutation of any
successful word preserves these five vertex classes."

* `cls h M G`: the class value `2, h, 2h, 2M, G` (with `h = a/2`).
* `rowGcd_attach`: for a first-cube base `ε • MA h K ∅ ρ 0` with triangles of weight `G` attached at the
  data vertices, every row has gcd `cls z`, under divisibility hypotheses on the row data.
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {m : ℕ} {D : Type*} [DecidableEq D]

/-- The class value of a vertex: `2` (control), `h` (clone), `2h` (`q`), `2M` (data), `G` (triangle). -/
def cls (h M G : ℤ) : Old m D ⊕ Tri D → ℤ
  | Sum.inl (Sum.inl (Sum.inl _)) => 2
  | Sum.inl (Sum.inl (Sum.inr (some _))) => h
  | Sum.inl (Sum.inl (Sum.inr none)) => 2 * h
  | Sum.inl (Sum.inr _) => 2 * M
  | Sum.inr _ => G

lemma dvd_sign_iff {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (g x : ℤ) : g ∣ ε * x ↔ g ∣ x := by
  rcases hε with rfl | rfl <;> simp

lemma rowGcd_of {ι : Type*} {B : Matrix ι ι ℤ} {z : ι} {γ : ℤ} (h1 : ∀ y, γ ∣ B z y)
    (h2 : ∀ g, RowDvd B z g → g ∣ γ) : RowGcd B z γ :=
  fun g => ⟨h2 g, fun hg y => hg.trans (h1 y)⟩

section Base

variable (h : ℤ) (K : ℕ) (ρ : D → RD m) (δ : Matrix D D ℤ) (i k : Fin m) (j l : Fin 4) (r r' : D)

@[simp] lemma b_cc : MA h K ∅ ρ δ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inl k)) = 0 := rfl
@[simp] lemma b_cp : MA h K ∅ ρ δ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr (some j))) = -h := by
  simp [MA, PA, oe, sg]
@[simp] lemma b_cq : MA h K ∅ ρ δ (Sum.inl (Sum.inl i)) (Sum.inl (Sum.inr none)) = 2 * h := by
  simp [MA, PA, oe, sg]
@[simp] lemma b_pc : MA h K ∅ ρ δ (Sum.inl (Sum.inr (some j))) (Sum.inl (Sum.inl i)) = h := by
  simp [MA, PA, oe, sg]
@[simp] lemma b_qc : MA h K ∅ ρ δ (Sum.inl (Sum.inr none)) (Sum.inl (Sum.inl i)) = -(2 * h) := by
  simp [MA, PA, oe, sg]
@[simp] lemma b_pp : MA h K ∅ ρ δ (Sum.inl (Sum.inr (some j))) (Sum.inl (Sum.inr (some l))) = 0 :=
  rfl
@[simp] lemma b_qq : MA h K ∅ ρ δ (Sum.inl (Sum.inr none)) (Sum.inl (Sum.inr none)) = 0 := rfl
@[simp] lemma b_pq : MA h K ∅ ρ δ (Sum.inl (Sum.inr (some j))) (Sum.inl (Sum.inr none)) =
    -(2 * h ^ 2 * K) := by simp [MA, PA, ooA]
@[simp] lemma b_qp : MA h K ∅ ρ δ (Sum.inl (Sum.inr none)) (Sum.inl (Sum.inr (some j))) =
    2 * h ^ 2 * K := by simp [MA, PA, ooA]
@[simp] lemma b_rc : MA h K ∅ ρ δ (Sum.inr r) (Sum.inl (Sum.inl i)) = -(ρ r).U i := by
  simp [MA, rowA, sg]
@[simp] lemma b_rp : MA h K ∅ ρ δ (Sum.inr r) (Sum.inl (Sum.inr (some j))) = (ρ r).c := by
  simp [MA, rowA, zA, cS]
@[simp] lemma b_rq : MA h K ∅ ρ δ (Sum.inr r) (Sum.inl (Sum.inr none)) = (ρ r).d := by
  simp [MA, rowA, zA, QS]
@[simp] lemma b_cr : MA h K ∅ ρ δ (Sum.inl (Sum.inl i)) (Sum.inr r) = (ρ r).U i := by
  simp [MA, rowA, sg]
@[simp] lemma b_pr : MA h K ∅ ρ δ (Sum.inl (Sum.inr (some j))) (Sum.inr r) = -(ρ r).c := by
  simp [MA, rowA, zA, cS]
@[simp] lemma b_qr : MA h K ∅ ρ δ (Sum.inl (Sum.inr none)) (Sum.inr r) = -(ρ r).d := by
  simp [MA, rowA, zA, QS]
@[simp] lemma b_rr : MA h K ∅ ρ δ (Sum.inr r) (Sum.inr r') = δ r r' := rfl

end Base

/-- **The row gcds at a base** (Tang §9 table). -/
theorem rowGcd_attach [Fintype D] {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {h M G : ℤ} {K : ℕ} (ρ : D → RD m)
    (hhe : 2 ∣ h) (hM : M = 2 * h + 1) (hG : G = 2 * M ^ 2) (hm : 0 < m)
    (hU2 : ∀ r i, 2 * M ∣ (ρ r).U i) (hch : ∀ r, h ∣ (ρ r).c) (hdh : ∀ r, 2 * h ∣ (ρ r).d)
    (hc2 : ∀ r, 2 * M ∣ (ρ r).c) (hd2 : ∀ r, 2 * M ∣ (ρ r).d)
    (hctrl : ∀ i, ∃ r, (ρ r).U i = 2 * M ∨ (ρ r).U i = -(2 * M))
    (hdata : ∀ r g, g ∣ G → g ∣ (ρ r).c → g ∣ (ρ r).d → (∀ i, g ∣ (ρ r).U i) → g ∣ 2 * M)
    (z : Old m D ⊕ Tri D) :
    RowGcd (attach (ε • MA h K ∅ ρ 0) (fun _ => G)) z (cls h M G z) := by
  have hds := dvd_sign_iff hε
  have hMG : 2 * M ∣ G := ⟨M, by rw [hG]; ring⟩
  have h2M : (2 : ℤ) ∣ 2 * M := dvd_mul_right 2 M
  rcases z with ((i | _ | j) | r) | t
  · -- a control
    apply rowGcd_of
    · rintro (((k | _ | l) | r) | t) <;>
        simp only [cls, attach_old_old, attach_oa_tr, Matrix.smul_apply, smul_eq_mul, b_cc, b_cp,
          b_cq, b_cr, mul_zero, dvd_zero, hds, dvd_neg]
      · exact dvd_mul_right 2 h
      · exact hhe
      · exact h2M.trans (hU2 r i)
    · intro g hg
      have e1 := hg (Sum.inl (Sum.inl (Sum.inr (some 0))))
      obtain ⟨r, hr⟩ := hctrl i
      have e2 := hg (Sum.inl (Sum.inr r))
      simp only [attach_old_old, Matrix.smul_apply, smul_eq_mul, b_cp, b_cr, hds, dvd_neg] at e1 e2
      have e2' : g ∣ 2 * M := by rcases hr with hr | hr <;> rw [hr] at e2 <;> simpa using e2
      have : (2 : ℤ) = 2 * M - 4 * h := by rw [hM]; ring
      show g ∣ 2
      rw [this]
      exact dvd_sub e2' (e1.mul_left 4)
  · -- `q`
    apply rowGcd_of
    · rintro (((k | _ | l) | r) | t) <;>
        simp only [cls, attach_old_old, attach_oa_tr, Matrix.smul_apply, smul_eq_mul, b_qc, b_qq,
          b_qp, b_qr, mul_zero, dvd_zero, hds, dvd_neg, dvd_refl]
      · exact ⟨h * K, by ring⟩
      · exact hdh r
    · intro g hg
      have e1 := hg (Sum.inl (Sum.inl (Sum.inl ⟨0, hm⟩)))
      simp only [attach_old_old, Matrix.smul_apply, smul_eq_mul, b_qc, hds, dvd_neg] at e1
      exact e1
  · -- a clone
    apply rowGcd_of
    · rintro (((k | _ | l) | r) | t) <;>
        simp only [cls, attach_old_old, attach_oa_tr, Matrix.smul_apply, smul_eq_mul, b_pc, b_pq,
          b_pp, b_pr, mul_zero, dvd_zero, hds, dvd_neg, dvd_refl]
      · exact ⟨2 * h * K, by ring⟩
      · exact hch r
    · intro g hg
      have e1 := hg (Sum.inl (Sum.inl (Sum.inl ⟨0, hm⟩)))
      simp only [attach_old_old, Matrix.smul_apply, smul_eq_mul, b_pc, hds] at e1
      exact e1
  · -- a data vertex
    apply rowGcd_of
    · rintro (((k | _ | l) | r') | t)
      · simp only [cls, attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rc, hds, dvd_neg]
        exact hU2 r k
      · simp only [cls, attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rq, hds]
        exact hd2 r
      · simp only [cls, attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rp, hds]
        exact hc2 r
      · simp only [cls, attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rr, Matrix.zero_apply,
          mul_zero, dvd_zero]
      · simp only [cls, attach_of_tr, att]
        split_ifs
        · exact hMG
        · exact hMG.neg_right
        · exact dvd_zero _
    · intro g hg
      have eG := hg (Sum.inr (r, true, 0))
      have ec := hg (Sum.inl (Sum.inl (Sum.inr (some 0))))
      have ed := hg (Sum.inl (Sum.inl (Sum.inr none)))
      have eU : ∀ i, g ∣ (ρ r).U i := by
        intro i
        have := hg (Sum.inl (Sum.inl (Sum.inl i)))
        simp only [attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rc, hds, dvd_neg] at this
        exact this
      simp only [attach_of_tr, att, and_self, if_true] at eG
      simp only [attach_old_old, Matrix.smul_apply, smul_eq_mul, b_rp, b_rq, hds] at ec ed
      exact hdata r g eG ec ed eU
  · -- a triangle vertex
    apply rowGcd_of
    · rintro ((x | f) | t')
      · simp
      · simp only [cls, attach_tr_of, att]
        split_ifs
        · exact (dvd_refl G).neg_right
        · exact (dvd_refl G).neg_right.neg_right
        · exact dvd_zero _
      · simp only [cls, attach_tr_tr, triBlock]
        split_ifs
        · exact dvd_mul_right _ _
        · exact dvd_zero _
    · intro g hg
      have := hg (Sum.inr (t.1, t.2.1, t.2.2 + 1))
      simp only [attach_tr_tr, triBlock, and_self, if_true, cyc3, if_true, mul_one] at this
      exact this

end TangNP
