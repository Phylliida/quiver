import QuiverMutation.Plane.Pencil

/-! Two supporting rays of the strict cut, with the left-hand convention
`tu < u`. At equality the projected q-coordinate must be negative. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ} {Q U : Mat n} {φ : Fin n → ℝ} {sd : SpectralData Q}
    {k : Fin n → ℤ} {w : Mat n} {u : ℝ}

structure Rays (p q : Fin n → ℝ) (u : ℝ) : Prop where
  pos : 0 < u
  nz : ∀ i, p i ≠ 0 ∧ q i ≠ 0
  side : ∀ i, p i ≤ u*q i
  strict : ∀ i, 0 < q i → p i < u*q i
  left : ∃ i, 0 < p i
  right : ∃ i, q i < 0

lemma strict_side (hq : Base Q) (sd : SpectralData Q) (hu : 0 < u)
    (base : Cut sd u (fun _ => False) k) (hw : SecFrame Q k w)
    {v : Vec n} (hv : v ∈ WPos Q w) (pos : 0 < ev (qF sd) v) :
    ev (pF sd) v < u * ev (qF sd) v := by
  rw [← sub_pos, ←ev_phiU]
  rw [slice_pset' hq.sk hq.up hq.co hq.wi (cut_section hq base) hw] at hv
  rcases hv with ⟨x,h,rfl⟩|⟨p,h1,h2⟩|⟨x,_,rfl⟩
  · rw [ev_phiU_tclass hq.sk hq.up]
    exact mul_pos pos (sub_pos.mpr (((base x).mp h).resolve_right fun z => z.2))
  · obtain ⟨a,b⟩ := perron_regular' hq.sk hq.up hq.co hq.wi sd p h1 h2
    rw [ev_phiU];exact sub_pos.mpr (a.trans (mul_pos hu b))
  · rw [ev_neg] at pos; linarith [qF_tclass_pos hq.sk hq.up sd x.1 x.2]

noncomputable def project (row : Fin n → ℝ) (w : Mat n) (τ : Equiv.Perm (Fin n)) (i : Fin n) :=
  ev row (w *ᵥ simple (τ i))

lemma wpos_pos {v : Vec n} (hv : v ∈ WPos Q w) {r : Fin n → ℝ} (p : 0 < ev r v)
    (τ : Equiv.Perm (Fin n)) : ∃ i, 0 < project r w τ i := by
  obtain ⟨x,hx,rfl⟩ := hv
  by_contra! neg
  rw [mulVec_eq_sum_simple,ev_sum_smul] at p
  apply (not_le.mpr p);apply Finset.sum_nonpos;intro i _
  have := neg (τ.symm i);rw [project,Equiv.apply_symm_apply] at this
  exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hx.2 i) this

lemma section_rays (hq : Base Q) (hu : 0 < u) (base : Cut sd u (fun _ => False) k)
    (hw : SecFrame Q k w) (τ : Equiv.Perm (Fin n)) :
    Rays (project (pF sd) w τ) (project (qF sd) w τ) u := by
  have hv (i) : w *ᵥ simple i ∈ WPos Q w :=
    ⟨simple _,⟨.simple _,fun j => by simp [simple,Pi.single_apply];split <;> norm_num⟩,rfl⟩
  let i : Fin n := ⟨0,pos_of_spectralData sd⟩
  refine ⟨hu,fun j => pq_ne_zero hq.sk hq.up hq.co hq.wi sd (hw.1.isRealRoot (.simple (τ j))),
    fun j => ?_,fun j h => strict_side hq sd hu base hw (hv _) h,?_,?_⟩
  · have := cut_pos hq hu base hw (hv (τ j));rw [ev_phiU,sub_nonneg] at this;exact this
  · apply wpos_pos (Q := Q) _ (pF_tclass_pos hq.sk hq.up sd (k i) i)
    exact (hw.tclass_mem hq.sk hq.up hq.co hq.wi (cut_section hq base) (k i,i)).mpr le_rfl
  · have mem : -tclass Q (k i+1) i ∈ WPos Q w := by
      rw [slice_pset' hq.sk hq.up hq.co hq.wi (cut_section hq base) hw]
      exact Or.inr (Or.inr ⟨(k i+1,i),by simp,rfl⟩)
    obtain ⟨j,hj⟩ := wpos_pos mem (r := -(qF sd)) (by
      rw [ev_neg_fun,ev_neg,neg_neg];exact qF_tclass_pos hq.sk hq.up sd _ _) τ
    rw [project,ev_neg_fun] at hj;exact ⟨j,neg_pos.mp hj⟩

/-- The first and last terms in the two oriented parallelograms. -/
def area (K : Matrix (Fin n) (Fin n) ℝ) (i j l : Fin n) :=
  K l i - K i l + (K j l - K l j)

theorem supporting {p q : Fin n → ℝ} (h : Rays p q u) {K : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 < c) (e : ∀ i j, K i j = -c * p i * q j) :
    ∃ i j, |p i| ≤ u * |q i| ∧ u * |q j| ≤ |p j| ∧ ∀ l, 0 < area K i j l := by
  obtain ⟨a,ha⟩ := h.left
  obtain ⟨b,hb⟩ := h.right
  have qa := pos_of_mul_pos_right (ha.trans_le (h.side a)) h.pos.le
  let r := fun k => p k / q k
  obtain ⟨i,hi,hi'⟩ := Finset.exists_max_image (Finset.univ.filter fun k => 0 < q k) r
    ⟨a,by simp [qa]⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_min_image (Finset.univ.filter fun k => q k < 0) r
    ⟨b,by simp [hb]⟩
  have qi := (Finset.mem_filter.mp hi).2
  have qj := (Finset.mem_filter.mp hj).2
  have pj : p j < 0 := (h.side j).trans_lt (mul_neg_of_pos_of_neg h.pos qj)
  have pi : 0 < p i := by
    have : 0 / (1:ℝ) < p i / q i := by rw [zero_div];exact (div_pos ha qa).trans_le (hi' a (by simp [qa]))
    rw [zero_div,lt_div_iff₀ qi,zero_mul] at this;exact this
  have ri : r i < u := (div_lt_iff₀ qi).mpr (h.strict i qi)
  have rj : u ≤ r j := (le_div_iff_of_neg qj).mpr (h.side j)
  refine ⟨i,j,by rw [abs_of_pos pi,abs_of_pos qi];exact h.side i,
    by rw [abs_of_neg pj,abs_of_neg qj,mul_neg,neg_le_neg_iff];exact h.side j,fun l => ?_⟩
  have eq (k) : r k * q k = p k := div_mul_cancel₀ _ (h.nz k).2
  have form : area K i j l = c*(q i*(r i*q l-p l) + (-q j)*(r j*q l-p l)) := by
    simp only [area,e];linear_combination c * q l * (eq j) - c * q l * (eq i)
  rw [form];apply mul_pos hc
  rcases lt_or_gt_of_ne (h.nz l).2 with ql|ql
  · have lo : p l < r i*q l := (h.side l).trans_lt (mul_lt_mul_of_neg_right ri ql)
    have up : p l ≤ r j*q l := (le_div_iff_of_neg ql).mp (hj' l (by simp [ql]))
    exact add_pos_of_pos_of_nonneg (mul_pos qi (sub_pos.mpr lo))
      (mul_nonneg (neg_pos.mpr qj).le (sub_nonneg.mpr up))
  · have lo : p l ≤ r i*q l := (div_le_iff₀ ql).mp (hi' l (by simp [ql]))
    have up : p l < r j*q l := (h.strict l ql).trans_le (mul_le_mul_of_nonneg_right rj ql.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg qi.le (sub_nonneg.mpr lo))
      (mul_pos (neg_pos.mpr qj) (sub_pos.mpr up))
end QuiverMutation.Plane
