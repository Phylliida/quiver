import QuiverMutation.Plane.Kernel
/-! Simultaneous wall choices. Split the level set of the projective clock
*arbitrarily*: no two of its points are related by an arrow. -/
namespace QuiverMutation.Plane
open Matrix ST
variable {n : ℕ} {Q U : Mat n} {φ : Fin n → ℝ} {sd : SpectralData Q}

structure Base (Q : Mat n) : Prop where
  sk : IsSkew Q
  up : UpperLabelled Q
  co : IsConnected Q
  wi : IsWild Q

def Cut (sd : SpectralData Q) (u : ℝ) (W : ℤ × Fin n → Prop) (k : Fin n → ℤ) :=
  ∀ z : ℤ × Fin n, z.1 ≤ k z.2 ↔ tu sd z < u ∨ tu sd z = u ∧ W z

def Row (Q : Mat n) (k : Fin n → ℤ) (v : Vec n) (i : Fin n) : ℤ :=
  bil (companion Q) (tclass Q (k i) i) v

variable {u : ℝ} {k l : Fin n → ℤ} {W : ℤ × Fin n → Prop} {w : Mat n}

lemma cut_section (hq : Base Q) (cut : Cut sd u W k) : IsSection Q k := by
  apply isSection_of_succClosed {z | tu sd z < u ∨ tu sd z = u ∧ W z} _ k (fun z => (cut z).symm)
  intro x y a hx
  have lt := tu_arrow hq.sk hq.up sd hq.co hq.wi a
  simp only [Set.mem_setOf_eq] at hx ⊢
  left; rcases hx with h|⟨h,-⟩ <;> linarith

lemma cut0 (hq : Base Q) (sd : SpectralData Q) (hu : 0 < u) :
    ∃ k, Cut sd u (fun _ => False) k := by
  obtain ⟨k,_,levels,_⟩ := exists_section_of_u hq.sk hq.up hq.co hq.wi sd hu
  exact ⟨k,fun z => by simp [←levels z]⟩

lemma wall_slot (hq : Base Q) (base : Cut sd u (fun _ => False) k) (z : ℤ × Fin n)
    (eq : tu sd z = u) : z.1 = k z.2 + 1 := by
  have h : ¬z.1 ≤ k z.2 := by rw [base];simp [eq]
  have hl : tu sd (z.1-1,z.2) < u := by
    have a := tu_succ hq.sk hq.up sd (z.1-1) z.2
    rw [sub_add_cancel,show (z.1,z.2) = z from rfl,eq] at a
    have p := tu_pos hq.sk hq.up sd (z.1-1,z.2)
    nlinarith [mul_pos (show 0 < sd.ρ^2 - 1 by nlinarith [sd.one_lt]) p]
  have e : z.1 - 1 ≤ k z.2 := (base _).mpr (Or.inl hl);omega

lemma cut_exists (hq : Base Q) (base : Cut sd u (fun _ => False) k) (W : ℤ × Fin n → Prop) :
    ∃ l, Cut sd u W l := by
  classical
  let l := fun i => if tu sd (k i+1,i) = u ∧ W (k i+1,i) then k i+1 else k i
  refine ⟨l, fun z => ?_⟩
  have h : z.1 ≤ k z.2 ↔ tu sd z < u := by simpa using base z
  constructor
  · intro a; by_cases e : z.1 ≤ k z.2
    · exact Or.inl (h.mp e)
    right; unfold l at a; split at a
    · rename_i c; have id : (k z.2 + 1,z.2) = z := Prod.ext (by omega) rfl; rw [id] at c;exact c
    · omega
  · rintro (lt|⟨eq,wi⟩)
    · have := h.mpr lt;unfold l;split <;> omega
    · have e := wall_slot hq base z eq
      have id : (k z.2 + 1,z.2) = z := Prod.ext e.symm rfl
      unfold l;rw [id,if_pos ⟨eq,wi⟩];exact e.le

lemma cut_alternative (hq : Base Q) (base : Cut sd u (fun _ => False) k) (cut : Cut sd u W l)
    (i : Fin n) : l i = k i ∨ (l i = k i + 1 ∧ tu sd (k i + 1,i) = u) := by
  have lt : tu sd (k i,i) < u := by simpa using (base (k i,i)).mp le_rfl
  have le : k i ≤ l i := (cut _).mpr (Or.inl lt)
  rcases (cut (l i,i)).mp le_rfl with h|⟨eq,_⟩
  · exact Or.inl (le_antisymm ((base _).mpr (Or.inl h)) le)
  · have e : l i = k i+1 := wall_slot hq base _ eq
    exact Or.inr ⟨e,by rwa [←e]⟩

lemma cut_pos (hq : Base Q) (hu : 0 < u) (cut : Cut sd u W l) (hw : SecFrame Q l w)
    {v : Vec n} (hv : v ∈ WPos Q w) : 0 ≤ ev (phiU sd u) v := by
  rw [slice_pset' hq.sk hq.up hq.co hq.wi (cut_section hq cut) hw] at hv
  rcases hv with ⟨x,h,rfl⟩|⟨p,h1,h2⟩|⟨x,h,rfl⟩
  · rw [ev_phiU_tclass hq.sk hq.up]
    exact mul_nonneg (qF_tclass_pos hq.sk hq.up sd _ _).le
      (sub_nonneg.mpr (by rcases (cut x).mp h with lt|⟨e,-⟩;exact lt.le;exact e.le))
  · obtain ⟨a,b⟩ := perron_regular' hq.sk hq.up hq.co hq.wi sd p h1 h2
    rw [ev_phiU];exact sub_nonneg.mpr (a.le.trans (mul_pos hu b).le)
  · rw [ev_neg,ev_phiU_tclass hq.sk hq.up]
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (qF_tclass_pos hq.sk hq.up sd _ _).le
      (sub_nonpos.mpr (le_of_not_gt (fun lt => h ((cut x).mpr (Or.inl lt))))))

def wants (A : Axis U φ Q sd) (Z : Vec n → Prop) (x : ℤ × Fin n) : Prop :=
  ∃ v, Z v ∧ A.L *ᵥ v = tclass Q x.1 x.2

lemma cut_orients (hq : Base Q) (A : Axis U φ Q sd) {Z : Vec n → Prop} (free : OppFree Z)
    (cut : Cut sd A.u (wants A Z) l) (hw : SecFrame Q l w)
    {v : Vec n} (hv : Z v) (zero : ev φ v = 0) (root : IsRealRoot (cartan Q) (A.L *ᵥ v)) :
    A.L *ᵥ v ∈ WPos Q w := by
  have h0 : ev (phiU sd A.u) (A.L *ᵥ v) = 0 :=
    (mul_eq_zero.mp ((A.row v).symm.trans zero)).resolve_left A.positive.ne'
  rcases wPos_or_neg hq.sk hw.1 root with h|h
  · exact h
  rw [slice_pset' hq.sk hq.up hq.co hq.wi (cut_section hq cut) hw] at h
  have hneg : ev (phiU sd A.u) (-(A.L *ᵥ v)) = 0 := by rw [ev_neg,h0,neg_zero]
  exfalso
  rcases h with ⟨x,hx,e⟩|⟨p,h1,h2⟩|⟨x,hx,e⟩
  · rw [e,ev_phiU_tclass hq.sk hq.up] at hneg
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp hneg).resolve_left (qF_tclass_pos hq.sk hq.up sd _ _).ne')
    obtain ⟨v',hv',e'⟩ := ((cut x).mp hx).resolve_left (by linarith) |>.2
    have d : v' = -v := by
      have h := congrArg (A.L⁻¹ *ᵥ ·) (e'.trans e.symm)
      simpa only [mulVec_mulVec,nonsing_inv_mul _ A.unit,one_mulVec,mulVec_neg] using h
    exact free v hv (d ▸ hv')
  · obtain ⟨a,b⟩ := perron_regular' hq.sk hq.up hq.co hq.wi sd p h1 h2
    rw [ev_phiU] at hneg; linarith [mul_pos A.hu b]
  · have e' := neg_injective e
    rw [e',ev_phiU_tclass hq.sk hq.up] at h0
    have eq := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (qF_tclass_pos hq.sk hq.up sd _ _).ne')
    exact hx ((cut x).mpr (Or.inr ⟨eq.symm,v,hv,e'⟩))

lemma wall_move (hq : Base Q) (base : Cut sd u (fun _ => False) k) (i : Fin n)
    (eq : tu sd (k i+1,i) = u) : IsMove Q k (Function.update k i (k i+1)) i := by
  refine ⟨cut_section hq base, ?_,Or.inl rfl⟩
  apply cut_section (sd := sd) (u := u) (W := fun z => z.2 = i) hq
  intro z
  have h : z.1 ≤ k z.2 ↔ tu sd z < u := by simpa using base z
  rcases z with ⟨a,j⟩;simp only at *
  by_cases e : j = i
  · subst j;rw [Function.update_self]
    constructor
    · intro ha;by_cases l : a ≤ k i
      · exact Or.inl (h.mp l)
      · right;rw [show a = k i+1 by omega];exact ⟨eq,rfl⟩
    · rintro (lt|⟨p,-⟩)
      · have := h.mpr lt;omega
      · exact (wall_slot hq base _ p).le
  · simp [e,h]

lemma row_compare (hq : Base Q) (base : Cut sd u (fun _ => False) k) (cut : Cut sd u W l)
    {D : ℤ} (hd : 0 ≤ D) (bound : ∀ i j, |Q i j| ≤ D) (v : Vec n) :
    ∑ i, |Row Q l v i| ≤ (1+n*D)* ∑ i, |Row Q k v i| := by
  let S := ∑ i, |Row Q k v i|
  have h (i) : |Row Q l v i| ≤ |Row Q k v i| + D*S := by
    rcases cut_alternative hq base cut i with e|⟨e,eq⟩
    · have r : Row Q l v i = Row Q k v i := by unfold Row;rw [e]
      rw [r]; exact le_add_of_nonneg_right (mul_nonneg hd (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    · have mesh := (wall_move hq base i eq).mesh hq.sk hq.up
      rw [Function.update_self,←e] at mesh
      unfold Row
      rw [mesh,bil_add_l,bil_neg_l,bil_sum_l]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]; apply add_le_add le_rfl
      unfold S;rw [Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum;intro j _
      rw [bil_smul_l,abs_mul,abs_abs];exact mul_le_mul_of_nonneg_right (bound i j) (abs_nonneg _)
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold S; exact le_of_eq (by ring)

end QuiverMutation.Plane
