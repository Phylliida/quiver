import QuiverMutation.Plane.Free.Periods
/-! # The diagonal cofactor sandwich
Elimination with a fixed index type. The already eliminated rows and columns
are identity blocks. The next eliminated vertex has a surviving original edge. -/
namespace QuiverMutation.Plane.Free.Pivot
open Matrix Finset
variable {n : ℕ}
local notation "R" => Matrix (Fin n) (Fin n) ℝ

noncomputable def peel (M : R) (i : Fin n) : R := fun a b =>
  if a = i then (1 : R) i b else M a b - M a i / M i i * M i b

lemma row_det (i : Fin n) (f : Fin n → ℝ) : ((1 : R).updateRow i f).det = f i := by
  have e : (∑ k, f k • (1 : R) k) = f := by
    ext j;simp [Finset.sum_apply,one_apply]
  simpa only [e,det_one,smul_eq_mul,mul_one] using det_updateRow_sum (1 : R) i f

lemma peel_det (M : R) (i : Fin n) (nz : M i i ≠ 0) : M.det = M i i * (peel M i).det := by
  let f := fun j => if j = i then (0:ℝ) else -(M j i / M i i)
  let L := (1 : R) + of fun a b => if b = i then f a else 0
  let A := peel M i
  have hl : L.det = 1 := by
    let g := fun j => (1 : R) i j + f j
    have h : Lᵀ = (1 : R).updateRow i g := by
      ext a b; simp [L,g,updateRow_apply,one_apply,eq_comm];split_ifs <;> simp_all
    rw [←det_transpose,h,row_det];simp [g,f]
  have col (a) : A a i = if a = i then 1 else 0 := by
    simp only [A,peel,one_apply_eq,div_mul_cancel₀ _ nz];split <;>simp
  have eq : L * M = A * (1 : R).updateRow i (M i) := by
    ext a b
    have lm : (L*M) a b = M a b + f a * M i b := by
      simp [L,mul_apply,add_mul,Finset.sum_add_distrib,ite_mul,one_apply]
    have rt : ((1 : R).updateRow i (M i)) = 1 + of fun a b =>
        if a = i then M i b - (1:R) i b else 0 := by
      ext a b;simp [updateRow_apply];split <;> subst_vars <;> simp
    rw [lm,rt,Matrix.mul_add,mul_one,add_apply,Matrix.mul_apply]
    simp only [of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',mem_univ,if_true,col]
    by_cases e : a = i
    · subst a;simp [A,f,peel]
    · simp [e,A,peel,f];ring
  have d := congrArg det eq
  rw [det_mul,hl,one_mul,det_mul,row_det,mul_comm] at d
  exact d

structure Good (Q : Mat n) (r : ℝ) (y : Fin n → ℝ) (S : Finset (Fin n)) (M : R) : Prop where
  idle : ∀ a, a ∉ S → ∀ b, M a b = (1:R) a b
  nonpos : ∀ a b, a ≠ b → M a b ≤ 0
  diag : ∀ a, M a a ≤ 1+r
  eq : ∀ a ∈ S, ∑ b, M a b * y b = 0
  edge : ∀ a ∈ S, ∀ b ∈ S, Q a b ≠ 0 → r ≤ M a b * M b a

variable {Q : Mat n} {r : ℝ} {y : Fin n → ℝ} {S : Finset (Fin n)} {M : Matrix (Fin n) (Fin n) ℝ} {i j : Fin n}

lemma Good.term (g : Good Q r y S M) (hy : ∀ a, 0 < y a) (hi : i ∈ S) (ne : i ≠ j) :
    -(M i j) * y j ≤ M i i * y i := by
  have h := Finset.single_le_sum (f:=fun b => -(M i b * y b)) (s:=univ.erase i)
    (fun b hb => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (g.nonpos i b (Ne.symm (mem_erase.mp hb).1)) (hy b).le)) (mem_erase.mpr ⟨Ne.symm ne,mem_univ j⟩)
  rw [sum_neg_distrib,sum_erase_eq_sub (mem_univ _),g.eq i hi,zero_sub,neg_neg] at h
  rw [neg_mul];exact h

lemma Good.lower (g : Good Q r y S M) (hr : 1 < r) (hy : ∀ a, 0 < y a)
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) (edge : Q i j ≠ 0) : (1:ℝ)/2 ≤ M i i := by
  have l := g.term hy hi ne
  have u := g.term hy hj ne.symm
  have nn : 0 ≤ -(M i j) * y j := mul_nonneg (neg_nonneg.mpr (g.nonpos _ _ ne)) (hy j).le
  have prod := mul_le_mul l (u.trans (mul_le_mul_of_nonneg_right (g.diag j) (hy j).le))
    (mul_nonneg (neg_nonneg.mpr (g.nonpos _ _ ne.symm)) (hy i).le) (nn.trans l)
  have b : r ≤ M i i * (1+r) := by
    apply (mul_le_mul_iff_left₀ (mul_pos (hy i) (hy j))).mp
    exact (mul_le_mul_of_nonneg_right (g.edge i hi j hj edge) (mul_pos (hy i) (hy j)).le).trans (by linarith only [prod])
  apply (mul_le_mul_iff_left₀ (show 0 < 1+r by linarith)).mp;linarith

lemma Good.next (sk : IsSkew Q) (g : Good Q r y (insert i S) M) (hr : 1 < r) (outside : i ∉ S) (hp : 0 < M i i) :
    Good Q r y S (peel M i) := by
  have mono (a b) (ha : a ≠ i) (hb : b ≠ i) : peel M i a b ≤ M a b := by
    rw [peel,if_neg ha]; exact sub_le_self _ (mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (g.nonpos a i ha) hp.le) (g.nonpos _ _ hb.symm))
  have np (a b) (ne : a ≠ b) : peel M i a b ≤ 0 := by
    by_cases ha : a = i
    · subst a;simp [peel,ne]
    by_cases hb : b = i
    · subst b;simp [peel,ha,div_mul_cancel₀ _ hp.ne']
    exact (mono a b ha hb).trans (g.nonpos _ _ ne)
  refine ⟨?_,np,?_,?_,?_⟩
  · intro a ha b;by_cases eq : a = i
    · subst a;simp [peel]
    · simp [peel,eq,g.idle a (by simp [eq,ha])]
  · intro a;by_cases eq : a = i
    · subst a;simp [peel];linarith
    · exact (mono a a eq eq).trans (g.diag a)
  · intro a ha
    have ne : a ≠ i := ne_of_mem_of_not_mem ha outside
    simp only [peel,if_neg ne,sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,
      g.eq i (mem_insert_self ..),g.eq a (mem_insert_of_mem ha),mul_zero,sub_zero]
  · intro a ha b hb edge
    have na := ne_of_mem_of_not_mem ha outside
    have nb := ne_of_mem_of_not_mem hb outside
    have ne : a ≠ b := by
      intro h;subst b
      have := sk a a;omega
    apply (g.edge a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) edge).trans
    simpa only [neg_mul_neg] using mul_le_mul (neg_le_neg (mono a b na nb)) (neg_le_neg (mono b a nb na))
      (neg_nonneg.mpr (g.nonpos _ _ ne.symm)) (neg_nonneg.mpr (np _ _ ne))

def Estimate (Q : Mat n) (r : ℝ) (y : Fin n → ℝ) (z : Fin n) (S : Finset (Fin n)) : Prop :=
  z ∈ S ∧ ∀ M, Good Q r y S M →
    (1/2:ℝ)^(S.card-1) ≤ M.adjugate z z ∧ M.adjugate z z ≤ (1+r)^(S.card-1)

lemma Estimate.one (Q : Mat n) (r : ℝ) (y : Fin n → ℝ) (z : Fin n) : Estimate Q r y z {z} := by
  refine ⟨by simp,fun M g => ?_⟩
  have e : M.updateRow z (Pi.single z 1) = 1 := by
    ext a b;rw [updateRow_apply];split
    · subst a;simp [Pi.single_apply,one_apply,eq_comm]
    · rename_i ne;exact g.idle _ (by simpa using ne) _
  simp [adjugate_apply,e]

lemma Estimate.add (sk : IsSkew Q) (hr : 1 < r) (hy : ∀ a, 0 < y a)
    {z : Fin n} (old : Estimate Q r y z S) (out : i ∉ S) (inside : j ∈ S) (edge : Q i j ≠ 0) :
    Estimate Q r y z (insert i S) := by
  refine ⟨mem_insert_of_mem old.1,fun M g => ?_⟩
  have ne := ne_of_mem_of_not_mem old.1 out
  have low := g.lower hr hy (mem_insert_self ..) (mem_insert_of_mem inside) (Ne.symm (ne_of_mem_of_not_mem inside out)) edge
  have hp : 0 < M i i := by linarith
  obtain ⟨l,u⟩ := old.2 _ (Good.next sk g hr out hp)
  have eu : peel (M.updateRow z (Pi.single z 1)) i = (peel M i).updateRow z (Pi.single z 1) := by
    ext a b; simp only [peel,updateRow_apply,if_neg ne.symm]
    by_cases h : a = z
    · subst a;simp [ne]
    · simp [h]
  have d : M.adjugate z z = M i i * (peel M i).adjugate z z := by
    rw [adjugate_apply,peel_det _ i (by simpa only [updateRow_apply,if_neg ne.symm] using hp.ne'),
      updateRow_apply,if_neg ne.symm,eu,←adjugate_apply]
  have hn := card_pos.mpr (show S.Nonempty from ⟨z,old.1⟩)
  rw [card_insert_of_notMem out,show S.card+1-1 = S.card-1+1 by omega,pow_succ',pow_succ',d]
  exact ⟨mul_le_mul low l (by positivity) hp.le,
    mul_le_mul (g.diag i) u ((by positivity : (0:ℝ) ≤ (1/2:ℝ)^(S.card-1)).trans l) (by linarith)⟩

lemma cofactor (sk : IsSkew Q) (conn : QuiverMutation.IsConnected Q) (hr : 1 < r)
    (hy : ∀ a, 0 < y a) (g : Good Q r y univ M) (z : Fin n) :
    (1/2:ℝ)^(n-1) ≤ M.adjugate z z ∧ M.adjugate z z ≤ (1+r)^(n-1) := by
  classical
  let sets := univ.filter (Estimate Q r y z)
  obtain ⟨S,mem,big⟩ := exists_max_image sets Finset.card
    ⟨{z},mem_filter.mpr ⟨mem_univ _,Estimate.one ..⟩⟩
  have h := (mem_filter.mp mem).2
  have eq : S = univ := by
    apply eq_univ_of_forall;intro j
    induction conn z j with
    | refl => exact h.1
    | @tail j i _ edge ih =>
      by_contra out
      have hi := h.add sk hr hy out ih (by change Q j i ≠ 0 at edge;have := sk i j;omega)
      have b := big _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
      rw [card_insert_of_notMem out] at b;omega
  subst S;simpa only [card_univ,Fintype.card_fin] using h.2 M g
end QuiverMutation.Plane.Free.Pivot
