import QuiverMutation.Plane.Bit.Selector

/-! Positive definiteness is an observable test at the start of each game.
We pad the settled subsystem by isolated vertices to use the old Schur code. -/
namespace QuiverMutation.Plane.FreeGame
open Laurent UnitAlgo Matrix Costed
variable {n : ℕ} {H : Finset (Fin n)} {M A : Mat n} {d : Fin n}

def PD (A : Mat n) := ∀ v : Vec n, v ≠ 0 → 0 < bil A v v

lemma definite_pos {T : RatMat n} {P : Finset (Fin n)} (f : ℕ)
    (sy : ∀ i j, T i j = T j i) (pos : ∀ x, On P x → x ≠ 0 → 0 < form T x) :
    classify f T P = .regular none := by
  induction f generalizing T P with
  | zero => rfl
  | succ f ih =>
    have diag (i) (hi : i ∈ P) : 0 < T i i := by
      rw [← e_form T i]; exact pos _ (e_on hi) (by intro h;have := congrFun h i;simp [e_val] at this)
    rw [classify,if_neg (by rintro ⟨i,hi,b⟩; exact (diag i hi).not_ge b.le)]
    split
    · rename_i p found
      have h := List.find?_some found
      simp only [decide_eq_true_eq] at h
      apply ih (schur_sym sy p)
      intro x on nz
      obtain ⟨y,oy,eq,off⟩ := Laurent.lift sy h.1 h.2 on
      rw [←eq];apply pos y oy
      intro z;apply nz;funext i;by_cases g : i = p
      · subst i;exact on _ (Finset.notMem_erase _ _)
      · rw [←off i g,z]
    · rename_i none
      have emp : P = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
        have e := List.find?_eq_none.mp none i (List.mem_finRange _)
        exact e (decide_eq_true ⟨hi,diag i hi⟩)
      simp [emp]

lemma definite (sy : ∀ i j, A i j = A j i) : branch A = .regular none ↔ PD A := by
  constructor
  · intro h v nz
    have o := branch_spec sy;rw [h] at o
    apply lt_of_le_of_ne (positive_iff.mp o.1 v)
    intro z;apply nz
    have m := o.2.2 (ratV v) (by simp [On]) (by rw [form_rat,←z];simp) (by simp)
    funext j;simpa [ratV] using congrFun m j
  · intro h;apply definite_pos _ (by intro i j;simp [ratM,sy i j])
    intro x _ nz
    have ps : IsPSD A := by
      intro v;by_cases e : v = 0
      · simp [e,bil]
      · exact (h v e).le
    apply lt_of_le_of_ne (positive_iff.mpr ps x (by simp [On]))
    intro t;obtain ⟨l,v,hl,ev,eq⟩ := scaled_null t.symm
    by_cases z : v = 0
    · subst v;apply nz;funext i;have := congrFun ev i
      simp only [ratV,Pi.smul_apply,Pi.zero_apply,Int.cast_zero,smul_eq_mul] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hl.ne'
    · exact (h v z).ne eq.symm

def Ready (H : Finset (Fin n)) (d : Fin n) (M : Mat n) : Prop :=
  d ∉ H ∧ IsSkew M ∧ (∃ r, RankIn M H r) ∧ PD (cartan (restrictM M H))

lemma Ready.off (e : Ready H d M) : UGFinite.PosDefZ (cartanOff (restrictM M (insert d H)) d) := by
  refine posDefZ_cartanOff_of fun v ne vd => ?_
  rw [bil_eq_of_agree (A' := cartan (restrictM M H)) (fun i j hi hj => ?_) vd]
  · exact e.2.2.2 v ne
  · simp only [cartan,restrictM,Finset.mem_insert,hi,hj,false_or]

lemma ready_of_rank {v : Fin n} {B : Mat n} (hb : IsSkew B) (C : CompSys B) {ms : List (Fin n)}
    (hd : d ∉ H) (hv : v ∉ H) (r : Fin n → ℕ) (rk : RankIn (mutateSeq ms B) H r)
    (ra : RadAt (C.S ms) v) : Ready H d (mutateSeq ms B) :=
  ⟨hd,mutateSeq_isSkew _ hb,⟨r,rk⟩,cartan_restrict_pd (mutateSeq_isSkew _ hb) (C.adm ms) (C.sym ms)
    r rk (pd_of_radAt (C.psd ms) ra hv)⟩

/-- Input to one insertion. Erasing external vertices leaves isolated copies
of A₁. The legality guard is explicitly charged including the Schur pivots. -/
def pre (H : Finset (Fin n)) (d : Fin n) (M : Mat n) : Costed Bool := do
  tick (Bit.scans n 1)
  let R := restrictM M H
  let y ← UnitAlgo.checkC R
  if guardOK M && decide (d ∉ H) && decide (IsSkew M) && y then do
    let mode ← Bit.classC n (ratM (cartan R)) Finset.univ
    pure (decide (mode = .regular none))
  else pure false

lemma pre_iff : (pre H d M).val = true ↔ guardOK M = true ∧ Ready H d M := by
  have rk_iff : (UnitAlgo.checkC (restrictM M H)).val = true ↔ ∃ r, RankIn M H r := by
    constructor
    · intro h;rw [UnitAlgo.checkC_val,decide_eq_true_eq] at h
      exact ⟨rk (restrictM M H),fun i j a b c => h i j (by simpa [restrictM,a,b])⟩
    · rintro ⟨r,h⟩;apply checkC_of_rank (r:=r);intro i j _ _ e
      simp only [restrictM] at e;split at e
      · rename_i h';exact h i j h'.1 h'.2 e
      · exact (lt_irrefl _ e).elim
  simp only [pre,val_bind,Bool.and_eq_true,decide_eq_true_eq]
  split
  · rename_i x;obtain ⟨⟨⟨g,a⟩,b⟩,c⟩ := x
    rw [val_bind,Bit.class_val,val_pure,decide_eq_true_eq];exact (definite (cartan_symm (restrictM_skew b H))).trans
       ⟨fun y => ⟨g,a,b,rk_iff.mp c,y⟩,fun y => y.2.2.2.2⟩
  · rename_i x; exact iff_of_false (by simp) fun z => x ⟨⟨⟨z.1,z.2.1⟩,z.2.2.1⟩,rk_iff.mpr z.2.2.2.1⟩

def preBill (n : ℕ) := Bit.scans n 1 + (cCheck n + n*Bit.pivotBill n (2*(Bit.ratW n 1+1)))
lemma pre_cost (H : Finset (Fin n)) (d : Fin n) (M : Mat n) : (pre H d M).cost ≤ preBill n := by
  simp only [pre,cost_bind,cost_tick,UnitAlgo.cost_checkC,preBill];apply Nat.add_le_add_left;apply Nat.add_le_add_left
  split
  · rename_i h;simp only [Bool.and_eq_true] at h;have g := h.1.1.1
    rw [guardOK,decide_eq_true_eq] at g
    simp only [cost_bind,cost_pure,add_zero]
    apply Bit.class_cost (A := cartan (restrictM M H)) _ _ (Bit.initial _)
    intro i j;specialize g i j; unfold Bit.near cartan restrictM;split_ifs <;> norm_num;omega
  · exact Nat.zero_le _
end QuiverMutation.Plane.FreeGame
