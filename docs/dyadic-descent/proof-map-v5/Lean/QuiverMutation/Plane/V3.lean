import QuiverMutation.DescentT
import QuiverMutation.Plane.Laurent.Order

/-! # Passing orders by a stable family of seeds

Translate the *starting columns*, not the acyclic orientation.  For each finite
mutation word the bottom blocks eventually have the form `Φ^m V` with `V`
independent of `m`, up to the simultaneous labelling of both blocks.  No argument
about changing initial seeds or about the behavior of exceptional sink steps is
needed.  This file is independent of the old sign-stability and existence proofs.
-/
namespace QuiverMutation.Plane.V3
open Matrix
variable {n : ℕ} {Q : Mat n}

/-- A top block and a template in the same persistent labels. -/
def Tail (Q B : Mat n) (v : Fin n → Vec n) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
    relabel π (seedOf Q ks).B = B ∧
    ∀ i, (seedOf Q ks).cvec (π i) = (coxeter Q ^ m) *ᵥ v i

variable (sk : IsSkew Q) (up : UpperLabelled Q) (co : QuiverMutation.IsConnected Q)
  (wi : IsWild Q) (sd : SpectralData Q)

/- Along an arrow, nonpositivity of the expanding row propagates forward. -/
include sk up in
theorem forward {i j : Fin n} (edge : 0 < Q i j) (hi : ellP sd i ≤ 0) :
    ellP sd j ≤ 0 := by
  have hpos : 0 < sd.ρ := lt_trans zero_lt_one sd.one_lt
  have hi' := pF_simple sk up sd i
  have hj' := pF_simple sk up sd j
  simp only [pF,Pi.neg_apply] at hi' hj'
  have hmult : (1 : ℝ) ≤ ppR (Q i j) := by
    unfold ppR
    exact_mod_cast (show 1 ≤ max (Q i j) 0 by omega)
  have inn : sd.ym i ≤ ∑ z, ppR (Q z j) * sd.ym z := by
    apply (le_mul_of_one_le_left (sd.ym_pos i).le hmult).trans
    exact Finset.single_le_sum (f := fun z => ppR (Q z j) * sd.ym z)
      (fun z _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos z).le) (Finset.mem_univ i)
  have out : sd.ym j ≤ ∑ z, ppR (Q i z) * sd.ym z := by
    apply (le_mul_of_one_le_left (sd.ym_pos j).le hmult).trans
    exact Finset.single_le_sum (f := fun z => ppR (Q i z) * sd.ym z)
      (fun z _ => mul_nonneg (ppR_nonneg _) (sd.ym_pos z).le) (Finset.mem_univ j)
  have ee := ((eigEq_iff_coxeter sk up _ _).2 sd.ym_eig) i
  have step : sd.ym j ≤ sd.ym i := by
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hpos)
    linarith [mul_le_mul_of_nonneg_left out (inv_pos.mpr hpos).le]
  linarith

include sk up in
theorem initial_signs :
    StOk (companion Q) (fun i => if 0 < ev (ellP sd) (simple i) then 1 else -1) := by
  intro i j ij
  simp only [ev_simple, companion, if_neg ij.ne, if_pos ij]
  have edge := up i j ij
  refine ⟨fun _ => by omega, fun hi hj => ?_⟩
  by_cases pos : 0 < Q i j
  · have a : ellP sd i ≤ 0 := le_of_not_gt (fun e => by simp [e] at hi)
    have b := not_lt.mpr (forward sk up sd pos a)
    simp [b] at hj
  · omega

/- Reordering c-vectors reorders the top block too; the input axes are not permuted. -/
include sk up in
lemma top_of_power (m : ℕ) (ks : List (Fin n)) (π : Equiv.Perm (Fin n))
    (h : ∀ i, (seedOf Q ks).cvec (π i) = (coxeter Q ^ m) *ᵥ simple i) :
    relabel π (seedOf Q ks).B = Q := by
  have hpr : (coxeter Q ^ m)ᵀ * Q * coxeter Q ^ m = Q := by
    have he : (coxeter Q ^ m)ᵀ * companion Q * coxeter Q ^ m = companion Q := by
      rw [← coxPow_natCast_eq' sk up]; exact coxPow_preserves _ _
    have ht := congrArg Matrix.transpose he
    simp only [transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at ht
    nth_rw 2 [skew_eq_companion sk]
    rw [mul_sub,sub_mul,ht,he,← skew_eq_companion sk]
  have eq : colMat (fun i => (seedOf Q ks).cvec (π i)) = coxeter Q ^ m := by
    ext a i
    change (seedOf Q ks).cvec (π i) a = _
    rw [h, ← col_eq_mulVec_simple]
  ext i j
  change (seedOf Q ks).B (π i) (π j) = _
  rw [exchange_eq_cT_mul_mul_c Q sk up]
  have t := congrArg (fun M : Mat n => M i j) hpr
  change ((coxeter Q ^ m)ᵀ * Q * coxeter Q ^ m) i j = _ at t
  rw [← eq] at t
  simpa only [Matrix.mul_apply, transpose_apply,colMat,of_apply,Seed.cvec] using t

open Filter

/- A positive chamber for one generic parameter suffices. Positive roots on
which its sign disagrees with the original simple basis have bounded height,
because there are only finitely many. No spectral dominance is used. -/
include sk up co wi in
theorem wall_tail (w : Fin n → Vec n) (nz : ∀ i, ev (ellP sd) (w i) ≠ 0) :
    ∃ K : ℕ, ∀ m : ℕ, K ≤ m → ∀ i,
      IsRealRoot (cartan Q) (coxeter Q ^ m *ᵥ w i) →
      (Nonneg (coxeter Q ^ m *ᵥ w i) ↔ 0 < ev (ellP sd) (w i)) := by
  obtain ⟨u,hu,_,generic⟩ := exists_generic_between sk up sd one_pos one_lt_two
  have hu' : 0 < u := by linarith
  let f := phiU sd u
  have finite := invSet_phiU_finite' sk up co wi sd hu' generic
  obtain ⟨H,hH⟩ := (finite.image (fun x => -ev f x)).bddAbove
  have low {x} (real : IsRealRoot (cartan Q) x) (pos : Nonneg x) : -|H| ≤ ev f x := by
    by_cases h : ev f x < 0
    · have hx : x ∈ InvSet Q f := ⟨⟨real,pos⟩,h⟩
      have he : -ev f x ≤ H := hH (Set.mem_image_of_mem (fun y => -ev f y) hx)
      linarith [le_abs_self H]
    · linarith [abs_nonneg H]
  have hr := sd.one_lt
  have hp : 0 < sd.ρ := by linarith
  apply eventually_atTop.mp
  apply eventually_all.mpr
  intro i
  let a := ev (ellP sd) (w i)
  let b := u * ev (qF sd) (w i)
  have ha : 0 < |a| := abs_pos.mpr (nz i)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt ((|H| + |b|) / |a|) hr
  apply eventually_atTop.mpr
  refine ⟨K,fun m hm real => ?_⟩
  have big := (div_lt_iff₀ ha).mp (lt_of_lt_of_le hK (pow_le_pow_right₀ hr.le hm))
  let x := coxeter Q ^ m *ᵥ w i
  have val : ev f x = sd.ρ ^ m * a + sd.ρ⁻¹ ^ m * b := by
    dsimp only [f,x,a,b]
    rw [ev_phiU,← coxPow_natCast_eq' sk up m,ev_qF_coxPow sk up,ev_pF_coxPow sk up,
      _root_.zpow_neg,zpow_natCast,inv_pow]
    simp only [pF, ev_neg_fun]
    ring
  have small : |sd.ρ⁻¹ ^ m * b| ≤ |b| := by
    rw [abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hp) m)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (inv_pos.mpr hp).le
      (inv_lt_one_of_one_lt₀ hr).le)
  change Nonneg x ↔ 0 < a
  rcases lt_or_gt_of_ne (show a ≠ 0 from nz i) with neg|pos
  · rw [abs_of_neg neg] at big
    exact iff_of_false (fun h => by linarith [low real h,(abs_le.mp small).1,(abs_le.mp small).2])
      (not_lt.mpr neg.le)
  · rw [abs_of_pos pos] at big
    refine iff_of_true ?_ pos
    rcases realRoot_nonneg_or_nonpos Q sk real with h|h
    · exact h
    · have nn : Nonneg (-x) := by intro j; change 0 ≤ -(x j);exact neg_nonneg.mpr (h j)
      have he := low (real.neg (isCartanLike_cartan sk)) nn
      rw [ev_neg] at he
      linarith [(abs_le.mp small).1]

include sk up co wi sd in
theorem initial : Tail Q Q simple := by
  have hn : ∀ i : Fin n, ev (ellP sd) (simple i) ≠ 0 := fun i =>
    by
      have e := (pq_ne_zero sk up co wi sd (IsRealRoot.simple i)).1
      simpa only [pF, ev_neg_fun, neg_ne_zero] using e
  obtain ⟨M, hM⟩ := wall_tail sk up co wi sd simple hn
  refine ⟨M, fun m hm => ?_⟩
  have hu := companion_isUnitri Q
  have hr : ∀ i, IsRealRoot (cartan Q) ((1 : Mat n) *ᵥ simple i) := by
    intro i; rw [one_mulVec]; exact .simple i
  have hw := frame_pow sk up hu (L := 1) (by simp) hr m (g := 1) (Or.inl rfl)
  simp only [one_mulVec, one_smul] at hw
  have ho : StOk (companion Q) (fun i => if Nonneg (coxeter Q ^ m *ᵥ simple i) then 1 else -1) := by
    simp only [show ∀ i, Nonneg (coxeter Q ^ m *ᵥ simple i) ↔ 0 < ev (ellP sd) (simple i) from fun i => hM m hm i (hw.1 i)]; exact initial_signs sk up sd
  obtain ⟨ks,π,h⟩ := seed_of_frame sk up hu _ hw.1 hw.2.1 hw.2.2 ho
  exact ⟨ks, π, top_of_power sk up m ks π h, h⟩


variable {B : Mat n} {v : Fin n → Vec n}

/- One witness implies nonvanishing for the fixed template. We do not assume
   the template columns are roots, nor need a new root-certificate procedure. -/
include sk up co wi sd in
theorem nonzero (tail : Tail Q B v) (i : Fin n) : ev (ellP sd) (v i) ≠ 0 := by
  obtain ⟨m,H⟩ := tail
  obtain ⟨ks,π,_,hw⟩ := H m le_rfl
  have r := ((speyerThomas Q sk up (seedOf Q ks).cvec).1 ⟨ks,1,fun _ => rfl⟩).1 (π i)
  rw [hw] at r
  have nz : ev (ellP sd) (coxeter Q ^ m *ᵥ v i) ≠ 0 := by
    simpa only [pF,ev_neg_fun,neg_ne_zero] using (pq_ne_zero sk up co wi sd r).1
  rw [ev_ellP_coxeter_pow sk up sd m] at nz
  exact right_ne_zero_of_mul nz

open scoped Classical in
noncomputable def update (k : Fin n) (B : Mat n) (v : Fin n → Vec n) (j : Fin n) : Vec n :=
  if j = k then -v k
  else v j + QuiverMutation.pos (if 0 < ev (ellP sd) (v k) then B k j else -B k j) • v k

/- A single, m-independent update at the corresponding persistent label. -/
include sk up co wi in
theorem step (tail : Tail Q B v) (k : Fin n) :
    Tail Q (mutate k B) (update sd k B v) := by
  obtain ⟨K,hK⟩ := wall_tail sk up co wi sd v (nonzero sk up co wi sd tail)
  obtain ⟨M,hM⟩ := tail
  refine ⟨max K M, fun m hm => ?_⟩
  obtain ⟨ks,π,top,hv⟩ := hM m (le_of_max_le_right hm)
  refine ⟨ks ++ [π k],π,?_,fun j => ?_⟩
  · rw [seedOf_append_singleton]
    change relabel π (mutate (π k) (seedOf Q ks).B) = _
    rw [relabel_mutate, top]
  · rw [seedOf_append_singleton]
    by_cases h : j = k
    · subst j; rw [cvec_mutate_self,hv,update,if_pos rfl,mulVec_neg]
    have hsign : Nonneg ((seedOf Q ks).cvec (π k)) ↔ 0 < ev (ellP sd) (v k) := by
      have r := ((speyerThomas Q sk up (seedOf Q ks).cvec).1 ⟨ks,1,fun _ => rfl⟩).1 (π k)
      rw [hv] at r ⊢; exact hK m (le_of_max_le_left hm) k r
    have be : (seedOf Q ks).B (π k) (π j) = B k j := congrArg (fun A : Mat n => A k j) top
    have cm := cvec_mutate_ne (t := seedOf Q ks) (π.injective.ne h)
    rw [update,if_neg h,mulVec_add,mulVec_smul]
    by_cases p : 0 < ev (ellP sd) (v k)
    · rw [cm.1 (hsign.mpr p),hv,hv,be,if_pos p]
    · have np := (cvec_signCoherent sk up ks (π k)).resolve_left (mt hsign.mp p)
      rw [cm.2 np,hv,hv,be,if_neg p]

include sk up co wi sd in
theorem all_paths (ks : List (Fin n)) : ∃ v, Tail Q (mutateSeq ks Q) v := by
  induction ks using List.reverseRecOn with
  | nil => exact ⟨simple, initial sk up co wi sd⟩
  | append_singleton ks k ih =>
    obtain ⟨v,hv⟩ := ih
    rw [mutateSeq_append]
    exact ⟨_, step sk up co wi sd hv k⟩

open Laurent

/- For all sufficiently large m, *any* realization has the desired signs. -/
include sk up co wi sd in
theorem aligned (tail : Tail Q B v) :
    ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), relabel π (seedOf Q ks).B = B ∧
      ∀ j, Nonneg ((seedOf Q ks).cvec j) ↔ 0 < ev (ellP sd) ((seedOf Q ks).cvec j) := by
  obtain ⟨K,hK⟩ := wall_tail sk up co wi sd v (nonzero sk up co wi sd tail)
  obtain ⟨M,hM⟩ := tail
  let m := max M K
  obtain ⟨ks,π,top,hv⟩ := hM m (le_max_left _ _)
  refine ⟨ks,π,top,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := π.surjective j
  have hr : 0 < sd.ρ := lt_trans zero_lt_one sd.one_lt
  have r := ((speyerThomas Q sk up (seedOf Q ks).cvec).1 ⟨ks,1,fun _ => rfl⟩).1 (π i)
  rw [hv] at r
  rw [hv,hK m (le_max_right _ _) i r,ev_ellP_coxeter_pow sk up]
  exact (mul_pos_iff_of_pos_left (pow_pos hr m)).symm

/- Same input as Laurent.order_complete, before choosing any column. -/
include sk up co wi sd in
theorem passing {ks : List (Fin n)} {σ : Equiv.Perm (Fin n)}
    (hpath : mutateSeq ks Q = relabel σ B) :
    ∃ o L, Passing B Q sd o L ∧ ∀ a, ev (ellP sd) (L *ᵥ simple a) ≠ 0 := by
  obtain ⟨v,hv⟩ := all_paths sk up co wi sd ks
  obtain ⟨ls,π,top,align⟩ := aligned sk up co wi sd hv
  let τ := π.symm.trans σ
  have target : (seedOf Q ls).B = relabel τ B := by
    rw [← relabel_symm π (seedOf Q ls).B, top, hpath]; rfl
  obtain ⟨p,gram,sgn,gen,_,real⟩ := seedOrder sk up ls
  let w := fun i => (seedOf Q ls).cvec (p i)
  let L := colMat w
  have hw : ∀ i, L *ᵥ simple i = (seedOf Q ls).cvec (p i) := fun i => colMat_mulVec_simple w i
  have cu : companionAt (seedOf Q ls).B p = companionAt B (p.trans τ) := by rw [target];rfl
  have compat := thmP sk up ls gram
  rw [target] at compat
  have tr : IsTransport Q (companionAt B (p.trans τ)) L := by
    refine ⟨?_,fun i => ?_,fun k => ?_⟩
    · ext i j; rw [← cu]; exact (transpose_colMat_mul_mul_apply _ w i j).trans (gram i j)
    · rw [hw];exact real i
    · obtain ⟨l,hl⟩ := gen k
      rw [hl,show (fun i => L *ᵥ simple i) = w from funext hw]
      exact isWgen_of_list l
  refine ⟨p.trans τ,L,⟨compat.of_relabel,tr,?_⟩,fun i => ?_⟩
  · rw [← cu]; simpa only [hw,← align] using sgn
  · rw [hw]; simpa only [pF,ev_neg_fun,neg_ne_zero] using (pq_ne_zero sk up co wi sd (real i)).1

/- The two triangular solves, phrased as row equations. The signs on the
  right of these equations allow us to eliminate only earlier positive
  or only later negative entries, with no need to sort the blocks. -/
lemma positive_solve {U : Mat n} (ht : IsUnitri U) {r : ℝ} (hr : 0 < r)
    (x z : Fin n → ℝ) (ne : ∀ i, x i ≠ 0)
    (st : StOk U (fun i => if 0 < x i then 1 else -1))
    (fwd : z ᵥ* toReal U = x) (back : z ᵥ* toReal Uᵀ = -(r • x)) :
    ∀ i, 0 < z i := by
  have diag (i) : toReal U i i = 1 := by simp [toReal,ht.diag]
  have off (i j) (lt : i < j) : toReal U j i = 0 := by simp [toReal,ht.lower j i lt]
  have comp (i j) (lt : i < j) (e : (if 0 < x i then (1:ℤ) else -1) =
      (if 0 < x j then 1 else -1)) : toReal U i j ≤ 0 := by
    have h := (st i j lt).1 e
    simpa [toReal] using (Int.cast_nonpos.mpr h : (U i j : ℝ) ≤ 0)
  have skip (i j) (lt : i < j) (a : ¬ 0 < x i) (b : 0 < x j) : toReal U i j = 0 := by
    have h := (st i j lt).2 (if_neg a) (if_pos b)
    simp [toReal,h]
  intro i
  by_contra! bad
  by_cases xi : 0 < x i
  · let s := Finset.univ.filter (fun l => 0 < x l ∧ z l ≤ 0)
    obtain ⟨j,hj,minimal⟩ := Finset.exists_min_image s id
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xi,bad⟩⟩
    obtain ⟨xj,zj⟩ := (Finset.mem_filter.mp hj).2
    apply (not_le.mpr xj)
    rw [← fwd]; unfold vecMul dotProduct
    refine Finset.sum_nonpos fun l _ => ?_
    rcases lt_trichotomy l j with h|rfl|h
    · by_cases xl : 0 < x l
      · have zl : 0 < z l := lt_of_not_ge fun t => not_le.mpr h
          (minimal l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xl,t⟩))
        exact mul_nonpos_of_nonneg_of_nonpos zl.le (comp l j h (by simp [xl,xj]))
      · simp [skip l j h xl xj]
    · simpa [diag] using zj
    · simp [off j l h]
  · let s := Finset.univ.filter (fun l => ¬ 0 < x l ∧ z l ≤ 0)
    obtain ⟨j,hj,maximal⟩ := Finset.exists_max_image s id
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,xi,bad⟩⟩
    obtain ⟨xj,zj⟩ := (Finset.mem_filter.mp hj).2
    have hpos : 0 < (-(r • x)) j := neg_pos.mpr (mul_neg_of_pos_of_neg hr
      (lt_of_le_of_ne (le_of_not_gt xj) (ne j)))
    apply (not_le.mpr hpos)
    rw [← back]; unfold vecMul dotProduct
    refine Finset.sum_nonpos fun l _ => ?_
    change z l * toReal U j l ≤ 0
    rcases lt_trichotomy j l with h|rfl|h
    · by_cases xl : 0 < x l
      · simp [skip j l h xj xl]
      · have zl : 0 < z l := lt_of_not_ge fun t => not_le.mpr h
          (maximal l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xl,t⟩))
        exact mul_nonpos_of_nonneg_of_nonpos zl.le (comp j l h (by simp [xl,xj]))
    · simpa [diag] using zj
    · simp [off l j h]

include sk up co wi in
lemma dual_pos {U L R : Mat n} (ht : IsUnitri U) (tr : IsTransport Q U L) (hr : R * U = 1)
    (st : StOk U (fun i => if 0 < ev (ellP sd) (L *ᵥ simple i) then 1 else -1)) (i : Fin n) :
    0 < ev (ellP sd) (L *ᵥ (R *ᵥ simple i)) := by
  let x := ellP sd ᵥ* toReal L
  let z := x ᵥ* toReal R
  have col (j) : x j = ev (ellP sd) (L *ᵥ simple j) := (Dyadic.ev_col _ _ _).symm
  have ne : ∀ j, x j ≠ 0 := fun j => by
    rw [col]; simpa only [pF,ev_neg_fun,neg_ne_zero] using (pq_ne_zero sk up co wi sd (tr.2.1 j)).1
  have fwd : z ᵥ* toReal U = x := by
    unfold z; rw [vecMul_vecMul,← toReal_mul,hr,toReal_one,vecMul_one]
  have key : L * (R * Uᵀ) = -(coxeter Q * L) := by
    have e := congrArg (R * ·) (mul_reflProd_simple ht)
    dsimp only at e; rw [← Matrix.mul_assoc,hr,one_mul,Matrix.mul_neg] at e
    rw [Dyadic.coxP sk up tr.1 ht,show Dyadic.phiU U = _ from e,Matrix.mul_neg,neg_neg]
  have back : z ᵥ* toReal Uᵀ = -(sd.ρ • x) := by
    have ek : ellP sd ᵥ* toReal (coxeter Q * L) = sd.ρ • x := by
      funext j
      rw [← Dyadic.ev_col,←mulVec_mulVec,ev_ellP_coxeter sk up sd]
      simp only [Pi.smul_apply,smul_eq_mul,col]
    unfold z x
    rw [vecMul_vecMul,←toReal_mul,vecMul_vecMul,←toReal_mul,key]
    have castneg (V : Mat n) : toReal (-V) = -toReal V := by ext; simp [toReal]
    rw [castneg,vecMul_neg,ek]
  have hp := positive_solve ht (by linarith [sd.one_lt] : 0 < sd.ρ) x z ne
    (by simp only [col]; exact st) fwd back i
  rw [mulVec_mulVec,Dyadic.ev_col,toReal_mul,←vecMul_vecMul];exact hp


/- Redo the last few algebraic steps of the Laurent selector after substituting
   dual_pos for the older dual-root sign argument. Reuse the existing gauge,
   cofactor, and topological-sort results. -/
section Recover
open Dyadic
variable {m : ℕ} {A B L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}
  (hb : IsSkew B) (conn : QuiverMutation.IsConnected B) (hq : Base A)
  {sa : SpectralData A} (p : Passing B A sa o L)

include hq p in
lemma same_sign (j : Fin (m+1)) : ∃ w : ℝ, w ≠ 0 ∧ ∀ i,
    SignType.sign (adjugate (tri (companionAt B o) sa.ρ) i j) = SignType.sign w := by
  let R := companionInv (relabel o B)
  have ir : R * companionAt B o = 1 := companionInv_mul _
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  have htj := other_root hq.sk hq.up ht p.tr ir j
  have nz := (pq_ne_zero hq.sk hq.up hq.co hq.wi sa htj).2
  refine ⟨-ev (qF sa) (L *ᵥ (R *ᵥ simple j)),neg_ne_zero.mpr nz,fun i => ?_⟩
  have hi := dual_pos hq.sk hq.up hq.co hq.wi sa ht p.tr ir p.st i
  have plus := mul_pos (residue_pos hq.sk hq.up hq.co hq.wi sa) hi
  rw [tri_adj hq.sk hq.up hq.co hq.wi sa ht p.tr ir,pF,ev_neg_fun,mul_neg,neg_mul,
    ←mul_neg (residue sa * _) _,sign_mul,sign_pos plus,one_mul]

include hb conn hq p in
lemma transported_switch (r : Fin (m+1)) :
    ∃ t : ℤ, t*t = 1 ∧ ∀ i, E2E.A.sgnOf (switches B r i) = phase B o i * t := by
  have hp : 0 < sa.ρ := lt_trans zero_lt_one sa.one_lt
  obtain ⟨w,nz,sw⟩ := same_sign hq p (o.symm r)
  let a := w * (d B o sa.ρ r)⁻¹
  have ha : a ≠ 0 := mul_ne_zero nz (inv_ne_zero (dn hp.ne' r))
  refine ⟨sgnZ a,by rcases sgnZ_pm a with he|he <;> rw [he] <;> norm_num,fun i => ?_⟩
  have e : switches B r i = SignType.sign (d B o sa.ρ i * a) := by
    rw [switches_spec hb conn p.compat hq.sk hq.up sa p.tr.1,adj_gauge hb conn p.compat hp.ne',
      sign_mul,sign_mul,sw,←sign_mul,←sign_mul,mul_assoc]
  rw [E2E.A.sgnOf_eq e (by rw [e,sign_ne_zero];exact mul_ne_zero (dn hp.ne' _) ha),
    sgnZ_mul (dn hp.ne' _) ha,d_sign hp]

include hb conn hq p in
lemma gram (r i j : Fin (m+1)) :
    switchS B (switches B r) i j = compV B o i j + compV B o j i := by
  obtain ⟨t,tt,sw⟩ := transported_switch hb conn hq p r
  rw [switchS,sw,sw,sym_gauge hb conn p.compat]
  generalize compV B o i j + compV B o j i = g
  calc _ = (phase B o i * phase B o i) * (phase B o j * phase B o j) * (t*t) * g := by ring
       _ = g := by rw [phase_sq,phase_sq,tt];ring

include hb conn hq p in
lemma recover (r : Fin (m+1)) : ∃ σ, orderP B r = some σ ∧ ∃ M, Passing B A sa σ M := by
  have nozero : ¬ ∃ i, switches B r i = 0 := fun ⟨i,h⟩ =>
    column_support hb conn p.compat hq.sk hq.up hq.co hq.wi sa p.tr r i h
  have rel (i j) : precedes B (switches B r) i j ↔ B i j ≠ 0 ∧ opos o i < opos o j := by
    rw [precedes,gram hb conn hq p]
    by_cases h : i=j
    · subst j; simp
    have distinct : opos o i ≠ opos o j := fun e => h (o.symm.injective (Fin.ext e))
    rw [compV,compV,if_neg h,if_neg (Ne.symm h),hb i j]
    split_ifs <;> omega
  obtain ⟨σ,sorted,eq⟩ := extension hb rel
  exact ⟨σ,by simp only [orderP,if_neg nozero];exact sorted,same_passing hb p eq⟩
end Recover

/-- Completeness of the actual Laurent selector, by the seed-tail proof
and two triangular solves. No call to the earlier selection theorem. -/
theorem order_complete {m : ℕ} {B Q : Mat (m+1)} (hb : IsSkew B)
    (conn : QuiverMutation.IsConnected B) (hq : Base Q) (sd : SpectralData Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (path : mutateSeq ks Q = relabel π B)
    (r : Fin (m+1)) : ∃ o, orderP B r = some o ∧ ∃ L, Passing B Q sd o L := by
  obtain ⟨o,L,p,_⟩ := passing hq.sk hq.up hq.co hq.wi sd path
  exact recover hb conn hq p r

end QuiverMutation.Plane.V3
