import QuiverMutation.Plane.Mass
/-! Completing all finite prefixes at a wall. The static statement about
simple systems below requires no information about any algorithm. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y : Fin n} {J : ℕ}

def OppFree (Z : Vec n → Prop) := ∀ v, Z v → ¬ Z (-v)

/-- A static atlas. At a wall we may prescribe signs on arbitrary zero roots,
provided we never prescribe opposite signs of the same root. -/
def Atlas (U : Mat n) (φ : Fin n → ℝ) (J : ℕ) :=
  ∀ Z : Vec n → Prop, OppFree Z → (∀ v, Z v → ev φ v = 0) →
    ∃ C : Chart U φ, C.Small J ∧ ∀ v, Z v → IsRealRoot (cartan C.Q) (C.L *ᵥ v) → Nonneg (C.L *ᵥ v)

lemma Atlas.one (h : Atlas U φ J) : Nonempty (Chart U φ) := by
  obtain ⟨C,-⟩ := h (fun _ => False) (by simp [OppFree]) (by simp);exact ⟨C⟩

lemma Atlas.orient (h : Atlas U φ J) (ex : ExactHeight sg φ) (r : Reach U φ sg b)
    {Z : Vec n → Prop} (free : OppFree Z) (zero : ∀ v, Z v → ev φ v = 0)
    (inc : ∀ i, heights φ b i = 0 → Z (b.X i)) :
    ∃ C : Chart U φ, C.Small J ∧ C.Oriented b ∧
      ∀ v, Z v → IsRealRoot (cartan C.Q) (C.L *ᵥ v) → Nonneg (C.L *ᵥ v) := by
  obtain ⟨C,s,o⟩ := h Z free zero
  refine ⟨C,s,fun i => ?_,o⟩
  rcases (r.nn ex i).eq_or_lt with e|p
  · exact o _ (inc i e.symm) (C.roots r i)
  · exact C.positive r i p

def Frozen (φ : Fin n → ℝ) (b : Basis n) (v : Vec n) : Prop :=
  ev φ v = 0 ∧ ∃ i, v = b.X i

lemma frozen_free (hb : b.Inv U) : OppFree (Frozen φ b) := by
  rintro _ ⟨-,i,rfl⟩ ⟨-,j,e⟩
  obtain ⟨T,h⟩ := hb.test (i := i)
  have q := congrFun (congrArg (T *ᵥ ·) e) (b.order.symm i)
  simp only [mulVec_neg,Pi.neg_apply,h] at q
  split_ifs at q

lemma with_extra (hb : b.Inv U) {v : Vec n} (nz : v ≠ 0)
    (fresh : ∀ i, heights φ b i = 0 → -v ≠ b.X i) :
    OppFree (fun w => Frozen φ b w ∨ w = v) := by
  rintro w (f|rfl) (g|e)
  · exact frozen_free hb _ f g
  · obtain ⟨z,i,rfl⟩ := f;apply fresh i z;rw [←e,neg_neg]
  · obtain ⟨z,i,h⟩ := g;apply fresh i; rw [heights,←h,z];exact h
  · apply nz;ext i;have := congrFun e i;simp only [Pi.neg_apply,Pi.zero_apply] at *;omega

lemma Atlas.two_zero (h : Atlas U φ J) (ht : IsUnitri U) (_ex : ExactHeight sg φ)
    (r : Reach U φ sg b) (ne : x ≠ y) (hx : heights φ b x = 0) (hy : heights φ b y = 0)
    (hc : 0 < b.contact U x y) : False := by
  -- Orient the reflected root to contradict its coefficient at the x label.
  let c := b.contact U x y
  let w := b.X y - c • b.X x
  have hb := r.inv ht
  obtain ⟨T,p⟩ := hb.test (i := y)
  have val : (T *ᵥ w) (b.order.symm y) = 1 := by
    simp only [w,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,p,if_neg ne.symm,if_true,smul_eq_mul,mul_zero,sub_zero]
  have z : ev φ w = 0 := by unfold w;rw [ev_sub',ev_smul];unfold heights at hx hy;rw [hx,hy];ring
  -- Choose signs of all three at once: y, -x and -(y-cx).
  let Z : Vec n → Prop := fun v => v = b.X y ∨ v = -b.X x ∨ v = -w
  obtain ⟨R,s⟩ := hb.test (i := x)
  have vx : (R *ᵥ w) (b.order.symm x) = -c := by
    simp only [w,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,s,if_neg ne,if_true,zero_sub,mul_one]
  have free : OppFree Z := by
    intro v hv hn
    rcases hv with rfl|rfl|rfl <;> rcases hn with e|e|e <;>
      have a := congrFun (congrArg (T *ᵥ ·) e) (b.order.symm y) <;>
      have d := congrFun (congrArg (R *ᵥ ·) e) (b.order.symm x) <;>
      simp only [mulVec_neg,Pi.neg_apply,val,vx,p,s,if_neg ne,if_neg ne.symm,if_true] at a d <;>
      change 0 < c at hc <;> omega
  have zero : ∀ v, Z v → ev φ v = 0 := by
    rintro _ (rfl|rfl|rfl);exact hy;rw [ev_neg,show ev φ (b.X x) = 0 from hx,neg_zero];rw [ev_neg,z,neg_zero]
  obtain ⟨D,_,d⟩ := h Z free zero
  have negx := d _ (Or.inr (Or.inl rfl)) (by rw [mulVec_neg]; exact (D.roots r x).neg (isCartanLike_cartan D.skew))
  have yy := d _ (Or.inl rfl) (D.roots r y)
  have negw := d _ (Or.inr (Or.inr rfl)) (by
    have q := realRoot_reflect (isCartanLike_cartan D.skew) (D.roots r x) (D.roots r y)
    rw [reflMat_mulVec,D.pair] at q;unfold w;rw [mulVec_neg,mulVec_sub,mulVec_smul];exact q.neg (isCartanLike_cartan D.skew))
  rw [mulVec_neg] at negx;unfold w at negw;rw [mulVec_neg,mulVec_sub,mulVec_smul] at negw
  apply realRoot_ne_zero D.skew (D.roots r y);ext i
  have a := negw i;have e := negx i
  simp only [Pi.neg_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
  have := mul_nonneg (show 0 ≤ c by exact hc.le) e
  linarith [yy i]

lemma Atlas.tie (h : Atlas U φ J) (ht : IsUnitri U) (ex : ExactHeight sg φ)
    (r : Reach U φ sg b) (ne : x ≠ y) (hc : 0 < b.contact U x y) (e : heights φ b x = heights φ b y) :
    b.contact U x y = 1 ∧ 0 < heights φ b x := by
  have hp : 0 < heights φ b x := lt_of_le_of_ne (r.nn ex x)
    (fun z => h.two_zero ht ex r ne z.symm (e.symm.trans z.symm) hc)
  refine ⟨?_,hp⟩
  obtain ⟨C⟩ := h.one
  have q := C.strict r ht ne hp (e ▸ hp) hc
  rw [←e] at q
  by_contra bad
  have h2 : (2:ℝ) ≤ b.contact U x y := by exact_mod_cast (show 2 ≤ b.contact U x y by omega)
  nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (heights φ b x))]

lemma Atlas.compare (h : Atlas U φ J) (ht : IsUnitri U) (ex : ExactHeight sg φ)
    (r : Reach U φ sg b) (ne : x ≠ y) (hc : 0 < b.contact U x y) (le : heights φ b x ≤ heights φ b y) :
    ∃ (C : Chart U φ) (p : Fin n → ℝ), C.Oriented b ∧ (∀ i, 0 < p i) ∧
      ev p (C.L *ᵥ b.X x) < ev p (C.L *ᵥ b.X y) := by
  rcases le.eq_or_lt with e|lt
  · obtain ⟨c,hp⟩ := h.tie ht ex r ne hc e
    let w := b.X y - b.X x
    have inv := r.inv ht
    obtain ⟨T,t⟩ := inv.test (i := y)
    have val : (T *ᵥ w) (b.order.symm y) = 1 := by
      simp only [w,mulVec_sub,Pi.sub_apply,t,if_neg ne.symm,if_true,sub_zero]
    have nz : w ≠ 0 := by intro a;rw [a,mulVec_zero] at val;simp at val
    have fresh (i) (_ : heights φ b i = 0) : -w ≠ b.X i := by
      intro a;have d := congrFun (congrArg (T *ᵥ ·) a) (b.order.symm y)
      simp only [mulVec_neg,Pi.neg_apply,val,t] at d; split_ifs at d
    have zw : ev φ w = 0 := (ev_sub' _ _ _).trans (sub_eq_zero.mpr e.symm)
    obtain ⟨C,_,o,plus⟩ := h.orient ex r (with_extra inv nz fresh)
      (by rintro _ (f|rfl);exact f.1;exact zw) (fun i hi => Or.inl ⟨hi,i,rfl⟩)
    have rw' : IsRealRoot (cartan C.Q) (C.L *ᵥ w) := by
      have a := realRoot_reflect (isCartanLike_cartan C.skew) (C.roots r x) (C.roots r y)
      change bil _ _ _ = 1 at c
      rw [reflMat_mulVec,C.pair,c,one_smul] at a;unfold w;rw [mulVec_sub];exact a
    have t := QuiverMutation.ev_pos_of_nonneg (φ := fun _ => 1) (fun _ => one_pos)
      (plus _ (Or.inr rfl) rw') (realRoot_ne_zero C.skew rw')
    unfold w at t;rw [mulVec_sub,ev_sub',sub_pos] at t
    exact ⟨C,_,o,fun _ => one_pos,t⟩
  · obtain ⟨C,_,o,_⟩ := h.orient ex r (frozen_free (r.inv ht)) (fun _ e => e.1)
      (fun i hi => ⟨hi,i,rfl⟩)
    unfold heights at lt;rw [C.ev_eq,C.ev_eq] at lt
    obtain ⟨p,hp,hlt⟩ := tilt_order C.nn lt
    exact ⟨C,p,o,hp,hlt⟩

lemma Atlas.route (h : Atlas U φ J) (ht : IsUnitri U) (ex : ExactHeight sg φ)
    (r : Reach U φ sg b) {z : Fin n} (hc : 0 < b.contact U x y) (le : heights φ b x ≤ heights φ b y)
    (bt : Between b x z y) : 0 ≤ b.contact U x z := by
  have ne : x ≠ y := by rintro rfl; unfold Between at bt; omega
  obtain ⟨C,p,o,hp,lt⟩ := h.compare ht ex r ne hc le
  let γ := fun i => C.L *ᵥ b.X (b.order i)
  have g (i) : γ (b.order.symm i) = C.L *ᵥ b.X i := by simp [γ]
  have tri := (r.inv ht).tri
  have gram : IsUnitri (Matrix.of fun i j => bil (companion C.Q) (γ i) (γ j)) := by
    simpa only [γ,←C.bilU,gramM,Basis.slots] using tri
  have eq (i j) (l : pos b i < pos b j) :
      b.contact U i j = bil (companion C.Q) (γ (b.order.symm i)) (γ (b.order.symm j)) := by
    have hl := tri.lower (b.order.symm j) (b.order.symm i) (by unfold pos at l;omega)
    simp only [gramM,of_apply,Basis.slots,Equiv.apply_symm_apply] at hl
    rw [g,g,←C.bilU,Basis.contact,bil_add_symm,hl,add_zero]
  have cmp : ev p (γ (b.order.symm x)) < ev p (γ (b.order.symm y)) := by rw [g,g]; exact lt
  have ord {i j} (hr : pos b i < pos b j) : b.order.symm i < b.order.symm j := by unfold pos at hr;omega
  have path := @route_lemma n C.Q C.skew C.up γ (fun _ => C.roots r _) (fun _ => o _) gram p hp
  rcases bt with ⟨l1,l2⟩|⟨l1,l2⟩
  · rw [eq _ _ (l1.trans l2)] at hc; rw [eq _ _ l1]
    exact (path (ord l1) (ord l2) hc).1 cmp
  · rw [Basis.symm,eq _ _ (l1.trans l2)] at hc; rw [Basis.symm,eq _ _ l2]
    exact (path (ord l1) (ord l2) hc).2 cmp

theorem Atlas.laws (h : Atlas U φ J) (ht : IsUnitri U) (ex : ExactHeight sg φ) : Laws U φ sg J := by
  obtain ⟨C⟩ := h.one
  refine ⟨ex,ht,?_,fun r ne => h.tie ht ex r ne,fun r ne => C.gap r ht ex ne,fun r => h.route ht ex r⟩
  intro b r
  obtain ⟨D,s,o,_⟩ := h.orient ex r (frozen_free (r.inv ht)) (fun _ e => e.1)
    (fun i hi => ⟨hi,i,rfl⟩)
  exact D.boxed ex ht r o s

end QuiverMutation.Plane
