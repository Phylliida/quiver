import QuiverMutation.TLPRank4.Triangle

/-!
# The frozen-pair table of an acyclic quiver (TLP3, part of M3)

[P10-PROOF, "Triangle inequalities and extension across one mutation", Lemma, acyclic case: "In the
acyclic case take g = 0 … C_ij = 0 if i reaches j, and 1 otherwise"].

Throughout, `B` has a strict potential `f` (`IsPotential`: arrows increase `f`), so `B` is acyclic,
and the reference is `0` (`isRef_zero`).

* Lower bounds (`allowed_zero_isotone`): for every isotone `{0,1}`-valued `h` the order with cut
  degrees `h_j - h_i` is a tearing, hence TLP ([P10-PROOF, Proposition (L1)], `tlpOnline_of_tear`),
  so `h_u - h_v` is allowed for every pair.
* Upper bounds: `reach_le` (if `i` reaches `j`, every allowed value is `≤ 0`; a shortest directed path
  has length at most three, and length three is shortened at the position after mutating its second
  vertex), `bound_adj`, `bound_common` (`|δ| ≤ 1` for adjacent vertices and for a common neighbour),
  `bound_p4` (`|δ| ≤ 1` for the ends of an induced path of length three, at one of the positions
  `[a]`, `[b]`, `[a, b]`, `[b, a]`).
* `tri_acyclic`: the triangle property for a pair with `|δ| ≤ 1`, by realizing `δ` by a tearing.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- A strict potential: arrows increase `f`. -/
def IsPotential (B : Mat n) (f : Fin n → ℤ) : Prop := ∀ u v, 0 < B u v → f u < f v

/-- A TLP order passes every frozen-pair test in its own gauge. -/
lemma allowed_of_tlp {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hT : TLP B o)
    (u v : Fin n) : Allowed B (cutDeg o) u v 0 := by
  intro w hw
  have hd : HasDeg B o (cutDeg o) 0 := fun i j _ => by simp
  have hsol := (run_iff_sol w hB (tlp_cyclic_totallyProper hB hT) hd).1 (hT.2 w)
  obtain ⟨q, hq, h1, h2⟩ := sol_end w hsol
  have := ptest_of_ok (mutateSeq_isSkew w hB) h1 h2 u v
  simp only [hq u (fun h => (hw u h).1 rfl), hq v (fun h => (hw v h).2 rfl), Pi.zero_apply,
    sub_self] at this
  exact this

section Toolkit

variable {B : Mat n} (hB : IsSkew B) {f : Fin n → ℤ} (hf : IsPotential B f)
include hB hf

omit hB in
/-- An isotone `{0,1}`-height is realized by an order. -/
lemma order_of_isotone {h : Fin n → ℤ} (h01 : ∀ v, h v = 0 ∨ h v = 1)
    (hiso : ∀ u v, 0 < B u v → h u ≤ h v) :
    ∃ o : Equiv.Perm (Fin n), ∀ u v, 0 < B u v → cutDeg o u v = h v - h u := by
  refine exists_order_of_cutDeg (fun u v => h v - h u) (fun i j hij => ?_) (fun i hc => ?_)
  · have := hiso i j hij
    rcases h01 i with a | a <;> rcases h01 j with b | b <;> simp only [a, b] at this ⊢ <;> omega
  · have key : ∀ v w, degOrient B (fun u v => h v - h u) v w →
        h w < h v ∨ (h v = h w ∧ f v < f w) := by
      rintro v w (⟨a, b⟩ | ⟨a, b⟩)
      · right; exact ⟨by simp only at b; omega, hf v w a⟩
      · left; simp only at b; omega
    have chain : ∀ v w, Relation.TransGen (degOrient B (fun u v => h v - h u)) v w →
        h w < h v ∨ (h v = h w ∧ f v < f w) := by
      intro v w hvw
      induction hvw with
      | single h1 => exact key _ _ h1
      | tail _ h2 ih =>
        rcases ih with a | ⟨a1, a2⟩ <;> rcases key _ _ h2 with b | ⟨b1, b2⟩
        · left; omega
        · left; omega
        · left; omega
        · right; exact ⟨by omega, by omega⟩
    rcases chain i i hc with a | ⟨_, a⟩ <;> omega

/-- **Tearings are TLP**: an isotone `{0,1}`-height gives a TLP order. -/
lemma tlp_of_isotone {h : Fin n → ℤ} (h01 : ∀ v, h v = 0 ∨ h v = 1)
    (hiso : ∀ u v, 0 < B u v → h u ≤ h v) :
    ∃ o : Equiv.Perm (Fin n), TLP B o ∧ ∀ u v, 0 < B u v → cutDeg o u v = h v - h u := by
  obtain ⟨o, ho⟩ := order_of_isotone hf h01 hiso
  exact ⟨o, (tlpOnline_of_tear hB ⟨h01, ho⟩).tlp, ho⟩

/-- **Lower bounds from tearings.** -/
lemma allowed_zero_isotone {h : Fin n → ℤ} (h01 : ∀ v, h v = 0 ∨ h v = 1)
    (hiso : ∀ u v, 0 < B u v → h u ≤ h v) (u v : Fin n) : Allowed B 0 u v (h u - h v) := by
  obtain ⟨o, hT, ho⟩ := tlp_of_isotone hB hf h01 hiso
  have h1 := allowed_of_tlp hB hT u v
  have e : EqOnArr B (cutDeg o) (cob 0 h) := fun i j hij => by
    rw [ho i j hij]; simp [cob]
  rw [Allowed_congr hB e, Allowed_cob] at h1
  simpa using h1

/-- The reference `0` is in the totally proper class. -/
lemma isRef_zero : IsRef B 0 := by
  obtain ⟨o, hT, ho⟩ := tlp_of_isotone hB hf (h := fun _ => 0) (fun _ => Or.inl rfl)
    (fun _ _ _ => le_rfl)
  exact ⟨o, 0, tlp_cyclic_totallyProper hB hT, fun i j hij => by rw [ho i j hij]; simp⟩

end Toolkit

/-! ### Upper bounds in the gauge `0` -/

lemma fstep_zero (B : Mat n) (k v w : Fin n) :
    fstep B k 0 v w = if v = k then 1 else 0 := by
  unfold fstep; split_ifs <;> simp

/-- Adjacent vertices: `δ ∈ [-1, 1]`. -/
lemma bound_adj {B : Mat n} (hB : IsSkew B) {u v : Fin n} (h : B u v ≠ 0) {δ : ℤ}
    (hA : Allowed B 0 u v δ) : -1 ≤ δ ∧ δ ≤ 1 := by
  have s := hB u v
  have p := hA.ptest
  rcases lt_or_gt_of_ne h with a | a
  · have := p.2.1 (by omega); simp only [Pi.zero_apply] at this; omega
  · have := p.1 a; simp only [Pi.zero_apply] at this; omega

/-- An arrow: `δ ≤ 0`. -/
lemma bound_arrow {B : Mat n} {u v : Fin n} (h : 0 < B u v) {δ : ℤ} (hA : Allowed B 0 u v δ) :
    δ ≤ 0 := by
  have := hA.ptest.1 h; simp only [Pi.zero_apply] at this; omega

/-- A directed two-path: `δ ≤ 0`. -/
lemma bound_dir {B : Mat n} {u v w : Fin n} (hwu : w ≠ u) (hwv : w ≠ v) (h1 : 0 < B u w)
    (h2 : 0 < B w v) {δ : ℤ} (hA : Allowed B 0 u v δ) : δ ≤ 0 := by
  have := (hA.ptest.2.2 w hwu hwv).1 h1 h2; simp only [Pi.zero_apply] at this; omega

/-- A common neighbour: `δ ∈ [-1, 1]`. -/
lemma bound_common {B : Mat n} (hB : IsSkew B) {u v c : Fin n} (hcu : c ≠ u) (hcv : c ≠ v)
    (hu : B u c ≠ 0) (hv : B v c ≠ 0) {δ : ℤ} (hA : Allowed B 0 u v δ) : -1 ≤ δ ∧ δ ≤ 1 := by
  have p := hA.ptest.2.2 c hcu hcv
  have su := hB u c; have sv := hB v c
  have h3 := p.2.2 hu hv
  unfold cost at h3
  simp only [Pi.zero_apply, sub_zero] at h3 p
  rcases lt_or_gt_of_ne hu with a | a <;> rcases lt_or_gt_of_ne hv with b | b
  · rw [if_neg (by omega), if_neg (by omega)] at h3; omega
  · rw [if_neg (by omega), if_pos b] at h3
    have := p.2.1 b (by omega); omega
  · rw [if_pos a, if_neg (by omega)] at h3
    have := p.1 a (by omega); omega
  · rw [if_pos a, if_pos b] at h3; omega

/-- Five vertices with strictly increasing potential do not fit in `n ≤ 4`. -/
lemma five_lt {f : Fin n → ℤ} (hn : n ≤ 4) {a b c d e : Fin n} (h1 : f a < f b) (h2 : f b < f c)
    (h3 : f c < f d) (h4 : f d < f e) : False := by
  have hcard : ({a, b, c, d, e} : Finset (Fin n)).card = 5 := by
    have n1 : a ≠ b := fun h => by subst h; omega
    have n2 : a ≠ c := fun h => by subst h; omega
    have n3 : a ≠ d := fun h => by subst h; omega
    have n4 : a ≠ e := fun h => by subst h; omega
    have n5 : b ≠ c := fun h => by subst h; omega
    have n6 : b ≠ d := fun h => by subst h; omega
    have n7 : b ≠ e := fun h => by subst h; omega
    have n8 : c ≠ d := fun h => by subst h; omega
    have n9 : c ≠ e := fun h => by subst h; omega
    have n10 : d ≠ e := fun h => by subst h; omega
    rw [Finset.card_insert_of_notMem (by simp [n1, n2, n3, n4]),
      Finset.card_insert_of_notMem (by simp [n5, n6, n7]),
      Finset.card_insert_of_notMem (by simp [n8, n9]), Finset.card_insert_of_notMem (by simp [n10])]
    simp
  have := Finset.card_le_univ ({a, b, c, d, e} : Finset (Fin n))
  simp only [Fintype.card_fin] at this
  omega

/-- Directed reachability. -/
def Reach (B : Mat n) (i v : Fin n) : Prop := Relation.ReflTransGen (fun a b => 0 < B a b) i v

/-- **Reachability forces `δ ≤ 0`** (gauge `0`, `n ≤ 4`, strict potential). -/
lemma reach_le {B : Mat n} (hB : IsSkew B) {f : Fin n → ℤ} (hf : IsPotential B f) (hn : n ≤ 4)
    {i j : Fin n} (hij : i ≠ j) (hr : Reach B i j) {δ : ℤ} (hA : Allowed B 0 i j δ) : δ ≤ 0 := by
  -- reachable vertices are reached in at most three steps
  have short : ∀ v, Reach B i v → v = i ∨ 0 < B i v ∨ (∃ a, 0 < B i a ∧ 0 < B a v) ∨
      (∃ a b, 0 < B i a ∧ 0 < B a b ∧ 0 < B b v) := by
    intro v hv
    induction hv with
    | refl => exact Or.inl rfl
    | tail _ huv ih =>
      rcases ih with rfl | h1 | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
      · exact Or.inr (Or.inl huv)
      · exact Or.inr (Or.inr (Or.inl ⟨_, h1, huv⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨_, _, h1, h2, huv⟩))
      · exact (five_lt hn (hf _ _ h1) (hf _ _ h2) (hf _ _ h3) (hf _ _ huv)).elim
  have ne_of : ∀ {x y : Fin n}, f x < f y → x ≠ y := fun h e => by subst e; omega
  have dir : ∀ a, 0 < B i a → 0 < B a j → δ ≤ 0 := fun a h1 h2 =>
    bound_dir (ne_of (hf _ _ h1)).symm (ne_of (hf _ _ h2)) h1 h2 hA
  rcases short j hr with rfl | h1 | ⟨a, h1, h2⟩ | ⟨a, b, h1, h2, h3⟩
  · exact absurd rfl hij
  · exact bound_arrow h1 hA
  · exact dir a h1 h2
  · by_cases c1 : 0 < B i b
    · exact dir b c1 h3
    by_cases c2 : 0 < B a j
    · exact dir a h1 c2
    by_cases c3 : 0 < B i j
    · exact bound_arrow c3 hA
    -- an induced directed path of length three: shortcut at `[a]`
    have z1 : B i b = 0 := by
      have := hB i b; have := hf b i; by_contra hh
      rcases lt_or_gt_of_ne hh with d | d
      · have := hf b i (by omega); have := hf _ _ h1; have := hf _ _ h2; omega
      · exact c1 d
    have z2 : B a j = 0 := by
      have := hB a j; by_contra hh
      rcases lt_or_gt_of_ne hh with d | d
      · have := hf j a (by omega); have := hf _ _ h2; have := hf _ _ h3; omega
      · exact c2 d
    have nia := ne_of (hf _ _ h1); have nab := ne_of (hf _ _ h2); have nbj := ne_of (hf _ _ h3)
    have nja : j ≠ a := fun e => by subst e; have := hf _ _ h2; have := hf _ _ h3; omega
    have nib : i ≠ b := fun e => by subst e; have := hf _ _ h1; have := hf _ _ h2; omega
    have p := (hA [a] (fun c hc => by
      rw [List.mem_singleton] at hc; subst hc; exact ⟨nia.symm, nja.symm⟩)).2.2 b (Ne.symm nib) nbj
    simp only [mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil] at p
    have e1 : 0 < mutate a B i b := by
      simp only [mutate, nia, nab.symm, or_self, if_false, z1, zero_add]
      unfold pos
      rw [max_eq_left h1.le, max_eq_left h2.le, max_eq_right (by omega : -B i a ≤ 0), zero_mul,
        sub_zero]
      exact mul_pos h1 h2
    have e2 : 0 < mutate a B b j := by
      have : mutate a B b j = B b j := by
        simp only [mutate, nab.symm, nja, or_self, if_false, z2, pos, neg_zero, max_self, mul_zero,
          sub_zero, add_zero]
      rw [this]; exact h3
    have := p.1 e1 e2
    rw [fstep_zero, fstep_zero, if_neg nia, if_neg nab.symm] at this
    omega

/-! ### The ends of an induced path of length three -/

section P4

variable {B : Mat n} (hB : IsSkew B) {w a b v : Fin n} (hwa : w ≠ a) (hwb : w ≠ b) (hwv : w ≠ v)
  (hab : a ≠ b) (hav : a ≠ v) (hbv : b ≠ v) (ewa : B w a ≠ 0) (eab : B a b ≠ 0) (ebv : B b v ≠ 0)
  (zwb : B w b = 0) (zav : B a v = 0) (zwv : B w v = 0)
include hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav zwv

omit zwv in
/-- The second vertex passes the path through: test at `[a]`. -/
lemma p4_pass (hp : (0 < B w a ∧ 0 < B a b) ∨ (B w a < 0 ∧ B a b < 0)) {δ : ℤ}
    (hA : Allowed B 0 w v δ) : -1 ≤ δ ∧ δ ≤ 1 := by
  have p := (hA [a] (fun c hc => by
    rw [List.mem_singleton] at hc; subst hc; exact ⟨hwa.symm, hav⟩)).2.2 b hwb.symm hbv
  simp only [mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil] at p
  have hM := mutate_isSkew (k := a) hB
  have zva : B v a = 0 := by rw [hB a v, zav, neg_zero]
  have mwb : mutate a B w b ≠ 0 := by
    simp only [mutate, hwa, hab.symm, or_self, if_false, zwb, zero_add]
    unfold pos
    rcases hp with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · rw [max_eq_left c1.le, max_eq_left c2.le, max_eq_right (by omega : -B w a ≤ 0), zero_mul,
        sub_zero]
      exact (mul_pos c1 c2).ne'
    · rw [max_eq_right c1.le, max_eq_left (by omega : 0 ≤ -B w a),
        max_eq_left (by omega : 0 ≤ -B a b), zero_mul, zero_sub, neg_ne_zero]
      exact (mul_pos (by omega) (by omega)).ne'
  have mvb : mutate a B v b = B v b := by
    simp only [mutate, hav.symm, hab.symm, or_self, if_false, zva, pos, max_self, neg_zero,
      zero_mul, sub_zero, add_zero]
  have mvb' : mutate a B v b ≠ 0 := by rw [mvb]; have := hB b v; omega
  have h3 := p.2.2 mwb mvb'
  have sw := hM w b; have sv := hM v b
  unfold cost at h3
  simp only [fstep_zero, if_neg hwa, if_neg hab.symm, if_neg hav.symm] at h3 p
  rcases lt_or_gt_of_ne mwb with c1 | c1 <;> rcases lt_or_gt_of_ne mvb' with c2 | c2
  · rw [if_neg (by omega), if_neg (by omega)] at h3; omega
  · rw [if_neg (by omega), if_pos c2] at h3
    have := p.2.1 c2 (by omega); omega
  · rw [if_pos c1, if_neg (by omega)] at h3
    have := p.1 c1 (by omega); omega
  · rw [if_pos c1, if_pos c2] at h3; omega

omit zwv in
/-- The second vertex a source and the third a sink: test at `[a, b]`. -/
lemma p4_srcsink (h1 : B w a < 0) (h2 : 0 < B a b) (h3 : B b v < 0) {δ : ℤ}
    (hA : Allowed B 0 w v δ) : -1 ≤ δ ∧ δ ≤ 1 := by
  have p := (hA [a, b] (fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨hwa.symm, hav⟩
    · rw [List.mem_singleton] at hc; subst hc; exact ⟨hwb.symm, hbv⟩)).2.2 a hwa.symm hav
  simp only [mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil] at p
  have zva : B v a = 0 := by rw [hB a v, zav, neg_zero]
  set M1 := mutate a B with hM1
  have m1wa : M1 w a = -B w a := mutate_apply_k_right a w B
  have m1ba : M1 b a = -B b a := mutate_apply_k_right a b B
  have m1va : M1 v a = 0 := by rw [hM1, mutate_apply_k_right, zva, neg_zero]
  have m1wb : M1 w b = 0 := by
    simp only [hM1, mutate, hwa, hab.symm, or_self, if_false, zwb, zero_add]
    unfold pos
    rw [max_eq_right h1.le, max_eq_right (by omega : -B a b ≤ 0)]; ring
  have m1vb : M1 v b = B v b := by
    simp only [hM1, mutate, hav.symm, hab.symm, or_self, if_false, zva, pos, max_self, neg_zero,
      zero_mul, sub_zero, add_zero]
  have sba := hB a b; have svb := hB b v
  have m2wa : mutate b M1 w a = M1 w a := by
    simp only [mutate, hwb, hab, or_self, if_false, m1wb, pos, max_self, neg_zero, zero_mul,
      sub_zero, add_zero]
  have m2va : 0 < mutate b M1 v a := by
    simp only [mutate, hbv.symm, hab, or_self, if_false, m1va, m1vb, m1ba, zero_add]
    unfold pos
    rw [max_eq_left (by omega : 0 ≤ B v b), max_eq_left (by omega : 0 ≤ -B b a),
      max_eq_right (by omega : -B v b ≤ 0), zero_mul, sub_zero]
    exact mul_pos (by omega) (by omega)
  have hwa2 : 0 < mutate b M1 w a := by rw [m2wa, m1wa]; omega
  have h3' := p.2.2 hwa2.ne' m2va.ne'
  unfold cost at h3'
  rw [if_pos hwa2, if_pos m2va] at h3'
  have g1 : fstep M1 b (fstep B a 0) w a = 0 := by
    rw [fstep, if_neg hwb, if_neg hab]
    split_ifs <;> simp [fstep_zero, hwa, hab.symm, hwb]
  have g2 : fstep M1 b (fstep B a 0) v a = 0 := by
    rw [fstep, if_neg hbv.symm, if_neg hab, if_neg (by rw [m1va]; omega)]
    simp [fstep_zero, hav.symm, hab.symm]
  rw [g1, g2] at h3'
  omega

/-- **The ends of an induced path of length three: `|δ| ≤ 1`** [P10-PROOF, "Width lemma", last
paragraph: "An induced path of length three … its test is implied by the shorter tests on the
line"]. -/
lemma bound_p4 {δ : ℤ} (hA : Allowed B 0 w v δ) : -1 ≤ δ ∧ δ ≤ 1 := by
  have swa := hB w a; have sab := hB a b; have sbv := hB b v
  have zbw : B b w = 0 := by rw [hB w b, zwb, neg_zero]
  have zva : B v a = 0 := by rw [hB a v, zav, neg_zero]
  have zvw : B v w = 0 := by rw [hB w v, zwv, neg_zero]
  -- the reversed path `v - b - a - w`
  have rev : ∀ δ', Allowed B 0 v w δ' → ((0 < B v b ∧ 0 < B b a) ∨ (B v b < 0 ∧ B b a < 0)) →
      -1 ≤ δ' ∧ δ' ≤ 1 := fun δ' h hp =>
    p4_pass hB hbv.symm hav.symm hwv.symm hab.symm hwb.symm hwa.symm (by omega) (by omega)
      (by omega) zva zbw hp h
  rcases lt_or_gt_of_ne ewa with c1 | c1 <;> rcases lt_or_gt_of_ne eab with c2 | c2 <;>
    rcases lt_or_gt_of_ne ebv with c3 | c3
  · exact p4_pass hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav (Or.inr ⟨c1, c2⟩) hA
  · exact p4_pass hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav (Or.inr ⟨c1, c2⟩) hA
  · exact p4_srcsink hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav c1 c2 c3 hA
  · have := rev _ (Allowed_symm.1 hA) (Or.inr ⟨by omega, by omega⟩); omega
  · have := rev _ (Allowed_symm.1 hA) (Or.inl ⟨by omega, by omega⟩); omega
  · have := p4_srcsink hB hbv.symm hav.symm hwv.symm hab.symm hwb.symm hwa.symm (by omega)
      (by omega) (by omega) zva zbw (by omega) (by omega) (by omega) (Allowed_symm.1 hA)
    omega
  · exact p4_pass hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav (Or.inl ⟨c1, c2⟩) hA
  · exact p4_pass hB hwa hwb hwv hab hav hbv ewa eab ebv zwb zav (Or.inl ⟨c1, c2⟩) hA

end P4

/-- **Realizing a value by a tearing** gives the triangle property (gauge `0`). -/
theorem tri_acyclic {B : Mat n} (hB : IsSkew B) {f : Fin n → ℤ} (hf : IsPotential B f)
    (hn : n ≤ 4) {i j k : Fin n} (hij : i ≠ j)
    (hbd : ∀ δ, Allowed B 0 i j δ → -1 ≤ δ ∧ δ ≤ 1) : Tri B 0 i j k := by
  classical
  intro δ hδ
  have b := hbd δ hδ
  have reach01 : ∀ a : Fin n, ∀ v, (if Reach B a v then (1 : ℤ) else 0) = 0 ∨
      (if Reach B a v then (1 : ℤ) else 0) = 1 := fun a v => by split_ifs <;> simp
  have reachiso : ∀ a : Fin n, ∀ u v, 0 < B u v → (if Reach B a u then (1 : ℤ) else 0) ≤
      (if Reach B a v then (1 : ℤ) else 0) := fun a u v huv => by
    split_ifs with h1 h2 <;> try omega
    exact absurd (h1.tail huv) h2
  rcases (show δ = 0 ∨ δ = 1 ∨ δ = -1 by omega) with rfl | rfl | rfl
  · have := allowed_zero_isotone hB hf (h := fun _ => 0) (fun _ => Or.inl rfl) (fun _ _ _ => le_rfl)
    exact ⟨0, by simpa using this k j, by simpa using this k i⟩
  · have hnr : ¬ Reach B i j := fun hr => by have := reach_le hB hf hn hij hr hδ; omega
    have A := allowed_zero_isotone hB hf (reach01 i) (reachiso i)
    have hi : (if Reach B i i then (1 : ℤ) else 0) = 1 :=
      if_pos (Relation.ReflTransGen.refl : Reach B i i)
    have hj : (if Reach B i j then (1 : ℤ) else 0) = 0 := by rw [if_neg hnr]
    refine ⟨_, A k j, ?_⟩
    convert A k i using 1; rw [hi, hj]; ring
  · have hnr : ¬ Reach B j i := fun hr => by
      have := reach_le hB hf hn hij.symm hr (Allowed_symm.1 hδ); omega
    have A := allowed_zero_isotone hB hf (reach01 j) (reachiso j)
    have hj : (if Reach B j j then (1 : ℤ) else 0) = 1 :=
      if_pos (Relation.ReflTransGen.refl : Reach B j j)
    have hi : (if Reach B j i then (1 : ℤ) else 0) = 0 := by rw [if_neg hnr]
    refine ⟨_, A k j, ?_⟩
    convert A k i using 1; rw [hi, hj]; ring

end QuiverMutation.TLP
