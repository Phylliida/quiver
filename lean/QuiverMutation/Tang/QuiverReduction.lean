import QuiverMutation.Tang.Unfreeze
import QuiverMutation.Tang.Gadget

/-!
# The row-orbit problem reduces to quiver mutation equivalence (Track Q, milestone Q6)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §7 (scaling, row gcds,
primes) and the assembly of §§5–7. See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.5.3–2.5.5.

* (T9) `gmutate_scale`: positive diagonal scaling commutes with mutation at scale-one indices;
  `mutEquivFix_scale_iff`.
* (T10) `rowGcd_gmutate`, `rowGcd_grelabel`: row gcds are mutation invariant and move with relabelling.
* `M7 E p d`: the frozen rows of `M6 E d` scaled by `2 p_f`, with two triangles of weight `4 p_f²` at
  each frozen `f`. Row gcds: `(0, K*]` on old active indices, `4 p_f` at frozen `f`, `4 p_f²` on its
  triangles (`PHyp`: `p` injective, `p_f > K*`, `p_f ≠ p_g²`; primality is not needed).
* `gMutEquiv_M7_iff`, `rowOrbit_iff_gMutEquiv`, and the **intermediate theorem**
  `rowOrbit_iff_mutEquiv`: `RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7 E p X)) (reindex e e (M7 E p Y))`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Diagonal scaling (T9) -/

section Scale

variable {ι : Type*}

/-- The positive diagonal scaling `c B c`. -/
def scale (c : ι → ℤ) (B : Matrix ι ι ℤ) : Matrix ι ι ℤ := fun i j => c i * c j * B i j

@[simp] lemma scale_apply (c : ι → ℤ) (B : Matrix ι ι ℤ) (i j : ι) :
    scale c B i j = c i * c j * B i j := rfl

variable [DecidableEq ι]

/-- (T9) Scaling commutes with mutation at an index of scale `1`. -/
theorem gmutate_scale {c : ι → ℤ} (hpos : ∀ i, 0 < c i) {k : ι} (hk : c k = 1)
    (B : Matrix ι ι ℤ) : gmutate k (scale c B) = scale c (gmutate k B) := by
  ext i j
  simp only [scale_apply, gmutate_apply]
  split_ifs
  · ring
  · rw [show c i * c k * B i k = c i * B i k by rw [hk, mul_one],
      show c k * c j * B k j = c j * B k j by rw [hk, one_mul],
      corr_mul_mul (hpos i).le (hpos j).le]
    ring

theorem gmutateSeq_scale {c : ι → ℤ} (hpos : ∀ i, 0 < c i) :
    ∀ {ks : List ι}, (∀ k ∈ ks, c k = 1) → ∀ B : Matrix ι ι ℤ,
      gmutateSeq ks (scale c B) = scale c (gmutateSeq ks B)
  | [], _, _ => rfl
  | k :: ks, hks, B => by
    simp only [gmutateSeq_cons]
    rw [gmutate_scale hpos (hks k (by simp)), gmutateSeq_scale hpos (fun j hj => hks j (by simp [hj]))]

omit [DecidableEq ι] in
theorem grelabel_scale {c : ι → ℤ} {π : Equiv.Perm ι} (h : ∀ i, c (π i) = c i)
    (B : Matrix ι ι ℤ) : grelabel π (scale c B) = scale c (grelabel π B) := by
  ext i j; simp [h]

omit [DecidableEq ι] in
theorem scale_injective {c : ι → ℤ} (h : ∀ i, c i ≠ 0) {B B' : Matrix ι ι ℤ}
    (he : scale c B = scale c B') : B = B' := by
  ext i j
  have := congrFun (congrFun he i) j
  simp only [scale_apply] at this
  exact mul_left_cancel₀ (mul_ne_zero (h i) (h j)) this

end Scale

/-! ### Row gcds (T10) -/

section RowGcd

variable {ι : Type*} [Fintype ι]

/-- The gcd of row `x` (nonnegative). -/
def rowGcd (B : Matrix ι ι ℤ) (x : ι) : ℤ := Finset.univ.gcd (B x)

lemma rowGcd_dvd (B : Matrix ι ι ℤ) (x y : ι) : rowGcd B x ∣ B x y :=
  Finset.gcd_dvd (Finset.mem_univ y)

lemma dvd_rowGcd {B : Matrix ι ι ℤ} {x : ι} {d : ℤ} (h : ∀ y, d ∣ B x y) : d ∣ rowGcd B x :=
  Finset.dvd_gcd fun y _ => h y

lemma rowGcd_nonneg (B : Matrix ι ι ℤ) (x : ι) : 0 ≤ rowGcd B x :=
  Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

lemma rowGcd_eq_of_dvd {B : Matrix ι ι ℤ} {x : ι} {d : ℤ} (hd : 0 ≤ d) (h1 : ∀ y, d ∣ B x y)
    (h2 : rowGcd B x ∣ d) : rowGcd B x = d :=
  Int.dvd_antisymm (rowGcd_nonneg B x) hd h2 (dvd_rowGcd h1)

lemma rowGcd_pos_le {B : Matrix ι ι ℤ} {x y : ι} (hne : B x y ≠ 0) :
    0 < rowGcd B x ∧ rowGcd B x ≤ |B x y| := by
  have hd := rowGcd_dvd B x y
  have h0 : rowGcd B x ≠ 0 := by
    intro h; rw [h, zero_dvd_iff] at hd; exact hne hd
  exact ⟨lt_of_le_of_ne (rowGcd_nonneg B x) (Ne.symm h0),
    Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)⟩

lemma rowGcd_congr {B B' : Matrix ι ι ℤ} {x x' : ι} (h1 : ∀ y, rowGcd B x ∣ B' x' y)
    (h2 : ∀ y, rowGcd B' x' ∣ B x y) : rowGcd B x = rowGcd B' x' :=
  Int.dvd_antisymm (rowGcd_nonneg B x) (rowGcd_nonneg B' x') (dvd_rowGcd h1) (dvd_rowGcd h2)

variable [DecidableEq ι]

lemma rowGcd_dvd_gmutate (k : ι) (B : Matrix ι ι ℤ) (x y : ι) : rowGcd B x ∣ gmutate k B x y := by
  rw [gmutate_apply]
  split_ifs
  · exact dvd_neg.2 (rowGcd_dvd B x y)
  · exact dvd_add (rowGcd_dvd B x y) (dvd_trans (rowGcd_dvd B x k) (dvd_corr _ _))

/-- (T10) Row gcds are mutation invariant. -/
theorem rowGcd_gmutate (k : ι) (B : Matrix ι ι ℤ) (x : ι) : rowGcd (gmutate k B) x = rowGcd B x := by
  apply rowGcd_congr
  · intro y
    have := rowGcd_dvd_gmutate k (gmutate k B) x y
    rwa [gmutate_gmutate] at this
  · exact rowGcd_dvd_gmutate k B x

theorem rowGcd_gmutateSeq : ∀ (ks : List ι) (B : Matrix ι ι ℤ) (x : ι),
    rowGcd (gmutateSeq ks B) x = rowGcd B x
  | [], _, _ => rfl
  | k :: ks, B, x => by
    rw [gmutateSeq_cons, rowGcd_gmutateSeq ks, rowGcd_gmutate]

omit [DecidableEq ι] in
/-- (T10) Row gcds under relabelling. -/
theorem rowGcd_grelabel (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) (x : ι) :
    rowGcd (grelabel π B) x = rowGcd B (π x) := by
  apply rowGcd_congr
  · intro y
    have := rowGcd_dvd (grelabel π B) x (π.symm y)
    simpa using this
  · intro y
    exact rowGcd_dvd B (π x) (π y)

/-- Mutation equivalent matrices have matching row gcds. -/
theorem rowGcd_of_gmutateSeq_eq {B B' : Matrix ι ι ℤ} {ks : List ι} {π : Equiv.Perm ι}
    (h : gmutateSeq ks B = grelabel π B') (x : ι) : rowGcd B x = rowGcd B' (π x) := by
  rw [← rowGcd_gmutateSeq ks B x, h, rowGcd_grelabel]

end RowGcd

/-! ### The scaled and enlarged matrices -/

variable {K R : Type*} [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]

/-- The largest absolute entry of the active principal block (at least `2`, the gadget entries). -/
def Kstar (E : Matrix K K ℤ) : ℕ := max 2 (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs)

/-- Hypotheses on the frozen scales `p` (blueprint §2.5.4). -/
structure PHyp (E : Matrix K K ℤ) (p : Fr K R → ℕ) : Prop where
  inj : Function.Injective p
  big : ∀ f, Kstar E < p f
  notSq : ∀ f g, p f ≠ p g ^ 2

/-- The scales: `1` on active indices, `2 p_f` on frozen `f`. -/
def lam (p : Fr K R → ℕ) : I6 K R → ℤ := fun x => match x with
  | Sum.inl _ => 1
  | Sum.inr f => 2 * (p f : ℤ)

/-- Frozen rows and columns scaled by `2 p_f`. -/
def M6s (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ) : Matrix (I6 K R) (I6 K R) ℤ :=
  scale (lam p) (M6 E d)

/-- The final index type: `I6` plus two triangles per frozen index. -/
abbrev I7 (K R : Type*) := I6 K R ⊕ Tri (Fr K R)

/-- The triangle weight `G_f = 4 p_f²`. -/
def Gw (p : Fr K R → ℕ) (f : Fr K R) : ℤ := 4 * (p f : ℤ) ^ 2

/-- The final matrix (Tang §7): scaled, with triangles attached. -/
def M7 (E : Matrix K K ℤ) (p : Fr K R → ℕ) (d : R → K → ℤ) : Matrix (I7 K R) (I7 K R) ℤ :=
  attach (M6s E p d) (Gw p)

omit [DecidableEq K] [Fintype R] [DecidableEq R] in
lemma one_le_p {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hp : PHyp E p) (f : Fr K R) : 3 ≤ p f := by
  have := hp.big f
  have : 2 ≤ Kstar E := le_max_left _ _
  omega

omit [DecidableEq K] [Fintype R] [DecidableEq R] in
lemma lam_pos {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hp : PHyp E p) : ∀ x, 0 < lam p x := by
  intro x; rcases x with x | f
  · simp [lam]
  · have := one_le_p hp f; simp only [lam]; omega

omit [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R] in
lemma lam_inl (p : Fr K R → ℕ) (x : Act K R) : lam p (Sum.inl x) = 1 := rfl

omit [Fintype R] in
lemma M6s_skew {E : Matrix K K ℤ} (hE : EHyp E) (p : Fr K R → ℕ) (d : R → K → ℤ) :
    GIsSkew (M6s E p d) := by
  intro x y; simp only [M6s, scale_apply, M6_skew hE.skew d x y]; ring

omit [Fintype R] in
lemma M6s_even {E : Matrix K K ℤ} (hE : EHyp E) (p : Fr K R → ℕ) (d : R → K → ℤ) (x y : I6 K R) :
    Even (M6s E p d x y) :=
  (M6_even hE.even d x y).mul_left _

omit [Fintype R] in
theorem M7_skew {E : Matrix K K ℤ} (hE : EHyp E) (p : Fr K R → ℕ) (d : R → K → ℤ) :
    GIsSkew (M7 E p d) :=
  attach_skew (M6s_skew hE p d) _

omit [Fintype R] in
/-- Scaling preserves `MutEquivFix` (both directions). -/
theorem mutEquivFix_scale_iff {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hp : PHyp E p)
    (X Y : R → K → ℤ) : MutEquivFix (M6s E p X) (M6s E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y) := by
  have hpos := lam_pos hp
  have hone : ∀ (ks : List (Act K R)), ∀ k ∈ ks.map (Sum.inl : Act K R → I6 K R), lam p k = 1 := by
    intro ks k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    rfl
  have hinv : ∀ (π : Equiv.Perm (Act K R)) (i : I6 K R), lam p ((π.sumCongr 1) i) = lam p i := by
    intro π i; rcases i with x | f <;> rfl
  constructor
  · rintro ⟨ks, π, h⟩
    refine ⟨ks, π, scale_injective (fun i => (hpos i).ne') ?_⟩
    rw [← gmutateSeq_scale hpos (hone ks), ← grelabel_scale (hinv π)]
    exact h
  · rintro ⟨ks, π, h⟩
    refine ⟨ks, π, ?_⟩
    unfold M6s
    rw [gmutateSeq_scale hpos (hone ks), h, grelabel_scale (hinv π)]

/-! ### Row gcds of `M7` -/

section Gcds

variable {E : Matrix K K ℤ} {p : Fr K R → ℕ} (d : R → K → ℤ)

omit [DecidableEq K] in
lemma Kstar_ge (E : Matrix K K ℤ) (s t : K) : |E s t| ≤ (Kstar E : ℤ) := by
  have h1 : (E s t).natAbs ≤ Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs :=
    Finset.le_sup (f := fun q : K × K => (E q.1 q.2).natAbs) (Finset.mem_univ (s, t))
  have h2 : (Finset.univ.sup fun q : K × K => (E q.1 q.2).natAbs) ≤ Kstar E := le_max_right _ _
  have h3 : (|E s t| : ℤ) = ((E s t).natAbs : ℤ) := Int.abs_eq_natAbs _
  rw [h3]
  exact_mod_cast h1.trans h2

omit [DecidableEq K] in
lemma two_le_Kstar (E : Matrix K K ℤ) : (2 : ℤ) ≤ Kstar E := by
  have : 2 ≤ Kstar E := le_max_left _ _
  exact_mod_cast this

lemma gadP_succ (i : Fin 4) : gadP i (i + 1) = 2 := by fin_cases i <;> rfl

/-- (g1) Old active rows have gcd in `(0, K*]`. -/
lemma rowGcd_M7_old_active (hE : EHyp E) (x : Act K R) :
    0 < rowGcd (M7 E p d) (Sum.inl (Sum.inl x)) ∧
      rowGcd (M7 E p d) (Sum.inl (Sum.inl x)) ≤ Kstar E := by
  rcases x with a | g
  · obtain ⟨t, _, ht⟩ : ∃ t ∈ Finset.univ, |E a.1 t| ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by have := hE.budget a.1; omega)
    have hne : M7 E p d (Sum.inl (Sum.inl (Sum.inl a))) (Sum.inl (Sum.inl (Sum.inl (t, false)))) ≠ 0 := by
      simp only [M7, attach_old_old, M6s, scale_apply, lam, M6_kp_kp, B0, sgn_false, mul_one, one_mul]
      exact mul_ne_zero (by cases a.2 <;> simp) (abs_ne_zero.1 ht)
    obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
    refine ⟨h1, h2.trans ?_⟩
    simp only [M7, attach_old_old, M6s, scale_apply, lam, M6_kp_kp, B0, sgn_false, mul_one, one_mul,
      abs_mul]
    have : |sgn a.2| = 1 := by cases a.2 <;> simp
    rw [this, one_mul]
    exact Kstar_ge E a.1 t
  · have hne : M7 E p d (Sum.inl (Sum.inl (Sum.inr g))) (Sum.inl (Sum.inl (Sum.inr (g.1, g.2 + 1)))) = 2 := by
      simp [M7, M6s, lam, gadP_succ]
    have hne' : M7 E p d (Sum.inl (Sum.inl (Sum.inr g))) (Sum.inl (Sum.inl (Sum.inr (g.1, g.2 + 1))))
        ≠ 0 := by rw [hne]; norm_num
    obtain ⟨h1, h2⟩ := rowGcd_pos_le hne'
    refine ⟨h1, h2.trans ?_⟩
    rw [hne]; simpa using two_le_Kstar E

/-- (g2) The row of a frozen index has gcd `4 p_f`. -/
lemma rowGcd_M7_frozen (hE : EHyp E) (f : Fr K R) :
    rowGcd (M7 E p d) (Sum.inl (Sum.inr f)) = 4 * (p f : ℤ) := by
  apply rowGcd_eq_of_dvd (by positivity)
  · intro y
    rcases y with y | t
    · simp only [M7, attach_old_old, M6s, scale_apply, lam]
      obtain ⟨r, hr⟩ := M6_even hE.even d (Sum.inr f) y
      rw [hr]
      exact ⟨lam p y * r, by simp only [lam]; ring⟩
    · simp only [M7, attach_of_tr, att, Gw]
      split_ifs
      · exact ⟨p f, by ring⟩
      · exact ⟨-p f, by ring⟩
      · exact dvd_zero _
  · have hcard : 1 < Fintype.card (Fr K R) := by
      have := hE.card; simp only [Fr, Fintype.card_sum]; omega
    obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card hcard f
    have he : M7 E p d (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl (Sum.inr ((f, g), 0)))) = 4 * p f := by
      simp [M7, M6s, lam, gadRow, gadQf, Ne.symm hg]; ring
    have := rowGcd_dvd (M7 E p d) (Sum.inl (Sum.inr f)) (Sum.inl (Sum.inl (Sum.inr ((f, g), 0))))
    rwa [he] at this

/-- (g3) The row of a triangle vertex at `f` has gcd `4 p_f²`. -/
lemma rowGcd_M7_tri (t : Tri (Fr K R)) : rowGcd (M7 E p d) (Sum.inr t) = Gw p t.1 := by
  apply rowGcd_eq_of_dvd (by unfold Gw; positivity)
  · intro y
    rcases y with (x | f) | t'
    · simp [M7]
    · simp only [M7, attach_tr_of, att]
      split_ifs with h1 h2
      · rw [← h1.1]; exact dvd_neg.2 dvd_rfl
      · rw [← h1.1]; simp
      · simp
    · simp only [M7, attach_tr_tr, triBlock]
      split_ifs
      · exact dvd_mul_right _ _
      · exact dvd_zero _
  · have he : M7 E p d (Sum.inr t) (Sum.inr (t.1, t.2.1, t.2.2 + 1)) = Gw p t.1 := by
      simp [M7, triBlock, cyc3]
    have := rowGcd_dvd (M7 E p d) (Sum.inr t) (Sum.inr (t.1, t.2.1, t.2.2 + 1))
    rwa [he] at this

end Gcds

/-! ### `M7` versus `MutEquivFix` -/

theorem gMutEquiv_M7_iff {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    (X Y : R → K → ℤ) : GMutEquiv (M7 E p X) (M7 E p Y) ↔ MutEquivFix (M6 E X) (M6 E Y) := by
  rw [← mutEquivFix_scale_iff hp]
  have hK2 : (2 : ℤ) ≤ Kstar E := two_le_Kstar E
  have hbig : ∀ f, (Kstar E : ℤ) < p f := fun f => by exact_mod_cast hp.big f
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    -- triangle gcds exceed `K*`
    have htri : ∀ t : Tri (Fr K R), (Kstar E : ℤ) < rowGcd (M7 E p Y) (Sum.inr t) := by
      intro t
      rw [rowGcd_M7_tri]
      have := hbig t.1
      unfold Gw; nlinarith
    have hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y := by
      intro x
      rcases hx : π (Sum.inl x) with y | t
      · exact ⟨y, rfl⟩
      · exfalso
        have e := hg (Sum.inl x)
        rw [hx] at e
        have ht := htri t
        rcases x with a | f
        · have := (rowGcd_M7_old_active (p := p) X hE a).2
          linarith
        · rw [rowGcd_M7_frozen X hE, rowGcd_M7_tri] at e
          apply hp.notSq f t.1
          unfold Gw at e
          exact_mod_cast (by linarith : (p f : ℤ) = (p t.1 : ℤ) ^ 2)
    have hfr : ∀ f, π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f) := by
      intro f
      obtain ⟨y, hy⟩ := hold (Sum.inr f)
      have e := hg (Sum.inl (Sum.inr f))
      rw [hy, rowGcd_M7_frozen X hE] at e
      rcases y with a | f'
      · have := (rowGcd_M7_old_active (p := p) Y hE a).1
        have := (rowGcd_M7_old_active (p := p) Y hE a).2
        have := hbig f
        linarith
      · rw [rowGcd_M7_frozen Y hE] at e
        have : p f = p f' := by exact_mod_cast (by linarith : (p f : ℤ) = p f')
        rw [hy, hp.inj this]
    obtain ⟨ks', π', h'⟩ := unfreeze_forward (M6s_skew hE p X) (M6s_even hE p X)
      (fun f => by have := one_le_p hp f; unfold Gw; nlinarith)
      (fun f => ⟨2 * (p f : ℤ) ^ 2, by unfold Gw; ring⟩) h hold hfr
    exact ⟨ks', π', h'⟩
  · rintro ⟨ks, π, h⟩
    exact unfreeze_backward (Gw p) h

/-! ### The intermediate theorem -/

theorem rowOrbit_iff_gMutEquiv {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    (X Y : R → K → ℤ) : RowOrbit (Dof E) X Y ↔ GMutEquiv (M7 E p X) (M7 E p Y) := by
  rw [gMutEquiv_M7_iff hE hp, mutEquivFix_iff_reach5 hE, reach5_iff_rowOrbit hE]

/-- **Intermediate theorem (Track Q): the row-orbit problem reduces to quiver mutation equivalence.**
No group theory is involved. -/
theorem rowOrbit_iff_mutEquiv {E : Matrix K K ℤ} {p : Fr K R → ℕ} (hE : EHyp E) (hp : PHyp E p)
    {N : ℕ} (e : I7 K R ≃ Fin N) (X Y : R → K → ℤ) :
    RowOrbit (Dof E) X Y ↔ MutEquiv (reindex e e (M7 E p X)) (reindex e e (M7 E p Y)) := by
  rw [mutEquiv_reindex_iff, rowOrbit_iff_gMutEquiv hE hp]

end Tang
