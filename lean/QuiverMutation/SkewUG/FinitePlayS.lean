import QuiverMutation.SkewUG.RootsG

/-!
# Positive definite plays are short: symmetrizable form (SKEWUG, M4)

Let `C` be a symmetrizable GCM with symmetrizer `e` and `D_e C` positive definite (finite type). Real roots are
`IsRR C` (`RootsG.lean`), `Q = UGFinite.Q (DA C e)`.

* `pairS` (classification-free): for distinct nonnegative real roots `u, v`, write `Q(u,u) = 2 d_u`; then
  `Q(u,v) = a·d_u` with `a = ⟨u^∨, v⟩ ∈ {-3, …, 3}`, and `a = 2` forces `Q(v,v) = 4 d_u`. (Binary-form
  argument: `Q(u,v)² < Q(u,u)·Q(v,v)` unless `u, v` are proportional, and proportional real roots are equal by
  primitivity.)
* `card_leS`: a finite set of nonnegative real roots has at most `(s+1)^8` elements (polynomial method with
  `f_u(w) = ∏_{k ∈ {-3,-2,-1,0,1,3}} (⟨u^∨,w⟩ - k) · (Q(w,w) - 4 d_u)`, of degree `8`).
* `play_lengthS_T`: a numbers-game play with firing matrix `Cᵀ` (`p_k ↦ p_k - c_ik p_i`) has at most `(s+1)^8`
  legal firings (each firing lowers the number of positive roots with positive value by one).
* **`play_lengthS`**: the same for the numbers game of a symmetrizable GCM `A` (`p_k ↦ p_k - a_ki p_i`) with
  `D·A` positive definite, through the transpose `C = Aᵀ` (symmetrizer `e_i = ∏_{j ≠ i} d_j`).
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-! ### Pairings of positive roots -/

/-- If `Q(x,x) Q(y,y) ≤ Q(x,y)²` for a positive definite form, then `Q(x,x) y = Q(x,y) x`. -/
lemma binary (h : SGCM C e) (hpd : PosDefZ (DA C e)) (x y : ι → ℤ)
    (hb : Q (DA C e) x x * Q (DA C e) y y ≤ Q (DA C e) x y ^ 2) :
    Q (DA C e) x x • y = Q (DA C e) x y • x := by
  by_contra hne
  have hz : Q (DA C e) x y • x - Q (DA C e) x x • y ≠ 0 := fun h0 => hne (sub_eq_zero.1 h0).symm
  have hpos := hpd _ hz
  have hxx : 0 ≤ Q (DA C e) x x := by
    by_cases hx : x = 0
    · subst hx; simp [Q]
    · exact (hpd x hx).le
  rw [Q_sub_left', Q_sub_right', Q_sub_right', Q_smul_left', Q_smul_left', Q_smul_left',
    Q_smul_left', Q_smul_right', Q_smul_right', Q_smul_right', Q_smul_right', Q_symm' h y x] at hpos
  nlinarith

lemma exists_pos_coord {v : ι → ℤ} (hv0 : ∀ i, 0 ≤ v i) (hv : v ≠ 0) : ∃ k, 0 < v k := by
  by_contra hc
  push Not at hc
  exact hv (funext fun k => le_antisymm (hc k) (hv0 k))

/-- **Pairings of distinct positive roots in finite type.** -/
theorem pairS (h : SGCM C e) (hpd : PosDefZ (DA C e)) {u v : ι → ℤ} (hu : IsRR C u) (hv : IsRR C v)
    (hu0 : ∀ i, 0 ≤ u i) (hv0 : ∀ i, 0 ≤ v i) (huv : u ≠ v) {du dv : ℤ}
    (hdu : Q (DA C e) u u = 2 * du) (hdv : Q (DA C e) v v = 2 * dv)
    (hdu' : ∀ x, du ∣ Q (DA C e) u x) (hdv' : ∀ x, dv ∣ Q (DA C e) v x) (hdup : 0 < du) (hdvp : 0 < dv) :
    ∃ a : ℤ, Q (DA C e) u v = a * du ∧ -3 ≤ a ∧ a ≤ 3 ∧ (a = 2 → Q (DA C e) v v = 4 * du) := by
  obtain ⟨a, ha⟩ := hdu' v
  obtain ⟨b, hb⟩ := hdv' u
  have hsym : Q (DA C e) v u = Q (DA C e) u v := Q_symm' h v u
  rw [hsym] at hb
  -- strict Cauchy–Schwarz
  have hcs : Q (DA C e) u v ^ 2 < 4 * du * dv := by
    by_contra hc
    push Not at hc
    have h1 := binary h hpd u v (by rw [hdu, hdv]; nlinarith)
    have h2 := binary h hpd v u (by rw [hdu, hdv, hsym]; nlinarith)
    rw [hdu, ha] at h1
    rw [hdv, hsym, hb] at h2
    -- `2 v = a u` and `2 u = b v`
    have e1 : (2 : ℤ) • v = a • u := by
      funext k
      have := congr_fun h1 k
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      have : du * (2 * v k) = du * (a * u k) := by linarith
      exact mul_left_cancel₀ hdup.ne' this
    have e2 : (2 : ℤ) • u = b • v := by
      funext k
      have := congr_fun h2 k
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      have : dv * (2 * u k) = dv * (b * v k) := by linarith
      exact mul_left_cancel₀ hdvp.ne' this
    obtain ⟨k, hk⟩ := exists_pos_coord hv0 (hv.ne_zero h)
    obtain ⟨l, hl⟩ := exists_pos_coord hu0 (hu.ne_zero h)
    have ek := congr_fun e1 k
    have el := congr_fun e2 l
    simp only [Pi.smul_apply, smul_eq_mul] at ek el
    have hapos : 0 < a := by
      by_contra hn; push Not at hn; nlinarith [hu0 k]
    have hbpos : 0 < b := by
      by_contra hn; push Not at hn; nlinarith [hv0 l]
    have hab : a * b = 4 := by
      have ekl := congr_fun e1 l
      simp only [Pi.smul_apply, smul_eq_mul] at ekl
      have : 2 * (2 * u l) = 2 * (b * v l) := by rw [el]
      have : (4 - a * b) * u l = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · omega
    have ha4 : a ≤ 4 := by nlinarith
    interval_cases a
    · -- `a = 1`, `b = 4`: `u = 2 v`
      have hb4 : b = 4 := by omega
      subst hb4
      apply hu.prim h (le_refl 2) v
      funext m
      have := congr_fun e2 m
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
    · -- `a = 2`: `u = v`
      apply huv
      funext m
      have := congr_fun e1 m
      simp only [Pi.smul_apply, smul_eq_mul] at this
      linarith
    · omega
    · -- `a = 4`: `v = 2 u`
      apply hv.prim h (le_refl 2) u
      funext m
      have := congr_fun e1 m
      simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
      linarith
  have hab : du * a * (dv * b) < 4 * du * dv := by rw [← ha, ← hb, ← sq]; exact hcs
  have hab' : a * b < 4 := by
    have e0 : (a * b) * (du * dv) = du * a * (dv * b) := by ring
    have : (a * b) * (du * dv) < 4 * (du * dv) := by linarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  have hsame : du * a = dv * b := by rw [← ha, ← hb]
  refine ⟨a, by rw [ha]; ring, ?_, ?_, fun ha2 => ?_⟩
  · by_contra hn; push Not at hn
    have : b < 0 := by
      by_contra hb0; push Not at hb0; nlinarith
    nlinarith
  · by_contra hn; push Not at hn
    have : 0 < b := by
      by_contra hb0; push Not at hb0; nlinarith
    nlinarith
  · subst ha2
    have hb1 : b = 1 := by
      have : 0 < b := by
        by_contra hb0; push Not at hb0; nlinarith
      omega
    subst hb1
    rw [hdv]; linarith

/-! ### Counting positive roots: the polynomial method -/

section Count

open Pointwise

/-- **Cardinality bound.** A finite set of nonnegative real roots of a finite-type symmetrizable GCM has at
most `(s+1)^8` elements. -/
theorem card_leS (h : SGCM C e) (hpd : PosDefZ (DA C e)) (T : Finset (ι → ℤ))
    (hT : ∀ v ∈ T, IsRR C v ∧ ∀ i, 0 ≤ v i) : T.card ≤ (Fintype.card ι + 1) ^ 8 := by
  classical
  -- the space of polynomial functions of degree `≤ 1` on `T`
  let val : Option ι → (T → ℚ) := fun o w => o.elim 1 fun k => ((w.1 k : ℤ) : ℚ)
  let s : Finset (T → ℚ) := Finset.univ.image val
  let V : Submodule ℚ (T → ℚ) := Submodule.span ℚ (s : Set (T → ℚ))
  have hs : s.card ≤ Fintype.card ι + 1 :=
    Finset.card_image_le.trans (by simp [Fintype.card_option])
  have hval : ∀ o, val o ∈ V := fun o =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem val (Finset.mem_univ o)))
  have hlin : ∀ (c : ι → ℚ) (c0 : ℚ), (fun w : T => ∑ k, c k * ((w.1 k : ℤ) : ℚ) + c0) ∈ V := by
    intro c c0
    have : (fun w : T => ∑ k, c k * ((w.1 k : ℤ) : ℚ) + c0) =
        ∑ k, c k • val (some k) + c0 • val none := by
      funext w
      simp [val, Finset.sum_apply]
    rw [this]
    exact V.add_mem (V.sum_mem fun k _ => V.smul_mem _ (hval _)) (V.smul_mem _ (hval _))
  -- the coroot lengths
  have hlen : ∀ u : T, ∃ k, Q (DA C e) u.1 u.1 = 2 * e k ∧ ∀ x, e k ∣ Q (DA C e) u.1 x :=
    fun u => (hT u.1 u.2).1.len h
  choose kf hkf0 using hlen
  let du : T → ℤ := fun u => e (kf u)
  have hkf : ∀ u : T, Q (DA C e) u.1 u.1 = 2 * du u ∧ ∀ x, du u ∣ Q (DA C e) u.1 x := hkf0
  have hdup : ∀ u, 0 < du u := fun u => h.pos _
  -- the linear form `⟨u^∨, w⟩` and the separating polynomials
  let L : T → T → ℚ := fun u w => (Q (DA C e) u.1 w.1 : ℚ) / du u
  let N2 : T → ℚ := fun w => (Q (DA C e) w.1 w.1 : ℚ)
  let f : T → T → ℚ := fun u w =>
    (L u w + 3) * (L u w + 2) * (L u w + 1) * L u w * (L u w - 1) * (L u w - 3) * (N2 w - 4 * du u)
  have hL : ∀ u (c : ℚ), (fun w => L u w + c) ∈ V := by
    intro u c
    have : (fun w => L u w + c) =
        fun w : T => ∑ k, ((∑ i, u.1 i * DA C e i k : ℤ) : ℚ) / du u * ((w.1 k : ℤ) : ℚ) + c := by
      funext w
      simp only [L, Q]
      push_cast
      congr 1
      simp only [Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this]; exact hlin _ _
  have hN2 : ∀ u, (fun w => N2 w - 4 * du u) ∈ V ^ 2 := by
    intro u
    have : (fun w => N2 w - 4 * du u) =
        ∑ i, val (some i) * (fun w : T => ∑ k, ((DA C e i k : ℤ) : ℚ) * ((w.1 k : ℤ) : ℚ) + 0) +
          (-(4 * (du u : ℚ))) • (val none * val none) := by
      funext w
      simp only [N2, Q, val, Option.elim, Finset.sum_apply, Pi.mul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_zero, mul_one]
      push_cast
      rw [sub_eq_add_neg]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, pow_two]
    exact (V * V).add_mem ((V * V).sum_mem fun i _ => Submodule.mul_mem_mul (hval _) (hlin _ _))
      ((V * V).smul_mem _ (Submodule.mul_mem_mul (hval _) (hval _)))
  have hmul : ∀ {a b : ℕ} {x y : T → ℚ}, x ∈ V ^ a → y ∈ V ^ b → x * y ∈ V ^ (a + b) := by
    intro a b x y hx hy
    rw [pow_add]; exact Submodule.mul_mem_mul hx hy
  have hf : ∀ u, f u ∈ V ^ 8 := by
    intro u
    have h1 : ∀ c : ℚ, (fun w => L u w + c) ∈ V ^ 1 := fun c => by rw [pow_one]; exact hL u c
    have e6 : f u = (fun w => L u w + 3) * (fun w => L u w + 2) * (fun w => L u w + 1) *
        (fun w => L u w + 0) * (fun w => L u w + (-1)) * (fun w => L u w + (-3)) *
        (fun w => N2 w - 4 * du u) := by
      funext w; simp only [f, Pi.mul_apply]; ring
    rw [e6]
    exact hmul (hmul (hmul (hmul (hmul (hmul (h1 3) (h1 2)) (h1 1)) (h1 0)) (h1 (-1))) (h1 (-3))) (hN2 u)
  -- the evaluation matrix is diagonal with nonzero diagonal
  have hdiag : ∀ u, f u u ≠ 0 := by
    intro u
    have hLu : L u u = 2 := by
      simp only [L]; rw [hkf u |>.1]; push_cast
      field_simp [(hdup u).ne']
    have hNu : N2 u = 2 * du u := by simp only [N2]; rw [(hkf u).1]; push_cast; rfl
    simp only [f, hLu, hNu]
    have : (0 : ℚ) < du u := by exact_mod_cast hdup u
    nlinarith
  have hoff : ∀ u v, u ≠ v → f u v = 0 := by
    intro u v huv
    have huv' : u.1 ≠ v.1 := fun h' => huv (Subtype.ext h')
    obtain ⟨a, ha, ha1, ha2, ha3⟩ := pairS h hpd (hT u.1 u.2).1 (hT v.1 v.2).1 (hT u.1 u.2).2
      (hT v.1 v.2).2 huv' (hkf u).1 (hkf v).1 (hkf u).2 (hkf v).2 (hdup u) (hdup v)
    have hLv : L u v = a := by
      simp only [L]; rw [ha]; push_cast; field_simp [(show (du u : ℚ) ≠ 0 by exact_mod_cast (hdup u).ne')]
    simp only [f, hLv]
    interval_cases a
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have h4 := ha3 rfl
      have : N2 v = 4 * du u := by simp only [N2]; rw [h4]; push_cast; ring
      rw [this]; ring
    · norm_num
  -- linear independence in `V ^ 8`
  let g : T → (V ^ 8 : Submodule ℚ (T → ℚ)) := fun u => ⟨f u, hf u⟩
  have hli : LinearIndependent ℚ g := by
    rw [linearIndependent_iff']
    intro t c hc u hu
    have := congr_arg (fun x : (V ^ 8 : Submodule ℚ (T → ℚ)) => (x : T → ℚ) u) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply, g] at this
    rw [Finset.sum_eq_single u (fun v _ hvu => by rw [hoff v u hvu, mul_zero])
      (fun hu' => absurd hu hu')] at this
    exact (mul_eq_zero.1 this).resolve_right (hdiag u)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_coe] at h1
  have h2 : Module.finrank ℚ (V ^ 8 : Submodule ℚ (T → ℚ)) ≤ (s ^ 8).card := by
    have e : (V ^ 8 : Submodule ℚ (T → ℚ)) = Submodule.span ℚ ((s ^ 8 : Finset (T → ℚ)) : Set (T → ℚ)) := by
      rw [Submodule.span_pow, Finset.coe_pow]
    rw [e]
    exact finrank_span_finset_le_card _
  have h3 : (s ^ 8).card ≤ s.card ^ 8 := Finset.card_pow_le
  calc T.card ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ _ := h3
    _ ≤ _ := Nat.pow_le_pow_left hs 8

end Count

/-! ### Each firing lowers the count by one -/

/-- The nonnegative real roots. -/
def Spos (C : Matrix ι ι ℤ) : Set (ι → ℤ) := {v | IsRR C v ∧ ∀ i, 0 ≤ v i}

lemma Spos_finite (h : SGCM C e) (hpd : PosDefZ (DA C e)) : (Spos C).Finite := by
  by_contra hc
  obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hc ((Fintype.card ι + 1) ^ 8 + 1)
  have := card_leS h hpd T (fun v hv => hT hv)
  omega

/-- Firing with `Cᵀ` is dual to the simple reflection of `C`. -/
lemma ev_fire_T (p v : ι → ℤ) (i : ι) : ev (UGCharge.fire C.transpose p i) v = ev p (rr C i v) := by
  simp only [ev, UGCharge.fire, Matrix.transpose_apply, rr_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma e_mem_Spos (i : ι) : UGFinite.e i ∈ Spos C :=
  ⟨IsRR.simple i, fun k => by rw [e_apply]; split_ifs <;> norm_num⟩

lemma rr_mem_Spos (h : SGCM C e) {i : ι} {v : ι → ℤ} (hv : v ∈ Spos C) (hvi : v ≠ UGFinite.e i) :
    rr C i v ∈ Spos C ∧ rr C i v ≠ UGFinite.e i := by
  obtain ⟨hR, hv0⟩ := hv
  have hj : ∃ j, j ≠ i ∧ 0 < v j := by
    by_contra hc
    push Not at hc
    have hvk : ∀ k, k ≠ i → v k = 0 := fun k hk => le_antisymm (hc k hk) (hv0 k)
    have hv_eq : v = v i • UGFinite.e i := by
      funext k; by_cases hk : k = i
      · subst hk; simp [e_apply]
      · simp [e_apply, hk, hvk k hk]
    have hvi0 : v i ≠ 0 := fun h0 => hR.ne_zero h (by rw [hv_eq, h0, zero_smul])
    have hvi1 : 1 ≤ v i := by have := hv0 i; omega
    rcases eq_or_lt_of_le hvi1 with h1 | h1
    · exact hvi (by rw [hv_eq, ← h1, one_smul])
    · exact hR.prim h (by omega) _ hv_eq
  obtain ⟨j, hji, hvj⟩ := hj
  have hR' : IsRR C (rr C i v) := IsRR.refl i hR
  have hpos : 0 < rr C i v j := by rw [rr_apply_ne i v hji]; exact hvj
  have hnn : ∀ k, 0 ≤ rr C i v k := by
    rcases hR'.sign h with h' | h'
    · exact h'
    · exact absurd (h' j) (not_le.2 hpos)
  refine ⟨⟨hR', hnn⟩, fun he => ?_⟩
  have : v = rr C i (UGFinite.e i) := by rw [← he, rr_rr h]
  rw [rr_e h] at this
  have := hv0 i
  rw [‹v = -UGFinite.e i›] at this
  simp [e_apply] at this

/-- The number of nonnegative real roots on which the position functional is positive. -/
noncomputable def NS (h : SGCM C e) (hpd : PosDefZ (DA C e)) (p : ι → ℤ) : ℕ :=
  ((Spos_finite h hpd).toFinset.filter fun v => 0 < ev p v).card

/-- **Each positive firing (with `Cᵀ`) lowers the count by exactly one.** -/
theorem NS_fire (h : SGCM C e) (hpd : PosDefZ (DA C e)) (p : ι → ℤ) {i : ι} (hp : 0 < p i) :
    NS h hpd (UGCharge.fire C.transpose p i) + 1 = NS h hpd p := by
  classical
  set F := (Spos_finite h hpd).toFinset
  have hEq : F.filter (fun v => 0 < ev (UGCharge.fire C.transpose p i) v) =
      ((F.filter fun v => 0 < ev p v).erase (UGFinite.e i)).image (rr C i) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_erase, F, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨hv, hpos⟩
      rw [ev_fire_T] at hpos
      have hvi : v ≠ UGFinite.e i := by
        rintro rfl
        rw [rr_e h] at hpos
        have : ev p (-UGFinite.e i) = -p i := by
          rw [← ev_e p i]; simp [ev, Finset.sum_neg_distrib]
        rw [this] at hpos; linarith
      obtain ⟨hm, hne⟩ := rr_mem_Spos h hv hvi
      exact ⟨rr C i v, ⟨hne, hm, hpos⟩, rr_rr h i v⟩
    · rintro ⟨u, ⟨hui, hu, hpos⟩, rfl⟩
      obtain ⟨hm, -⟩ := rr_mem_Spos h hu hui
      refine ⟨hm, ?_⟩
      rw [ev_fire_T, rr_rr h]; exact hpos
  have hinj : Set.InjOn (rr C i) ↑((F.filter fun v => 0 < ev p v).erase (UGFinite.e i)) :=
    fun a _ b _ hab => by rw [← rr_rr h i a, hab, rr_rr h]
  have hmem : UGFinite.e i ∈ F.filter (fun v => 0 < ev p v) := by
    simp only [Finset.mem_filter, F, Set.Finite.mem_toFinset]
    exact ⟨e_mem_Spos i, by rw [ev_e]; exact hp⟩
  have hcard : (F.filter fun v => 0 < ev (UGCharge.fire C.transpose p i) v).card + 1 =
      (F.filter fun v => 0 < ev p v).card := by
    rw [hEq, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hmem]
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  exact hcard

lemma NS_le (h : SGCM C e) (hpd : PosDefZ (DA C e)) (p : ι → ℤ) :
    NS h hpd p ≤ (Fintype.card ι + 1) ^ 8 := by
  unfold NS
  refine (Finset.card_filter_le _ _).trans (card_leS h hpd _ ?_)
  intro v hv; simpa [Spos] using hv

/-- Plays with firing matrix `Cᵀ` on a finite-type symmetrizable `C` have at most `(s+1)^8` firings. -/
theorem play_lengthS_T (h : SGCM C e) (hpd : PosDefZ (DA C e)) {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hstep : ∀ t < T, p (t + 1) = UGCharge.fire C.transpose (p t) (j t))
    (hleg : ∀ t < T, 0 < p t (j t)) : T ≤ (Fintype.card ι + 1) ^ 8 := by
  have key : ∀ t ≤ T, NS h hpd (p t) + t = NS h hpd (p 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have := NS_fire h hpd (p t) (hleg t (by omega))
      rw [← hstep t (by omega)] at this
      omega
  have h1 := key T le_rfl
  have h2 := NS_le h hpd (p 0)
  omega

/-! ### The transpose -/

variable {A : Matrix ι ι ℤ} {d : ι → ℤ}

/-- The symmetrizer of `Aᵀ`: `e_i = ∏_{j ≠ i} d_j` (so `e_i d_i = ∏ d`). -/
def eT (d : ι → ℤ) (i : ι) : ℤ := ∏ j ∈ Finset.univ.erase i, d j

lemma eT_mul (d : ι → ℤ) (i : ι) : eT d i * d i = ∏ j, d j :=
  Finset.prod_erase_mul _ _ (Finset.mem_univ i)

lemma prod_pos_of (h : SGCM A d) : 0 < ∏ j, d j := Finset.prod_pos fun j _ => h.pos j

lemma sgcm_transpose (h : SGCM A d) : SGCM A.transpose (eT d) where
  diag i := h.diag i
  off i j hij := h.off j i (Ne.symm hij)
  pos i := Finset.prod_pos fun j _ => h.pos j
  sym i j := by
    simp only [Matrix.transpose_apply]
    have hi := h.pos i
    have hj := h.pos j
    have hne : d i * d j ≠ 0 := by positivity
    apply mul_right_cancel₀ hne
    have e1 : eT d i * A j i * (d i * d j) = (eT d i * d i) * (d j * A j i) := by ring
    have e2 : eT d j * A i j * (d i * d j) = (eT d j * d j) * (d i * A i j) := by ring
    rw [e1, e2, eT_mul, eT_mul, h.sym j i]

lemma Q_transpose (x : ι → ℤ) :
    Q (DA A.transpose (eT d)) x x * ∏ j, d j =
      Q (DA A d) (fun i => eT d i * x i) (fun i => eT d i * x i) := by
  unfold Q DA
  simp only [Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← eT_mul d a]; ring

lemma posDef_transpose (h : SGCM A d) (hpd : PosDefZ (DA A d)) : PosDefZ (DA A.transpose (eT d)) := by
  intro x hx
  have hy : (fun i => eT d i * x i) ≠ 0 := by
    intro h0
    apply hx; funext i
    have := congr_fun h0 i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with h1 | h1
    · exact absurd h1 ((sgcm_transpose h).pos i).ne'
    · exact h1
  have h1 := hpd _ hy
  rw [← Q_transpose] at h1
  exact pos_of_mul_pos_left h1 (prod_pos_of h).le

/-- **Positive definite plays are short (symmetrizable).** Let `A` be a symmetrizable GCM with `D·A` positive
definite (finite type). A play of the numbers game of `A` (`p_k ↦ p_k - a_ki p_i`) that fires only positive
positions has at most `(s+1)^8` firings, `s = |ι|`; the bound does not depend on `d`. -/
theorem play_lengthS (h : SGCM A d) (hpd : PosDefZ (DA A d)) {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hstep : ∀ t < T, p (t + 1) = UGCharge.fire A (p t) (j t))
    (hleg : ∀ t < T, 0 < p t (j t)) : T ≤ (Fintype.card ι + 1) ^ 8 :=
  play_lengthS_T (sgcm_transpose h) (posDef_transpose h hpd)
    (by simpa only [Matrix.transpose_transpose] using hstep) hleg

end SkewUG

end QuiverMutation
