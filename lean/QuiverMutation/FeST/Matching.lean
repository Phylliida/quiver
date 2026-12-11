import QuiverMutation.FeST.Orient

/-!
# No diamonds in MND quivers (SURF5d): the condition `LocCrit.matching`

A diamond is an arrow `v — w` with two common neighbours `c ≠ c'`.  By `MND.no_K4`, `c ≁ c'`; by `MND.orient`
both triangles are oriented, say `v → w`, `w → c → v`, `w → c' → v`.  The mutation `T = μ_v S` has the claw
`{w, c, c'}` at `v`.  The claw lemma only needs the deletions `T ∖ y`, `y ∉ {v, w, c, c'}` (`claw_of`), which are
mutations of `S ∖ y`; it yields an exact pair in `T`:
* `c, c'` twins in `T` ⇒ twins in `S`, excluded by `MND.no_exact`;
* `w, c` (or `w, c'`) anti-twins in `T`: then in `T ∖ v` both `w` and `c` are leaves at the second in-neighbour
  `e` of `w` (or isolated), so `T ∖ v` is decomposable (`leaves_dec`); hence `T` is MND and `MND.no_exact T`
  excludes the anti-twins.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

/-- **Claw lemma** (`MND.claw`) under weaker hypotheses: only the deletions of vertices outside the claw need to
be decomposable. -/
theorem claw_of {S : Matrix V V ℤ} (hskew : ∀ u w, S w u = -S u w) (h8 : 8 ≤ Fintype.card V)
    {v a b c : V}
    (hdec : ∀ y, y ≠ v → y ≠ a → y ≠ b → y ≠ c →
      Decomposable (S.submatrix (Subtype.val : {x // x ≠ y} → V) Subtype.val))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (ha : S v a ≠ 0) (hb : S v b ≠ 0) (hc : S v c ≠ 0) (h0ab : S a b = 0) (h0bc : S b c = 0) (h0ac : S a c = 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (Exact S a b e ∨ Exact S b c e ∨ Exact S a c e) := by
  have diag : ∀ x, S x x = 0 := fun x => by have := hskew x x; omega
  have symm_ne : ∀ {x y : V}, S x y ≠ 0 → S y x ≠ 0 := fun hxy => by rw [hskew]; exact neg_ne_zero.2 hxy
  have hva : v ≠ a := fun e => by rw [e, diag] at ha; exact ha rfl
  have hvb : v ≠ b := fun e => by rw [e, diag] at hb; exact hb rfl
  have hvc : v ≠ c := fun e => by rw [e, diag] at hc; exact hc rfl
  have hs : ({v, a, b, c} : Finset V).card + 3 ≤ Fintype.card V := by
    have := Finset.card_le_four (a := v) (b := a) (c := b) (d := c); omega
  obtain ⟨y1, y2, y3, h12, h13, h23, n1, n2, n3⟩ := exists_three_outside _ hs
  have hya : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → y ≠ a ∧ y ≠ b ∧ y ≠ c ∧ y ≠ v := by
    intro y hy
    have hy' : y ∉ ({v, a, b, c} : Finset V) := by rcases hy with rfl | rfl | rfl <;> assumption
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy'
    exact ⟨hy'.2.1, hy'.2.2.1, hy'.2.2.2, hy'.1⟩
  have key : ∀ y, (y = y1 ∨ y = y2 ∨ y = y3) → ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (RelOff S a b y e ∨ RelOff S b c y e ∨ RelOff S a c y e) := by
    intro y hy
    obtain ⟨hya', hyb, hyc, hyv⟩ := hya y hy
    obtain ⟨Φ, hΦ, -⟩ := exists_fibSys_off y (hdec y hyv hya' hyb hyc)
    obtain ⟨ja, hva', haj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hya')]; exact ha)
    obtain ⟨jb, hvb', hbj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hyb)]; exact hb)
    obtain ⟨jc, hvc', hcj⟩ := Φ.exists_at_of_ne (by rw [hΦ _ _ (Ne.symm hyv) (Ne.symm hyc)]; exact hc)
    rcases Φ.at_two hva' hvb' hvc' with e | e | e
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hya') (Ne.symm hyb) hab haj hbj h0ab
      exact ⟨ε, hε, Or.inl r⟩
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hya') (Ne.symm hyc) hac haj hcj h0ac
      exact ⟨ε, hε, Or.inr (Or.inr r)⟩
    · subst e
      obtain ⟨ε, hε, r⟩ := relOff_of_tri Φ hΦ (Ne.symm hyb) (Ne.symm hyc) hbc hbj hcj h0bc
      exact ⟨ε, hε, Or.inr (Or.inl r)⟩
  exact triple hab hbc hac h12 h13 h23 hya hva hvb hvc (symm_ne ha) (symm_ne hb) (symm_ne hc) key

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- The anti-twin case of a diamond: `w, c` exact anti-twins in `μ_v S` is impossible. -/
lemma diamond_anti {v w c c' : V} (hvw : S v w = 1) (hwc : S w c = 1) (hcv : S c v = 1)
    (hwc' : S w c' = 1) (hc'v : S c' v = 1) (hne : c ≠ c') {e : ℤ}
    (hex : Exact (Tang.gmutate v S) w c e) : False := by
  have hvw' : v ≠ w := h.ne_of_ne (by rw [hvw]; norm_num)
  have hwc0 : w ≠ c := h.ne_of_ne (by rw [hwc]; norm_num)
  have hcv0 : c ≠ v := h.ne_of_ne (by rw [hcv]; norm_num)
  have hwc'0 : w ≠ c' := h.ne_of_ne (by rw [hwc']; norm_num)
  have hc'v0 : c' ≠ v := h.ne_of_ne (by rw [hc'v]; norm_num)
  have hwv : S w v = -1 := by rw [h.skew, hvw]
  have hvc : S v c = -1 := by rw [h.skew, hcv]
  have hvc' : S v c' = -1 := by rw [h.skew, hc'v]
  set T := Tang.gmutate v S with hT
  -- the sign
  have he : e = -1 := by
    have := hex.2 v hvw' hcv0.symm
    simp only [hT, Tang.gmutate_apply_right, hwv, hcv] at this
    omega
  subst he
  -- no third in-neighbour of `v`
  have in_v : ∀ y, y ≠ c → y ≠ c' → S y v ≤ 0 := by
    intro y hyc hyc'
    by_contra hpos; push Not at hpos
    exact h.in_le_two hne (Ne.symm hyc') (Ne.symm hyc) (by rw [hcv]; norm_num) (by rw [hc'v]; norm_num) hpos
  -- the row of `w` in `T` off `v`
  have Tw : ∀ y, y ≠ v → y ≠ c → y ≠ c' → T w y = S w y := by
    intro y hyv hyc hyc'
    rw [hT, h.mut_val v w y (Ne.symm hvw') hyv, hwv]
    have h1 := in_v y hyc hyc'
    rw [h.skew v y] at h1
    have h2 : max (-S v y) 0 = 0 := max_eq_right h1
    simp [Tang.corr, QuiverMutation.pos, h2]
  -- `w` has at most one neighbour in `T ∖ v`
  have Tw_nb : ∀ y y', y ≠ v → y' ≠ v → T w y ≠ 0 → T w y' ≠ 0 → y = y' := by
    intro y y' hyv hy'v hy hy'
    have nc : ∀ x, x ≠ v → T w x ≠ 0 → x ≠ c ∧ x ≠ c' := by
      intro x hxv hx
      refine ⟨fun e => hx (e ▸ hex.1.1), fun e => hx ?_⟩
      rw [e, hT, h.mut_val v w c' (Ne.symm hvw') hc'v0, hwv, hvc', hwc']
      simp [Tang.corr, QuiverMutation.pos]
    obtain ⟨hyc, hyc'⟩ := nc y hyv hy
    obtain ⟨hy'c, hy'c'⟩ := nc y' hy'v hy'
    rw [Tw y hyv hyc hyc'] at hy
    rw [Tw y' hy'v hy'c hy'c'] at hy'
    have neg : ∀ x, x ≠ c → x ≠ c' → S w x ≠ 0 → S x w > 0 := by
      intro x hxc hxc' hx
      rcases h.simple w x with e | e | e
      · exact absurd e hx
      · exfalso
        exact h.out_le_two hne (Ne.symm hxc') (Ne.symm hxc) (by rw [h.skew, hwc]; norm_num)
          (by rw [h.skew, hwc']; norm_num) (by rw [h.skew, e]; norm_num)
      · rw [h.skew, e]; norm_num
    by_contra hyy
    have hyw : y ≠ w := fun e => by rw [e, h.diag] at hy; exact hy rfl
    have hy'w : y' ≠ w := fun e => by rw [e, h.diag] at hy'; exact hy' rfl
    exact h.in_le_two hyy hy'v hyv (neg y hyc hyc' hy) (neg y' hy'c hy'c' hy')
      (by rw [hvw]; norm_num)
  have hTv : Decomposable (T.submatrix (Subtype.val : {x // x ≠ v} → V) Subtype.val) := by
    by_contra hnd
    set M := T.submatrix (Subtype.val : {x // x ≠ v} → V) Subtype.val with hM
    have hMskew : ∀ u x, M x u = -M u x := fun u x => gmutate_skew h.skew v u.1 x.1
    have hmin : ∀ u, Decomposable (M.submatrix (Subtype.val : {x // x ≠ u} → {x // x ≠ v}) Subtype.val) := by
      intro u
      have hu : v ≠ u.1 := fun e => u.2 e.symm
      let em : {x : {y // y ≠ v} // x ≠ u} ↪ {y // y ≠ u.1} :=
        ⟨fun x => ⟨x.1.1, fun hx => x.2 (Subtype.ext hx)⟩, fun x y hxy => by
          have : x.1.1 = y.1.1 := by simpa using congrArg (fun q : {y // y ≠ u.1} => q.1) hxy
          exact Subtype.ext (Subtype.ext this)⟩
      exact (h.mut_del hu).submatrix em
    have hconn : QConn M := MinNonDec.qconn hMskew ⟨hnd, hmin⟩
    have h8 := h.card8
    have hcard : 7 ≤ Fintype.card {x // x ≠ v} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    set w' : {x // x ≠ v} := ⟨w, Ne.symm hvw'⟩
    set c₁ : {x // x ≠ v} := ⟨c, hcv0⟩
    by_cases hz : ∃ z0, z0 ≠ v ∧ T w z0 ≠ 0
    · obtain ⟨z0, hz0v, hz0⟩ := hz
      have hz0w : z0 ≠ w := fun e => by rw [e] at hz0; rw [hT, Tang.gmutate_apply_of_ne (Ne.symm hvw')
        (Ne.symm hvw'), h.diag] at hz0; simp [Tang.corr, QuiverMutation.pos, hwv, hvw] at hz0
      have hz0c : z0 ≠ c := fun e => hz0 (e ▸ hex.1.1)
      set z : {x // x ≠ v} := ⟨z0, hz0v⟩
      -- `z0` is not adjacent to `v` (else an acyclic triangle `v → z0 → w`, `v → w`)
      have hvz : S v z0 = 0 := by
        have hc' : z0 ≠ c' := fun e => by
          rw [e, hT, h.mut_val v w c' (Ne.symm hvw') hc'v0, hwv, hvc', hwc'] at hz0
          simp [Tang.corr, QuiverMutation.pos] at hz0
        have hSw := Tw z0 hz0v hz0c hc'
        rw [hSw] at hz0
        by_contra hv0
        have hle := in_v z0 hz0c hc'
        have hvz1 : S v z0 = 1 := by
          rcases h.simple v z0 with e | e | e
          · exact absurd e hv0
          · exact e
          · rw [h.skew, e] at hle; norm_num at hle
        have hz0w1 : S z0 w = 1 := by
          rcases h.simple z0 w with e | e | e
          · rw [h.skew, e] at hz0; norm_num at hz0
          · exact e
          · exfalso
            exact h.out_le_two hne (Ne.symm hc') (Ne.symm hz0c) (by rw [h.skew, hwc]; norm_num)
              (by rw [h.skew, hwc']; norm_num) (by rw [e]; norm_num)
        exact h.no_acyc hvz1 hz0w1 hvw
      have Tz : ∀ x, x ≠ v → T x z0 = S x z0 := by
        intro x hx; rw [hT, h.mut_val v x z0 hx hz0v, hvz]; simp
      refine hnd (leaves_dec (p := w') (q := c₁) (z := z) hMskew hmin hconn hcard
        (fun e => hwc0 (congrArg Subtype.val e)) (fun e => hz0w (congrArg Subtype.val e).symm)
        (fun e => hz0c (congrArg Subtype.val e).symm) ?_ ?_ ?_)
      · intro x hx
        exact Subtype.ext (Tw_nb x.1 z0 x.2 hz0v hx hz0)
      · intro x hx
        have hxc : x.1 ≠ c := fun e => by
          apply hx; rw [show x = c₁ from Subtype.ext e]; have := hMskew c₁ c₁; omega
        have hxw : x.1 ≠ w := fun e => hx (by show T c x.1 = 0; rw [e]; exact hex.1.2)
        have := hex.2 x.1 hxw hxc
        refine Subtype.ext (Tw_nb x.1 z0 x.2 hz0v ?_ hz0)
        rw [this]; exact mul_ne_zero (by norm_num) hx
      · intro x1 x2 x3 x4 x5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 n1 n2 n3 n4 n5
        have ne : ∀ {x y : {x // x ≠ v}}, x ≠ y → x.1 ≠ y.1 := fun hxy e => hxy (Subtype.ext e)
        have nb : ∀ x : {x // x ≠ v}, M x z ≠ 0 → S x.1 z0 ≠ 0 := fun x hx => by
          rw [← Tz x.1 x.2]; exact hx
        exact h.val_le_four (ne h12) (ne h13) (ne h14) (ne h15) (ne h23) (ne h24) (ne h25) (ne h34) (ne h35)
          (ne h45) (nb _ n1) (nb _ n2) (nb _ n3) (nb _ n4) (nb _ n5)
    · push Not at hz
      refine hconn.closed (· = w') (x := c₁) rfl (fun e => hwc0 (congrArg Subtype.val e).symm)
        (fun y x hy hx => ?_)
      rw [hy]; exact hz x.1 x.2
  exact (h.of_mut hTv).no_exact (Or.inr rfl) hwc0 hex

/-- **No diamond with two oriented triangles**: `v → w`, `w → c → v`, `w → c' → v`, `c ≁ c'`. -/
theorem no_diamond {v w c c' : V} (hvw : S v w = 1) (hwc : S w c = 1) (hcv : S c v = 1)
    (hwc' : S w c' = 1) (hc'v : S c' v = 1) (hcc : S c c' = 0) (hne : c ≠ c') : False := by
  have hvw' : v ≠ w := h.ne_of_ne (by rw [hvw]; norm_num)
  have hwc0 : w ≠ c := h.ne_of_ne (by rw [hwc]; norm_num)
  have hcv0 : c ≠ v := h.ne_of_ne (by rw [hcv]; norm_num)
  have hwc'0 : w ≠ c' := h.ne_of_ne (by rw [hwc']; norm_num)
  have hc'v0 : c' ≠ v := h.ne_of_ne (by rw [hc'v]; norm_num)
  have hwv : S w v = -1 := by rw [h.skew, hvw]
  have hvc : S v c = -1 := by rw [h.skew, hcv]
  have hvc' : S v c' = -1 := by rw [h.skew, hc'v]
  set T := Tang.gmutate v S with hT
  have Tvw : T v w ≠ 0 := by rw [hT, Tang.gmutate_apply_left, hvw]; norm_num
  have Tvc : T v c ≠ 0 := by rw [hT, Tang.gmutate_apply_left, hvc]; norm_num
  have Tvc' : T v c' ≠ 0 := by rw [hT, Tang.gmutate_apply_left, hvc']; norm_num
  have Twc : T w c = 0 := by
    rw [hT, h.mut_val v w c (Ne.symm hvw') hcv0, hwv, hvc, hwc]; simp [Tang.corr, QuiverMutation.pos]
  have Twc' : T w c' = 0 := by
    rw [hT, h.mut_val v w c' (Ne.symm hvw') hc'v0, hwv, hvc', hwc']; simp [Tang.corr, QuiverMutation.pos]
  have Tcc : T c c' = 0 := by
    rw [hT, h.mut_val v c c' hcv0 hc'v0, hcv, hvc', hcc]; simp [Tang.corr, QuiverMutation.pos]
  obtain ⟨e, he, hx⟩ := claw_of (gmutate_skew h.skew v) h.card8 (v := v) (a := w) (b := c) (c := c')
    (fun y hyv _ _ _ => h.mut_del (Ne.symm hyv)) hwc0 hne hwc'0 Tvw Tvc Tvc' Twc Tcc Twc'
  rcases hx with hx | hx | hx
  · exact h.diamond_anti hvw hwc hcv hwc' hc'v hne hx
  · -- twins in `T` are twins in `S`
    have he1 : e = 1 := by
      have := hx.2 v hcv0.symm hc'v0.symm
      simp only [hT, Tang.gmutate_apply_right, hcv, hc'v] at this
      omega
    subst he1
    refine h.no_exact (Or.inl rfl) hne ⟨⟨hcc, by rw [h.skew, hcc, neg_zero]⟩, fun z hzc hzc' => ?_⟩
    by_cases hzv : z = v
    · rw [hzv, hcv, hc'v]; norm_num
    have := hx.2 z hzc hzc'
    simp only [hT] at this
    rw [h.mut_val v c z hcv0 hzv, h.mut_val v c' z hc'v0 hzv, hcv, hc'v] at this
    linarith
  · exact h.diamond_anti hvw hwc' hc'v hwc hcv (Ne.symm hne) hx

/-- **`LocCrit.matching`**: no arrow of an MND quiver has two distinct common neighbours. -/
theorem matching (v w c c' : V) (hvw : S v w ≠ 0) (hvc : S v c ≠ 0) (hvc' : S v c' ≠ 0) (hwc : S w c ≠ 0)
    (hwc' : S w c' ≠ 0) : c = c' := by
  by_contra hne
  have pm : ∀ x y, S x y ≠ 0 → S x y = 1 ∨ S x y = -1 := fun x y hxy => by
    rcases h.simple x y with e | e | e
    · exact absurd e hxy
    · exact Or.inl e
    · exact Or.inr e
  have hcc : S c c' = 0 := by
    by_contra hcc
    have hvw0 := h.ne_of_ne hvw
    have hvc0 := h.ne_of_ne hvc
    have hvc'0 := h.ne_of_ne hvc'
    have hwc0 := h.ne_of_ne hwc
    have hwc'0 := h.ne_of_ne hwc'
    refine h.no_K4 hvw0 hvc0 hvc'0 hwc0 hwc'0 hne ?_
    intro x y hx hy hxy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hxy
      | exact pm _ _ (by assumption)
      | exact pm _ _ (h.symm_ne (by assumption))
  have o1 := h.orient v w c hvw hwc (h.symm_ne hvc)
  have o2 := h.orient w c v hwc (h.symm_ne hvc) hvw
  have o3 := h.orient v w c' hvw hwc' (h.symm_ne hvc')
  have o4 := h.orient w c' v hwc' (h.symm_ne hvc') hvw
  rcases pm v w hvw with e | e
  · exact h.no_diamond e (by rw [← o1, e]) (by rw [← o2, ← o1, e]) (by rw [← o3, e])
      (by rw [← o4, ← o3, e]) hcc hne
  · have ewv : S w v = 1 := by rw [h.skew, e]; norm_num
    have k1 := h.skew c v; have k2 := h.skew w c; have k3 := h.skew c' v; have k4 := h.skew w c'
    exact h.no_diamond ewv (by rw [k1, ← o2, ← o1, e]; norm_num) (by rw [k2, ← o1, e]; norm_num)
      (by rw [k3, ← o4, ← o3, e]; norm_num) (by rw [k4, ← o3, e]; norm_num) hcc hne

end MND

end QuiverMutation.FeST
