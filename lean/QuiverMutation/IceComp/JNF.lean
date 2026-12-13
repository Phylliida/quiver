import QuiverMutation.IceComp.GroupSide

/-!
# Normal forms in `J` (`ICEC-PROOF.md` Lemma 8.1)

`J = B₀ ∗ ⟨s_d⟩` with `s_d² = 1`, `s_d d s_d = d⁻¹` (`B₀ = G × ℤ^Ω`, `d ∈ D`), presented by the letters
`σ_d = s_d`, `σ'_d = s_d d` and the relators `R_J`. We let `F` act on the set `Ξ` of normal forms
`(b, [(d₁,t₁),…,(d_l,t_l)])` (`b ∈ B₀`; tails `t_j` with `dom(d_j)`-coordinate `0`; no `t_j = 1` followed by
`d_{j+1} = d_j`), meaning `b s_{d₁} t₁ ⋯ s_{d_l} t_l`: `B₀` by left multiplication on `b`, `s_d` by
`s_d (d^n t) w = d^{-n} s_d t w` (cancelling `s_d s_d`). The canonical tail `t = d^{-n} b` (`n = b_{dom d}`)
needs no choice. This action kills `R_J` (`rho2_RJ`, `K_le_ker2`), and a reduced alternating word
`g₀ s_{d₁} g₁ ⋯ s_{d_l} g_l` (no `d_j = d_{j+1}` with `g_j ∈ ⟨d_j⟩`) sends `(1, [])` to a normal form with list of
length `l` (`Wp_len`). Hence such a word with `l ≥ 1` is not in `K = ⟨⟨R_J⟩⟩`, and `B₀ → J` is injective.
-/

namespace IceComp

open QuiverMutation Tang

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- Left multiplication by `d^m`. -/
def lpw (d : DI k) (m : ℤ) (y : YP R) : YP R := lperm (dg R d ^ m) (m • Pi.single (dom d) 1) y

/-- `d^m ∈ B₀`. -/
def dpow (d : DI k) (m : ℤ) : YP R := lpw R d m (1, 0)

/-- The canonical tail `d^{-n} b`, `n = b_{dom d}`. -/
def tl (d : DI k) (b : YP R) : YP R := lpw R d (-(b.2 (dom d))) b

variable {R}

lemma lpw_lpw (d : DI k) (m m' : ℤ) (y : YP R) : lpw R d m (lpw R d m' y) = lpw R d (m + m') y := by
  simp only [lpw, lperm_apply]
  refine Prod.ext ?_ ?_
  · simp only; rw [← mul_assoc, ← zpow_add]
  · simp only; rw [add_assoc, ← add_smul, add_comm m' m]

lemma lpw_zero (d : DI k) (y : YP R) : lpw R d 0 y = y := by
  simp [lpw, lperm_apply]

lemma crd_lpw (d : DI k) (m : ℤ) (y : YP R) : (lpw R d m y).2 (dom d) = y.2 (dom d) + m := by
  simp [lpw, lperm_apply]

lemma tl_crd (d : DI k) (b : YP R) : (tl R d b).2 (dom d) = 0 := by
  rw [tl, crd_lpw]; ring

lemma tl_lpw (d : DI k) (m : ℤ) (y : YP R) : tl R d (lpw R d m y) = tl R d y := by
  rw [tl, tl, crd_lpw, lpw_lpw]; congr 1; ring

lemma lpw_tl (d : DI k) (b : YP R) : lpw R d (b.2 (dom d)) (tl R d b) = b := by
  rw [tl, lpw_lpw, add_neg_cancel, lpw_zero]

lemma tl_eq_one {d : DI k} {b : YP R} (h : tl R d b = (1, 0)) : b = dpow R d (b.2 (dom d)) := by
  rw [← lpw_tl d b, h, dpow, crd_lpw]; simp

lemma tl_dpow (d : DI k) (m : ℤ) : tl R d (dpow R d m) = (1, 0) := by
  rw [dpow, tl_lpw, tl]; simp [lpw, lperm_apply]

lemma crd_dpow (d : DI k) (m : ℤ) : (dpow R d m).2 (dom d) = m := by
  rw [dpow, crd_lpw]; simp

/-- Membership in `⟨d⟩` is invariant under right multiplication by powers of `d`. -/
lemma tl_mul_dpow (d : DI k) (g : YP R) (m : ℤ) :
    tl R d (lperm g.1 g.2 (dpow R d m)) = (1, 0) ↔ tl R d g = (1, 0) := by
  obtain ⟨h, v⟩ := g
  set e : Fin (k + 2) → ℤ := Pi.single (dom d) 1
  set c := v (dom d)
  have hc : (lperm h v (dpow R d m)).2 (dom d) = m + c := by simp [dpow, lpw, lperm_apply, c]
  rw [tl, tl, hc]
  have hL : lpw R d (-(m + c)) (lperm h v (dpow R d m)) =
      (dg R d ^ (-(m + c)) * (h * dg R d ^ m), v + (-c) • e) := by
    simp only [lpw, dpow, lperm_apply, mul_one, zero_add]
    refine Prod.ext rfl ?_
    funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e]; ring
  have hR : lpw R d (-c) (h, v) = (dg R d ^ (-c) * h, v + (-c) • e) := rfl
  rw [hL, hR, Prod.mk.injEq, Prod.mk.injEq]
  have key : dg R d ^ (-(m + c)) * (h * dg R d ^ m) = dg R d ^ (-m) * (dg R d ^ (-c) * h) * dg R d ^ m := by
    group
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    calc dg R d ^ (-c) * h = dg R d ^ m * (dg R d ^ (-m) * (dg R d ^ (-c) * h) * dg R d ^ m) * dg R d ^ (-m) := by
          group
      _ = 1 := by rw [h1]; group
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    rw [h1]; group

variable (R)

/-- Normal-form lists. -/
def NFl : List (DI k × YP R) → Prop
  | [] => True
  | [(d, t)] => t.2 (dom d) = 0
  | (d, t) :: (d', t') :: w => t.2 (dom d) = 0 ∧ ¬ (t = (1, 0) ∧ d = d') ∧ NFl ((d', t') :: w)

open Classical in
/-- The action of `s_d`. -/
noncomputable def sfun (d : DI k) (x : YP R × List (DI k × YP R)) : YP R × List (DI k × YP R) :=
  if tl R d x.1 = (1, 0) ∧ x.2.head?.map Prod.fst = some d then
    (lpw R d (-(x.1.2 (dom d))) (x.2.headD (d, (1, 0))).2, x.2.tail)
  else (dpow R d (-(x.1.2 (dom d))), (d, tl R d x.1) :: x.2)

variable {R}

lemma NFl_tail {d : DI k} {t : YP R} {w : List (DI k × YP R)} (h : NFl R ((d, t) :: w)) : NFl R w := by
  match w, h with
  | [], _ => trivial
  | (_, _) :: _, h => exact h.2.2

lemma NFl_head {d : DI k} {t : YP R} {w : List (DI k × YP R)} (h : NFl R ((d, t) :: w)) : t.2 (dom d) = 0 := by
  match w, h with
  | [], h => exact h
  | (_, _) :: _, h => exact h.1

lemma NFl_cons {d : DI k} {t : YP R} {w : List (DI k × YP R)} (h0 : t.2 (dom d) = 0)
    (h1 : ¬ (t = (1, 0) ∧ w.head?.map Prod.fst = some d)) (hw : NFl R w) : NFl R ((d, t) :: w) := by
  match w, h1, hw with
  | [], _, _ => exact h0
  | (d', t') :: w', h1, hw => exact ⟨h0, fun ⟨a, b⟩ => h1 ⟨a, by simp [b]⟩, hw⟩

lemma NFl_noc {d : DI k} {t : YP R} {w : List (DI k × YP R)} (h : NFl R ((d, t) :: w))
    (hd : (w.head?.map Prod.fst) = some d) : t ≠ (1, 0) := by
  match w, h, hd with
  | (d'', t'') :: w', h, hd =>
    simp at hd; subst hd
    exact fun e => h.2.1 ⟨e, rfl⟩

lemma sfun_c {d : DI k} {b : YP R} (h : tl R d b = (1, 0)) (t1 : YP R) (w : List (DI k × YP R)) :
    sfun R d (b, (d, t1) :: w) = (lpw R d (-(b.2 (dom d))) t1, w) := by
  rw [sfun, if_pos ⟨h, by simp⟩]; rfl

lemma sfun_n {d : DI k} {b : YP R} {w : List (DI k × YP R)}
    (h : ¬ (tl R d b = (1, 0) ∧ w.head?.map Prod.fst = some d)) :
    sfun R d (b, w) = (dpow R d (-(b.2 (dom d))), (d, tl R d b) :: w) := by
  rw [sfun, if_neg h]

/-- `s_d` preserves normal forms. -/
lemma NFl_sfun (d : DI k) {x : YP R × List (DI k × YP R)} (hx : NFl R x.2) : NFl R (sfun R d x).2 := by
  obtain ⟨b, w⟩ := x
  by_cases hc : tl R d b = (1, 0) ∧ w.head?.map Prod.fst = some d
  · obtain ⟨h1, h2⟩ := hc
    match w, hx, h2 with
    | (d', t1) :: w', hx, h2 =>
      simp at h2; subst h2
      rw [sfun_c h1]; exact NFl_tail hx
  · rw [sfun_n hc]
    exact NFl_cons (tl_crd d b) (fun h => hc h) hx

/-- `s_d² = 1` on normal forms. -/
lemma sfun_sfun (d : DI k) {x : YP R × List (DI k × YP R)} (hx : NFl R x.2) : sfun R d (sfun R d x) = x := by
  obtain ⟨b, w⟩ := x
  by_cases hc : tl R d b = (1, 0) ∧ w.head?.map Prod.fst = some d
  · obtain ⟨h1, h2⟩ := hc
    match w, hx, h2 with
    | (d', t1) :: w', hx, h2 =>
      simp at h2; subst h2
      rw [sfun_c h1]
      have h0 := NFl_head hx
      have hcrd : (lpw R d' (-(b.2 (dom d'))) t1).2 (dom d') = -(b.2 (dom d')) := by rw [crd_lpw, h0]; ring
      have htl : tl R d' (lpw R d' (-(b.2 (dom d'))) t1) = t1 := by
        rw [tl_lpw, tl, h0, neg_zero, lpw_zero]
      have hnc : ¬ (tl R d' (lpw R d' (-(b.2 (dom d'))) t1) = (1, 0) ∧ w'.head?.map Prod.fst = some d') := by
        rw [htl]; exact fun ⟨e, hd⟩ => NFl_noc hx hd e
      rw [sfun_n hnc, hcrd, htl, neg_neg, ← tl_eq_one h1]
  · rw [sfun_n hc]
    have hcrd := crd_dpow (R := R) d (-(b.2 (dom d)))
    rw [sfun_c (tl_dpow d _), hcrd, neg_neg, tl, lpw_lpw, add_neg_cancel, lpw_zero]

/-- `s_d L_d s_d = L_d⁻¹` on normal forms. -/
lemma sfun_lp_sfun (d : DI k) {x : YP R × List (DI k × YP R)} (hx : NFl R x.2) :
    sfun R d ((lpw R d 1 (sfun R d x).1, (sfun R d x).2)) = (lpw R d (-1) x.1, x.2) := by
  obtain ⟨b, w⟩ := x
  by_cases hc : tl R d b = (1, 0) ∧ w.head?.map Prod.fst = some d
  · obtain ⟨h1, h2⟩ := hc
    match w, hx, h2 with
    | (d', t1) :: w', hx, h2 =>
      simp at h2; subst h2
      rw [sfun_c h1]
      have h0 := NFl_head hx
      simp only
      rw [lpw_lpw]
      have hcrd : (lpw R d' (1 + -(b.2 (dom d'))) t1).2 (dom d') = 1 + -(b.2 (dom d')) := by
        rw [crd_lpw, h0]; ring
      have htl : tl R d' (lpw R d' (1 + -(b.2 (dom d'))) t1) = t1 := by
        rw [tl_lpw, tl, h0, neg_zero, lpw_zero]
      have hnc : ¬ (tl R d' (lpw R d' (1 + -(b.2 (dom d'))) t1) = (1, 0) ∧ w'.head?.map Prod.fst = some d') := by
        rw [htl]; exact fun ⟨e, hd⟩ => NFl_noc hx hd e
      rw [sfun_n hnc, hcrd, htl]
      have hb := tl_eq_one h1
      refine Prod.ext ?_ rfl
      simp only
      rw [hb, dpow, dpow, lpw_lpw, crd_lpw]; congr 1; simp; ring
  · rw [sfun_n hc]
    simp only
    rw [dpow, lpw_lpw]
    have hcrd : (lpw R d (1 + -(b.2 (dom d))) (1, 0)).2 (dom d) = 1 + -(b.2 (dom d)) := by
      rw [crd_lpw]; simp
    have htl : tl R d (lpw R d (1 + -(b.2 (dom d))) (1, 0)) = (1, 0) := by
      rw [tl_lpw]; simp [tl, lpw, lperm_apply]
    rw [sfun_c htl, hcrd, tl, lpw_lpw]
    congr 2; ring

variable (R)

/-- The set of normal forms. -/
def Xi := {x : YP R × List (DI k × YP R) // NFl R x.2}

/-- `s_d` as a permutation of `Ξ`. -/
noncomputable def Sd2 (d : DI k) : Equiv.Perm (Xi R) :=
  Function.Involutive.toPerm (fun x => ⟨sfun R d x.1, NFl_sfun d x.2⟩) fun x => Subtype.ext (sfun_sfun d x.2)

/-- Left multiplication by `(h, e) ∈ B₀` on `Ξ`. -/
def lpX (h : GP R) (e : Fin (k + 2) → ℤ) : Equiv.Perm (Xi R) where
  toFun x := ⟨(lperm h e x.1.1, x.1.2), x.2⟩
  invFun x := ⟨((lperm h e)⁻¹ x.1.1, x.1.2), x.2⟩
  left_inv x := by
    apply Subtype.ext
    show (((lperm h e)⁻¹ (lperm h e x.1.1)), x.1.2) = x.1
    exact congrArg (fun y => (y, x.1.2)) ((lperm h e).symm_apply_apply x.1.1)
  right_inv x := by
    apply Subtype.ext
    show ((lperm h e ((lperm h e)⁻¹ x.1.1)), x.1.2) = x.1
    exact congrArg (fun y => (y, x.1.2)) ((lperm h e).apply_symm_apply x.1.1)

variable {R}

@[simp] lemma lpX_apply (h : GP R) (e : Fin (k + 2) → ℤ) (x : Xi R) :
    (lpX R h e x).1 = (lperm h e x.1.1, x.1.2) := rfl

lemma Sd2_apply (d : DI k) (x : Xi R) : (Sd2 R d x).1 = sfun R d x.1 := rfl

lemma lpX_mul (h h' : GP R) (e e' : Fin (k + 2) → ℤ) : lpX R h e * lpX R h' e' = lpX R (h * h') (e' + e) := by
  refine Equiv.ext fun x => Subtype.ext ?_
  show (lperm h e (lperm h' e' x.1.1), x.1.2) = (lperm (h * h') (e' + e) x.1.1, x.1.2)
  rw [← lperm_mul]; rfl

lemma lpX_one : lpX R 1 0 = 1 := by
  refine Equiv.ext fun x => Subtype.ext ?_
  show (lperm 1 0 x.1.1, x.1.2) = x.1
  simp [lperm_apply]

variable (R)

/-- `L_d` on `Ξ`. -/
def Ld2 (d : DI k) : Equiv.Perm (Xi R) := lpX R (dg R d) (Pi.single (dom d) 1)

variable {R}

lemma Ld2_apply (d : DI k) (x : Xi R) : (Ld2 R d x).1 = (lpw R d 1 x.1.1, x.1.2) := by
  simp [Ld2, lpw]

lemma Ld2_inv_apply (d : DI k) (x : Xi R) : ((Ld2 R d)⁻¹ x).1 = (lpw R d (-1) x.1.1, x.1.2) := by
  have : lpX R (dg R d)⁻¹ (-Pi.single (dom d) 1) = (Ld2 R d)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [Ld2, lpX_mul, inv_mul_cancel, add_neg_cancel, lpX_one])
  rw [← this]
  show (lperm (dg R d)⁻¹ (-Pi.single (dom d) 1) x.1.1, x.1.2) = _
  simp only [lpw, lperm_apply, zpow_neg, zpow_one, neg_smul, one_smul, sub_eq_add_neg]

lemma Sd2_sq (d : DI k) : Sd2 R d * Sd2 R d = 1 := Equiv.ext fun x => Subtype.ext (sfun_sfun d x.2)

lemma Sd2_Ld2 (d : DI k) : Sd2 R d * Ld2 R d * Sd2 R d = (Ld2 R d)⁻¹ := by
  refine Equiv.ext fun x => Subtype.ext ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Ld2_inv_apply, Sd2_apply, Ld2_apply, Sd2_apply]
  exact sfun_lp_sfun d x.2

lemma SdLd_sq (d : DI k) : (Sd2 R d * Ld2 R d) * (Sd2 R d * Ld2 R d) = 1 := by
  rw [← mul_assoc, Sd2_Ld2, inv_mul_cancel]

variable (R)

/-- Letters on `Ξ`: `σ_d ↦ s_d`, `σ'_d ↦ s_d L_d`. -/
noncomputable def rq2 : Ltr k → Equiv.Perm (Xi R)
  | (d, false) => Sd2 R d
  | (d, true) => Sd2 R d * Ld2 R d

lemma rq2_sq (q : Ltr k) : rq2 R q * rq2 R q = 1 := by
  rcases q with ⟨d, b⟩
  cases b
  · exact Sd2_sq d
  · exact SdLd_sq d

/-- The action `ρ₂ : F → Perm Ξ`. -/
noncomputable def rho2 : FreeGroup (Ltr k) →* Equiv.Perm (Xi R) := FreeGroup.lift (rq2 R)

lemma rho2_dw (d : DI k) : rho2 R (FreeGroup.mk (dw d)) = Ld2 R d := by
  rw [dw, mk_cons, map_mul, show FreeGroup.mk [((d, false), true)] = FreeGroup.of (d, false) from rfl,
    show FreeGroup.mk [((d, true), true)] = FreeGroup.of (d, true) from rfl, rho2, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  show Sd2 R d * (Sd2 R d * Ld2 R d) = Ld2 R d
  rw [← mul_assoc, Sd2_sq, one_mul]

/-- `G` acting on `Ξ`. -/
def gperm2 : GP R →* Equiv.Perm (Xi R) where
  toFun g := lpX R g 0
  map_one' := lpX_one
  map_mul' g g' := by rw [lpX_mul, add_zero]

lemma rho2_alw (i : Fin k) : rho2 R (FreeGroup.mk (alw i)) = gperm2 R (QuotientGroup.mk (FreeGroup.of i)) := by
  rw [alw, mk_append, mk_invA, map_mul, map_inv, rho2_dw, rho2_dw, mul_inv_eq_iff_eq_mul]
  show lpX R (dg R (Sum.inr i)) (Pi.single (dom (Sum.inr i)) 1) =
    lpX R (QuotientGroup.mk (FreeGroup.of i)) 0 *
      lpX R (dg R (Sum.inl (i.addNat 2))) (Pi.single (dom (Sum.inl (i.addNat 2))) 1)
  rw [lpX_mul]; simp [dg, dom]

lemma rho2_iota : (rho2 R).comp (iota k) = (gperm2 R).comp (QuotientGroup.mk' _) :=
  FreeGroup.ext_hom _ _ fun i => by
    simp only [MonoidHom.comp_apply, iota, FreeGroup.lift_apply_of, QuotientGroup.mk'_apply]
    exact rho2_alw R i

lemma rho2_subst (u : WordProblem.Word k) :
    rho2 R (FreeGroup.mk (subst u)) = gperm2 R (QuotientGroup.mk (FreeGroup.mk u)) := by
  rw [mk_subst]
  exact DFunLike.congr_fun (rho2_iota R) _

lemma Ld2_comm (ω : Fin (k + 2)) (d : DI k) : Ld2 R (Sum.inl ω) * Ld2 R d = Ld2 R d * Ld2 R (Sum.inl ω) := by
  simp only [Ld2, lpX_mul, dg, one_mul, mul_one, add_comm]

lemma rho2_RJ {r : LW k} (hr : r ∈ RJ R) : rho2 R (FreeGroup.mk r) = 1 := by
  rcases List.mem_append.1 hr with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
      rw [mk_cons, map_mul, show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, rho2,
        FreeGroup.lift_apply_of]
      exact rq2_sq R q
    · obtain ⟨ω, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 h
      rw [mk_commA, map_mul, map_mul, map_mul, map_inv, map_inv, rho2_dw, rho2_dw, Ld2_comm]
      group
  · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 h
    rw [rho2_subst]
    have : (QuotientGroup.mk (FreeGroup.mk r') : GP R) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨r', hr', rfl⟩)
    rw [this, map_one]

/-- `K = ⟨⟨R_J⟩⟩ ≤ ker ρ₂`. -/
theorem K_le_ker2 : Subgroup.normalClosure (RJset R) ≤ (rho2 R).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨r, hr, rfl⟩
  exact rho2_RJ R hr

/-! ### Reduced alternating words -/

/-- Reduced stacks `[(d_l, g_{l-1}), …, (d_1, g_0)]`: no `d_{j+1} = d_j` with `g_j ∈ ⟨d_j⟩`. -/
def Red2 : List (DI k × YP R) → Prop
  | [] => True
  | [_] => True
  | (d, g) :: (d', g') :: st => ¬ (d = d' ∧ tl R d g = (1, 0)) ∧ Red2 ((d', g') :: st)

/-- The permutation of `g₀ s_{d₁} g₁ ⋯ g_{l-1} s_{d_l}` (stack read from the top). -/
noncomputable def Wp : List (DI k × YP R) → Equiv.Perm (Xi R)
  | [] => 1
  | (d, g) :: st => Wp st * lpX R g.1 g.2 * Sd2 R d

variable {R}

lemma Red2_tail {d : DI k} {g : YP R} {st : List (DI k × YP R)} (h : Red2 R ((d, g) :: st)) : Red2 R st := by
  match st, h with
  | [], _ => trivial
  | (_, _) :: _, h => exact h.2

/-- **Reduced words act with the full list length.** -/
theorem Wp_len : ∀ (st : List (DI k × YP R)), Red2 R st → ∀ ξ : Xi R,
    (∀ d g st', st = (d, g) :: st' → ¬ (tl R d ξ.1.1 = (1, 0) ∧ ξ.1.2.head?.map Prod.fst = some d)) →
    ((Wp R st) ξ).1.2.length = st.length + ξ.1.2.length
  | [], _, ξ, _ => by simp [Wp]
  | (d, g) :: st, hred, ξ, hξ => by
    have hnc := hξ d g st rfl
    set ξ' : Xi R := lpX R g.1 g.2 (Sd2 R d ξ)
    have hξ'1 : ξ'.1 = (lperm g.1 g.2 (dpow R d (-(ξ.1.1.2 (dom d)))), (d, tl R d ξ.1.1) :: ξ.1.2) := by
      simp only [ξ', lpX_apply, Sd2_apply]
      rw [show ξ.1 = (ξ.1.1, ξ.1.2) from rfl, sfun_n hnc]
    have ih := Wp_len st (Red2_tail hred) ξ' (by
      rintro d' g' st' rfl
      rw [hξ'1]
      simp only [List.head?_cons, Option.map_some, Option.some.injEq]
      rintro ⟨h1, rfl⟩
      rw [tl_mul_dpow] at h1
      exact hred.1 ⟨rfl, h1⟩)
    show ((Wp R st * lpX R g.1 g.2 * Sd2 R d) ξ).1.2.length = _
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hξ'1]
    simp; ring

end IceComp
