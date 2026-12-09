import QuiverMutation.Positivity.IntBasic

/-!
# Zero parts of integral elements are integral

`decomp_int`: an element of `G B S` whose `U_m` are integral up to degree `D` has a decomposition modulo degree `> D`
with integral factors (the leading terms are lifted to the integral ray elements `exp{κ_a Li_a, ·}`).
`zeroPart_int`: hence its zero parts are integral up to degree `D`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ} {B : Mat n} (hB : IsSkew B) {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S)
  (hS0 : (0 : Fin n →₀ ℕ) ∉ S)

include hB hS0 in
/-- Integral lift of a homogeneous leading term supported in `T`. -/
lemma int_part {d D : ℕ} (hdD : d + 1 ≤ D) {k : PS n}
    (hk : ∀ x, coeff x k ≠ 0 → tdeg x = d + 1 ∧ x ∈ geS S tdeg (d + 1))
    (hkI : ∀ x, ∀ m : Wt n, coeff x k * pair m x ∈ ZZ)
    (T : Set (Fin n →₀ ℕ)) (hT : AddClosed T) (hTS : T ⊆ S) :
    ∃ e ∈ G B T hT, e ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) ∧ IntG D e.val ∧
      kap tdeg (d + 1) e.val = restr T k := by
  classical
  have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
  set f : (Fin n →₀ ℕ) → (OpFam n)ˣ := fun a => liU hB a (coeff a k)
  have key : ∀ l : List (Fin n →₀ ℕ), (∀ a ∈ l, a ∈ T ∧ tdeg a = d + 1) →
      (l.map f).prod ∈ G B T hT ∧ (l.map f).prod ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) ∧
        IntG D (l.map f).prod.val ∧
        kap tdeg (d + 1) (l.map f).prod.val = (l.map fun a => coeff a k • ym a).sum := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨(G B _ _).one_mem, (G B _ _).one_mem, intG_one D, ?_⟩
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact kap_eq_zero_of_geS (B := B) hS hd1 (G B _ _).one_mem
    | cons a l ih =>
      intro hl
      obtain ⟨haT, had⟩ := hl a List.mem_cons_self
      obtain ⟨h1, h2, h3, h4⟩ := ih fun x hx => hl x (List.mem_cons_of_mem a hx)
      have ha0 : a ≠ 0 := fun h => hS0 (h ▸ hTS haT)
      have hfa : f a ∈ G B T hT := liU_mem_of hB a _ hT fun t ht => AddClosed.nsmul_mem hT haT t ht
      have hfa' : f a ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := liU_mem_of hB a _ _ fun t ht =>
        ⟨AddClosed.nsmul_mem hS (hTS haT) t ht, by rw [map_nsmul, smul_eq_mul, had]; nlinarith⟩
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      refine ⟨(G B _ _).mul_mem hfa h1, (G B _ _).mul_mem hfa' h2,
        intG_units_mul (mem_G_of_mem_geS hS hfa') (intG_liU hB ha0 _ (hkI a) D) h3, ?_⟩
      rw [Units.val_mul, IsGElt.kap_mul (show IsGElt _ _ _ from hfa') (show IsGElt _ _ _ from h2) geS_ge hd1,
        h4, ← had, kap_liU hB ha0]
  set F := (lowExps n (d + 1)).filter (fun a => a ∈ T ∧ tdeg a = d + 1)
  obtain ⟨h1, h2, h3, h4⟩ := key F.toList fun a ha => (Finset.mem_filter.1 (Finset.mem_toList.1 ha)).2
  refine ⟨_, h1, h2, h3, ?_⟩
  rw [h4, Finset.sum_map_toList]
  ext x
  rw [map_sum, coeff_restr]
  simp only [coeff_smul, ym, coeff_monomial, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases hx : coeff x k = 0
  · simp [hx]
  · obtain ⟨hxd, -⟩ := hk x hx
    by_cases hxT : x ∈ T
    · rw [if_pos (Finset.mem_filter.2 ⟨mem_lowExps.2 hxd.le, hxT, hxd⟩), if_pos hxT]
    · rw [if_neg (fun h => hxT (Finset.mem_filter.1 h).2.1), if_neg hxT]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] (z : Fin n → Γ)

include hB hS0 in
/-- **Integral decomposition modulo degree `> d`** (`d ≤ D`). -/
theorem decomp_int {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) {D : ℕ} (hI : IntG D g.val) :
    ∀ d, d ≤ D → ∃ gp ∈ G B (Spos z S) (hS.pos z), ∃ g0 ∈ G B (Szero z S) (hS.zero z),
      ∃ gm ∈ G B (Sneg z S) (hS.neg z), IntG D gp.val ∧ IntG D g0.val ∧ IntG D gm.val ∧
        (gp * g0 * gm)⁻¹ * g ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have sp : Spos z S ⊆ S := fun _ ha => ha.1
  have s0 : Szero z S ⊆ S := fun _ ha => ha.1
  have sm : Sneg z S ⊆ S := fun _ ha => ha.1
  have hS1 : ∀ x ∈ S, 1 ≤ tdeg x := fun x hx => one_le_tdeg_of_mem hS0 hx
  intro d
  induction d with
  | zero =>
    intro _
    refine ⟨1, (G B _ _).one_mem, 1, (G B _ _).one_mem, 1, (G B _ _).one_mem, intG_one D, intG_one D,
      intG_one D, ?_⟩
    exact geS_one_mem hS (fun x hx => one_le_tdeg_of_mem hS0 hx) (geS_zero_mem hS (by simpa using hg))
  | succ d ih =>
    intro hdD
    obtain ⟨gp, hgp, g0, hg0, gm, hgm, Ip, I0, Im, hr⟩ := ih (by omega)
    have hgpS : gp ∈ G B S hS := mem_G_mono sp hgp
    have hg0S : g0 ∈ G B S hS := mem_G_mono s0 hg0
    have hgmS : gm ∈ G B S hS := mem_G_mono sm hgm
    set r := (gp * g0 * gm)⁻¹ * g
    have hprod : gp * g0 * gm ∈ G B S hS := (G B S hS).mul_mem ((G B S hS).mul_mem hgpS hg0S) hgmS
    have Iprod : IntG D (gp * g0 * gm).val :=
      intG_units_mul ((G B S hS).mul_mem hgpS hg0S) (intG_units_mul hgpS Ip I0) Im
    have Ir : IntG D r.val :=
      intG_units_mul ((G B S hS).inv_mem hprod) (intG_inv hprod Iprod) hI
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    have hSd : ∀ x ∈ geS S tdeg (d + 1), d + 1 ≤ tdeg x := geS_ge
    set k := kap tdeg (d + 1) r.val with hkdef
    have hkc : ∀ x, coeff x k ≠ 0 → tdeg x = d + 1 ∧ x ∈ geS S tdeg (d + 1) :=
      fun x hx => (show IsGElt _ _ _ from hr).coeff_kap_ne_zero hd1 hx
    have hkI : ∀ x, ∀ m : Wt n, coeff x k * pair m x ∈ ZZ := by
      intro x m
      by_cases hx : coeff x k = 0
      · rw [hx, zero_mul]; exact ZZ.zero_mem
      have hxd := (hkc x hx).1
      have h1 := (show IsGElt _ _ _ from hr).hpart_eq_euler_kap hSd hd1 m
      have h2 := congrArg (coeff x) h1
      rw [coeff_hpart, if_pos hxd, coeff_euler] at h2
      rw [mul_comm, ← h2]
      exact Ir m x (by omega)
    obtain ⟨ep, hep, hep', Iep, kep⟩ := int_part hB hS hS0 hdD hkc hkI _ (hS.pos z) sp
    obtain ⟨e0, he0, he0', Ie0, ke0⟩ := int_part hB hS hS0 hdD hkc hkI _ (hS.zero z) s0
    obtain ⟨em, hem, hem', Iem, kem⟩ := int_part hB hS hS0 hdD hkc hkI _ (hS.neg z) sm
    refine ⟨gp * ep, (G B _ _).mul_mem hgp hep, g0 * e0, (G B _ _).mul_mem hg0 he0,
      gm * em, (G B _ _).mul_mem hgm hem, intG_units_mul hgpS Ip Iep, intG_units_mul hg0S I0 Ie0,
      intG_units_mul hgmS Im Iem, ?_⟩
    have hw : g0 * gm ∈ G B S hS := (G B S hS).mul_mem hg0S hgmS
    have hid : (gp * ep * (g0 * e0) * (gm * em))⁻¹ * g =
        em⁻¹ * (gm⁻¹ * e0⁻¹ * gm) * ((g0 * gm)⁻¹ * ep⁻¹ * (g0 * gm)) * r := by
      simp only [r]; group
    rw [hid]
    have m1 := (G B _ _).inv_mem hem'
    have m2 := conj_mem_geS hS hgmS ((G B _ _).inv_mem he0')
    have m3 := conj_mem_geS hS hw ((G B _ _).inv_mem hep')
    have hall := (G B _ _).mul_mem ((G B _ _).mul_mem ((G B _ _).mul_mem m1 m2) m3) hr
    have hk0 : kap tdeg (d + 1) (em⁻¹ * (gm⁻¹ * e0⁻¹ * gm) * ((g0 * gm)⁻¹ * ep⁻¹ * (g0 * gm)) * r).val
        = 0 := by
      rw [Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem ((G B _ _).mul_mem m1 m2) m3) hr hSd hd1,
        Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem m1 m2) m3 hSd hd1,
        Units.val_mul, IsGElt.kap_mul m1 m2 hSd hd1, kap_inv hSd hd1 hem']
      have c2 : kap tdeg (d + 1) (gm⁻¹ * e0⁻¹ * gm).val = -kap tdeg (d + 1) e0.val := by
        rw [Units.val_mul, Units.val_mul,
          IsGElt.kap_conj (show IsGElt _ _ _ from (G B _ _).inv_mem he0') hSd hd1
            ((G B S hS).inv_mem hgmS) hgmS hS1 (fun m F => inv_val_apply gm m F), kap_inv hSd hd1 he0']
      have c3 : kap tdeg (d + 1) ((g0 * gm)⁻¹ * ep⁻¹ * (g0 * gm)).val = -kap tdeg (d + 1) ep.val := by
        rw [Units.val_mul, Units.val_mul,
          IsGElt.kap_conj (show IsGElt _ _ _ from (G B _ _).inv_mem hep') hSd hd1
            ((G B S hS).inv_mem hw) hw hS1 (fun m F => inv_val_apply (g0 * gm) m F),
          kap_inv hSd hd1 hep']
      rw [c2, c3, kep, ke0, kem, ← hkdef]
      ext x
      simp only [map_add, map_neg, coeff_restr, map_zero]
      by_cases hx : coeff x k = 0
      · simp [hx]
      · have hxS := (hkc x hx).2.1
        rcases lt_trichotomy (zval z x) 0 with h1 | h1 | h1
        · have a1 : x ∉ Spos z S := fun h => absurd h.2 (not_lt.2 h1.le)
          have a2 : x ∉ Szero z S := fun h => absurd h.2 h1.ne
          have a3 : x ∈ Sneg z S := ⟨hxS, h1⟩
          simp [a1, a2, a3]
        · have a1 : x ∉ Spos z S := fun h => absurd h.2 (by rw [h1]; exact lt_irrefl 0)
          have a2 : x ∈ Szero z S := ⟨hxS, h1⟩
          have a3 : x ∉ Sneg z S := fun h => absurd h.2 (by rw [h1]; exact lt_irrefl 0)
          simp [a1, a2, a3]
        · have a1 : x ∈ Spos z S := ⟨hxS, h1⟩
          have a2 : x ∉ Szero z S := fun h => absurd h.2 h1.ne'
          have a3 : x ∉ Sneg z S := fun h => absurd h.2 (not_lt.2 h1.le)
          simp [a1, a2, a3]
    have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from hall) hSd hd1 hk0
    exact this.mono (geS_geS_sub S tdeg (d + 1) (d + 2))

include hB hS0 in
/-- **Zero parts of integral elements are integral.** -/
theorem zeroPart_int {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) {D : ℕ} (hI : IntG D g.val) :
    IntG D (zeroPart B S hS z g).val := by
  obtain ⟨p, hp, q, hq, s, hs, -, Iq, -, hr⟩ := decomp_int hB hS hS0 z hg hI D le_rfl
  obtain ⟨hx, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart hS hS0 hB z hg
  have hu : (gp * zeroPart B S hS z g * gm)⁻¹ * (p * q * s) ∈ G B (geS S tdeg (D + 1)) (hS.geS _ _) := by
    rw [← e]
    have := (G B _ _).inv_mem hr
    rwa [show ((p * q * s)⁻¹ * g)⁻¹ = g⁻¹ * (p * q * s) by group] at this
  have h := (decomp_unique_mod hS hS0 z hgp hx hgm hp hq hs (D + 1) hu).2.1
  have h' : (zeroPart B S hS z g)⁻¹ * q ∈ G B (geS S tdeg (D + 1)) (hS.geS _ _) :=
    G_mono _ _ (fun a (ha : a ∈ geS (Szero z S) tdeg (D + 1)) => (⟨ha.1.1, ha.2⟩ : a ∈ geS S tdeg (D + 1))) h
  have hE := (mem_geS_iff_eqUpTo hS (mem_G_mono (fun _ h => h.1) hx) (mem_G_mono (fun _ h => h.1) hq) D).1 h'
  intro m a ha
  rw [hE m a ha]
  exact Iq m a ha

end QuiverMutation.Positivity
