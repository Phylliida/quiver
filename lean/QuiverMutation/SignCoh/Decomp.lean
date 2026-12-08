import QuiverMutation.SignCoh.Complete

/-!
# Decomposition at a functional (MI.md §B)

For an additive functional `z : ℤⁿ → Γ` (`Γ` a linearly ordered abelian group), `S` splits as
`S⁺ ⊔ S⁰ ⊔ S⁻` according to the sign of `z`, and every `g ∈ G B S` factors uniquely as `g = g₊ g₀ g₋` with
`g₊ ∈ G B S⁺`, `g₀ ∈ G B S⁰`, `g₋ ∈ G B S⁻` (`decomp_exists`, `decomp_unique`). Order by order with `κ`.
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ} {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The value of a functional on an exponent vector. -/
def zval (z : Fin n → Γ) (a : Fin n →₀ ℕ) : Γ := ∑ i, a i • z i

lemma zval_add (z : Fin n → Γ) (a b : Fin n →₀ ℕ) : zval z (a + b) = zval z a + zval z b := by
  simp [zval, add_nsmul, sum_add_distrib]

@[simp] lemma zval_zero (z : Fin n → Γ) : zval z 0 = 0 := by simp [zval]

/-- The three parts of `S`. -/
def Spos (z : Fin n → Γ) (S : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {a | a ∈ S ∧ 0 < zval z a}
def Szero (z : Fin n → Γ) (S : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {a | a ∈ S ∧ zval z a = 0}
def Sneg (z : Fin n → Γ) (S : Set (Fin n →₀ ℕ)) : Set (Fin n →₀ ℕ) := {a | a ∈ S ∧ zval z a < 0}

variable {S : Set (Fin n →₀ ℕ)}

lemma AddClosed.pos (hS : AddClosed S) (z : Fin n → Γ) : AddClosed (Spos z S) := fun a b ha hb =>
  ⟨hS a b ha.1 hb.1, by rw [zval_add]; exact add_pos ha.2 hb.2⟩

lemma AddClosed.zero (hS : AddClosed S) (z : Fin n → Γ) : AddClosed (Szero z S) := fun a b ha hb =>
  ⟨hS a b ha.1 hb.1, by rw [zval_add, ha.2, hb.2, add_zero]⟩

lemma AddClosed.neg (hS : AddClosed S) (z : Fin n → Γ) : AddClosed (Sneg z S) := fun a b ha hb =>
  ⟨hS a b ha.1 hb.1, by rw [zval_add]; exact add_neg ha.2 hb.2⟩

lemma geS_mono {T T' : Set (Fin n →₀ ℕ)} (h : T ⊆ T') (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) :
    geS T f d ⊆ geS T' f d := fun _ ha => ⟨h ha.1, ha.2⟩

lemma geS_geS_sub (T : Set (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) →+ ℕ) (d e : ℕ) :
    geS (geS T f d) f e ⊆ geS T f e := fun _ ha => ⟨ha.1.1, ha.2⟩

lemma geS_zero_eq (T : Set (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) →+ ℕ) : geS T f 0 = T := by
  ext a; simp [geS]

lemma geS_one_eq (hS0 : (0 : Fin n →₀ ℕ) ∉ S) {T : Set (Fin n →₀ ℕ)} (hT : T ⊆ S) :
    geS T tdeg 1 = T := by
  ext a
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_contra hlt
  have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
  exact hS0 (this ▸ hT h)

variable {B : Mat n}

lemma kap_eq_zero_of_geS (hS : AddClosed S) {d : ℕ} (hd : 1 ≤ d) {u : (OpFam n)ˣ}
    (hu : u ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _)) : kap tdeg d u.val = 0 := by
  rw [kap]
  have : (fun m => hpart tdeg d (u.val m 1)) = fun _ => 0 := by
    funext m
    have h1 := (show IsGElt _ _ _ from hu).degGe_U (f := tdeg) geS_ge m
    rw [← hpart_eq_zero_of_degGe h1, hpart_sub, hpart_one hd, sub_zero]
  rw [this]; ext a; simp [coeff_hamOf]

/-- Membership in a smaller support set. -/
lemma mem_G_mono {T T' : Set (Fin n →₀ ℕ)} {hT : AddClosed T} {hT' : AddClosed T'} (h : T ⊆ T')
    {u : (OpFam n)ˣ} (hu : u ∈ G B T hT) : u ∈ G B T' hT' := G_mono hT hT' h hu

lemma geS_zero_mem {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {u : (OpFam n)ˣ} (hu : u ∈ G B T hT) :
    u ∈ G B (geS T tdeg 0) (hT.geS _ _) := by
  refine G_mono hT (hT.geS _ _) ?_ hu
  intro x hx; exact ⟨hx, Nat.zero_le _⟩

lemma geS_le_mem {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {d e : ℕ} (hde : d ≤ e) {u : (OpFam n)ˣ}
    (hu : u ∈ G B (geS T tdeg e) (hT.geS _ _)) : u ∈ G B (geS T tdeg d) (hT.geS _ _) := by
  refine G_mono (hT.geS _ _) (hT.geS _ _) ?_ hu
  intro x hx; exact ⟨hx.1, le_trans hde hx.2⟩

lemma geS_one_mem {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT1 : ∀ x ∈ T, 1 ≤ tdeg x)
    {d : ℕ} {u : (OpFam n)ˣ} (hu : u ∈ G B (geS T tdeg d) (hT.geS _ _)) :
    u ∈ G B (geS T tdeg 1) (hT.geS _ _) := by
  refine G_mono (hT.geS _ _) (hT.geS _ _) ?_ hu
  intro x hx; exact ⟨hx.1, hT1 x hx.1⟩

lemma geS_sub_mem {T T' : Set (Fin n →₀ ℕ)} (hT : AddClosed T) (hT' : AddClosed T') (h : T ⊆ T')
    {d : ℕ} {u : (OpFam n)ˣ} (hu : u ∈ G B (geS T tdeg d) (hT.geS _ _)) :
    u ∈ G B (geS T' tdeg d) (hT'.geS _ _) :=
  G_mono (hT.geS _ _) (hT'.geS _ _) (geS_mono h _ _) hu

variable (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S) (z : Fin n → Γ)

include hS0 in
lemma one_le_tdeg_of_mem {a : Fin n →₀ ℕ} (ha : a ∈ S) : 1 ≤ tdeg a := by
  by_contra hlt
  have : a = 0 := (Finsupp.degree_eq_zero_iff a).1 (by simp only [tdeg] at hlt; omega)
  exact hS0 (this ▸ ha)

include hS0 in
/-- **Uniqueness modulo degree `d`.** -/
theorem decomp_unique_mod {gp g0 gm hp h0 hm : (OpFam n)ˣ}
    (hgp : gp ∈ G B (Spos z S) (hS.pos z)) (hg0 : g0 ∈ G B (Szero z S) (hS.zero z))
    (hgm : gm ∈ G B (Sneg z S) (hS.neg z))
    (hhp : hp ∈ G B (Spos z S) (hS.pos z)) (hh0 : h0 ∈ G B (Szero z S) (hS.zero z))
    (hhm : hm ∈ G B (Sneg z S) (hS.neg z)) (d : ℕ)
    (h : (gp * g0 * gm)⁻¹ * (hp * h0 * hm) ∈ G B (geS S tdeg d) (hS.geS _ _)) :
    gp⁻¹ * hp ∈ G B (geS (Spos z S) tdeg d) ((hS.pos z).geS _ _) ∧
      g0⁻¹ * h0 ∈ G B (geS (Szero z S) tdeg d) ((hS.zero z).geS _ _) ∧
      gm⁻¹ * hm ∈ G B (geS (Sneg z S) tdeg d) ((hS.neg z).geS _ _) := by
  have sp : Spos z S ⊆ S := fun _ ha => ha.1
  have s0 : Szero z S ⊆ S := fun _ ha => ha.1
  have sm : Sneg z S ⊆ S := fun _ ha => ha.1
  have inS : ∀ {T : Set (Fin n →₀ ℕ)} {hT : AddClosed T}, T ⊆ S → ∀ {u : (OpFam n)ˣ}, u ∈ G B T hT →
      u ∈ G B S hS := fun {T} {hT} hTS {u} hu => mem_G_mono hTS hu
  -- the claim for all `e ≤ d`
  suffices H : ∀ e, e ≤ d → gp⁻¹ * hp ∈ G B (geS (Spos z S) tdeg e) ((hS.pos z).geS _ _) ∧
      g0⁻¹ * h0 ∈ G B (geS (Szero z S) tdeg e) ((hS.zero z).geS _ _) ∧
      gm⁻¹ * hm ∈ G B (geS (Sneg z S) tdeg e) ((hS.neg z).geS _ _) from H d le_rfl
  intro e
  induction e with
  | zero =>
    intro _
    exact ⟨geS_zero_mem (hS.pos z) ((G B _ _).mul_mem ((G B _ _).inv_mem hgp) hhp),
      geS_zero_mem (hS.zero z) ((G B _ _).mul_mem ((G B _ _).inv_mem hg0) hh0),
      geS_zero_mem (hS.neg z) ((G B _ _).mul_mem ((G B _ _).inv_mem hgm) hhm)⟩
  | succ e ih =>
    intro hed
    obtain ⟨ha, hb, hc⟩ := ih (by omega)
    rcases Nat.eq_zero_or_pos e with rfl | he
    · exact ⟨geS_one_mem (hS.pos z) (fun x hx => one_le_tdeg_of_mem hS0 (sp hx)) ha,
        geS_one_mem (hS.zero z) (fun x hx => one_le_tdeg_of_mem hS0 (s0 hx)) hb,
        geS_one_mem (hS.neg z) (fun x hx => one_le_tdeg_of_mem hS0 (sm hx)) hc⟩
    set a := gp⁻¹ * hp
    set b := g0⁻¹ * h0
    set c := gm⁻¹ * hm
    set w := g0 * gm
    have hw : w ∈ G B S hS := (G B S hS).mul_mem (inS s0 hg0) (inS sm hgm)
    have hgmS : gm ∈ G B S hS := inS sm hgm
    have hSe : ∀ x ∈ geS S tdeg e, e ≤ tdeg x := geS_ge
    have ha' : a ∈ G B (geS S tdeg e) (hS.geS _ _) := geS_sub_mem (hS.pos z) hS sp ha
    have hb' : b ∈ G B (geS S tdeg e) (hS.geS _ _) := geS_sub_mem (hS.zero z) hS s0 hb
    have hc' : c ∈ G B (geS S tdeg e) (hS.geS _ _) := geS_sub_mem (hS.neg z) hS sm hc
    have hX := conj_mem_geS hS hw ha'
    have hY := conj_mem_geS hS hgmS hb'
    -- the product identity
    have hr : (gp * g0 * gm)⁻¹ * (hp * h0 * hm) = (w⁻¹ * a * w) * (gm⁻¹ * b * gm) * c := by
      simp only [a, b, c, w]; group
    have hr' : (w⁻¹ * a * w) * (gm⁻¹ * b * gm) * c ∈ G B (geS S tdeg (e + 1)) (hS.geS _ _) := by
      rw [← hr]; exact geS_le_mem hS hed h
    have hk := kap_eq_zero_of_geS hS he hr'
    have hS1 : ∀ x ∈ S, 1 ≤ tdeg x := fun x hx => one_le_tdeg_of_mem hS0 hx
    rw [Units.val_mul, IsGElt.kap_mul ((G B _ _).mul_mem hX hY) hc' hSe he, Units.val_mul,
      IsGElt.kap_mul hX hY hSe he] at hk
    have kX : kap tdeg e (w⁻¹ * a * w).val = kap tdeg e a.val := by
      rw [Units.val_mul, Units.val_mul]
      exact IsGElt.kap_conj (show IsGElt _ _ _ from ha') hSe he ((G B S hS).inv_mem hw) hw hS1
        (fun m F => inv_val_apply w m F)
    have kY : kap tdeg e (gm⁻¹ * b * gm).val = kap tdeg e b.val := by
      rw [Units.val_mul, Units.val_mul]
      exact IsGElt.kap_conj (show IsGElt _ _ _ from hb') hSe he ((G B S hS).inv_mem hgmS) hgmS hS1
        (fun m F => inv_val_apply gm m F)
    rw [kX, kY] at hk
    -- disjoint supports
    have za : ∀ x, coeff x (kap tdeg e a.val) ≠ 0 → x ∈ Spos z S := fun x hx =>
      ((show IsGElt _ _ _ from ha).coeff_kap_ne_zero he hx).2.1
    have zb : ∀ x, coeff x (kap tdeg e b.val) ≠ 0 → x ∈ Szero z S := fun x hx =>
      ((show IsGElt _ _ _ from hb).coeff_kap_ne_zero he hx).2.1
    have zc : ∀ x, coeff x (kap tdeg e c.val) ≠ 0 → x ∈ Sneg z S := fun x hx =>
      ((show IsGElt _ _ _ from hc).coeff_kap_ne_zero he hx).2.1
    have kz : ∀ x, coeff x (kap tdeg e a.val) = 0 ∧ coeff x (kap tdeg e b.val) = 0 ∧
        coeff x (kap tdeg e c.val) = 0 := by
      intro x
      have hsum := congrArg (coeff x) hk
      simp only [map_add, map_zero] at hsum
      by_cases h1 : coeff x (kap tdeg e a.val) = 0
      · by_cases h2 : coeff x (kap tdeg e b.val) = 0
        · exact ⟨h1, h2, by rw [h1, h2] at hsum; simpa using hsum⟩
        · have hx := (zb x h2).2
          have h3 : coeff x (kap tdeg e c.val) = 0 := by
            by_contra h3; have := (zc x h3).2; rw [hx] at this; exact lt_irrefl _ this
          exfalso; apply h2; rw [h1, h3] at hsum; simpa using hsum
      · have hx := (za x h1).2
        have h2 : coeff x (kap tdeg e b.val) = 0 := by
          by_contra h2; have := (zb x h2).2; rw [this] at hx; exact lt_irrefl _ hx
        have h3 : coeff x (kap tdeg e c.val) = 0 := by
          by_contra h3; have := (zc x h3).2; exact lt_irrefl _ (hx.trans this)
        exfalso; apply h1; rw [h2, h3] at hsum; simpa using hsum
    have k0 : ∀ {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {u : (OpFam n)ˣ},
        u ∈ G B (geS T tdeg e) (hT.geS _ _) → (∀ x, coeff x (kap tdeg e u.val) = 0) →
        u ∈ G B (geS T tdeg (e + 1)) (hT.geS _ _) := by
      intro T hT u hu hz
      have := IsGElt.isGElt_geS_of_kap_eq_zero (show IsGElt _ _ _ from hu) geS_ge he
        (by ext x; simpa using hz x)
      exact this.mono (geS_geS_sub T tdeg e (e + 1))
    exact ⟨k0 (hS.pos z) ha (fun x => (kz x).1), k0 (hS.zero z) hb (fun x => (kz x).2.1),
      k0 (hS.neg z) hc (fun x => (kz x).2.2)⟩

section Exist

open Classical in
/-- The part of a series supported in `T`. -/
noncomputable def restr (T : Set (Fin n →₀ ℕ)) (F : PS n) : PS n := fun x => if x ∈ T then coeff x F else 0

open Classical in
lemma coeff_restr (T : Set (Fin n →₀ ℕ)) (F : PS n) (x : Fin n →₀ ℕ) :
    coeff x (restr T F) = if x ∈ T then coeff x F else 0 := by
  rw [coeff_apply, coeff_apply]; rfl

variable (hB : IsSkew B)

include hS0 hB in
/-- **Existence modulo degree `d + 1`.** -/
theorem decomp_exists_mod {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) (d : ℕ) :
    ∃ gp ∈ G B (Spos z S) (hS.pos z), ∃ g0 ∈ G B (Szero z S) (hS.zero z),
      ∃ gm ∈ G B (Sneg z S) (hS.neg z),
        (gp * g0 * gm)⁻¹ * g ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
  have sp : Spos z S ⊆ S := fun _ ha => ha.1
  have s0 : Szero z S ⊆ S := fun _ ha => ha.1
  have sm : Sneg z S ⊆ S := fun _ ha => ha.1
  have hS1 : ∀ x ∈ S, 1 ≤ tdeg x := fun x hx => one_le_tdeg_of_mem hS0 hx
  induction d with
  | zero =>
    refine ⟨1, (G B _ _).one_mem, 1, (G B _ _).one_mem, 1, (G B _ _).one_mem, ?_⟩
    exact geS_one_mem hS (fun x hx => one_le_tdeg_of_mem hS0 hx) (geS_zero_mem hS (by simpa using hg))
  | succ d ih =>
    obtain ⟨gp, hgp, g0, hg0, gm, hgm, hr⟩ := ih
    set r := (gp * g0 * gm)⁻¹ * g
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    have hSd : ∀ x ∈ geS S tdeg (d + 1), d + 1 ≤ tdeg x := geS_ge
    set k := kap tdeg (d + 1) r.val with hkdef
    have hkc : ∀ x, coeff x k ≠ 0 → tdeg x = d + 1 ∧ x ∈ geS S tdeg (d + 1) :=
      fun x hx => (show IsGElt _ _ _ from hr).coeff_kap_ne_zero hd1 hx
    -- the three parts of `k`
    have part : ∀ (T : Set (Fin n →₀ ℕ)) (hT : AddClosed T), T ⊆ S →
        ∃ e ∈ G B T hT, e ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) ∧
          kap tdeg (d + 1) e.val = restr T k := by
      intro T hT hTS
      have c0 : coeff 0 (restr T k) = 0 := by
        rw [coeff_restr]; split_ifs with h0
        · exact absurd (hTS h0) hS0
        · rfl
      have hsupp : SuppIn T (restr T k) := fun x _ hx => by
        rw [coeff_restr] at hx; split_ifs at hx with h1
        · exact h1
        · exact absurd rfl hx
      have hhom : ∀ x, coeff x (restr T k) ≠ 0 → tdeg x = d + 1 := fun x hx => by
        rw [coeff_restr] at hx; split_ifs at hx with h1
        · exact (hkc x hx).1
        · exact absurd rfl hx
      refine ⟨expU hB hT c0 hsupp, expU_mem hB hT c0 hsupp, ?_, ?_⟩
      · exact isGElt_expG B hB (hS.geS _ _) c0 (fun x hx0 hx => ⟨hTS (hsupp x hx0 hx), (hhom x hx).ge⟩)
      · rw [expU_val]; exact kap_expG B hd1 c0 hhom
    obtain ⟨ep, hep, hep', kep⟩ := part _ (hS.pos z) sp
    obtain ⟨e0, he0, he0', ke0⟩ := part _ (hS.zero z) s0
    obtain ⟨em, hem, hem', kem⟩ := part _ (hS.neg z) sm
    refine ⟨gp * ep, (G B _ _).mul_mem hgp hep, g0 * e0, (G B _ _).mul_mem hg0 he0,
      gm * em, (G B _ _).mul_mem hgm hem, ?_⟩
    have hgmS : gm ∈ G B S hS := mem_G_mono sm hgm
    have hw : g0 * gm ∈ G B S hS := (G B S hS).mul_mem (mem_G_mono s0 hg0) hgmS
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

include hS0 hB in
/-- **Existence of the decomposition.** -/
theorem decomp_exists {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    ∃ gp ∈ G B (Spos z S) (hS.pos z), ∃ g0 ∈ G B (Szero z S) (hS.zero z),
      ∃ gm ∈ G B (Sneg z S) (hS.neg z), g = gp * g0 * gm := by
  have sp : Spos z S ⊆ S := fun _ ha => ha.1
  have s0 : Szero z S ⊆ S := fun _ ha => ha.1
  have sm : Sneg z S ⊆ S := fun _ ha => ha.1
  choose tp htp t0 ht0 tm htm hT using decomp_exists_mod hS hS0 z hB hg
  -- compatibility of the approximations
  have hcomp : ∀ d, (tp d * t0 d * tm d)⁻¹ * (tp (d + 1) * t0 (d + 1) * tm (d + 1)) ∈
      G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
    intro d
    have h2 : (tp (d + 1) * t0 (d + 1) * tm (d + 1))⁻¹ * g ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) :=
      geS_le_mem hS (by omega) (hT (d + 1))
    have := (G B _ _).mul_mem (hT d) ((G B _ _).inv_mem h2)
    rwa [show (tp d * t0 d * tm d)⁻¹ * g * ((tp (d + 1) * t0 (d + 1) * tm (d + 1))⁻¹ * g)⁻¹ =
      (tp d * t0 d * tm d)⁻¹ * (tp (d + 1) * t0 (d + 1) * tm (d + 1)) by group] at this
  have hu := fun d => decomp_unique_mod hS hS0 z (htp d) (ht0 d) (htm d) (htp (d + 1)) (ht0 (d + 1))
    (htm (d + 1)) (d + 1) (hcomp d)
  obtain ⟨gp, hgp, hgpl⟩ := complete hB (hS.pos z) htp (fun d => (hu d).1)
  obtain ⟨g0, hg0, hg0l⟩ := complete hB (hS.zero z) ht0 (fun d => (hu d).2.1)
  obtain ⟨gm, hgm, hgml⟩ := complete hB (hS.neg z) htm (fun d => (hu d).2.2)
  refine ⟨gp, hgp, g0, hg0, gm, hgm, ?_⟩
  have hgmS : gm ∈ G B S hS := mem_G_mono sm hgm
  have hw : g0 * gm ∈ G B S hS := (G B S hS).mul_mem (mem_G_mono s0 hg0) hgmS
  have key : ∀ d, (gp * g0 * gm)⁻¹ * g ∈ G B (geS S tdeg (d + 1)) (hS.geS _ _) := by
    intro d
    have hx := geS_sub_mem (hS.pos z) hS sp ((G B _ _).inv_mem (hgpl d))
    have hy := geS_sub_mem (hS.zero z) hS s0 ((G B _ _).inv_mem (hg0l d))
    have hz := geS_sub_mem (hS.neg z) hS sm ((G B _ _).inv_mem (hgml d))
    have m1 := conj_mem_geS hS hw hx
    have m2 := conj_mem_geS hS hgmS hy
    have := (G B _ _).mul_mem ((G B _ _).mul_mem ((G B _ _).mul_mem m1 m2) hz) (hT d)
    rwa [show (g0 * gm)⁻¹ * ((tp d)⁻¹ * gp)⁻¹ * (g0 * gm) * (gm⁻¹ * ((t0 d)⁻¹ * g0)⁻¹ * gm) *
        ((tm d)⁻¹ * gm)⁻¹ * ((tp d * t0 d * tm d)⁻¹ * g) = (gp * g0 * gm)⁻¹ * g by group] at this
  have h1 : (gp * g0 * gm)⁻¹ * g = 1 := by
    refine eq_one_of_forall_geS (B := B) hS fun d => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine geS_zero_mem hS ?_
      exact (G B S hS).mul_mem ((G B S hS).inv_mem ((G B S hS).mul_mem ((G B S hS).mul_mem
        (mem_G_mono sp hgp) (mem_G_mono s0 hg0)) hgmS)) hg
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      exact key e
  exact (inv_mul_eq_one.1 h1).symm

include hS0 in
/-- **Uniqueness of the decomposition.** -/
theorem decomp_unique {gp g0 gm hp h0 hm : (OpFam n)ˣ}
    (hgp : gp ∈ G B (Spos z S) (hS.pos z)) (hg0 : g0 ∈ G B (Szero z S) (hS.zero z))
    (hgm : gm ∈ G B (Sneg z S) (hS.neg z))
    (hhp : hp ∈ G B (Spos z S) (hS.pos z)) (hh0 : h0 ∈ G B (Szero z S) (hS.zero z))
    (hhm : hm ∈ G B (Sneg z S) (hS.neg z)) (h : gp * g0 * gm = hp * h0 * hm) :
    gp = hp ∧ g0 = h0 ∧ gm = hm := by
  have hall := fun d => decomp_unique_mod hS hS0 z hgp hg0 hgm hhp hh0 hhm d (by
    rw [h, inv_mul_cancel]; exact (G B _ _).one_mem)
  have e1 := eq_one_of_forall_geS (B := B) (hS.pos z) fun d => (hall d).1
  have e2 := eq_one_of_forall_geS (B := B) (hS.zero z) fun d => (hall d).2.1
  have e3 := eq_one_of_forall_geS (B := B) (hS.neg z) fun d => (hall d).2.2
  refine ⟨?_, ?_, ?_⟩
  · exact inv_mul_eq_one.1 e1
  · exact inv_mul_eq_one.1 e2
  · exact inv_mul_eq_one.1 e3

end Exist

end QuiverMutation.SignCoh
