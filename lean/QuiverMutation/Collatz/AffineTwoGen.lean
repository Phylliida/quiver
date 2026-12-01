import QuiverMutation.Collatz.AffineAction
import QuiverMutation.WordProblem.TwoGen

/-!
# The affine action through the two-generator coding (196-vertex lower bound)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §7. The exported 196-vertex family uses the Higman–Neumann–Neumann form
`twoGenRels collatzRels` of the presentation (`a_j ↦ w_{j+1}(a, t)`, `WordProblem/TwoGen.lean`). We extend the
affine action of D4 (`Collatz/AffineAction.lean`) through this coding.

* `KH2 = HNN(K ∗ F(a, b); y_i ↦ z_i)` (`y_i = b^{-i} a b^{i}`, `z_i = g_i a^{-i} b a^{i}`, `i ≤ 5`, `g = (1, a, b, t, s, 1)`),
  with `K = collatzTower.P ↪ KH2` (`ι2`). `ℤ^{KH2}` carries left translations `Lp2` (generic in the group).
* `F2 = |·|_H` on `ι2 K`, `0` elsewhere. The cocycle value `θ2 x = Φ2(ζ_x)(0)(x)` on the free orbits of
  `Z = ⟨z_i⟩` (`Φ2 : e_i ↦ L_{z_i}`, `e_5 ↦ trP F2 ∘ L_{z_5}`) satisfies `θ2 − L_{z_i} θ2 = δ_{i5} F2` (`θ2_sub`).
* `a ↦ aAct = L_α`, `t ↦ tAct = trP θ2 ∘ L_τ`. Then `w_{j+1}(aAct, tAct)` is `L_{a_j}` for `j < 4` and `trP F2` for `j = 4`
  (`evalW_tAct_wW`, via the group identity `evalW_wW_of`).
* Letters of `Gen 1`: `x ↦ −id`, `pad₀ ↦ J_α`, `pad₁ ↦ J_α L_α`, `t₀ ↦ U2`, `s₀ ↦ U2 · tAct`, where
  `U2 z = −z ∘ φ_τ + u2` and `u2(τ^n r) = Σ_{i < |n|} (θ2(τ^{i+1} r) − θ2(τ^{−i} r))` makes both involutive
  (`U2_sq`, `UgT_sq`; `τ` has infinite order via `KH2 → ℤ`).
* **`refl_len_ge_collatz2`**: for any letter representation, a word of `ℓ` reflections in the normals of the
  two-generator Collatz presentation with product `L_{tw [c, b_n]}` has `ℓ ≥ 2 δ(n) + 1`.
-/

namespace Collatz

open Tang WordProblem

/-! ### Affine maps of `ℤ^Ω` for a group `Ω` -/

section GenAff

variable {Ω : Type*} [Group Ω]

/-- The left regular action on coordinates. -/
noncomputable def Lp2 : Ω →* Equiv.Perm (Ω → ℤ) where
  toFun h :=
    { toFun := fun z k => z (h⁻¹ * k)
      invFun := fun z k => z (h * k)
      left_inv := fun z => by funext k; simp [mul_assoc]
      right_inv := fun z => by funext k; simp [mul_assoc] }
  map_one' := by ext z k; simp
  map_mul' g h := by ext z k; simp [mul_assoc]

theorem Lp2_apply (h : Ω) (z : Ω → ℤ) (k : Ω) : Lp2 h z k = z (h⁻¹ * k) := rfl

theorem Lp2_inv_apply (h : Ω) (z : Ω → ℤ) (k : Ω) : (Lp2 h)⁻¹ z k = z (h * k) := rfl

variable (Ω) in
/-- `z ↦ −z`. -/
def negP2 : Equiv.Perm (Ω → ℤ) := Equiv.neg _

/-- Translation by `f`. -/
def trP2 (f : Ω → ℤ) : Equiv.Perm (Ω → ℤ) := Equiv.addRight f

theorem trP2_apply (f z : Ω → ℤ) : trP2 f z = z + f := rfl

theorem trP2_inv_apply (f z : Ω → ℤ) : (trP2 f)⁻¹ z = z - f := by
  simp [trP2, Equiv.Perm.inv_def, sub_eq_add_neg]

theorem negP2_apply (z : Ω → ℤ) : negP2 Ω z = -z := rfl

theorem negP2_inv_apply (z : Ω → ℤ) : (negP2 Ω)⁻¹ z = -z := rfl

theorem trP2_zero : trP2 (fun _ : Ω => (0 : ℤ)) = 1 := by
  ext z k; simp [trP2_apply]

section Orefl2

variable (g : Ω)

/-- The orbits of left multiplication by `⟨g⟩`. -/
def oSetoid2 : Setoid Ω where
  r a b := ∃ n : ℤ, b = g ^ n * a
  iseqv := ⟨fun a => ⟨0, by simp⟩,
    fun {a b} ⟨n, h⟩ => ⟨-n, by rw [h, ← mul_assoc, ← zpow_add]; simp⟩,
    fun {a b c} ⟨n, h⟩ ⟨m, h'⟩ => ⟨m + n, by rw [h', h, ← mul_assoc, ← zpow_add]⟩⟩

/-- The chosen representative of the orbit of `a`. -/
noncomputable def orep2 (a : Ω) : Ω := @Quotient.out _ (oSetoid2 g) (@Quotient.mk _ (oSetoid2 g) a)

theorem orep2_rel (a : Ω) : ∃ n : ℤ, a = g ^ n * orep2 g a :=
  @Quotient.mk_out _ (oSetoid2 g) a

/-- The exponent of `a` over its representative. -/
noncomputable def oexp2 (a : Ω) : ℤ := Classical.choose (orep2_rel g a)

theorem oexp2_spec (a : Ω) : a = g ^ oexp2 g a * orep2 g a := Classical.choose_spec (orep2_rel g a)

theorem orep2_eq {a b : Ω} (h : ∃ n : ℤ, b = g ^ n * a) : orep2 g b = orep2 g a := by
  unfold orep2
  congr 1
  exact @Quotient.sound _ (oSetoid2 g) b a
    (by obtain ⟨n, rfl⟩ := h; exact ⟨-n, by rw [← mul_assoc, ← zpow_add]; simp⟩)

theorem orep2_mul_zpow (m : ℤ) (a : Ω) : orep2 g (g ^ m * a) = orep2 g a := orep2_eq g ⟨m, rfl⟩

theorem orep2_orep2 (a : Ω) : orep2 g (orep2 g a) = orep2 g a := by
  have h := orep2_mul_zpow g (oexp2 g a) (orep2 g a)
  rw [← oexp2_spec g a] at h
  exact h.symm

/-- The coset-reversing map `g^n r ↦ g^{−n} r`. -/
noncomputable def orefl2 (a : Ω) : Ω := g ^ (-oexp2 g a) * orep2 g a

theorem zpow_eq_of_mul2 {a r : Ω} {n m : ℤ} (ha : a = g ^ n * r) (hb : a = g ^ m * r) : g ^ n = g ^ m := by
  rw [ha] at hb; exact mul_right_cancel hb

theorem orefl2_mul (a : Ω) : orefl2 g (g * a) = g⁻¹ * orefl2 g a := by
  have hr : orep2 g (g * a) = orep2 g a := orep2_eq g ⟨1, by simp⟩
  have h1 : g * a = g ^ oexp2 g (g * a) * orep2 g a := by rw [← hr]; exact oexp2_spec g (g * a)
  have h2 : g * a = g ^ (oexp2 g a + 1) * orep2 g a := by
    conv_lhs => rw [oexp2_spec g a]
    rw [← mul_assoc, ← zpow_one_add, add_comm]
  have he : g ^ oexp2 g (g * a) = g ^ (oexp2 g a + 1) := zpow_eq_of_mul2 g h1 h2
  have he' : g ^ (-oexp2 g (g * a)) = g ^ (-(oexp2 g a + 1)) := by rw [zpow_neg, zpow_neg, he]
  unfold orefl2
  rw [hr, he', ← mul_assoc, ← zpow_neg_one, ← zpow_add]
  rw [show -1 + -oexp2 g a = -(oexp2 g a + 1) by ring]

theorem orefl2_orefl2 (a : Ω) : orefl2 g (orefl2 g a) = a := by
  set n := oexp2 g a
  set r := orep2 g a
  have ha : a = g ^ n * r := oexp2_spec g a
  have hb : orefl2 g a = g ^ (-n) * r := rfl
  have hrb : orep2 g (orefl2 g a) = r := orep2_eq g ⟨-n + -n, by
    rw [hb]
    conv_rhs => rw [ha]
    rw [← mul_assoc, ← zpow_add]
    congr 2; ring⟩
  have h1 : orefl2 g a = g ^ oexp2 g (orefl2 g a) * r := by rw [← hrb]; exact oexp2_spec g _
  have he : g ^ oexp2 g (orefl2 g a) = g ^ (-n) := zpow_eq_of_mul2 g h1 hb
  show g ^ (-oexp2 g (orefl2 g a)) * orep2 g (orefl2 g a) = a
  rw [hrb, zpow_neg, he, ← zpow_neg, neg_neg, ← ha]

theorem orefl2_inv_mul (a : Ω) : orefl2 g (g⁻¹ * a) = g * orefl2 g a := by
  have := orefl2_mul g (g⁻¹ * a)
  rw [mul_inv_cancel_left] at this
  rw [this, mul_inv_cancel_left]

/-- `Jp2 g : z ↦ z ∘ orefl2 g`. -/
noncomputable def Jp2 : Equiv.Perm (Ω → ℤ) where
  toFun z k := z (orefl2 g k)
  invFun z k := z (orefl2 g k)
  left_inv z := by funext k; simp [orefl2_orefl2]
  right_inv z := by funext k; simp [orefl2_orefl2]

theorem Jp2_apply (z : Ω → ℤ) (k : Ω) : Jp2 g z k = z (orefl2 g k) := rfl

theorem Jp2_sq : Jp2 g * Jp2 g = 1 := by
  ext z k; simp [Jp2_apply, orefl2_orefl2]

theorem JLp2_sq : (Jp2 g * Lp2 g) * (Jp2 g * Lp2 g) = 1 := by
  ext z k
  simp only [Equiv.Perm.mul_apply, Jp2_apply, Lp2_apply, Equiv.Perm.one_apply]
  congr 1
  have := orefl2_mul g (g⁻¹ * orefl2 g k)
  rw [mul_inv_cancel_left, orefl2_orefl2] at this
  rw [← this]

end Orefl2

theorem isAI_negP2 : IsAI (negP2 Ω) := ⟨id, -1, Or.inr rfl, 0, fun z => by funext j; simp [negP2]⟩

theorem isAI_trP2 (f : Ω → ℤ) : IsAI (trP2 f) := ⟨id, 1, Or.inl rfl, f, fun z => by funext j; simp [trP2]⟩

theorem isAI_Lp2 (h : Ω) : IsAI (Lp2 h) :=
  ⟨fun k => h⁻¹ * k, 1, Or.inl rfl, 0, fun z => by funext j; simp [Lp2_apply]⟩

theorem isAI_Jp2 (g : Ω) : IsAI (Jp2 g) := ⟨orefl2 g, 1, Or.inl rfl, 0, fun z => by funext j; simp [Jp2_apply]⟩

theorem comm_trP2 (f : Ω → ℤ) (h : Ω) :
    trP2 f * Lp2 h * (trP2 f)⁻¹ * (Lp2 h)⁻¹ = trP2 (fun k => f k - f (h⁻¹ * k)) := by
  ext z k
  simp only [Equiv.Perm.mul_apply, trP2_apply, trP2_inv_apply, Lp2_apply, Lp2_inv_apply, Pi.add_apply,
    Pi.sub_apply, mul_inv_cancel_left]
  ring

theorem isTr_trP2 {c : ℕ} {v : Ω → ℤ} (hv : ∀ k, |v k| ≤ c) : IsTr c (trP2 v) :=
  ⟨v, hv, fun z => rfl⟩

/-- Conjugating a translation of coordinates by an affine map `trP θ ∘ L_τ`. -/
theorem conj_aff (θ : Ω → ℤ) (τ y : Ω) :
    (trP2 θ * Lp2 τ) * Lp2 y * (trP2 θ * Lp2 τ)⁻¹ =
      trP2 (fun k => θ k - θ ((τ * y * τ⁻¹)⁻¹ * k)) * Lp2 (τ * y * τ⁻¹) := by
  rw [mul_inv_rev (trP2 θ) (Lp2 τ)]
  ext z k
  have e : (τ * y * τ⁻¹)⁻¹ * k = τ * (y⁻¹ * (τ⁻¹ * k)) := by group
  simp only [Equiv.Perm.mul_apply, trP2_apply, trP2_inv_apply, Lp2_apply, Lp2_inv_apply,
    Pi.add_apply, Pi.sub_apply]
  rw [e]
  ring

end GenAff

/-- **The word identity behind `a_j = w_{j+1}(a, t)`**, in any group: if `t a t⁻¹ = b` and
`t (b^{-i} a b^{i}) t⁻¹ = g (a^{-i} b a^{i})`, then `w_i(a, t) = g`. -/
theorem evalW_wW_of {H : Type*} [Group H] (a t b g : H) (i : ℕ) (h0 : t * a * t⁻¹ = b)
    (hi : t * (b ^ (-(i : ℤ)) * a * b ^ (i : ℤ)) * t⁻¹ = g * (a ^ (-(i : ℤ)) * b * a ^ (i : ℤ))) :
    evalW ![a, t] (wW i) = g := by
  have hβn : ∀ n : ℤ, b ^ n = t * a ^ n * t⁻¹ := by
    intro n; rw [← h0, conj_zpow]
  rw [hβn, hβn, ← h0] at hi
  have hg' := eq_mul_inv_of_mul_eq hi.symm
  rw [hg']
  simp only [wW, evalW_append, evalW_cons, evalW_nil, evalW_replicate_true, evalW_replicate_false,
    cond_true, cond_false, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  group

/-! ### The HNN overgroup of `K` -/

/-- `g_0 = 1`, `g_{j+1} = a, b, t, s, 1`. -/
noncomputable def gN : ℕ → KP
  | 0 => 1
  | j + 1 => if h : j < 5 then gK ⟨j, h⟩ else 1

theorem gN_succ (j : Fin 5) : gN (j.val + 1) = gK j := by
  show (if h : j.val < 5 then gK ⟨j.val, h⟩ else 1) = gK j
  rw [dif_pos j.2]

/-- `Q = K ∗ F(a, b)`. -/
abbrev Q2 := Monoid.Coprod KP (FreeGroup (Fin 2))

theorem hA2 : Function.Injective ((Monoid.Coprod.inr : FreeGroup (Fin 2) →* Q2).comp (WordProblem.fA 5)) :=
  Monoid.Coprod.inr_injective.comp (WordProblem.fA_inj 5)

theorem hB2 : Function.Injective (WordProblem.fB gN 5) := WordProblem.fB_inj _ 5

/-- The identification of the two free subgroups, basis to basis. -/
noncomputable def φ2 : ((Monoid.Coprod.inr : FreeGroup (Fin 2) →* Q2).comp (WordProblem.fA 5)).range ≃*
    (WordProblem.fB gN 5).range :=
  (MonoidHom.ofInjective hA2).symm.trans (MonoidHom.ofInjective hB2)

/-- The HNN extension. -/
abbrev KH2 := HNNExtension Q2 _ _ φ2

theorem conj_aW2 (i : Fin 6) :
    (HNNExtension.t : KH2) * HNNExtension.of (Monoid.Coprod.inr (WordProblem.aW i.val)) * HNNExtension.t⁻¹ =
      HNNExtension.of (WordProblem.bW gN i.val) := by
  have h := HNNExtension.equiv_eq_conj (φ := φ2) (MonoidHom.ofInjective hA2 (FreeGroup.of i))
  have e1 : ((φ2 (MonoidHom.ofInjective hA2 (FreeGroup.of i)) : _) : Q2) = WordProblem.bW gN i.val := by
    rw [φ2, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, MonoidHom.ofInjective_apply]
    simp only [WordProblem.fB, FreeGroup.lift_apply_of]
  have e2 : ((MonoidHom.ofInjective hA2 (FreeGroup.of i) : _) : Q2) = Monoid.Coprod.inr (WordProblem.aW i.val) := by
    rw [MonoidHom.ofInjective_apply]
    simp only [MonoidHom.comp_apply, WordProblem.fA, FreeGroup.lift_apply_of]
  rw [e1, e2] at h
  exact h.symm

/-- `a`, `b`, the stable letter `t`. -/
noncomputable abbrev α2 : KH2 := HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 0))
noncomputable abbrev β2 : KH2 := HNNExtension.of (Monoid.Coprod.inr (FreeGroup.of 1))
noncomputable abbrev τ2 : KH2 := HNNExtension.t

/-- `K ↪ KH2`. -/
noncomputable def ι2 : KP →* KH2 := HNNExtension.of.comp Monoid.Coprod.inl

theorem ι2_inj : Function.Injective ι2 := fun _ _ h =>
  Monoid.Coprod.inl_injective (HNNExtension.of_injective (φ := φ2) h)

/-- `F₆ ↪ KH2`, basis to the `z_i`. -/
noncomputable def ζ2 : FreeGroup (Fin 6) →* KH2 := HNNExtension.of.comp (WordProblem.fB gN 5)

theorem ζ2_inj : Function.Injective ζ2 := fun _ _ h => hB2 (HNNExtension.of_injective (φ := φ2) h)

noncomputable def zz (i : Fin 6) : KH2 := ζ2 (FreeGroup.of i)

theorem zz_eq (i : Fin 6) : zz i = HNNExtension.of (WordProblem.bW gN i.val) := by
  show HNNExtension.of (WordProblem.fB gN 5 (FreeGroup.of i)) = _
  unfold WordProblem.fB
  rw [FreeGroup.lift_apply_of]

noncomputable def yy (i : Fin 6) : KH2 := HNNExtension.of (Monoid.Coprod.inr (WordProblem.aW i.val))

theorem conj_yy (i : Fin 6) : τ2 * yy i * τ2⁻¹ = zz i := by
  rw [zz_eq]; exact conj_aW2 i

/-- `τ` has infinite order (`KH2 → ℤ`, `t ↦ 1`). -/
theorem τ2_zpow_inj {n m : ℤ} (h : τ2 ^ n = τ2 ^ m) : n = m := by
  have hx : ∀ a : ((Monoid.Coprod.inr : FreeGroup (Fin 2) →* Q2).comp (WordProblem.fA 5)).range,
      Multiplicative.ofAdd (1 : ℤ) * (1 : Q2 →* Multiplicative ℤ) a =
        (1 : Q2 →* Multiplicative ℤ) (φ2 a : Q2) * Multiplicative.ofAdd 1 := fun _ => by simp
  have h1 := congrArg (HNNExtension.lift (1 : Q2 →* Multiplicative ℤ) (Multiplicative.ofAdd 1) hx) h
  rw [map_zpow, map_zpow, HNNExtension.lift_t] at h1
  have h2 := congrArg Multiplicative.toAdd h1
  simpa using h2

/-! ### The weight and the cocycle value `θ2` -/

/-- `F2 = |·|_H` on `ι2 K`, `0` elsewhere. -/
noncomputable def F2 (x : KH2) : ℤ := by
  classical exact if h : ∃ p, ι2 p = x then fH h.choose else 0

theorem F2_ι (p : KP) : F2 (ι2 p) = fH p := by
  have h : ∃ q, ι2 q = ι2 p := ⟨p, rfl⟩
  unfold F2
  rw [dif_pos h]
  exact congrArg fH (ι2_inj h.choose_spec)

theorem F2_lip (i : Fin 3) (x : KH2) : |F2 x - F2 ((ι2 (hgen i))⁻¹ * x)| ≤ 1 := by
  by_cases hx : ∃ p, ι2 p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [← map_inv, ← map_mul, F2_ι, F2_ι]
    exact fH_lip i p
  · have h1 : F2 x = 0 := by unfold F2; rw [dif_neg hx]
    have h2 : F2 ((ι2 (hgen i))⁻¹ * x) = 0 := by
      unfold F2
      rw [dif_neg]
      rintro ⟨q, hq⟩
      exact hx ⟨hgen i * q, by rw [map_mul, hq, mul_inv_cancel_left]⟩
    rw [h1, h2]; simp

/-- The orbits of `Z = ⟨z_i⟩` acting on the left. -/
def zSetoid : Setoid KH2 where
  r a b := ∃ w, b = ζ2 w * a
  iseqv := ⟨fun a => ⟨1, by simp⟩,
    fun {a b} ⟨w, h⟩ => ⟨w⁻¹, by rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩,
    fun {a b c} ⟨w, h⟩ ⟨w', h'⟩ => ⟨w' * w, by rw [h', h, ← mul_assoc, ← map_mul]⟩⟩

noncomputable def zrep (a : KH2) : KH2 := @Quotient.out _ zSetoid (@Quotient.mk _ zSetoid a)

theorem zrep_rel (a : KH2) : ∃ w, a = ζ2 w * zrep a := @Quotient.mk_out _ zSetoid a

/-- The `Z`-coordinate of `a` over its representative. -/
noncomputable def zw (a : KH2) : FreeGroup (Fin 6) := Classical.choose (zrep_rel a)

theorem zw_spec (a : KH2) : a = ζ2 (zw a) * zrep a := Classical.choose_spec (zrep_rel a)

theorem zrep_eq {a b : KH2} (h : ∃ w, b = ζ2 w * a) : zrep b = zrep a := by
  unfold zrep
  congr 1
  exact @Quotient.sound _ zSetoid b a (by
    obtain ⟨w, rfl⟩ := h
    exact ⟨w⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩)

theorem zw_mul (w : FreeGroup (Fin 6)) (a : KH2) : zw (ζ2 w * a) = w * zw a := by
  have hr : zrep (ζ2 w * a) = zrep a := zrep_eq ⟨w, rfl⟩
  have h1 := zw_spec (ζ2 w * a)
  rw [hr] at h1
  have h2 : ζ2 w * a = ζ2 (w * zw a) * zrep a := by
    rw [map_mul, mul_assoc, ← zw_spec a]
  exact ζ2_inj (mul_right_cancel (h1.symm.trans h2))

/-- The affine action of `F₆` with linear part `L_{z_i}` and cocycle `δ_{i5} F2`. -/
noncomputable def Φ2 : FreeGroup (Fin 6) →* Equiv.Perm (KH2 → ℤ) :=
  FreeGroup.lift fun i => if i = 5 then trP2 F2 * Lp2 (zz i) else Lp2 (zz i)

theorem Φ2_of (i : Fin 6) :
    Φ2 (FreeGroup.of i) = if i = 5 then trP2 F2 * Lp2 (zz i) else Lp2 (zz i) :=
  FreeGroup.lift_apply_of

/-- The cocycle value of the stable letter. -/
noncomputable def θ2 (x : KH2) : ℤ := Φ2 (zw x) (0 : KH2 → ℤ) x

/-- The shift profile `δ_{i5} F2`. -/
noncomputable def cF (i : Fin 6) : KH2 → ℤ := fun k => if i = 5 then F2 k else 0

theorem cF_ne {i : Fin 6} (hi : i ≠ 5) : cF i = fun _ => 0 := by
  funext k; simp [cF, hi]

theorem cF_five : cF 5 = F2 := by
  funext k; simp [cF]

/-- **`θ2 − L_{z_i} θ2 = δ_{i5} F2`.** -/
theorem θ2_sub (i : Fin 6) (x : KH2) : θ2 x - θ2 ((zz i)⁻¹ * x) = cF i x := by
  have hw : zw ((zz i)⁻¹ * x) = (FreeGroup.of i)⁻¹ * zw x := by
    rw [show (zz i)⁻¹ * x = ζ2 ((FreeGroup.of i)⁻¹) * x by rw [map_inv]; rfl, zw_mul]
  have e : θ2 ((zz i)⁻¹ * x) = (Φ2 (FreeGroup.of i))⁻¹ (Φ2 (zw x) 0) ((zz i)⁻¹ * x) := by
    show Φ2 (zw ((zz i)⁻¹ * x)) 0 ((zz i)⁻¹ * x) = _
    rw [hw, map_mul, map_inv, Equiv.Perm.mul_apply]
  rw [e, Φ2_of]
  unfold cF
  split_ifs with h
  · rw [mul_inv_rev, Equiv.Perm.mul_apply, Lp2_inv_apply, trP2_inv_apply, mul_inv_cancel_left,
      Pi.sub_apply]
    unfold θ2; ring
  · rw [Lp2_inv_apply, mul_inv_cancel_left]
    unfold θ2; ring

/-! ### The action of the two generators -/

/-- `a ↦ L_α`. -/
noncomputable def aAct : Equiv.Perm (KH2 → ℤ) := Lp2 α2

/-- `t ↦ trP θ2 ∘ L_τ`. -/
noncomputable def tAct : Equiv.Perm (KH2 → ℤ) := trP2 θ2 * Lp2 τ2

theorem tAct_apply (z : KH2 → ℤ) (k : KH2) : tAct z k = z (τ2⁻¹ * k) + θ2 k := rfl

theorem conj_tAct (i : Fin 6) : tAct * Lp2 (yy i) * tAct⁻¹ = trP2 (cF i) * Lp2 (zz i) := by
  unfold tAct
  rw [conj_aff, conj_yy]
  exact congrArg (· * Lp2 (zz i)) (congrArg trP2 (funext (θ2_sub i)))

theorem lp_yy (i : Fin 6) :
    Lp2 (yy i) = (Lp2 β2) ^ (-(i.val : ℤ)) * aAct * (Lp2 β2) ^ (i.val : ℤ) := by
  simp only [yy, WordProblem.aW, map_mul, map_zpow]; rfl

theorem lp_zz (i : Fin 6) :
    Lp2 (zz i) = Lp2 (ι2 (gN i.val)) * (aAct ^ (-(i.val : ℤ)) * Lp2 β2 * aAct ^ (i.val : ℤ)) := by
  rw [zz_eq]; simp only [WordProblem.bW, map_mul, map_zpow]; rfl

theorem evalW_tAct_wW' (i : Fin 6) :
    evalW ![aAct, tAct] (wW i.val) = trP2 (cF i) * Lp2 (ι2 (gN i.val)) := by
  have h0 : tAct * aAct * tAct⁻¹ = Lp2 β2 := by
    have h := conj_tAct 0
    rw [lp_yy, lp_zz, cF_ne (by decide), trP2_zero, one_mul] at h
    simpa [gN] using h
  have hi : tAct * ((Lp2 β2) ^ (-(i.val : ℤ)) * aAct * (Lp2 β2) ^ (i.val : ℤ)) * tAct⁻¹ =
      (trP2 (cF i) * Lp2 (ι2 (gN i.val))) * (aAct ^ (-(i.val : ℤ)) * Lp2 β2 * aAct ^ (i.val : ℤ)) := by
    have h := conj_tAct i
    rw [lp_yy, lp_zz] at h
    rw [h]; simp only [mul_assoc]
  exact evalW_wW_of aAct tAct (Lp2 β2) _ i.val h0 hi

/-- The five generators `a, b, t, s, c` on `ℤ^{KH2}`. -/
noncomputable def gP5 (j : Fin 5) : Equiv.Perm (KH2 → ℤ) := if j = 4 then trP2 F2 else Lp2 (ι2 (gK j))

/-- **`w_{j+1}(aAct, tAct)` is the action of the `j`-th generator.** -/
theorem evalW_tAct_wW (j : Fin 5) : evalW ![aAct, tAct] (wW (j.val + 1)) = gP5 j := by
  have h := evalW_tAct_wW' j.succ
  rw [Fin.val_succ] at h
  rw [h, gN_succ]
  by_cases hj : j = 4
  · subst hj
    rw [show (4 : Fin 5).succ = 5 from rfl, cF_five]
    show trP2 F2 * Lp2 (ι2 1) = gP5 4
    rw [map_one, map_one, mul_one]
    unfold gP5; rw [if_pos rfl]
  · have hs : j.succ ≠ 5 := fun h' => hj (Fin.succ_injective _ (h'.trans rfl))
    rw [cF_ne hs, trP2_zero, one_mul]
    unfold gP5; rw [if_neg hj]

theorem evalW_two (r : Word 5) : evalW ![aAct, tAct] (twoGenWord r) = evalW gP5 r := by
  rw [evalW_twoGenWord]
  congr 1
  funext j
  exact evalW_tAct_wW j

/-! ### Involutive letters -/

/-- The partial sums splitting `tAct`. -/
noncomputable def S2 (r : KH2) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range m, (θ2 (τ2 ^ ((i : ℤ) + 1) * r) - θ2 (τ2 ^ (-(i : ℤ)) * r))

theorem S2_succ (r : KH2) (m : ℕ) :
    S2 r (m + 1) = S2 r m + θ2 (τ2 ^ ((m : ℤ) + 1) * r) - θ2 (τ2 ^ (-(m : ℤ)) * r) := by
  unfold S2; rw [Finset.sum_range_succ]; ring

noncomputable def u2 (x : KH2) : ℤ := S2 (orep2 τ2 x) (oexp2 τ2 x).natAbs

theorem oexp2_τ {x r : KH2} {n : ℤ} (hr : orep2 τ2 x = r) (hx : x = τ2 ^ n * r) : oexp2 τ2 x = n := by
  have h := oexp2_spec τ2 x
  rw [hr] at h
  exact τ2_zpow_inj (mul_right_cancel (h.symm.trans hx))

theorem u2_at (r : KH2) (hr : orep2 τ2 r = r) (m : ℤ) : u2 (τ2 ^ m * r) = S2 r m.natAbs := by
  have h1 : orep2 τ2 (τ2 ^ m * r) = r := (orep2_mul_zpow τ2 m r).trans hr
  unfold u2
  rw [h1, oexp2_τ h1 rfl]

theorem u2_symm (k : KH2) : u2 (orefl2 τ2 k) = u2 k := by
  have hr := orep2_orep2 τ2 k
  have e : orefl2 τ2 k = τ2 ^ (-oexp2 τ2 k) * orep2 τ2 k := rfl
  rw [e, u2_at _ hr, Int.natAbs_neg]
  rfl

theorem u2_key' (r : KH2) (hr : orep2 τ2 r = r) (n : ℤ) :
    u2 (τ2 ^ (-n - 1) * r) - θ2 (τ2 ^ (n + 1) * r) = u2 (τ2 ^ n * r) - θ2 (τ2 ^ (-n) * r) := by
  rw [u2_at r hr, u2_at r hr]
  rcases n with m | m
  · simp only [Int.ofNat_eq_natCast]
    have e1 : (-(m : ℤ) - 1).natAbs = m + 1 := by omega
    have e2 : ((m : ℤ)).natAbs = m := by omega
    rw [e1, e2, S2_succ]
    ring
  · rw [Int.negSucc_eq]
    have e1 : -(-((m : ℤ) + 1)) - 1 = (m : ℤ) := by ring
    have e2 : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
    have e3 : -(-((m : ℤ) + 1)) = (m : ℤ) + 1 := by ring
    have e4 : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
    have e5 : ((m : ℤ)).natAbs = m := by omega
    rw [e1, e2, e3, e4, e5, S2_succ]
    ring

theorem u2_key (k : KH2) : u2 (τ2⁻¹ * orefl2 τ2 k) - θ2 (τ2 * k) = u2 k - θ2 (orefl2 τ2 k) := by
  have hr := orep2_orep2 τ2 k
  have hk : k = τ2 ^ oexp2 τ2 k * orep2 τ2 k := oexp2_spec τ2 k
  have e1 : τ2⁻¹ * orefl2 τ2 k = τ2 ^ (-oexp2 τ2 k - 1) * orep2 τ2 k := by
    show τ2⁻¹ * (τ2 ^ (-oexp2 τ2 k) * orep2 τ2 k) = _
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]
    congr 2; ring
  have e2 : τ2 * k = τ2 ^ (oexp2 τ2 k + 1) * orep2 τ2 k := by
    conv_lhs => rw [hk]
    rw [← mul_assoc, ← zpow_one_add, add_comm (1 : ℤ) (oexp2 τ2 k)]
  have e3 : orefl2 τ2 k = τ2 ^ (-oexp2 τ2 k) * orep2 τ2 k := rfl
  have e4 : u2 k = u2 (τ2 ^ oexp2 τ2 k * orep2 τ2 k) := by rw [← hk]
  rw [e1, e2, e3, e4]
  exact u2_key' _ hr _

/-- `t₀ ↦ U2 : z ↦ −z ∘ φ_τ + u2`. -/
noncomputable def U2 : Equiv.Perm (KH2 → ℤ) := trP2 u2 * negP2 KH2 * Jp2 τ2

theorem U2_apply (z : KH2 → ℤ) (k : KH2) : U2 z k = -z (orefl2 τ2 k) + u2 k := rfl

theorem U2_sq : U2 * U2 = 1 := by
  ext z k
  simp only [Equiv.Perm.mul_apply, U2_apply, Equiv.Perm.one_apply, orefl2_orefl2, u2_symm]
  ring

theorem UgT_sq : (U2 * tAct) * (U2 * tAct) = 1 := by
  ext z k
  have h1 : orefl2 τ2 (τ2⁻¹ * orefl2 τ2 k) = τ2 * k := by rw [orefl2_inv_mul, orefl2_orefl2]
  have hk := u2_key k
  simp only [Equiv.Perm.mul_apply, U2_apply, tAct_apply, Equiv.Perm.one_apply, h1, inv_mul_cancel_left]
  linarith

/-- The letters of `Gen 1` (involutions). -/
noncomputable def letter2 : Gen 1 → Equiv.Perm (KH2 → ℤ)
  | .x => negP2 KH2
  | .pad e => if e = 0 then Jp2 α2 else Jp2 α2 * aAct
  | .t _ => U2
  | .s _ => U2 * tAct

/-- The action of Tang's free group (two-generator presentation). -/
noncomputable def ψ2 : FreeGroup (Gen 1) →* Equiv.Perm (KH2 → ℤ) := FreeGroup.lift letter2

theorem ψ2_of (q : Gen 1) : ψ2 (FreeGroup.of q) = letter2 q := FreeGroup.lift_apply_of

theorem letter2_sq (q : Gen 1) : ψ2 (FreeGroup.of q) * ψ2 (FreeGroup.of q) = 1 := by
  rw [ψ2_of]
  cases q with
  | x => ext z k; simp [letter2, negP2]
  | t i => exact U2_sq
  | s i => exact UgT_sq
  | pad e =>
    simp only [letter2]
    split_ifs
    · exact Jp2_sq _
    · exact JLp2_sq α2

theorem letter2_AI (q : Gen 1) : IsAI (ψ2 (FreeGroup.of q)) := by
  rw [ψ2_of]
  have hU : IsAI U2 := ((isAI_trP2 _).mul isAI_negP2).mul (isAI_Jp2 _)
  have hT : IsAI tAct := (isAI_trP2 _).mul (isAI_Lp2 _)
  cases q with
  | x => exact isAI_negP2
  | t i => exact hU
  | s i => exact hU.mul hT
  | pad e =>
    simp only [letter2]
    split_ifs
    · exact isAI_Jp2 _
    · exact (isAI_Jp2 _).mul (isAI_Lp2 _)

theorem ψ2_substLetterP (j : Fin 2) : ψ2 (FreeGroup.mk (substLetterP j)) = ![aAct, tAct] j := by
  cases j using Fin.cases with
  | zero =>
    show ψ2 (FreeGroup.of (Gen.pad 0) * FreeGroup.of (Gen.pad 1)) = ![aAct, tAct] 0
    rw [map_mul, ψ2_of, ψ2_of]
    simp only [letter2, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false, Matrix.cons_val_zero]
    rw [← mul_assoc, Jp2_sq, one_mul]
  | succ i =>
    show ψ2 (FreeGroup.of (Gen.t i) * FreeGroup.of (Gen.s i)) = ![aAct, tAct] i.succ
    rw [map_mul, ψ2_of, ψ2_of]
    simp only [letter2, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
    rw [← mul_assoc, U2_sq, one_mul]

theorem ψ2_substWP (u : Word 2) : ψ2 (FreeGroup.mk (substWP u)) = evalW ![aAct, tAct] u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have e : substWP (p :: u) =
        (if p.2 then substLetterP p.1 else invW (substLetterP p.1)) ++ substWP u := by
      simp [substWP]
    rw [e, ← FreeGroup.mul_mk, map_mul, ih, evalW_cons]
    obtain ⟨i, b⟩ := p
    cases b
    · simp only [Bool.false_eq_true, if_false, mk_invW, map_inv, ψ2_substLetterP, cond_false]
    · simp only [if_true, ψ2_substLetterP, cond_true]

/-! ### Relators -/

theorem evalW_gP5_cfree : ∀ (r : Word 5), (∀ p ∈ r, p.1 ≠ 4) → evalW gP5 r = Lp2 (ι2 (evalW gK r))
  | [], _ => by simp
  | p :: r, h => by
    rw [evalW_cons, evalW_cons, evalW_gP5_cfree r (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      map_mul, map_mul]
    have hp := h p List.mem_cons_self
    have hg : gP5 p.1 = Lp2 (ι2 (gK p.1)) := by unfold gP5; rw [if_neg hp]
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hg]

theorem evalW_gK_arith {r : Word 5} (hr : r ∈ collatzRels) (hc : ∀ p ∈ r, p.1 ≠ 4) : evalW gK r = 1 := by
  have h1 := relators_hold r hr
  rw [evalW_gensCG_cfree r hc] at h1
  exact HNNExtension.of_injective _ (by rw [h1, map_one])

theorem relator5_isTr {r : Word 5} (hr : r ∈ collatzRels) : IsTr 1 (evalW gP5 r) := by
  have hr' := hr
  rw [collatzRels_eq] at hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalW_gP5_cfree _ (by decide), evalW_gK_arith hr (by decide), map_one, map_one]; exact IsTr.one 1
  · rw [evalW_gP5_cfree _ (by decide), evalW_gK_arith hr (by decide), map_one, map_one]; exact IsTr.one 1
  · rw [evalW_gP5_cfree _ (by decide), evalW_gK_arith hr (by decide), map_one, map_one]; exact IsTr.one 1
  · rw [evalW_gP5_cfree _ (by decide), evalW_gK_arith hr (by decide), map_one, map_one]; exact IsTr.one 1
  · have e : evalW gP5 [(4, true), (2, true), (4, false), (2, false)] =
        trP2 F2 * Lp2 (ι2 (hgen 1)) * (trP2 F2)⁻¹ * (Lp2 (ι2 (hgen 1)))⁻¹ := by
      simp [evalW, gP5, gK, hgen, mul_assoc]
    rw [e, comm_trP2]
    exact isTr_trP2 (fun k => by exact_mod_cast F2_lip 1 k)
  · have e : evalW gP5 [(4, true), (3, true), (4, false), (3, false)] =
        trP2 F2 * Lp2 (ι2 (hgen 2)) * (trP2 F2)⁻¹ * (Lp2 (ι2 (hgen 2)))⁻¹ := by
      simp [evalW, gP5, gK, hgen, mul_assoc]
    rw [e, comm_trP2]
    exact isTr_trP2 (fun k => by exact_mod_cast F2_lip 2 k)
  · have e : evalW gP5 [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false),
        (0, false)] = trP2 F2 * Lp2 (ι2 (hgen 0)) * (trP2 F2)⁻¹ * (Lp2 (ι2 (hgen 0)))⁻¹ := by
      rw [← bb1_eq]
      simp [evalW, gP5, gK, mul_assoc]
    rw [e, comm_trP2]
    exact isTr_trP2 (fun k => by exact_mod_cast F2_lip 0 k)

theorem relator2_isTr {r : Word 2} (hr : r ∈ twoGenRels collatzRels) : IsTr 1 (evalW ![aAct, tAct] r) := by
  obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hr
  rw [evalW_two]
  exact relator5_isTr hR

theorem normal2_isTr (g : GWord 1) (hg : g ∈ gListP (twoGenRels collatzRels)) :
    IsTr 2 (ψ2 (FreeGroup.mk g) * ψ2 (FreeGroup.mk g)) := by
  rcases List.mem_cons.1 hg with rfl | hg
  · simpa using IsTr.one (K := KH2) 2
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap] at hg
  rcases hg with (⟨q, -, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, -, w, ⟨r, hr, rfl⟩, rfl⟩
  · rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, letter2_sq]
    exact IsTr.one 2
  · rw [ψ2_substWP]
    exact (relator2_isTr hr).mul (relator2_isTr hr)
  · rw [show FreeGroup.mk ((q, true) :: substWP r) = FreeGroup.of q * FreeGroup.mk (substWP r) by
      show FreeGroup.mk ([(q, true)] ++ substWP r) = _
      rw [← FreeGroup.mul_mk]; rfl, map_mul, ψ2_substWP]
    set Q := ψ2 (FreeGroup.of q)
    set V := evalW ![aAct, tAct] r
    have hQ : Q⁻¹ = Q := inv_eq_of_mul_eq_one_right (letter2_sq q)
    have e : Q * V * (Q * V) = Q * V * Q⁻¹ * V := by rw [hQ]; group
    rw [e]
    exact ((letter2_AI q).cp 1 V (relator2_isTr hr)).mul (relator2_isTr hr)

/-! ### The target -/

theorem evalW_gP5_bnWordBin (n : ℕ) : evalW gP5 (bnWordBin n) = Lp2 (ι2 (collatzTower.emb (bb n))) := by
  have hga : gP5 ga = ((Lp2.comp ι2).comp collatzTower.emb) A := by simp [gP5, gK, ga]
  have hgb : gP5 gb = ((Lp2.comp ι2).comp collatzTower.emb) B0 := by simp [gP5, gK, gb]
  have ht : gP5 gt * gP5 ga = gP5 ga ^ 2 * gP5 gt := by
    simp only [gP5, gK, gt, ga, show (2 : Fin 5) ≠ 4 by decide, show (0 : Fin 5) ≠ 4 by decide, if_false]
    simp only [Matrix.cons_val]
    rw [← map_mul, ← map_mul, tL_A]
    simp only [map_mul, map_pow]
  rw [evalW_bnWordBin gP5 ht, evalW_bnWord_hom gP5 ((Lp2.comp ι2).comp collatzTower.emb) hga hgb]
  rfl

theorem ψ2_target (n : ℕ) :
    ψ2 (FreeGroup.mk (commWP (twoGenWord (collatzWordBin n)))) =
      trP2 (fun k => -2 * (F2 k - F2 ((ι2 (collatzTower.emb (bb n)))⁻¹ * k))) := by
  have hV : ψ2 (FreeGroup.mk (substWP (twoGenWord (collatzWordBin n)))) =
      trP2 (fun k => F2 k - F2 ((ι2 (collatzTower.emb (bb n)))⁻¹ * k)) := by
    rw [ψ2_substWP, evalW_two, collatzWordBin, commC]
    simp only [evalW_cons, evalW_append, evalW_invWord, cond_true, cond_false, evalW_gP5_bnWordBin]
    rw [show gP5 gc = trP2 F2 by simp [gP5, gc]]
    rw [← mul_assoc, ← mul_assoc, comm_trP2]
  have e : FreeGroup.mk (commWP (twoGenWord (collatzWordBin n))) =
      FreeGroup.of Gen.x * FreeGroup.mk (substWP (twoGenWord (collatzWordBin n))) * (FreeGroup.of Gen.x)⁻¹ *
        (FreeGroup.mk (substWP (twoGenWord (collatzWordBin n))))⁻¹ := by
    rw [commWP, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invW]
    rfl
  rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hV, ψ2_of]
  ext z k
  simp only [Equiv.Perm.mul_apply, letter2, negP2_apply, negP2_inv_apply, trP2_apply, trP2_inv_apply,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### The lower bound on reflections -/

/-- **`ℓ_refl ≥ 2 δ(n) + 1`** for the two-generator Collatz presentation (binary targets), for any letter
representation. -/
theorem refl_len_ge_collatz2 (ρ : LetterRep 1) (n : ℕ) (hn : ∃ k, collatz^[k] n = 1)
    (l : List (Fin (mTP (twoGenRels collatzRels))))
    (h : (l.map fun i => refl (ρ.vTP (twoGenRels collatzRels) i)).prod =
      ρ.LTP (twoGenRels collatzRels) (twoGenWord (collatzWordBin n))) :
    2 * cdist n + 1 ≤ l.length := by
  have hC : ∀ i, IsTr 2 (ψ2 (LetterRep.gw (TWP (twoGenRels collatzRels)) i) *
      ψ2 (LetterRep.gw (TWP (twoGenRels collatzRels)) i)) :=
    fun i => normal2_isTr _ (List.get_mem _ _)
  have hT := LetterRep.refl_len_discrepancy ρ (TWP (twoGenRels collatzRels)) ψ2 letter2_AI letter2_sq 2 hC
    (commWP (twoGenWord (collatzWordBin n))) l h
  rw [ψ2_target] at hT
  set hb := collatzTower.emb (bb n)
  have hv : |(-2 * (F2 (ι2 hb) - F2 ((ι2 hb)⁻¹ * ι2 hb)))| ≤ ((2 * l.length : ℕ) : ℤ) :=
    hT.apply_eq (v := fun k => -2 * (F2 k - F2 ((ι2 hb)⁻¹ * k))) (fun z => rfl) (ι2 hb)
  rw [inv_mul_cancel, ← map_one ι2, F2_ι, F2_ι] at hv
  simp only [fH, hlen_one, Nat.cast_zero, sub_zero] at hv
  have h2 : (2 : ℤ) * hlen hb ≤ 2 * l.length := by
    have := (abs_le.1 hv).1
    push_cast at this
    linarith
  have h3 : hlen hb ≤ l.length := by exact_mod_cast (by linarith : (hlen hb : ℤ) ≤ l.length)
  have hmem : (n : ℤ) ∈ compOne := (natCast_mem_compOne_iff n).2 hn
  have hlb : 2 * cdist n + 1 ≤ hlen hb := hlen_bb_ge hmem
  omega

end Collatz
