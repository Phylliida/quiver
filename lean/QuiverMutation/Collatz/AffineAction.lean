import QuiverMutation.Tang.Discrepancy
import QuiverMutation.Collatz.BrittonCount
import QuiverMutation.Collatz.Binary
import QuiverMutation.Tang.WordsNP

/-!
# The affine action of Tang's free group and `ℓ_refl ≥ |b_n|_H` (milestone D4)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §2.3. On `ℤ^K` (`K = collatzTower.P`), with `f = |·|_H` (`hlen`):

* `Lp g`: the left regular action `z ↦ z(g⁻¹ ·)`; `trP f`: translation by `f`; `negP`: `z ↦ −z`;
  `Jp g`: the coset-reversing involution of `⟨g⟩`-orbits (`orefl`), with `Jp g Lp g Jp g = Lp g⁻¹`.
* The generators `a, b, t, s, c` act by `Lp a, Lp b, Lp t, Lp s, trP f` (`gP`); the letters of `Gen 4` are split
  into involutions (`letterP`): `x ↦ negP`, `pad₀ ↦ J_a`, `pad₁ ↦ J_a L_a`, `tᵢ ↦ Jⱼ`, `sᵢ ↦ Jⱼ gPⱼ`, so that
  `ψ(subst u) = evalW gP u` (`psi_substWP`).
* The arithmetic relators act trivially, the acceptance relators `[c, t], [c, s], [c, b₁]` as translations by
  `f − L_h f`, bounded by `1` (`relator_isTr`); hence `ψ(g)²` is bounded by `2` for every normal `g` (`normal_isTr`).
* `ψ([x, subst [c, b_n]]) = trP (−2 (f − L_{b_n} f))`, whose value at `b_n` is `−2 |b_n|_H`.
* **`refl_len_ge_collatz`**: for any letter representation `ρ`, a word of `ℓ` reflections in the normals of the
  five-generator Collatz presentation with product `L_{[c, b_n]}` (binary spelling) has `ℓ ≥ 2 δ(n) + 1`.
-/

namespace Collatz

open Tang WordProblem

/-- The group carrying the action. -/
abbrev KP := collatzTower.P

/-! ### Affine maps of `ℤ^K` -/

/-- The left regular action on coordinates. -/
noncomputable def Lp : KP →* Equiv.Perm (KP → ℤ) where
  toFun h :=
    { toFun := fun z k => z (h⁻¹ * k)
      invFun := fun z k => z (h * k)
      left_inv := fun z => by funext k; simp [mul_assoc]
      right_inv := fun z => by funext k; simp [mul_assoc] }
  map_one' := by ext z k; simp
  map_mul' g h := by ext z k; simp [mul_assoc]

theorem Lp_apply (h : KP) (z : KP → ℤ) (k : KP) : Lp h z k = z (h⁻¹ * k) := rfl

theorem Lp_inv_apply (h : KP) (z : KP → ℤ) (k : KP) : (Lp h)⁻¹ z k = z (h * k) := rfl

/-- `z ↦ −z`. -/
def negP : Equiv.Perm (KP → ℤ) := Equiv.neg _

/-- Translation by `f`. -/
def trP (f : KP → ℤ) : Equiv.Perm (KP → ℤ) := Equiv.addRight f

/-- `z ↦ z ∘ σ`. -/
def permComp (σ : Equiv.Perm KP) : Equiv.Perm (KP → ℤ) where
  toFun z := z ∘ σ
  invFun z := z ∘ σ.symm
  left_inv z := by funext k; simp
  right_inv z := by funext k; simp

theorem trP_apply (f z : KP → ℤ) : trP f z = z + f := rfl

theorem trP_inv_apply (f z : KP → ℤ) : (trP f)⁻¹ z = z - f := by
  simp [trP, Equiv.Perm.inv_def, sub_eq_add_neg]

theorem negP_apply (z : KP → ℤ) : negP z = -z := rfl

theorem negP_inv_apply (z : KP → ℤ) : negP⁻¹ z = -z := rfl

/-! ### Coset-reversing involutions -/

section Orefl

variable (g : KP)

/-- The orbits of left multiplication by `⟨g⟩`. -/
def oSetoid : Setoid KP where
  r a b := ∃ n : ℤ, b = g ^ n * a
  iseqv := ⟨fun a => ⟨0, by simp⟩,
    fun {a b} ⟨n, h⟩ => ⟨-n, by rw [h, ← mul_assoc, ← zpow_add]; simp⟩,
    fun {a b c} ⟨n, h⟩ ⟨m, h'⟩ => ⟨m + n, by rw [h', h, ← mul_assoc, ← zpow_add]⟩⟩

/-- The chosen representative of the orbit of `a`. -/
noncomputable def orep (a : KP) : KP := @Quotient.out _ (oSetoid g) (@Quotient.mk _ (oSetoid g) a)

theorem orep_rel (a : KP) : ∃ n : ℤ, a = g ^ n * orep g a :=
  @Quotient.mk_out _ (oSetoid g) a

/-- The exponent of `a` over its representative. -/
noncomputable def oexp (a : KP) : ℤ := Classical.choose (orep_rel g a)

theorem oexp_spec (a : KP) : a = g ^ oexp g a * orep g a := Classical.choose_spec (orep_rel g a)

theorem orep_eq {a b : KP} (h : ∃ n : ℤ, b = g ^ n * a) : orep g b = orep g a := by
  unfold orep
  congr 1
  exact @Quotient.sound _ (oSetoid g) b a (by obtain ⟨n, rfl⟩ := h; exact ⟨-n, by rw [← mul_assoc, ← zpow_add]; simp⟩)

/-- The coset-reversing map `g^n r ↦ g^{−n} r`. -/
noncomputable def orefl (a : KP) : KP := g ^ (-oexp g a) * orep g a

theorem zpow_eq_of_mul {a r : KP} {n m : ℤ} (ha : a = g ^ n * r) (hb : a = g ^ m * r) : g ^ n = g ^ m := by
  rw [ha] at hb; exact mul_right_cancel hb

theorem orefl_mul (a : KP) : orefl g (g * a) = g⁻¹ * orefl g a := by
  have hr : orep g (g * a) = orep g a := orep_eq g ⟨1, by simp⟩
  have h1 : g * a = g ^ oexp g (g * a) * orep g a := by rw [← hr]; exact oexp_spec g (g * a)
  have h2 : g * a = g ^ (oexp g a + 1) * orep g a := by
    conv_lhs => rw [oexp_spec g a]
    rw [← mul_assoc, ← zpow_one_add, add_comm]
  have he : g ^ oexp g (g * a) = g ^ (oexp g a + 1) := zpow_eq_of_mul g h1 h2
  have he' : g ^ (-oexp g (g * a)) = g ^ (-(oexp g a + 1)) := by rw [zpow_neg, zpow_neg, he]
  unfold orefl
  rw [hr, he', ← mul_assoc, ← zpow_neg_one, ← zpow_add]
  rw [show -1 + -oexp g a = -(oexp g a + 1) by ring]

theorem orefl_orefl (a : KP) : orefl g (orefl g a) = a := by
  set n := oexp g a
  set r := orep g a
  have ha : a = g ^ n * r := oexp_spec g a
  have hb : orefl g a = g ^ (-n) * r := rfl
  have hrb : orep g (orefl g a) = r := orep_eq g ⟨-n + -n, by
    rw [hb]
    conv_rhs => rw [ha]
    rw [← mul_assoc, ← zpow_add]
    congr 2; ring⟩
  have h1 : orefl g a = g ^ oexp g (orefl g a) * r := by rw [← hrb]; exact oexp_spec g _
  have he : g ^ oexp g (orefl g a) = g ^ (-n) := zpow_eq_of_mul g h1 hb
  show g ^ (-oexp g (orefl g a)) * orep g (orefl g a) = a
  rw [hrb, zpow_neg, he, ← zpow_neg, neg_neg, ← ha]

/-- The coset-reversing involution as a permutation. -/
noncomputable def oreflPerm : Equiv.Perm KP := Function.Involutive.toPerm (orefl g) (orefl_orefl g)

/-- `Jp g : z ↦ z ∘ orefl g`. -/
noncomputable def Jp : Equiv.Perm (KP → ℤ) := permComp (oreflPerm g)

theorem Jp_apply (z : KP → ℤ) (k : KP) : Jp g z k = z (orefl g k) := rfl

theorem Jp_sq : Jp g * Jp g = 1 := by
  ext z k; simp [Jp_apply, orefl_orefl]

theorem JLp_sq : (Jp g * Lp g) * (Jp g * Lp g) = 1 := by
  ext z k
  simp only [Equiv.Perm.mul_apply, Jp_apply, Lp_apply, Equiv.Perm.one_apply]
  congr 1
  have := orefl_mul g (g⁻¹ * orefl g k)
  rw [mul_inv_cancel_left, orefl_orefl] at this
  rw [← this]

end Orefl

/-! ### Affine isometries -/

theorem isAI_negP : IsAI negP := ⟨id, -1, Or.inr rfl, 0, fun z => by funext j; simp [negP]⟩

theorem isAI_trP (f : KP → ℤ) : IsAI (trP f) := ⟨id, 1, Or.inl rfl, f, fun z => by funext j; simp [trP]⟩

theorem isAI_Lp (h : KP) : IsAI (Lp h) :=
  ⟨fun k => h⁻¹ * k, 1, Or.inl rfl, 0, fun z => by funext j; simp [Lp_apply]⟩

theorem isAI_Jp (g : KP) : IsAI (Jp g) := ⟨orefl g, 1, Or.inl rfl, 0, fun z => by funext j; simp [Jp_apply]⟩

/-! ### The action -/

/-- The weight `f = |·|_H`. -/
noncomputable def fH : KP → ℤ := fun k => (hlen k : ℤ)

/-- The generators `a, b, t, s` in `K` (`c ↦ 1`, unused). -/
noncomputable def gK : Fin 5 → KP := ![collatzTower.emb A, collatzTower.emb B0, tL, sL, 1]

/-- The action of the generators `a, b, t, s, c`. -/
noncomputable def gP (j : Fin 5) : Equiv.Perm (KP → ℤ) := if j = 4 then trP fH else Lp (gK j)

/-- The involutions splitting the generators. -/
noncomputable def jP (j : Fin 5) : Equiv.Perm (KP → ℤ) := if j = 4 then negP else Jp (gK j)

theorem jP_sq (j : Fin 5) : jP j * jP j = 1 := by
  unfold jP; split_ifs
  · ext z k; simp [negP]
  · exact Jp_sq _

theorem jgP_sq (j : Fin 5) : (jP j * gP j) * (jP j * gP j) = 1 := by
  unfold jP gP; split_ifs
  · ext z k; simp [negP, trP]
  · exact JLp_sq _

theorem isAI_jP (j : Fin 5) : IsAI (jP j) := by
  unfold jP; split_ifs
  · exact isAI_negP
  · exact isAI_Jp _

theorem isAI_gP (j : Fin 5) : IsAI (gP j) := by
  unfold gP; split_ifs
  · exact isAI_trP _
  · exact isAI_Lp _

/-- The letters of `Gen 4` (involutions). -/
noncomputable def letterP : Gen 4 → Equiv.Perm (KP → ℤ)
  | .x => negP
  | .pad e => if e = 0 then jP 0 else jP 0 * gP 0
  | .t i => jP i.succ
  | .s i => jP i.succ * gP i.succ

/-- The action of Tang's free group. -/
noncomputable def ψA : FreeGroup (Gen 4) →* Equiv.Perm (KP → ℤ) := FreeGroup.lift letterP

theorem ψA_of (q : Gen 4) : ψA (FreeGroup.of q) = letterP q := FreeGroup.lift_apply_of

theorem letter_sq (q : Gen 4) : ψA (FreeGroup.of q) * ψA (FreeGroup.of q) = 1 := by
  rw [ψA_of]
  cases q with
  | x => ext z k; simp [letterP, negP]
  | t i => exact jP_sq _
  | s i => exact jgP_sq _
  | pad e =>
    simp only [letterP]
    split_ifs
    · exact jP_sq _
    · exact jgP_sq _

theorem letter_AI (q : Gen 4) : IsAI (ψA (FreeGroup.of q)) := by
  rw [ψA_of]
  cases q with
  | x => exact isAI_negP
  | t i => exact isAI_jP _
  | s i => exact (isAI_jP _).mul (isAI_gP _)
  | pad e =>
    simp only [letterP]
    split_ifs
    · exact isAI_jP _
    · exact (isAI_jP _).mul (isAI_gP _)

theorem ψA_substLetterP (j : Fin 5) : ψA (FreeGroup.mk (substLetterP j)) = gP j := by
  cases j using Fin.cases with
  | zero =>
    show ψA (FreeGroup.of (Gen.pad 0) * FreeGroup.of (Gen.pad 1)) = gP 0
    rw [map_mul, ψA_of, ψA_of]
    simp only [letterP, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    simp only [← mul_assoc, jP_sq, one_mul]
  | succ i =>
    show ψA (FreeGroup.of (Gen.t i) * FreeGroup.of (Gen.s i)) = gP i.succ
    rw [map_mul, ψA_of, ψA_of]
    simp only [letterP]
    simp only [← mul_assoc, jP_sq, one_mul]

theorem ψA_substWP (u : Word 5) : ψA (FreeGroup.mk (substWP u)) = evalW gP u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have e : substWP (p :: u) =
        (if p.2 then substLetterP p.1 else invW (substLetterP p.1)) ++ substWP u := by
      simp [substWP]
    rw [e, ← FreeGroup.mul_mk, map_mul, ih, evalW_cons]
    obtain ⟨i, b⟩ := p
    cases b
    · simp only [Bool.false_eq_true, if_false, mk_invW, map_inv, ψA_substLetterP, cond_false]
    · simp only [if_true, ψA_substLetterP, cond_true]

/-! ### Relators -/

theorem comm_trP (f : KP → ℤ) (h : KP) :
    trP f * Lp h * (trP f)⁻¹ * (Lp h)⁻¹ = trP (fun k => f k - f (h⁻¹ * k)) := by
  ext z k
  simp only [Equiv.Perm.mul_apply, trP_apply, trP_inv_apply, Lp_apply, Lp_inv_apply, Pi.add_apply,
    Pi.sub_apply, mul_inv_cancel_left]
  ring

theorem isTr_trP {c : ℕ} {v : KP → ℤ} (hv : ∀ k, |v k| ≤ c) : IsTr c (trP v) :=
  ⟨v, hv, fun z => rfl⟩

theorem hlen_one : hlen (1 : KP) = 0 := by
  have := hlen_le (k := (1 : KP)) (w := []) rfl
  simpa using this

/-- `|f(k) − f(h⁻¹ k)| ≤ 1` for the generators of `H`. -/
theorem fH_lip (i : Fin 3) (k : KP) : |fH k - fH ((hgen i)⁻¹ * k)| ≤ 1 := by
  have h := hlen_gen_mul_bound (i, false) k
  simp only [Bool.false_eq_true, if_false] at h
  simp only [fH]
  rw [abs_le]
  constructor <;> omega

theorem evalW_gP_cfree : ∀ (r : Word 5), (∀ p ∈ r, p.1 ≠ 4) → evalW gP r = Lp (evalW gK r)
  | [], _ => by simp
  | p :: r, h => by
    rw [evalW_cons, evalW_cons, evalW_gP_cfree r (fun q hq => h q (List.mem_cons_of_mem _ hq)), map_mul]
    have hp := h p List.mem_cons_self
    have hg : gP p.1 = Lp (gK p.1) := by unfold gP; rw [if_neg hp]
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hg]

theorem gensCG_eq (j : Fin 5) (hj : j ≠ 4) : gensCG j = HNNExtension.of (gK j) := by
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hj

theorem evalW_gensCG_cfree : ∀ (r : Word 5), (∀ p ∈ r, p.1 ≠ 4) →
    evalW gensCG r = HNNExtension.of (evalW gK r)
  | [], _ => by simp
  | p :: r, h => by
    rw [evalW_cons, evalW_cons, evalW_gensCG_cfree r (fun q hq => h q (List.mem_cons_of_mem _ hq)), map_mul]
    rw [gensCG_eq p.1 (h p List.mem_cons_self)]
    obtain ⟨i, b⟩ := p
    cases b <;> simp

/-- An arithmetic relator acts trivially. -/
theorem evalW_gP_arith {r : Word 5} (hr : r ∈ collatzRels) (hc : ∀ p ∈ r, p.1 ≠ 4) : evalW gP r = 1 := by
  rw [evalW_gP_cfree r hc]
  have h1 := relators_hold r hr
  rw [evalW_gensCG_cfree r hc] at h1
  have : evalW gK r = 1 := HNNExtension.of_injective _ (by rw [h1, map_one])
  rw [this, map_one]

theorem bb1_eq : collatzTower.emb A * collatzTower.emb B0 * (collatzTower.emb A)⁻¹ = hgen 0 := by
  show _ = collatzTower.emb (bb 1)
  rw [bb_eq, zpow_one, zpow_neg_one, map_mul, map_mul, map_inv]

/-- **Every relator acts as a translation bounded by `1`.** -/
theorem relator_isTr {r : Word 5} (hr : r ∈ collatzRels) : IsTr 1 (evalW gP r) := by
  have hr' := hr
  rw [collatzRels_eq] at hr'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [evalW_gP_arith hr (by decide)]; exact IsTr.one 1
  · rw [evalW_gP_arith hr (by decide)]; exact IsTr.one 1
  · rw [evalW_gP_arith hr (by decide)]; exact IsTr.one 1
  · rw [evalW_gP_arith hr (by decide)]; exact IsTr.one 1
  · have e : evalW gP [(4, true), (2, true), (4, false), (2, false)] =
        trP fH * Lp (hgen 1) * (trP fH)⁻¹ * (Lp (hgen 1))⁻¹ := by
      simp [evalW, gP, gK, hgen, mul_assoc]
    rw [e, comm_trP]
    exact isTr_trP (fun k => by exact_mod_cast fH_lip 1 k)
  · have e : evalW gP [(4, true), (3, true), (4, false), (3, false)] =
        trP fH * Lp (hgen 2) * (trP fH)⁻¹ * (Lp (hgen 2))⁻¹ := by
      simp [evalW, gP, gK, hgen, mul_assoc]
    rw [e, comm_trP]
    exact isTr_trP (fun k => by exact_mod_cast fH_lip 2 k)
  · have e : evalW gP [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false), (0, false)] =
        trP fH * Lp (hgen 0) * (trP fH)⁻¹ * (Lp (hgen 0))⁻¹ := by
      rw [← bb1_eq]
      simp [evalW, gP, gK, mul_assoc]
    rw [e, comm_trP]
    exact isTr_trP (fun k => by exact_mod_cast fH_lip 0 k)

/-! ### Normals -/

theorem normal_isTr (g : GWord 4) (hg : g ∈ gListP collatzRels) :
    IsTr 2 (ψA (FreeGroup.mk g) * ψA (FreeGroup.mk g)) := by
  rcases List.mem_cons.1 hg with rfl | hg
  · simpa using IsTr.one (K := KP) 2
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap] at hg
  rcases hg with (⟨q, -, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, -, w, ⟨r, hr, rfl⟩, rfl⟩
  · rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, letter_sq]
    exact IsTr.one 2
  · rw [ψA_substWP]
    exact (relator_isTr hr).mul (relator_isTr hr)
  · rw [show FreeGroup.mk ((q, true) :: substWP r) = FreeGroup.of q * FreeGroup.mk (substWP r) by
      show FreeGroup.mk ([(q, true)] ++ substWP r) = _
      rw [← FreeGroup.mul_mk]; rfl, map_mul, ψA_substWP]
    set Q := ψA (FreeGroup.of q)
    set V := evalW gP r
    have hQ : Q⁻¹ = Q := inv_eq_of_mul_eq_one_right (letter_sq q)
    have e : Q * V * (Q * V) = Q * V * Q⁻¹ * V := by rw [hQ]; group
    rw [e]
    exact ((letter_AI q).cp 1 V (relator_isTr hr)).mul (relator_isTr hr)

/-! ### The target -/

theorem tL_A : tL * collatzTower.emb A = collatzTower.emb A ^ 2 * tL := by
  have h := tL_rel A
  rw [θ_A, θ_A, zpow_one] at h
  rw [h, map_zpow, zpow_two, pow_two]

theorem evalW_gP_bnWordBin (n : ℕ) : evalW gP (bnWordBin n) = Lp (collatzTower.emb (bb n)) := by
  have hga : gP ga = (Lp.comp collatzTower.emb) A := by simp [gP, gK, ga]
  have hgb : gP gb = (Lp.comp collatzTower.emb) B0 := by simp [gP, gK, gb]
  have ht : gP gt * gP ga = gP ga ^ 2 * gP gt := by
    simp only [gP, gK, gt, ga, show (2 : Fin 5) ≠ 4 by decide, show (0 : Fin 5) ≠ 4 by decide, if_false]
    simp only [Matrix.cons_val]
    rw [← map_mul, tL_A, map_mul, map_pow]
  rw [evalW_bnWordBin gP ht, evalW_bnWord_hom gP (Lp.comp collatzTower.emb) hga hgb]
  rfl

theorem ψA_target (n : ℕ) :
    ψA (FreeGroup.mk (commWP (collatzWordBin n))) =
      trP (fun k => -2 * (fH k - fH ((collatzTower.emb (bb n))⁻¹ * k))) := by
  set h := collatzTower.emb (bb n)
  have hV : ψA (FreeGroup.mk (substWP (collatzWordBin n))) = trP (fun k => fH k - fH (h⁻¹ * k)) := by
    rw [ψA_substWP, collatzWordBin, commC]
    simp only [evalW_cons, evalW_append, evalW_invWord, cond_true, cond_false, evalW_gP_bnWordBin]
    rw [show gP gc = trP fH by simp [gP, gc]]
    rw [← mul_assoc, ← mul_assoc, comm_trP]
  have e : FreeGroup.mk (commWP (collatzWordBin n)) =
      FreeGroup.of Gen.x * FreeGroup.mk (substWP (collatzWordBin n)) * (FreeGroup.of Gen.x)⁻¹ *
        (FreeGroup.mk (substWP (collatzWordBin n)))⁻¹ := by
    rw [commWP, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invW]
    rfl
  rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hV, ψA_of]
  ext z k
  simp only [Equiv.Perm.mul_apply, letterP, negP_apply, negP_inv_apply, trP_apply, trP_inv_apply,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### The lower bound on reflections -/

/-- **`ℓ_refl ≥ 2 δ(n) + 1`** for the five-generator Collatz presentation (binary targets), for any letter
representation. -/
theorem refl_len_ge_collatz (ρ : LetterRep 4) (n : ℕ) (hn : ∃ k, collatz^[k] n = 1)
    (l : List (Fin (mTP collatzRels)))
    (h : (l.map fun i => refl (ρ.vTP collatzRels i)).prod = ρ.LTP collatzRels (collatzWordBin n)) :
    2 * cdist n + 1 ≤ l.length := by
  have hC : ∀ i, IsTr 2 (ψA (LetterRep.gw (TWP collatzRels) i) * ψA (LetterRep.gw (TWP collatzRels) i)) :=
    fun i => normal_isTr _ (List.get_mem _ _)
  have hT := LetterRep.refl_len_discrepancy ρ (TWP collatzRels) ψA letter_AI letter_sq 2 hC
    (commWP (collatzWordBin n)) l h
  rw [ψA_target] at hT
  set hb := collatzTower.emb (bb n)
  have hv : |(-2 * (fH hb - fH (hb⁻¹ * hb)))| ≤ ((2 * l.length : ℕ) : ℤ) :=
    hT.apply_eq (v := fun k => -2 * (fH k - fH (hb⁻¹ * k))) (fun z => rfl) hb
  rw [inv_mul_cancel] at hv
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
