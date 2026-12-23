import QuiverMutation.SimpleDesc.PhaseLinBfs
import QuiverMutation.SimpleDesc.PhaseLinRatio

/-!
# LPB: scales, totals and the linear phase bound (`LPB-PROOF.md` §7, Theorem LPB, Corollary LPB-L)

* `exists_wdata`: every reset has a connected witness with a charge label (choice of the `WData`);
* `good_card`: in a group, the members with bounded charges fall into `≤ 12 + μ_t + D_t` dyadic scales per label;
* `grp_total`: the count of one group;
* `descendPh_phases_le` (**Theorem LPB**) and `descendPhL_valid` (**Corollary LPB-L**).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

lemma logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

lemma logb_two_rpow (x : ℝ) : Real.logb 2 ((2 : ℝ) ^ x) = x := Real.logb_rpow (by norm_num) (by norm_num)

/-- A nonempty subset of a component closed under adjacency is the whole component. -/
lemma comp_conn {G : Mat n} (hsym : ∀ a b, G a b = G b a) {A : Finset (Fin n)} {a : Fin n}
    (X : Finset (Fin n)) (hX : X ⊆ comp G A a) (hne : X.Nonempty)
    (hcl : ∀ x ∈ X, ∀ b ∈ comp G A a, G x b ≠ 0 → b ∈ X) : X = comp G A a := by
  obtain ⟨x, hx⟩ := hne
  have ha : a ∈ X := by
    have hp := mem_comp_path G A hsym (hX hx)
    suffices h : ∀ c : comp G A a, Relation.ReflTransGen (fun p q : comp G A a => G p q ≠ 0)
        ⟨a, self_mem_comp G A a⟩ c → c.1 ∈ X → a ∈ X from h _ hp hx
    intro c hc
    induction hc with
    | refl => exact id
    | tail _ hbc ih =>
      intro hcX
      exact ih (hcl _ hcX _ (Subtype.prop _) (by rw [hsym]; exact hbc))
  refine Subset.antisymm hX ?_
  have key : ∀ k ≤ n, (reachStep G A)^[k] {a} ⊆ X := by
    intro k
    induction k with
    | zero => intro _; exact singleton_subset_iff.2 ha
    | succ k ih =>
      intro hk l hl
      have hl0 := hl
      rw [Function.iterate_succ_apply'] at hl
      rcases mem_union.1 hl with h | h
      · exact ih (by omega) h
      · obtain ⟨-, m, hm, hlm⟩ := mem_filter.1 h
        exact hcl m (ih (by omega) hm) l (iterate_le G A {a} hk hl0) (by rw [hsym]; exact hlm)
  exact key n le_rfl

section Total

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ}

variable (hr : RunOK U h₀ P F s)
include hr

/-- **Witness data exist**: every reset has a connected `231`-witness inside its occupied set and a charge label
maximizing the phase total on it. -/
theorem exists_wdata (R : ℕ × ℕ) (hR : R ∈ Rs F s B) :
    ∃ K : Finset (Fin n), ∃ v : Vec n, ∃ j : Fin n, ResetW F s R.1 R.2 K v ∧ j ∈ K ∧
      (∀ a ∈ K, Tot F s R a ≤ Tot F s R j) ∧
      ∀ X ⊆ K, X.Nonempty → (∀ a ∈ X, ∀ b ∈ K, (ctxAt F s R.1).G a b ≠ 0 → b ∈ X) → X = K := by
  classical
  obtain ⟨-, hC, hlt⟩ := mem_Rs.1 hR
  obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  obtain ⟨K₀, v, hK₀, hne₀, h10, hW⟩ := reset_witness hcO ct.tr hlt
  obtain ⟨a, ha⟩ := hne₀
  set c := ctxAt F s R.1
  have hsym : ∀ p q, c.G p q = c.G q p := fun p q => by
    show symA c.E p q = symA c.E q p
    simp only [symA, Matrix.add_apply, Matrix.transpose_apply, add_comm]
  set K := comp c.G K₀ a with hKdef
  have hKsub : K ⊆ K₀ := comp_subset c.G K₀ ha
  have hS : ∀ l ∈ K₀, c.inS l := fun l hl => (ct.tr R.2 hlt).1.inS l (hK₀ hl)
  have hWK : Witness (SG c) K v 231 := witness_sub hW hKsub fun i hi hni m hm => by
    simp only [SG, gcmOn, mem_filter, mem_univ, true_and, hS i hi, hS m (hKsub hm), and_self, if_true]
    by_contra h
    exact hni (comp_closed c.G K₀ hm hi h)
  have hKne : K.Nonempty := ⟨a, self_mem_comp c.G K₀ a⟩
  obtain ⟨j, hj, hjmax⟩ := K.exists_max_image (Tot F s R) hKne
  refine ⟨K, v, j, ⟨hC, hlt, hKsub.trans hK₀, hKne, (card_le_card hKsub).trans h10, hWK⟩, hj, hjmax,
    fun X hX hXne hcl => comp_conn hsym X hX hXne hcl⟩

variable {d : WData n}

/-- **Dyadic scales in a group** (`LPB-PROOF.md` §7): the members whose witness has charges `< 2^9 M_t`
(`M_t = 2^μ_t`) number at most `18480 (n − 1) (12 + μ_t + D_t)`. -/
theorem good_card (hd : WOK F s B d) (Z : ℕ) {t : ℕ} (hne : (Grp F s B d t).Nonempty) :
    (((Grp F s B d t).filter (fun R => ∀ k ∈ d.K R,
        (Tot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ (mu F s B d Z t))).card : ℝ) ≤
      18480 * ((n - 1 : ℕ) : ℝ) * (12 + mu F s B d Z t + Dl F s B d t) := by
  classical
  set ℓ := (ctxAt F s t).y with hℓ
  set μ := mu F s B d Z t with hμ
  set a : ℤ := (traj F s t).h ℓ with ha
  set b : ℤ := (traj F s (first F s B d t).1).h ℓ with hb
  have hapos : (0 : ℝ) < a := by exact_mod_cast (hr.finv t).pos ℓ
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (hr.finv _).pos ℓ
  have hμ0 : 0 ≤ μ := mu_nonneg hr Z t
  have hlogb : 0 ≤ Real.logb 2 (b : ℝ) := logb_h_nonneg hr _ ℓ
  set x : ℝ := Real.logb 2 (a : ℝ) - 2 with hx
  set y : ℝ := 9 + μ + Real.logb 2 (b : ℝ) with hy
  set Good := (Grp F s B d t).filter (fun R => ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ)
  set Sc := Ico ⌈x⌉₊ ⌈y⌉₊
  -- the amount of a good member lies in the scale range, and its label is not `ℓ`
  have hmem : ∀ R ∈ Good, d.j R ∈ univ.erase ℓ ∧ Nat.log 2 (amtR F s d R).toNat ∈ Sc ∧
      (2 : ℤ) ^ Nat.log 2 (amtR F s d R).toNat ≤ amtR F s d R ∧
      amtR F s d R < 2 ^ (Nat.log 2 (amtR F s d R).toNat + 1) := by
    intro R hRG
    obtain ⟨hR, hgood⟩ := mem_filter.1 hRG
    obtain ⟨hRs, -, hRt, -, hsl⟩ := grp_spec hR
    obtain ⟨-, hC, hlt⟩ := mem_Rs.1 hRs
    have hyR : (ctxAt F s R.1).y = ℓ := hsl
    obtain ⟨hmono, hbig, hH⟩ := reset_basic hr hC hlt
    obtain ⟨x', hc, hF, ct, -⟩ := callAt_data hr hC
    have hjK := hd.mem R hRs
    have hfired := (ct.tr R.2 hlt).1.fired (d.j R) ((hd.rw R hRs).sub hjK)
    obtain ⟨hnn, -, -⟩ := ws_facts hr hC
    set W := (ctxAt F s R.1).wsq F (R.2 + 1)
    set ht := (ctxAt F s R.1).ht W
    have hhW : 0 ≤ (ctxAt F s R.1).h ⬝ᵥ W :=
      sum_nonneg fun l _ => mul_nonneg ((hr.finv R.1).pos l).le (hnn _ hlt l)
    have hHt : ht ≤ (ctxAt F s R.1).H := by
      show (ctxAt F s R.1).h (ctxAt F s R.1).y - (ctxAt F s R.1).h ⬝ᵥ W ≤ (ctxAt F s R.1).H
      unfold Ctx.H; linarith
    have hHa : a ≤ (ctxAt F s R.1).H := by
      show (traj F s t).h ℓ ≤ (traj F s R.1).h (ctxAt F s R.1).y
      rw [hyR]; exact hr.hanti hRt ℓ
    have hHb : (ctxAt F s R.1).H ≤ b := by
      show (traj F s R.1).h (ctxAt F s R.1).y ≤ (traj F s (first F s B d t).1).h ℓ
      rw [hyR]; exact hr.hanti ((first_spec hne).2 R hR) ℓ
    have hT1 : 1 ≤ Tot F s R (d.j R) := by
      show 1 ≤ W (d.j R) - (ctxAt F s R.1).wsq F R.2 (d.j R); omega
    have hamt : amtR F s d R = ht * Tot F s R (d.j R) := rfl
    have hht0 : 0 < ht := by omega
    have hu1 : 31 * a < 32 * amtR F s d R := by
      rw [hamt]; nlinarith
    have hu2 : (amtR F s d R : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ * b := by
      have hT := hgood _ hjK
      have hM0 : (0 : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ := by positivity
      have h1 : (ht : ℝ) * (Tot F s R (d.j R) : ℝ) < ht * (2 ^ 9 * (2 : ℝ) ^ μ) :=
        mul_lt_mul_of_pos_left hT (by exact_mod_cast hht0)
      have h2 : (ht : ℝ) ≤ b := by exact_mod_cast hHt.trans hHb
      rw [hamt]; push_cast
      nlinarith
    -- the label is in `S`, hence `≠ ℓ`
    have hjS := (hd.rw R hRs).inS hr _ hjK
    have hjℓ : d.j R ≠ ℓ := fun e => by
      unfold Ctx.inS Ctx.H at hjS
      rw [hyR, e] at hjS
      have : (ctxAt F s R.1).h ℓ = (traj F s R.1).h ℓ := rfl
      have := (hr.finv R.1).pos ℓ
      omega
    -- scales
    set u := amtR F s d R
    have hu0 : 1 ≤ u := by have := (hr.finv t).pos ℓ; omega
    set m := u.toNat
    have hmu : (m : ℤ) = u := Int.toNat_of_nonneg (by omega)
    have hm0 : m ≠ 0 := by omega
    have hk1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
    have hk2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hk1z : (2 : ℤ) ^ Nat.log 2 m ≤ u := by rw [← hmu]; exact_mod_cast hk1
    have hk2z : u < 2 ^ (Nat.log 2 m + 1) := by rw [← hmu]; exact_mod_cast hk2
    refine ⟨mem_erase.2 ⟨hjℓ, mem_univ _⟩, mem_Ico.2 ⟨?_, ?_⟩, hk1z, hk2z⟩
    · -- lower end: `log₂ a − 2 ≤ k`
      apply Nat.ceil_le.2
      have h1 : (a : ℝ) < 2 ^ (Nat.log 2 m + 2) := by
        have h31 : (31 : ℝ) * a < 32 * u := by exact_mod_cast hu1
        have h2 : (u : ℝ) < 2 ^ (Nat.log 2 m + 1) := by exact_mod_cast hk2z
        have e : (2 : ℝ) ^ (Nat.log 2 m + 2) = 2 * 2 ^ (Nat.log 2 m + 1) := by ring
        rw [e]; nlinarith
      have h2 := Real.logb_lt_logb (b := 2) (by norm_num) hapos h1
      rw [logb_two_pow] at h2
      push_cast at h2
      rw [hx]; linarith
    · -- upper end: `k < 9 + μ + log₂ b`
      apply Nat.lt_ceil.2
      have h1 : (2 : ℝ) ^ Nat.log 2 m < 2 ^ 9 * (2 : ℝ) ^ μ * b := by
        have : ((2 : ℤ) ^ Nat.log 2 m : ℝ) ≤ u := by exact_mod_cast hk1z
        push_cast at this
        linarith
      have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h1
      rw [logb_two_pow, Real.logb_mul (by positivity) (ne_of_gt hbpos),
        Real.logb_mul (by positivity) (by positivity), logb_two_pow, logb_two_rpow] at h2
      rw [hy]; push_cast at h2; linarith
  -- counting
  have hsub : Good ⊆ ((univ.erase ℓ) ×ˢ Sc).biUnion (fun p => (Grp F s B d t).filter (fun R =>
      d.j R = p.1 ∧ 2 ^ p.2 ≤ amtR F s d R ∧ amtR F s d R < 2 ^ (p.2 + 1))) := by
    intro R hRG
    obtain ⟨h1, h2, h3, h4⟩ := hmem R hRG
    rw [mem_biUnion]
    exact ⟨(d.j R, Nat.log 2 (amtR F s d R).toNat), mem_product.2 ⟨h1, h2⟩,
      mem_filter.2 ⟨(mem_filter.1 hRG).1, rfl, h3, h4⟩⟩
  have hcard : Good.card ≤ (n - 1) * Sc.card * 18480 := by
    calc Good.card ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ p ∈ (univ.erase ℓ) ×ˢ Sc, 18480 := sum_le_sum fun p _ => dyadic_le hr hd t p.1 p.2
      _ = (n - 1) * Sc.card * 18480 := by
        rw [sum_const, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have hSc : (Sc.card : ℝ) ≤ y - x + 1 := by
    simp only [Sc, Nat.card_Ico]
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    have hDl := Dl_nonneg hr (B := B) (d := d) t
    have hyx : y - x + 1 = 12 + μ + Dl F s B d t := by rw [hy, hx]; unfold Dl; ring
    by_cases h : ⌈x⌉₊ ≤ ⌈y⌉₊
    · rw [Nat.cast_sub h]
      have := Nat.ceil_lt_add_one hy0
      have := Nat.le_ceil x
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero]; linarith
  have hyx : y - x + 1 = 12 + μ + Dl F s B d t := by rw [hy, hx]; unfold Dl; ring
  have hcardR : (Good.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Sc.card * 18480 := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← hyx]
  nlinarith


/-- **The count of one group**: `#G_t ≤ (D_t + 1)(10(n−1) + 9) + 18480 (n−1)(12 + μ_t + D_t)`. -/
theorem grp_total (hd : WOK F s B d) {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) {t : ℕ}
    (hne : (Grp F s B d t).Nonempty) :
    ((Grp F s B d t).card : ℝ) ≤ ((Dd F s B d t : ℝ) + 1) * (10 * ((n - 1 : ℕ) : ℝ) + 9) +
      18480 * ((n - 1 : ℕ) : ℝ) * (12 + mu F s B d Z t + Dl F s B d t) := by
  have h1 := grp_card hr hd t ((2 : ℝ) ^ (mu F s B d Z t)) (fun R hR => anchor_ratio hr hd hZ hR)
  have h2 := good_card hr hd Z hne
  have h1' : ((Grp F s B d t).card : ℝ) ≤ ((Dd F s B d t + 1) * (10 * (n - 1) + 9) : ℕ) +
      (((Grp F s B d t).filter (fun R => ∀ k ∈ d.K R,
        (Tot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ (mu F s B d Z t))).card : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  linarith

omit hr in
/-- Splitting a sum over the group times by slots. -/
lemma sum_split (g : ℕ → ℝ) :
    ∑ t ∈ (range B).filter (fun t => (Grp F s B d t).Nonempty), g t =
      ∑ ℓ : Fin n, ∑ t ∈ (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty), g t := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t => (ctxAt F s t).y) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ℓ _ => sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨htB, hne⟩, hy⟩
    obtain ⟨R, hR⟩ := hne
    obtain ⟨-, htL, -, -, hsl⟩ := grp_spec hR
    rw [hsl, hy] at htL
    exact ⟨htL, R, hR⟩
  · rintro ⟨htL, hne⟩
    obtain ⟨hy, -, htB⟩ := lst_spec htL
    exact ⟨⟨htB, hne⟩, hy⟩

omit hr in
lemma card_Rs_grp : (Rs F s B).card = ∑ t ∈ range B, (Grp F s B d t).card := by
  classical
  refine card_eq_sum_card_fiberwise (f := ref F s B d) fun R hR => ?_
  have := ref_spec (d := d) hR
  exact mem_range.2 (lst_spec this.1).2.2

/-- **The sum over the groups of one slot.** -/
theorem slot_sum (hd : WOK F s B d) {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) (ℓ : Fin n) :
    ∑ t ∈ (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty), ((Grp F s B d t).card : ℝ) ≤
      (10 * (n : ℝ) - 1) * (((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)).card +
        22 * ((n : ℝ) - 1) * Z) +
      18480 * ((n : ℝ) - 1) * (13 * ((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)).card +
        (4 * (n : ℝ) - 1) * Z) := by
  classical
  set T := (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty) with hT
  have hTL : T ⊆ Lst F s B ℓ := filter_subset _ _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set c1 : ℝ := ((n - 1 : ℕ) : ℝ) with hc1
  have hc1e : c1 = (n : ℝ) - 1 := by rw [hc1, Nat.cast_sub hn1, Nat.cast_one]
  have hc10 : 0 ≤ c1 := Nat.cast_nonneg _
  have hy : ∀ t ∈ T, (ctxAt F s t).y = ℓ := fun t ht => (lst_spec (hTL ht)).1
  -- the group bounds
  have hgrp : ∑ t ∈ T, ((Grp F s B d t).card : ℝ) ≤ ∑ t ∈ T, (((Dd F s B d t : ℝ) + 1) * (10 * c1 + 9) +
      18480 * c1 * (12 + mu F s B d Z t + Dl F s B d t)) :=
    sum_le_sum fun t ht => grp_total hr hd hZ (mem_filter.1 ht).2
  have hsplit : ∑ t ∈ T, (((Dd F s B d t : ℝ) + 1) * (10 * c1 + 9) +
      18480 * c1 * (12 + mu F s B d Z t + Dl F s B d t)) =
      (10 * c1 + 9) * (∑ t ∈ T, (Dd F s B d t : ℝ) + T.card) +
        18480 * c1 * (12 * T.card + ∑ t ∈ T, mu F s B d Z t + ∑ t ∈ T, Dl F s B d t) := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
    ring
  -- drops
  have hDd : ∑ t ∈ T, (Dd F s B d t : ℝ) ≤ c1 * (22 * Z) := by
    set f : ℕ → ℝ := fun τ => if LDrop F s ℓ τ then 1 else 0
    have hf : ∀ τ, 0 ≤ f τ := fun τ => by simp only [f]; split_ifs <;> norm_num
    have h1 := overlap_sum hr hd ℓ f hf
    have e : ∀ t ∈ T, (Dd F s B d t : ℝ) = ∑ τ ∈ Ico (first F s B d t).1 t, f τ := fun t ht => by
      unfold Dd; rw [hy t ht, card_filter]; push_cast; rfl
    rw [sum_congr rfl e]
    have e2 : ∑ τ ∈ range B, f τ = (((range B).filter (LDrop F s ℓ)).card : ℝ) := by
      rw [card_filter]; push_cast; rfl
    have hdr := drops_le hr ℓ B
    have hb := bin22_lt_Z ((hr.finv 0).pos ℓ) (hZ ℓ)
    have h3 : (((range B).filter (LDrop F s ℓ)).card : ℝ) ≤ 22 * Z := by
      have : ((range B).filter (LDrop F s ℓ)).card ≤ 22 * Z := by omega
      exact_mod_cast this
    rw [e2] at h1
    calc _ ≤ c1 * (((range B).filter (LDrop F s ℓ)).card : ℝ) := h1
      _ ≤ c1 * (22 * Z) := mul_le_mul_of_nonneg_left h3 hc10
  -- μ, D, λ
  have hmu1 : ∀ t ∈ T, mu F s B d Z t ≤ Dl F s B d t + 1 + 2 * lam F s B t +
      (if (later F s B t).Nonempty then 0 else (Z : ℝ)) := fun t _ => by
    unfold mu
    split_ifs
    · linarith
    · have := Dl_nonneg hr (B := B) (d := d) t; have := lam_nonneg hr (B := B) t; linarith
  have hlast : ∑ t ∈ T, (if (later F s B t).Nonempty then 0 else (Z : ℝ)) ≤ Z := by
    rw [← sum_filter_not_add_sum_filter T (fun t => (later F s B t).Nonempty)]
    have e0 : ∑ t ∈ T.filter (fun t => (later F s B t).Nonempty),
        (if (later F s B t).Nonempty then 0 else (Z : ℝ)) = 0 :=
      sum_eq_zero fun t ht => by rw [if_pos (mem_filter.1 ht).2]
    have e1 : ∑ t ∈ T.filter (fun t => ¬ (later F s B t).Nonempty),
        (if (later F s B t).Nonempty then 0 else (Z : ℝ)) =
        (T.filter (fun t => ¬ (later F s B t).Nonempty)).card * (Z : ℝ) := by
      rw [sum_congr rfl fun t ht => if_neg (mem_filter.1 ht).2, sum_const, nsmul_eq_mul]
    have hc : (T.filter (fun t => ¬ (later F s B t).Nonempty)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hTL)).trans (last_card (F := F) (s := s) (B := B) ℓ)
    have hc' : ((T.filter (fun t => ¬ (later F s B t).Nonempty)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [e0, e1, add_zero]
    have : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
    nlinarith
  have hmu : ∑ t ∈ T, mu F s B d Z t ≤ ∑ t ∈ T, Dl F s B d t + T.card + 2 * ∑ t ∈ T, lam F s B t + Z := by
    have := sum_le_sum hmu1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have hDl : ∑ t ∈ T, Dl F s B d t ≤ c1 * Z :=
    (sum_Dl hr hd ℓ).trans (mul_le_mul_of_nonneg_left (logb_h0_le hr hZ ℓ) hc10)
  have hlam : ∑ t ∈ T, lam F s B t ≤ n * Z := (sum_lam hr ℓ T hTL).trans (apot_le hr hZ)
  -- combine
  have hA : (10 * c1 + 9) * (∑ t ∈ T, (Dd F s B d t : ℝ) + T.card) ≤ (10 * c1 + 9) * (T.card + c1 * (22 * Z)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hB : 18480 * c1 * (12 * T.card + ∑ t ∈ T, mu F s B d Z t + ∑ t ∈ T, Dl F s B d t) ≤
      18480 * c1 * (13 * T.card + (2 * c1 + 2 * n + 1) * Z) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  rw [hc1e] at hA hB
  have := hgrp.trans_eq hsplit
  rw [hc1e] at this
  nlinarith

/-- **All resets of the run**: `#Rs ≤ (10n − 1)(G + 22n(n−1)Z) + 18480(n−1)(13G + n(4n−1)Z)`, `G` = number of
groups. -/
theorem rs_bound (hd : WOK F s B d) {Z : ℕ} (hZ : ∀ k, (traj F s 0).h k < 2 ^ Z) :
    ((Rs F s B).card : ℝ) ≤ (10 * (n : ℝ) - 1) *
        (((range B).filter (fun t => (Grp F s B d t).Nonempty)).card + 22 * n * ((n : ℝ) - 1) * Z) +
      18480 * ((n : ℝ) - 1) * (13 * ((range B).filter (fun t => (Grp F s B d t).Nonempty)).card +
        n * (4 * (n : ℝ) - 1) * Z) := by
  classical
  have e1 : ((Rs F s B).card : ℝ) =
      ∑ t ∈ (range B).filter (fun t => (Grp F s B d t).Nonempty), ((Grp F s B d t).card : ℝ) := by
    rw [card_Rs_grp (d := d), Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rfl
    · rw [not_nonempty_iff_eq_empty.1 h]; simp
  have e2 : (((range B).filter (fun t => (Grp F s B d t).Nonempty)).card : ℝ) =
      ∑ ℓ : Fin n, (((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_split (fun _ => ((1 : ℕ) : ℝ))]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
  rw [e1, sum_split, e2]
  calc _ ≤ ∑ ℓ : Fin n, ((10 * (n : ℝ) - 1) * (((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)).card +
          22 * ((n : ℝ) - 1) * Z) + 18480 * ((n : ℝ) - 1) *
          (13 * ((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)).card + (4 * (n : ℝ) - 1) * Z)) :=
        sum_le_sum fun ℓ _ => slot_sum hr hd hZ ℓ
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Total

/-- With `n = 0` the loop makes no call. -/
lemma loopCnt_zero_dim (F : Fuel) : ∀ (fuel : ℕ) (E : Mat 0) (h : Vec 0), loopCnt F fuel E h = 0
  | 0, _, _ => rfl
  | f + 1, E, h => by
    have hs : stepCnt F E h = 0 := by
      unfold stepCnt
      rcases choosePair E h with _ | ⟨x, y⟩
      · rfl
      · exact x.elim0
    simp only [loopCnt, hs, zero_add]
    split
    · exact loopCnt_zero_dim F f _ _
    all_goals rfl

/-- **Theorem LPB** (`LPB-PROOF.md` §0.2): for a valid input `(U, h₀)` (`Valid U h₀ P`, unit diagonal) with
`|h₀ j| < 2^Z`, `Z ≥ 1`, and inner fuels with `FuelOK F n` and `F.corr > 96 n²` (any number of phases per call,
any outer fuel), PHASE evaluates `Ctx.phase` at most `2^25 n³ Z` times (`#calls + #resets`). -/
theorem descendPh_phases_le {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : Fuel} (hFu : FuelOK F n)
    (hcorr : 96 * n ^ 2 < F.corr) (fuel : ℕ) :
    descendPhCnt F U h₀ fuel ≤ 2 ^ 25 * n ^ 3 * Z := by
  classical
  unfold descendPhCnt
  split_ifs with hz
  · exact Nat.zero_le _
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [loopCnt_zero_dim]; exact Nat.zero_le _
  haveI : NeZero n := ⟨by omega⟩
  set s₀ : OSt n := ⟨(signMat h₀)ᵀ * U * signMat h₀, h₀ ᵥ* signMat h₀, signMat h₀⟩ with hs₀
  have hr : RunOK U h₀ P F s₀ := ⟨hU, hV, hcorr, hFu, finv_init hU h0⟩
  have hloop := loopCnt_le_Rs hr fuel
  set B := Phi s₀.E s₀.h + 1 with hBdef
  have hex : ∀ R, R ∈ Rs F s₀ B → ∃ K : Finset (Fin n), ∃ v : Vec n, ∃ j : Fin n,
      ResetW F s₀ R.1 R.2 K v ∧ j ∈ K ∧ (∀ a ∈ K, Tot F s₀ R a ≤ Tot F s₀ R j) ∧
      ∀ X ⊆ K, X.Nonempty → (∀ a ∈ X, ∀ b ∈ K, (ctxAt F s₀ R.1).G a b ≠ 0 → b ∈ X) → X = K :=
    fun R hR => exists_wdata hr R hR
  choose! K v j hKvj using hex
  set d : WData n := ⟨K, v, j⟩
  have hd : WOK F s₀ B d := ⟨fun R hR => (hKvj R hR).1, fun R hR => (hKvj R hR).2.1,
    fun R hR => (hKvj R hR).2.2.1, fun R hR => (hKvj R hR).2.2.2⟩
  have hval : ∀ j, (h₀ ᵥ* signMat h₀) j = |h₀ j| := fun j => by
    simp only [signMat, vecMul_diagonal]
    split_ifs with hj
    · rw [abs_of_neg hj]; ring
    · rw [abs_of_nonneg (not_lt.1 hj)]; ring
  have hZ0 : ∀ k, (traj F s₀ 0).h k < 2 ^ Z := fun k => by
    show (h₀ ᵥ* signMat h₀) k < 2 ^ Z
    rw [hval]; exact hZ k
  -- the outer bound `B ≤ 46 n² Z`
  have hB : B ≤ 46 * n ^ 2 * Z := by
    have hb : ∀ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ 22 * Z := fun j => by
      have := bin22_lt_Z ((finv_init hU h0).pos j) (by rw [hval]; exact hZ j)
      omega
    have hsum : ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ n * (22 * Z) := by
      calc ∑ j, bin22 ((h₀ ᵥ* signMat h₀) j) ≤ ∑ _j : Fin n, 22 * Z := sum_le_sum fun j _ => hb j
        _ = n * (22 * Z) := by simp
    have hPhi : Phi s₀.E s₀.h ≤ (n + 1) * (n * (22 * Z)) + n := by
      have hpsi := psi_le s₀.E s₀.h
      have hsum' : ∑ j, bin22 (s₀.h j) ≤ n * (22 * Z) := hsum
      have : (n + 1) * ∑ j, bin22 (s₀.h j) ≤ (n + 1) * (n * (22 * Z)) := Nat.mul_le_mul_left _ hsum'
      unfold Phi; omega
    have h1 : n ≤ n ^ 2 * Z := by nlinarith
    have h2 : 1 ≤ n ^ 2 * Z := by nlinarith
    have h3 : n * Z ≤ n ^ 2 * Z := by nlinarith
    have e : (n + 1) * (n * (22 * Z)) = 22 * (n ^ 2 * Z) + 22 * (n * Z) := by ring
    have e' : 46 * n ^ 2 * Z = 46 * (n ^ 2 * Z) := by ring
    rw [e', hBdef]
    omega
  have hRs := rs_bound hr hd hZ0
  have hG : ((range B).filter (fun t => (Grp F s₀ B d t).Nonempty)).card ≤ B :=
    (card_filter_le _ _).trans (card_range B).le
  -- the final arithmetic over `ℝ`
  set N : ℝ := (n : ℝ) with hN
  set Zr : ℝ := (Z : ℝ) with hZr
  set Gr : ℝ := (((range B).filter (fun t => (Grp F s₀ B d t).Nonempty)).card : ℝ) with hGr
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hZ1' : (1 : ℝ) ≤ Zr := by rw [hZr]; exact_mod_cast hZ1
  have hBr : (B : ℝ) ≤ 46 * N ^ 2 * Zr := by rw [hN, hZr]; exact_mod_cast hB
  have hGB : Gr ≤ 46 * N ^ 2 * Zr := by
    have : Gr ≤ (B : ℝ) := by rw [hGr]; exact_mod_cast hG
    linarith
  have hG0 : 0 ≤ Gr := Nat.cast_nonneg _
  have hNZ : 0 ≤ N * Zr := by positivity
  have e1 : (10 * N - 1) * Gr ≤ (10 * N) * (46 * N ^ 2 * Zr) := mul_le_mul (by linarith) hGB hG0 (by linarith)
  have e2 : (10 * N - 1) * (22 * N * (N - 1) * Zr) ≤ 220 * N ^ 3 * Zr := by
    have : (10 * N - 1) * (N - 1) ≤ 10 * N ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 22 * (N * Zr) by positivity)
    nlinarith
  have e3 : 18480 * (N - 1) * (13 * Gr) ≤ 18480 * N * (13 * (46 * N ^ 2 * Zr)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e4 : 18480 * (N - 1) * (N * (4 * N - 1) * Zr) ≤ 18480 * 4 * N ^ 3 * Zr := by
    have : (N - 1) * (4 * N - 1) ≤ 4 * N ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 18480 * (N * Zr) by positivity)
    nlinarith
  have hfin : (loopCnt F fuel s₀.E s₀.h : ℝ) ≤ 2 ^ 25 * N ^ 3 * Zr := by
    have h1 : (loopCnt F fuel s₀.E s₀.h : ℝ) ≤ (B : ℝ) + ((Rs F s₀ B).card : ℝ) := by exact_mod_cast hloop
    have hN3 : N ^ 2 * Zr ≤ N ^ 3 * Zr := by
      have : N ^ 2 ≤ N ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    nlinarith
  have : (loopCnt F fuel s₀.E s₀.h : ℝ) ≤ ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℝ) := by
    push_cast; rw [← hN, ← hZr]; linarith
  exact_mod_cast this

/-- **Corollary LPB-L** (`LPB-PROOF.md` §0.2): on valid inputs the phase-limited rule with the budget
`N = 2^25 n³ Z` never rejects: it returns exactly the result of PHASE. (On every input it evaluates `Ctx.phase` at
most `N` times: `descendPhL_cnt_le`.) -/
theorem descendPhL_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : Fuel} (hFu : FuelOK F n)
    (hcorr : 96 * n ^ 2 < F.corr) (fuel : ℕ) :
    descendPhL F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) = descendPh F U h₀ fuel :=
  descendPhL_eq (descendPh_phases_le hU hV hZ hZ1 hFu hcorr fuel)

end QuiverMutation.SimpleDesc.Phase
