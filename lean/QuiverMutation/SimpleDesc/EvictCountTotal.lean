import QuiverMutation.SimpleDesc.EvictBfs
import QuiverMutation.SimpleDesc.EvictRatio
import QuiverMutation.SimpleDesc.PhaseLinTotal

/-!
# LEVICT: scales, totals and Theorem LEVICT item 3 (`LEVICT-PROOF.md` §5.4; copy of `PhaseLinTotal.lean`)

* `exists_wdata`: every reset has a connected witness with a charge label (choice of the `WData`);
* `egood_card`: in a group, the members with bounded charges fall into `≤ 12 + μ_t + D_t` dyadic scales per label;
* `egrp_total`: the count of one group;
* `descendPh_phases_le` (**Theorem LPB**) and `descendPhL_valid` (**Corollary LPB-L**).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section Total

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Witness data exist**: every event has a `231`-witness on its eviction set (connected) and a charge label: an
old member with maximal residence total. -/
theorem eexists_wdata (R : ℕ × ℕ) (hR : R ∈ ERs F s B) :
    ∃ v : Vec n, ∃ j : Fin n, EventW F s R.1 (R.2 / n) (eK F s R) v ∧ j ∈ eK F s R ∧ j ≠ ex F s R ∧
      (∀ a ∈ eK F s R, eTot F s R a ≤ eTot F s R j) ∧
      ∀ X ⊆ eK F s R, X.Nonempty → (∀ a ∈ X, ∀ b ∈ eK F s R, (ectxAt F s R.1).G a b ≠ 0 → b ∈ X) →
        X = eK F s R := by
  classical
  obtain ⟨-, hC, hα, -⟩ := mem_ERs.1 hR
  obtain ⟨hxK, -, -, -, hcomp, h10, hne, hold⟩ := ev_K hr hR
  obtain ⟨v, hW⟩ := ev_wit hr hR
  obtain ⟨-, -, -, hxA, hI, -⟩ := ev_prune hr hR
  obtain ⟨-, -, -, hAst⟩ := ev_resid hr hR
  obtain ⟨j, hj, hjmax⟩ := ((eK F s R).erase (ex F s R)).exists_max_image (eTot F s R) hne
  have hj1 : 1 ≤ eTot F s R j := (hI.res j (hAst (hold hj))).1
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hsym : ∀ p q, (ectxAt F s R.1).G p q = (ectxAt F s R.1).G q p := fun p q => (ectxAt F s R.1).gsym p q
  refine ⟨v, j, ⟨hC, hα, ev_KS hr hR, ⟨_, hxK⟩, h10, hW⟩, mem_of_mem_erase hj, ne_of_mem_erase hj,
    fun a ha => ?_, fun X hX hXne hcl => ?_⟩
  · by_cases hax : a = ex F s R
    · have : eTot F s R a = 0 := by
        rw [hax]; exact esq_R0 hr.hU hF hc hcall _ hα _ hxA
      omega
    · exact hjmax a (mem_erase.2 ⟨hax, ha⟩)
  · rw [← hcomp] at hX hcl ⊢
    exact comp_conn hsym X hX hXne hcl

variable {d : WData n}

/-- **Dyadic scales in a group** (`LPB-PROOF.md` §7): the members whose witness has charges `< 2^9 M_t`
(`M_t = 2^μ_t`) number at most `18480 (n − 1) (12 + μ_t + D_t)`. -/
theorem egood_card (hd : EWOK F s B d) (Z : ℕ) {t : ℕ} (hne : (EGrp F s B d t).Nonempty) :
    (((EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R,
        (eTot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ (emu F s B d Z t))).card : ℝ) ≤
      18480 * ((n - 1 : ℕ) : ℝ) * (12 + emu F s B d Z t + eDl F s B d t) := by
  classical
  set ℓ := (ectxAt F s t).y with hℓ
  set μ := emu F s B d Z t with hμ
  set a : ℤ := (etraj F s t).h ℓ with ha
  set b : ℤ := (etraj F s (efirst F s B d t).1).h ℓ with hb
  have hapos : (0 : ℝ) < a := by exact_mod_cast (hr.finv t).pos ℓ
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (hr.finv _).pos ℓ
  have hμ0 : 0 ≤ μ := emu_nonneg hr Z t
  have hlogb : 0 ≤ Real.logb 2 (b : ℝ) := elogb_h_nonneg hr _ ℓ
  set x : ℝ := Real.logb 2 (a : ℝ) - 2 with hx
  set y : ℝ := 9 + μ + Real.logb 2 (b : ℝ) with hy
  set Good := (EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ)
  set Sc := Ico ⌈x⌉₊ ⌈y⌉₊
  -- the amount of a good member lies in the scale range, and its label is not `ℓ`
  have hmem : ∀ R ∈ Good, d.j R ∈ univ.erase ℓ ∧ Nat.log 2 (eamtR F s d R).toNat ∈ Sc ∧
      (2 : ℤ) ^ Nat.log 2 (eamtR F s d R).toNat ≤ eamtR F s d R ∧
      eamtR F s d R < 2 ^ (Nat.log 2 (eamtR F s d R).toNat + 1) := by
    intro R hRG
    obtain ⟨hR, hgood⟩ := mem_filter.1 hRG
    obtain ⟨hRs, -, hRt, -, hsl⟩ := egrp_spec hR
    obtain ⟨-, hC, hlt⟩ := mem_ERs.1 hRs
    have hyR : (ectxAt F s R.1).y = ℓ := hsl
    obtain ⟨-, -, -, -, hI, -⟩ := ev_prune hr hRs
    obtain ⟨x', hc, hF, -⟩ := ecallAt_data hr hC
    have hH := (ctxOK_of_frame hr.hU hF hc).Hpos
    have hbig := hI.bi.big
    have hjK := hd.mem R hRs
    have hjold : d.j R ∈ (eK F s R).erase (ex F s R) := by
      rw [← hd.Keq R hRs]; exact mem_erase.2 ⟨hd.old R hRs, hjK⟩
    obtain ⟨-, -, -, -, -, -, -, hold⟩ := ev_K hr hRs
    obtain ⟨-, -, -, hAst⟩ := ev_resid hr hRs
    have hT1 : 1 ≤ eTot F s R (d.j R) := (hI.res _ (hAst (hold hjold))).1
    set W := (est F s R).W
    set ht := (ectxAt F s R.1).ht W
    have hhW : 0 ≤ (ectxAt F s R.1).h ⬝ᵥ W :=
      sum_nonneg fun l _ => mul_nonneg ((hr.finv R.1).pos l).le (hI.bi.nonneg l)
    have hHt : ht ≤ (ectxAt F s R.1).H := by
      show (ectxAt F s R.1).h (ectxAt F s R.1).y - (ectxAt F s R.1).h ⬝ᵥ W ≤ (ectxAt F s R.1).H
      unfold Ctx.H; linarith
    have hHa : a ≤ (ectxAt F s R.1).H := by
      show (etraj F s t).h ℓ ≤ (etraj F s R.1).h (ectxAt F s R.1).y
      rw [hyR]; exact hr.hanti hRt ℓ
    have hHb : (ectxAt F s R.1).H ≤ b := by
      show (etraj F s R.1).h (ectxAt F s R.1).y ≤ (etraj F s (efirst F s B d t).1).h ℓ
      rw [hyR]; exact hr.hanti ((efirst_spec hne).2 R hR) ℓ
    have hamt : eamtR F s d R = ht * eTot F s R (d.j R) := rfl
    have hht0 : 0 < ht := by omega
    have hu1 : 31 * a < 32 * eamtR F s d R := by
      rw [hamt]; nlinarith
    have hu2 : (eamtR F s d R : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ * b := by
      have hT := hgood _ hjK
      have hM0 : (0 : ℝ) < 2 ^ 9 * (2 : ℝ) ^ μ := by positivity
      have h1 : (ht : ℝ) * (eTot F s R (d.j R) : ℝ) < ht * (2 ^ 9 * (2 : ℝ) ^ μ) :=
        mul_lt_mul_of_pos_left hT (by exact_mod_cast hht0)
      have h2 : (ht : ℝ) ≤ b := by exact_mod_cast hHt.trans hHb
      rw [hamt]; push_cast
      nlinarith
    -- the label is in `S`, hence `≠ ℓ`
    have hjS := (hd.rw R hRs).inS _ hjK
    have hjℓ : d.j R ≠ ℓ := fun e => by
      unfold Ctx.inS Ctx.H at hjS
      rw [hyR, e] at hjS
      have : (ectxAt F s R.1).h ℓ = (etraj F s R.1).h ℓ := rfl
      have := (hr.finv R.1).pos ℓ
      omega
    -- scales
    set u := eamtR F s d R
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
  have hsub : Good ⊆ ((univ.erase ℓ) ×ˢ Sc).biUnion (fun p => (EGrp F s B d t).filter (fun R =>
      d.j R = p.1 ∧ 2 ^ p.2 ≤ eamtR F s d R ∧ eamtR F s d R < 2 ^ (p.2 + 1))) := by
    intro R hRG
    obtain ⟨h1, h2, h3, h4⟩ := hmem R hRG
    rw [mem_biUnion]
    exact ⟨(d.j R, Nat.log 2 (eamtR F s d R).toNat), mem_product.2 ⟨h1, h2⟩,
      mem_filter.2 ⟨(mem_filter.1 hRG).1, rfl, h3, h4⟩⟩
  have hcard : Good.card ≤ (n - 1) * Sc.card * 18480 := by
    calc Good.card ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ p ∈ (univ.erase ℓ) ×ˢ Sc, 18480 := sum_le_sum fun p _ => edyadic_le hr hd t p.1 p.2
      _ = (n - 1) * Sc.card * 18480 := by
        rw [sum_const, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
  have hSc : (Sc.card : ℝ) ≤ y - x + 1 := by
    simp only [Sc, Nat.card_Ico]
    have hy0 : 0 ≤ y := by rw [hy]; linarith
    have hDl := eDl_nonneg hr (B := B) (d := d) t
    have hyx : y - x + 1 = 12 + μ + eDl F s B d t := by rw [hy, hx]; unfold eDl; ring
    by_cases h : ⌈x⌉₊ ≤ ⌈y⌉₊
    · rw [Nat.cast_sub h]
      have := Nat.ceil_lt_add_one hy0
      have := Nat.le_ceil x
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp only [Nat.cast_zero]; linarith
  have hyx : y - x + 1 = 12 + μ + eDl F s B d t := by rw [hy, hx]; unfold eDl; ring
  have hcardR : (Good.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * Sc.card * 18480 := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← hyx]
  nlinarith


/-- **The count of one group**: `#G_t ≤ (D_t + 1)(10(n−1) + 36n) + 18480 (n−1)(12 + μ_t + D_t)`. -/
theorem egrp_total (hd : EWOK F s B d) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) {t : ℕ}
    (hne : (EGrp F s B d t).Nonempty) :
    ((EGrp F s B d t).card : ℝ) ≤ ((EDd F s B d t : ℝ) + 1) * (10 * ((n - 1 : ℕ) : ℝ) + 9 * (4 * (n : ℝ))) +
      18480 * ((n - 1 : ℕ) : ℝ) * (12 + emu F s B d Z t + eDl F s B d t) := by
  have h1 := egrp_card hr hd t ((2 : ℝ) ^ (emu F s B d Z t)) (fun R hR => eanchor_ratio hr hd hZ hR)
  have h2 := egood_card hr hd Z hne
  have h1' : ((EGrp F s B d t).card : ℝ) ≤ ((EDd F s B d t + 1) * (10 * (n - 1) + 9 * (4 * n)) : ℕ) +
      (((EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R,
        (eTot F s R k : ℝ) < 2 ^ 9 * (2 : ℝ) ^ (emu F s B d Z t))).card : ℝ) := by exact_mod_cast h1
  push_cast at h1'
  linarith

omit hr in
/-- Splitting a sum over the group times by slots. -/
lemma esum_split (g : ℕ → ℝ) :
    ∑ t ∈ (range B).filter (fun t => (EGrp F s B d t).Nonempty), g t =
      ∑ ℓ : Fin n, ∑ t ∈ (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty), g t := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := fun t => (ectxAt F s t).y) (t := univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun ℓ _ => sum_congr ?_ fun _ _ => rfl
  ext t
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨⟨htB, hne⟩, hy⟩
    obtain ⟨R, hR⟩ := hne
    obtain ⟨-, htL, -, -, hsl⟩ := egrp_spec hR
    rw [hsl, hy] at htL
    exact ⟨htL, R, hR⟩
  · rintro ⟨htL, hne⟩
    obtain ⟨hy, -, htB⟩ := elst_spec htL
    exact ⟨⟨htB, hne⟩, hy⟩

omit hr in
lemma card_ERs_grp : (ERs F s B).card = ∑ t ∈ range B, (EGrp F s B d t).card := by
  classical
  refine card_eq_sum_card_fiberwise (f := eref F s B d) fun R hR => ?_
  have := eref_spec (d := d) hR
  exact mem_range.2 (elst_spec this.1).2.2

/-- **The sum over the groups of one slot.** -/
theorem eslot_sum (hd : EWOK F s B d) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) (ℓ : Fin n) :
    ∑ t ∈ (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty), ((EGrp F s B d t).card : ℝ) ≤
      (46 * (n : ℝ) - 10) * (((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)).card +
        22 * ((n : ℝ) - 1) * Z) +
      18480 * ((n : ℝ) - 1) * (13 * ((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)).card +
        (4 * (n : ℝ) - 1) * Z) := by
  classical
  set T := (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty) with hT
  have hTL : T ⊆ ELst F s B ℓ := filter_subset _ _
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set c1 : ℝ := ((n - 1 : ℕ) : ℝ) with hc1
  have hc1e : c1 = (n : ℝ) - 1 := by rw [hc1, Nat.cast_sub hn1, Nat.cast_one]
  have hc10 : 0 ≤ c1 := Nat.cast_nonneg _
  have hy : ∀ t ∈ T, (ectxAt F s t).y = ℓ := fun t ht => (elst_spec (hTL ht)).1
  -- the group bounds
  have hgrp : ∑ t ∈ T, ((EGrp F s B d t).card : ℝ) ≤ ∑ t ∈ T, (((EDd F s B d t : ℝ) + 1) * (10 * c1 + 9 * (4 * (n : ℝ))) +
      18480 * c1 * (12 + emu F s B d Z t + eDl F s B d t)) :=
    sum_le_sum fun t ht => egrp_total hr hd hZ (mem_filter.1 ht).2
  have hsplit : ∑ t ∈ T, (((EDd F s B d t : ℝ) + 1) * (10 * c1 + 9 * (4 * (n : ℝ))) +
      18480 * c1 * (12 + emu F s B d Z t + eDl F s B d t)) =
      (10 * c1 + 9 * (4 * (n : ℝ))) * (∑ t ∈ T, (EDd F s B d t : ℝ) + T.card) +
        18480 * c1 * (12 * T.card + ∑ t ∈ T, emu F s B d Z t + ∑ t ∈ T, eDl F s B d t) := by
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, mul_one]
    ring
  -- drops
  have hDd : ∑ t ∈ T, (EDd F s B d t : ℝ) ≤ c1 * (22 * Z) := by
    set f : ℕ → ℝ := fun τ => if ELDrop F s ℓ τ then 1 else 0
    have hf : ∀ τ, 0 ≤ f τ := fun τ => by simp only [f]; split_ifs <;> norm_num
    have h1 := eoverlap_sum hr hd ℓ f hf
    have e : ∀ t ∈ T, (EDd F s B d t : ℝ) = ∑ τ ∈ Ico (efirst F s B d t).1 t, f τ := fun t ht => by
      unfold EDd; rw [hy t ht, card_filter]; push_cast; rfl
    rw [sum_congr rfl e]
    have e2 : ∑ τ ∈ range B, f τ = (((range B).filter (ELDrop F s ℓ)).card : ℝ) := by
      rw [card_filter]; push_cast; rfl
    have hdr := edrops_le hr ℓ B
    have hb := bin22_lt_Z ((hr.finv 0).pos ℓ) (hZ ℓ)
    have h3 : (((range B).filter (ELDrop F s ℓ)).card : ℝ) ≤ 22 * Z := by
      have : ((range B).filter (ELDrop F s ℓ)).card ≤ 22 * Z := by omega
      exact_mod_cast this
    rw [e2] at h1
    calc _ ≤ c1 * (((range B).filter (ELDrop F s ℓ)).card : ℝ) := h1
      _ ≤ c1 * (22 * Z) := mul_le_mul_of_nonneg_left h3 hc10
  -- μ, D, λ
  have hmu1 : ∀ t ∈ T, emu F s B d Z t ≤ eDl F s B d t + 1 + 2 * elam F s B t +
      (if (elater F s B t).Nonempty then 0 else (Z : ℝ)) := fun t _ => by
    unfold emu
    split_ifs
    · linarith
    · have := eDl_nonneg hr (B := B) (d := d) t; have := elam_nonneg hr (B := B) t; linarith
  have hlast : ∑ t ∈ T, (if (elater F s B t).Nonempty then 0 else (Z : ℝ)) ≤ Z := by
    rw [← sum_filter_not_add_sum_filter T (fun t => (elater F s B t).Nonempty)]
    have e0 : ∑ t ∈ T.filter (fun t => (elater F s B t).Nonempty),
        (if (elater F s B t).Nonempty then 0 else (Z : ℝ)) = 0 :=
      sum_eq_zero fun t ht => by rw [if_pos (mem_filter.1 ht).2]
    have e1 : ∑ t ∈ T.filter (fun t => ¬ (elater F s B t).Nonempty),
        (if (elater F s B t).Nonempty then 0 else (Z : ℝ)) =
        (T.filter (fun t => ¬ (elater F s B t).Nonempty)).card * (Z : ℝ) := by
      rw [sum_congr rfl fun t ht => if_neg (mem_filter.1 ht).2, sum_const, nsmul_eq_mul]
    have hc : (T.filter (fun t => ¬ (elater F s B t).Nonempty)).card ≤ 1 :=
      (card_le_card (filter_subset_filter _ hTL)).trans (elast_card (F := F) (s := s) (B := B) ℓ)
    have hc' : ((T.filter (fun t => ¬ (elater F s B t).Nonempty)).card : ℝ) ≤ 1 := by exact_mod_cast hc
    rw [e0, e1, add_zero]
    have : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
    nlinarith
  have hmu : ∑ t ∈ T, emu F s B d Z t ≤ ∑ t ∈ T, eDl F s B d t + T.card + 2 * ∑ t ∈ T, elam F s B t + Z := by
    have := sum_le_sum hmu1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  have hDl : ∑ t ∈ T, eDl F s B d t ≤ c1 * Z :=
    (esum_Dl hr hd ℓ).trans (mul_le_mul_of_nonneg_left (elogb_h0_le hr hZ ℓ) hc10)
  have hlam : ∑ t ∈ T, elam F s B t ≤ n * Z := (esum_lam hr ℓ T hTL).trans (eapot_le hr hZ)
  -- combine
  have hA : (10 * c1 + 9 * (4 * (n : ℝ))) * (∑ t ∈ T, (EDd F s B d t : ℝ) + T.card) ≤ (10 * c1 + 9 * (4 * (n : ℝ))) * (T.card + c1 * (22 * Z)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hB : 18480 * c1 * (12 * T.card + ∑ t ∈ T, emu F s B d Z t + ∑ t ∈ T, eDl F s B d t) ≤
      18480 * c1 * (13 * T.card + (2 * c1 + 2 * n + 1) * Z) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  rw [hc1e] at hA hB
  have := hgrp.trans_eq hsplit
  rw [hc1e] at this
  nlinarith

/-- **All events of the run**: `#ERs ≤ (46n − 10)(G + 22n(n−1)Z) + 18480(n−1)(13G + n(4n−1)Z)`, `G` = number of
groups. -/
theorem ers_bound (hd : EWOK F s B d) {Z : ℕ} (hZ : ∀ k, (etraj F s 0).h k < 2 ^ Z) :
    ((ERs F s B).card : ℝ) ≤ (46 * (n : ℝ) - 10) *
        (((range B).filter (fun t => (EGrp F s B d t).Nonempty)).card + 22 * n * ((n : ℝ) - 1) * Z) +
      18480 * ((n : ℝ) - 1) * (13 * ((range B).filter (fun t => (EGrp F s B d t).Nonempty)).card +
        n * (4 * (n : ℝ) - 1) * Z) := by
  classical
  have e1 : ((ERs F s B).card : ℝ) =
      ∑ t ∈ (range B).filter (fun t => (EGrp F s B d t).Nonempty), ((EGrp F s B d t).card : ℝ) := by
    rw [card_ERs_grp (d := d), Nat.cast_sum, sum_filter]
    refine sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rfl
    · rw [not_nonempty_iff_eq_empty.1 h]; simp
  have e2 : (((range B).filter (fun t => (EGrp F s B d t).Nonempty)).card : ℝ) =
      ∑ ℓ : Fin n, (((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)).card : ℝ) := by
    rw [card_eq_sum_ones, Nat.cast_sum, esum_split (fun _ => ((1 : ℕ) : ℝ))]
    refine sum_congr rfl fun ℓ _ => ?_
    rw [card_eq_sum_ones, Nat.cast_sum]
  rw [e1, esum_split, e2]
  calc _ ≤ ∑ ℓ : Fin n, ((46 * (n : ℝ) - 10) * (((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)).card +
          22 * ((n : ℝ) - 1) * Z) + 18480 * ((n : ℝ) - 1) *
          (13 * ((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)).card + (4 * (n : ℝ) - 1) * Z)) :=
        sum_le_sum fun ℓ _ => eslot_sum hr hd hZ ℓ
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Total

/-- With `n = 0` the loop makes no call. -/
lemma loopEvCnt_zero_dim (F : EvFuel) : ∀ (fuel : ℕ) (E : Mat 0) (h : Vec 0), loopEvCnt F fuel E h = 0
  | 0, _, _ => rfl
  | f + 1, E, h => by
    have hs : stepEvCnt F E h = 0 := by
      unfold stepEvCnt
      rcases choosePair E h with _ | ⟨x, y⟩
      · rfl
      · exact x.elim0
    simp only [loopEvCnt, hs, zero_add]
    split
    · exact loopEvCnt_zero_dim F f _ _
    all_goals rfl

/-- **Theorem LEVICT, item 3** (`LEVICT-PROOF.md` §0.3, §5): for a valid input (`Valid U h₀ P`, unit diagonal) with
`|h₀ j| < 2^Z`, `Z ≥ 1`, and admission fuels `AdmGood F n` (growth `> 6n`, PD sort `> 4n²`, corrections `> 96n²`,
pruning `> n`; any number of admissions per call, any outer fuel), the run `descendEv F U h₀ fuel` makes at most
`2^25 n³ Z` events (evictions) and at most `2^28 n³ Z` admissions. (The proof gives `#events ≤ 11 200 000 n³ Z`.) -/
theorem descendEv_counts_le {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    (descendEvCnt F U h₀ fuel).1 ≤ 2 ^ 25 * n ^ 3 * Z ∧ (descendEvCnt F U h₀ fuel).2 ≤ 2 ^ 28 * n ^ 3 * Z := by
  classical
  unfold descendEvCnt
  split_ifs with hz
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have h0 : ∀ j, h₀ j ≠ 0 := by
    intro j hj
    apply hz
    simp only [List.any_eq_true, List.mem_finRange, decide_eq_true_eq, true_and]
    exact ⟨j, hj⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [loopEvCnt_zero_dim]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  haveI : NeZero n := ⟨by omega⟩
  set s₀ : OSt n := ⟨(signMat h₀)ᵀ * U * signMat h₀, h₀ ᵥ* signMat h₀, signMat h₀⟩ with hs₀
  have hr : ERunOK U h₀ P F s₀ := ⟨hU, hV, hF, finv_init hU h0⟩
  obtain ⟨hloop1, hloop2⟩ := loopEvCnt_le_ERs hr fuel
  set B := Phi s₀.E s₀.h + 1 with hBdef
  have hex : ∀ R, R ∈ ERs F s₀ B → ∃ v : Vec n, ∃ j : Fin n,
      EventW F s₀ R.1 (R.2 / n) (eK F s₀ R) v ∧ j ∈ eK F s₀ R ∧ j ≠ ex F s₀ R ∧
      (∀ a ∈ eK F s₀ R, eTot F s₀ R a ≤ eTot F s₀ R j) ∧
      ∀ X ⊆ eK F s₀ R, X.Nonempty → (∀ a ∈ X, ∀ b ∈ eK F s₀ R, (ectxAt F s₀ R.1).G a b ≠ 0 → b ∈ X) →
        X = eK F s₀ R :=
    fun R hR => eexists_wdata hr R hR
  choose! v j hvj using hex
  set d : WData n := ⟨eK F s₀, v, j⟩
  have hd : EWOK F s₀ B d := ⟨fun R hR => (hvj R hR).1, fun R _ => rfl, fun R hR => (hvj R hR).2.1,
    fun R hR => (hvj R hR).2.2.1, fun R hR => (hvj R hR).2.2.2.1, fun R hR => (hvj R hR).2.2.2.2⟩
  have hval : ∀ j, (h₀ ᵥ* signMat h₀) j = |h₀ j| := fun j => by
    simp only [signMat, vecMul_diagonal]
    split_ifs with hj
    · rw [abs_of_neg hj]; ring
    · rw [abs_of_nonneg (not_lt.1 hj)]; ring
  have hZ0 : ∀ k, (etraj F s₀ 0).h k < 2 ^ Z := fun k => by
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
  have hRs := ers_bound hr hd hZ0
  have hG : ((range B).filter (fun t => (EGrp F s₀ B d t).Nonempty)).card ≤ B :=
    (card_filter_le _ _).trans (card_range B).le
  -- the final arithmetic over `ℝ`
  set N : ℝ := (n : ℝ) with hN
  set Zr : ℝ := (Z : ℝ) with hZr
  set Gr : ℝ := (((range B).filter (fun t => (EGrp F s₀ B d t).Nonempty)).card : ℝ) with hGr
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hn
  have hZ1' : (1 : ℝ) ≤ Zr := by rw [hZr]; exact_mod_cast hZ1
  have hBr : (B : ℝ) ≤ 46 * N ^ 2 * Zr := by rw [hN, hZr]; exact_mod_cast hB
  have hGB : Gr ≤ 46 * N ^ 2 * Zr := by
    have : Gr ≤ (B : ℝ) := by rw [hGr]; exact_mod_cast hG
    linarith
  have hG0 : 0 ≤ Gr := Nat.cast_nonneg _
  have hNZ : 0 ≤ N * Zr := by positivity
  have e1 : (46 * N - 10) * Gr ≤ (46 * N) * (46 * N ^ 2 * Zr) := mul_le_mul (by linarith) hGB hG0 (by linarith)
  have e2 : (46 * N - 10) * (22 * N * (N - 1) * Zr) ≤ 1012 * N ^ 3 * Zr := by
    have : (46 * N - 10) * (N - 1) ≤ 46 * N ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 22 * (N * Zr) by positivity)
    nlinarith
  have e3 : 18480 * (N - 1) * (13 * Gr) ≤ 18480 * N * (13 * (46 * N ^ 2 * Zr)) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have e4 : 18480 * (N - 1) * (N * (4 * N - 1) * Zr) ≤ 18480 * 4 * N ^ 3 * Zr := by
    have : (N - 1) * (4 * N - 1) ≤ 4 * N ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 18480 * (N * Zr) by positivity)
    nlinarith
  have hE : ((ERs F s₀ B).card : ℝ) ≤ 11200000 * N ^ 3 * Zr := by nlinarith
  have hN3 : N ^ 2 * Zr ≤ N ^ 3 * Zr := by
    have : N ^ 2 ≤ N ^ 3 := by nlinarith
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have hpos3 : 0 ≤ N ^ 3 * Zr := by positivity
  have k1 : (11200000 : ℝ) * (N ^ 3 * Zr) ≤ 2 ^ 25 * (N ^ 3 * Zr) := mul_le_mul_of_nonneg_right (by norm_num) hpos3
  have k2 : (46 + 9 * 11200000 : ℝ) * (N ^ 3 * Zr) ≤ 2 ^ 28 * (N ^ 3 * Zr) :=
    mul_le_mul_of_nonneg_right (by norm_num) hpos3
  constructor
  · have h1 : ((loopEvCnt F fuel s₀.E s₀.h).1 : ℝ) ≤ ((ERs F s₀ B).card : ℝ) := Nat.cast_le.2 hloop1
    have : ((loopEvCnt F fuel s₀.E s₀.h).1 : ℝ) ≤ ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℝ) := by
      have e : ((2 ^ 25 * n ^ 3 * Z : ℕ) : ℝ) = 2 ^ 25 * (N ^ 3 * Zr) := by rw [hN, hZr]; push_cast; ring
      have e' : (11200000 : ℝ) * N ^ 3 * Zr = 11200000 * (N ^ 3 * Zr) := by ring
      rw [e]; linarith
    exact Nat.cast_le.1 this
  · have h1 : ((loopEvCnt F fuel s₀.E s₀.h).2 : ℝ) ≤ N * (B : ℝ) + 9 * ((ERs F s₀ B).card : ℝ) := by
      have := Nat.cast_le (α := ℝ) |>.2 hloop2
      rw [hN]; push_cast at this; exact this
    have hNB : N * (B : ℝ) ≤ 46 * (N ^ 3 * Zr) := by
      have h1 := mul_le_mul_of_nonneg_left hBr (show (0 : ℝ) ≤ N by linarith)
      have h2 : N * (46 * N ^ 2 * Zr) = 46 * (N ^ 3 * Zr) := by ring
      linarith
    have : ((loopEvCnt F fuel s₀.E s₀.h).2 : ℝ) ≤ ((2 ^ 28 * n ^ 3 * Z : ℕ) : ℝ) := by
      have e : ((2 ^ 28 * n ^ 3 * Z : ℕ) : ℝ) = 2 ^ 28 * (N ^ 3 * Zr) := by rw [hN, hZr]; push_cast; ring
      have e' : (11200000 : ℝ) * N ^ 3 * Zr = 11200000 * (N ^ 3 * Zr) := by ring
      rw [e]; linarith
    exact Nat.cast_le.1 this

/-- **The counter-limited rule on valid inputs** (`LEVICT-PROOF.md` §8.3): with the budgets `N_ev = 2^25 n³ Z`
(events) and `N_adm = 2^28 n³ Z` (admissions), LEVICT with counters returns exactly the result of LEVICT (and the same
counts). On every input its counters stay within the budgets (`descendEvL_cnt_le`). -/
theorem descendEvL_valid {U : Mat n} {h₀ : Vec n} {P : Mat n} (hU : ∀ i, U i i = 1) (hV : Valid U h₀ P)
    {Z : ℕ} (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hZ1 : 1 ≤ Z) {F : EvFuel} (hF : AdmGood F n) (fuel : ℕ) :
    descendEvLRun F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) =
        (descendEv F U h₀ fuel, descendEvCnt F U h₀ fuel) ∧
      descendEvL F U h₀ fuel (2 ^ 25 * n ^ 3 * Z) (2 ^ 28 * n ^ 3 * Z) = descendEv F U h₀ fuel := by
  have h := descendEvLRun_fit (descendEv_counts_le hU hV hZ hZ1 hF fuel)
  exact ⟨h, by unfold descendEvL; rw [h]⟩

end QuiverMutation.SimpleDesc.Evict
