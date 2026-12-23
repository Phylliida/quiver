import QuiverMutation.SimpleDesc.PhaseLinProp

/-!
# LPB: propagation and bounded charges (`LPB-PROOF.md` Lemmas 6.6–6.8)

* `propagate` (Lemma 6.6, with factor `2`): inside a segment, a bound on the subtraction at a witness label `i` of an
  earlier member `R_a` propagates to every neighbour `j` of `i` in the witness of a later member `R_b`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

section Bfs

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ} {d : WData n}

variable (hr : RunOK U h₀ P F s)
include hr

/-- The tracked vector paired with column `i` is the call's `p_i`. -/
lemma xi_p {ℓ : Fin n} {σ : ℕ} (φ : ℕ) (hy : (ctxAt F s σ).y = ℓ) (i : Fin n) :
    xi F s ℓ σ φ ⬝ᵥ ((U + Uᵀ) *ᵥ col (traj F s σ).Mt i) = (ctxAt F s σ).p ((ctxAt F s σ).wsq F φ) i := by
  have hF : FInv U h₀ (ctxAt F s σ).E (ctxAt F s σ).h (traj F s σ).Mt := hr.finv σ
  rw [p_eq hr.hU hF, bil_comm (isCartanLike_sym hr.hU)]
  simp only [bil, xi, hy]

lemma col_G (σ : ℕ) (k i : Fin n) :
    col (traj F s σ).Mt k ⬝ᵥ ((U + Uᵀ) *ᵥ col (traj F s σ).Mt i) = (ctxAt F s σ).G k i := by
  show bil (U + Uᵀ) _ _ = _
  rw [← G_colAt hr]; rfl

lemma G_self (σ : ℕ) (i : Fin n) : (ctxAt F s σ).G i i = 2 := by
  show symA (traj F s σ).E i i = 2
  rw [G_colAt hr]
  exact ((hr.finv σ).mv.root i).bil_self (isCartanLike_sym hr.hU)

omit hr in
lemma tot_eq {ℓ : Fin n} (R : ℕ × ℕ) (i : Fin n) :
    Tot F s R i = mom F s ℓ R.1 (R.2 + 1) i - mom F s ℓ R.1 R.2 i := by
  simp only [Tot, mom, Pi.add_apply]; ring

/-- **Lemma 6.6 (propagation, factor 2).** Members `R_a, R_b, R_p, R_q` of one segment with `R_a < R_b ≤ R_q` and
`R_p < R_q`; `i ∈ K_{R_a}`, `j ∈ K_{R_b}` adjacent (`G i j ≠ 0` at the call of `R_b`). Then
`Coef_j(R_b, R_p) ≤ 2 Coef_i(R_a, R_q) − 1`. -/
theorem propagate (hd : WOK F s B d) {t c : ℕ} {Ra Rb Rp Rq : ℕ × ℕ}
    (ha : Ra ∈ Seg F s B d t c) (hb : Rb ∈ Seg F s B d t c) (hp : Rp ∈ Seg F s B d t c)
    (hq : Rq ∈ Seg F s B d t c) (hab : key F Ra < key F Rb) (hbq : key F Rb ≤ key F Rq)
    (hpq : key F Rp < key F Rq) {i j : Fin n} (hi : i ∈ d.K Ra) (hj : j ∈ d.K Rb) (hij : i ≠ j)
    (hG : (ctxAt F s Rb.1).G i j ≠ 0) :
    Coef F s (ctxAt F s t).y Rb Rp j ≤ 2 * Coef F s (ctxAt F s t).y Ra Rq i - 1 := by
  classical
  obtain ⟨hRsa, -, hta, hsva, hsla⟩ := grp_spec (mem_filter.1 ha).1
  obtain ⟨hRsb, -, htb, hsvb, hslb⟩ := grp_spec (mem_filter.1 hb).1
  obtain ⟨hRsp, -, -, -, hslp⟩ := grp_spec (mem_filter.1 hp).1
  obtain ⟨hRsq, -, htq, -, hslq⟩ := grp_spec (mem_filter.1 hq).1
  obtain ⟨⟨-, hφa⟩, hCa, hlta⟩ := mem_Rs.1 hRsa
  obtain ⟨⟨-, hφb⟩, hCb, hltb⟩ := mem_Rs.1 hRsb
  obtain ⟨⟨-, hφp⟩, hCp, hltp⟩ := mem_Rs.1 hRsp
  obtain ⟨⟨-, hφq⟩, hCq, hltq⟩ := mem_Rs.1 hRsq
  set ℓ := (ctxAt F s t).y with hℓ
  have hya : (ctxAt F s Ra.1).y = ℓ := hsla
  have hyb : (ctxAt F s Rb.1).y = ℓ := hslb
  have hyq : (ctxAt F s Rq.1).y = ℓ := hslq
  -- the order of the moments
  have h1b : Ra.1 < Rb.1 ∨ (Ra.1 = Rb.1 ∧ Ra.2 + 1 ≤ Rb.2) := by
    rcases key_lt hφb hab with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hb2 : Rb.1 < Rq.1 ∨ (Rb.1 = Rq.1 ∧ Rb.2 ≤ Rq.2) := by
    rcases eq_or_lt_of_le hbq with he | hlt
    · rw [key_inj hφb hφq he]; exact Or.inr ⟨rfl, le_rfl⟩
    · rcases key_lt hφq hlt with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2.le⟩
  have hp2 : Rp.1 < Rq.1 ∨ (Rp.1 = Rq.1 ∧ Rp.2 + 1 ≤ Rq.2) := by
    rcases key_lt hφq hpq with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, h2⟩
  have hab1 : Ra.1 ≤ Rb.1 := by rcases h1b with h | h <;> omega
  have hbq1 : Rb.1 ≤ Rq.1 := by rcases hb2 with h | h <;> omega
  have hnd1 : NoDrop F s ℓ Ra.1 Rb.1 := seg_nodrop ha hb hab1
  have hnd2 : NoDrop F s ℓ Rb.1 Rq.1 := seg_nodrop hb hq hbq1
  -- survival of `i` (witness of `R_a`) and `j` (witness of `R_b`)
  have hwa := hd.rw Ra hRsa
  have hwb := hd.rw Rb hRsb
  have hcoli : ∀ σ, Ra.1 ≤ σ → σ ≤ t → col (traj F s σ).Mt i = col (traj F s Ra.1).Mt i :=
    fun σ h1 h2 => (hwa.transfer hr h1 (hsva.mono h2) i hi).1
  have hcolj : ∀ σ, Rb.1 ≤ σ → σ ≤ t → col (traj F s σ).Mt j = col (traj F s Rb.1).Mt j :=
    fun σ h1 h2 => (hwb.transfer hr h1 (hsvb.mono h2) j hj).1
  have hSi : ∀ σ, Ra.1 ≤ σ → σ ≤ t → (ctxAt F s σ).y = ℓ → (ctxAt F s σ).inS i :=
    fun σ h1 h2 hy => (hwa.at_call hr h1 (hsva.mono h2) (hy.trans hya.symm)).1 i hi
  have hobt : ∀ σ, CallAt F s σ → ∀ k l, (ctxAt F s σ).inS k → (ctxAt F s σ).inS l → k ≠ l →
      (ctxAt F s σ).G k l ≤ 0 := fun σ hC k l hk hl hkl => by
    obtain ⟨x, hc, hF, -, -⟩ := callAt_data hr hC
    exact (ctxOK_of_frame hr.hU hF hc).obt k l hk hl hkl
  set z := (U + Uᵀ) *ᵥ col (traj F s Ra.1).Mt i with hzdef
  have hdotG : ∀ σ, Ra.1 ≤ σ → σ ≤ t → ∀ k, col (traj F s σ).Mt k ⬝ᵥ z = (ctxAt F s σ).G k i :=
    fun σ h1 h2 k => by rw [hzdef, ← hcoli σ h1 h2, col_G hr]
  -- the edge `j – i` stays an edge
  have hGji : ∀ σ, Rb.1 ≤ σ → σ ≤ t → (ctxAt F s σ).G j i ≤ -1 := by
    intro σ h1 h2
    have e : (ctxAt F s σ).G j i = (ctxAt F s Rb.1).G j i := by
      show symA (traj F s σ).E j i = symA (traj F s Rb.1).E j i
      rw [G_colAt hr, G_colAt hr, hcolj σ h1 h2, hcoli σ (le_trans hab1 h1) h2, hcoli Rb.1 hab1 htb]
    have hsym : (ctxAt F s Rb.1).G j i = (ctxAt F s Rb.1).G i j := by
      show symA _ j i = symA _ i j
      simp only [symA, Matrix.add_apply, Matrix.transpose_apply, add_comm]
    have hle := hobt Rb.1 hCb j i (hwb.inS hr j hj) (hSi Rb.1 hab1 htb hyb) (Ne.symm hij)
    rw [e]; rw [hsym] at hle ⊢; omega
  -- window 1: from the end of `R_a` to the start of `R_b`
  have hw1 := window_le hr hCa hya (show Ra.2 + 1 ≤ _ by omega) hCb hyb hltb.le h1b hnd1 z
    (fun k => if k = i then 2 else 0) (fun σ h1 h2 hCσ hyσ k hk => by
      dsimp only
      rw [hdotG σ h1 (le_trans h2 htb)]
      split_ifs with hki
      · subst hki; rw [G_self hr]
      · exact hobt σ hCσ k i hk (hSi σ h1 (le_trans h2 htb) hyσ) hki)
  -- window 2: from the start of `R_b` to the start of `R_q`
  have hw2 := window_le hr hCb hyb hltb.le hCq hyq hltq.le hb2 hnd2 z
    (fun k => (if k = i then 2 else 0) - (if k = j then 1 else 0)) (fun σ h1 h2 hCσ hyσ k hk => by
      dsimp only
      rw [hdotG σ (le_trans hab1 h1) (le_trans h2 htq)]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, if_neg hij, G_self hr]; norm_num
      · by_cases hkj : k = j
        · subst hkj; rw [if_neg hki, if_pos rfl]; have := hGji σ h1 (le_trans h2 htq); omega
        · rw [if_neg hki, if_neg hkj]
          have := hobt σ hCσ k i hk (hSi σ (le_trans hab1 h1) (le_trans h2 htq) hyσ) hki; omega)
  simp only [ite_mul, zero_mul, sub_mul, one_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at hw1 hw2
  -- the values of `p_i` at the end of `R_a` and at the start of `R_q`
  have hpa : xi F s ℓ Ra.1 (Ra.2 + 1) ⬝ᵥ z = (ctxAt F s Ra.1).p ((ctxAt F s Ra.1).wsq F (Ra.2 + 1)) i :=
    xi_p hr _ hya i
  have hpq' : xi F s ℓ Rq.1 Rq.2 ⬝ᵥ z = (ctxAt F s Rq.1).p ((ctxAt F s Rq.1).wsq F Rq.2) i := by
    rw [hzdef, ← hcoli Rq.1 (le_trans hab1 hbq1) htq]; exact xi_p hr _ hyq i
  -- (C2) at the end of `R_a`
  have hC2 : 1 ≤ (ctxAt F s Ra.1).p ((ctxAt F s Ra.1).wsq F (Ra.2 + 1)) i + 2 * Tot F s Ra i := by
    obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hCa
    exact (ct.tr Ra.2 hlta).1.p2 i (hwa.sub hi)
  -- (C3) at the start of `R_q`
  have hTq : 0 ≤ Tot F s Rq i := by
    have := (reset_basic hr hCq hltq).1 i; unfold Tot; omega
  have hTa : 0 ≤ Tot F s Ra i := by
    have := (reset_basic hr hCa hlta).1 i; unfold Tot; omega
  have hC3 : (ctxAt F s Rq.1).p ((ctxAt F s Rq.1).wsq F Rq.2) i ≤ Tot F s Rq i := by
    obtain ⟨x, hc, hF, ct, -⟩ := callAt_data hr hCq
    have htr := ct.tr Rq.2 hltq
    by_cases hiA : i ∈ (ctxAt F s Rq.1).asq F Rq.2
    · exact htr.1.p3 i hiA
    · by_contra hcon
      apply hiA
      apply htr.2.2.1
      rw [List.mem_toFinset]
      simp only [Ctx.posList, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨hSi Rq.1 (le_trans hab1 hbq1) htq hyq, by omega⟩
  -- the bookkeeping of moments
  have hmo : mom F s ℓ Rp.1 (Rp.2 + 1) j ≤ mom F s ℓ Rq.1 Rq.2 j :=
    mom_mono hr hCp ((show lslot F s Rp = ℓ from hslp)) hltp hCq hltq.le hp2 j
  have eTa := tot_eq (F := F) (s := s) (ℓ := ℓ) Ra i
  have eTq := tot_eq (F := F) (s := s) (ℓ := ℓ) Rq i
  unfold Coef
  simp only [Pi.sub_apply] at hw1 hw2 ⊢
  linarith

end Bfs

section Rank

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- Rank of `R` in the segment `(t, c)`: the number of later members. -/
noncomputable def rk (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (R : ℕ × ℕ) : ℕ :=
  ((Seg F s B d t c).filter (fun R' => key F R < key F R')).card

/-- `i` **qualifies** at `R` at depth `dd`: `i ∈ K_R` and `Coef_i(R, R') < 2^dd M` for every member `R' ≥ R` of the
segment with rank `≥ dd`. -/
def Qual (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (M : ℝ) (i : Fin n) (dd : ℕ) (R : ℕ × ℕ) :
    Prop :=
  i ∈ d.K R ∧ ∀ R' ∈ Seg F s B d t c, key F R ≤ key F R' → dd ≤ rk F s B d t c R' →
    (Coef F s (ctxAt F s t).y R R' i : ℝ) < 2 ^ dd * M

/-- `R` is **marked**: the first member of its segment at which some (label, depth `< 10`) qualifies. -/
def Marked (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (M : ℝ) (R : ℕ × ℕ) : Prop :=
  ∃ i, ∃ dd < 10, Qual F s B d t c M i dd R ∧
    ∀ R'' ∈ Seg F s B d t c, key F R'' < key F R → ¬ Qual F s B d t c M i dd R''

open Classical in
/-- The number of `ℓ`-drops in `[s_t, t)`. -/
noncomputable def Dd (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℕ :=
  ((Ico (first F s B d t).1 t).filter (LDrop F s (ctxAt F s t).y)).card

lemma seg_phase {t c : ℕ} {R : ℕ × ℕ} (h : R ∈ Seg F s B d t c) : R.2 < F.phases :=
  (mem_Rs.1 (grp_spec (mem_filter.1 h).1).1).1.2

lemma rk_lt {t c : ℕ} {R R' : ℕ × ℕ} (hR' : R' ∈ Seg F s B d t c) (h : key F R < key F R') :
    rk F s B d t c R' < rk F s B d t c R := by
  classical
  unfold rk
  apply card_lt_card
  have hsub : (Seg F s B d t c).filter (fun R'' => key F R' < key F R'') ⊆
      (Seg F s B d t c).filter (fun R'' => key F R < key F R'') := fun x hx => by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans h hx.2⟩
  refine (ssubset_iff_of_subset hsub).2 ⟨R', mem_filter.2 ⟨hR', h⟩, fun hx => ?_⟩
  simp only [mem_filter] at hx; exact lt_irrefl _ hx.2

lemma rk_inj {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ Seg F s B d t c) (hR' : R' ∈ Seg F s B d t c)
    (h : rk F s B d t c R = rk F s B d t c R') : R = R' := by
  rcases lt_trichotomy (key F R) (key F R') with hk | hk | hk
  · have := rk_lt hR' hk; omega
  · exact key_inj (seg_phase hR) (seg_phase hR') hk
  · have := rk_lt hR hk; omega

/-- The next member of the segment has rank one less. -/
lemma next_mem {t c : ℕ} {R : ℕ × ℕ} (h0 : 0 < rk F s B d t c R) :
    ∃ R' ∈ Seg F s B d t c, key F R < key F R' ∧ rk F s B d t c R' + 1 = rk F s B d t c R := by
  classical
  have hne : ((Seg F s B d t c).filter (fun R' => key F R < key F R')).Nonempty := card_pos.1 h0
  obtain ⟨R', hR'X, hmin⟩ := ((Seg F s B d t c).filter (fun R' => key F R < key F R')).exists_min_image
    (key F) hne
  have hR'X' := mem_filter.1 hR'X
  refine ⟨R', hR'X'.1, hR'X'.2, ?_⟩
  have e : (Seg F s B d t c).filter (fun R'' => key F R' < key F R'') =
      ((Seg F s B d t c).filter (fun R' => key F R < key F R')).erase R' := by
    ext R''
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => by rw [e] at h2; exact lt_irrefl _ h2, h1, lt_trans hR'X'.2 h2⟩
    · rintro ⟨hne', h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne (hmin R'' (mem_filter.2 ⟨h1, h2⟩)) fun e => hne' ?_⟩
      exact (key_inj (seg_phase hR'X'.1) (seg_phase h1) e).symm
  unfold rk
  rw [e, card_erase_of_mem hR'X]
  have : 0 < ((Seg F s B d t c).filter (fun R' => key F R < key F R')).card := card_pos.2 hne
  omega

lemma low_rank_card (t c : ℕ) :
    ((Seg F s B d t c).filter (fun R => rk F s B d t c R < 9)).card ≤ 9 := by
  classical
  calc _ ≤ (range 9).card := card_le_card_of_injOn (rk F s B d t c)
        (by intro R hR; simp only [coe_filter, Set.mem_setOf_eq] at hR; simp [hR.2])
        (by intro R hR R' hR' e
            simp only [coe_filter, Set.mem_setOf_eq] at hR hR'
            exact rk_inj hR.1 hR'.1 e)
    _ = 9 := card_range 9

variable (hr : RunOK U h₀ P F s)
include hr

/-- Propagation in terms of qualification. -/
theorem qual_prop (hd : WOK F s B d) {t c : ℕ} {M : ℝ} {Ra Rb : ℕ × ℕ} {i j : Fin n} {dd : ℕ}
    (ha : Ra ∈ Seg F s B d t c) (hb : Rb ∈ Seg F s B d t c) (hab : key F Ra < key F Rb)
    (hq : Qual F s B d t c M i dd Ra) (hrk : dd + 1 ≤ rk F s B d t c Rb) (hj : j ∈ d.K Rb) (hij : i ≠ j)
    (hG : (ctxAt F s Rb.1).G i j ≠ 0) : Qual F s B d t c M j (dd + 1) Rb := by
  refine ⟨hj, fun Rp hp hbp hrp => ?_⟩
  obtain ⟨Rq, hRq, hpq, hrq⟩ := next_mem (F := F) (s := s) (B := B) (d := d) (t := t) (c := c) (R := Rp) (by omega)
  have hqa := hq.2 Rq hRq (by omega) (by omega)
  have hpr := propagate hr hd ha hb hp hRq hab (by omega) hpq hq.1 hj hij hG
  have hpr' : (Coef F s (ctxAt F s t).y Rb Rp j : ℝ) ≤ 2 * (Coef F s (ctxAt F s t).y Ra Rq i : ℝ) - 1 := by
    exact_mod_cast hpr
  rw [pow_succ]
  linarith

/-- Depth `0`: the anchor qualifies (Lemma 6.5). -/
theorem qual0 (hd : WOK F s B d) {t c : ℕ} {M : ℝ} {R : ℕ × ℕ} (hR : R ∈ Seg F s B d t c)
    (hM : ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) ≤ M * (traj F s R.1).h (anchor F s d R)) :
    Qual F s B d t c M (anchor F s d R) 0 R := by
  refine ⟨anchor_mem (hd.mem R (grp_spec (mem_filter.1 hR).1).1), fun R' hR' hk _ => ?_⟩
  rw [pow_zero, one_mul]
  exact depth0 hr hd hR hR' hk hM

/-- **Lemma 6.7 (bounded charges)**: an unmarked member of rank `≥ 9` has `T_k < 2^9 M` on its whole witness. -/
theorem regular_bound (hd : WOK F s B d) {t c : ℕ} {M : ℝ} {R : ℕ × ℕ} (hR : R ∈ Seg F s B d t c)
    (hM : ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) ≤ M * (traj F s R.1).h (anchor F s d R))
    (h9 : 9 ≤ rk F s B d t c R) (hnm : ¬ Marked F s B d t c M R) :
    ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M := by
  classical
  have hRs := (grp_spec (mem_filter.1 hR).1).1
  have hM0 : 0 < M := by
    have h1 : (0 : ℝ) < (traj F s (first F s B d t).1).h (ctxAt F s t).y := by
      exact_mod_cast (hr.finv _).pos _
    have h2 : (0 : ℝ) < (traj F s R.1).h (anchor F s d R) := by exact_mod_cast (hr.finv _).pos _
    by_contra hneg
    push Not at hneg
    have : M * (traj F s R.1).h (anchor F s d R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h2.le
    linarith
  have hearly : ∀ i dd, dd < 10 → Qual F s B d t c M i dd R →
      ∃ R'' ∈ Seg F s B d t c, key F R'' < key F R ∧ Qual F s B d t c M i dd R'' := by
    intro i dd hdd hq
    by_contra hcon
    push Not at hcon
    exact hnm ⟨i, dd, hdd, hq, fun R'' h1 h2 => hcon R'' h1 h2⟩
  let Q : ℕ → Finset (Fin n) := fun dd => (d.K R).filter (fun k => ∃ d' ≤ dd, Qual F s B d t c M k d' R)
  have hmemQ : ∀ dd k, k ∈ Q dd ↔ k ∈ d.K R ∧ ∃ d' ≤ dd, Qual F s B d t c M k d' R := fun dd k => by
    simp only [Q, mem_filter]
  have hQsub : ∀ dd, Q dd ⊆ d.K R := fun dd k hk => ((hmemQ dd k).1 hk).1
  have hQmono : ∀ dd, Q dd ⊆ Q (dd + 1) := fun dd k hk => by
    obtain ⟨hk, d', hd', hq⟩ := (hmemQ dd k).1 hk
    exact (hmemQ _ k).2 ⟨hk, d', by omega, hq⟩
  have hclaim : ∀ dd ≤ 9, Q dd = d.K R ∨ dd + 1 ≤ (Q dd).card := by
    intro dd
    induction dd with
    | zero =>
      intro _; right
      have hα := qual0 hr hd hR hM
      exact card_pos.2 ⟨anchor F s d R, (hmemQ 0 _).2 ⟨hα.1, 0, le_rfl, hα⟩⟩
    | succ dd ih =>
      intro hdd
      by_cases hfull : Q dd = d.K R
      · left; exact Subset.antisymm (hQsub _) (hfull ▸ hQmono dd)
      · right
        have hc : dd + 1 ≤ (Q dd).card := (ih (by omega)).resolve_left hfull
        have hne : (Q dd).Nonempty := card_pos.1 (by omega)
        have hnc : ¬ (∀ a ∈ Q dd, ∀ b ∈ d.K R, (ctxAt F s R.1).G a b ≠ 0 → b ∈ Q dd) :=
          fun hcl => hfull (hd.conn R hRs (Q dd) (hQsub dd) hne hcl)
        push Not at hnc
        obtain ⟨a, ha, b, hb, hab, hbn⟩ := hnc
        obtain ⟨-, d', hd', hqa⟩ := (hmemQ dd a).1 ha
        have hne' : a ≠ b := fun e => hbn (e ▸ ha)
        obtain ⟨Ra, hRa, hkey, hqRa⟩ := hearly a d' (by omega) hqa
        have hqb := qual_prop hr hd hRa hR hkey hqRa (by omega) hb hne' hab
        have hbQ : b ∈ Q (dd + 1) := (hmemQ _ b).2 ⟨hb, d' + 1, by omega, hqb⟩
        have hss : Q dd ⊂ Q (dd + 1) := (ssubset_iff_of_subset (hQmono dd)).2 ⟨b, hbQ, hbn⟩
        have := card_lt_card hss
        omega
  have hQ9 : Q 9 = d.K R := by
    rcases hclaim 9 le_rfl with h | h
    · exact h
    · exact eq_of_subset_of_card_le (hQsub 9) (by have := (hd.rw R hRs).card; omega)
  intro k hk
  rw [← hQ9] at hk
  obtain ⟨-, d', hd', hq⟩ := (hmemQ 9 k).1 hk
  have h1 := hq.2 R hR le_rfl (by omega)
  have e : Coef F s (ctxAt F s t).y R R k = Tot F s R k := by
    unfold Coef; rw [tot_eq (F := F) (s := s) (ℓ := (ctxAt F s t).y) R k]; simp only [Pi.sub_apply]
  rw [e] at h1
  have h2 : (2 : ℝ) ^ d' * M ≤ 2 ^ 9 * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd') hM0.le
  linarith

open Classical in
/-- At most `10 (n − 1)` marked members per segment. -/
theorem marked_card (hd : WOK F s B d) (t c : ℕ) (M : ℝ) :
    ((Seg F s B d t c).filter (Marked F s B d t c M)).card ≤ 10 * (n - 1) := by
  classical
  let First : Fin n × ℕ → Finset (ℕ × ℕ) := fun p => (Seg F s B d t c).filter (fun R =>
    Qual F s B d t c M p.1 p.2 R ∧ ∀ R'' ∈ Seg F s B d t c, key F R'' < key F R → ¬ Qual F s B d t c M p.1 p.2 R'')
  have hsub : (Seg F s B d t c).filter (Marked F s B d t c M) ⊆
      ((univ.erase (ctxAt F s t).y) ×ˢ range 10).biUnion First := by
    intro R hR
    obtain ⟨hRS, i, dd, hdd, hq, hmin⟩ := mem_filter.1 hR
    obtain ⟨hRs, -, -, -, hy⟩ := grp_spec (mem_filter.1 hRS).1
    have hin := (hd.rw R hRs).inS hr i hq.1
    have hpos := (hr.finv R.1).pos i
    have hiℓ : i ≠ (ctxAt F s t).y := fun e => by
      unfold Ctx.inS Ctx.H at hin
      have hy' : (ctxAt F s R.1).y = i := hy.trans e.symm
      rw [hy'] at hin
      have : (ctxAt F s R.1).h i = (traj F s R.1).h i := rfl
      omega
    rw [mem_biUnion]
    exact ⟨(i, dd), mem_product.2 ⟨mem_erase.2 ⟨hiℓ, mem_univ _⟩, mem_range.2 hdd⟩,
      mem_filter.2 ⟨hRS, hq, hmin⟩⟩
  have hone : ∀ p, (First p).card ≤ 1 := fun p => by
    rw [card_le_one]
    intro R1 h1 R2 h2
    obtain ⟨h1S, hq1, hm1⟩ := mem_filter.1 h1
    obtain ⟨h2S, hq2, hm2⟩ := mem_filter.1 h2
    rcases lt_trichotomy (key F R1) (key F R2) with hk | hk | hk
    · exact absurd hq1 (hm2 R1 h1S hk)
    · exact key_inj (seg_phase h1S) (seg_phase h2S) hk
    · exact absurd hq2 (hm1 R2 h2S hk)
  calc _ ≤ (((univ.erase (ctxAt F s t).y) ×ˢ range 10).biUnion First).card := card_le_card hsub
    _ ≤ ∑ p ∈ (univ.erase (ctxAt F s t).y) ×ˢ range 10, (First p).card := card_biUnion_le
    _ ≤ ∑ p ∈ (univ.erase (ctxAt F s t).y) ×ˢ range 10, 1 := sum_le_sum fun p _ => hone p
    _ = 10 * (n - 1) := by
        rw [sum_const, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          card_range, smul_eq_mul, mul_one, mul_comm]

/-- **Lemma 6.8 per group**: all but `(Dd t + 1)(10(n−1) + 9)` members of the group of `t` have `T < 2^9 M` on their
whole witness (given the anchor ratio `h_ℓ(s_t) ≤ M h_α` for all members). -/
theorem grp_card (hd : WOK F s B d) (t : ℕ) (M : ℝ)
    (hM : ∀ R ∈ Grp F s B d t,
      ((traj F s (first F s B d t).1).h (ctxAt F s t).y : ℝ) ≤ M * (traj F s R.1).h (anchor F s d R)) :
    (Grp F s B d t).card ≤ (Dd F s B d t + 1) * (10 * (n - 1) + 9) +
      ((Grp F s B d t).filter (fun R => ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M)).card := by
  classical
  let Exc : ℕ → Finset (ℕ × ℕ) := fun c =>
    (Seg F s B d t c).filter (fun R => rk F s B d t c R < 9 ∨ Marked F s B d t c M R)
  have hsplit : Grp F s B d t ⊆ (Grp F s B d t).filter (fun R => ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M) ∪
      (range (Dd F s B d t + 1)).biUnion Exc := by
    intro R hR
    by_cases hg : ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M
    · exact mem_union_left _ (mem_filter.2 ⟨hR, hg⟩)
    · apply mem_union_right
      rw [mem_biUnion]
      have hRseg : R ∈ Seg F s B d t (kap F s B d t R) := mem_filter.2 ⟨hR, rfl⟩
      refine ⟨kap F s B d t R, mem_range.2 ?_, mem_filter.2 ⟨hRseg, ?_⟩⟩
      · have hle : R.1 ≤ t := (grp_spec hR).2.2.1
        unfold kap Dd
        have := card_le_card (filter_subset_filter (LDrop F s (ctxAt F s t).y)
          (Ico_subset_Ico_right (a := (first F s B d t).1) hle))
        omega
      · by_contra hcon
        push Not at hcon
        exact hg (regular_bound hr hd hRseg (hM R hR) hcon.1 hcon.2)
  have hexc : ∀ c, (Exc c).card ≤ 10 * (n - 1) + 9 := fun c => by
    simp only [Exc, filter_or]
    have h1 := card_union_le ((Seg F s B d t c).filter (fun R => rk F s B d t c R < 9))
      ((Seg F s B d t c).filter (Marked F s B d t c M))
    have h2 := low_rank_card (s := s) (B := B) (d := d) (F := F) t c
    have h3 := marked_card hr hd t c M
    omega
  calc (Grp F s B d t).card ≤ _ := card_le_card hsplit
    _ ≤ _ := card_union_le _ _
    _ ≤ ((Grp F s B d t).filter (fun R => ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M)).card +
          ∑ c ∈ range (Dd F s B d t + 1), (Exc c).card := by
        have := card_biUnion_le (s := range (Dd F s B d t + 1)) (t := Exc)
        omega
    _ ≤ ((Grp F s B d t).filter (fun R => ∀ k ∈ d.K R, (Tot F s R k : ℝ) < 2 ^ 9 * M)).card +
          ∑ c ∈ range (Dd F s B d t + 1), (10 * (n - 1) + 9) := by
        have := sum_le_sum (s := range (Dd F s B d t + 1)) fun c _ => hexc c
        omega
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

end Rank

end QuiverMutation.SimpleDesc.Phase
