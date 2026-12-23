import QuiverMutation.SimpleDesc.EvictProp
import QuiverMutation.SimpleDesc.PhaseLinBfs

/-!
# LEVICT: the delayed certificate (`LEVICT-PROOF.md` Lemmas 5.4–5.8)

* `res_le`, `fired_le`: residence totals are bounded by the subtraction since the label was outside; a positive
  label is fired by at least its pairing before the call is exhausted or within `2n` admissions (Lemma 3.4);
* `resid_bound` (Lemma 5.4), `next_cut` (Lemma 5.5), `epropagate` (Lemma 5.6, with factor `2`);
* ranks `erk`, qualification `EQual` with rank spacing `4n`, `eregular_bound` (Lemma 5.7), `egrp_card` (Lemma 5.8).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

lemma sum_Ico_tele_int (g : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) : ∑ τ ∈ Ico a b, (g (τ + 1) - g τ) = g b - g a := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih => rw [sum_Ico_succ_top hab, ih]; ring

section CallFire

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
  {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hU hF hc hcall

/-- A residence total is at most the subtraction since a time at which the label was outside. -/
lemma res_le {i : Fin n} {γ α : ℕ} (hγ : i ∉ (c.esq F γ).A) (hγα : γ ≤ α) (hα : α ≤ c.nadm F) :
    (c.esq F α).R i ≤ c.ewsq F α i - c.ewsq F γ i := by
  have := res_pay hU hF hc hcall (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl) i hγ α hγα hα
  simp only [one_mul] at this
  rwa [sum_Ico_tele_int (fun β => c.ewsq F β i) hγα] at this

/-- **A positive label is fired** by at least its pairing, before the call is exhausted or within `2n`
admissions (Lemmas 3.3–3.4). -/
lemma fired_le {i : Fin n} (hiS : c.inS i) {α₀ α₁ : ℕ} (hp : 0 < c.p (c.ewsq F α₀) i) (h01 : α₀ ≤ α₁)
    (h1 : α₁ ≤ c.nadm F) (hor : c.p (c.ewsq F α₁) i ≤ 0 ∨ α₀ + 2 * n ≤ α₁) :
    c.p (c.ewsq F α₀) i ≤ c.ewsq F α₁ i - c.ewsq F α₀ i := by
  classical
  have hi0 : i ∉ (c.esq F α₀).A := fun h => by
    have := (ci_esq (F := F) hU hF hc hcall α₀ (by omega)).sorted i h; rw [ewsq_def] at hp; omega
  obtain ⟨α, h1α, h2α, hent, hpα⟩ : ∃ α, α₀ ≤ α ∧ α < α₁ ∧ entOf c (c.esq F α) = i ∧
      c.p (c.ewsq F α₀) i ≤ c.p (c.ewsq F α) i := by
    rcases hor with hneg | h2n
    · by_cases hex : ∃ α, α₀ ≤ α ∧ α < α₁ ∧ entOf c (c.esq F α) = i
      · obtain ⟨α, ⟨a1, a2, a3⟩, hmin⟩ : ∃ α, (α₀ ≤ α ∧ α < α₁ ∧ entOf c (c.esq F α) = i) ∧
            ∀ β, (α₀ ≤ β ∧ β < α₁ ∧ entOf c (c.esq F β) = i) → α ≤ β :=
          ⟨Nat.find hex, Nat.find_spec hex, fun β hβ => Nat.find_min' hex hβ⟩
        exact ⟨α, a1, a2, a3, (first_entry hU hF hc hcall hiS hi0 α a1 (by omega) fun β hb1 hb2 he =>
          absurd (hmin β ⟨hb1, by omega, he⟩) (by omega)).2⟩
      · push Not at hex
        have := (first_entry hU hF hc hcall hiS hi0 α₁ h01 h1 fun β hb1 hb2 => hex β hb1 hb2).2
        omega
    · obtain ⟨α, a1, a2, a3, a4⟩ := service hU hF hc hcall hiS hp (by omega)
      exact ⟨α, a1, by omega, a3, a4⟩
  obtain ⟨-, -, -, -, -, -, hfx, -⟩ := step_at hU hF hc hcall (by omega : α < c.nadm F)
  rw [hent] at hfx
  have m1 := ewsq_mono hU hF hc hcall h1α (by omega : α ≤ c.nadm F) i
  have m2 := ewsq_mono hU hF hc hcall (by omega : α + 1 ≤ α₁) h1 i
  simp only [ewsq_def] at m1 m2 hpα hfx ⊢
  omega

end CallFire

section Cert

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ} {d : WData n}

open Classical in
/-- Rank of `R` in the segment `(t, c)`: the number of later members. -/
noncomputable def erk (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (R : ℕ × ℕ) : ℕ :=
  ((ESeg F s B d t c).filter (fun R' => ekey n F R < ekey n F R')).card

variable (hr : ERunOK U h₀ P F s)
include hr

/-- A call on `ℓ` that writes without an `ℓ`-drop ends exhausted at its last selection state. -/
lemma nodrop_exhausted {τ : ℕ} {ℓ : Fin n} (hC : ECallAt F s τ) (hy : (ectxAt F s τ).y = ℓ)
    (hN : EIsNext F (etraj F s τ)) (hnd : ¬ ELDrop F s ℓ τ) :
    ∀ j, (ectxAt F s τ).inS j → (ectxAt F s τ).p ((ectxAt F s τ).ewsq F ((ectxAt F s τ).nadm F)) j ≤ 0 := by
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  obtain ⟨ε, hW, hMt, -, hQC⟩ := ewend_facts hr hC hN
  obtain ⟨-, Wp, -, -, -, -, -, -, hlast⟩ := end_spec hr.hU hr.hV hF hc hcall hW
  set c := ectxAt F s τ
  set W := c.ewend F
  have hcol : col (etraj F s (τ + 1)).Mt ℓ = ε • ((etraj F s τ).Mt *ᵥ (ev ℓ - W)) := by
    rw [hMt, col_colOp_mul, if_pos hy.symm, mulVec_smul, hy]
  have hht : (etraj F s (τ + 1)).h ℓ = ε * c.ht W := by
    rw [← eh_colAt hr, hcol, dotProduct_smul, dotProduct_mulVec, ← (hr.finv τ).hh, smul_eq_mul]
    congr 1
    rw [← hy]; simp [Ctx.ht, dotProduct_sub, ev]; rfl
  have hH : c.H = (etraj F s τ).h ℓ := by rw [← hy]; rfl
  have hdrop : ε = -1 ∨ (0 < c.ht W ∧ 32 * c.ht W ≤ 31 * c.H) → ELDrop F s ℓ τ := by
    intro hcase
    have hlt : (etraj F s (τ + 1)).h ℓ < (etraj F s τ).h ℓ ∧
        32 * (etraj F s (τ + 1)).h ℓ ≤ 31 * (etraj F s τ).h ℓ := by
      rw [hht, ← hH]
      have hHp := (ctxOK_of_frame hr.hU hF hc).Hpos
      rcases hQC.2.2 with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2, -⟩
      · constructor <;> omega
      · constructor <;> omega
      · rcases hcase with h | h
        · norm_num at h
        · omega
    refine ⟨fun e => ?_, hlt.2⟩
    have : (etraj F s (τ + 1)).h ℓ = (etraj F s τ).h ℓ := by rw [← eh_colAt hr, e, eh_colAt hr]
    omega
  rcases hQC.2.2 with ⟨rfl, -⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, -, hex⟩
  · exact absurd (hdrop (Or.inl rfl)) hnd
  · exact absurd (hdrop (Or.inr ⟨h1, h2⟩)) hnd
  · rw [← hlast ⟨rfl, h1⟩]; exact hex

omit hr in
/-- Same call: the cumulative subtraction between two selection times is the call's subtraction. -/
lemma ecoef_same {ℓ : Fin n} {R R' : ℕ × ℕ} (hτ : R.1 = R'.1) (i : Fin n) :
    ECoef F s ℓ R R' i = (ectxAt F s R'.1).ewsq F (R'.2 / n) i - (ectxAt F s R'.1).ewsq F (R.2 / n) i := by
  unfold ECoef emom; rw [hτ]; simp only [Pi.sub_apply, Pi.add_apply]; ring

/-- `0 ≤ Coef` along key order in a segment. -/
lemma ecoef_nonneg (hd : EWOK F s B d) {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c)
    (hR' : R' ∈ ESeg F s B d t c) (hkey : ekey n F R ≤ ekey n F R') (i : Fin n) :
    0 ≤ ECoef F s (ectxAt F s t).y R R' i := by
  obtain ⟨hRs, -, -, -, hsl⟩ := egrp_spec (mem_filter.1 hR).1
  obtain ⟨hRs', -, -, -, -⟩ := egrp_spec (mem_filter.1 hR').1
  obtain ⟨-, hC, hlt⟩ := mem_ERs.1 hRs
  obtain ⟨-, hC', hlt'⟩ := mem_ERs.1 hRs'
  have := emom_mono hr hC hsl hlt.1 hC' hlt'.1 (ekey_mom hr hRs hRs' hkey) i
  unfold ECoef; simp only [Pi.sub_apply]; omega

/-- **Residence totals at a later member** (Lemma 5.4): if `k` is in the witnesses of `R_a < R_b` of one
segment, `R_k(R_b) ≤ Coef_k(R_a, R_b)` (the residence current at `R_b` began after the moment of `R_a`). -/
theorem etot_le_coef (hd : EWOK F s B d) {t c : ℕ} {Ra Rb : ℕ × ℕ} (ha : Ra ∈ ESeg F s B d t c)
    (hb : Rb ∈ ESeg F s B d t c) (hab : ekey n F Ra < ekey n F Rb) {i : Fin n} (hia : i ∈ d.K Ra)
    (hib : i ∈ d.K Rb) : eTot F s Rb i ≤ ECoef F s (ectxAt F s t).y Ra Rb i := by
  classical
  have hc0 := ecoef_nonneg hr hd ha hb hab.le i
  obtain ⟨hRsa, -, -, -, hsla⟩ := egrp_spec (mem_filter.1 ha).1
  obtain ⟨hRsb, -, -, -, hslb⟩ := egrp_spec (mem_filter.1 hb).1
  obtain ⟨⟨-, hφa⟩, hCa, hlta⟩ := mem_ERs.1 hRsa
  obtain ⟨⟨-, hφb⟩, hCb, hltb⟩ := mem_ERs.1 hRsb
  rw [hd.Keq Ra hRsa] at hia
  rw [hd.Keq Rb hRsb] at hib
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hCb
  by_cases hx : i = ex F s Rb
  · have hout : i ∉ (est F s Rb).A := by rw [hx]; exact (ev_prune hr hRsb).2.2.2.1
    have : eTot F s Rb i = 0 := esq_R0 hr.hU hF hc hcall _ hltb.1 i hout
    omega
  have hiold : i ∈ (eK F s Rb).erase (ex F s Rb) := mem_erase.2 ⟨hx, hib⟩
  show (est F s Rb).R i ≤ _
  have hlex := ekey_mom hr hRsa hRsb hab.le
  rcases hlex with hlt | ⟨hτ, hαle⟩
  · have h1 := res_le (F := F) hr.hU hF hc hcall (i := i) (γ := 0) (α := Rb.2 / n) (by simp [esq_zero, St.init])
      (Nat.zero_le _) hltb.1
    have h2 := emom_mono hr hCa hsla hlta.1 hCb (Nat.zero_le _) (Or.inl hlt) i
    have e0 : (ectxAt F s Rb.1).ewsq F 0 = 0 := rfl
    rw [e0] at h1
    unfold ECoef
    simp only [emom, Pi.sub_apply, Pi.add_apply, e0, Pi.zero_apply, add_zero] at h2 ⊢
    simp only [Pi.zero_apply, sub_zero] at h1
    have : (est F s Rb).R i = ((ectxAt F s Rb.1).esq F (Rb.2 / n)).R i := rfl
    linarith
  · rw [ecoef_same hτ]
    have hk2 : Ra.2 < Rb.2 := by
      rcases ekey_lt hφb hab with h | ⟨-, h2⟩
      · omega
      · exact h2
    by_cases hxa : i = ex F s Ra
    · have hout : i ∉ (est F s Ra).A := by rw [hxa]; exact (ev_prune hr hRsa).2.2.2.1
      have hout' : i ∉ ((ectxAt F s Rb.1).esq F (Ra.2 / n)).A := by
        have e : est F s Ra = (ectxAt F s Rb.1).esq F (Ra.2 / n) := by unfold est; rw [hτ]
        rw [← e]; exact hout
      exact res_le hr.hU hF hc hcall hout' hαle hltb.1
    · have hio : i ∈ (eK F s Ra).erase (ex F s Ra) := mem_erase.2 ⟨hxa, hia⟩
      obtain ⟨hlt2, hout⟩ := old_twice hr hRsa hRsb hτ hk2 hio hiold
      rw [hτ] at hout
      have h1 := res_le hr.hU hF hc hcall hout (by omega) hltb.1
      have hlt3 : Ra.2 / n + 1 ≤ (ectxAt F s Rb.1).nadm F := by have := hltb.1; omega
      have h2 := ewsq_mono hr.hU hF hc hcall (by omega : Ra.2 / n ≤ Ra.2 / n + 1) hlt3 i
      exact le_trans h1 (by linarith)

/-- **Lemma 5.4 (residence bound)**: if `i` is in the witnesses of `R_a < R_b` of one segment, then
`p_i(R_b) + 2 Coef_i(R_a, R_b) ≥ 1`. -/
theorem resid_bound (hd : EWOK F s B d) {t c : ℕ} {Ra Rb : ℕ × ℕ} (ha : Ra ∈ ESeg F s B d t c)
    (hb : Rb ∈ ESeg F s B d t c) (hab : ekey n F Ra < ekey n F Rb) {i : Fin n} (hia : i ∈ d.K Ra)
    (hib : i ∈ d.K Rb) :
    1 ≤ (ectxAt F s Rb.1).p ((ectxAt F s Rb.1).ewsq F (Rb.2 / n)) i + 2 * ECoef F s (ectxAt F s t).y Ra Rb i := by
  have hc0 := ecoef_nonneg hr hd ha hb hab.le i
  have hT := etot_le_coef hr hd ha hb hab hia hib
  obtain ⟨hRsb, -⟩ := egrp_spec (mem_filter.1 hb).1
  obtain ⟨-, -, hpx, -, hI, -⟩ := ev_prune hr hRsb
  rw [hd.Keq Rb hRsb] at hib
  by_cases hx : i = ex F s Rb
  · have : 0 < (ectxAt F s Rb.1).p ((ectxAt F s Rb.1).ewsq F (Rb.2 / n)) i := by rw [hx]; exact hpx
    omega
  have hiold : i ∈ (eK F s Rb).erase (ex F s Rb) := mem_erase.2 ⟨hx, hib⟩
  obtain ⟨-, -, -, -, -, -, -, hold⟩ := ev_K hr hRsb
  obtain ⟨-, -, -, hAst⟩ := ev_resid hr hRsb
  have hres := hI.res i (hAst (hold hiold))
  have e : (ectxAt F s Rb.1).p ((ectxAt F s Rb.1).ewsq F (Rb.2 / n)) i = (ectxAt F s Rb.1).p (est F s Rb).W i := rfl
  unfold eTot at hT
  rw [e]; omega

omit hr in
/-- The members of a segment between `R_p` and `R_q` in one call are events of the selection times in
`[α_p, α_q]`: `rk R_p − rk R_q + 1 ≤ Σ_{α_p ≤ α ≤ α_q} evN`. -/
lemma seg_count {t c : ℕ} {Rp Rq : ℕ × ℕ} (hp : Rp ∈ ESeg F s B d t c) (hq : Rq ∈ ESeg F s B d t c)
    (hτ : Rp.1 = Rq.1) (hpq : ekey n F Rp < ekey n F Rq) :
    erk F s B d t c Rp - erk F s B d t c Rq + 1 ≤
      ∑ α ∈ Icc (Rp.2 / n) (Rq.2 / n), evN (ectxAt F s Rp.1) F ((ectxAt F s Rp.1).esq F α) := by
  classical
  set A1 := (ESeg F s B d t c).filter (fun R' => ekey n F Rp < ekey n F R')
  set A2 := (ESeg F s B d t c).filter (fun R' => ekey n F Rq < ekey n F R')
  have h21 : A2 ⊆ A1 := fun R hR => by
    simp only [A1, A2, mem_filter] at hR ⊢; exact ⟨hR.1, lt_trans hpq hR.2⟩
  have hRp : Rp ∉ A1 \ A2 := fun h => by simp [A1] at h
  set T := insert Rp (A1 \ A2)
  have hcardT : T.card = erk F s B d t c Rp - erk F s B d t c Rq + 1 := by
    rw [card_insert_of_notMem hRp, card_sdiff_of_subset h21]; rfl
  have hsegERs : ∀ R ∈ ESeg F s B d t c, R ∈ ERs F s B := fun R hR => (egrp_spec (mem_filter.1 hR).1).1
  have hTmem : ∀ R ∈ T, R ∈ ESeg F s B d t c ∧ ekey n F Rp ≤ ekey n F R ∧ ekey n F R ≤ ekey n F Rq := by
    intro R hR
    rcases mem_insert.1 hR with rfl | hR
    · exact ⟨hp, le_rfl, hpq.le⟩
    · simp only [A1, A2, mem_sdiff, mem_filter, not_and, not_lt] at hR
      exact ⟨hR.1.1, hR.1.2.le, hR.2 hR.1.1⟩
  obtain ⟨⟨-, hφp⟩, -⟩ := mem_ERs.1 (hsegERs Rp hp)
  obtain ⟨⟨-, hφq⟩, -⟩ := mem_ERs.1 (hsegERs Rq hq)
  have hpos : ∀ R ∈ T, R.1 = Rp.1 ∧ Rp.2 ≤ R.2 ∧ R.2 ≤ Rq.2 := by
    intro R hR
    obtain ⟨hRS, h1, h2⟩ := hTmem R hR
    obtain ⟨⟨-, hφ⟩, -⟩ := mem_ERs.1 (hsegERs R hRS)
    have l1 : Rp.1 < R.1 ∨ (Rp.1 = R.1 ∧ Rp.2 ≤ R.2) := by
      rcases eq_or_lt_of_le h1 with he | hlt
      · rw [ekey_inj hφp hφ he]; exact Or.inr ⟨rfl, le_rfl⟩
      · rcases ekey_lt hφ hlt with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2.le⟩
    have l2 : R.1 < Rq.1 ∨ (R.1 = Rq.1 ∧ R.2 ≤ Rq.2) := by
      rcases eq_or_lt_of_le h2 with he | hlt
      · rw [ekey_inj hφ hφq he]; exact Or.inr ⟨rfl, le_rfl⟩
      · rcases ekey_lt hφq hlt with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2.le⟩
    omega
  rw [← hcardT, ← card_range (∑ α ∈ Icc (Rp.2 / n) (Rq.2 / n), evN (ectxAt F s Rp.1) F ((ectxAt F s Rp.1).esq F α))]
  rw [show (∑ α ∈ Icc (Rp.2 / n) (Rq.2 / n), evN (ectxAt F s Rp.1) F ((ectxAt F s Rp.1).esq F α)) =
    ((Icc (Rp.2 / n) (Rq.2 / n)).sigma (fun α => range (evN (ectxAt F s Rp.1) F ((ectxAt F s Rp.1).esq F α)))).card
    by rw [card_sigma]; simp, card_range]
  refine card_le_card_of_injOn (fun R => (⟨R.2 / n, R.2 % n⟩ : Σ _ : ℕ, ℕ)) (fun R hR => ?_) (fun R hR R' hR' e => ?_)
  · obtain ⟨h1, h2, h3⟩ := hpos R hR
    obtain ⟨hRS, -⟩ := hTmem R hR
    obtain ⟨-, -, hev⟩ := mem_ERs.1 (hsegERs R hRS)
    simp only [coe_sigma, Set.mem_sigma_iff, coe_Icc, Set.mem_Icc, coe_range, Set.mem_Iio]
    refine ⟨⟨Nat.div_le_div_right h2, Nat.div_le_div_right h3⟩, ?_⟩
    have := hev.2.2; rw [h1] at this; exact this
  · obtain ⟨h1, -⟩ := hpos R hR
    obtain ⟨h1', -⟩ := hpos R' hR'
    simp only [Sigma.mk.injEq, heq_eq_eq] at e
    refine Prod.ext (h1.trans h1'.symm) ?_
    rw [← Nat.div_add_mod R.2 n, ← Nat.div_add_mod R'.2 n, e.1, e.2]

/-- **Lemma 5.5 (pairing at the next cutoff)**: for members `R_b ≤ R_p < R_q` of one segment with
`rk R_q + 4n ≤ rk R_p` and `i ∈ K_{R_b}`: `p_i(R_p) ≤ Coef_i(R_p, R_q)`. -/
theorem next_cut (hd : EWOK F s B d) {t c : ℕ} {Rb Rp Rq : ℕ × ℕ} (hb : Rb ∈ ESeg F s B d t c)
    (hp : Rp ∈ ESeg F s B d t c) (hq : Rq ∈ ESeg F s B d t c) (hbp : ekey n F Rb ≤ ekey n F Rp)
    (hpq : ekey n F Rp < ekey n F Rq) (hrk : erk F s B d t c Rq + 4 * n ≤ erk F s B d t c Rp) {i : Fin n}
    (hib : i ∈ d.K Rb) :
    (ectxAt F s Rp.1).p ((ectxAt F s Rp.1).ewsq F (Rp.2 / n)) i ≤ ECoef F s (ectxAt F s t).y Rp Rq i := by
  classical
  obtain ⟨hRsb, -, htb, hsvb, hslb⟩ := egrp_spec (mem_filter.1 hb).1
  obtain ⟨hRsp, -, htp, -, hslp⟩ := egrp_spec (mem_filter.1 hp).1
  obtain ⟨hRsq, -, -, -, hslq⟩ := egrp_spec (mem_filter.1 hq).1
  obtain ⟨⟨-, hφp⟩, hCp, hltp⟩ := mem_ERs.1 hRsp
  obtain ⟨⟨-, hφq⟩, hCq, hltq⟩ := mem_ERs.1 hRsq
  have hc0 := ecoef_nonneg hr hd hp hq hpq.le i
  by_cases hp0 : (ectxAt F s Rp.1).p ((ectxAt F s Rp.1).ewsq F (Rp.2 / n)) i ≤ 0
  · omega
  push Not at hp0
  have hle1 : Rb.1 ≤ Rp.1 := by rcases ekey_mom hr hRsb hRsp hbp with h | h <;> omega
  have hiS : (ectxAt F s Rp.1).inS i :=
    ((hd.rw Rb hRsb).at_call hr hle1 (hsvb.mono htp) (hslp.trans hslb.symm)).1 i hib
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hCp
  rcases ekey_mom hr hRsp hRsq hpq.le with hlt | ⟨hτ, hαle⟩
  · -- the call of `R_p` ended exhausted
    have hN : EIsNext F (etraj F s Rp.1) := hCq.1 Rp.1 hlt
    have hnd := eseg_nodrop hp hq hlt.le Rp.1 le_rfl hlt
    have hex := nodrop_exhausted hr hCp hslp hN hnd i hiS
    have hf := fired_le hr.hU hF hc hcall hiS hp0 hltp.1 le_rfl (Or.inl hex)
    have hm := emom_mono hr hCp hslp le_rfl hCq hltq.1 (Or.inl hlt) i
    unfold ECoef
    simp only [emom, Pi.sub_apply, Pi.add_apply] at hm ⊢
    linarith
  · -- the same call: at least `2n` admissions between the moments
    have hcnt := seg_count hp hq hτ hpq
    have hwin := evN_window hr.hU hF hc hr.ag.1 hcall hαle (by rw [hτ]; exact hltq.1)
    have h2n : Rp.2 / n + 2 * n ≤ Rq.2 / n := by omega
    rw [ecoef_same hτ]
    rw [← hτ]
    exact fired_le hr.hU hF hc hcall hiS hp0 hαle (by rw [hτ]; exact hltq.1) (Or.inr h2n)

/-- The tracked vector paired with column `i` is the call's `p_i`. -/
lemma exi_p {ℓ : Fin n} {σ : ℕ} (φ : ℕ) (hy : (ectxAt F s σ).y = ℓ) (i : Fin n) :
    exi F s ℓ σ φ ⬝ᵥ ((U + Uᵀ) *ᵥ col (etraj F s σ).Mt i) = (ectxAt F s σ).p ((ectxAt F s σ).ewsq F φ) i := by
  have hF : FInv U h₀ (ectxAt F s σ).E (ectxAt F s σ).h (etraj F s σ).Mt := hr.finv σ
  rw [p_eq hr.hU hF, bil_comm (isCartanLike_sym hr.hU)]
  simp only [bil, exi, hy]

lemma ecol_G (σ : ℕ) (k i : Fin n) :
    col (etraj F s σ).Mt k ⬝ᵥ ((U + Uᵀ) *ᵥ col (etraj F s σ).Mt i) = (ectxAt F s σ).G k i := by
  show bil (U + Uᵀ) _ _ = _
  rw [← eG_colAt hr]; rfl

lemma eG_self (σ : ℕ) (i : Fin n) : (ectxAt F s σ).G i i = 2 := by
  show symA (etraj F s σ).E i i = 2
  rw [eG_colAt hr]
  exact ((hr.finv σ).mv.root i).bil_self (isCartanLike_sym hr.hU)

/-- **Lemma 5.6 (propagation, factor 2).** Members `R_a < R_b ≤ R_p < R_q` of one segment with
`rk R_q + 4n ≤ rk R_p`; `i ∈ K_{R_a} ∩ K_{R_b}`, `j ∈ K_{R_b}` adjacent to `i`. Then
`Coef_j(R_b, R_p) ≤ 2 Coef_i(R_a, R_q) − 1`. -/
theorem epropagate (hd : EWOK F s B d) {t c : ℕ} {Ra Rb Rp Rq : ℕ × ℕ}
    (ha : Ra ∈ ESeg F s B d t c) (hb : Rb ∈ ESeg F s B d t c) (hp : Rp ∈ ESeg F s B d t c)
    (hq : Rq ∈ ESeg F s B d t c) (hab : ekey n F Ra < ekey n F Rb) (hbp : ekey n F Rb ≤ ekey n F Rp)
    (hpq : ekey n F Rp < ekey n F Rq) (hrk : erk F s B d t c Rq + 4 * n ≤ erk F s B d t c Rp)
    {i j : Fin n} (hia : i ∈ d.K Ra) (hib : i ∈ d.K Rb) (hj : j ∈ d.K Rb) (hij : i ≠ j)
    (hG : (ectxAt F s Rb.1).G i j ≠ 0) :
    ECoef F s (ectxAt F s t).y Rb Rp j ≤ 2 * ECoef F s (ectxAt F s t).y Ra Rq i - 1 := by
  classical
  have h54 := resid_bound hr hd ha hb hab hia hib
  have h55 := next_cut hr hd hb hp hq hbp hpq hrk hib
  have hc0 := ecoef_nonneg hr hd hp hq hpq.le i
  obtain ⟨hRsb, -, htb, hsvb, hslb⟩ := egrp_spec (mem_filter.1 hb).1
  obtain ⟨hRsp, -, htp, -, hslp⟩ := egrp_spec (mem_filter.1 hp).1
  obtain ⟨⟨-, hφb⟩, hCb, hltb⟩ := mem_ERs.1 hRsb
  obtain ⟨⟨-, hφp⟩, hCp, hltp⟩ := mem_ERs.1 hRsp
  set ℓ := (ectxAt F s t).y with hℓ
  have hyb : (ectxAt F s Rb.1).y = ℓ := hslb
  have hyp : (ectxAt F s Rp.1).y = ℓ := hslp
  have hlexbp := ekey_mom hr hRsb hRsp hbp
  have hbp1 : Rb.1 ≤ Rp.1 := by rcases hlexbp with h | h <;> omega
  have hnd := eseg_nodrop hb hp hbp1
  have hwb := hd.rw Rb hRsb
  have hcoli : ∀ σ, Rb.1 ≤ σ → σ ≤ t → col (etraj F s σ).Mt i = col (etraj F s Rb.1).Mt i :=
    fun σ h1 h2 => (hwb.transfer hr h1 (hsvb.mono h2) i hib).1
  have hcolj : ∀ σ, Rb.1 ≤ σ → σ ≤ t → col (etraj F s σ).Mt j = col (etraj F s Rb.1).Mt j :=
    fun σ h1 h2 => (hwb.transfer hr h1 (hsvb.mono h2) j hj).1
  have hSi : ∀ σ, Rb.1 ≤ σ → σ ≤ t → (ectxAt F s σ).y = ℓ → (ectxAt F s σ).inS i :=
    fun σ h1 h2 hy => (hwb.at_call hr h1 (hsvb.mono h2) (hy.trans hyb.symm)).1 i hib
  have hobt : ∀ σ, ECallAt F s σ → ∀ k l, (ectxAt F s σ).inS k → (ectxAt F s σ).inS l → k ≠ l →
      (ectxAt F s σ).G k l ≤ 0 := fun σ hC k l hk hl hkl => by
    obtain ⟨x, hc, hF, -⟩ := ecallAt_data hr hC
    exact (ctxOK_of_frame hr.hU hF hc).obt k l hk hl hkl
  set z := (U + Uᵀ) *ᵥ col (etraj F s Rb.1).Mt i with hzdef
  have hdotG : ∀ σ, Rb.1 ≤ σ → σ ≤ t → ∀ k, col (etraj F s σ).Mt k ⬝ᵥ z = (ectxAt F s σ).G k i :=
    fun σ h1 h2 k => by rw [hzdef, ← hcoli σ h1 h2, ecol_G hr]
  have hGji : ∀ σ, Rb.1 ≤ σ → σ ≤ t → (ectxAt F s σ).G j i ≤ -1 := by
    intro σ h1 h2
    have e : (ectxAt F s σ).G j i = (ectxAt F s Rb.1).G j i := by
      show symA (etraj F s σ).E j i = symA (etraj F s Rb.1).E j i
      rw [eG_colAt hr, eG_colAt hr, hcolj σ h1 h2, hcoli σ h1 h2]
    have hsym : (ectxAt F s Rb.1).G j i = (ectxAt F s Rb.1).G i j := by
      show symA _ j i = symA _ i j
      simp only [symA, Matrix.add_apply, Matrix.transpose_apply, add_comm]
    have hle := hobt Rb.1 hCb j i (hwb.inS j hj) (hSi Rb.1 le_rfl htb hyb) (Ne.symm hij)
    rw [e]; rw [hsym] at hle ⊢; omega
  -- the window from `R_b` to `R_p`
  have hw2 := ewindow_le hr hCb hyb hltb.1 hCp hyp hltp.1 hlexbp hnd z
    (fun k => (if k = i then 2 else 0) - (if k = j then 1 else 0)) (fun σ h1 h2 hCσ hyσ k hk => by
      dsimp only
      rw [hdotG σ h1 (le_trans h2 htp)]
      by_cases hki : k = i
      · subst hki; rw [if_pos rfl, if_neg hij, eG_self hr]; norm_num
      · by_cases hkj : k = j
        · subst hkj; rw [if_neg hki, if_pos rfl]; have := hGji σ h1 (le_trans h2 htp); omega
        · rw [if_neg hki, if_neg hkj]
          have := hobt σ hCσ k i hk (hSi σ h1 (le_trans h2 htp) hyσ) hki; omega)
  simp only [sub_mul, ite_mul, zero_mul, one_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true] at hw2
  have hpb : exi F s ℓ Rb.1 (Rb.2 / n) ⬝ᵥ z = (ectxAt F s Rb.1).p ((ectxAt F s Rb.1).ewsq F (Rb.2 / n)) i :=
    exi_p hr _ hyb i
  have hpp : exi F s ℓ Rp.1 (Rp.2 / n) ⬝ᵥ z = (ectxAt F s Rp.1).p ((ectxAt F s Rp.1).ewsq F (Rp.2 / n)) i := by
    rw [hzdef, ← hcoli Rp.1 hbp1 htp]; exact exi_p hr _ hyp i
  unfold ECoef at h54 h55 hc0 ⊢
  simp only [Pi.sub_apply] at hw2 h54 h55 hc0 ⊢
  linarith

end Cert

section Rank

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ} {d : WData n}

/-- `i` **qualifies** at `R` at depth `dd`: `i ∈ K_R` and `Coef_i(R, R') < 2^dd M` for every member `R' ≥ R` of the
segment with rank `≥ 4n·dd`. -/
def EQual (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (M : ℝ) (i : Fin n) (dd : ℕ) (R : ℕ × ℕ) :
    Prop :=
  i ∈ d.K R ∧ ∀ R' ∈ ESeg F s B d t c, ekey n F R ≤ ekey n F R' → dd * (4 * n) ≤ erk F s B d t c R' →
    (ECoef F s (ectxAt F s t).y R R' i : ℝ) < 2 ^ dd * M

/-- `R` is **marked**: the efirst member of its segment at which some (label, depth `< 10`) qualifies. -/
def EMarked (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t c : ℕ) (M : ℝ) (R : ℕ × ℕ) : Prop :=
  ∃ i, ∃ dd < 10, EQual F s B d t c M i dd R ∧
    ∀ R'' ∈ ESeg F s B d t c, ekey n F R'' < ekey n F R → ¬ EQual F s B d t c M i dd R''

open Classical in
/-- The number of `ℓ`-drops in `[s_t, t)`. -/
noncomputable def EDd (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℕ :=
  ((Ico (efirst F s B d t).1 t).filter (ELDrop F s (ectxAt F s t).y)).card

lemma eseg_phase {t c : ℕ} {R : ℕ × ℕ} (h : R ∈ ESeg F s B d t c) : R.2 < (F.adm * n) :=
  (mem_ERs.1 (egrp_spec (mem_filter.1 h).1).1).1.2

lemma erk_lt {t c : ℕ} {R R' : ℕ × ℕ} (hR' : R' ∈ ESeg F s B d t c) (h : ekey n F R < ekey n F R') :
    erk F s B d t c R' < erk F s B d t c R := by
  classical
  unfold erk
  apply card_lt_card
  have hsub : (ESeg F s B d t c).filter (fun R'' => ekey n F R' < ekey n F R'') ⊆
      (ESeg F s B d t c).filter (fun R'' => ekey n F R < ekey n F R'') := fun x hx => by
    simp only [mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans h hx.2⟩
  refine (ssubset_iff_of_subset hsub).2 ⟨R', mem_filter.2 ⟨hR', h⟩, fun hx => ?_⟩
  simp only [mem_filter] at hx; exact lt_irrefl _ hx.2

lemma erk_inj {t c : ℕ} {R R' : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c) (hR' : R' ∈ ESeg F s B d t c)
    (h : erk F s B d t c R = erk F s B d t c R') : R = R' := by
  rcases lt_trichotomy (ekey n F R) (ekey n F R') with hk | hk | hk
  · have := erk_lt hR' hk; omega
  · exact ekey_inj (eseg_phase hR) (eseg_phase hR') hk
  · have := erk_lt hR hk; omega

/-- The next member of the segment has rank one less. -/
lemma enext_mem {t c : ℕ} {R : ℕ × ℕ} (h0 : 0 < erk F s B d t c R) :
    ∃ R' ∈ ESeg F s B d t c, ekey n F R < ekey n F R' ∧ erk F s B d t c R' + 1 = erk F s B d t c R := by
  classical
  have hne : ((ESeg F s B d t c).filter (fun R' => ekey n F R < ekey n F R')).Nonempty := card_pos.1 h0
  obtain ⟨R', hR'X, hmin⟩ := ((ESeg F s B d t c).filter (fun R' => ekey n F R < ekey n F R')).exists_min_image
    (ekey n F) hne
  have hR'X' := mem_filter.1 hR'X
  refine ⟨R', hR'X'.1, hR'X'.2, ?_⟩
  have e : (ESeg F s B d t c).filter (fun R'' => ekey n F R' < ekey n F R'') =
      ((ESeg F s B d t c).filter (fun R' => ekey n F R < ekey n F R')).erase R' := by
    ext R''
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => by rw [e] at h2; exact lt_irrefl _ h2, h1, lt_trans hR'X'.2 h2⟩
    · rintro ⟨hne', h1, h2⟩
      refine ⟨h1, lt_of_le_of_ne (hmin R'' (mem_filter.2 ⟨h1, h2⟩)) fun e => hne' ?_⟩
      exact (ekey_inj (eseg_phase hR'X'.1) (eseg_phase h1) e).symm
  unfold erk
  rw [e, card_erase_of_mem hR'X]
  have : 0 < ((ESeg F s B d t c).filter (fun R' => ekey n F R < ekey n F R')).card := card_pos.2 hne
  omega

lemma elow_rank_card (t c : ℕ) :
    ((ESeg F s B d t c).filter (fun R => erk F s B d t c R < 9 * (4 * n))).card ≤ 9 * (4 * n) := by
  classical
  calc _ ≤ (range (9 * (4 * n))).card := card_le_card_of_injOn (erk F s B d t c)
        (by intro R hR; simp only [coe_filter, Set.mem_setOf_eq] at hR; simp [hR.2])
        (by intro R hR R' hR' e
            simp only [coe_filter, Set.mem_setOf_eq] at hR hR'
            exact erk_inj hR.1 hR'.1 e)
    _ = 9 * (4 * n) := card_range _

/-- Iterating `enext_mem`: for `m ≤ rk R` some member `R' ≥ R` has rank `rk R − m`. -/
lemma enext_memk {t c : ℕ} {R : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c) : ∀ m ≤ erk F s B d t c R,
    ∃ R' ∈ ESeg F s B d t c, ekey n F R ≤ ekey n F R' ∧ erk F s B d t c R' + m = erk F s B d t c R
  | 0, _ => ⟨R, hR, le_rfl, rfl⟩
  | m + 1, hm => by
    obtain ⟨R', hR', hk, he⟩ := enext_memk hR m (by omega)
    obtain ⟨R'', hR'', hk', he'⟩ := enext_mem (F := F) (s := s) (B := B) (d := d) (t := t) (c := c) (R := R')
      (by omega)
    exact ⟨R'', hR'', le_trans hk hk'.le, by omega⟩

variable (hr : ERunOK U h₀ P F s)
include hr

/-- Propagation in terms of qualification (rank spacing `4n`). -/
theorem equal_prop (hd : EWOK F s B d) {t c : ℕ} {M : ℝ} {Ra Rb : ℕ × ℕ} {i j : Fin n} {dd : ℕ}
    (ha : Ra ∈ ESeg F s B d t c) (hb : Rb ∈ ESeg F s B d t c) (hab : ekey n F Ra < ekey n F Rb)
    (hq : EQual F s B d t c M i dd Ra) (hrk : (dd + 1) * (4 * n) ≤ erk F s B d t c Rb) (hib : i ∈ d.K Rb)
    (hj : j ∈ d.K Rb) (hij : i ≠ j) (hG : (ectxAt F s Rb.1).G i j ≠ 0) : EQual F s B d t c M j (dd + 1) Rb := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have e : (dd + 1) * (4 * n) = dd * (4 * n) + 4 * n := by ring
  refine ⟨hj, fun Rp hp hbp hrp => ?_⟩
  obtain ⟨Rq, hRq, hpq, hrq⟩ := enext_memk (F := F) hp (4 * n) (by omega)
  have hpq' : ekey n F Rp < ekey n F Rq := lt_of_le_of_ne hpq fun he => by
    have := ekey_inj (eseg_phase hp) (eseg_phase hRq) he
    rw [← this] at hrq; omega
  have hqa := hq.2 Rq hRq (le_trans hab.le (le_trans hbp hpq)) (by omega)
  have hpr := epropagate hr hd ha hb hp hRq hab hbp hpq' (by omega) hq.1 hib hj hij hG
  have hpr' : (ECoef F s (ectxAt F s t).y Rb Rp j : ℝ) ≤ 2 * (ECoef F s (ectxAt F s t).y Ra Rq i : ℝ) - 1 := by
    exact_mod_cast hpr
  rw [pow_succ]
  linarith

/-- Depth `0`: the anchor qualifies (Lemma 5.3). -/
theorem equal0 (hd : EWOK F s B d) {t c : ℕ} {M : ℝ} {R : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c)
    (hM : ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) ≤ M * (etraj F s R.1).h (eanchor F s d R)) :
    EQual F s B d t c M (eanchor F s d R) 0 R := by
  refine ⟨eanchor_mem (hd.mem R (egrp_spec (mem_filter.1 hR).1).1), fun R' hR' hk _ => ?_⟩
  rw [pow_zero, one_mul]
  exact edepth0 hr hd hR hR' hk hM

/-- **Lemma 6.7 (bounded charges)**: an unmarked member of rank `≥ 9` has `T_k < 2^9 M` on its whole witness. -/
theorem eregular_bound (hd : EWOK F s B d) {t c : ℕ} {M : ℝ} {R : ℕ × ℕ} (hR : R ∈ ESeg F s B d t c)
    (hM : ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) ≤ M * (etraj F s R.1).h (eanchor F s d R))
    (h9 : 9 * (4 * n) ≤ erk F s B d t c R) (hnm : ¬ EMarked F s B d t c M R) :
    ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M := by
  classical
  have hRs := (egrp_spec (mem_filter.1 hR).1).1
  have hM0 : 0 < M := by
    have h1 : (0 : ℝ) < (etraj F s (efirst F s B d t).1).h (ectxAt F s t).y := by
      exact_mod_cast (hr.finv _).pos _
    have h2 : (0 : ℝ) < (etraj F s R.1).h (eanchor F s d R) := by exact_mod_cast (hr.finv _).pos _
    by_contra hneg
    push Not at hneg
    have : M * (etraj F s R.1).h (eanchor F s d R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg h2.le
    linarith
  have hearly : ∀ i dd, dd < 10 → EQual F s B d t c M i dd R →
      ∃ R'' ∈ ESeg F s B d t c, ekey n F R'' < ekey n F R ∧ EQual F s B d t c M i dd R'' := by
    intro i dd hdd hq
    by_contra hcon
    push Not at hcon
    exact hnm ⟨i, dd, hdd, hq, fun R'' h1 h2 => hcon R'' h1 h2⟩
  let Q : ℕ → Finset (Fin n) := fun dd => (d.K R).filter (fun k => ∃ d' ≤ dd, EQual F s B d t c M k d' R)
  have hmemQ : ∀ dd k, k ∈ Q dd ↔ k ∈ d.K R ∧ ∃ d' ≤ dd, EQual F s B d t c M k d' R := fun dd k => by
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
      have hα := equal0 hr hd hR hM
      exact card_pos.2 ⟨eanchor F s d R, (hmemQ 0 _).2 ⟨hα.1, 0, le_rfl, hα⟩⟩
    | succ dd ih =>
      intro hdd
      by_cases hfull : Q dd = d.K R
      · left; exact Subset.antisymm (hQsub _) (hfull ▸ hQmono dd)
      · right
        have hc : dd + 1 ≤ (Q dd).card := (ih (by omega)).resolve_left hfull
        have hne : (Q dd).Nonempty := card_pos.1 (by omega)
        have hnc : ¬ (∀ a ∈ Q dd, ∀ b ∈ d.K R, (ectxAt F s R.1).G a b ≠ 0 → b ∈ Q dd) :=
          fun hcl => hfull (hd.conn R hRs (Q dd) (hQsub dd) hne hcl)
        push Not at hnc
        obtain ⟨a, ha, b, hb, hab, hbn⟩ := hnc
        obtain ⟨-, d', hd', hqa⟩ := (hmemQ dd a).1 ha
        have hne' : a ≠ b := fun e => hbn (e ▸ ha)
        obtain ⟨Ra, hRa, hkey, hqRa⟩ := hearly a d' (by omega) hqa
        have hqb := equal_prop hr hd hRa hR hkey hqRa (le_trans (Nat.mul_le_mul_right _ (by omega)) h9)
          (hQsub dd ha) hb hne' hab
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
  obtain ⟨R'', hR'', hkey'', hq''⟩ := hearly k d' (by omega) hq
  have h1 := hq''.2 R hR hkey''.le (le_trans (Nat.mul_le_mul_right _ hd') h9)
  have hT := etot_le_coef hr hd hR'' hR hkey'' hq''.1 (hQsub 9 hk)
  have hT' : (eTot F s R k : ℝ) ≤ (ECoef F s (ectxAt F s t).y R'' R k : ℝ) := by exact_mod_cast hT
  have h2 : (2 : ℝ) ^ d' * M ≤ 2 ^ 9 * M :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd') hM0.le
  linarith

open Classical in
/-- At most `10 (n − 1)` marked members per segment. -/
theorem emarked_card (hd : EWOK F s B d) (t c : ℕ) (M : ℝ) :
    ((ESeg F s B d t c).filter (EMarked F s B d t c M)).card ≤ 10 * (n - 1) := by
  classical
  let First : Fin n × ℕ → Finset (ℕ × ℕ) := fun p => (ESeg F s B d t c).filter (fun R =>
    EQual F s B d t c M p.1 p.2 R ∧ ∀ R'' ∈ ESeg F s B d t c, ekey n F R'' < ekey n F R → ¬ EQual F s B d t c M p.1 p.2 R'')
  have hsub : (ESeg F s B d t c).filter (EMarked F s B d t c M) ⊆
      ((univ.erase (ectxAt F s t).y) ×ˢ range 10).biUnion First := by
    intro R hR
    obtain ⟨hRS, i, dd, hdd, hq, hmin⟩ := mem_filter.1 hR
    obtain ⟨hRs, -, -, -, hy⟩ := egrp_spec (mem_filter.1 hRS).1
    have hin := (hd.rw R hRs).inS i hq.1
    have hpos := (hr.finv R.1).pos i
    have hiℓ : i ≠ (ectxAt F s t).y := fun e => by
      unfold Ctx.inS Ctx.H at hin
      have hy' : (ectxAt F s R.1).y = i := hy.trans e.symm
      rw [hy'] at hin
      have : (ectxAt F s R.1).h i = (etraj F s R.1).h i := rfl
      omega
    rw [mem_biUnion]
    exact ⟨(i, dd), mem_product.2 ⟨mem_erase.2 ⟨hiℓ, mem_univ _⟩, mem_range.2 hdd⟩,
      mem_filter.2 ⟨hRS, hq, hmin⟩⟩
  have hone : ∀ p, (First p).card ≤ 1 := fun p => by
    rw [card_le_one]
    intro R1 h1 R2 h2
    obtain ⟨h1S, hq1, hm1⟩ := mem_filter.1 h1
    obtain ⟨h2S, hq2, hm2⟩ := mem_filter.1 h2
    rcases lt_trichotomy (ekey n F R1) (ekey n F R2) with hk | hk | hk
    · exact absurd hq1 (hm2 R1 h1S hk)
    · exact ekey_inj (eseg_phase h1S) (eseg_phase h2S) hk
    · exact absurd hq2 (hm1 R2 h2S hk)
  calc _ ≤ (((univ.erase (ectxAt F s t).y) ×ˢ range 10).biUnion First).card := card_le_card hsub
    _ ≤ ∑ p ∈ (univ.erase (ectxAt F s t).y) ×ˢ range 10, (First p).card := card_biUnion_le
    _ ≤ ∑ p ∈ (univ.erase (ectxAt F s t).y) ×ˢ range 10, 1 := sum_le_sum fun p _ => hone p
    _ = 10 * (n - 1) := by
        rw [sum_const, card_product, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
          card_range, smul_eq_mul, mul_one, mul_comm]

/-- **Lemma 6.8 per group**: all but `(EDd t + 1)(10(n−1) + 9)` members of the group of `t` have `T < 2^9 M` on their
whole witness (given the eanchor ratio `h_ℓ(s_t) ≤ M h_α` for all members). -/
theorem egrp_card (hd : EWOK F s B d) (t : ℕ) (M : ℝ)
    (hM : ∀ R ∈ EGrp F s B d t,
      ((etraj F s (efirst F s B d t).1).h (ectxAt F s t).y : ℝ) ≤ M * (etraj F s R.1).h (eanchor F s d R)) :
    (EGrp F s B d t).card ≤ (EDd F s B d t + 1) * (10 * (n - 1) + 9 * (4 * n)) +
      ((EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M)).card := by
  classical
  let Exc : ℕ → Finset (ℕ × ℕ) := fun c =>
    (ESeg F s B d t c).filter (fun R => erk F s B d t c R < 9 * (4 * n) ∨ EMarked F s B d t c M R)
  have hsplit : EGrp F s B d t ⊆ (EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M) ∪
      (range (EDd F s B d t + 1)).biUnion Exc := by
    intro R hR
    by_cases hg : ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M
    · exact mem_union_left _ (mem_filter.2 ⟨hR, hg⟩)
    · apply mem_union_right
      rw [mem_biUnion]
      have hRseg : R ∈ ESeg F s B d t (ekap F s B d t R) := mem_filter.2 ⟨hR, rfl⟩
      refine ⟨ekap F s B d t R, mem_range.2 ?_, mem_filter.2 ⟨hRseg, ?_⟩⟩
      · have hle : R.1 ≤ t := (egrp_spec hR).2.2.1
        unfold ekap EDd
        have := card_le_card (filter_subset_filter (ELDrop F s (ectxAt F s t).y)
          (Ico_subset_Ico_right (a := (efirst F s B d t).1) hle))
        omega
      · by_contra hcon
        push Not at hcon
        exact hg (eregular_bound hr hd hRseg (hM R hR) hcon.1 hcon.2)
  have hexc : ∀ c, (Exc c).card ≤ 10 * (n - 1) + 9 * (4 * n) := fun c => by
    simp only [Exc, filter_or]
    have h1 := card_union_le ((ESeg F s B d t c).filter (fun R => erk F s B d t c R < 9 * (4 * n)))
      ((ESeg F s B d t c).filter (EMarked F s B d t c M))
    have h2 := elow_rank_card (s := s) (B := B) (d := d) (F := F) t c
    have h3 := emarked_card hr hd t c M
    omega
  calc (EGrp F s B d t).card ≤ _ := card_le_card hsplit
    _ ≤ _ := card_union_le _ _
    _ ≤ ((EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M)).card +
          ∑ c ∈ range (EDd F s B d t + 1), (Exc c).card := by
        have := card_biUnion_le (s := range (EDd F s B d t + 1)) (t := Exc)
        omega
    _ ≤ ((EGrp F s B d t).filter (fun R => ∀ k ∈ d.K R, (eTot F s R k : ℝ) < 2 ^ 9 * M)).card +
          ∑ c ∈ range (EDd F s B d t + 1), (10 * (n - 1) + 9 * (4 * n)) := by
        have := sum_le_sum (s := range (EDd F s B d t + 1)) fun c _ => hexc c
        omega
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

end Rank

end QuiverMutation.SimpleDesc.Evict
