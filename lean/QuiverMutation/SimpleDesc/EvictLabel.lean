import QuiverMutation.SimpleDesc.EvictPay

/-!
# LEVICT: events, charges and the payment through residences (`LEVICT-PROOF.md` Lemmas 3.2, 5.1, 5.2)

For an event `R = (τ, α * n + e)` of the run: the selection state `est` (time `α` of the call at `τ`), the entrant
`ex`, the residents before the event `eA` and its eviction set `eK` (the minimal non-PSD set `witnessSet`, which
carries a `231`-witness: `ev_wit`). The **charge** of a label `j` is its residence total `eTot R j`, the amount is
`eamt R j = h(Y) · R_j`.

* `event_deficit` (Lemma 5.1): `V(Y_R) ≤ 9240 · eamt R j` for an old member `j` with maximal residence total;
* `old_twice`: a label old at two events of one call is evicted in between (so the residences are disjoint);
* `event_payment` (Lemma 5.2): later events of calls on `ℓ` with the same charge label, before the failure of the
  witness of `R₀`, have total amount `< 9240 · eamt R₀ j`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge UGFinite

variable {n : ℕ}

section Defs

variable [NeZero n]

/-- The selection state of event `R`. -/
def est (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : St n := (ectxAt F s R.1).esq F (R.2 / n)

/-- The entrant of event `R`. -/
def ex (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Fin n := entOf (ectxAt F s R.1) (est F s R)

/-- The residents before event `R`. -/
def eA (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Finset (Fin n) :=
  pA (ectxAt F s R.1) F (ex F s R) (est F s R).A (R.2 % n)

/-- The eviction set of event `R` (the entrant and the evicted residents). -/
def eK (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Finset (Fin n) :=
  witnessSet (ectxAt F s R.1) F (ex F s R) (eA F s R)

/-- The residence total of `a` at event `R`. -/
def eTot (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) (a : Fin n) : ℤ := (est F s R).R a

/-- The amount of event `R` for the charge label `j`: `h(Y_R) · R_j`. -/
def eamt (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) (j : Fin n) : ℤ :=
  (ectxAt F s R.1).ht (est F s R).W * (est F s R).R j

end Defs

section Facts

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}
variable (hr : ERunOK U h₀ P F s)
include hr

/-- **An event**: the selection step is not exhausted, the entrant is a positive outsider in `S`, the pruning ends
and the event is one of its iterations; the call invariant holds at the selection state. -/
lemma ev_prune {R : ℕ × ℕ} (hR : R ∈ ERs F s B) :
    ¬ (∀ j, (ectxAt F s R.1).inS j → (ectxAt F s R.1).p (est F s R).W j ≤ 0) ∧
    (ectxAt F s R.1).inS (ex F s R) ∧ 0 < (ectxAt F s R.1).p (est F s R).W (ex F s R) ∧
    ex F s R ∉ (est F s R).A ∧ CI U (etraj F s R.1).Mt (ectxAt F s R.1) (est F s R) ∧
    ∃ A' b evs, prune (ectxAt F s R.1) F (ex F s R) F.prune (est F s R).A = .ok A' b evs ∧
      R.2 % n < evs.length ∧ A' = pA (ectxAt F s R.1) F (ex F s R) (est F s R).A evs.length := by
  obtain ⟨-, hC, hα, -, he⟩ := mem_ERs.1 hR
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  have hI : CI U (etraj F s R.1).Mt (ectxAt F s R.1) (est F s R) := ci_esq hr.hU hF hc hcall _ hα
  set c := ectxAt F s R.1
  have he' : R.2 % n < evN c F (est F s R) := he
  have hex : ¬ ∀ j, c.inS j → c.p (est F s R).W j ≤ 0 := by
    intro h; unfold evN at he'; rw [if_pos h] at he'; omega
  obtain ⟨hxS, hpx⟩ : c.inS (ex F s R) ∧ 0 < c.p (est F s R).W (ex F s R) :=
    entrant_spec c _ _ _ _ hex
  have hxA : ex F s R ∉ (est F s R).A := fun h => by have := hI.sorted _ h; omega
  unfold evN at he'
  rw [if_neg hex] at he'
  rcases hp : prune c F (entOf c (est F s R)) F.prune (est F s R).A with ⟨A', b, evs⟩ | _ <;> rw [hp] at he'
  · obtain ⟨h1, -, -⟩ := prune_trace hcO hr.ag.1 hxS F.prune _ hI.bi.inS hI.psd A' b evs hp
    exact ⟨hex, hxS, hpx, hxA, hI, A', b, evs, hp, he', h1⟩
  · simp at he'

/-- The residents before an event: PSD subset of the selection residents in `S`, not PSD with the entrant. -/
lemma ev_resid {R : ℕ × ℕ} (hR : R ∈ ERs F s B) :
    (∀ l ∈ eA F s R, (ectxAt F s R.1).inS l) ∧ UGStrategy.PSDon (ectxAt F s R.1).G (eA F s R) ∧
      ¬ UGStrategy.PSDon (ectxAt F s R.1).G (insert (ex F s R) (eA F s R)) ∧ eA F s R ⊆ (est F s R).A := by
  obtain ⟨-, hC, -⟩ := mem_ERs.1 hR
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  obtain ⟨-, hxS, -, -, hI, A', b, evs, hp, he, -⟩ := ev_prune hr hR
  obtain ⟨-, -, h3⟩ := prune_trace hcO hr.ag.1 hxS F.prune _ hI.bi.inS hI.psd A' b evs hp
  exact h3 _ he

/-- **The eviction set** (`witnessSet_spec`, Lemma 3.2(d)). -/
lemma ev_K {R : ℕ × ℕ} (hR : R ∈ ERs F s B) :
    ex F s R ∈ eK F s R ∧ eK F s R ⊆ insert (ex F s R) (eA F s R) ∧
      ¬ UGStrategy.PSDon (ectxAt F s R.1).G (eK F s R) ∧
      (∀ T, T ⊆ eK F s R → T ≠ eK F s R → UGStrategy.PSDon (ectxAt F s R.1).G T) ∧
      Phase.comp (ectxAt F s R.1).G (eK F s R) (ex F s R) = eK F s R ∧ (eK F s R).card ≤ 10 ∧
      ((eK F s R).erase (ex F s R)).Nonempty ∧ (eK F s R).erase (ex F s R) ⊆ eA F s R := by
  obtain ⟨-, hC, -⟩ := mem_ERs.1 hR
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  obtain ⟨-, hxS, -⟩ := ev_prune hr hR
  obtain ⟨h1, h2, h3, -⟩ := ev_resid hr hR
  exact witnessSet_spec hcO hr.ag.1 hxS h1 h2 h3

lemma ev_KS {R : ℕ × ℕ} (hR : R ∈ ERs F s B) : ∀ a ∈ eK F s R, (ectxAt F s R.1).inS a := by
  obtain ⟨-, hxS, -⟩ := ev_prune hr hR
  obtain ⟨h1, -⟩ := ev_resid hr hR
  obtain ⟨-, hsub, -⟩ := ev_K hr hR
  intro a ha
  rcases mem_insert.1 (hsub ha) with h | h
  · rw [h]; exact hxS
  · exact h1 a h

/-- **The witness of an event** (pattern lemma + minimality): a `231`-witness of `S` on all of `eK`. -/
lemma ev_wit {R : ℕ × ℕ} (hR : R ∈ ERs F s B) : ∃ v, Witness (SG (ectxAt F s R.1)) (eK F s R) v 231 := by
  obtain ⟨-, hC, -⟩ := mem_ERs.1 hR
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  obtain ⟨-, -, hnp, hmin, -⟩ := ev_K hr hR
  have hKS := ev_KS hr hR
  set c := ectxAt F s R.1
  set K := eK F s R
  have hG : GCM (gcmOn c.G K) := gcm_gcmOn c.gsym (fun l _ => hcO.diag l) (hcO.obtA hKS)
  have hn : ¬ UGStrategy.PSDon (gcmOn c.G K) K := fun h => hnp fun w hw => by
    have := h w hw; rwa [Q_gcmOn c.G K hw] at this
  obtain ⟨K', hK'K, hne, -, v, hv⟩ := UGPattern.pattern_lemma hG K hn
  have hK' : K' = K := by
    by_contra hne'
    exact not_psd_of_witness (G := c.G) hne (witness_congr hv fun a ha b hb => by
      simp [gcmOn, hK'K ha, hK'K hb]) (hmin K' hK'K hne')
  subst hK'
  refine ⟨v, witness_congr hv fun a ha b hb => ?_⟩
  simp [SG, gcmOn, ha, hb, hKS a ha, hKS b hb]

/-- **Lemma 5.1**: for an old member `j` with maximal residence total, `V(Y_R) ≤ 9240 · eamt R j`. -/
theorem event_deficit {R : ℕ × ℕ} (hR : R ∈ ERs F s B) {v : Vec n}
    (hW : Witness (SG (ectxAt F s R.1)) (eK F s R) v 231) {j : Fin n} (hj : j ∈ (eK F s R).erase (ex F s R))
    (hmax : ∀ a ∈ eK F s R, eTot F s R a ≤ eTot F s R j) :
    Vt (ectxAt F s R.1) (eK F s R) v (est F s R).W ≤ 9240 * eamt F s R j := by
  obtain ⟨-, -, hpx, hxA, hI, -⟩ := ev_prune hr hR
  obtain ⟨hxK, -, -, -, -, h10, -, hold⟩ := ev_K hr hR
  obtain ⟨-, -, -, hAst⟩ := ev_resid hr hR
  set c := ectxAt F s R.1
  set K := eK F s R
  set st := est F s R
  set x := ex F s R
  have hres : ∀ a ∈ K.erase x, 1 ≤ st.R a ∧ 1 ≤ c.p st.W a + 2 * st.R a := fun a ha =>
    hI.res a (hAst (hold ha))
  have hRj : 1 ≤ st.R j := (hres j hj).1
  -- the score is `> −4158 R_j`
  have hterm : ∀ a ∈ K.erase x, -462 * st.R j ≤ v a * c.p st.W a := fun a ha => by
    obtain ⟨r1, r2⟩ := hres a ha
    have hv1 := hW.pos a (mem_of_mem_erase ha)
    have hv2 := hW.le a (mem_of_mem_erase ha)
    have hm := hmax a (mem_of_mem_erase ha)
    unfold eTot at hm
    by_cases hp : 0 ≤ c.p st.W a
    · nlinarith
    · nlinarith
  have hsc : score c K v st.W = v x * c.p st.W x + ∑ a ∈ K.erase x, v a * c.p st.W a := by
    unfold score; rw [← add_sum_erase _ _ hxK]
  have hcard : (K.erase x).card ≤ 9 := by rw [card_erase_of_mem hxK]; omega
  have hsum : -(9 * (462 * st.R j)) ≤ ∑ a ∈ K.erase x, v a * c.p st.W a := by
    have := sum_le_sum hterm
    rw [sum_const, nsmul_eq_mul] at this
    have h2 : ((K.erase x).card : ℤ) * (-462 * st.R j) ≥ 9 * (-462 * st.R j) := by
      have : ((K.erase x).card : ℤ) ≤ 9 := by exact_mod_cast hcard
      nlinarith
    linarith
  have hvx : 1 ≤ v x := hW.pos x hxK
  have hxp : 0 < v x * c.p st.W x := mul_pos (by omega) hpx
  have hbig := hI.bi.big
  have hH : 0 < c.H := by
    obtain ⟨-, hC, -⟩ := mem_ERs.1 hR
    obtain ⟨x', hc, hF, -⟩ := ecallAt_data hr hC
    exact (ctxOK_of_frame hr.hU hF hc).Hpos
  have hht : 0 ≤ c.ht st.W := by omega
  unfold Vt eamt
  have : 4620 - score c K v st.W ≤ 9240 * st.R j := by rw [hsc]; nlinarith
  calc c.ht st.W * (4620 - score c K v st.W) ≤ c.ht st.W * (9240 * st.R j) :=
        mul_le_mul_of_nonneg_left this hht
    _ = 9240 * (c.ht st.W * st.R j) := by ring

/-- **A label old at two events of one call** is evicted at the first: the first is at an earlier selection time
and the label is not resident at the next selection time. -/
lemma old_twice {R R' : ℕ × ℕ} (hR : R ∈ ERs F s B) (hR' : R' ∈ ERs F s B) (hτ : R.1 = R'.1) (hk : R.2 < R'.2)
    {a : Fin n} (ha : a ∈ (eK F s R).erase (ex F s R)) (ha' : a ∈ (eK F s R').erase (ex F s R')) :
    R.2 / n < R'.2 / n ∧ a ∉ ((ectxAt F s R.1).esq F (R.2 / n + 1)).A := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨-, hC, hα, -⟩ := mem_ERs.1 hR
  obtain ⟨-, -, hα', -⟩ := mem_ERs.1 hR'
  obtain ⟨-, -, -, -, -, A', b, evs, hp, he, hA'⟩ := ev_prune hr hR
  have haK : a ∈ eK F s R := mem_of_mem_erase ha
  have hax : a ≠ ex F s R := ne_of_mem_erase ha
  -- `a` is not among the residents after the event `R`
  have hout : a ∉ pA (ectxAt F s R.1) F (ex F s R) (est F s R).A (R.2 % n + 1) := fun h => by
    have : a ∈ eA F s R \ eK F s R := h
    exact (mem_sdiff.1 this).2 haK
  have hle : R.2 / n ≤ R'.2 / n := Nat.div_le_div_right hk.le
  have hlt : R.2 / n < R'.2 / n := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmod : R.2 % n < R'.2 % n := by
      have h1 := Nat.div_add_mod R.2 n
      have h2 := Nat.div_add_mod R'.2 n
      rw [heq] at h1; omega
    have hst : est F s R' = est F s R := by unfold est; rw [← hτ, heq]
    have hxx : ex F s R' = ex F s R := by unfold ex; rw [hst, ← hτ]
    obtain ⟨-, -, -, -, -, -, -, hold'⟩ := ev_K hr hR'
    have h1 : a ∈ eA F s R' := hold' ha'
    have h2 : eA F s R' ⊆ pA (ectxAt F s R.1) F (ex F s R) (est F s R).A (R.2 % n + 1) := by
      unfold eA; rw [hst, hxx, ← hτ]; exact pA_anti (by omega)
    exact hout (h2 h1)
  refine ⟨hlt, fun hmem => ?_⟩
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hlt' : R.2 / n < (ectxAt F s R.1).nadm F := lt_of_lt_of_le hlt (by rw [hτ]; exact hα')
  obtain ⟨-, -, -, -, ⟨A'', b', evs', hp', -, -, hA, -⟩, -⟩ := step_at hr.hU hF hc hcall hlt'
  have hpe : prune (ectxAt F s R.1) F (ex F s R) F.prune (est F s R).A =
      prune (ectxAt F s R.1) F (entOf (ectxAt F s R.1) ((ectxAt F s R.1).esq F (R.2 / n))) F.prune
        ((ectxAt F s R.1).esq F (R.2 / n)).A := rfl
  rw [hpe, hp'] at hp
  simp only [PR.ok.injEq] at hp
  obtain ⟨rfl, -, rfl⟩ := hp
  rw [hA] at hmem
  rcases mem_insert.1 hmem with h | h
  · exact hax h
  · rw [hA'] at h
    exact hout (pA_anti (by omega) h)

end Facts

section PaySec

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

open Classical in
/-- The last selection time `≤ α_R` (in the call of `R`) at which `j` is not resident: the residence of `j`
current at `R` began there. -/
noncomputable def gam (F : EvFuel) (s : OSt n) (j : Fin n) (R : ℕ × ℕ) : ℕ :=
  Nat.findGreatest (fun γ => j ∉ ((ectxAt F s R.1).esq F γ).A) (R.2 / n)

lemma gam_le (j : Fin n) (R : ℕ × ℕ) : gam F s j R ≤ R.2 / n := Nat.findGreatest_le _

lemma gam_out (j : Fin n) (R : ℕ × ℕ) : j ∉ ((ectxAt F s R.1).esq F (gam F s j R)).A := by
  classical
  exact Nat.findGreatest_spec (P := fun γ => j ∉ ((ectxAt F s R.1).esq F γ).A) (Nat.zero_le _)
    (by simp [esq_zero, St.init])

lemma gam_great (j : Fin n) (R : ℕ × ℕ) {γ : ℕ} (h1 : gam F s j R < γ) (h2 : γ ≤ R.2 / n) :
    j ∈ ((ectxAt F s R.1).esq F γ).A := by
  classical
  have := Nat.findGreatest_is_greatest (P := fun γ => j ∉ ((ectxAt F s R.1).esq F γ).A) h1 h2
  simpa using this

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **The amount of an event is paid by the admissions of the current residence** of its label. -/
lemma amt_le_pay {R : ℕ × ℕ} (hR : R ∈ ERs F s B) {K : Finset (Fin n)} {j : Fin n} (hjK : j ∈ K) :
    eamt F s R j ≤ ∑ β ∈ Ico (gam F s j R) (R.2 / n), payA F s K R.1 β := by
  obtain ⟨-, hC, hα, -⟩ := mem_ERs.1 hR
  obtain ⟨x, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hcO := ctxOK_of_frame hr.hU hF hc
  set c := ectxAt F s R.1
  set α := R.2 / n
  set w : ℕ → ℤ := fun β => c.ht (c.ewsq F (min β α)) with hwdef
  have hw0 : ∀ β, 0 ≤ w β := fun β => by
    have := ewsq_big hr.hU hF hc hcall (le_trans (min_le_right β α) hα); have := hcO.Hpos
    simp only [hwdef]; omega
  have hwa : ∀ β, w (β + 1) ≤ w β := fun β =>
    ht_anti hcO (ewsq_mono hr.hU hF hc hcall (min_le_min_right α (Nat.le_succ β))
      (le_trans (min_le_right _ α) hα))
  have hp := res_pay hr.hU hF hc hcall w hw0 hwa j (gam_out j R) α (gam_le j R) hα
  have e1 : w α = c.ht (est F s R).W := by simp only [hwdef, min_self]; rfl
  rw [e1] at hp
  refine le_trans hp (sum_le_sum fun β hβ => ?_)
  simp only [mem_Ico] at hβ
  have e2 : w (β + 1) = c.ht (c.ewsq F (β + 1)) := by simp only [hwdef]; rw [min_eq_left (by omega)]
  rw [e2]
  unfold payA
  have hht : 0 ≤ c.ht (c.ewsq F (β + 1)) := by
    have := ewsq_big hr.hU hF hc hcall (by omega : β + 1 ≤ c.nadm F); have := hcO.Hpos; omega
  refine mul_le_mul_of_nonneg_left ?_ hht
  exact single_le_sum (f := fun l => c.ewsq F (β + 1) l - c.ewsq F β l)
    (fun l _ => by
      show 0 ≤ c.ewsq F (β + 1) l - c.ewsq F β l
      have := ewsq_mono hr.hU hF hc hcall (by omega : β ≤ β + 1) (by omega : β + 1 ≤ c.nadm F) l
      omega) hjK

/-- Residences of one label at two events of one call are separated. -/
lemma gam_sep {R R' : ℕ × ℕ} (hR : R ∈ ERs F s B) (hR' : R' ∈ ERs F s B) (hτ : R.1 = R'.1) (hk : R.2 < R'.2)
    {j : Fin n} (hj : j ∈ (eK F s R).erase (ex F s R)) (hj' : j ∈ (eK F s R').erase (ex F s R')) :
    R.2 / n + 1 ≤ gam F s j R' := by
  obtain ⟨hlt, hout⟩ := old_twice hr hR hR' hτ hk hj hj'
  by_contra hcon
  push Not at hcon
  have := gam_great (F := F) (s := s) j R' (by omega : gam F s j R' < R.2 / n + 1) (by omega)
  rw [← hτ] at this
  exact hout this

/-- **Lemma 5.2 (payment through residences).** -/
theorem event_payment {R₀ : ℕ × ℕ} (hR₀ : R₀ ∈ ERs F s B) {v₀ : Vec n}
    (hW₀ : Witness (SG (ectxAt F s R₀.1)) (eK F s R₀) v₀ 231) {j : Fin n}
    (hj : j ∈ (eK F s R₀).erase (ex F s R₀)) (hmax : ∀ a ∈ eK F s R₀, eTot F s R₀ a ≤ eTot F s R₀ j)
    (𝓡 : Finset (ℕ × ℕ))
    (h𝓡 : ∀ R ∈ 𝓡, R ∈ ERs F s B ∧ j ∈ (eK F s R).erase (ex F s R) ∧
      (ectxAt F s R.1).y = (ectxAt F s R₀.1).y ∧ (R₀.1 < R.1 ∨ (R₀.1 = R.1 ∧ R₀.2 < R.2)) ∧
      ESurv F s (ectxAt F s R₀.1).y (eK F s R₀) R₀.1 R.1) :
    ∑ R ∈ 𝓡, eamt F s R j < 9240 * eamt F s R₀ j := by
  classical
  obtain ⟨-, hC₀, hα₀, -⟩ := mem_ERs.1 hR₀
  obtain ⟨hxK, -, -, -, -, h10, -⟩ := ev_K hr hR₀
  have hw : EventW F s R₀.1 (R₀.2 / n) (eK F s R₀) v₀ :=
    ⟨hC₀, hα₀, ev_KS hr hR₀, ⟨_, hxK⟩, h10, hW₀⟩
  set K₀ := eK F s R₀
  have hjK : j ∈ K₀ := mem_of_mem_erase hj
  set I : ℕ × ℕ → Finset (ℕ × ℕ) := fun R => (Ico (gam F s j R) (R.2 / n)).image (fun β => (R.1, β)) with hI
  have hmemI : ∀ R p, p ∈ I R ↔ p.1 = R.1 ∧ gam F s j R ≤ p.2 ∧ p.2 < R.2 / n := fun R p => by
    simp only [hI, mem_image, mem_Ico]
    constructor
    · rintro ⟨β, ⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, h2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨p.2, ⟨h2, h3⟩, by rw [← h1]⟩
  have hdisj : ∀ R ∈ 𝓡, ∀ R' ∈ 𝓡, R ≠ R' → Disjoint (I R) (I R') := by
    intro R hR R' hR' hne
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨a1, a2, a3⟩ := (hmemI R p).1 hp
    obtain ⟨b1, b2, b3⟩ := (hmemI R' p).1 hp'
    have hτ : R.1 = R'.1 := a1.symm.trans b1
    have h2 : R.2 ≠ R'.2 := fun e => hne (Prod.ext hτ e)
    rcases lt_or_gt_of_ne h2 with hlt | hlt
    · have := gam_sep hr (h𝓡 R hR).1 (h𝓡 R' hR').1 hτ hlt (h𝓡 R hR).2.1 (h𝓡 R' hR').2.1; omega
    · have := gam_sep hr (h𝓡 R' hR').1 (h𝓡 R hR).1 hτ.symm hlt (h𝓡 R' hR').2.1 (h𝓡 R hR).2.1; omega
  have hpay := hw.payment hr (𝓡.biUnion I) (fun p hp => by
    obtain ⟨R, hR, hpR⟩ := mem_biUnion.1 hp
    obtain ⟨a1, a2, a3⟩ := (hmemI R p).1 hpR
    obtain ⟨hRs, hjR, hy, hlex, hsv⟩ := h𝓡 R hR
    obtain ⟨-, hC, hα, -⟩ := mem_ERs.1 hRs
    rw [a1]
    refine ⟨hC, by omega, hy, ?_, hsv⟩
    rcases hlex with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      have := gam_sep hr hR₀ hRs h1 h2 hj hjR
      omega)
  have hsum : ∑ R ∈ 𝓡, eamt F s R j ≤ ∑ p ∈ 𝓡.biUnion I, payA F s K₀ p.1 p.2 := by
    rw [sum_biUnion (fun R hR R' hR' hne => hdisj R hR R' hR' hne)]
    refine sum_le_sum fun R hR => ?_
    rw [hI, sum_image (fun β _ β' _ e => by simpa using e)]
    exact amt_le_pay hr (h𝓡 R hR).1 hjK
  have hdef := event_deficit hr hR₀ hW₀ hj hmax
  have e : Vt (ectxAt F s R₀.1) K₀ v₀ ((ectxAt F s R₀.1).ewsq F (R₀.2 / n)) =
      Vt (ectxAt F s R₀.1) K₀ v₀ (est F s R₀).W := rfl
  linarith

end PaySec

end QuiverMutation.SimpleDesc.Evict
