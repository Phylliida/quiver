import QuiverMutation.SimpleDesc.EvictBitCostAdm
import QuiverMutation.SimpleDesc.EvictBitsInc

/-!
# Local eviction with bit costs: the selection step and the call

At a reachable call context with a positive label of `S` (standard fuel conditions, worklist replay, budgets
`≤ lamE^5000`), every operand bound of the instrumented call `callCWB` is `≤ VbE`:
* `selCWB_bnd`: one selection step from a selection state (call invariant `CI`, arrays `DI`, `R` bounded): the
  entrant scans, pruning (`pruneCB_bnd`, growth bound `xGr_le_VbE`, potential `phiD_le`), the budget tests (counters,
  `#events < F.prune`, incidence `≤ n`), the admission (`admCWB_bnd`);
* `evLoopCWB_bnd`: the selection loop visits only the selection states `c.esq F α` (`α ≤ nadm`, `admCnt_succ`) with
  LEVB3's arrays (`selCW_val`); LBITS' `evBits_esq` bounds them;
* `callCWB_bnd`: the initial data and the loop.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### Arithmetic of the growth bound and the pruning potential -/

lemma gBb_le (n : ℕ) : gBb n ≤ 16 * (n + 1) ^ 3 := by
  unfold gBb dB wfuel; nlinarith [Nat.zero_le n]

lemma gr_arg_le (G : Mat n) :
    2 * n + nrmM G + gBb n + gBg G (n + 1) ≤ 2 ^ 10 * (n + 1) ^ 6 * (nrmM G + 1) := by
  have hB := gBb_le n
  have hN : 1 ≤ n + 1 := by omega
  have hN2 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ hN
  have hN3 : (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have hN4 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have hN5 : (n + 1) ^ 4 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right hN (by norm_num)
  have hN6 : (n + 1) ^ 5 ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right hN (by norm_num)
  have hN1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have e : dG G (n + 1) (gBb n) =
      nrmM G * ((n + 1) + (n + 1) * gBb n + 1 + 7 * (n + 1) ^ 2 * (2 * (n + 1) + 1)) := by
    unfold dG kW wfuel; ring
  have h1 : (n + 1) * gBb n ≤ 16 * (n + 1) ^ 4 := by
    calc (n + 1) * gBb n ≤ (n + 1) * (16 * (n + 1) ^ 3) := Nat.mul_le_mul_left _ hB
      _ = 16 * (n + 1) ^ 4 := by ring
  have h2 : 7 * (n + 1) ^ 2 * (2 * (n + 1) + 1) ≤ 21 * (n + 1) ^ 4 := by
    have : 7 * (n + 1) ^ 2 * (2 * (n + 1) + 1) = 14 * (n + 1) ^ 3 + 7 * (n + 1) ^ 2 := by ring
    omega
  have h3 : (n + 1) + (n + 1) * gBb n + 1 + 7 * (n + 1) ^ 2 * (2 * (n + 1) + 1) ≤ 39 * (n + 1) ^ 4 := by
    omega
  have hdG : dG G (n + 1) (gBb n) ≤ 39 * (n + 1) ^ 4 * nrmM G := by
    rw [e]; calc _ ≤ nrmM G * (39 * (n + 1) ^ 4) := Nat.mul_le_mul_left _ h3
      _ = 39 * (n + 1) ^ 4 * nrmM G := by ring
  have hgBg : gBg G (n + 1) ≤ 78 * (n + 1) ^ 5 * nrmM G := by
    unfold gBg
    calc 2 * n * dG G (n + 1) (gBb n) ≤ (2 * (n + 1)) * (39 * (n + 1) ^ 4 * nrmM G) :=
          Nat.mul_le_mul (by omega) hdG
      _ = 78 * (n + 1) ^ 5 * nrmM G := by ring
  have h4 : 78 * (n + 1) ^ 5 * nrmM G ≤ 78 * (n + 1) ^ 6 * nrmM G := Nat.mul_le_mul_right _ (by omega)
  have e2 : 2 ^ 10 * (n + 1) ^ 6 * (nrmM G + 1) = 1024 * ((n + 1) ^ 6 * nrmM G) + 1024 * (n + 1) ^ 6 := by ring
  have e3 : 78 * (n + 1) ^ 6 * nrmM G = 78 * ((n + 1) ^ 6 * nrmM G) := by ring
  have h5 : nrmM G ≤ (n + 1) ^ 6 * nrmM G := Nat.le_mul_of_pos_left _ (by positivity)
  omega

section XB

variable {s Z : ℕ} {c : Ctx n} (hc : CBE s Z c)
include hc

lemma xGr_le_VbE : xGr c.G (n + 1) ≤ VbE s n Z := by
  have h1 := gr_arg_le c.G
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have hnl := n_le_lam (s := s) (n := n) hc.Z1
  have hM := hc.nG
  have hn1 : ((n : ℤ) + 1) ≤ lamE s n Z ^ 2 := by nlinarith
  have hl0 : (0 : ℤ) ≤ lamE s n Z := by linarith
  have h1' : ((2 * n + nrmM c.G + gBb n + gBg c.G (n + 1) : ℕ) : ℤ) ≤
      2 ^ 10 * ((n : ℤ) + 1) ^ 6 * ((nrmM c.G : ℤ) + 1) := by exact_mod_cast h1
  have h2 : (2 : ℤ) ^ 10 ≤ lamE s n Z ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10
  have h3 : ((n : ℤ) + 1) ^ 6 ≤ lamE s n Z ^ 12 := by
    calc ((n : ℤ) + 1) ^ 6 ≤ (lamE s n Z ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) hn1 6
      _ = lamE s n Z ^ 12 := by ring
  have h4 : (nrmM c.G : ℤ) + 1 ≤ lamE s n Z ^ 2005 := by
    have h1' : (1 : ℤ) ≤ lamE s n Z ^ 2004 := one_le_pow₀ (by linarith)
    have := add_le_L hc.n1 hc.Z1 hM h1'; simpa using this
  refine opX_le_VbE hc.n1 hc.Z1 (le_trans h1' ?_)
  calc 2 ^ 10 * ((n : ℤ) + 1) ^ 6 * ((nrmM c.G : ℤ) + 1) ≤
        lamE s n Z ^ 10 * lamE s n Z ^ 12 * lamE s n Z ^ 2005 := by gcongr
    _ = lamE s n Z ^ 2027 := by ring
    _ ≤ lamE s n Z ^ 16000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)

lemma gBg_le_L5 : (gBg c.G (n + 1) : ℤ) ≤ lamE s n Z ^ 5000 := by
  have h1 := gr_arg_le c.G
  have hL := lam_two (s := s) hc.n1 hc.Z1
  have hnl := n_le_lam (s := s) (n := n) hc.Z1
  have hM := hc.nG
  have hn1 : ((n : ℤ) + 1) ≤ lamE s n Z ^ 2 := by nlinarith
  have h1' : ((gBg c.G (n + 1) : ℕ) : ℤ) ≤ 2 ^ 10 * ((n : ℤ) + 1) ^ 6 * ((nrmM c.G : ℤ) + 1) := by
    have : gBg c.G (n + 1) ≤ 2 ^ 10 * (n + 1) ^ 6 * (nrmM c.G + 1) := by omega
    exact_mod_cast this
  have h2 : (2 : ℤ) ^ 10 ≤ lamE s n Z ^ 10 := pow_le_pow_left₀ (by norm_num) hL 10
  have h3 : ((n : ℤ) + 1) ^ 6 ≤ lamE s n Z ^ 12 := by
    calc ((n : ℤ) + 1) ^ 6 ≤ (lamE s n Z ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) hn1 6
      _ = lamE s n Z ^ 12 := by ring
  have h4 : (nrmM c.G : ℤ) + 1 ≤ lamE s n Z ^ 2005 := by
    have h1' : (1 : ℤ) ≤ lamE s n Z ^ 2004 := one_le_pow₀ (by linarith)
    have := add_le_L hc.n1 hc.Z1 hM h1'; simpa using this
  refine le_trans h1' ?_
  calc 2 ^ 10 * ((n : ℤ) + 1) ^ 6 * ((nrmM c.G : ℤ) + 1) ≤
        lamE s n Z ^ 10 * lamE s n Z ^ 12 * lamE s n Z ^ 2005 := by gcongr
    _ = lamE s n Z ^ 2027 := by ring
    _ ≤ lamE s n Z ^ 5000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)

lemma phiD_le {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (hD : DI c W A D) (hW : ∀ l, |W l| ≤ bitV s n Z)
    (hR : ∀ l, |D.R l| ≤ bitV s n Z) : opX (c.cmag + phiD (nrmM c.G) D) ≤ VbE s n Z := by
  have hb0 : (0 : ℤ) ≤ bitV s n Z := bitV_nonneg
  have hdm := dMag_of_DI hc hD hW (fun l => by linarith [hR l])
  have hRn := hc.vec hR
  have hM := hc.nG
  have hcm := hc.cmag
  have e : phiD (nrmM c.G) D = dMag D + nrmM c.G * nrmZ D.R := by unfold phiD dMag; ring
  have hl0 : (0 : ℤ) ≤ lamE s n Z ^ 2004 := le_of_lt (pow_pos (lamE_pos hc.n1 hc.Z1) _)
  have h1 : (nrmM c.G : ℤ) * nrmZ D.R ≤ lamE s n Z ^ 4008 := by
    calc (nrmM c.G : ℤ) * nrmZ D.R ≤ lamE s n Z ^ 2004 * lamE s n Z ^ 2004 :=
          mul_le_mul hM hRn (by positivity) hl0
      _ = lamE s n Z ^ 4008 := by ring
  have h2 : lamE s n Z ^ 4008 ≤ lamE s n Z ^ 5000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  have h3 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := lam_pow_mono hc.n1 hc.Z1 (by norm_num)
  refine opX_le_VbE5 hc ?_
  rw [e]; push_cast; linarith

end XB

/-! ### Selection states -/

lemma admCnt_succ (c : Ctx n) (F : EvFuel) : ∀ (K : ℕ) (s : St n) (α : ℕ), α ≤ admCnt c F K s → α < K →
    (∃ s', sel c F (esqFrom c F s α) = .next s') → α + 1 ≤ admCnt c F K s
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | K + 1, s, α, h1, h2, ⟨s', h3⟩ => by
    unfold admCnt at h1 ⊢
    rcases hs : sel c F s with s1 | _ | _ | _ <;> rw [hs] at h1 <;> simp only at h1 ⊢
    · rcases α with _ | α
      · omega
      · rw [esqFrom_succ' c F hs] at h3
        have := admCnt_succ c F K s1 α (by omega) (by omega) ⟨s', h3⟩
        omega
    all_goals
      have : α = 0 := by omega
      subst this
      simp only [esqFrom, hs] at h3
      cases h3

lemma esq_succ_of_next (c : Ctx n) (F : EvFuel) {α : ℕ} {s' : St n} (h : sel c F (c.esq F α) = .next s') :
    s' = c.esq F (α + 1) := by
  simp only [Ctx.esq, esqFrom] at h ⊢
  rw [h]

/-! ### The selection step, the loop and the call -/

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) (hn : 1 ≤ n) (hZ1 : 1 ≤ Z) {F : EvFuel}
  (hFc : F.corr ≤ 96 * n ^ 2 + 1) (hAG : AdmGood F n) (hFp : F.prune ≤ n + 1) (hrep : F.rep = Rep.work)
  {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
  {O : Orc} (OB : OrcB O)
include hU hs hZ hn hZ1 hFc hAG hFp hrep hR hcp

/-- **Operand bound of a selection step** from a bounded selection state. -/
theorem selCWB_bnd {Mt : Mat n} (hFr : FInv U h₀ c.E c.h Mt) (Ne Na Ni : ℕ) (hNe : (Ne : ℤ) ≤ lamE s n Z ^ 5000)
    (hNa : (Na : ℤ) ≤ lamE s n Z ^ 5000) (hNi : (Ni : ℤ) ≤ lamE s n Z ^ 5000) {st : St n} (hI : CI U Mt c st)
    {D : Dat n} (hD : DI c st.W st.A D) (hRe : D.R = st.R) {hY : ℤ} (hhY : hY = c.ht st.W)
    (hRb : ∀ l, |st.R l| ≤ bitV s n Z) :
    (selCWB OB c F Ne Na Ni st D hY).mx ≤ VbE s n Z := by
  have hcb : CBE s Z c := cbe_of_reach hU hs hZ hn hZ1 hR
  have hcO : CtxOK c := ctxOK_of_frame hU hFr hcp
  obtain ⟨he1, he2, he3⟩ := entC_spec hcO hD
  have hev : (entCB c st D).val = (entC c st D).val := val_eq_of_toC (toC_entCB c st D)
  obtain ⟨hFg, hFpd, hFc', hFp'⟩ := hAG
  have hP0 : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B st.W := hI.stp
  obtain ⟨b1, -, b3, -⟩ := evBits_state hU hs hZ hR hcp (hP0 0 ∅)
  have hb0 : (0 : ℤ) ≤ bitV s n Z := bitV_nonneg
  have hRD : ∀ l, |D.R l| ≤ bitV s n Z := fun l => by rw [hRe]; exact hRb l
  have hdm := dMag_of_DI hcb hD b1 (fun l => by linarith [hRD l])
  have hcm := hcb.cmag
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := L4_le_L5 hcb le_rfl
  have hl0 : (0 : ℤ) ≤ lamE s n Z ^ 2004 := le_of_lt (pow_pos (lamE_pos hn hZ1) _)
  have hnn := hcb.nle
  have hent : (entCB c st D).mx ≤ VbE s n Z :=
    le_trans (entCB_bnd c st D) (opX_le_VbE5 hcb (by simp only [Nat.cast_add, Nat.cast_one]; linarith))
  simp only [selCWB, BC.mx_bind, BC.val_bind]
  refine max_le hent ?_
  rw [hev]
  rcases hx : (entC c st D).val.1 with _ | x
  · exact Nat.zero_le _
  · have hxe : x = entOf c st := he3 x hx
    have hnex : ¬ ∀ j, c.inS j → c.p st.W j ≤ 0 := fun h => by
      have := he2.2 h; rw [hx] at this; cases this
    obtain ⟨hxS, hxp⟩ := entrant_spec c st.A (snapOf c st) (srvOf st) st.W hnex
    rw [← entOf, ← hxe] at hxS hxp
    have hxA : x ∉ st.A := fun h => by have := hI.sorted x h; omega
    obtain ⟨hp1, hp2⟩ := pruneC_spec hcO hFg hxS (W := st.W) F.prune st.A D hxA hI.bi.inS hI.psd hD
    have hpv : (pruneCB c x F.prune st.A D).val = (pruneC c x F.prune st.A D).val :=
      val_eq_of_toC (toC_pruneCB c x _ _ _)
    have hlen : ∀ l, D.len l ≤ n := fun l => by
      rw [← rl_length D l]; simpa using (rl_nodup hD.pk l).length_le_card
    obtain ⟨m1, v1, -, -⟩ := pruneCB_bnd c x (Φ₀ := phiD (nrmM c.G) D) (L := n) F.prune st.A D le_rfl hlen
    have hpr : (pruneCB c x F.prune st.A D).mx ≤ VbE s n Z :=
      le_trans m1 (max_le (xGr_le_VbE hcb) (phiD_le hcb hD b1 hRD))
    simp only [BC.mx_bind, BC.val_bind]
    refine max_le hpr ?_
    rw [hpv] at v1 ⊢
    rcases hpr' : (pruneC c x F.prune st.A D).val with ⟨⟨A, b, evs⟩ | _, g, D'⟩
    · rw [hpr'] at hp1 hp2 v1
      obtain ⟨j1, j2, j3, j4, -, j6⟩ := hp2 A b evs rfl
      have hevs : evs.length < F.prune := prune_evs_lt c F x F.prune st.A A b evs hp1.symm
      have hgm : (nrmZ g : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast v1) (gBg_le_L5 hcb)
      have hXc : opX (Ne + Na + evs.length) ≤ VbE s n Z := by
        refine opX_le_VbE5 hcb ?_
        have : (evs.length : ℤ) ≤ n + 1 := by exact_mod_cast (by omega : evs.length ≤ n + 1)
        simp only [Nat.cast_add]; linarith
      simp only [BC.mx_bind, mx_btick, BC.val_bind]
      refine max_le hXc ?_
      split_ifs
      · exact Nat.zero_le _
      · simp only [BC.mx_bind, mx_btick, BC.val_bind]
        have hxA' : x ∉ A := fun h => hxA (j4 h)
        have hR' : ∀ l, D'.R l = if l ∈ A then st.R l else 0 := fun l => by rw [j6 l, hRe]
        have hadm := admCWB_bnd hU hs hZ hn hZ1 hFc ⟨hFpd, hFc'⟩ hrep hR hcp OB (snap := snapOf c st)
          (srv := srvOf st) hxA' j1 j2 j3 hR' hhY hxp hP0 hRb hgm
        have hav : (admCWB OB c F st (snapOf c st) (srvOf st) x A b g D' hY).val =
            (admCW O c F st (snapOf c st) (srvOf st) x A b g D' hY).val :=
          val_eq_of_toC (toC_admCWB OB _ _ _ _ _ _ _ _ _ _ _)
        obtain ⟨-, a2, -⟩ := admCW_val hU hFr hcp O hrep ⟨hFpd, hFc'⟩ (snap := snapOf c st) (srv := srvOf st)
          hxA' j1 j2 j3 hR' hhY
        have hinc : (admCWB OB c F st (snapOf c st) (srvOf st) x A b g D' hY).val.2.2.2 ≤ n := by
          rw [hav, a2]
          split_ifs
          · exact le_trans (foldInc_le c F _ b _) ((card_le_univ _).trans (by simp))
          · exact Nat.zero_le _
        have hXi : opX (Ni + (admCWB OB c F st (snapOf c st) (srvOf st) x A b g D' hY).val.2.2.2) ≤
            VbE s n Z := by
          refine opX_le_VbE5 hcb ?_
          have : ((admCWB OB c F st (snapOf c st) (srvOf st) x A b g D' hY).val.2.2.2 : ℤ) ≤ n := by
            exact_mod_cast hinc
          simp only [Nat.cast_add]; linarith
        have he21 : (entC c st D).val.2.1 = snapOf c st := by rw [he1]
        have he22 : (entC c st D).val.2.2 = srvOf st := by rw [he1]
        rw [he21, he22]
        refine max_le hadm (max_le hXi ?_)
        split_ifs <;> exact Nat.zero_le _
    · exact Nat.zero_le _

/-- **Operand bound of the selection loop**: it visits only the selection states `c.esq F α`. -/
theorem evLoopCWB_bnd (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) {Ne₀ Na₀ Ni₀ : ℕ}
    (hNe : (Ne₀ : ℤ) ≤ lamE s n Z ^ 5000) (hNa : (Na₀ : ℤ) ≤ lamE s n Z ^ 5000)
    (hNi : (Ni₀ : ℤ) ≤ lamE s n Z ^ 5000) :
    ∀ (k α Ne Na Ni : ℕ) (D : Dat n) (hY : ℤ), α ≤ c.nadm F → α + k ≤ F.adm → Ne ≤ Ne₀ → Na ≤ Na₀ →
      Ni ≤ Ni₀ → DI c (c.esq F α).W (c.esq F α).A D → D.R = (c.esq F α).R → hY = c.ht (c.esq F α).W →
      (evLoopCWB OB c F k Ne Na Ni (c.esq F α) D hY).mx ≤ VbE s n Z
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => Nat.zero_le _
  | k + 1, α, Ne, Na, Ni, D, hY, hα, hk, h1, h2, h3, hD, hRe, hhY => by
    obtain ⟨⟨Mt, hFi⟩, -⟩ := hR.bounds hU hZ hs
    have hI := ci_esq hU hFi hcp hcall α hα
    obtain ⟨-, hb, -, -⟩ := evBits_esq hU hs hZ hR hcp hcall hα
    have hRb : ∀ l, |(c.esq F α).R l| ≤ bitV s n Z := fun l => (hb l).2.2.2
    have c1 : (Ne : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h1) hNe
    have c2 : (Na : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h2) hNa
    have c3 : (Ni : ℤ) ≤ lamE s n Z ^ 5000 := le_trans (by exact_mod_cast h3) hNi
    have hsel := selCWB_bnd hU hs hZ hn hZ1 hFc hAG hFp hrep hR hcp OB hFi Ne Na Ni c1 c2 c3 hI hD hRe hhY hRb
    obtain ⟨-, v2, v3⟩ := selCW_val hU hFi hcp O hAG hrep Ne Na Ni hI hD hRe hhY
    have hsv : (selCWB OB c F Ne Na Ni (c.esq F α) D hY).val = (selCW O c F Ne Na Ni (c.esq F α) D hY).val :=
      val_eq_of_toC (toC_selCWB OB _ _ _ _ _ _ _ _)
    simp only [evLoopCWB, BC.mx_bind, BC.val_bind]
    refine max_le hsel ?_
    rw [hsv]
    rcases hr : (selCW O c F Ne Na Ni (c.esq F α) D hY).val with ⟨o, cnt, D', hY'⟩
    rw [hr] at v2 v3
    simp only at v2 v3 ⊢
    rcases o with _ | (s' | ⟨W, ε⟩ | _ | _)
    · exact Nat.zero_le _
    · obtain ⟨hr1, -⟩ := v2 _ rfl
      have hs' : s' = c.esq F (α + 1) := esq_succ_of_next c F hr1.symm
      obtain ⟨d1, d2, d3⟩ := v3 s' rfl
      have hα' : α + 1 ≤ c.nadm F := admCnt_succ c F F.adm St.init α hα (by omega) ⟨_, hr1.symm⟩
      subst hs'
      simp only [BC.mx_bind, BC.mx_pure]
      exact max_le (evLoopCWB_bnd hcall hNe hNa hNi k (α + 1) _ _ _ D' hY' hα' (by omega) (by omega) (by omega)
        (by omega) d1 d2 d3) (Nat.zero_le _)
    all_goals exact Nat.zero_le _

/-- **Operand bound of a call** at a reachable call context with a positive label of `S`. -/
theorem callCWB_bnd (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) {Ne Na Ni : ℕ}
    (hNe : (Ne : ℤ) ≤ lamE s n Z ^ 5000) (hNa : (Na : ℤ) ≤ lamE s n Z ^ 5000)
    (hNi : (Ni : ℤ) ≤ lamE s n Z ^ 5000) : (callCWB OB c F Ne Na Ni).mx ≤ VbE s n Z := by
  have hcb : CBE s Z c := cbe_of_reach hU hs hZ hn hZ1 hR
  have hcm := hcb.cmag
  have hl4 : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 5000 := L4_le_L5 hcb le_rfl
  simp only [callCWB, BC.mx_bind, mx_btick]
  refine max_le (opX_le_VbE5 hcb (by linarith)) ?_
  exact evLoopCWB_bnd hU hs hZ hn hZ1 hFc hAG hFp hrep hR hcp OB hcall hNe hNa hNi F.adm 0 Ne Na Ni (Dat.init c)
    (c.ht 0) (Nat.zero_le _) (by omega) le_rfl le_rfl le_rfl (di_init c) rfl rfl

end Call

end QuiverMutation.SimpleDesc.Evict
