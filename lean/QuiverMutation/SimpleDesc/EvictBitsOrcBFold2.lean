import QuiverMutation.SimpleDesc.EvictBitsOrcBFold

/-!
# LEVICT bit costs: the solver, the fold's second tick and the reflection of the oracle

`mx_gsolveF` (the solver on the block data, `evBits_solve`), `foldLX_le` (`evBits_fold`), `reflLX_le`
(`evBits_fallback`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma solve_arith {Λ : ℤ} (hΛ : 2 ≤ Λ) {k n : ℕ} (hk : k ≤ n) (hnL : (n : ℤ) ≤ Λ) :
    14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * Λ ^ 2000)) ≤ Λ ^ 2020 := by
  have hk' : ((k + 1 : ℕ) : ℤ) ≤ Λ ^ 2 := by
    push_cast
    have : (k : ℤ) ≤ n := by exact_mod_cast hk
    nlinarith
  have h14 : (14 : ℤ) ≤ Λ ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 4)
  have h0 : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) := by positivity
  have h1 : ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * Λ ^ 2000) ≤ Λ ^ 2 * (Λ ^ 2 * Λ ^ 2000) :=
    mul_le_mul hk' (mul_le_mul_of_nonneg_right hk' (by positivity)) (by positivity) (by positivity)
  have h2 : 14 * (((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * Λ ^ 2000)) ≤ Λ ^ 4 * (Λ ^ 2 * (Λ ^ 2 * Λ ^ 2000)) :=
    mul_le_mul h14 h1 (by positivity) (by positivity)
  have e : Λ ^ 4 * (Λ ^ 2 * (Λ ^ 2 * Λ ^ 2000)) = Λ ^ 2008 := by ring
  have h3 : Λ ^ 2008 ≤ Λ ^ 2020 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

lemma marks_out (C : Finset (Fin n)) (b : Vec n) : ∀ x, x ∉ C → Ctx.marks C b x = 0 := fun x hx => by
  simp [Ctx.marks, hx]

lemma hq_cast (q : ℚ) : (hq q : ℤ) = |q.num| + q.den := by simp [hq, Int.natCast_natAbs]

lemma fold_arith {Λ : ℤ} (hΛ : 2 ≤ Λ) {n : ℕ} (hnL : (n : ℤ) ≤ Λ) {a l f cc dd S : ℤ}
    (ha : a ≤ Λ ^ 380) (hl : l ≤ Λ ^ 2000) (hf : f ≤ n * Λ ^ 2000) (hcc : cc ≤ Λ ^ 2000) (hd : dd ≤ n * 6)
    (hS : S ≤ n * (6 * Λ ^ 2000)) : a + l + f + cc + dd ≤ Λ ^ 2005 ∧ S ≤ Λ ^ 2005 := by
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hP : (0 : ℤ) ≤ Λ ^ 2000 := by positivity
  have h1 : Λ ^ 380 ≤ Λ ^ 2000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (n : ℤ) * Λ ^ 2000 ≤ Λ * Λ ^ 2000 := mul_le_mul_of_nonneg_right hnL hP
  have h16 : (16 : ℤ) ≤ Λ ^ 4 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 4)
  have h12 : (12 : ℤ) * Λ ≤ Λ ^ 5 := by
    calc (12 : ℤ) * Λ ≤ Λ ^ 4 * Λ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = Λ ^ 5 := by ring
  have hL1 : (1 : ℤ) ≤ Λ ^ 2000 := one_le_pow₀ (by linarith)
  have h3 : (n : ℤ) * 6 ≤ 6 * (Λ * Λ ^ 2000) := by
    have : Λ ≤ Λ * Λ ^ 2000 := le_mul_of_one_le_right (by linarith) hL1
    linarith
  have e : Λ ^ 5 * Λ ^ 2000 = Λ ^ 2005 := by ring
  have h4 : (12 : ℤ) * Λ * Λ ^ 2000 ≤ Λ ^ 5 * Λ ^ 2000 := mul_le_mul_of_nonneg_right h12 hP
  have hΛ1 : Λ ^ 2000 ≤ Λ * Λ ^ 2000 := le_mul_of_one_le_left hP (by linarith)
  constructor <;> linarith

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

variable {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
  (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
  (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (hP : ∀ V B, StP c V B W) {hY : ℤ} (hhY : hY = c.ht W)
include hR hc hgi hj hB hP hhY

/-- **The solver of the fold on the block data** records `≤ lamE^2020`. -/
lemma mx_gsolveF (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (Fl : List (Fin n))
    (hF : Fl = c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) :
    ((gsolveB Fl.length (fun a a' => (c.G (Fl.get a) (Fl.get a') : ℚ)) (fun a => (pv (Fl.get a) : ℚ))).mx : ℤ) ≤
      lamE s n Z ^ 2020 := by
  obtain ⟨-, -, -, hL2, hn, hZ1, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  subst hF
  have hpvF : (fun a => (pv ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℚ)) =
      fun a => (c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℚ) :=
    funext fun a => by rw [hB.pv _ (mem_delList.1 (List.get_mem _ a)).1]
  rw [hpvF]
  have h := gsolveB_mx (B := bitV s n Z) (by rw [bitV_eq]; positivity)
    (fun k' M r hl => evBits_solve hU hs hZ hR hc (hP W ∅) hgi hj haff rfl rfl hl) _ _ _ GLevel.refl le_rfl
  rw [bitV_eq] at h
  exact le_trans h (solve_arith hL2 (delList_length_le c _ _) hnL)

/-- **Corrections after the fold** record `≤ lamE^8100`. -/
lemma mx_corrLB_aff (hFc : F.corr ≤ 96 * n ^ 2 + 1) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hL : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) {t : Vec n}
    (ht : t = c.foldT (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) (k : ℕ) (hk : k ≤ F.corr) :
    ((corrLB c Cl nb k (W + t) (addP c nb pv t)).mx : ℤ) ≤ lamE s n Z ^ 8100 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hcorr, -⟩ :=
    evBits_fold hU hs hZ hFc hR hc (hP W ∅) hgi hj haff rfl rfl hL
  have hnb : NbOK c (Phase.comp c.G A j) nb := ⟨hB.nbr, hB.nbNodup⟩
  have htC : ∀ x, x ∉ Phase.comp c.G A j → t x = 0 := by
    rw [ht]; exact foldT_supp c (marks_out _ b) W
  obtain ⟨V, hV⟩ : ∃ V : ℕ, (V : ℤ) = lamE s n Z ^ 8100 :=
    ⟨(lamE s n Z ^ 8100).toNat, Int.toNat_of_nonneg (by positivity)⟩
  rw [← hV]
  refine Nat.cast_le.2 (mx_corrLB_le c Cl nb (CorrInv c (Phase.comp c.G A j) (W + t)) k V
    (corrInv_step hnb hB.mem (W + t)) (fun i W' pv' hi hI => ?_) k 0 (W + t) (addP c nb pv t)
    ⟨CorrReach.zero, addP_correct hnb hB.pv htC⟩ (by omega))
  rw [ht] at hI
  obtain ⟨hW', hp', -⟩ := hcorr i W' (by omega) hI.1
  have := corr_opX hU hs hZ hR hc hgi hj hB hP hhY (W' := W') (pv' := pv') hW'
    (fun l hl => by rw [hI.2 l hl]; exact hp' l)
  rw [← hV] at this; exact_mod_cast this

/-- **The second tick of the fold** records `≤ lamE^8100`. -/
lemma foldLX_le (hFc : F.corr ≤ 96 * n ^ 2 + 1) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0)
    (hL : 0 < c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) (Fl : List (Fin n))
    (hF : Fl = c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) (w : Fin Fl.length → ℚ)
    (hw : w = Affine.gsolve Fl.length (fun a a' => (c.G (Fl.get a) (Fl.get a') : ℚ))
      (fun a => (pv (Fl.get a) : ℚ))) :
    (foldLX c Cl (Ctx.marks (Phase.comp c.G A j) b) pv Fl w : ℤ) ≤ lamE s n Z ^ 8100 := by
  obtain ⟨hmag, -, hlen, hL2, hn, hZ1, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  obtain ⟨hlev, -, hwb, hf, -, -, -, -, hcc, -⟩ := evBits_fold hU hs hZ hFc hR hc (hP W ∅) hgi hj haff rfl rfl hL
  subst hF
  have hwF : w = c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W := by
    rw [hw]; unfold Ctx.foldW; congr 1; funext a; rw [hB.pv _ (mem_delList.1 (List.get_mem _ a)).1]
  subst hwF
  have hlevL := levL_eq hB.nodup hB.mem hB.pv (Ctx.marks (Phase.comp c.G A j) b)
  have hfe : fLW Cl (Ctx.marks (Phase.comp c.G A j) b) pv _
      (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) =
      c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W := by
    funext l; unfold fLW Ctx.fvec; rw [hlevL]; rfl
  have hce : ccLW c Cl (Ctx.marks (Phase.comp c.G A j) b) pv _
      (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W) =
      (∑ l ∈ Phase.comp c.G A j, c.p W l * c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W l) -
      c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W *
        ((∑ l ∈ Phase.comp c.G A j, ∑ m ∈ Phase.comp c.G A j,
          c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W l * c.G l m *
            c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W m) / 2) := by
    unfold ccLW; rw [hfe, hlevL, sumL_eq hB.nodup hB.mem, sumL_eq hB.nodup hB.mem]
    congr 1
    · exact Finset.sum_congr rfl fun l hl => by rw [hB.pv l hl]
    · congr 2; exact Finset.sum_congr rfl fun l _ => by rw [sumL_eq hB.nodup hB.mem]
  unfold foldLX
  rw [hfe, hce, hlevL]
  have hd6 := nrmL_le (l := Cl) (v := Ctx.marks (Phase.comp c.G A j) b) (B := 6) fun m _ => by
    have := marks_range hgi.range (Phase.comp c.G A j) m
    rw [abs_of_nonneg this.1]; exact this.2
  have hfn := nrmZ_le hf
  rw [bitV_eq] at hlev hcc hfn
  have hlen' : (Cl.length : ℤ) ≤ n := by exact_mod_cast hlen
  have ha : ((c.cmag + nrmL Cl pv : ℕ) : ℤ) ≤ lamE s n Z ^ 380 := le_trans (Nat.cast_le.2 (by omega)) hmag
  have hS : ((∑ a, (hq (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a) +
      hq (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a /
        ((c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W : ℤ) : ℚ)) +
      hq (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a /
        ((c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W : ℤ) : ℚ) + 1 / 2)) : ℕ) : ℤ) ≤
      n * (6 * lamE s n Z ^ 2000) := by
    refine le_trans (sum_fin_le (B := 6 * lamE s n Z ^ 2000) fun a => ?_) ?_
    · obtain ⟨-, a2, a3, a4, a5, a6, a7⟩ := hwb a
      rw [bitV_eq] at a2 a3 a4 a5 a6 a7
      push_cast; rw [hq_cast, hq_cast, hq_cast]; linarith
    · have := delList_length_le c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  obtain ⟨hb, hS'⟩ := fold_arith hL2 hnL ha ((Int.natCast_natAbs _).trans_le hlev) hfn
    ((Int.natCast_natAbs _).trans_le hcc) (le_trans hd6 (by nlinarith)) hS
  have hX := opX_le_pow hL2 (b := c.cmag + nrmL Cl pv + (c.lev _ _ W).natAbs + nrmZ (c.fvec _ _ W) +
    ((∑ l ∈ Phase.comp c.G A j, c.p W l * c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W l) -
      c.lev (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W *
        ((∑ l ∈ Phase.comp c.G A j, ∑ m ∈ Phase.comp c.G A j,
          c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W l * c.G l m *
            c.fvec (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W m) / 2)).natAbs +
      nrmL Cl (Ctx.marks (Phase.comp c.G A j) b)) (k := 2005) (by push_cast at hb ⊢; linarith)
  have h1 : lamE s n Z ^ 2005 ≤ lamE s n Z ^ 8030 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 2 * lamE s n Z ^ 8030 ≤ lamE s n Z ^ 8100 := by
    have : 2 * lamE s n Z ^ 8030 ≤ lamE s n Z * lamE s n Z ^ 8030 :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    exact le_trans this (by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by norm_num))
  norm_num at hX
  push_cast at hX hS' ⊢
  linarith

/-- **The reflection fallback** records `≤ lamE^8100`. -/
lemma reflLX_le (hpos : ¬ ∀ l ∈ Phase.comp c.G A j, c.p W l ≤ 0) :
    (reflLX c Cl (Ctx.marks (Phase.comp c.G A j) b) W pv hY : ℤ) ≤ lamE s n Z ^ 8100 := by
  obtain ⟨hmag, -, hlen, hL2, hn, hZ1, -, -, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP hhY
  have hd6 : Range6 (Ctx.marks (Phase.comp c.G A j) b) := marks_range hgi.range _
  obtain ⟨i, hi⟩ : ∃ i, i = (leastPos (fun l => 0 < pv l) Cl).getD c.y := ⟨_, rfl⟩
  obtain ⟨-, -, hk, -⟩ := evBits_fallback hU hs hZ hR hc (hP W ∅) (J := Phase.comp c.G A j) hd6 i rfl rfl rfl rfl
  have hres := (evBits_fallback hU hs hZ hR hc (hP W ∅) (J := Phase.comp c.G A j) hd6
    (((List.finRange n).find? (fun l => decide (l ∈ Phase.comp c.G A j) && decide (0 < c.p W l))).getD c.y)
    rfl rfl rfl rfl).2.2.2.2.2.1
  have hres' : ∀ l, |c.reflW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W l| ≤ bitV s n Z := hres
  have heq := reflWL_eq hB.nodup hB.mem hB.pv hhY (marks_out _ b) hpos
  have hg := sumL_eq hB.nodup hB.mem (fun l => Ctx.marks (Phase.comp c.G A j) b l * c.h l)
  unfold reflLX
  rw [heq, ← hi, hg, hhY]
  have hn6 := nrmZ_le (v := Ctx.marks (Phase.comp c.G A j) b) (B := 6) fun m => by
    rw [abs_of_nonneg (hd6 m).1]; exact (hd6 m).2
  have hrn := nrmZ_le hres'
  rw [bitV_eq] at hk hrn
  have ha : ((c.cmag + nrmZ W + nrmL Cl pv + (c.ht W).natAbs : ℕ) : ℤ) ≤ lamE s n Z ^ 380 :=
    le_trans (Nat.cast_le.2 (by rw [hhY] at *; omega)) hmag
  obtain ⟨hb, -⟩ := fold_arith hL2 hnL ha ((Int.natCast_natAbs _).trans_le hk) hrn (cc := 0) (by positivity) hn6
    (S := 0) (by positivity)
  have hX := opX_le_pow hL2 (k := 2005) (b := c.cmag + nrmZ W + nrmL Cl pv +
    nrmZ (Ctx.marks (Phase.comp c.G A j) b) + (c.ht W).natAbs +
    ((c.ht W - 2 * c.h i) / (2 * ∑ l ∈ Phase.comp c.G A j, Ctx.marks (Phase.comp c.G A j) b l * c.h l)).natAbs +
    nrmZ (c.reflW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W)) (by push_cast at hb ⊢; linarith)
  norm_num at hX
  exact le_trans hX (pow_le_pow_right₀ (by linarith) (by norm_num))

end Call

end QuiverMutation.SimpleDesc.EvictSort5
