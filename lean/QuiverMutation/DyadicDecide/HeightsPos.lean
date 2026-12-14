import QuiverMutation.DyadicDecide.HeightsBound
import QuiverMutation.DyadicDecide.PosOrder
import QuiverMutation.UserImpl.Cap.CapKron

/-!
# `_heights` at a positive instance: enclosure, nonvanishing, Liouville, termination (DYAD2)

At an order carrying a frame of a connected wild acyclic quiver, with Python's rows `λ₊`, `λ₋` nonzero:
* `boundsAt_encl`: the enclosures contain the cleared beacon row `x_k = t P_k(ρ) + Q_k(ρ)` (`xRow`);
* `xRow_ne`: `x ≠ 0` (`t = 2^{1/(n+1)} ∉ ℚ(ρ)`, `UserImpl.sageS_sq_not_mem`);
* `xRow_liouville`: a nonzero `x_k` has `1 ≤ |x_k| · xTot^{n(n+1)-1}` (`kron_liouville`);
* `heightsD_some`: the loop succeeds within `hFuel`.
-/

namespace QuiverMutation.Dyadic

open Matrix Polynomial

variable {n : ℕ}

/-- The cleared beacon row `x_k = t P_k(ρ) + Q_k(ρ)`. -/
noncomputable def xRow (pr : Fin n → List ℤ × List ℤ) (ρ : ℝ) (k : Fin n) : ℝ :=
  tR n * LP.eval ρ (pr k).1 + LP.eval ρ (pr k).2

lemma sizeAt_ge {e : EO n} {pr : Fin n → List ℤ × List ℤ} {W : ℕ} {x : Fin n → ℝ}
    (hencl : ∀ k, ((boundsAt e pr W k).1 : ℝ) ≤ x k ∧ x k ≤ (boundsAt e pr W k).2) (k : Fin n) :
    |x k| ≤ sizeAt e pr W := by
  set f : Fin n → ℚ := fun k => max (-(boundsAt e pr W k).1) (boundsAt e pr W k).2 with hf
  obtain ⟨-, hge⟩ := foldl_max_ge f (List.finRange n) 0
  have h1 : f k ≤ sizeAt e pr W := hge k (List.mem_finRange k)
  have h2 : ((f k : ℚ) : ℝ) ≤ sizeAt e pr W := by exact_mod_cast h1
  have h3 : (-(boundsAt e pr W k).1 : ℝ) ≤ f k := by
    have := le_max_left (-(boundsAt e pr W k).1) (boundsAt e pr W k).2; exact_mod_cast this
  have h4 : ((boundsAt e pr W k).2 : ℝ) ≤ f k := by
    have := le_max_right (-(boundsAt e pr W k).1) (boundsAt e pr W k).2; exact_mod_cast this
  obtain ⟨hl, hh⟩ := hencl k
  rw [abs_le]; constructor <;> push_cast at h3 <;> linarith

lemma eval_mem_adjoin (p : List ℤ) (ρ : ℝ) : LP.eval ρ p ∈ IntermediateField.adjoin ℚ ({ρ} : Set ℝ) := by
  rw [LP.eval_eq, ← aeval_map_algebraMap ℚ]
  exact IntermediateField.algebra_adjoin_le_adjoin ℚ {ρ} (aeval_mem_adjoin_singleton ℚ ρ)

section Pos

variable {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
  (sd : SpectralData B0) {L : Mat n} {e : EO n} (hgram : Lᵀ * companion B0 * L = e.U) (hU : IsUnitri e.U)

include hskew hup hgram hU in
/-- **The enclosures contain the cleared beacon row.** -/
theorem boundsAt_encl (pr : Fin n → List ℤ × List ℤ) (W : ℕ) (k : Fin n) :
    ((boundsAt e pr W k).1 : ℝ) ≤ xRow pr sd.ρ k ∧ xRow pr sd.ρ k ≤ (boundsAt e pr W k).2 := by
  obtain ⟨hmon, hdeg, hroot, hdom, -, -, -, hρS⟩ :=
    seed_oracle_inputs sd hgram hU (coxP hskew hup hgram hU) (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  obtain ⟨hb1, hb2, -⟩ := Exact.bracket_spec (d := n) (q := 1) one_pos hmon hdeg hroot hdom hρ0 (pow_one _)
    (kW e W) (lo := 0) (hi := rhoS e.U) (by simp; linarith) hρS
  have hbr : rhoBracket e.U (kW e W) =
      Exact.bisect (Exact.rootTest (LinAlg.berk n (reflProd (e.U + e.Uᵀ) simple)) n 1) 0 (rhoS e.U) (kW e W) := rfl
  rw [← hbr] at hb1 hb2
  have h0 : (0 : ℝ) ≤ ((rhoBracket e.U (kW e W)).1 : ℝ) := by exact_mod_cast (rhoBracket_facts e.U _).1
  obtain ⟨eP1, eP2⟩ := boundsP_spec _ _ h0 hb1 hb2.le (pr k).1
  obtain ⟨eQ1, eQ2⟩ := boundsP_spec _ _ h0 hb1 hb2.le (pr k).2
  obtain ⟨t1, t2⟩ := tIv_spec n W
  obtain ⟨m1, m2⟩ := ivMul_spec (tIv n W) _ W t1 t2 eP1 eP2
  simp only [boundsAt, xRow]
  push_cast
  constructor <;> linarith

include hskew hup hgram hU in
lemma absP_eval (p : List ℤ) : LP.eval sd.ρ (absP e.U p) = |LP.eval sd.ρ p| := by
  unfold absP
  rw [sgnR_eq hskew hup sd hgram hU]
  split_ifs with h
  · have hneg : LP.eval sd.ρ p < 0 := by
      rcases lt_trichotomy (LP.eval sd.ρ p) 0 with h' | h' | h'
      · exact h'
      · rw [h', sign_zero] at h; exact absurd h (by decide)
      · rw [sign_pos h'] at h; exact absurd h (by decide)
    rw [lp_eval_scale, abs_of_neg hneg]; push_cast; ring
  · rw [abs_of_nonneg (not_lt.1 fun h' => h (sign_neg h'))]

include hskew hup hgram hU in
lemma firstNZ_spec (P : Fin n → List ℤ) (h : ∃ a, LP.eval sd.ρ (P a) ≠ 0) :
    ∃ i, firstNZ e.U P = some i ∧ LP.eval sd.ρ (P i) ≠ 0 := by
  obtain ⟨a, ha⟩ := h
  cases hf : firstNZ e.U P with
  | some i =>
    refine ⟨i, rfl, ?_⟩
    have := List.find?_some hf
    simp only [bne_iff_ne, ne_eq] at this
    rw [sgnR_eq hskew hup sd hgram hU] at this
    exact sign_ne_zero.1 this
  | none =>
    exfalso
    rw [firstNZ, List.find?_eq_none] at hf
    have := hf a (List.mem_finRange a)
    simp only [bne_iff_ne, ne_eq, not_not] at this
    rw [sgnR_eq hskew hup sd hgram hU] at this
    exact ha (sign_eq_zero_iff.1 this)

include hskew hup hgram hU in
/-- **`pairsOf` succeeds** when the rows `λ₊`, `λ₋` are nonzero at `ρ`. -/
lemma pairsOf_some (hrp : ∃ a, LP.eval sd.ρ (lpRow e a) ≠ 0) (hrm : ∃ a, LP.eval sd.ρ (lmRow e a) ≠ 0) :
    ∃ pr i j, pairsOf e = some pr ∧ firstNZ e.U (lpRow e) = some i ∧ firstNZ e.U (lmRow e) = some j ∧
      LP.eval sd.ρ (lpRow e i) ≠ 0 ∧ LP.eval sd.ρ (lmRow e j) ≠ 0 ∧
      ∀ k, LP.eval sd.ρ (pr k).1 = LP.eval sd.ρ (lpRow e k) * |LP.eval sd.ρ (lmRow e j)| ∧
        LP.eval sd.ρ (pr k).2 = LP.eval sd.ρ (lmRow e k) * |LP.eval sd.ρ (lpRow e i)| := by
  obtain ⟨i, hi, hi0⟩ := firstNZ_spec hskew hup sd hgram hU _ hrp
  obtain ⟨j, hj, hj0⟩ := firstNZ_spec hskew hup sd hgram hU _ hrm
  refine ⟨fun k => (LP.mul (lpRow e k) (absP e.U (lmRow e j)), LP.mul (lmRow e k) (absP e.U (lpRow e i))),
    i, j, ?_, hi, hj, hi0, hj0, fun k => ⟨?_, ?_⟩⟩
  · simp only [pairsOf, hi, hj]
  · simp only; rw [lp_eval_mul, absP_eval hskew hup sd hgram hU]
  · simp only; rw [lp_eval_mul, absP_eval hskew hup sd hgram hU]

include hskew hup hgram hU in
lemma aeval_charpoly_phi : aeval sd.ρ (phiU e.U).charpoly = 0 := by
  have h := sd.isRoot
  rw [← realPoly_charL hskew hup hgram hU, charL, realPoly_berk, Polynomial.IsRoot.def,
    show toReal (phiU e.U) = (phiU e.U).map (Int.castRingHom ℝ) from rfl, Matrix.charpoly_map,
    eval_map] at h
  rw [aeval_def]; exact h

include hskew hup hgram hU in
/-- **The cleared beacon row does not vanish** (`t ∉ ℚ(ρ)`). -/
lemma xRow_ne {pr : Fin n → List ℤ × List ℤ} {i j : Fin n} (hi0 : LP.eval sd.ρ (lpRow e i) ≠ 0)
    (hj0 : LP.eval sd.ρ (lmRow e j) ≠ 0)
    (hpr : ∀ k, LP.eval sd.ρ (pr k).1 = LP.eval sd.ρ (lpRow e k) * |LP.eval sd.ρ (lmRow e j)| ∧
        LP.eval sd.ρ (pr k).2 = LP.eval sd.ρ (lmRow e k) * |LP.eval sd.ρ (lpRow e i)|) :
    xRow pr sd.ρ i ≠ 0 := by
  intro h0
  set K := IntermediateField.adjoin ℚ ({sd.ρ} : Set ℝ)
  have hden : LP.eval sd.ρ (lpRow e i) * |LP.eval sd.ρ (lmRow e j)| ≠ 0 :=
    mul_ne_zero hi0 (abs_ne_zero.2 hj0)
  have ht : tR n = -(LP.eval sd.ρ (lmRow e i) * |LP.eval sd.ρ (lpRow e i)|) /
      (LP.eval sd.ρ (lpRow e i) * |LP.eval sd.ρ (lmRow e j)|) := by
    rw [eq_div_iff hden]
    unfold xRow at h0
    rw [(hpr i).1, (hpr i).2] at h0
    linarith
  have habs : ∀ y ∈ K, |y| ∈ K := fun y hy => by
    rcases abs_choice y with h | h <;> rw [h]
    · exact hy
    · exact K.neg_mem hy
  have hmem : tR n ∈ K := by
    rw [ht]
    refine K.div_mem (K.neg_mem (K.mul_mem (eval_mem_adjoin _ _) (habs _ (eval_mem_adjoin _ _))))
      (K.mul_mem (eval_mem_adjoin _ _) (habs _ (eval_mem_adjoin _ _)))
  apply UserImpl.sageS_sq_not_mem (phiU e.U) (aeval_charpoly_phi hskew hup sd hgram hU)
  rw [UserImpl.sageS_sq]
  exact hmem

include hskew hup hgram hU in
/-- **Liouville for the cleared beacon row** (`kron_liouville`). -/
lemma xRow_liouville (pr : Fin n → List ℤ × List ℤ) (k : Fin n) (hk : xRow pr sd.ρ k ≠ 0) :
    1 ≤ |xRow pr sd.ρ k| * (xTot e pr : ℝ) ^ (n * (n + 1) - 1) := by
  set F : ℤ[X] := LP.toPoly (pr k).1 with hFdef
  set G : ℤ[X] := LP.toPoly (pr k).2 with hGdef
  have hF : eval sd.ρ (F.map (algebraMap ℤ ℝ)) = LP.eval sd.ρ (pr k).1 := by
    rw [eval_map_algebraMap, LP.eval_eq]
  have hG : eval sd.ρ (G.map (algebraMap ℤ ℝ)) = LP.eval sd.ρ (pr k).2 := by
    rw [eval_map_algebraMap, LP.eval_eq]
  have hρ : ((phiU e.U).charpoly.map (algebraMap ℤ ℝ)).IsRoot sd.ρ := by
    rw [IsRoot, eval_map_algebraMap]; exact aeval_charpoly_phi hskew hup sd hgram hU
  set S : ℝ := (rowS (phiU e.U) : ℝ) with hS
  have hS1 : (1 : ℝ) ≤ S := by
    have := one_le_rhoS e.U; unfold rhoS at this; rw [hS]; exact_mod_cast this
  have hrow : ∀ i, ∑ j, (|(phiU e.U) i j| : ℝ) ≤ S := fun i => by
    have := rowsum_le_rowS (phiU e.U) i; rw [hS]; linarith
  have hX1 : (1 : ℝ) ≤ xTot e pr := by
    have : 1 ≤ xTot e pr := by unfold xTot; omega
    exact_mod_cast this
  have hpol : ∀ (p : List ℤ) (l : ℂ), ‖l‖ ≤ S →
      ‖eval l ((LP.toPoly p).map (algebraMap ℤ ℂ))‖ ≤ (cPol (rowS (phiU e.U)) p : ℝ) := by
    intro p l hl
    refine (Exact.norm_aeval_le _ hS1 hl).trans ?_
    rw [cPol_cast, ← hS]
    have h1 := Exact.norm1_toPoly_le p
    have h2 : S ^ (LP.toPoly p).natDegree ≤ S ^ p.length := pow_le_pow_right₀ hS1 (Exact.natDegree_toPoly_le p)
    have h3 : (0 : ℝ) ≤ Exact.lnorm p := by exact_mod_cast lnorm_nonneg p
    have h4 : (0 : ℝ) ≤ Exact.norm1 (LP.toPoly p) := by unfold Exact.norm1; positivity
    calc Exact.norm1 (LP.toPoly p) * S ^ (LP.toPoly p).natDegree ≤ (Exact.lnorm p : ℝ) * S ^ p.length :=
          mul_le_mul h1 h2 (by positivity) h3
      _ ≤ (Exact.lnorm p : ℝ) * (p.length + 1) * S ^ p.length := by
          have hl0 : (0 : ℝ) ≤ p.length := by positivity
          have hS0 : (0 : ℝ) ≤ S := by linarith
          nlinarith [mul_nonneg h3 (pow_nonneg hS0 p.length)]
  have hX : ∀ l ω : ℂ, ((phiU e.U).charpoly.map (algebraMap ℤ ℂ)).IsRoot l → ω ^ (n + 1) = 2 →
      ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (G.map (algebraMap ℤ ℂ))‖ ≤ xTot e pr := by
    intro l ω hl hω
    have hlS : ‖l‖ ≤ S := by
      apply eigenvalue_norm_le (phiU e.U) hrow
      rw [mem_roots ((Matrix.charpoly_monic _).map _).ne_zero]; exact hl
    have hω2 : ‖ω‖ ≤ 2 := by
      by_contra hc; push Not at hc
      have h1 : ‖ω‖ ^ (n + 1) = 2 := by rw [← norm_pow, hω]; simp
      have h2 : (2 : ℝ) ^ (n + 1) < ‖ω‖ ^ (n + 1) := pow_lt_pow_left₀ hc (by norm_num) (by omega)
      have h3 : (2 : ℝ) ≤ 2 ^ (n + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hFl := hpol (pr k).1 l hlS
    have hGl := hpol (pr k).2 l hlS
    have hsum : (2 * (cPol (rowS (phiU e.U)) (pr k).1 : ℝ) + cPol (rowS (phiU e.U)) (pr k).2) ≤ xTot e pr := by
      have := Finset.single_le_sum (f := fun j => (2 * cPol (rowS (phiU e.U)) (pr j).1 +
        cPol (rowS (phiU e.U)) (pr j).2 : ℕ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      unfold xTot
      have h' : ((2 * cPol (rowS (phiU e.U)) (pr k).1 + cPol (rowS (phiU e.U)) (pr k).2 : ℕ) : ℝ) ≤
          ((∑ j, (2 * cPol (rowS (phiU e.U)) (pr j).1 + cPol (rowS (phiU e.U)) (pr j).2) : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h' ⊢
      linarith
    calc ‖ω * eval l (F.map (algebraMap ℤ ℂ)) + eval l (G.map (algebraMap ℤ ℂ))‖
        ≤ ‖ω‖ * ‖eval l (F.map (algebraMap ℤ ℂ))‖ + ‖eval l (G.map (algebraMap ℤ ℂ))‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * (cPol (rowS (phiU e.U)) (pr k).1 : ℝ) + cPol (rowS (phiU e.U)) (pr k).2 := by
          gcongr
      _ ≤ xTot e pr := hsum
  have key := kron_liouville (phiU e.U) F G n hρ (tR_pow n) (by rw [hF, hG]; exact hk) hX1 hX
  rw [hF, hG] at key
  exact key

include hskew hup hgram hU in
/-- **A trial at precision `W ≥ wNeed` succeeds.** -/
lemma hTry_isSome (pr : Fin n → List ℤ × List ℤ) (k0 : Fin n) (hk0 : xRow pr sd.ρ k0 ≠ 0) (bits W : ℕ)
    (hW : wNeed e pr bits ≤ W) : (hTry e pr bits W).isSome := by
  set N := n * (n + 1)
  have hencl := boundsAt_encl hskew hup sd hgram hU pr W
  have hL := xRow_liouville hskew hup sd hgram hU pr k0 hk0
  have hX1 : (1 : ℝ) ≤ xTot e pr := by
    have : 1 ≤ xTot e pr := by unfold xTot; omega
    exact_mod_cast this
  have hXpos : (0 : ℝ) < (xTot e pr : ℝ) ^ (N - 1) := by positivity
  have hsz := sizeAt_ge hencl k0
  -- the precision suffices
  have hnat : 4 * 2 ^ bits * cTot e pr * xTot e pr ^ (N - 1) ≤ 2 ^ W := by
    have h1 : cTot e pr ≤ 2 ^ Nat.size (cTot e pr) := (Nat.lt_size_self _).le
    have h2 : xTot e pr ^ (N - 1) ≤ 2 ^ (N * Nat.size (xTot e pr)) := by
      calc xTot e pr ^ (N - 1) ≤ xTot e pr ^ N := Nat.pow_le_pow_right (by unfold xTot; omega) (by omega)
        _ ≤ (2 ^ Nat.size (xTot e pr)) ^ N := Nat.pow_le_pow_left (Nat.lt_size_self _).le N
        _ = 2 ^ (N * Nat.size (xTot e pr)) := by rw [← pow_mul, mul_comm]
    calc 4 * 2 ^ bits * cTot e pr * xTot e pr ^ (N - 1)
        ≤ 2 ^ 2 * 2 ^ bits * 2 ^ Nat.size (cTot e pr) * 2 ^ (N * Nat.size (xTot e pr)) := by
          gcongr; norm_num
      _ = 2 ^ wNeed e pr bits := by unfold wNeed; rw [pow_add, pow_add, pow_add]; ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  have hreal : (4 * 2 ^ bits * cTot e pr : ℝ) / 2 ^ W ≤ |xRow pr sd.ρ k0| := by
    have hnatR : ((4 * 2 ^ bits * cTot e pr * xTot e pr ^ (N - 1) : ℕ) : ℝ) ≤ ((2 ^ W : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hnatR
    rw [div_le_iff₀ (by positivity)]
    have hc0 : (0 : ℝ) ≤ 4 * 2 ^ bits * (cTot e pr : ℝ) := by positivity
    calc (4 * 2 ^ bits * cTot e pr : ℝ)
        ≤ 4 * 2 ^ bits * cTot e pr * (|xRow pr sd.ρ k0| * (xTot e pr : ℝ) ^ (N - 1)) :=
          le_mul_of_one_le_right hc0 hL
      _ = |xRow pr sd.ρ k0| * (4 * 2 ^ bits * cTot e pr * (xTot e pr : ℝ) ^ (N - 1)) := by ring
      _ ≤ |xRow pr sd.ρ k0| * 2 ^ W := mul_le_mul_of_nonneg_left hnatR (abs_nonneg _)
  have hsize0 : (0 : ℝ) < sizeAt e pr W := lt_of_lt_of_le (abs_pos.2 hk0) hsz
  unfold hTry
  dsimp only
  rw [if_pos]
  · rfl
  refine ⟨fun h => by rw [h] at hsize0; simp at hsize0, fun k => ?_⟩
  have hw := boundsAt_width e pr W k
  have : ((4 * 2 ^ bits * ((boundsAt e pr W k).2 - (boundsAt e pr W k).1) : ℚ) : ℝ) ≤ sizeAt e pr W := by
    push_cast
    calc (4 : ℝ) * 2 ^ bits * (((boundsAt e pr W k).2 : ℝ) - (boundsAt e pr W k).1)
        ≤ 4 * 2 ^ bits * ((cTot e pr : ℝ) / 2 ^ W) := by gcongr
      _ = (4 * 2 ^ bits * cTot e pr : ℝ) / 2 ^ W := by ring
      _ ≤ |xRow pr sd.ρ k0| := hreal
      _ ≤ sizeAt e pr W := hsz
  exact_mod_cast this

lemma hLoop_isSome {e : EO n} {pr : Fin n → List ℤ × List ℤ} {bits Wmin : ℕ}
    (hok : ∀ W, Wmin ≤ W → (hTry e pr bits W).isSome) :
    ∀ (F W : ℕ), Wmin ≤ W * 2 ^ F → (hLoop e pr bits (F + 1) W).isSome := by
  intro F
  induction F with
  | zero =>
    intro W hW
    simp only [pow_zero, mul_one] at hW
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hok W hW)
    simp [hLoop, hw]
  | succ F ih =>
    intro W hW
    simp only [hLoop]
    split
    · simp
    · exact ih (2 * W) (by rw [pow_succ] at hW; linarith)

include hskew hup hgram hU in
/-- **`_heights` returns at a positive instance**, with the specification of the accepted trial. -/
theorem heightsD_spec (hrp : ∃ a, LP.eval sd.ρ (lpRow e a) ≠ 0) (hrm : ∃ a, LP.eval sd.ρ (lmRow e a) ≠ 0)
    (bits : ℕ) : ∃ (w : Fin n → ℤ) (pr : Fin n → List ℤ × List ℤ) (size : ℝ), pairsOf e = some pr ∧
      heightsD e bits = some w ∧ 0 < size ∧ (∀ k, |xRow pr sd.ρ k| ≤ size) ∧
      (∃ j, size ≤ |xRow pr sd.ρ j| + size / (4 * 2 ^ bits)) ∧
      ∀ k, |(w k : ℝ) - 2 ^ bits * xRow pr sd.ρ k / size| ≤ 3 / 4 := by
  obtain ⟨pr, i, j, hpr, -, -, hi0, hj0, hev⟩ := pairsOf_some hskew hup sd hgram hU hrp hrm
  have hx0 := xRow_ne hskew hup sd hgram hU hi0 hj0 hev
  have hok : ∀ W, wNeed e pr bits ≤ W → (hTry e pr bits W).isSome :=
    fun W hW => hTry_isSome hskew hup sd hgram hU pr i hx0 bits W hW
  have hfuel : hFuel e bits = Nat.size (wNeed e pr bits) + 1 := by simp [hFuel, hpr]
  have hsome := hLoop_isSome hok (Nat.size (wNeed e pr bits)) (bits + 8) (by
    have := Nat.lt_size_self (wNeed e pr bits)
    calc wNeed e pr bits ≤ 2 ^ Nat.size (wNeed e pr bits) := this.le
      _ ≤ (bits + 8) * 2 ^ Nat.size (wNeed e pr bits) := Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨W', hW'⟩ := hLoop_some _ _ hw
  obtain ⟨h1, h2, h3, h4⟩ := hTry_spec (fun k => boundsAt_encl hskew hup sd hgram hU pr W' k) hW'
  refine ⟨w, pr, sizeAt e pr W', hpr, ?_, h1, h2, h3, h4⟩
  simp only [heightsD, hpr, hfuel]
  exact hw

end Pos

end QuiverMutation.Dyadic
