import QuiverMutation.SimpleDesc.EvictBitsOrcBFinal

/-!
# LEVICT bit costs: the instrumented decision of "large" records `≤ 2^(10000·bitE)` (headline)

**`mx_largeCB`**: at a step-5 call of a reachable state on an affine block, every operand bound recorded by
`largeCB` (`toC_largeCB`: the costed `largeC` with operand bounds) is `≤ 2^(10000·(size s + n²Z²))`: the model
coordinates and `Σ λ²` (a-priori bound `largeQX`, `tot_le`), `256 m L²` (`largeLX_le`), and in the fallback the
solver (`mx_gsolveF`) and `Σ p_a w_a` with its prefix sums (`evBits_cnorm`, `gsolve_out`).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord

variable {n : ℕ}

lemma hq_int (z : ℤ) : (hq (z : ℚ) : ℤ) = |z| + 1 := by simp [hq, Int.natCast_natAbs]

lemma sumL_mul_le {Cl : List (Fin n)} {d pv : Vec n} (hd : ∀ l, |d l| ≤ 6) :
    |(Cl.map fun l => d l * pv l).sum| ≤ 6 * (nrmL Cl pv : ℤ) := by
  induction Cl with
  | nil => simp [nrmL]
  | cons a l ih =>
    have e : (nrmL (a :: l) pv : ℤ) = |pv a| + nrmL l pv := by
      simp only [nrmL, List.map_cons, List.sum_cons, Nat.cast_add, Int.natCast_natAbs]
    simp only [List.map_cons, List.sum_cons]; rw [e]
    have h1 := abs_add_le (d a * pv a) (l.map fun l => d l * pv l).sum
    have h2 : |d a * pv a| ≤ 6 * |pv a| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hd a) (abs_nonneg _)
    linarith

lemma largeLX_le {Λ : ℤ} (hΛ : 2 ≤ Λ) {Cl : List (Fin n)} {Lz : ℤ} (hlen : (Cl.length : ℤ) ≤ Λ)
    (hL : |Lz| ≤ Λ ^ 383) : (largeLX Cl Lz : ℤ) ≤ Λ ^ 790 := by
  have e : (256 * (Cl.length : ℚ) * (Lz : ℚ) ^ 2) = ((256 * (Cl.length : ℤ) * Lz ^ 2 : ℤ) : ℚ) := by push_cast; ring
  unfold largeLX
  push_cast
  rw [e, hq_int]
  have hz : |256 * (Cl.length : ℤ) * Lz ^ 2| = 256 * Cl.length * |Lz| ^ 2 := by
    rw [abs_mul, abs_mul, abs_pow]; simp
  rw [hz]
  have h0 : (0 : ℤ) ≤ Cl.length := by positivity
  have hL2 : |Lz| ^ 2 ≤ Λ ^ 766 := by
    calc |Lz| ^ 2 ≤ (Λ ^ 383) ^ 2 := by gcongr
      _ = Λ ^ 766 := by ring
  have h256 : (256 : ℤ) ≤ Λ ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 8)
  have h1 : 256 * (Cl.length : ℤ) * |Lz| ^ 2 ≤ Λ ^ 8 * Λ * Λ ^ 766 :=
    mul_le_mul (mul_le_mul h256 hlen h0 (by positivity)) hL2 (by positivity) (by positivity)
  have e2 : Λ ^ 8 * Λ * Λ ^ 766 = Λ ^ 775 := by ring
  have h3 : (3 : ℤ) * Λ ^ 775 ≤ Λ ^ 790 := by
    have : (3 : ℤ) * Λ ^ 775 ≤ Λ ^ 15 * Λ ^ 775 :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΛ 15)) (by positivity)
    have e3 : Λ ^ 15 * Λ ^ 775 = Λ ^ 790 := by ring
    linarith
  have h4 : (1 : ℤ) ≤ Λ ^ 775 := one_le_pow₀ (by linarith)
  linarith

lemma gsolve_out {k₀ : ℕ} {M₀ : Fin k₀ → Fin k₀ → ℚ} {r₀ : Fin k₀ → ℚ} {B : ℤ}
    (hS : ∀ (k' : ℕ) (M : Fin (k' + 1) → Fin (k' + 1) → ℚ) (r : Fin (k' + 1) → ℚ), GLevel M₀ r₀ (k' + 1) M r →
      (∃ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i) ∧
      ∀ i, (List.finRange (k' + 1)).find? (fun i => M i 0 ≠ 0) = some i → StepB M r i B) :
    ∀ a, RatB (Affine.gsolve k₀ M₀ r₀ a) B := by
  cases k₀ with
  | zero => intro a; exact a.elim0
  | succ k' =>
    intro a
    obtain ⟨⟨i, hi⟩, h⟩ := hS k' M₀ r₀ GLevel.refl
    exact (h i hi).2.2.2.2.2.2 a

section Call

variable {s Z : ℕ} {U : Mat n} (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) {h₀ : Vec n}
  (hZ : ∀ j, |h₀ j| < 2 ^ Z) {F : EvFuel}
include hU hs hZ

variable {τ : ℕ} {c : Ctx n} (hR : ReachEv F U h₀ τ c.E c.h) {x : Fin n}
  (hc : choosePair c.E c.h = some (x, c.y)) {A : Finset (Fin n)} {b : Vec n} (hgi : GI c A b) {j : Fin n}
  (hj : j ∈ A) {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
  (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv) (hP : ∀ V B, StP c V B W)
include hR hc hgi hj hB hP

/-- The level of the comparison: `|L| ≤ lamE^383`. -/
lemma lz_le : |(-((Cl.map fun l => Ctx.marks (Phase.comp c.G A j) b l * pv l).sum))| ≤ lamE s n Z ^ 383 := by
  obtain ⟨hmag, -, -, hL2, -⟩ := call_mag hU hs hZ hR hc hgi hB hP rfl
  have h1 := sumL_mul_le (Cl := Cl) (pv := pv) (d := Ctx.marks (Phase.comp c.G A j) b) fun l => by
    have := marks_range hgi.range (Phase.comp c.G A j) l
    rw [abs_of_nonneg this.1]; exact this.2
  have h2 : ((nrmL Cl pv : ℕ) : ℤ) ≤ lamE s n Z ^ 380 := le_trans (Nat.cast_le.2 (by omega)) hmag
  have h8 : (6 : ℤ) * lamE s n Z ^ 380 ≤ lamE s n Z ^ 383 := by
    have : (6 : ℤ) * lamE s n Z ^ 380 ≤ lamE s n Z ^ 3 * lamE s n Z ^ 380 :=
      mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 3)) (by positivity)
    have e : lamE s n Z ^ 3 * lamE s n Z ^ 380 = lamE s n Z ^ 383 := by ring
    linarith
  rw [abs_neg]; linarith

/-- The fallback comparison `256 m L² < Σ_a p_a w_a` (with prefix sums) records `≤ lamE^2100`. -/
lemma largeWX_le (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (Fl : List (Fin n))
    (hF : Fl = c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) (w : Fin Fl.length → ℚ)
    (hw : w = Affine.gsolve Fl.length (fun a a' => (c.G (Fl.get a) (Fl.get a') : ℚ))
      (fun a => (pv (Fl.get a) : ℚ))) :
    (largeWX Cl (-((Cl.map fun l => Ctx.marks (Phase.comp c.G A j) b l * pv l).sum))
      (fun a => (pv (Fl.get a) : ℚ)) w : ℤ) ≤ lamE s n Z ^ 2100 := by
  obtain ⟨hmag, hpvK, hlen, hL2, hn, hZ1, hK0, hKl, hnL, -⟩ := call_mag hU hs hZ hR hc hgi hB hP rfl
  have hLz := lz_le hU hs hZ hR hc hgi hj hB hP
  have hcn := (evBits_cnorm hU hs hZ hR hc (hP W ∅) hgi hj haff rfl rfl).1
  have hsol : ∀ a, RatB (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a) (bitV s n Z) :=
    gsolve_out fun k' M r hl => evBits_solve hU hs hZ hR hc (hP W ∅) hgi hj haff rfl rfl hl
  subst hF
  have hpvF : (fun a => (pv ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℚ)) =
      fun a => ((c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℤ) : ℚ) :=
    funext fun a => by rw [hB.pv _ (mem_delList.1 (List.get_mem _ a)).1]
  rw [hpvF] at hw ⊢
  have hwF : w = c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W := hw
  subst hwF
  unfold largeWX
  have hlen' : (Cl.length : ℤ) ≤ lamE s n Z := le_trans (by exact_mod_cast hlen) hnL
  have h1 := largeLX_le hL2 hlen' hLz
  have hKK : ctxKval s n Z ^ 2 ≤ lamE s n Z ^ 366 := by
    calc ctxKval s n Z ^ 2 ≤ (lamE s n Z ^ 183) ^ 2 := by gcongr
      _ = lamE s n Z ^ 366 := by ring
  have hK2000 : lamE s n Z ^ 366 + 1 ≤ lamE s n Z ^ 2000 := by
    have : lamE s n Z ^ 366 * 2 ≤ lamE s n Z ^ 366 * lamE s n Z ^ 1634 :=
      mul_le_mul_of_nonneg_left (le_trans hL2 (le_self_pow₀ (by linarith) (by norm_num))) (by positivity)
    have e : lamE s n Z ^ 366 * lamE s n Z ^ 1634 = lamE s n Z ^ 2000 := by ring
    have : (1 : ℤ) ≤ lamE s n Z ^ 366 := one_le_pow₀ (by linarith)
    linarith
  have hS : ((∑ a, (hq ((c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℤ) : ℚ) +
      hq (c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a) +
      hq (((c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℤ) : ℚ) *
        c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a) +
      hq (∑ a' ∈ univ.filter (fun a' : Fin (c.delList (Phase.comp c.G A j)
          (Ctx.marks (Phase.comp c.G A j) b)).length => a'.val ≤ a.val),
        ((c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a') : ℤ) : ℚ) *
          c.foldW (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) W a')) : ℕ) : ℤ) ≤
      n * (7 * lamE s n Z ^ 2000) := by
    refine le_trans (sum_fin_le (B := 7 * lamE s n Z ^ 2000) fun a => ?_) ?_
    · have t1 : (hq ((c.p W ((c.delList (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)).get a) : ℤ) : ℚ) : ℤ)
          ≤ lamE s n Z ^ 2000 := by
        rw [hq_int]
        have := hpvK _ (mem_delList.1 (List.get_mem _ a)).1
        rw [hB.pv _ (mem_delList.1 (List.get_mem _ a)).1] at this
        linarith
      have t2 := hq_le (hsol a)
      obtain ⟨u1, u2, -⟩ := hcn {a}
      rw [Finset.sum_singleton] at u1 u2
      obtain ⟨v1, v2, -⟩ := hcn (univ.filter (fun a' : Fin (c.delList (Phase.comp c.G A j)
          (Ctx.marks (Phase.comp c.G A j) b)).length => a'.val ≤ a.val))
      have t3 := hq_le (B := bitV s n Z) ⟨u1, u2⟩
      have t4 := hq_le (B := bitV s n Z) ⟨v1, v2⟩
      rw [bitV_eq] at t2 t3 t4
      push_cast; linarith
    · have := delList_length_le c (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by positivity)
  have h7 : (n : ℤ) * (7 * lamE s n Z ^ 2000) ≤ lamE s n Z ^ 2099 := by
    have h8 : (8 : ℤ) ≤ lamE s n Z ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL2 3)
    have : (n : ℤ) * (7 * lamE s n Z ^ 2000) ≤ lamE s n Z * (lamE s n Z ^ 3 * lamE s n Z ^ 2000) :=
      mul_le_mul hnL (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity) (by linarith)
    have e : lamE s n Z * (lamE s n Z ^ 3 * lamE s n Z ^ 2000) = lamE s n Z ^ 2004 := by ring
    have : lamE s n Z ^ 2004 ≤ lamE s n Z ^ 2099 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have h9 : lamE s n Z ^ 790 + lamE s n Z ^ 2099 ≤ lamE s n Z ^ 2100 := by
    have a1 : lamE s n Z ^ 790 ≤ lamE s n Z ^ 2099 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : 2 * lamE s n Z ^ 2099 ≤ lamE s n Z * lamE s n Z ^ 2099 :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    have e : lamE s n Z * lamE s n Z ^ 2099 = lamE s n Z ^ 2100 := by ring
    linarith
  push_cast at h1 hS ⊢
  linarith

/-- **`largeCXB`** records `≤ 2^(10000·bitE)`. -/
theorem mx_largeCXB (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) (d₀ : Fin n) :
    (largeCXB c (Phase.comp c.G A j) b Cl nb pv d₀).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  obtain ⟨hmag, hpvK, hlen, hL2, hn, hZ1, hK0, hKl, hnL, hK⟩ := call_mag hU hs hZ hR hc hgi hB hP rfl
  have hI : ∀ a, a ≤ c.cmag + nrmZ b + nrmL Cl pv + nrmZ W + (c.ht W).natAbs + Cl.length →
      opX a ≤ 2 ^ (10000 * bitE s n Z) := fun a ha =>
    opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 ha) hmag)
  have hcm := n_le_cmag c
  have hLz := lz_le hU hs hZ hR hc hgi hj hB hP
  have hlen' : (Cl.length : ℤ) ≤ lamE s n Z := le_trans (by exact_mod_cast hlen) hnL
  have hLX := largeLX_le hL2 hlen' hLz
  have hQ : ∀ {J : Type} [Fintype J] (π : J → Fin n), Fintype.card J = (Phase.comp c.G A j).card →
      (∀ i, π i ∈ Phase.comp c.G A j) →
      largeQX Cl.length (fun i => pv (π i)) + largeLX Cl (-((Cl.map fun l => Ctx.marks (Phase.comp c.G A j) b l *
        pv l).sum)) ≤ 2 ^ (10000 * bitE s n Z) := fun π hJ hπ => by
    have h1 := (tot_le hU hs hZ hR hc hgi hj hB hP rfl π hJ hπ (m := Cl.length) (by omega)).2.2.2.2
    refine toV hL2 (k := 6101) (by norm_num) ?_
    have a1 : lamE s n Z ^ 790 ≤ lamE s n Z ^ 6100 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have a2 : 2 * lamE s n Z ^ 6100 ≤ lamE s n Z * lamE s n Z ^ 6100 :=
      mul_le_mul_of_nonneg_right hL2 (by positivity)
    have e : lamE s n Z * lamE s n Z ^ 6100 = lamE s n Z ^ 6101 := by ring
    push_cast; linarith
  have hdel := delL_eq (c := c) hB.nodup hB.mem (Ctx.marks (Phase.comp c.G A j) b)
  unfold largeCXB
  simp only [BC.mx_bind, mx_btick]
  refine max_le (hI _ (by omega)) ?_
  by_cases h1 : IdAt c (Phase.comp c.G A j) b Cl nb d₀
      ((leastPos (fun l => Ctx.marks (Phase.comp c.G A j) b l = 1) Cl).getD c.y)
  · rw [if_pos h1]
    simp only [BC.mx_bind, mx_btick, BC.mx_pure]
    exact max_le (hQ _ h1.1.1 fun i => (h1.1.2 i).2.1) (Nat.zero_le _)
  · rw [if_neg h1]
    simp only [BC.mx_bind, mx_btick]
    refine max_le (hI _ (by omega)) ?_
    by_cases h2 : IdDt c (Phase.comp c.G A j) b Cl nb d₀
        ((leastPos (fun l => Ctx.marks (Phase.comp c.G A j) b l = 1) Cl).getD c.y)
    · rw [if_pos h2]
      simp only [BC.mx_bind, mx_btick, BC.mx_pure]
      exact max_le (hQ _ h2.1.1 fun i => (h2.1.2 i).2.1) (Nat.zero_le _)
    · rw [if_neg h2]
      simp only [BC.mx_bind, mx_btick, BC.mx_pure]
      refine max_le (hI _ (by omega)) (max_le ?_ (max_le ?_ (Nat.zero_le _)))
      · exact toV hL2 (k := 2020) (by norm_num) (mx_gsolveF hU hs hZ hR hc hgi hj hB hP rfl haff _ hdel)
      · exact toV hL2 (k := 2100) (by norm_num)
          (largeWX_le hU hs hZ hR hc hgi hj hB hP haff _ hdel _ (val_gsolveBO _ _ _))

end Call

/-- **Bits of the instrumented decision of "large"** (`LEVICT-PROOF.md` §8.2): at a step-5 call of a reachable
state on an affine block (`haff`), every operand bound recorded by `largeCB` is `≤ 2^(10000·(size s + n²Z²))`.
(`hn`, `hZ1`, `hc`, `hFc`, `hFc'`, `hFpd` are not needed.) -/
theorem mx_largeCB {s Z : ℕ} {U : Mat n} {h₀ : Vec n} {F : EvFuel} {τ : ℕ} {c : Ctx n} {x : Fin n}
    {A : Finset (Fin n)} {b : Vec n} {j : Fin n} {W pv : Vec n} {Cl : List (Fin n)} {nb : Fin n → List (Fin n)}
    (hU : ∀ i, U i i = 1) (hs : ∀ i j, |U i j| ≤ (s : ℤ)) (hZ : ∀ j, |h₀ j| < 2 ^ Z) (_hn : 1 ≤ n)
    (_hZ1 : 1 ≤ Z) (hR : ReachEv F U h₀ τ c.E c.h) (hcp : choosePair c.E c.h = some (x, c.y)) (_hc : CtxOK c)
    (hgi : GI c A b) (hj : j ∈ A) (hB : BlkOK c (Phase.comp c.G A j) W Cl nb pv)
    (hP : ∀ (V : Vec n) (B : Finset (Fin n)), StP c V B W) (_hFc : F.corr ≤ 96 * n ^ 2 + 1)
    (_hFc' : 96 * n ^ 2 < F.corr) (_hFpd : 4 * n ^ 2 < F.pd) (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    (largeCB c (Phase.comp c.G A j) b W Cl nb pv).mx ≤ 2 ^ (10000 * bitE s n Z) := by
  have hB' := reorderL_blk hB b
  obtain ⟨hmag, -, -, hL2, -⟩ := call_mag hU hs hZ hR hcp hgi hB hP rfl
  have hcm := n_le_cmag c
  unfold largeCB
  simp only [BC.mx_bind, mx_btick]
  exact max_le (opX_le_V hL2 (k := 380) (by norm_num) (le_trans (Nat.cast_le.2 (by omega)) hmag))
    (mx_largeCXB hU hs hZ hR hcp hgi hj hB' hP haff _)

end QuiverMutation.SimpleDesc.EvictSort5
