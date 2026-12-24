import QuiverMutation.SimpleDesc.PhaseBitsCorr

/-!
# LEVICT bit sizes, part 2: the affine operation from a LEVICT state (`LEVICT-PROOF.md` §8.2; PHASE-PROOF §4, §11)

PBITS' fold lemmas (`PhaseBitsFold.lean`, `PhaseBitsCorr.lean`) are stated for `AffSit`, whose situation contains
PHASE's phase invariant `TP c W₀ A W`. Of `TP` they only use (through `AffSit.tp` = `CtxK.tp`) that the total is
nonnegative and passed its last height check (`W ≥ 0`, `31H < 32 h(W)`). In LEVICT the affine operation of step 5
starts from such a state (the entrant's checked firing), but not from a PHASE phase state. So here:

* `StP c W₀ A W`: `W ≥ 0 ∧ 31H < 32·h(W)` (the arguments `W₀`, `A` are unused; they keep the tuple shape of
  `AffSit.sit`, so that PBITS' proofs apply verbatim);
* `CtxK.stp`: the conclusions of `CtxK.tp` from `StP` (`W ≥ 0`, `32‖W‖₁ < H`, `1 + ‖W‖₁ ≤ K`, `|p_j| ≤ K²`,
  `0 < h(W) ≤ K`), and `CtxK.fire_stp` (a firing from such a state, `CtxK.fire_tp`);
* `AffSitE` (= `AffSit` with `StP` in place of `TP`) and verbatim copies of `AffSit.tp/d_range/G_le/inj/foldN_le/
  lev_le/fold_w/fold_t/fold_corr/fold_end` for it (the proofs are PBITS', only `AffSitE.tp` changes).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite Affine

variable {n : ℕ}

/-- **A state of a LEVICT call** (the facts of `TP` that the bit bounds use): `W ≥ 0` and the last height check
passed. The arguments `W₀`, `A` are unused (they keep the shape of PBITS' `TP c W₀ A W`). -/
def StP (c : Ctx n) (_W₀ : Vec n) (_A : Finset (Fin n)) (W : Vec n) : Prop :=
  (∀ l, 0 ≤ W l) ∧ 31 * c.H < 32 * c.ht W

lemma StP.nrm_lt {c : Ctx n} (hc : CtxOK c) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W) :
    32 * nrm W < c.H := by
  have h1 := sum_abs_le_dot hc hP.1
  have h2 := hP.2
  have : c.ht W = c.H - c.h ⬝ᵥ W := rfl
  unfold nrm; omega

/-- **A state of a LEVICT call** (`StP`): `W ≥ 0`, `32‖W‖₁ < H`, `1 + ‖W‖₁ ≤ K`, `|p_j| ≤ K²`, `0 < h(W) ≤ K`. -/
theorem CtxK.stp {c : Ctx n} {K : ℤ} (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W) :
    (∀ l, 0 ≤ W l) ∧ 32 * nrm W < c.H ∧ 1 + nrm W ≤ K ∧ (∀ j, |c.p W j| ≤ K ^ 2) ∧ 0 < c.ht W ∧
      c.ht W ≤ K := by
  have h1 := hP.nrm_lt hc.ok
  have hH : c.H ≤ K := hc.h c.y
  have hHp := hc.ok.Hpos
  have hn1 : 1 + nrm W ≤ K := by omega
  refine ⟨hP.1, h1, hn1, fun j => ?_, ?_, le_trans (Phase.ht_le hc.ok hP.1) hH⟩
  · calc |c.p W j| ≤ K * (1 + nrm W) := hc.p_le W j
      _ ≤ K * K := mul_le_mul_of_nonneg_left hn1 (by linarith [hc.two])
      _ = K ^ 2 := by ring
  · have := hP.2; omega

/-- **A firing from a state of a LEVICT call** (also a final failing one): amount `≤ K²`, `1 + ‖W'‖₁ ≤ K³`, new
pairings and the tested signed height `≤ K⁴`. -/
theorem CtxK.fire_stp {c : Ctx n} {K : ℤ} (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)}
    (hP : StP c W₀ A W) (i : Fin n) :
    |c.p W i| ≤ K ^ 2 ∧ 1 + nrm (c.fire W i) ≤ K ^ 3 ∧ (∀ j, |c.p (c.fire W i) j| ≤ K ^ 4) ∧
      |c.ht (c.fire W i)| ≤ K ^ 4 := by
  obtain ⟨-, -, hn1, hp, -, -⟩ := hc.stp hP
  have hK := hc.two
  have hf := nrm_fire c W i
  have hpi := hp i
  have hn3 : 1 + nrm (c.fire W i) ≤ K ^ 3 := by nlinarith
  have hK0 : 0 ≤ K := by linarith
  refine ⟨hpi, hn3, fun j => ?_, ?_⟩
  · calc |c.p (c.fire W i) j| ≤ K * (1 + nrm (c.fire W i)) := hc.p_le _ j
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left hn3 hK0
      _ = K ^ 4 := by ring
  · calc |c.ht (c.fire W i)| ≤ K * (1 + nrm (c.fire W i)) := hc.ht_le _
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left hn3 hK0
      _ = K ^ 4 := by ring

/-! ### The affine fallback -/

/-- **The fallback from a LEVICT state** (copy of `CtxK.fallback` with `StP` for `TP`): `β = e_i + k d`, `k = ⌊(h(Y) − 2h_i)/(2g)⌋`, `a = (Y, β)` from a state of a call, with marks
`0 ≤ d ≤ 6`: all intermediate values and the tested values are bounded. -/
theorem CtxK.fallbackS {c : Ctx n} {K : ℤ} (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} (hP : StP c W₀ A W)
    {J : Finset (Fin n)} {d : Vec n} (hd : Range6 d) (i : Fin n) {g k a : ℤ} {β : Vec n}
    (hg : g = ∑ l ∈ J, d l * c.h l) (hk : k = (c.ht W - 2 * c.h i) / (2 * g)) (hβ : β = ev i + k • d)
    (ha : a = ∑ l, β l * c.p W l) :
    |g| ≤ 6 * n * K ∧ |c.ht W - 2 * c.h i| ≤ 3 * K ∧ |k| ≤ 3 * K ∧ nrm β ≤ 19 * n * K ∧
      |a| ≤ 19 * n * K ^ 3 ∧ 1 + nrm (W + a • β) ≤ 362 * n ^ 2 * K ^ 4 ∧
      (∀ j, |c.p (W + a • β) j| ≤ 362 * n ^ 2 * K ^ 5) ∧ |c.ht (W + a • β)| ≤ 362 * n ^ 2 * K ^ 5 := by
  obtain ⟨-, -, hn1, hp, hht0, hhtK⟩ := hc.stp hP
  have hK := hc.two
  have hK0 : 0 ≤ K := by linarith
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast hc.n_pos
  have hgb : |g| ≤ 6 * n * K := by
    rw [hg]
    have := abs_sum_le_card (J := J) (f := fun l => d l * c.h l) (X := 6 * K) (by linarith) fun l _ => by
      rw [abs_mul, abs_of_nonneg (hd l).1]
      have := hc.abs_h l; have := (hd l).1; have := (hd l).2
      nlinarith [abs_nonneg (c.h l)]
    linarith
  have hx : |c.ht W - 2 * c.h i| ≤ 3 * K := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hc.abs_h i)
    rw [abs_le]; constructor <;> linarith
  have hkb : |k| ≤ 3 * K := by rw [hk]; exact le_trans (Int.abs_ediv_le_abs _ _) hx
  have hnd : nrm d ≤ 6 * n := by
    unfold nrm
    have := abs_sum_le_card (J := univ) (f := fun m => |d m|) (X := 6) (by norm_num)
      (fun m _ => by rw [abs_abs, abs_of_nonneg (hd m).1]; exact (hd m).2)
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at this
    linarith
  have hβn : nrm β ≤ 19 * n * K := by
    rw [hβ]
    calc nrm (ev i + k • d) ≤ nrm (ev i) + nrm (k • d) := nrm_add_le _ _
      _ = 1 + |k| * nrm d := by rw [nrm_ev, nrm_smul]
      _ ≤ 1 + (3 * K) * (6 * n) := by
          have := nrm_nonneg d
          nlinarith [abs_nonneg k]
      _ ≤ 19 * n * K := by nlinarith
  have hab : |a| ≤ 19 * n * K ^ 3 := by
    rw [ha]
    calc |∑ l, β l * c.p W l| ≤ ∑ l, |β l| * K ^ 2 := le_trans (abs_sum_le_sum_abs _ _)
          (sum_le_sum fun l _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hp l) (abs_nonneg _))
      _ = nrm β * K ^ 2 := by rw [nrm, sum_mul]
      _ ≤ 19 * n * K * K ^ 2 := mul_le_mul_of_nonneg_right hβn (by positivity)
      _ = 19 * n * K ^ 3 := by ring
  have hnew : 1 + nrm (W + a • β) ≤ 362 * n ^ 2 * K ^ 4 := by
    have h1 : nrm (W + a • β) ≤ nrm W + |a| * nrm β := by
      rw [← nrm_smul]; exact nrm_add_le _ _
    have h2 : |a| * nrm β ≤ 19 * n * K ^ 3 * (19 * n * K) :=
      mul_le_mul hab hβn (nrm_nonneg _) (by positivity)
    have h3 : K ≤ n ^ 2 * K ^ 4 := by
      have : (1 : ℤ) ≤ n ^ 2 := by nlinarith
      have : K ≤ K ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℤ) ≤ K) (by norm_num : 1 ≤ 4)]
      nlinarith [pow_nonneg hK0 4]
    nlinarith
  refine ⟨hgb, hx, hkb, hβn, hab, hnew, fun j => ?_, ?_⟩
  · calc |c.p (W + a • β) j| ≤ K * (1 + nrm (W + a • β)) := hc.p_le _ j
      _ ≤ K * (362 * n ^ 2 * K ^ 4) := mul_le_mul_of_nonneg_left hnew hK0
      _ = 362 * n ^ 2 * K ^ 5 := by ring
  · calc |c.ht (W + a • β)| ≤ K * (1 + nrm (W + a • β)) := hc.ht_le _
      _ ≤ K * (362 * n ^ 2 * K ^ 4) := mul_le_mul_of_nonneg_left hnew hK0
      _ = 362 * n ^ 2 * K ^ 5 := by ring

/-! ### The situation of an affine operation -/

section Aff

variable {c : Ctx n} {K : ℤ}

/-- **The situation of an affine operation** on `J` with marks `d` from the total `W` (the hypotheses of the
field `aff` of `ElemT`, with a LEVICT state `StP` in place of PHASE's `TP`). -/
structure AffSitE (c : Ctx n) (K : ℤ) (W : Vec n) (J : Finset (Fin n)) (d : Vec n) : Prop where
  ctx : CtxK c K
  sit : ∃ (W₀ : Vec n) (A : Finset (Fin n)) (b : Vec n) (j : Fin n), StP c W₀ A W ∧ GI c A b ∧ j ∈ A ∧
    (∀ l ∈ comp c.G A j, gb c.G b l = 0) ∧ J = comp c.G A j ∧ d = Ctx.marks J b

lemma AffSitE.of (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : StP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) :
    AffSitE c K W (comp c.G A j) (Ctx.marks (comp c.G A j) b) :=
  ⟨hc, W₀, A, b, j, hP, hgi, hj, haff, rfl, rfl⟩

variable {W : Vec n} {J : Finset (Fin n)} {d : Vec n}

lemma AffSitE.tp (h : AffSitE c K W J d) :
    (∀ l, 0 ≤ W l) ∧ 32 * nrm W < c.H ∧ 1 + nrm W ≤ K ∧ (∀ j, |c.p W j| ≤ K ^ 2) ∧ 0 < c.ht W ∧
      c.ht W ≤ K := by
  obtain ⟨W₀, A, b, j, hP, -⟩ := h.sit
  exact h.ctx.stp hP

lemma AffSitE.d_range (h : AffSitE c K W J d) : Range6 d := by
  obtain ⟨W₀, A, b, j, -, hgi, -, -, -, hd⟩ := h.sit
  rw [hd]; exact marks_range hgi.range _

/-- **Entries of an affine component**: `|A_lm| ≤ 12` (from `(G b)_l = 0`, `1 ≤ b ≤ 6`). -/
lemma AffSitE.G_le (h : AffSitE c K W J d) {l m : Fin n} (hl : l ∈ J) (hm : m ∈ J) : |c.G l m| ≤ 12 := by
  obtain ⟨W₀, A, b, j, -, hgi, hj, haff, hJ, -⟩ := h.sit
  have hc := h.ctx.ok
  subst hJ
  have hCA : comp c.G A j ⊆ A := comp_subset _ _ hj
  by_cases hlm : l = m
  · subst hlm; rw [hc.diag]; norm_num
  have hlA := hCA hl
  have hmA := hCA hm
  have hneg : c.G l m ≤ 0 := hc.obt l m (hgi.ok.inS l hlA) (hgi.ok.inS m hmA) hlm
  have h0 := haff l hl
  unfold gb at h0
  have hterm : ∀ m', m' ≠ l → c.G l m' * b m' ≤ 0 := fun m' hm' => by
    by_cases hA : m' ∈ A
    · exact mul_nonpos_of_nonpos_of_nonneg
        (hc.obt l m' (hgi.ok.inS l hlA) (hgi.ok.inS m' hA) (Ne.symm hm'))
        (by have := hgi.ok.pos m' hA; omega)
    · rw [hgi.ok.zero m' hA, mul_zero]
  have hs1 : ∑ m', c.G l m' * b m' = c.G l l * b l + ∑ m' ∈ univ.erase l, c.G l m' * b m' :=
    (add_sum_erase _ _ (mem_univ l)).symm
  have hmE : m ∈ univ.erase l := mem_erase.2 ⟨Ne.symm hlm, mem_univ m⟩
  have hs2 : ∑ m' ∈ univ.erase l, c.G l m' * b m' =
      c.G l m * b m + ∑ m' ∈ (univ.erase l).erase m, c.G l m' * b m' :=
    (add_sum_erase _ _ hmE).symm
  have hs3 : ∑ m' ∈ (univ.erase l).erase m, c.G l m' * b m' ≤ 0 :=
    sum_nonpos fun m' hm' => hterm m' (ne_of_mem_erase (mem_of_mem_erase hm'))
  have hbl := hgi.ok.le6 l
  have hbm := hgi.ok.pos m hmA
  rw [hc.diag] at hs1
  rw [abs_of_nonpos hneg]
  nlinarith

/-- **The fold's matrix `G_FF` is injective** (positive definite: a proper subset of an affine block; the argument
of `fold_corr_bound`). -/
lemma AffSitE.inj (h : AffSitE c K W J d) : Inj fun a a' => ((c.foldN J d a a' : ℤ) : ℚ) := by
  classical
  obtain ⟨W₀, A, b, j, -, hgi, hj, haff, hJ, hd⟩ := h.sit
  have hc := h.ctx.ok
  subst hJ hd
  set C := comp c.G A j with hCdef
  set d := Ctx.marks C b with hddef
  have hCA : C ⊆ A := comp_subset _ _ hj
  have hAS := hgi.ok.inS
  have hob := hc.obtA hAS
  have hM := gcm_gcmOn c.gsym (fun l _ => hc.diag l) hob
  have hAB : AffB (gcmOn c.G A) C d :=
    affine_marks c.gsym hc.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hc hCA hAS hAB
  have hCne : C.Nonempty := ⟨j, self_mem_comp _ _ _⟩
  obtain ⟨ho, -⟩ := node1_spec (c := c) (exists_mark_one hM hAB hCne)
  set o := c.node1 C d with hodef
  set F := c.delList C d with hFdef
  have hFnd : F.Nodup := delList_nodup
  have hmemF : ∀ l, l ∈ F ↔ l ∈ C ∧ l ≠ o := fun l => mem_delList
  set k := F.length
  intro x hx
  set D : ℕ := ∏ j, (x j).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
  have hint : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x j := by
    intro j
    have hd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    obtain ⟨c', hc'⟩ := hd
    refine ⟨(x j).num * c', ?_⟩
    rw [hc']; push_cast
    rw [show ((x j).den : ℚ) * c' * x j = c' * ((x j).den * x j) by ring, Rat.den_mul_eq_num]; ring
  choose y hy using hint
  have hrow : ∀ a, ∑ b : Fin k, c.G (F.get a) (F.get b) * y b = 0 := fun a => by
    have h1 := hx a
    have h2 : ((∑ b : Fin k, c.G (F.get a) (F.get b) * y b : ℤ) : ℚ) =
        (D : ℚ) * ∑ b, ((c.foldN C d a b : ℤ) : ℚ) * x b := by
      push_cast; rw [Finset.mul_sum]
      exact sum_congr rfl fun b _ => by rw [hy b]; simp only [Ctx.foldN]; ring
    rw [h1, mul_zero] at h2
    exact_mod_cast h2
  set X : Vec n := fun l => ∑ a : Fin k, if F.get a = l then y a else 0
  have hXget : ∀ a, X (F.get a) = y a := fun a => push_get F hFnd y a
  have hXout : ∀ l, l ∉ F → X l = 0 := fun l hl => push_out F y hl
  have hQ0 : Q c.G X X = 0 := by
    unfold Q
    rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
    refine sum_eq_zero fun a _ => ?_
    rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
    simp only [hXget, mul_assoc, ← Finset.mul_sum]
    rw [hrow a, mul_zero]
  set x' : C → ℤ := fun a => X a
  have hext : extC C x' = X := funext fun l => by
    by_cases hl : l ∈ C
    · simp [extC, hl, x']
    · simp only [extC, hl, dite_false]
      exact (hXout l (fun h => hl ((hmemF l).1 h).1)).symm
  have hQ' : Q (GJ c C) x' x' = 0 := by rw [Q_GJ, hext, hQ0]
  have hx'0 : x' = 0 := by
    by_contra hne
    have := hAD.proper x' hne ⟨⟨o, ho⟩, hXout o (fun h => ((hmemF o).1 h).2 rfl)⟩
    omega
  funext b
  have h1 : X (F.get b) = 0 := by
    have := congrFun hx'0 ⟨F.get b, ((hmemF _).1 (List.get_mem F b)).1⟩
    simpa [x'] using this
  rw [hXget] at h1
  have := hy b
  rw [h1] at this
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  simp only [Int.cast_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hD0

lemma AffSitE.foldN_le (h : AffSitE c K W J d) (a a' : Fin (c.delList J d).length) : |c.foldN J d a a'| ≤ 12 :=
  h.G_le (mem_delList.1 (List.get_mem _ a)).1 (mem_delList.1 (List.get_mem _ a')).1

/-- The level: `|L| ≤ 6nK²`. -/
lemma AffSitE.lev_le (h : AffSitE c K W J d) : |c.lev J d W| ≤ 6 * n * K ^ 2 := by
  obtain ⟨-, -, -, hp, -, -⟩ := h.tp
  have hd := h.d_range
  unfold Ctx.lev
  rw [abs_neg]
  have := abs_sum_le_card (J := J) (f := fun l => d l * c.p W l) (X := 6 * K ^ 2) (by positivity)
    fun l _ => by
      rw [abs_mul, abs_of_nonneg (hd l).1]
      have := hp l; have := (hd l).1; have := (hd l).2
      nlinarith [abs_nonneg (c.p W l)]
  linarith

/-- **The fold's solution `w = G_FF⁻¹ p_F`** (the output of `gsolve`): `1 ≤ |det G_FF| ≤ n!·12^n`; every
`w_a = z_a / det G_FF` with `|z_a| ≤ dn n · K²`; so `|w_a| ≤ dn n · K²`, `den w_a ≤ n!·12^n`,
`|num w_a| ≤ dn n · K²`; for `w_a / L` (inside the rounding) `den ≤ n!·12^n·|L|`, `|num| ≤ dn n · K²`; and for
`w_a / L + 1/2` `den ≤ 2·n!·12^n·|L|`, `|num| ≤ 2·dn n·K² + n!·12^n·|L|`. -/
theorem AffSitE.fold_w (h : AffSitE c K W J d) (hL : 0 < c.lev J d W) :
    (c.foldN J d).det ≠ 0 ∧ |(c.foldN J d).det| ≤ detB n ∧
    ∀ a, |c.foldW J d W a| ≤ dn n * K ^ 2 ∧
      ((c.foldW J d W a).den : ℤ) ≤ detB n ∧ |(c.foldW J d W a).num| ≤ dn n * K ^ 2 ∧
      ((c.foldW J d W a / c.lev J d W).den : ℤ) ≤ detB n * |c.lev J d W| ∧
      |(c.foldW J d W a / c.lev J d W).num| ≤ dn n * K ^ 2 ∧
      ((c.foldW J d W a / c.lev J d W + 1 / 2).den : ℤ) ≤ 2 * detB n * |c.lev J d W| ∧
      |(c.foldW J d W a / c.lev J d W + 1 / 2).num| ≤ 2 * (dn n * K ^ 2) + detB n * |c.lev J d W| := by
  obtain ⟨-, -, -, hp, -, -⟩ := h.tp
  set F := c.delList J d with hF
  set k := F.length with hk
  have hkn : k ≤ n := delList_length_le c J d
  have hsol : ∀ i, ∑ j, ((c.foldN J d i j : ℤ) : ℚ) * c.foldW J d W j = ((c.p W (F.get i) : ℤ) : ℚ) :=
    gsolve_spec k _ _ h.inj
  obtain ⟨hdet, hdetle, hz⟩ := solve_bound (c.foldN J d) h.inj (fun i => c.p W (F.get i)) hsol
    (C := 12) (R := K ^ 2) (by norm_num) h.foldN_le (fun i => hp _)
  have hdB : (k.factorial : ℤ) * 12 ^ k ≤ detB n := by
    unfold detB
    have h1 : (k.factorial : ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hkn
    have h2 : (12 : ℤ) ^ k ≤ 12 ^ n := pow_le_pow_right₀ (by norm_num) hkn
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have hK2 : (0 : ℤ) ≤ K ^ 2 := by positivity
  have hdn : (k : ℤ) * (k.factorial * 12 ^ k) * K ^ 2 ≤ dn n * K ^ 2 := by
    rw [dn_eq]
    apply mul_le_mul_of_nonneg_right _ hK2
    exact mul_le_mul (by exact_mod_cast hkn) hdB (by positivity) (by positivity)
  have hdet1 : (1 : ℤ) ≤ |(c.foldN J d).det| := Int.one_le_abs hdet
  set L := c.lev J d W with hLdef
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  have hLabs : |L| = L := abs_of_pos hL
  refine ⟨hdet, le_trans hdetle hdB, fun a => ?_⟩
  obtain ⟨z, hze, hzle⟩ := hz a
  have hzle' : |z| ≤ dn n * K ^ 2 := le_trans hzle hdn
  set D := (c.foldN J d).det with hDdef
  set w := c.foldW J d W a with hw
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hdet
  -- `|w| ≤ |z|`
  have hwabs : |w| ≤ dn n * K ^ 2 := by
    have e : w = z / D := by rw [hze]; field_simp
    have hD1 : (1 : ℚ) ≤ |(D : ℚ)| := by rw [← Int.cast_abs]; exact_mod_cast hdet1
    rw [e, abs_div]
    calc |(z : ℚ)| / |(D : ℚ)| ≤ |(z : ℚ)| := div_le_self (abs_nonneg _) hD1
      _ ≤ _ := by rw [← Int.cast_abs]; exact_mod_cast hzle'
  have hw1 := rat_den_num_le hdet hze
  have hLz : (z : ℚ) = ((D * L : ℤ) : ℚ) * (w / L) := by
    push_cast; rw [hze]; field_simp
  have hDL : D * L ≠ 0 := mul_ne_zero hdet hL.ne'
  have hw2 := rat_den_num_le hDL hLz
  have hHz : ((2 * z + D * L : ℤ) : ℚ) = ((2 * D * L : ℤ) : ℚ) * (w / L + 1 / 2) := by
    push_cast; rw [hze]; field_simp
  have h2DL : 2 * D * L ≠ 0 := by
    have := mul_ne_zero (mul_ne_zero (two_ne_zero) hdet) hL.ne'; exact this
  have hw3 := rat_den_num_le h2DL hHz
  have hDle : |D| ≤ detB n := le_trans hdetle hdB
  refine ⟨hwabs, le_trans hw1.1 hDle, le_trans hw1.2 hzle', ?_, le_trans hw2.2 hzle', ?_, ?_⟩
  · calc ((w / L).den : ℤ) ≤ |D * L| := hw2.1
      _ = |D| * |L| := abs_mul _ _
      _ ≤ detB n * |L| := mul_le_mul_of_nonneg_right hDle (abs_nonneg _)
  · calc ((w / L + 1 / 2).den : ℤ) ≤ |2 * D * L| := hw3.1
      _ = 2 * |D| * |L| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * detB n * |L| := by
          have := abs_nonneg L
          nlinarith
  · calc |(w / L + 1 / 2).num| ≤ |2 * z + D * L| := hw3.2
      _ ≤ |2 * z| + |D * L| := abs_add_le _ _
      _ = 2 * |z| + |D| * |L| := by rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * (dn n * K ^ 2) + detB n * |L| := by
          have := abs_nonneg L
          nlinarith


end Aff

/-! ### The translation and the corrections (copies of `PhaseBitsCorr.lean`) -/

section Corr

variable {c : Ctx n} {K : ℤ} {W : Vec n} {J : Finset (Fin n)} {d : Vec n}

/-- **The translation part of the fold** (`t⁰ = L f + cc d`) and the start of the corrections. -/
theorem AffSitE.fold_t (h : AffSitE c K W J d) (hL : 0 < c.lev J d W) :
    (∀ l, |c.fvec J d W l| ≤ fB n K) ∧
    |∑ l ∈ J, c.p W l * c.fvec J d W l| ≤ n * K ^ 2 * fB n K ∧
    |∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m| ≤ 12 * n ^ 2 * fB n K ^ 2 ∧
    |(∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2| ≤ 12 * n ^ 2 * fB n K ^ 2 ∧
    |c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      72 * n ^ 3 * K ^ 2 * fB n K ^ 2 ∧
    |(∑ l ∈ J, c.p W l * c.fvec J d W l) -
      c.lev J d W * ((∑ l ∈ J, ∑ m ∈ J, c.fvec J d W l * c.G l m * c.fvec J d W m) / 2)| ≤
      73 * n ^ 3 * K ^ 2 * fB n K ^ 2 ∧
    (∀ l, |c.foldT J d W l| ≤ 444 * n ^ 3 * K ^ 2 * fB n K ^ 2) ∧
    1 + nrm (W + c.foldT J d W) ≤ 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 ∧
    ∀ m, |c.p (W + c.foldT J d W) m| ≤ mB n K := by
  obtain ⟨-, -, hn1, hp, -, -⟩ := h.tp
  have hK := h.ctx.two
  have hK0 : 0 ≤ K := by linarith
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast h.ctx.n_pos
  have hd := h.d_range
  have hF1 := fB_one n K
  set F₀ := fB n K with hF₀
  set f := c.fvec J d W with hfdef
  set L := c.lev J d W with hLdef
  have hLb := h.lev_le
  -- the rounded coefficients
  have hf : ∀ l, |f l| ≤ F₀ := fun l => by
    by_cases hl : l ∈ c.delList J d
    · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 hl
      have hw := ((h.fold_w hL).2.2 a).1
      rw [hfdef, fvec_get]
      have hLq : (1 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
      have h1 := abs_roundQ_le (c.foldW J d W a / (L : ℚ))
      have h2 : |c.foldW J d W a / (L : ℚ)| ≤ |c.foldW J d W a| := by
        rw [abs_div, abs_of_pos (by linarith : (0 : ℚ) < L)]
        exact div_le_self (abs_nonneg _) hLq
      have h3 : |((roundQ (c.foldW J d W a / (L : ℚ)) : ℤ) : ℚ)| ≤ ((dn n * K ^ 2 + 1 : ℤ) : ℚ) := by
        push_cast; push_cast at hw; linarith
      rw [← Int.cast_abs] at h3
      exact_mod_cast h3
    · rw [hfdef, fvec_out c J d W hl]; simp; linarith
  have hF0 : 0 ≤ F₀ := by linarith
  -- `pᵀ f`
  have hS1 : |∑ l ∈ J, c.p W l * f l| ≤ n * K ^ 2 * F₀ := by
    have := abs_sum_le_card (J := J) (f := fun l => c.p W l * f l) (X := K ^ 2 * F₀) (mul_nonneg (sq_nonneg K) hF0)
      fun l _ => by rw [abs_mul]; exact mul_le_mul (hp l) (hf l) (abs_nonneg _) (by positivity)
    linarith
  -- `fᵀ G f`
  have hinner : ∀ l ∈ J, |∑ m ∈ J, f l * c.G l m * f m| ≤ n * (12 * F₀ ^ 2) := fun l hl =>
    abs_sum_le_card (by positivity) fun m hm => by
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (hf l) (h.G_le hl hm) (abs_nonneg _) hF0
      have h2 := mul_le_mul h1 (hf m) (abs_nonneg _) (mul_nonneg hF0 (by norm_num))
      linarith
  have hS2 : |∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m| ≤ 12 * n ^ 2 * F₀ ^ 2 := by
    have := abs_sum_le_card (J := J) (f := fun l => ∑ m ∈ J, f l * c.G l m * f m) (X := n * (12 * F₀ ^ 2))
      (by positivity) hinner
    linarith
  set S2 := ∑ l ∈ J, ∑ m ∈ J, f l * c.G l m * f m with hS2def
  have hS2h : |S2 / 2| ≤ 12 * n ^ 2 * F₀ ^ 2 := le_trans (Int.abs_ediv_le_abs _ _) hS2
  have hLS : |L * (S2 / 2)| ≤ 72 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    rw [abs_mul]
    calc |L| * |S2 / 2| ≤ (6 * n * K ^ 2) * (12 * n ^ 2 * F₀ ^ 2) :=
          mul_le_mul hLb hS2h (abs_nonneg _) (by positivity)
      _ = 72 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by ring
  have hnF : (n : ℤ) * K ^ 2 * F₀ ≤ n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    have h1 : (n : ℤ) ≤ n ^ 3 := by nlinarith
    have h2 : F₀ ≤ F₀ ^ 2 := by nlinarith
    have h3 : (0 : ℤ) ≤ K ^ 2 := by positivity
    calc (n : ℤ) * K ^ 2 * F₀ ≤ n ^ 3 * K ^ 2 * F₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 h3) hF0
      _ ≤ n ^ 3 * K ^ 2 * F₀ ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
  set cc := (∑ l ∈ J, c.p W l * f l) - L * (S2 / 2) with hccdef
  have hcc : |cc| ≤ 73 * n ^ 3 * K ^ 2 * F₀ ^ 2 := by
    calc |cc| ≤ |∑ l ∈ J, c.p W l * f l| + |L * (S2 / 2)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hT : ∀ l, c.foldT J d W l = L * f l + cc * d l := fun l => rfl
  have hTb : ∀ l, |c.foldT J d W l| ≤ 444 * n ^ 3 * K ^ 2 * F₀ ^ 2 := fun l => by
    rw [hT]
    have h1 : |L * f l| ≤ 6 * n * K ^ 2 * F₀ := by
      rw [abs_mul]; exact mul_le_mul hLb (hf l) (abs_nonneg _) (by positivity)
    have h2 : |cc * d l| ≤ 73 * n ^ 3 * K ^ 2 * F₀ ^ 2 * 6 := by
      rw [abs_mul, abs_of_nonneg (hd l).1]; exact mul_le_mul hcc (hd l).2 (hd l).1 (by positivity)
    calc |L * f l + cc * d l| ≤ |L * f l| + |cc * d l| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hTn : nrm (c.foldT J d W) ≤ n * (444 * n ^ 3 * K ^ 2 * F₀ ^ 2) := by
    have := abs_sum_le_card (J := univ) (f := fun l => |c.foldT J d W l|) (X := 444 * n ^ 3 * K ^ 2 * F₀ ^ 2)
      (by positivity) (fun l _ => by rw [abs_abs]; exact hTb l)
    rw [abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at this
    exact this
  have hWT : 1 + nrm (W + c.foldT J d W) ≤ 445 * n ^ 4 * K ^ 2 * F₀ ^ 2 := by
    have h1 := nrm_add_le W (c.foldT J d W)
    have h2 : K ≤ n ^ 4 * K ^ 2 * F₀ ^ 2 := by
      have : (1 : ℤ) ≤ n ^ 4 := one_le_pow₀ hn
      have : (1 : ℤ) ≤ F₀ ^ 2 := one_le_pow₀ hF1
      have : K ≤ K ^ 2 := by nlinarith
      have : (1 : ℤ) ≤ n ^ 4 * F₀ ^ 2 := by nlinarith
      nlinarith [sq_nonneg K]
    nlinarith
  refine ⟨hf, hS1, hS2, hS2h, hLS, hcc, hTb, hWT, fun m => ?_⟩
  calc |c.p (W + c.foldT J d W) m| ≤ K * (1 + nrm (W + c.foldT J d W)) := h.ctx.p_le _ m
    _ ≤ K * (445 * n ^ 4 * K ^ 2 * F₀ ^ 2) := mul_le_mul_of_nonneg_left hWT hK0
    _ = mB n K := by rw [mB]; ring

/-- **The states of the corrections**: after `i` corrections, pairings on `J` are `≤ 13^i M₀`,
`1 + ‖W'‖₁ ≤ 2·13^i M₀`, and all pairings and the signed height are `≤ 2K·13^i M₀`. -/
theorem AffSitE.fold_corr (h : AffSitE c K W J d) (hL : 0 < c.lev J d W) {i : ℕ} {W' : Vec n}
    (hR : CorrReach c J (W + c.foldT J d W) i W') :
    (∀ m ∈ J, |c.p W' m| ≤ 13 ^ i * mB n K) ∧ 1 + nrm W' ≤ 2 * 13 ^ i * mB n K ∧
      (∀ m, |c.p W' m| ≤ 2 * K * 13 ^ i * mB n K) ∧ |c.ht W'| ≤ 2 * K * 13 ^ i * mB n K := by
  obtain ⟨-, -, -, -, -, -, -, hWT, hq⟩ := h.fold_t hL
  have hK := h.ctx.two
  have hK0 : 0 ≤ K := by linarith
  have hM0 : 0 ≤ mB n K := mB_nonneg n hK0
  obtain ⟨h1, h2⟩ := CorrReach.bound (fun l hl m hm => h.G_le hl hm) hM0 (fun m _ => hq m) hR
  have h13 : (1 : ℤ) ≤ 13 ^ i := one_le_pow₀ (by norm_num)
  have hWTm : 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 ≤ mB n K := by
    unfold mB
    have : (0 : ℤ) ≤ 445 * n ^ 4 * K ^ 2 * fB n K ^ 2 := by positivity
    nlinarith
  have hn : 1 + nrm W' ≤ 2 * 13 ^ i * mB n K := by nlinarith
  refine ⟨h1, hn, fun m => ?_, ?_⟩
  · calc |c.p W' m| ≤ K * (1 + nrm W') := h.ctx.p_le _ m
      _ ≤ K * (2 * 13 ^ i * mB n K) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * mB n K := by ring
  · calc |c.ht W'| ≤ K * (1 + nrm W') := h.ctx.ht_le _
      _ ≤ K * (2 * 13 ^ i * mB n K) := mul_le_mul_of_nonneg_left hn hK0
      _ = 2 * K * 13 ^ i * mB n K := by ring

/-- **The total after the fold** (the result of `corrLoop` with fuel `fc`, whose height is tested): the bounds of
`fold_corr` with `i ≤ fc`. -/
theorem AffSitE.fold_end (h : AffSitE c K W J d) (hL : 0 < c.lev J d W) {fc : ℕ} {W' : Vec n}
    (hcl : c.corrLoop J fc (W + c.foldT J d W) = some W') :
    1 + nrm W' ≤ 2 * 13 ^ fc * mB n K ∧ (∀ m, |c.p W' m| ≤ 2 * K * 13 ^ fc * mB n K) ∧
      |c.ht W'| ≤ 2 * K * 13 ^ fc * mB n K := by
  obtain ⟨i, hi, hR⟩ := corrLoop_reach c J _ fc 0 _ W' CorrReach.zero hcl
  obtain ⟨-, h1, h2, h3⟩ := h.fold_corr hL hR
  have hK : 0 ≤ K := by linarith [h.ctx.two]
  have hM0 : 0 ≤ mB n K := mB_nonneg n hK
  have hle : (13 : ℤ) ^ i ≤ 13 ^ fc := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle' : 2 * 13 ^ i * mB n K ≤ 2 * 13 ^ fc * mB n K := by nlinarith
  have hle'' : 2 * K * 13 ^ i * mB n K ≤ 2 * K * 13 ^ fc * mB n K := by
    have := mul_le_mul_of_nonneg_left hle' hK; nlinarith
  exact ⟨le_trans h1 hle', fun m => le_trans (h2 m) hle'', le_trans h3 hle''⟩

end Corr

end QuiverMutation.SimpleDesc.Phase
