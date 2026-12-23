import QuiverMutation.SimpleDesc.PhaseBitsCall

/-!
# PHASE bit sizes, part 3: the rounded fold and its corrections (`PHASE-PROOF.md` §4, §11 "Bits")

At an affine operation (`AffSit`: a state of a call, a stabilized growth vector `b`, the component
`J = comp G A j` with `G b = 0` on `J`, marks `d = b` on `J`):

* `AffSit.G_le`: `|A_lm| ≤ 12` on `J` (from `(G b)_l = 0`, `1 ≤ b ≤ 6`, nonpositive off-diagonal entries);
* `solve_bound` (refined Cramer): for an injective integer system `N x = r`, `det N · x = adj N · r`, so every
  `x_i = z_i / det N` with `|det N| ≤ k!·C^k` and `|z_i| ≤ k·k!·C^k·R`; `rat_den_num_le` turns this into
  bounds on `Rat.den` and `Rat.num`;
* `AffSit.inj`: the fold's matrix `G_FF` (`F = J ∖ {o}`) is injective over `ℚ` (it is positive definite; the
  argument of `fold_corr_bound`);
* `AffSit.fold_w`: `w = G_FF⁻¹ p_F` (`Ctx.foldW`, the `gsolve` output), `w/L` and `w/L + 1/2`: numerators and
  denominators bounded via `dn n = n·n!·12^n` and `|L| ≤ 6nK²`;
* `AffSit.fold_t`: the rounding `f`, the sums `pᵀf`, `fᵀGf`, `fᵀGf/2`, `L·(fᵀGf/2)`, the coefficient `cc`, the
  translation `t⁰ = L f + cc d`, the total `W + t⁰` and its pairings (the start `q⁰` of the corrections);
* `CorrReach` (the states of the correction loop, `corrLoop_reach`) and `AffSit.fold_corr`: after `i`
  corrections the pairings on `J` are `≤ 13^i M₀` and the total, its pairings and its signed height (the value
  tested after the fold, also in a final failing trial) are `≤ 2K·13^i M₀`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGFinite Affine

variable {n : ℕ}

/-! ### Fractions and Cramer's rule -/

/-- A fraction `x = z / D` has `den x ≤ |D|` and `|num x| ≤ |z|`. -/
lemma rat_den_num_le {x : ℚ} {D z : ℤ} (hD : D ≠ 0) (hx : (z : ℚ) = D * x) :
    (x.den : ℤ) ≤ |D| ∧ |x.num| ≤ |z| := by
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hxe : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div, hx]; exact (mul_div_cancel_left₀ x hDq).symm
  constructor
  · have h1 := Rat.den_dvd z D
    rw [← hxe] at h1
    exact Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 h1)
  · by_cases hz : z = 0
    · subst hz
      have : x = 0 := by
        rcases mul_eq_zero.1 hx.symm with h | h
        · exact absurd h hDq
        · exact h
      simp [this]
    · have h1 := Rat.num_dvd z hD
      rw [← hxe] at h1
      exact Int.le_of_dvd (abs_pos.2 hz) ((abs_dvd_abs _ _).2 h1)

/-- **Refined Cramer bound.** For an injective integer system `N x = r` with `|N_ij| ≤ C` (`1 ≤ C`) and
`|r_i| ≤ R`: `det N ≠ 0`, `|det N| ≤ k!·C^k`, and `det N · x_i` is an integer `z_i` with `|z_i| ≤ k·k!·C^k·R`
(`z = adj N · r`). -/
theorem solve_bound {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ) (hN : Inj fun i j => (N i j : ℚ))
    (r : Fin k → ℤ) {x : Fin k → ℚ} (hx : ∀ i, ∑ j, (N i j : ℚ) * x j = r i) {C R : ℤ} (hC : 1 ≤ C)
    (hNC : ∀ i j, |N i j| ≤ C) (hR : ∀ i, |r i| ≤ R) :
    N.det ≠ 0 ∧ |N.det| ≤ k.factorial * C ^ k ∧
      ∀ i, ∃ z : ℤ, (z : ℚ) = (N.det : ℚ) * x i ∧ |z| ≤ k * (k.factorial * C ^ k) * R := by
  set Nq : Matrix (Fin k) (Fin k) ℚ := N.map (Int.cast) with hNq
  have hdet : N.det ≠ 0 := by
    intro h0
    have h0q : Nq.det = 0 := by
      have e : Nq = (Int.castRingHom ℚ).mapMatrix N := rfl
      rw [e, ← RingHom.map_det, h0, map_zero]
    obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0q
    exact hv0 (hN v (fun i => by
      have := congr_fun hv i
      simpa [Nq, mulVec, dotProduct] using this))
  have hcr : (N.det : ℚ) • x = fun i => ((cramer N r i : ℤ) : ℚ) := by
    apply Inj.unique hN
    intro i
    have h1 := congr_fun (mulVec_cramer N r) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ∑ j, (N i j : ℚ) * ((cramer N r j : ℤ) : ℚ) = (N.det : ℚ) * r i := by exact_mod_cast h1
    rw [h2]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← hx i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hle : ∀ (A : Matrix (Fin k) (Fin k) ℤ), (∀ a b, |A a b| ≤ C) → |A.det| ≤ k.factorial * C ^ k := by
    intro A hA
    have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := C) (fun a b => by
      simp only [AbsoluteValue.abs_apply]; exact hA a b)
    simpa [Fintype.card_fin, nsmul_eq_mul] using this
  have hadj : ∀ i j, |adjugate N i j| ≤ k.factorial * C ^ k := fun i j => by
    rw [adjugate_apply]
    refine hle _ fun a b => ?_
    simp only [updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp <;> omega
    · exact hNC a b
  refine ⟨hdet, hle N hNC, fun i => ⟨cramer N r i, ?_, ?_⟩⟩
  · have := congr_fun hcr i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  · have hR0 : 0 ≤ R := le_trans (abs_nonneg _) (hR i)
    have hD0 : (0 : ℤ) ≤ k.factorial * C ^ k := by positivity
    rw [cramer_eq_adjugate_mulVec]
    simp only [mulVec, dotProduct]
    calc |∑ j, adjugate N i j * r j| ≤ ∑ j, |adjugate N i j * r j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, k.factorial * C ^ k * R := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (hadj i j) (hR j) (abs_nonneg _) hD0
      _ = k * (k.factorial * C ^ k) * R := by simp; ring

/-! ### The fold's linear system -/

/-- The fold's Gram matrix `G_FF` (indices: the list `F = J ∖ {o}`). -/
def Ctx.foldN (c : Ctx n) (J : Finset (Fin n)) (d : Vec n) :
    Matrix (Fin (c.delList J d).length) (Fin (c.delList J d).length) ℤ :=
  fun a a' => c.G ((c.delList J d).get a) ((c.delList J d).get a')

/-- The fold's rational solution `w = G_FF⁻¹ p_F`, exactly as computed in `Ctx.fvec`. -/
def Ctx.foldW (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) : Fin (c.delList J d).length → ℚ :=
  Affine.gsolve _ (fun a a' => (c.G ((c.delList J d).get a) ((c.delList J d).get a') : ℚ))
    (fun a => (c.p W ((c.delList J d).get a) : ℚ))

lemma fvec_get (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) (a : Fin (c.delList J d).length) :
    c.fvec J d W ((c.delList J d).get a) = roundQ (c.foldW J d W a / (c.lev J d W : ℚ)) := by
  simp only [Ctx.fvec]
  rw [find_get _ delList_nodup a]
  rfl

lemma fvec_out (c : Ctx n) (J : Finset (Fin n)) (d W : Vec n) {l : Fin n} (hl : l ∉ c.delList J d) :
    c.fvec J d W l = 0 := by
  simp only [Ctx.fvec]
  rw [find_none _ hl]

lemma delList_length_le (c : Ctx n) (J : Finset (Fin n)) (d : Vec n) : (c.delList J d).length ≤ n := by
  unfold Ctx.delList
  exact le_trans (List.length_filter_le _ _) (by simp)

lemma abs_roundQ_le (y : ℚ) : |(roundQ y : ℚ)| ≤ |y| + 1 := by
  unfold roundQ
  have h1 := Int.floor_le (y + 1 / 2)
  have h2 := Int.lt_floor_add_one (y + 1 / 2)
  have h3 := neg_abs_le y
  have h4 := le_abs_self y
  rw [abs_le]; constructor <;> linarith

/-! ### The situation of an affine operation -/

variable {c : Ctx n} {K : ℤ}

/-- **The situation of an affine operation** on `J` with marks `d` from the total `W` (the hypotheses of the
field `aff` of `ElemT`, with the counting invariant `TP`). -/
structure AffSit (c : Ctx n) (K : ℤ) (W : Vec n) (J : Finset (Fin n)) (d : Vec n) : Prop where
  ctx : CtxK c K
  sit : ∃ (W₀ : Vec n) (A : Finset (Fin n)) (b : Vec n) (j : Fin n), TP c W₀ A W ∧ GI c A b ∧ j ∈ A ∧
    (∀ l ∈ comp c.G A j, gb c.G b l = 0) ∧ J = comp c.G A j ∧ d = Ctx.marks J b

lemma AffSit.of (hc : CtxK c K) {W₀ W : Vec n} {A : Finset (Fin n)} {b : Vec n} {j : Fin n}
    (hP : TP c W₀ A W) (hgi : GI c A b) (hj : j ∈ A) (haff : ∀ l ∈ comp c.G A j, gb c.G b l = 0) :
    AffSit c K W (comp c.G A j) (Ctx.marks (comp c.G A j) b) :=
  ⟨hc, W₀, A, b, j, hP, hgi, hj, haff, rfl, rfl⟩

variable {W : Vec n} {J : Finset (Fin n)} {d : Vec n}

lemma AffSit.tp (h : AffSit c K W J d) :
    (∀ l, 0 ≤ W l) ∧ 32 * nrm W < c.H ∧ 1 + nrm W ≤ K ∧ (∀ j, |c.p W j| ≤ K ^ 2) ∧ 0 < c.ht W ∧
      c.ht W ≤ K := by
  obtain ⟨W₀, A, b, j, hP, -⟩ := h.sit
  exact h.ctx.tp hP

lemma AffSit.d_range (h : AffSit c K W J d) : Range6 d := by
  obtain ⟨W₀, A, b, j, -, hgi, -, -, -, hd⟩ := h.sit
  rw [hd]; exact marks_range hgi.range _

/-- **Entries of an affine component**: `|A_lm| ≤ 12` (from `(G b)_l = 0`, `1 ≤ b ≤ 6`). -/
lemma AffSit.G_le (h : AffSit c K W J d) {l m : Fin n} (hl : l ∈ J) (hm : m ∈ J) : |c.G l m| ≤ 12 := by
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
lemma AffSit.inj (h : AffSit c K W J d) : Inj fun a a' => ((c.foldN J d a a' : ℤ) : ℚ) := by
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

lemma AffSit.foldN_le (h : AffSit c K W J d) (a a' : Fin (c.delList J d).length) : |c.foldN J d a a'| ≤ 12 :=
  h.G_le (mem_delList.1 (List.get_mem _ a)).1 (mem_delList.1 (List.get_mem _ a')).1

/-- The level: `|L| ≤ 6nK²`. -/
lemma AffSit.lev_le (h : AffSit c K W J d) : |c.lev J d W| ≤ 6 * n * K ^ 2 := by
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

/-- `n·n!·12^n`. -/
def dn (n : ℕ) : ℤ := n * (n.factorial * 12 ^ n)

/-- The determinant bound `n!·12^n`. -/
def detB (n : ℕ) : ℤ := n.factorial * 12 ^ n

lemma detB_pos (n : ℕ) : 0 < detB n := by unfold detB; positivity

lemma dn_eq (n : ℕ) : dn n = n * detB n := rfl

/-- **The fold's solution `w = G_FF⁻¹ p_F`** (the output of `gsolve`): `1 ≤ |det G_FF| ≤ n!·12^n`; every
`w_a = z_a / det G_FF` with `|z_a| ≤ dn n · K²`; so `|w_a| ≤ dn n · K²`, `den w_a ≤ n!·12^n`,
`|num w_a| ≤ dn n · K²`; for `w_a / L` (inside the rounding) `den ≤ n!·12^n·|L|`, `|num| ≤ dn n · K²`; and for
`w_a / L + 1/2` `den ≤ 2·n!·12^n·|L|`, `|num| ≤ 2·dn n·K² + n!·12^n·|L|`. -/
theorem AffSit.fold_w (h : AffSit c K W J d) (hL : 0 < c.lev J d W) :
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

end QuiverMutation.SimpleDesc.Phase
