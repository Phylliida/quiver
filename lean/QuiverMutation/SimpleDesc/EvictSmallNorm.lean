import QuiverMutation.SimpleDesc.EvictSmallTot
import QuiverMutation.SimpleDesc.EvictIncDefs

/-!
# LEVICT step 5: the coordinate norm of a fold and small folds (`LEVICT-PROOF.md` §7, Lemma 7.1)

`Evict.cnorm c C d W = p_Fᵀ G_FF⁻¹ p_F` (`F = C ∖ {o}`, `o = node1`, PHASE's mark-1 node) is the squared norm
`‖λ‖₂²` of the model coordinates of the pairings, **when the model's affine node is `o`**:
* `cnorm_coordsQ`: the coordinate vector `Y` (`Y_o = 0`, `(G Y)_l = p_l` on `F`) has `Yᵀ G Y = cnorm`
  (a rational copy of `EvictIncFold.cnorm_coords`, kept here to avoid the rule-layer imports);
* `cnorm_vec`: through a model labelling `π` (Gram matrix of the integer roots `αZ`, `π j₀ = o`) the vector
  `v = Σ_i Y_{π i} α_i` has `v·α_i = p_{π i}` (`i ≠ j₀`) and `v·v = cnorm`;
* `cnorm_At`, `cnorm_Dt`: for `Ã` (centred coordinates `lamAt`) and `D̃` (`lamOf ωD`), `Σ_t λ_t² = cnorm`
  (the finite roots separate vectors: `λ − v = 0`);
* `sum_abs_le` (**Lemma 7.1**): `Σλ² ≤ 256 m L²`, `r ≤ m` ⇒ `Σ|λ_t/L| ≤ 16 m`;
* `desc_At`, `desc_Dt`: the descents of `X = λ/L` are positive pairings (Lemma 6.5 input).
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict QuiverMutation.Costed EvictCoord Affine UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ} {c : Ctx n}

/-! ### The coordinate vector of `cnorm` -/

/-- **The coordinates of `cnorm`** (rational version of `cnorm_coords`). -/
theorem cnorm_coordsQ {C : Finset (Fin n)} {d : Vec n} (hAD : AffData (GJ c C) (fun a => d a))
    (ho : c.node1 C d ∈ C) (W : Vec n) :
    ∃ Y : Fin n → ℚ, Y (c.node1 C d) = 0 ∧ (∀ l, l ∉ C → Y l = 0) ∧
      (∀ l ∈ C, l ≠ c.node1 C d → ∑ m, (c.G l m : ℚ) * Y m = c.p W l) ∧
      ∑ l, ∑ m, (c.G l m : ℚ) * Y l * Y m = cnorm c C d W := by
  classical
  set o := c.node1 C d with hodef
  set F := c.delList C d with hFdef
  have hFnd : F.Nodup := delList_nodup
  have hmemF : ∀ l, l ∈ F ↔ l ∈ C ∧ l ≠ o := fun l => mem_delList
  set k := F.length
  set Mq : Fin k → Fin k → ℚ := fun a b => (c.G (F.get a) (F.get b) : ℚ)
  set r : Fin k → ℚ := fun a => (c.p W (F.get a) : ℚ)
  set w := Affine.gsolve k Mq r
  have hinj : Inj Mq := by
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
      have h2 : ((∑ b : Fin k, c.G (F.get a) (F.get b) * y b : ℤ) : ℚ) = (D : ℚ) * ∑ b, Mq a b * x b := by
        push_cast; rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by rw [hy b]; simp only [Mq]; ring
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
  have hw : ∀ a, ∑ b, Mq a b * w b = r a := gsolve_spec k Mq r hinj
  set Y : Fin n → ℚ := fun l => ∑ a : Fin k, if F.get a = l then w a else 0
  have hYget : ∀ a, Y (F.get a) = w a := fun a => push_get F hFnd w a
  have hYout : ∀ l, l ∉ F → Y l = 0 := fun l hl => push_out F w hl
  have hrowY : ∀ a, ∑ m, (c.G (F.get a) m : ℚ) * Y m = c.p W (F.get a) := fun a => by
    rw [sum_get_eq F hFnd _ (fun l hl => by rw [hYout l hl]; simp)]
    simp only [hYget]
    exact hw a
  refine ⟨Y, hYout o (fun h => ((hmemF o).1 h).2 rfl), fun l hl => hYout l (fun h => hl ((hmemF l).1 h).1),
    fun l hl hlo => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_iff_get.1 ((hmemF l).2 ⟨hl, hlo⟩)
    exact hrowY a
  · rw [sum_get_eq F hFnd _ (fun l hl => sum_eq_zero fun m _ => by rw [hYout l hl]; ring)]
    unfold cnorm
    simp only
    refine sum_congr rfl fun a _ => ?_
    have e : ∑ m, (c.G (F.get a) m : ℚ) * Y (F.get a) * Y m = Y (F.get a) * ∑ m, (c.G (F.get a) m : ℚ) * Y m := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [e, hrowY, hYget]; ring

/-! ### Through a model labelling -/

section Model

variable {J : Type} [Fintype J] [DecidableEq J] {r : ℕ}

/-- A labelling `π` of `C` (injective, onto `C`) transports sums over `Fin n` of functions vanishing off `C`. -/
lemma sum_pi {C : Finset (Fin n)} {π : J → Fin n} (hinj : Function.Injective π) (hC : ∀ i, π i ∈ C)
    (hsurj : ∀ l ∈ C, ∃ i, π i = l) (f : Fin n → ℚ) (hf : ∀ l, l ∉ C → f l = 0) :
    ∑ l, f l = ∑ i, f (π i) := by
  have himg : univ.image π = C := by
    ext l; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hC i, fun hl => hsurj l hl⟩
  rw [← Finset.sum_image (fun a _ b _ h => hinj h), himg]
  exact (Finset.sum_subset (subset_univ C) fun l _ hl => hf l hl).symm

/-- **The coordinate vector through a model** with affine node `j₀ ↦ o`. -/
theorem cnorm_vec {C : Finset (Fin n)} {d : Vec n} (hAD : AffData (GJ c C) (fun a => d a))
    (ho : c.node1 C d ∈ C) (W : Vec n) (αZ : J → Fin r → ℤ) {π : J → Fin n} (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hsurj : ∀ l ∈ C, ∃ i, π i = l) (hG : ∀ i j, c.G (π i) (π j) = gramZ αZ i j)
    {j₀ : J} (hj₀ : π j₀ = c.node1 C d) :
    ∃ v : Fin r → ℚ, (∀ i, i ≠ j₀ → dot v (fun t => (αZ i t : ℚ)) = c.p W (π i)) ∧
      dot v v = cnorm c C d W ∧ ∀ (hs : ∀ i, ∑ t, αZ i t = 0), ∑ t, v t = 0 := by
  obtain ⟨Y, hY0, hYout, hrow, hq⟩ := cnorm_coordsQ hAD ho W
  set α : J → Fin r → ℚ := fun i t => (αZ i t : ℚ)
  have hdα : ∀ i j, dot (α i) (α j) = (gramZ αZ i j : ℚ) := fun i j => by
    simp [dot, gramZ, α]
  have hdα' : ∀ i j, dot (α i) (fun t => (αZ j t : ℚ)) = (gramZ αZ i j : ℚ) := fun i j => hdα i j
  have hGs : ∀ i j, (gramZ αZ j i : ℚ) = (c.G (π i) (π j) : ℚ) := fun i j => by rw [← hG j i, c.gsym]
  refine ⟨∑ i, Y (π i) • α i, fun i hi => ?_, ?_, fun hs => ?_⟩
  · rw [dot_sum_left]
    simp only [dot_smul_left, hdα']
    have e := sum_pi hinj hC hsurj (fun m => (c.G (π i) m : ℚ) * Y m)
      (fun l hl => by simp only; rw [hYout l hl, mul_zero])
    rw [← hrow (π i) (hC i) (fun h => hi (hinj (h.trans hj₀.symm))), e]
    refine sum_congr rfl fun j _ => ?_
    rw [hGs]; ring
  · rw [← hq, dot_sum_left]
    simp only [dot_smul_left, dot_sum_right, dot_smul_right, hdα]
    rw [sum_pi hinj hC hsurj _ (fun l hl => sum_eq_zero fun m _ => by rw [hYout l hl]; ring)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_pi hinj hC hsurj _ (fun l hl => by rw [hYout l hl]; ring)]
    refine sum_congr rfl fun j _ => ?_
    rw [hG]; ring
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum]
    have : ∑ t, α i t = 0 := by simp only [α]; exact_mod_cast hs i
    rw [this, mul_zero]

end Model

/-! ### The two affine models -/

/-- Roots of `Ã_k` sum to zero. -/
lemma sum_atZ (k : ℕ) (i : Option (Fin k)) : ∑ t, atZ k i t = 0 := by
  rcases i with _ | i
  · simp [atZ, Finset.sum_sub_distrib]
  · simp [atZ, aZ, Finset.sum_sub_distrib]

/-- A vector with `z_t = z_{t+1}` is constant. -/
lemma const_of_succ {N : ℕ} (z : Fin (N + 1) → ℚ) (h : ∀ i : Fin N, z i.castSucc = z i.succ) :
    ∀ t, z t = z 0 := by
  intro t
  induction t using Fin.induction with
  | zero => rfl
  | succ i ih => rw [← h i]; exact ih

/-- **`cnorm = ‖λ‖²` for `Ã_k`** (model labelling with affine node `o`). -/
theorem cnorm_At {k : ℕ} {C : Finset (Fin n)} {d : Vec n} (hAD : AffData (GJ c C) (fun a => d a))
    (ho : c.node1 C d ∈ C) (W : Vec n) {π : Option (Fin k) → Fin n} (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hsurj : ∀ l ∈ C, ∃ i, π i = l) (hG : ∀ i j, c.G (π i) (π j) = gramZ (atZ k) i j)
    (hj₀ : π none = c.node1 C d) :
    ∑ t, (lamAt k (fun i => c.p W (π i)) t) ^ 2 = cnorm c C d W := by
  obtain ⟨v, hv, hvv, hvs⟩ := cnorm_vec hAD ho W (atZ k) hinj hC hsurj hG hj₀
  set p : Option (Fin k) → ℤ := fun i => c.p W (π i)
  set lam := lamAt k p
  have hl : ∀ i : Fin k, dot lam (fun t => (atZ k (some i) t : ℚ)) = p (some i) := fun i => by
    have := congrFun (coord_lamAt k p) (some i)
    simpa [Model.coord, mAt, ofZ, cAff, castF] using this
  have hsl : ∑ t, lam t = 0 := by
    simp only [lam, lamAt, Finset.sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk : (k : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    rw [mul_div_cancel₀ _ hk, sub_self]
  set z := lam - v
  have hv' : ∀ i : Fin k, dot v (fun t => (atZ k (some i) t : ℚ)) = p (some i) := fun i => hv (some i) (by simp)
  have hz : ∀ i : Fin k, z i.castSucc = z i.succ := fun i => by
    have h1 := hl i
    have h2 := hv' i
    have e : (fun t => (atZ k (some i) t : ℚ)) = Pi.single i.castSucc 1 - Pi.single i.succ 1 := castZ_ss _ _
    rw [e, dot_ss] at h1 h2
    simp only [z, Pi.sub_apply]; linarith
  have hc := const_of_succ z hz
  have hz0 : z 0 = 0 := by
    have hs : ∑ t, z t = 0 := by
      simp only [z, Pi.sub_apply, Finset.sum_sub_distrib, hsl, hvs (sum_atZ k), sub_zero]
    rw [Finset.sum_congr rfl fun t _ => hc t, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have : ((k : ℚ) + 1) ≠ 0 := by positivity
    push_cast at hs
    exact (mul_eq_zero.1 hs).resolve_left this
  have hlv : lam = v := by
    funext t; have := hc t; rw [hz0] at this; simp only [z, Pi.sub_apply] at this; linarith
  rw [← hvv, ← hlv]
  simp [dot, sq]

/-- **`cnorm = ‖λ‖²` for `D̃_{k+2}`** (model labelling with affine node `o`). -/
theorem cnorm_Dt {k : ℕ} {C : Finset (Fin n)} {d : Vec n} (hAD : AffData (GJ c C) (fun a => d a))
    (ho : c.node1 C d ∈ C) (W : Vec n) {π : Option (Fin (k + 2)) → Fin n} (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hsurj : ∀ l ∈ C, ∃ i, π i = l) (hG : ∀ i j, c.G (π i) (π j) = gramZ (dtZ k) i j)
    (hj₀ : π none = c.node1 C d) :
    ∑ t, (lamOf (ωD k) (fun j => c.p W (π (some j))) t) ^ 2 = cnorm c C d W := by
  obtain ⟨v, hv, hvv, -⟩ := cnorm_vec hAD ho W (dtZ k) hinj hC hsurj hG hj₀
  set p : Fin (k + 2) → ℤ := fun j => c.p W (π (some j))
  set lam := lamOf (ωD k) p
  have hl : ∀ i : Fin (k + 2), dot lam (fun t => (dZ k i t : ℚ)) = p i := fun i => by
    have := congrFun (coord_lamOf (coweight_D k) p) i
    simpa [Model.coord, ofZ, castF] using this
  set z := lam - v
  have hv' : ∀ i : Fin (k + 2), dot v (fun t => (dZ k i t : ℚ)) = p i := fun i => hv (some i) (by simp)
  have hzα : ∀ i : Fin (k + 2), dot z (fun t => (dZ k i t : ℚ)) = 0 := fun i => by
    show dot (lam - v) _ = 0
    rw [dot_sub_left, hl i, hv' i, sub_self]
  have hz : ∀ i : Fin (k + 1), z i.castSucc = z i.succ := fun i => by
    have h := hzα i.castSucc
    rw [castD, dif_pos (by simp; omega), dot_ss] at h
    have e : (⟨i.castSucc.val + 1, by simp; omega⟩ : Fin (k + 2)) = i.succ := Fin.ext (by simp)
    rw [e] at h; linarith
  have hc := const_of_succ z hz
  have hz0 : z 0 = 0 := by
    have h := hzα (Fin.last (k + 1))
    rw [castD, dif_neg (by simp), dot_sa, hc, hc (Fin.last (k + 1))] at h
    linarith
  have hlv : lam = v := by
    funext t; have := hc t; rw [hz0] at this; simp only [z, Pi.sub_apply] at this; linarith
  rw [← hvv, ← hlv]
  simp [dot, sq]

/-! ### Lemma 7.1 -/

/-- **Lemma 7.1** (small sorts): `Σ_t λ_t² ≤ 256 M L²` with `L > 0` and at most `M` coordinates gives
`Σ_t |λ_t / L| ≤ 16 M`. -/
theorem sum_abs_le {r : ℕ} (lam : Fin r → ℚ) {L : ℚ} (hL : 0 < L) {M : ℕ} (hrM : r ≤ M)
    (h : ∑ t, lam t ^ 2 ≤ 256 * M * L ^ 2) : ∑ t, |lam t / L| ≤ 16 * M := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1 : ℚ)) (fun t => |lam t / L|)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hX : ∑ t, (lam t / L) ^ 2 ≤ 256 * M := by
    have e : ∑ t, (lam t / L) ^ 2 = (∑ t, lam t ^ 2) / L ^ 2 := by
      rw [Finset.sum_div]; exact sum_congr rfl fun t _ => by rw [div_pow]
    rw [e, div_le_iff₀ (by positivity)]; linarith
  have hr : (r : ℚ) ≤ M := by exact_mod_cast hrM
  have hM : (0 : ℚ) ≤ M := by positivity
  have h2 : (∑ t, |lam t / L|) ^ 2 ≤ (16 * M) ^ 2 := by
    have := sum_nonneg (fun t (_ : t ∈ (univ : Finset (Fin r))) => sq_nonneg (lam t / L))
    nlinarith
  have hs0 : 0 ≤ ∑ t, |lam t / L| := sum_nonneg fun t _ => abs_nonneg _
  exact (pow_le_pow_iff_left₀ hs0 (by positivity) (by norm_num)).1 h2

/-! ### Descents (Lemma 6.5 input) -/

lemma desc_div {N : ℕ} (f : Fin (N + 1) → ℚ) {L : ℚ} (hL : 0 < L) (a : ℚ) :
    desc (List.ofFn fun t => (f t - a) / L) = desc (List.ofFn f) := by
  rw [desc_ofFn, desc_ofFn]
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and]
  rw [div_lt_div_iff_of_pos_right hL]; constructor <;> intro h <;> linarith

/-- Descents of the `Ã_k` scaled coordinates are positive pairings at finite nodes. -/
lemma desc_At (k : ℕ) (p : Option (Fin k) → ℤ) {L : ℚ} (hL : 0 < L) :
    desc (List.ofFn fun t => lamAt k p t / L) ≤ (univ.filter fun i => 0 < p i).card := by
  have e : (fun t => lamAt k p t / L) = fun t => (lamOf (ωA k) (fun j => p (some j)) t -
      (∑ u, lamOf (ωA k) (fun j => p (some j)) u) / (k + 1)) / L := rfl
  rw [e, desc_div _ hL, desc_lamA]
  refine card_le_card_of_injOn some (fun i hi => ?_) (fun a _ b _ h => Option.some_injective _ h)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
  exact hi

/-- Descents of the `D̃_{k+2}` scaled coordinates are positive pairings at finite nodes. -/
lemma desc_Dt (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) {L : ℚ} (hL : 0 < L) :
    desc (List.ofFn fun t => lamOf (ωD k) (fun j => p (some j)) t / L) ≤ (univ.filter fun i => 0 < p i).card := by
  have e : (fun t => lamOf (ωD k) (fun j => p (some j)) t / L) =
      fun t => (lamOf (ωD k) (fun j => p (some j)) t - 0) / L := by funext t; rw [sub_zero]
  rw [e, desc_div _ hL]
  refine (desc_lamD k _).trans ?_
  refine card_le_card_of_injOn some (fun i hi => ?_) (fun a _ b _ h => Option.some_injective _ h)
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hi ⊢
  exact hi

end QuiverMutation.SimpleDesc.EvictSort5
