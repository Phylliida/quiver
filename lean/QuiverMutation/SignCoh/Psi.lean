import QuiverMutation.SignCoh.Par

/-!
# The map `ψ_v` (MI.md §B)

* `xiF v`: a functional with values in `Lex (Fin n → Lex (Fin n → ℤ))` (the `2 × 2` minors with `v`), whose kernel on
  exponents is exactly the set of vectors parallel to `v` (`zval_xiF_eq_zero_iff`).
* `zeroPart z g`: the middle factor of the decomposition `g = g₊ g₀ g₋` at `z`.
* `psiR v g`: the middle factor at `xiF v` of the middle factor at `ω(·,v)`; it lies in `G B (raySet S v)` and has the
  same parallel part as `g₀` (`psiR_spec`), which characterizes it (`psiR_eq_of`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}


/-- The ordered-group structure of `Lex (Fin n → Lex (Fin n → ℤ))` along the instance path used by `zeroPart`. -/
instance lexLexOrd (n : ℕ) : @IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ)))
    (@AddCommGroup.toAddCommMonoid _ instAddCommGroupLex)
    (@PartialOrder.toPreorder _ (@LinearOrder.toPartialOrder _ Pi.Lex.linearOrder)) where
  add_le_add_left a b h c :=
    (inferInstance : IsOrderedAddMonoid (Lex (Fin n → Lex (Fin n → ℤ)))).add_le_add_left a b h c

/-- The minors functional `a ↦ (a_i v_j − a_j v_i)_{i,j}`. -/
def xiF (v : Fin n →₀ ℕ) : Fin n → Lex (Fin n → Lex (Fin n → ℤ)) := fun i =>
  toLex fun i' => toLex fun j => (if i' = i then (v j : ℤ) else 0) - (if j = i then (v i' : ℤ) else 0)

/-- Evaluation of an entry. -/
def evG (i' j : Fin n) : Lex (Fin n → Lex (Fin n → ℤ)) →+ ℤ where
  toFun X := ofLex (ofLex X i') j
  map_zero' := rfl
  map_add' _ _ := rfl

lemma xi_entry (v a : Fin n →₀ ℕ) (i' j : Fin n) :
    evG i' j (zval (xiF v) a) = (a i' : ℤ) * v j - a j * v i' := by
  classical
  have h1 : evG i' j (zval (xiF v) a) = ∑ i, (a i : ℤ) * evG i' j (xiF v i) := by
    rw [zval, map_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [map_nsmul, nsmul_eq_mul]
  have e : ∀ i, evG i' j (xiF v i) = (if i' = i then (v j : ℤ) else 0) - (if j = i then (v i' : ℤ) else 0) :=
    fun i => rfl
  rw [h1]
  simp only [e, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp

lemma zval_xiF_eq_zero_iff (v a : Fin n →₀ ℕ) : zval (xiF v) a = 0 ↔ Par v a := by
  constructor
  · intro h i j
    have := xi_entry v a i j
    rw [h, map_zero] at this
    linarith
  · intro h
    apply ofLex_inj.1; funext i'; apply ofLex_inj.1; funext j
    have := xi_entry v a i' j
    show evG i' j (zval (xiF v) a) = 0
    rw [this, h i' j, sub_self]

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {B : Mat n}

/-! ### The middle factor -/

/-- `x` is the middle factor of `g` at `z`. -/
def IsZeroPart (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (z : Fin n → Γ) (g x : (OpFam n)ˣ) :
    Prop :=
  x ∈ G B (Szero z S) (hS.zero z) ∧ ∃ gp ∈ G B (Spos z S) (hS.pos z), ∃ gm ∈ G B (Sneg z S) (hS.neg z),
    g = gp * x * gm

open Classical in
/-- The middle factor at `z`. -/
noncomputable def zeroPart (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (z : Fin n → Γ)
    (g : (OpFam n)ˣ) : (OpFam n)ˣ :=
  if h : ∃ x, IsZeroPart B S hS z g x then h.choose else 1

variable {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (hS0 : (0 : Fin n →₀ ℕ) ∉ S)

include hS0 in
lemma isZeroPart_zeroPart (hB : IsSkew B) (z : Fin n → Γ) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    IsZeroPart B S hS z g (zeroPart B S hS z g) := by
  have hex : ∃ x, IsZeroPart B S hS z g x := by
    obtain ⟨gp, hgp, g0, hg0, gm, hgm, e⟩ := decomp_exists hS hS0 z hB hg
    exact ⟨g0, hg0, gp, hgp, gm, hgm, e⟩
  rw [zeroPart, dif_pos hex]; exact hex.choose_spec

include hS0 in
lemma zeroPart_eq (z : Fin n → Γ) {g x : (OpFam n)ˣ} (h : IsZeroPart B S hS z g x) :
    zeroPart B S hS z g = x := by
  have hex : ∃ x, IsZeroPart B S hS z g x := ⟨x, h⟩
  rw [zeroPart, dif_pos hex]
  obtain ⟨h1, gp, hgp, gm, hgm, e1⟩ := hex.choose_spec
  obtain ⟨h2, gp', hgp', gm', hgm', e2⟩ := h
  exact (decomp_unique hS hS0 z hgp h1 hgm hgp' h2 hgm' (e1.symm.trans e2)).2.1

include hS0 in
lemma zeroPart_mem (hB : IsSkew B) (z : Fin n → Γ) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    zeroPart B S hS z g ∈ G B (Szero z S) (hS.zero z) := (isZeroPart_zeroPart hS hS0 hB z hg).1

/-! ### `ψ_v` -/

include hS0 in
lemma zero_not_mem_Szero (z : Fin n → Γ) : (0 : Fin n →₀ ℕ) ∉ Szero z S := fun h => hS0 h.1

/-- `ψ_v(g)`. -/
noncomputable def psiR (B : Mat n) (S : Set (Fin n →₀ ℕ)) (hS : AddClosed S) (v : Fin n →₀ ℕ)
    (g : (OpFam n)ˣ) : (OpFam n)ˣ :=
  zeroPart B (Szero (zfun B v) S) (hS.zero _) (xiF v) (zeroPart B S hS (zfun B v) g)

include hS0 in
lemma szero_xi_sub_ray (v : Fin n →₀ ℕ) : Szero (xiF v) (Szero (zfun B v) S) ⊆ raySet S v :=
  fun a ha => ⟨ha.1.1, fun h => hS0 (h ▸ ha.1.1), (zval_xiF_eq_zero_iff v a).1 ha.2⟩

lemma ray_sub_szero (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) : raySet S v ⊆ Szero (zfun B v) S :=
  fun a ha => ⟨ha.1, by rw [zval_zfun]; exact om_self_par hB hv ha.2.2⟩

include hS0 in
/-- `ψ_v(g)` lies in the ray subgroup and has the parallel part of `g₀`. -/
theorem psiR_spec (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g : (OpFam n)ˣ} (hg : g ∈ G B S hS) :
    psiR B S hS v g ∈ G B (raySet S v) (hS.ray v) ∧
      ∀ m, parT v (psiR B S hS v g).val m = parT v (zeroPart B S hS (zfun B v) g).val m := by
  set g0 := zeroPart B S hS (zfun B v) g
  have hg0 : g0 ∈ G B (Szero (zfun B v) S) (hS.zero _) := zeroPart_mem hS hS0 hB _ hg
  have hS0' := zero_not_mem_Szero hS0 (zfun B v)
  obtain ⟨h1, gp, hgp, gm, hgm, e⟩ := isZeroPart_zeroPart (hS.zero _) hS0' hB (xiF v) hg0
  refine ⟨G_mono _ _ (szero_xi_sub_ray hS0 v) h1, fun m => ?_⟩
  have hsub : ∀ {T : Set (Fin n →₀ ℕ)}, T ⊆ Szero (zfun B v) S → ∀ {hT : AddClosed T} {u : (OpFam n)ˣ},
      u ∈ G B T hT → IsGElt B (Szero (zfun B v) S) u.val :=
    fun hTS _ _ hu => (show IsGElt _ _ _ from hu).mono hTS
  have mp := hsub (fun a ha => ha.1) hgp
  have m0 := hsub (fun a ha => ha.1) h1
  have mm := hsub (fun a ha => ha.1) hgm
  have hnp : ∀ a ∈ Spos (xiF v) (Szero (zfun B v) S), ¬ Par v a := fun a ha hp => by
    have := ha.2; rw [(zval_xiF_eq_zero_iff v a).2 hp] at this; exact lt_irrefl _ this
  have hnm : ∀ a ∈ Sneg (xiF v) (Szero (zfun B v) S), ¬ Par v a := fun a ha hp => by
    have := ha.2; rw [(zval_xiF_eq_zero_iff v a).2 hp] at this; exact lt_irrefl _ this
  rw [e, Units.val_mul, Units.val_mul, parT_mul hB hS hv (mp.mul m0 (hS.zero _)) mm,
    parT_mul hB hS hv mp m0, parT_eq_zero ((hS.zero _).pos _) hnp hgp,
    parT_eq_zero ((hS.zero _).neg _) hnm hgm, zero_add, add_zero]
  rfl

include hS0 in
/-- **Characterization of `ψ_v(g)`.** -/
theorem psiR_eq_of (hB : IsSkew B) {v : Fin n →₀ ℕ} (hv : v ≠ 0) {g x : (OpFam n)ˣ} (hg : g ∈ G B S hS)
    (hx : x ∈ G B (raySet S v) (hS.ray v))
    (hpar : ∀ m, parT v x.val m = parT v (zeroPart B S hS (zfun B v) g).val m) : x = psiR B S hS v g := by
  obtain ⟨hp1, hp2⟩ := psiR_spec hS hS0 hB hv hg
  have e1 : ∀ m, euler m (logG B x.val) = euler m (logG B (psiR B S hS v g).val) := fun m => by
    rw [← parT_ray hB hv hx (hS.ray v), ← parT_ray hB hv hp1 (hS.ray v), hpar, hp2]
  have hl1 := log_exists hB (hS.ray v) hx
  have hl2 := log_exists hB (hS.ray v) hp1
  have : logG B x.val = logG B (psiR B S hS v g).val := by
    refine sub_eq_zero.1 (euler_injective_off_const (fun m => ?_) ?_)
    · rw [map_sub, e1, sub_self]
    · rw [map_sub, hl1.1, hl2.1, sub_self]
  apply Units.ext
  rw [← hl1.2.2, ← hl2.2.2, this]

end QuiverMutation.SignCoh
