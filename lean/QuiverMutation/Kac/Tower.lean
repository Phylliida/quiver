import QuiverMutation.Kac.BaseChange

/-!
# The tower lemma (KAC-PROOF.md §5.3)

For a brick `V` (matrix representation with `End V = k`) and `D ∈ C¹(V, V)` not in the image of Ringel's map
`δ`, the representation `tw V D m` has spaces `V_i ⊗ k[t]/(t^m)` (`Fin m → kᵝⁱ`) and arrows
`V_a ⊗ 1 + D_a ⊗ t`:  `(E_a f)_l = V_a f_l + D_a f_{l−1}`.
* `hom_V_tw`: `Hom(V, tw m) = k · soc` (the socle map `v ↦ v t^{m−1}`);
* `finrank_hom_tw_le`: `dim Hom(tw j, tw m) ≤ j`;
* `end_tw_span`: `End(tw m) = span{τ^l : l < m}` (`τ` = multiplication by `t`);
* `tw_isIndec`: `tw V D m` is indecomposable;
* `iso_of_tw_iso`: `tw V D m ≅ tw V' D' m ⟹ V ≅ V'`.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

noncomputable section

variable {n : ℕ} {B0 : Mat n} {k : Type} [Field k] {β : Fin n → ℕ}

section Def

variable (V D : MR k B0 β)

/-- The predecessor of a nonzero index. -/
def predF {j : ℕ} (l : Fin j) (h : 0 < (l : ℕ)) : Fin j := ⟨l - 1, by omega⟩

/-- The arrow maps of the tower. -/
def twArr (j : ℕ) (q : ST.Arrow B0) :
    (Fin j → Fin (β q.1) → k) →ₗ[k] (Fin j → Fin (β q.2.1) → k) where
  toFun f l := V q *ᵥ f l + if h : 0 < (l : ℕ) then D q *ᵥ f (predF l h) else 0
  map_add' f g := by
    funext l
    simp only [Pi.add_apply, Matrix.mulVec_add]
    split_ifs <;> abel
  map_smul' c f := by
    funext l
    simp only [Pi.smul_apply, Matrix.mulVec_smul, RingHom.id_apply]
    split_ifs <;> simp [smul_add]

lemma twArr_apply (j : ℕ) (q : ST.Arrow B0) (f : Fin j → Fin (β q.1) → k) (l : Fin j) :
    twArr V D j q f l = V q *ᵥ f l + if h : 0 < (l : ℕ) then D q *ᵥ f (predF l h) else 0 := rfl

/-- The tower representation `V ⊗ k[t]/(t^j)` with arrows `V_a ⊗ 1 + D_a ⊗ t`. -/
abbrev tw (j : ℕ) : Rep k B0 where
  V i := Fin j → Fin (β i) → k
  arr i i' a := twArr V D j ⟨i, i', a⟩

lemma tw_arr_apply (j : ℕ) {i i' : Fin n} (a : Fin (B0 i i').toNat) (f : Fin j → Fin (β i) → k)
    (l : Fin j) : (tw V D j).arr i i' a f l =
      V ⟨i, i', a⟩ *ᵥ f l + if h : 0 < (l : ℕ) then D ⟨i, i', a⟩ *ᵥ f (predF l h) else 0 := rfl

/-- Multiplication by `t` on the vertex spaces. -/
def tauLin (j m : ℕ) : (Fin j → Fin m → k) →ₗ[k] (Fin j → Fin m → k) where
  toFun f l := if h : 0 < (l : ℕ) then f (predF l h) else 0
  map_add' f g := by funext l; by_cases h : 0 < (l : ℕ) <;> simp [h]
  map_smul' c f := by funext l; by_cases h : 0 < (l : ℕ) <;> simp [h]

lemma tauLin_apply (j m : ℕ) (f : Fin j → Fin m → k) (l : Fin j) :
    tauLin j m f l = if h : 0 < (l : ℕ) then f (predF l h) else 0 := rfl

/-- Multiplication by `t`. -/
def tauHom (j : ℕ) : HomSp (tw V D j) (tw V D j) :=
  HomSp.mk' (fun i => tauLin j (β i)) (by
    intro i i' a f
    funext l
    show V ⟨i, i', a⟩ *ᵥ tauLin j (β i) f l +
        (if h : 0 < (l : ℕ) then D ⟨i, i', a⟩ *ᵥ tauLin j (β i) f (predF l h) else 0) =
      tauLin j (β i') (twArr V D j ⟨i, i', a⟩ f) l
    simp only [tauLin_apply, twArr_apply]
    by_cases hl : 0 < (l : ℕ)
    · simp only [hl, dif_pos]
      by_cases hl2 : 0 < (predF l hl : ℕ)
      · simp only [hl2, dif_pos]
      · simp only [hl2, dif_neg, not_false_eq_true, Matrix.mulVec_zero]
    · simp only [hl, dif_neg, not_false_eq_true, Matrix.mulVec_zero, add_zero])

lemma tauHom_apply (j : ℕ) (i : Fin n) (f : Fin j → Fin (β i) → k) (l : Fin j) :
    (tauHom V D j).1 i f l = if h : 0 < (l : ℕ) then f (predF l h) else 0 := rfl

/-- The socle inclusion on vertex spaces. -/
def socLin (j m : ℕ) : (Fin m → k) →ₗ[k] (Fin j → Fin m → k) where
  toFun v l := if (l : ℕ) + 1 = j then v else 0
  map_add' v w := by funext l; by_cases h : (l : ℕ) + 1 = j <;> simp [h]
  map_smul' c v := by funext l; by_cases h : (l : ℕ) + 1 = j <;> simp [h]

lemma socLin_apply (j m : ℕ) (v : Fin m → k) (l : Fin j) :
    socLin j m v l = if (l : ℕ) + 1 = j then v else 0 := rfl

lemma socLin_pred (j m : ℕ) (v : Fin m → k) (l : Fin j) (h : 0 < (l : ℕ)) :
    socLin (k := k) j m v (predF l h) = 0 := by
  rw [socLin_apply, if_neg]
  simp only [predF]; have := l.2; omega

/-- The socle map `v ↦ v t^{j-1}`. -/
def socHom (j : ℕ) : HomSp (ofM V) (tw V D j) :=
  HomSp.mk' (fun i => socLin j (β i)) (by
    intro i i' a v
    funext l
    show V ⟨i, i', a⟩ *ᵥ socLin j (β i) v l +
        (if h : 0 < (l : ℕ) then D ⟨i, i', a⟩ *ᵥ socLin j (β i) v (predF l h) else 0) =
      socLin j (β i') (V ⟨i, i', a⟩ *ᵥ v) l
    have hp : ∀ h : 0 < (l : ℕ), ¬ ((predF l h : ℕ) + 1 = j) := fun h => by
      simp only [predF]; have := l.2; omega
    simp only [socLin_apply]
    by_cases hl : (l : ℕ) + 1 = j <;> by_cases h0 : 0 < (l : ℕ) <;> simp [hl, h0, hp])

lemma socHom_apply (j : ℕ) (i : Fin n) (v : Fin (β i) → k) (l : Fin j) :
    (socHom V D j).1 i v l = if (l : ℕ) + 1 = j then v else 0 := rfl

/-- The component maps of a homomorphism into the tower. -/
def compMat {j : ℕ} {γ : Fin n → ℕ} {M : MR k B0 γ} (X : HomSp (ofM M) (tw V D j)) (l : Fin j) :
    VM k γ β := fun i =>
  LinearMap.toMatrix' (LinearMap.proj l ∘ₗ (X.1 i : (Fin (γ i) → k) →ₗ[k] (Fin j → Fin (β i) → k)))

lemma compMat_mulVec {j : ℕ} {γ : Fin n → ℕ} {M : MR k B0 γ} (X : HomSp (ofM M) (tw V D j)) (l : Fin j)
    (i : Fin n) (v : Fin (γ i) → k) : compMat V D X l i *ᵥ v = X.1 i v l := by
  rw [compMat, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']; rfl

/-- The hom equations for the components. -/
lemma compMat_eq {j : ℕ} {γ : Fin n → ℕ} {M : MR k B0 γ} (X : HomSp (ofM M) (tw V D j)) (l : Fin j)
    (q : ST.Arrow B0) :
    V q * compMat V D X l q.1 + (if h : 0 < (l : ℕ) then D q * compMat V D X (predF l h) q.1 else 0) =
      compMat V D X l q.2.1 * M q := by
  obtain ⟨i, i', a⟩ := q
  apply Matrix.toLin'.injective
  apply LinearMap.ext; intro v
  have hc := congrFun (HomSp.comm X i i' a v) l
  rw [tw_arr_apply] at hc
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
    compMat_mulVec, ← Matrix.mulVec_mulVec, compMat_mulVec]
  split_ifs with h
  · rw [dif_pos h] at hc
    rw [← Matrix.mulVec_mulVec, compMat_mulVec]
    exact hc
  · rw [dif_neg h] at hc
    rw [Matrix.zero_mulVec, add_zero]
    rw [add_zero] at hc
    exact hc

end Def

/-! ### `Hom(V, tw m)` -/

section HomV

variable {V D : MR k B0 β}
  (hb : ∀ e : VM k β β, IsHomM V V e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
  (hD : ∀ h : VM k β β, deltaM V h ≠ D)

include hb hD in
/-- **`Hom(V, tw j) = k · soc`.** -/
theorem hom_V_tw {j : ℕ} (X : HomSp (ofM V) (tw V D j)) : ∃ c : k, X = c • socHom V D j := by
  classical
  -- all components below the top one vanish; the top one is scalar
  have key : ∀ l : Fin j, (l : ℕ) + 1 < j → compMat V D X l = 0 := by
    intro l
    induction' hl : (l : ℕ) using Nat.strong_induction_on with m ih generalizing l
    intro hlt
    -- the component `l` is an endomorphism of `V`
    have hend : IsHomM V V (compMat V D X l) := by
      intro q
      have := compMat_eq V D X l q
      by_cases h0 : 0 < (l : ℕ)
      · rw [dif_pos h0, ih _ (by simp only [predF]; omega) (predF l h0) rfl (by simp only [predF]; omega)] at this
        simp only [Pi.zero_apply, Matrix.mul_zero, add_zero] at this
        exact this.symm
      · rw [dif_neg h0, add_zero] at this
        exact this.symm
    obtain ⟨c, hc⟩ := hb _ hend
    -- the next component gives `δ(X_{l+1}) = -c D`
    set l' : Fin j := ⟨(l : ℕ) + 1, by omega⟩
    have hnext : ∀ q : ST.Arrow B0,
        V q * compMat V D X l' q.1 - compMat V D X l' q.2.1 * V q = -(c • D q) := by
      intro q
      have := compMat_eq V D X l' q
      rw [dif_pos (show 0 < (l' : ℕ) by simp [l'])] at this
      have hpred : predF l' (show 0 < (l' : ℕ) by simp [l']) = l := Fin.ext (by simp [predF, l'])
      rw [hpred, hc] at this
      simp only [Matrix.mul_smul, Matrix.mul_one] at this
      rw [← this]; abel
    by_contra hne
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hne; rw [hc]; funext i; simp
    apply hD (fun i => (-c⁻¹) • compMat V D X l' i)
    funext q
    show V q * ((-c⁻¹) • compMat V D X l' q.1) - ((-c⁻¹) • compMat V D X l' q.2.1) * V q = D q
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, hnext q, smul_neg, smul_smul, neg_mul,
      inv_mul_cancel₀ hc0, neg_smul, one_smul, neg_neg]
  by_cases hj : j = 0
  · subst hj
    refine ⟨0, ?_⟩
    apply HomSp.ext'
    intro i v; funext l; exact l.elim0
  -- the top component is scalar
  set top : Fin j := ⟨j - 1, by omega⟩
  have hend : IsHomM V V (compMat V D X top) := by
    intro q
    have := compMat_eq V D X top q
    by_cases h0 : 0 < (top : ℕ)
    · rw [dif_pos h0, key (predF top h0) (by simp only [predF, top]; omega)] at this
      simp only [Pi.zero_apply, Matrix.mul_zero, add_zero] at this
      exact this.symm
    · rw [dif_neg h0, add_zero] at this
      exact this.symm
  obtain ⟨c, hc⟩ := hb _ hend
  refine ⟨c, ?_⟩
  apply HomSp.ext'
  intro i v
  funext l
  rw [← compMat_mulVec]
  change _ = c • (socHom V D j).1 i v l
  rw [socHom_apply]
  by_cases hl : (l : ℕ) + 1 = j
  · have : l = top := Fin.ext (by simp [top]; omega)
    rw [this, hc, if_pos (by simp [top]; omega), Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [key l (by have := l.2; omega), if_neg hl]
    simp

end HomV

/-! ### `dim Hom(tw j, tw m) ≤ j` -/

section Incl

variable (V D : MR k B0 β)

/-- The inclusion `k[t]/t^j → t·k[t]/t^{j+1}` on vertex spaces. -/
def inclLin (j m : ℕ) : (Fin j → Fin m → k) →ₗ[k] (Fin (j + 1) → Fin m → k) where
  toFun f l := if h : 0 < (l : ℕ) then f ⟨l - 1, by omega⟩ else 0
  map_add' f g := by
    funext l
    by_cases h : 0 < (l : ℕ)
    · simp only [Pi.add_apply, dif_pos h]
    · simp only [Pi.add_apply, dif_neg h, add_zero]
  map_smul' c f := by
    funext l
    by_cases h : 0 < (l : ℕ)
    · simp only [Pi.smul_apply, dif_pos h, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg h, smul_zero]

lemma inclLin_apply (j m : ℕ) (f : Fin j → Fin m → k) (l : Fin (j + 1)) :
    inclLin j m f l = if h : 0 < (l : ℕ) then f ⟨l - 1, by omega⟩ else 0 := rfl

/-- The inclusion `tw j → tw (j+1)` (image `t · tw (j+1)`). -/
def inclHom (j : ℕ) : HomSp (tw V D j) (tw V D (j + 1)) :=
  HomSp.mk' (fun i => inclLin j (β i)) (by
    intro i i' a f
    funext l
    show V ⟨i, i', a⟩ *ᵥ inclLin j (β i) f l +
        (if h : 0 < (l : ℕ) then D ⟨i, i', a⟩ *ᵥ inclLin j (β i) f (predF l h) else 0) =
      inclLin j (β i') (twArr V D j ⟨i, i', a⟩ f) l
    simp only [inclLin_apply, twArr_apply]
    by_cases hl : 0 < (l : ℕ)
    · simp only [hl, dif_pos]
      by_cases hl2 : 0 < (predF l hl : ℕ)
      · have hl3 : 0 < ((⟨(l : ℕ) - 1, by omega⟩ : Fin j) : ℕ) := hl2
        rw [dif_pos hl2, dif_pos hl3]
        rfl
      · have hl3 : ¬ 0 < ((⟨(l : ℕ) - 1, by omega⟩ : Fin j) : ℕ) := hl2
        rw [dif_neg hl2, dif_neg hl3, Matrix.mulVec_zero]
    · simp only [hl, dif_neg, not_false_eq_true, Matrix.mulVec_zero, add_zero])

/-- The bottom inclusion `v ↦ v · 1` on vertex spaces (not a homomorphism). -/
def botLin (j m : ℕ) : (Fin m → k) →ₗ[k] (Fin j → Fin m → k) where
  toFun v l := if (l : ℕ) = 0 then v else 0
  map_add' v w := by funext l; by_cases h : (l : ℕ) = 0 <;> simp [h]
  map_smul' c v := by funext l; by_cases h : (l : ℕ) = 0 <;> simp [h]

lemma botLin_apply (j m : ℕ) (v : Fin m → k) (l : Fin j) :
    botLin j m v l = if (l : ℕ) = 0 then v else 0 := rfl

/-- The top projection `tw (j+1) → V`, `f ↦ f_0`. -/
def topHom (j : ℕ) : HomSp (tw V D (j + 1)) (ofM V) :=
  HomSp.mk' (fun i => LinearMap.proj (0 : Fin (j + 1))) (by
    intro i i' a f
    show V ⟨i, i', a⟩ *ᵥ f 0 = twArr V D (j + 1) ⟨i, i', a⟩ f 0
    rw [twArr_apply, dif_neg (by simp), add_zero])

/-- The shift `f ↦ (f_1, …, f_j)`. -/
def shiftLin (j m : ℕ) : (Fin (j + 1) → Fin m → k) →ₗ[k] (Fin j → Fin m → k) where
  toFun f l := f l.succ
  map_add' f g := rfl
  map_smul' c f := rfl

lemma decomp_bot_incl (j m : ℕ) (f : Fin (j + 1) → Fin m → k) :
    f = botLin (j + 1) m (f 0) + inclLin j m (shiftLin j m f) := by
  funext l
  simp only [Pi.add_apply, botLin_apply, inclLin_apply, shiftLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hl : (l : ℕ) = 0
  · have : l = 0 := Fin.ext hl
    subst this; simp
  · rw [if_neg hl, dif_pos (by omega), zero_add]
    congr 1; ext; simp; omega

lemma twArr_bot (j : ℕ) (q : ST.Arrow B0) (v : Fin (β q.1) → k) :
    twArr V D (j + 1) q (botLin (j + 1) (β q.1) v) =
      botLin (j + 1) (β q.2.1) (V q *ᵥ v) + inclLin j (β q.2.1) (botLin j (β q.2.1) (D q *ᵥ v)) := by
  funext l
  simp only [twArr_apply, botLin_apply, inclLin_apply, Pi.add_apply]
  by_cases hl : (l : ℕ) = 0
  · simp [hl]
  · rw [if_neg hl, if_neg hl, Matrix.mulVec_zero, zero_add, dif_pos (by omega), dif_pos (by omega)]
    simp only [predF]
    by_cases h1 : (l : ℕ) - 1 = 0
    · rw [if_pos h1, if_pos h1]; simp
    · rw [if_neg h1, if_neg h1, Matrix.mulVec_zero]; simp

end Incl

section Bound

variable {V D : MR k B0 β}
  (hb : ∀ e : VM k β β, IsHomM V V e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
  (hD : ∀ h : VM k β β, deltaM V h ≠ D)

include hb hD in
lemma finrank_hom_V_tw_le (m : ℕ) : finrank k (HomSp (ofM V) (tw V D m)) ≤ 1 := by
  have hsp : (⊤ : Submodule k (HomSp (ofM V) (tw V D m))) = Submodule.span k {socHom V D m} := by
    apply le_antisymm _ le_top
    intro X _
    obtain ⟨c, rfl⟩ := hom_V_tw hb hD X
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  rw [← finrank_top, hsp]
  exact (finrank_span_le_card ({socHom V D m} : Set _)).trans (by simp)

include hb hD in
/-- **`dim Hom(tw j, tw m) ≤ j`.** -/
theorem finrank_hom_tw_le (m : ℕ) : ∀ j : ℕ, finrank k (HomSp (tw V D j) (tw V D m)) ≤ j := by
  intro j
  induction j with
  | zero =>
    rw [Nat.le_zero, Module.finrank_zero_iff]
    constructor
    intro X Y
    apply HomSp.ext'
    intro i f
    have : f = 0 := funext fun l => l.elim0
    rw [this, map_zero, map_zero]
  | succ j ih =>
    let ρ : HomSp (tw V D (j + 1)) (tw V D m) →ₗ[k] HomSp (tw V D j) (tw V D m) :=
      (HomSp.compL (tw V D j) (tw V D (j + 1)) (tw V D m)).flip (inclHom V D j)
    have hρ : ∀ X, ρ X = HomSp.comp X (inclHom V D j) := fun X => rfl
    -- the kernel embeds into `Hom(V, tw m)`
    let κ : LinearMap.ker ρ →ₗ[k] HomSp (ofM V) (tw V D m) :=
      { toFun := fun X => HomSp.mk' (fun i => X.1.1 i ∘ₗ botLin (j + 1) (β i)) (by
          intro i i' a v
          have hX0 : HomSp.comp X.1 (inclHom V D j) = 0 := by rw [← hρ]; exact X.2
          change (tw V D m).arr i i' a (X.1.1 i (botLin (j + 1) (β i) v)) =
            X.1.1 i' (botLin (j + 1) (β i') (V ⟨i, i', a⟩ *ᵥ v))
          rw [HomSp.comm X.1 i i' a]
          change X.1.1 i' (twArr V D (j + 1) ⟨i, i', a⟩ (botLin (j + 1) (β i) v)) = _
          rw [twArr_bot, map_add]
          have := congrArg (fun g : HomSp (tw V D j) (tw V D m) => g.1 i'
            (botLin j (β i') (D ⟨i, i', a⟩ *ᵥ v))) hX0
          simp only [HomSp.comp_apply, LinearMap.comp_apply] at this
          change X.1.1 i' (inclLin j (β i') _) = _ at this
          rw [this]
          exact add_zero _)
        map_add' := fun X Y => by apply HomSp.ext'; intro i v; rfl
        map_smul' := fun c X => by apply HomSp.ext'; intro i v; rfl }
    have hκ : Function.Injective κ := by
      intro X Y hXY
      apply Subtype.ext
      apply HomSp.ext'
      intro i f
      have hX0 : HomSp.comp X.1 (inclHom V D j) = 0 := by rw [← hρ]; exact X.2
      have hY0 : HomSp.comp Y.1 (inclHom V D j) = 0 := by rw [← hρ]; exact Y.2
      have h1 := congrArg (fun g : HomSp (ofM V) (tw V D m) => g.1 i (f 0)) hXY
      change X.1.1 i (botLin (j + 1) (β i) (f 0)) = Y.1.1 i (botLin (j + 1) (β i) (f 0)) at h1
      have hx := congrArg (fun g : HomSp (tw V D j) (tw V D m) => g.1 i (shiftLin j (β i) f)) hX0
      have hy := congrArg (fun g : HomSp (tw V D j) (tw V D m) => g.1 i (shiftLin j (β i) f)) hY0
      simp only [HomSp.comp_apply, LinearMap.comp_apply] at hx hy
      change X.1.1 i (inclLin j (β i) _) = _ at hx
      change Y.1.1 i (inclLin j (β i) _) = _ at hy
      rw [decomp_bot_incl j (β i) f, map_add, map_add, h1, hx, hy]
    have hker : finrank k (LinearMap.ker ρ) ≤ 1 :=
      (LinearMap.finrank_le_finrank_of_injective hκ).trans (finrank_hom_V_tw_le hb hD m)
    have hrange : finrank k (LinearMap.range ρ) ≤ j := (Submodule.finrank_le _).trans ih
    have := LinearMap.finrank_range_add_finrank_ker ρ
    omega

end Bound

/-! ### Powers of `τ`, the endomorphism ring, indecomposability -/

section Tau

variable (V D : MR k B0 β)

lemma tau_pow_apply (m : ℕ) (i : Fin n) (a : ℕ) (f : Fin m → Fin (β i) → k) (l : Fin m) :
    ((tauHom V D m).1 i ^ a) f l = if h : a ≤ (l : ℕ) then f ⟨l - a, by omega⟩ else 0 := by
  induction a generalizing l with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', Module.End.mul_apply]
    change tauLin m (β i) (((tauHom V D m).1 i ^ a) f) l = _
    rw [tauLin_apply]
    by_cases hl : 0 < (l : ℕ)
    · rw [dif_pos hl, ih]
      simp only [predF]
      by_cases ha : a ≤ (l : ℕ) - 1
      · rw [dif_pos ha, dif_pos (by omega)]
        congr 1; ext; simp; omega
      · rw [dif_neg ha, dif_neg (by omega)]
    · rw [dif_neg hl, dif_neg (by omega)]

lemma tau_pow_m (m : ℕ) (i : Fin n) : (tauHom V D m).1 i ^ m = 0 := by
  apply LinearMap.ext; intro f; funext l
  rw [tau_pow_apply, dif_neg (by have := l.2; omega)]; rfl

lemma npow_tau_m (m : ℕ) : HomSp.npow (tauHom V D m) m = 0 := by
  apply HomSp.ext'; intro i f
  rw [HomSp.npow_apply, tau_pow_m]; rfl

/-- The socle map is nonzero. -/
lemma socHom_ne_zero {m : ℕ} (hm : 0 < m) {i0 : Fin n} (hi0 : 0 < β i0) : socHom V D m ≠ 0 := by
  intro h
  have := congrArg (fun g : HomSp (ofM V) (tw V D m) => g.1 i0 (fun _ => 1) ⟨m - 1, by omega⟩ ⟨0, hi0⟩) h
  change (socLin m (β i0) (fun _ => (1 : k)) ⟨m - 1, by omega⟩) ⟨0, hi0⟩ = 0 at this
  rw [socLin_apply, if_pos (by simp; omega)] at this
  exact one_ne_zero this

/-- Elements killed by `τ` are in the socle. -/
lemma eq_soc_of_tau {m : ℕ} (hm : 0 < m) {i : Fin n} {w : Fin m → Fin (β i) → k}
    (hw : (tauHom V D m).1 i w = 0) : w = socLin m (β i) (w ⟨m - 1, by omega⟩) := by
  funext l
  rw [socLin_apply]
  by_cases hl : (l : ℕ) + 1 = m
  · rw [if_pos hl]; congr 1; ext; simp; omega
  · rw [if_neg hl]
    have := congrFun hw ⟨l + 1, by have := l.2; omega⟩
    rw [tauHom_apply, dif_pos (by simp)] at this
    have h2 : predF (⟨l + 1, by have := l.2; omega⟩ : Fin m) (by simp) = l := Fin.ext (by simp [predF])
    rw [h2] at this
    exact this

end Tau

section EndRing

variable {V D : MR k B0 β}
  (hb : ∀ e : VM k β β, IsHomM V V e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
  (hD : ∀ h : VM k β β, deltaM V h ≠ D)

/-- The powers `τ^a`, `a < m`. -/
def tauPow (V D : MR k B0 β) (m : ℕ) (a : Fin m) : HomSp (tw V D m) (tw V D m) :=
  HomSp.npow (tauHom V D m) a

lemma tauPow_linearIndependent {m : ℕ} {i0 : Fin n} (hi0 : 0 < β i0) :
    LinearIndependent k (tauPow V D m) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  set x : Fin m → Fin (β i0) → k := botLin m (β i0) (fun _ => 1)
  let ev : HomSp (tw V D m) (tw V D m) →ₗ[k] k :=
    (LinearMap.proj (⟨0, hi0⟩ : Fin (β i0))) ∘ₗ (LinearMap.proj a) ∘ₗ
      (LinearMap.applyₗ (R := k) x) ∘ₗ (LinearMap.proj i0) ∘ₗ (HomSp (tw V D m) (tw V D m)).subtype
  have hev : ∀ b : Fin m, ev (tauPow V D m b) = if (b : ℕ) = a then 1 else 0 := by
    intro b
    show ((HomSp.npow (tauHom V D m) b).1 i0 x) a ⟨0, hi0⟩ = _
    rw [HomSp.npow_apply, tau_pow_apply]
    by_cases h : (b : ℕ) ≤ (a : ℕ)
    · rw [dif_pos h]
      simp only [x, botLin_apply]
      by_cases hba : (b : ℕ) = a
      · rw [if_pos (by omega), if_pos hba]
      · rw [if_neg (by omega), if_neg hba]; rfl
    · rw [dif_neg h, if_neg (by omega)]; rfl
  have := congrArg ev hc
  rw [map_sum, map_zero] at this
  simp only [map_smul, hev, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h))])
    (by simp)] at this
  simpa using this

include hb hD in
/-- **`End(tw m) = span{τ^a : a < m}`.** -/
theorem end_tw_span {m : ℕ} {i0 : Fin n} (hi0 : 0 < β i0) (e : HomSp (tw V D m) (tw V D m)) :
    ∃ c : Fin m → k, e = ∑ a, c a • tauPow V D m a := by
  have hli := tauPow_linearIndependent (V := V) (D := D) (m := m) hi0
  have hle := hli.fintype_card_le_finrank
  have hfr := finrank_hom_tw_le hb hD m m
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp at hle ⊢; omega)
  have he : e ∈ Submodule.span k (Set.range (tauPow V D m)) := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 he
  exact ⟨c, hc.symm⟩

include hb hD in
lemma end_comm_tau {m : ℕ} {i0 : Fin n} (hi0 : 0 < β i0) (e : HomSp (tw V D m) (tw V D m)) (i : Fin n) :
    e.1 i ∘ₗ (tauHom V D m).1 i = (tauHom V D m).1 i ∘ₗ e.1 i := by
  obtain ⟨c, rfl⟩ := end_tw_span hb hD hi0 e
  have hcomm : ∀ a : Fin m, HomSp.comp (tauPow V D m a) (tauHom V D m) =
      HomSp.comp (tauHom V D m) (tauPow V D m a) := by
    intro a; apply HomSp.ext'; intro j f
    simp only [HomSp.comp_apply, LinearMap.comp_apply, tauPow, HomSp.npow_apply]
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, (Commute.self_pow ((tauHom V D m).1 j) a).eq]
  have h1 : HomSp.comp (∑ a, c a • tauPow V D m a) (tauHom V D m) =
      HomSp.comp (tauHom V D m) (∑ a, c a • tauPow V D m a) := by
    have e1 := map_sum ((HomSp.compL (tw V D m) (tw V D m) (tw V D m)).flip (tauHom V D m))
      (fun a => c a • tauPow V D m a) Finset.univ
    have e2 := map_sum (HomSp.compL (tw V D m) (tw V D m) (tw V D m) (tauHom V D m))
      (fun a => c a • tauPow V D m a) Finset.univ
    simp only [LinearMap.flip_apply, HomSp.compL_apply, map_smul, LinearMap.smul_apply] at e1 e2
    rw [e1, e2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hcomm a]
  exact congrArg (fun g : HomSp (tw V D m) (tw V D m) => g.1 i) h1

include hb hD in
lemma idem_eq_zero_of_soc {m : ℕ} (hm : 0 < m) {i0 : Fin n} (hi0 : 0 < β i0)
    (e : HomSp (tw V D m) (tw V D m)) (he : HomSp.comp e e = e)
    (hs : HomSp.comp e (socHom V D m) = 0) : e = 0 := by
  classical
  by_contra hne
  have : ∃ i f, e.1 i f ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hne (HomSp.ext' fun i f => hcon i f)
  obtain ⟨i, f, hf⟩ := this
  set t := (tauHom V D m).1 i
  have hex : ∃ a, (t ^ (a + 1)) (e.1 i f) = 0 := ⟨m, by
    rw [pow_succ', Module.End.mul_apply, tau_pow_m, LinearMap.zero_apply, map_zero]⟩
  set a := Nat.find hex
  have hw0 : (t ^ a) (e.1 i f) ≠ 0 := by
    by_cases ha : a = 0
    · rw [ha, pow_zero]; exact hf
    · have := Nat.find_min hex (show a - 1 < a by omega)
      rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)] at this
  have hw1 : t ((t ^ a) (e.1 i f)) = 0 := by
    have := Nat.find_spec hex
    rwa [pow_succ', Module.End.mul_apply] at this
  set w := (t ^ a) (e.1 i f)
  have hcomm : ∀ b : ℕ, (t ^ b) ∘ₗ e.1 i = e.1 i ∘ₗ (t ^ b) := by
    intro b
    induction b with
    | zero => rw [pow_zero]; rfl
    | succ b ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih, ← LinearMap.comp_assoc,
        ← end_comm_tau hb hD hi0 e i, LinearMap.comp_assoc, ← Module.End.mul_eq_comp]
  have hwe : e.1 i w = w := by
    have h1 : w = e.1 i ((t ^ a) f) := LinearMap.congr_fun (hcomm a) f
    have h2 := congrArg (fun g : HomSp (tw V D m) (tw V D m) => g.1 i ((t ^ a) f)) he
    simp only [HomSp.comp_apply, LinearMap.comp_apply] at h2
    rw [h1, h2]
  have hsoc := eq_soc_of_tau V D hm hw1
  have : e.1 i w = 0 := by
    rw [hsoc]
    have := congrArg (fun g : HomSp (ofM V) (tw V D m) => g.1 i (w ⟨m - 1, by omega⟩)) hs
    simpa using this
  exact hw0 (hwe.symm.trans this)

include hb hD in
/-- **The tower is indecomposable.** -/
theorem tw_isIndec {m : ℕ} (hm : 0 < m) {i0 : Fin n} (hi0 : 0 < β i0) : IsIndec (tw V D m) := by
  rw [isIndec_iff_idem]
  refine ⟨fun h => ?_, fun e he => ?_⟩
  · have := congrFun h i0
    simp only [Rep.dimv, Pi.zero_apply, Nat.cast_eq_zero] at this
    change finrank k (Fin m → Fin (β i0) → k) = 0 at this
    have h2 : finrank k (Fin m → Fin (β i0) → k) = m * β i0 := by
      rw [Module.finrank_pi_fintype]; simp
    rw [h2] at this
    exact (Nat.mul_pos hm hi0).ne' this
  obtain ⟨c, hc⟩ := hom_V_tw hb hD (HomSp.comp e (socHom V D m))
  have hsoc := socHom_ne_zero V D hm hi0
  have hcc : c * c = c := by
    have h1 : HomSp.comp e (HomSp.comp e (socHom V D m)) = c • HomSp.comp e (socHom V D m) := by
      conv_lhs => rw [hc]
      exact map_smul (HomSp.compL _ _ _ e) c (socHom V D m)
    rw [← HomSp.comp_assoc, he, hc, smul_smul] at h1
    have h2 : (c - c * c) • socHom V D m = 0 := by
      have := sub_smul c (c * c) (socHom V D m)
      rw [this, h1, sub_self]
    have := (smul_eq_zero.1 h2).resolve_right hsoc
    exact (sub_eq_zero.1 this).symm
  rcases (show c = 0 ∨ c = 1 by
    have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcc, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)) with h0 | h1
  · left
    exact idem_eq_zero_of_soc hb hD hm hi0 e he (by rw [hc, h0, zero_smul])
  · right
    have h1e : HomSp.id (tw V D m) - e = 0 := by
      apply idem_eq_zero_of_soc hb hD hm hi0
      · apply HomSp.ext'; intro i f
        have := congrArg (fun g : HomSp (tw V D m) (tw V D m) => g.1 i f) he
        simp only [HomSp.comp_apply, LinearMap.comp_apply] at this
        simp [map_sub, this]
      · apply HomSp.ext'; intro i v
        have := congrArg (fun g : HomSp (ofM V) (tw V D m) => g.1 i v) hc
        simp only [HomSp.comp_apply, LinearMap.comp_apply] at this
        simp [this, h1]
    exact (sub_eq_zero.1 h1e).symm

end EndRing

/-! ### Isomorphic towers have isomorphic bricks -/

section IsoTw

variable {V D V' D' : MR k B0 β}

lemma conj_pow {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : M ≃ₗ[k] N) (t : N →ₗ[k] N) (j : ℕ) :
    ((φ.symm : N →ₗ[k] M) ∘ₗ t ∘ₗ (φ : M →ₗ[k] N)) ^ j =
      (φ.symm : N →ₗ[k] M) ∘ₗ (t ^ j) ∘ₗ (φ : M →ₗ[k] N) := by
  induction j with
  | zero => ext x; simp
  | succ j ih =>
    rw [pow_succ', ih, pow_succ']
    ext x; simp [Module.End.mul_apply]

/-- An isomorphism of towers maps the socle into the socle. -/
lemma iso_soc
    (hb : ∀ e : VM k β β, IsHomM V V e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
    (hD : ∀ h : VM k β β, deltaM V h ≠ D) {m : ℕ} (hm : 0 < m) {i0 : Fin n} (hi0 : 0 < β i0)
    (φ : RepIso (tw V D m) (tw V' D' m)) (i : Fin n) (v : Fin (β i) → k) :
    φ.e i (socLin m (β i) v) = socLin m (β i) (φ.e i (socLin m (β i) v) ⟨m - 1, by omega⟩) := by
  let A : HomSp (tw V D m) (tw V D m) := HomSp.comp φ.symm.hom (HomSp.comp (tauHom V' D' m) φ.hom)
  obtain ⟨c, hc⟩ := hom_V_tw hb hD (HomSp.comp A (socHom V D m))
  have hA : ∀ j, A.1 j = ((φ.e j).symm : _ →ₗ[k] _) ∘ₗ (tauHom V' D' m).1 j ∘ₗ (φ.e j : _ →ₗ[k] _) :=
    fun j => rfl
  have hAm : ∀ j, A.1 j ^ m = 0 := by
    intro j
    rw [hA, conj_pow, tau_pow_m]
    ext x; simp
  have hAs : ∀ j (w : Fin (β j) → k), A.1 j (socLin m (β j) w) = c • socLin m (β j) w := by
    intro j w
    have := congrArg (fun g : HomSp (ofM V) (tw V D m) => g.1 j w) hc
    simpa using this
  have hc0 : c = 0 := by
    have hpow : ∀ a : ℕ, (A.1 i0 ^ a) (socLin m (β i0) (fun _ => 1)) = c ^ a • socLin m (β i0) (fun _ => 1) := by
      intro a
      induction a with
      | zero => simp
      | succ a ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hAs, smul_smul, pow_succ]
    have h0 := hpow m
    rw [hAm, LinearMap.zero_apply] at h0
    have hne : socLin (k := k) m (β i0) (fun _ => 1) ≠ 0 := by
      intro h
      have := congrFun (congrFun h ⟨m - 1, by omega⟩) ⟨0, hi0⟩
      rw [socLin_apply, if_pos (by simp; omega)] at this
      exact one_ne_zero this
    have := (smul_eq_zero.1 h0.symm).resolve_right hne
    exact pow_eq_zero_iff (by omega) |>.1 this
  -- `τ' (φ (soc v)) = 0`
  have htau : (tauHom V' D' m).1 i (φ.e i (socLin m (β i) v)) = 0 := by
    have h1 := hAs i v
    rw [hc0, zero_smul, hA] at h1
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    have := congrArg (φ.e i) h1
    rwa [LinearEquiv.apply_symm_apply, map_zero] at this
  exact eq_soc_of_tau V' D' hm htau

/-- The brick component of an isomorphism of towers. -/
def isoTop {m : ℕ} (hm : 0 < m) (φ : RepIso (tw V D m) (tw V' D' m)) (i : Fin n) :
    (Fin (β i) → k) →ₗ[k] (Fin (β i) → k) :=
  (LinearMap.proj (⟨m - 1, by omega⟩ : Fin m)) ∘ₗ
    (φ.e i : (Fin m → Fin (β i) → k) →ₗ[k] (Fin m → Fin (β i) → k)) ∘ₗ socLin m (β i)

/-- **Isomorphic towers have isomorphic bricks.** -/
theorem iso_of_tw_iso
    (hb : ∀ e : VM k β β, IsHomM V V e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
    (hD : ∀ h : VM k β β, deltaM V h ≠ D)
    (hb' : ∀ e : VM k β β, IsHomM V' V' e → ∃ c : k, e = fun i => c • (1 : Matrix (Fin (β i)) (Fin (β i)) k))
    (hD' : ∀ h : VM k β β, deltaM V' h ≠ D') {m : ℕ} (hm : 0 < m) {i0 : Fin n} (hi0 : 0 < β i0)
    (φ : RepIso (tw V D m) (tw V' D' m)) : Nonempty (RepIso (ofM V) (ofM V')) := by
  have hs := iso_soc hb hD hm hi0 φ
  have hs' := iso_soc hb' hD' hm hi0 φ.symm
  have hsocinj : ∀ (j : Fin n) (x y : Fin (β j) → k), socLin (k := k) m (β j) x = socLin m (β j) y → x = y := by
    intro j x y h
    have := congrFun h ⟨m - 1, by omega⟩
    simpa [socLin_apply, show m - 1 + 1 = m by omega] using this
  have inv1 : ∀ j x, isoTop hm φ.symm j (isoTop hm φ j x) = x := by
    intro j x
    simp only [isoTop, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [← hs j x]
    change (φ.e j).symm (φ.e j _) _ = x
    rw [LinearEquiv.symm_apply_apply, socLin_apply, if_pos (by simp; omega)]
  have inv2 : ∀ j x, isoTop hm φ j (isoTop hm φ.symm j x) = x := by
    intro j x
    simp only [isoTop, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.proj_apply]
    rw [← hs' j x]
    change φ.e j ((φ.e j).symm _) _ = x
    rw [LinearEquiv.apply_symm_apply, socLin_apply, if_pos (by simp; omega)]
  refine ⟨⟨fun j => LinearEquiv.ofLinear (isoTop hm φ j) (isoTop hm φ.symm j)
    (LinearMap.ext fun x => inv2 j x) (LinearMap.ext fun x => inv1 j x), fun j j' a x => ?_⟩⟩
  change V' ⟨j, j', a⟩ *ᵥ isoTop hm φ j x = isoTop hm φ j' (V ⟨j, j', a⟩ *ᵥ x)
  apply hsocinj
  -- both sides are `φ (soc (V x))`
  have e1 : socLin m (β j') (V' ⟨j, j', a⟩ *ᵥ isoTop hm φ j x) =
      (tw V' D' m).arr j j' a (socLin m (β j) (isoTop hm φ j x)) :=
    (HomSp.comm (socHom V' D' m) j j' a (isoTop hm φ j x)).symm
  have e2 : socLin m (β j) (isoTop hm φ j x) = φ.e j (socLin m (β j) x) := (hs j x).symm
  have e3 : socLin m (β j') (isoTop hm φ j' (V ⟨j, j', a⟩ *ᵥ x)) =
      φ.e j' (socLin m (β j') (V ⟨j, j', a⟩ *ᵥ x)) := (hs j' _).symm
  rw [e1, e2, e3, φ.comm]
  congr 1
  exact HomSp.comm (socHom V D m) j j' a x

end IsoTw

/-! ### Matrix form of the tower -/

section MatForm

variable (V D : MR k B0 β)

/-- The dimension vector `m β`. -/
abbrev towDim (m : ℕ) (β : Fin n → ℕ) : Fin n → ℕ := fun i => m * β i

/-- The matrices of the tower, indexed by `Fin (m * βᵢ) ≃ Fin m × Fin βᵢ`. -/
def towerM (m : ℕ) : MR k B0 (towDim m β) := fun q => Matrix.of fun x y =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm y).1 then
    V q (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
  else if ((finProdFinEquiv.symm x).1 : ℕ) = (finProdFinEquiv.symm y).1 + 1 then
    D q (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2
  else 0

lemma towerM_map {L : Type} [Field L] (f : k →+* L) (m : ℕ) :
    MR.map f (towerM V D m) = towerM (MR.map f V) (MR.map f D) m := by
  funext q; ext x y
  simp only [MR.map, towerM, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- The vertex isomorphism `k^{m βᵢ} ≅ (k^{βᵢ})^m`. -/
def towE (m b : ℕ) : (Fin (m * b) → k) ≃ₗ[k] (Fin m → Fin b → k) :=
  (LinearEquiv.funCongrLeft k k finProdFinEquiv).trans (LinearEquiv.curry k k (Fin m) (Fin b))

lemma towE_apply (m b : ℕ) (v : Fin (m * b) → k) (l : Fin m) (a : Fin b) :
    towE m b v l a = v (finProdFinEquiv (l, a)) := rfl

/-- `ofM (towerM V D m) ≅ tw V D m`. -/
def towerIso (m : ℕ) : RepIso (ofM (towerM V D m)) (tw V D m) where
  e i := towE m (β i)
  comm i i' a v := by
    funext l c
    change (twArr V D m ⟨i, i', a⟩ (towE m (β i) v)) l c = towE m (β i') (towerM V D m ⟨i, i', a⟩ *ᵥ v) l c
    rw [twArr_apply, towE_apply]
    simp only [Matrix.mulVec, dotProduct, towerM, Matrix.of_apply, Equiv.symm_apply_apply]
    rw [← (finProdFinEquiv : Fin m × Fin (β i) ≃ _).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    -- split the double sum according to `l' = l` and `l = l' + 1`
    have hsplit : ∀ l' : Fin m, (∑ b : Fin (β i), (if l = l' then V ⟨i, i', a⟩ c b else
        if (l : ℕ) = l' + 1 then D ⟨i, i', a⟩ c b else 0) * v (finProdFinEquiv (l', b))) =
        (if l = l' then ∑ b, V ⟨i, i', a⟩ c b * v (finProdFinEquiv (l', b)) else 0) +
        (if (l : ℕ) = l' + 1 then ∑ b, D ⟨i, i', a⟩ c b * v (finProdFinEquiv (l', b)) else 0) := by
      intro l'
      by_cases h1 : l = l'
      · subst h1; simp
      · by_cases h2 : (l : ℕ) = l' + 1
        · simp [h1, h2]
        · simp [h1, h2]
    rw [Finset.sum_congr rfl fun l' _ => hsplit l', Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true, Pi.add_apply]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hl : 0 < (l : ℕ)
    · rw [dif_pos hl, Finset.sum_eq_single (predF l hl)]
      · rw [if_pos (by simp [predF]; omega)]
        rfl
      · intro b _ hb
        rw [if_neg]
        intro h; apply hb; ext; simp [predF]; omega
      · simp
    · rw [dif_neg hl]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (by omega)]

end MatForm

end

end QuiverMutation.KacThm
