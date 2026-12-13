import QuiverMutation.NormRoute.QuiverN3

/-!
# Geometry shared by the 38-vertex representatives (COMPUTABLE-FAMILIES.md §2)

The frame quivers `quiverOfSC3E E d` have `2|K|` controls (two mates per site `s ∈ K = Fin m × Bool`)
and two data rows. Over `ℚ`, with `E` injective and the two data rows `d 0, d 1` linearly
independent, the kernel consists of the vectors vanishing on the data, constant on mates and
annihilated by both data rows (`ker_iff`). For the targets `tgtN3 rels ξ u` the data rows span
the same space for every `u`, so all targets share the labelled kernel, and the rank is `|K| + 4`.
-/

namespace CEFam.Geometry

open Tang QuiverMutation Matrix NormRoute

variable {m : ℕ} (E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ) (d : Fin 2 → Fin m × Bool → ℤ)

/-- The unreindexed frame matrix over `ℚ`. -/
def Mq : Matrix (ISC3 m) (ISC3 m) ℚ :=
  (scale (lamG (p3 m)) (MSC E (noMark m) d F3)).map (Int.cast : ℤ → ℚ)

/-- The scale of the data row `c`: `2 p_c` with `p_c = 2m² + 5 + 2c`. -/
def pc (m : ℕ) (c : Fin 2) : ℚ := 2 * ((p3 m (Sum.inr c) : ℕ) : ℚ)

lemma pc_pos (c : Fin 2) : 0 < pc m c := by
  unfold pc; have := p3_pos (m := m) (Sum.inr c); positivity

lemma Mq_mm (a b : Kp (Fin m × Bool)) :
    Mq E d (Sum.inl a) (Sum.inl b) = sgn a.2 * sgn b.2 * E a.1 b.1 := by
  simp [Mq, scale, MSC, B0]

lemma Mq_md (a : Kp (Fin m × Bool)) (c : Fin 2) :
    Mq E d (Sum.inl a) (Sum.inr (Sum.inr c)) = -(2 * pc m c * d c a.1) := by
  simp [Mq, scale, MSC, frSC, pc]; ring

lemma Mq_dm (a : Kp (Fin m × Bool)) (c : Fin 2) :
    Mq E d (Sum.inr (Sum.inr c)) (Sum.inl a) = 2 * pc m c * d c a.1 := by
  simp [Mq, scale, MSC, frSC, pc]; ring

lemma Mq_dd (c c' : Fin 2) : Mq E d (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr c')) = 0 := by
  simp [Mq, scale, MSC, F3]

lemma sum_ISC3 (f : ISC3 m → ℚ) :
    ∑ i, f i = ∑ s : Fin m × Bool, (f (Sum.inl (s, false)) + f (Sum.inl (s, true))) +
      ∑ c : Fin 2, f (Sum.inr (Sum.inr c)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [add_comm]

lemma row_main (x : ISC3 m → ℚ) (a : Kp (Fin m × Bool)) :
    (Mq E d *ᵥ x) (Sum.inl a) = sgn a.2 * ∑ t, (E a.1 t : ℚ) *
      (x (Sum.inl (t, false)) - x (Sum.inl (t, true))) -
      ∑ c : Fin 2, 2 * pc m c * d c a.1 * x (Sum.inr (Sum.inr c)) := by
  simp only [mulVec, dotProduct]
  rw [sum_ISC3]
  simp only [Mq_mm, Mq_md, sgn_false, sgn_true, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · apply Finset.sum_congr rfl; intro t _; push_cast; ring
  · apply Finset.sum_congr rfl; intro c _; ring

lemma row_data (x : ISC3 m → ℚ) (c : Fin 2) :
    (Mq E d *ᵥ x) (Sum.inr (Sum.inr c)) = 2 * pc m c * ∑ s, (d c s : ℚ) *
      (x (Sum.inl (s, false)) + x (Sum.inl (s, true))) := by
  simp only [mulVec, dotProduct]
  rw [sum_ISC3]
  simp only [Mq_dm, Mq_dd, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro s _; ring

/-- **Kernel of a frame matrix** over `ℚ`: vanishing on the data, constant on mates, annihilated by
both data rows. -/
theorem ker_iff (hE : ∀ y : Fin m × Bool → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → y = 0)
    (hd : ∀ a : Fin 2 → ℚ, (∀ s, ∑ c, a c * (d c s : ℚ) = 0) → a = 0) (x : ISC3 m → ℚ) :
    Mq E d *ᵥ x = 0 ↔ (∀ c, x (Sum.inr (Sum.inr c)) = 0) ∧
      (∀ s, x (Sum.inl (s, false)) = x (Sum.inl (s, true))) ∧
      ∀ c, ∑ s, (d c s : ℚ) * x (Sum.inl (s, false)) = 0 := by
  constructor
  · intro h
    have hA : ∀ s, ∑ t, (E s t : ℚ) * (x (Sum.inl (t, false)) - x (Sum.inl (t, true))) = 0 ∧
        ∑ c : Fin 2, 2 * pc m c * d c s * x (Sum.inr (Sum.inr c)) = 0 := by
      intro s
      have h0 := congrFun h (Sum.inl (s, false))
      have h1 := congrFun h (Sum.inl (s, true))
      rw [row_main] at h0 h1
      simp only [sgn_false, sgn_true, Pi.zero_apply, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at h0 h1
      constructor <;> linarith
    have hx : ∀ c, x (Sum.inr (Sum.inr c)) = 0 := by
      have := hd (fun c => 2 * pc m c * x (Sum.inr (Sum.inr c))) (fun s => by
        rw [← (hA s).2]; apply Finset.sum_congr rfl; intro c _; ring)
      intro c
      have hc := congrFun this c
      simp only [Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at hc
      exact hc.resolve_left (pc_pos c).ne'
    have hy := hE (fun t => x (Sum.inl (t, false)) - x (Sum.inl (t, true))) (by
      funext s; simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]; exact (hA s).1)
    refine ⟨hx, fun s => sub_eq_zero.mp (congrFun hy s), fun c => ?_⟩
    have h2 := congrFun h (Sum.inr (Sum.inr c))
    rw [row_data] at h2
    simp only [Pi.zero_apply, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
    have h3 := h2.resolve_left (pc_pos c).ne'
    have e : ∀ s, (d c s : ℚ) * (x (Sum.inl (s, false)) + x (Sum.inl (s, true))) =
        2 * ((d c s : ℚ) * x (Sum.inl (s, false))) := by
      intro s; rw [← sub_eq_zero.mp (congrFun hy s)]; ring
    simp only [e, ← Finset.mul_sum] at h3
    linarith
  · rintro ⟨hx, hm, hc⟩
    funext i
    rcases i with a | (e | c)
    · rw [row_main]; simp [hm, hx]
    · exact e.elim
    · rw [row_data]; simp only [Pi.zero_apply, ← hm]
      rw [show ∑ s, (d c s : ℚ) * (x (Sum.inl (s, false)) + x (Sum.inl (s, false))) =
        2 * ∑ s, (d c s : ℚ) * x (Sum.inl (s, false)) by rw [Finset.mul_sum]; congr 1; funext s; ring,
        hc c]; ring

/-! ### Rank -/

/-- Constant extension on mates, zero on the data. -/
def ext : (Fin m × Bool → ℚ) →ₗ[ℚ] (ISC3 m → ℚ) where
  toFun y := fun i => match i with
    | Sum.inl a => y a.1
    | Sum.inr _ => 0
  map_add' y z := by funext i; rcases i with a | f <;> simp
  map_smul' c y := by funext i; rcases i with a | f <;> simp

lemma ext_inj : Function.Injective (ext (m := m)) := by
  intro y z h
  funext s
  exact congrFun h (Sum.inl (s, false))

/-- The data map `y ↦ (∑ₛ d c s y s)_c`. -/
def Dq : Matrix (Fin 2) (Fin m × Bool) ℚ := fun c s => (d c s : ℚ)

theorem ker_eq (hE : ∀ y : Fin m × Bool → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → y = 0)
    (hd : ∀ a : Fin 2 → ℚ, (∀ s, ∑ c, a c * (d c s : ℚ) = 0) → a = 0) :
    LinearMap.ker (Mq E d).mulVecLin = (LinearMap.ker (Dq d).mulVecLin).map ext := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_map]
  rw [ker_iff E d hE hd]
  constructor
  · rintro ⟨hx, hm, hc⟩
    refine ⟨fun s => x (Sum.inl (s, false)), ?_, ?_⟩
    · funext c; simp only [mulVec, dotProduct, Dq, Pi.zero_apply]; exact hc c
    · funext i
      rcases i with ⟨s, b⟩ | (e | c)
      · cases b
        · rfl
        · exact hm s
      · exact e.elim
      · exact (hx c).symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun c => rfl, fun s => rfl, fun c => ?_⟩
    have := congrFun hy c
    simpa [mulVec, dotProduct, Dq, ext] using this

theorem rank_Dq (hd : ∀ a : Fin 2 → ℚ, (∀ s, ∑ c, a c * (d c s : ℚ) = 0) → a = 0) :
    (Dq d).rank = 2 := by
  rw [← Matrix.rank_transpose]
  have hinj : Function.Injective (Dq d)ᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    apply hd a
    intro s
    have := congrFun ha s
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at this
    simpa [vecMul, dotProduct, Dq, mul_comm] using this
  unfold Matrix.rank
  rw [LinearMap.finrank_range_of_inj hinj]
  simp

/-- **Rank of a frame matrix**: `|K| + 4` (here `|K| = 2m`). -/
theorem rank_Mq (hE : ∀ y : Fin m × Bool → ℚ, E.map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → y = 0)
    (hd : ∀ a : Fin 2 → ℚ, (∀ s, ∑ c, a c * (d c s : ℚ) = 0) → a = 0) :
    (Mq E d).rank = 2 * m + 4 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Mq E d).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (Dq d).mulVecLin
  have h3 : Module.finrank ℚ (LinearMap.ker (Mq E d).mulVecLin) =
      Module.finrank ℚ (LinearMap.ker (Dq d).mulVecLin) := by
    rw [ker_eq E d hE hd]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ ext_inj _)).symm
  have h4 : (Dq d).rank = 2 := rank_Dq d hd
  unfold Matrix.rank at h4 ⊢
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_empty] at h1 h2
  omega

/-! ### Integer injectivity gives rational injectivity -/

theorem rat_inj {ι κ : Type*} [Fintype κ] (G : Matrix ι κ ℤ)
    (hG : ∀ z : κ → ℤ, G *ᵥ z = 0 → z = 0) (w : κ → ℚ)
    (hw : G.map (Int.cast : ℤ → ℚ) *ᵥ w = 0) : w = 0 := by
  classical
  set N : ℕ := ∏ j, (w j).den with hN
  have hNpos : (0:ℚ) < N := by
    rw [hN]; exact_mod_cast Finset.prod_pos fun j _ => (w j).den_pos
  have hint : ∀ j, ∃ k : ℤ, w j * N = k := by
    intro j
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun j => (w j).den) (Finset.mem_univ j)
    refine ⟨(w j).num * t, ?_⟩
    rw [hN, ht]; push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose z hz using hint
  have h0 : G *ᵥ z = 0 := by
    funext i
    have := congrFun hw i
    simp only [mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply] at this ⊢
    have e : ((∑ j, G i j * z j : ℤ) : ℚ) = (∑ j, (G i j : ℚ) * w j) * N := by
      push_cast; rw [Finset.sum_mul]; congr 1; funext j; rw [← hz j]; ring
    have e2 : ((∑ j, G i j * z j : ℤ) : ℚ) = 0 := e.trans (by rw [this, zero_mul])
    exact_mod_cast e2
  have := hG z h0
  funext j
  have hj := hz j
  rw [this, Pi.zero_apply, Int.cast_zero] at hj
  exact (mul_eq_zero.mp hj).resolve_right hNpos.ne'

/-! ### The data rows of the targets -/

lemma lamY (W : Matrix (Fin 2) (Fin 2) ℤ) (c : Fin 2) (q : V4) :
    (Lam W 1 *ᵥ Y3 c) q = if q.2 = 0 then W q.1 0 + (c.val : ℤ) * W q.1 1 else 0 := by
  rcases q with ⟨a, b⟩
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [Lam, adj2, Y3, Xd, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.single_apply]

lemma dRow (W : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ} (v : Fin m → V4 → ℤ) (c : Fin 2)
    (s : Fin m × Bool) : fRow v (Lam W 1 *ᵥ Y3 c) s = sgn s.2 * ((W 0 0 + (c.val : ℤ) * W 0 1) *
      v s.1 (1,1) - (W 1 0 + (c.val : ℤ) * W 1 1) * v s.1 (0,1)) := by
  simp only [fRow, Tang.bil, lamY]
  simp

/-- The two `u`-independent functionals on mate-constant vectors. -/
def αf {m : ℕ} (v : Fin m → V4 → ℤ) (y : Fin m × Bool → ℚ) : ℚ :=
  ∑ s, (sgn s.2 : ℚ) * v s.1 (1,1) * y s
def βf {m : ℕ} (v : Fin m → V4 → ℤ) (y : Fin m × Bool → ℚ) : ℚ :=
  ∑ s, (sgn s.2 : ℚ) * v s.1 (0,1) * y s

lemma sum_dRow (W : Matrix (Fin 2) (Fin 2) ℤ) {m : ℕ} (v : Fin m → V4 → ℤ) (c : Fin 2)
    (y : Fin m × Bool → ℚ) : ∑ s, (fRow v (Lam W 1 *ᵥ Y3 c) s : ℚ) * y s =
      ((W 0 0 : ℚ) + (c.val : ℚ) * W 0 1) * αf v y - ((W 1 0 : ℚ) + (c.val : ℚ) * W 1 1) * βf v y := by
  simp only [dRow, αf, βf, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro s _; push_cast; ring

lemma cond_iff (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det = 1) {m : ℕ} (v : Fin m → V4 → ℤ)
    (y : Fin m × Bool → ℚ) :
    (∀ c, ∑ s, (fRow v (Lam W 1 *ᵥ Y3 c) s : ℚ) * y s = 0) ↔ αf v y = 0 ∧ βf v y = 0 := by
  rw [Matrix.det_fin_two] at hW
  have hW' : (W 0 0 : ℚ) * W 1 1 - W 0 1 * W 1 0 = 1 := by exact_mod_cast hW
  simp only [sum_dRow]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero,
      one_mul] at h0 h1
    constructor
    · linear_combination (W 1 1 + W 1 0 : ℚ) * h0 - (W 1 0 : ℚ) * h1 - αf v y * hW'
    · linear_combination (W 0 1 + W 0 0 : ℚ) * h0 - (W 0 0 : ℚ) * h1 - βf v y * hW'
  · rintro ⟨ha, hb⟩ c; rw [ha, hb]; ring

lemma hd_of (W : Matrix (Fin 2) (Fin 2) ℤ) (hW : W.det = 1) {m : ℕ} {v : Fin m → V4 → ℤ}
    (hv : FrameHyp m v) (a : Fin 2 → ℚ)
    (ha : ∀ s, ∑ c, a c * (fRow v (Lam W 1 *ᵥ Y3 c) s : ℚ) = 0) : a = 0 := by
  let G : Matrix (Fin m) (Fin 2) ℤ := fun i j => if j = 0 then v i (1,1) else -v i (0,1)
  have hG : ∀ z : Fin 2 → ℤ, G *ᵥ z = 0 → z = 0 := by
    intro z hz
    let f : V4 → ℤ := fun q => if q = (0,0) then z 0 else if q = (1,0) then z 1 else 0
    have hf : f = 0 := hv.span f (fun i => by
      have := congrFun hz i
      simp only [mulVec, dotProduct, Fin.sum_univ_two, G, Pi.zero_apply] at this
      simp [Tang.bil, f]; simp at this; linarith)
    funext j; fin_cases j
    · simpa [f] using congrFun hf (0,0)
    · simpa [f] using congrFun hf (1,0)
  set col : Fin 2 → ℚ := fun j => if j = 0 then a 0 * W 0 0 + a 1 * (W 0 0 + W 0 1)
    else a 0 * W 1 0 + a 1 * (W 1 0 + W 1 1) with hcol
  have h0 : col = 0 := rat_inj G hG col (by
    funext i
    have := ha (i, false)
    simp only [Fin.sum_univ_two, dRow, sgn_false, one_mul, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, zero_mul, add_zero] at this
    simp only [mulVec, dotProduct, Fin.sum_univ_two, G, Matrix.map_apply, Pi.zero_apply, hcol]
    simp; push_cast at this; linear_combination this)
  have c0 := congrFun h0 0
  have c1 := congrFun h0 1
  simp only [hcol, Pi.zero_apply] at c0 c1; simp at c0 c1
  rw [Matrix.det_fin_two] at hW
  have hW' : (W 0 0 : ℚ) * W 1 1 - W 0 1 * W 1 0 = 1 := by exact_mod_cast hW
  have e1 : a 1 = 0 := by linear_combination (W 0 0 : ℚ) * c1 - (W 1 0 : ℚ) * c0 - a 1 * hW'
  have e0 : a 0 + a 1 = 0 := by
    linear_combination (W 1 1 : ℚ) * c0 - (W 0 1 : ℚ) * c1 - (a 0 + a 1) * hW'
  funext j; fin_cases j
  · simp; linarith
  · simpa using e1

/-! ### The targets `tgtN3 rels ξ u` -/

lemma reindex_mulVec_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι ι ℚ) (e : ι ≃ κ) (x : κ → ℚ) :
    reindex e e M *ᵥ x = 0 ↔ M *ᵥ (x ∘ e) = 0 := by
  have h : ∀ i, (reindex e e M *ᵥ x) (e i) = (M *ᵥ (x ∘ e)) i := by
    intro i
    simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      Function.comp_apply]
    exact (e.sum_comp (fun j => M i (e.symm j) * x j)).symm.trans (by simp)
  constructor
  · intro h0; funext i; rw [← h i, h0]; rfl
  · intro h0; funext j; obtain ⟨i, rfl⟩ := e.surjective j; rw [h i, h0]; rfl

section targets
open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ WordProblem
variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

/-- The data rows of the target of `u`. -/
def dN (u : Word k) : Fin 2 → Fin (GN rels ξ).length × Bool → ℤ :=
  fun c => fRow (vN rels ξ) (LN ξ u *ᵥ Y3 c)

lemma tgt_map (u : Word k) : (tgtN3 rels ξ u).map (Int.cast : ℤ → ℚ) =
    reindex (eSC3g _) (eSC3g _) (Mq (EN rels ξ) (dN rels ξ u)) := by
  ext i j; rfl

lemma hE_EN (hodd : Odd rels.length) :
    ∀ y, (EN rels ξ).map (Int.cast : ℤ → ℚ) *ᵥ y = 0 → y = 0 :=
  fun y hy => rat_inj _ (EN_inj rels ξ hodd) y hy

lemma hd_N (u : Word k) :
    ∀ a : Fin 2 → ℚ, (∀ s, ∑ c, a c * (dN rels ξ u c s : ℚ) = 0) → a = 0 :=
  fun a ha => hd_of _ (repF2.det_wmat _) (frameHyp_vN rels ξ) a ha

/-- **Rank of every target**: `2m + 4` over `ℚ`, where `m = (GN rels ξ).length` (`= 9`, rank
`22`, on the 38-vertex representatives). -/
theorem rank_tgt (hodd : Odd rels.length) (u : Word k) :
    ((tgtN3 rels ξ u).map (Int.cast : ℤ → ℚ)).rank = 2 * (GN rels ξ).length + 4 := by
  rw [tgt_map, Matrix.rank_reindex]
  exact rank_Mq _ _ (hE_EN rels ξ hodd) (hd_N rels ξ u)

/-- **All targets share the labelled kernel** (over `ℚ`). -/
theorem ker_tgt (hodd : Odd rels.length) (u v : Word k) (x : Fin (NSC3of (GN rels ξ).length) → ℚ) :
    (tgtN3 rels ξ u).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 ↔
      (tgtN3 rels ξ v).map (Int.cast : ℤ → ℚ) *ᵥ x = 0 := by
  rw [tgt_map, tgt_map, reindex_mulVec_zero, reindex_mulVec_zero,
    ker_iff _ _ (hE_EN rels ξ hodd) (hd_N rels ξ u), ker_iff _ _ (hE_EN rels ξ hodd) (hd_N rels ξ v)]
  have hu := cond_iff (repF2.wmat (zW ξ u)) (repF2.det_wmat _) (vN rels ξ)
    (fun s => (x ∘ eSC3g _) (Sum.inl (s, false)))
  have hv := cond_iff (repF2.wmat (zW ξ v)) (repF2.det_wmat _) (vN rels ξ)
    (fun s => (x ∘ eSC3g _) (Sum.inl (s, false)))
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, hv.mpr (hu.mp h3)⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, hu.mpr (hv.mp h3)⟩

/-! ### Support, parity, connectivity -/

lemma wmat_mod4 {A : Type} (ρ : RepJ A) (w : AWord A) :
    4 ∣ ρ.wmat w 0 0 - 1 ∧ 4 ∣ ρ.wmat w 0 1 ∧ 4 ∣ ρ.wmat w 1 0 ∧ 4 ∣ ρ.wmat w 1 1 - 1 := by
  have h := CongruenceSubgroup.Gamma_mem.mp (ρ.phi_mem_gamma4 (FreeGroup.mk w))
  rw [← ρ.wmat_eq_phi] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h2,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp h3, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp; push_cast; rw [h1]; ring
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp; push_cast; rw [h4]; ring

/-- Every data entry is `≡ ±1 mod 4`, in particular nonzero. -/
lemma dN_ne (u : Word k) (c : Fin 2) (s : Fin (GN rels ξ).length × Bool) : dN rels ξ u c s ≠ 0 := by
  unfold dN LN
  rw [dRow]
  obtain ⟨a1, a2, a3, -⟩ := wmat_mod4 repF2 (zW ξ u)
  obtain ⟨-, b2, -, b4⟩ := wmat_mod4 repF2 ((GN rels ξ).get s.1)
  have m2 : ∀ x : ℤ, 4 ∣ x → (x : ZMod 2) = 0 := fun x hx =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mpr (dvd_trans ⟨2, by norm_num⟩ hx)
  have o2 : ∀ x : ℤ, 4 ∣ x - 1 → (x : ZMod 2) = 1 := fun x hx => by
    have := m2 _ hx; push_cast at this; exact sub_eq_zero.mp this
  have hv11 : vN rels ξ s.1 (1,1) = repF2.wmat ((GN rels ξ).get s.1) 1 1 := rfl
  have hv01 : vN rels ξ s.1 (0,1) = repF2.wmat ((GN rels ξ).get s.1) 0 1 := rfl
  have hs : ((sgn s.2 : ℤ) : ZMod 2) = 1 := by cases s.2 <;> simp [sgn]
  intro h
  have h2 := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [hv11, hv01] at h2
  push_cast at h2
  rw [hs, o2 _ a1, m2 _ a2, m2 _ a3, o2 _ b4, m2 _ b2] at h2
  simp at h2

variable {rels ξ} in
/-- The integer frame matrix before reindexing. -/
lemma tgt_apply (u : Word k) (i j : Fin (NSC3of (GN rels ξ).length)) :
    tgtN3 rels ξ u i j = scale (lamG (p3 (GN rels ξ).length)) (MSC (EN rels ξ)
      (noMark (GN rels ξ).length) (dN rels ξ u) F3)
      ((eSC3g (GN rels ξ).length).symm i) ((eSC3g (GN rels ξ).length).symm j) := rfl

/-- **All targets have the same support.** -/
theorem support_tgt (u v : Word k) (i j : Fin (NSC3of (GN rels ξ).length)) :
    tgtN3 rels ξ u i j = 0 ↔ tgtN3 rels ξ v i j = 0 := by
  have hp : ∀ c, p3 (GN rels ξ).length (Sum.inr c) ≠ 0 := fun c => (p3_pos _).ne'
  have hd := dN_ne rels ξ
  rw [tgt_apply, tgt_apply]
  rcases (eSC3g _).symm i with a | (e | c) <;> rcases (eSC3g _).symm j with b | (e' | c')
  all_goals first
    | exact e.elim
    | exact e'.elim
    | simp [scale, MSC, frSC, F3, hp, hd]

lemma even_B0 (a b : Kp (Fin (GN rels ξ).length × Bool)) : Even (B0 (EN rels ξ) a b) :=
  ⟨sgn a.2 * sgn b.2 * E2 (vN rels ξ) a.1 b.1, by
    simp only [B0, EN, EmatS_eq (frameHyp_vN rels ξ)]; ring⟩

/-- **All targets are all-even.** -/
theorem even_tgt (u : Word k) (i j : Fin (NSC3of (GN rels ξ).length)) :
    Even (tgtN3 rels ξ u i j) := by
  rw [tgt_apply]
  rcases (eSC3g _).symm i with a | (e | c) <;> rcases (eSC3g _).symm j with b | (e' | c')
  all_goals first
    | exact e.elim
    | exact e'.elim
    | (simp only [scale, MSC, lamG_inl, mul_one, one_mul]; exact even_B0 rels ξ a b)
    | (simp only [scale, MSC, frSC, lamG_inl, lamG_inr]; simp [Int.even_mul])

/-- **All targets are connected**: every vertex reaches every other through nonzero entries. -/
theorem connected_tgt (u : Word k) (i j : Fin (NSC3of (GN rels ξ).length)) :
    Relation.ReflTransGen (fun a b => tgtN3 rels ξ u a b ≠ 0) i j := by
  have hp : ∀ c, p3 (GN rels ξ).length (Sum.inr c) ≠ 0 := fun c => (p3_pos _).ne'
  have hd := dN_ne rels ξ
  have hdm : ∀ (c : Fin 2) a,
      tgtN3 rels ξ u (eSC3g _ (Sum.inr (Sum.inr c))) (eSC3g _ (Sum.inl a)) ≠ 0 ∧
      tgtN3 rels ξ u (eSC3g _ (Sum.inl a)) (eSC3g _ (Sum.inr (Sum.inr c))) ≠ 0 := by
    intro c a
    simp only [tgt_apply, Equiv.symm_apply_apply]
    simp [scale, MSC, frSC, hd, hp]
  have hm : 0 < (GN rels ξ).length := by have := (frameHyp_vN rels ξ).two; omega
  let a0 : Kp (Fin (GN rels ξ).length × Bool) := ((⟨0, hm⟩, false), false)
  have to0 : ∀ x, Relation.ReflTransGen (fun a b => tgtN3 rels ξ u a b ≠ 0) x
        (eSC3g _ (Sum.inr (Sum.inr 0))) ∧
      Relation.ReflTransGen (fun a b => tgtN3 rels ξ u a b ≠ 0)
        (eSC3g _ (Sum.inr (Sum.inr 0))) x := by
    intro x
    obtain ⟨y, rfl⟩ := (eSC3g _).surjective x
    rcases y with a | (f | c)
    · exact ⟨.single (hdm 0 a).2, .single (hdm 0 a).1⟩
    · exact f.elim
    · exact ⟨.head (hdm c a0).1 (.single (hdm 0 a0).2),
        .head (hdm 0 a0).1 (.single (hdm c a0).2)⟩
  exact (to0 i).1.trans (to0 j).2

end targets

end CEFam.Geometry
