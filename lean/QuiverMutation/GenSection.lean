import QuiverMutation.StdChamber

/-!
# Sections and their frames without representation theory

`docs/combinatorial-M/PROOF.md`, §3. Indexing: `x = (m, i) ↦ tclass B m i = Φ^m [P_i]`; a section
`k` (`IsSection B k`) has elements `x_a = tclass B (k a) a`, and `S'_k = {x | x.1 ≤ k x.2}`.

* `mesh`: Lemma 3.1, `Φx + x = Σ_{l → i} b Φ[P_l]-shifts + Σ_{i → j} b ...` at every level.
* `IsMove`: two sections differing at one vertex by `±1`; `exists_move_toward`: any two sections are
  joined by moves (reachability, purely combinatorial).
* `SecFrame B k w`: `w ∈ W`, the vectors `w e_b` are the `χ`-dual basis of the section, and their
  Euler Gram matrix is the Euler matrix `secE B k` of the reflected quiver `secQ B k`.
  `secFrame_exists`: every section has a frame (Lemma 3.2(a),(b)), by induction over moves: a move
  at `i` replaces `w` by `w s_i`.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B : Mat n}

/-! ### The mesh identity -/

lemma companion_eq_pos (hskew : IsSkew B) (hup : UpperLabelled B) (c d : Fin n) :
    companion B c d = (if c = d then 1 else 0) - pos (B c d) := by
  simp only [companion, pos]
  by_cases hcd : c = d
  · subst hcd
    have h0 : B c c = 0 := by have := hskew c c; omega
    simp [h0]
  · rw [if_neg hcd, if_neg hcd]
    by_cases hlt : c < d
    · rw [if_pos hlt, max_eq_left (hup c d hlt)]; ring
    · rw [if_neg hlt]
      have hdc : d < c := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hcd)
      rw [max_eq_right (by have := hup d c hdc; have := hskew d c; omega)]; ring

lemma companion_mul_companionInv (B : Mat n) : companion B * companionInv B = 1 :=
  mul_eq_one_comm.1 (companionInv_mul B)

lemma companion_mulVec_injective (B : Mat n) {x y : Vec n}
    (h : companion B *ᵥ x = companion B *ᵥ y) : x = y := by
  have := congrArg (companionInv B *ᵥ ·) h
  simpa [mulVec_mulVec, companionInv_mul] using this

lemma companionT_mulVec_inj (B : Mat n) {x y : Vec n}
    (h : (companion B)ᵀ *ᵥ x = (companion B)ᵀ *ᵥ y) : x = y := by
  have := congrArg ((companionInv B)ᵀ *ᵥ ·) h
  simpa [mulVec_mulVec, ← transpose_mul, companion_mul_companionInv] using this

lemma tclass_succ (hskew : IsSkew B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    tclass B (m + 1) i = coxeter B *ᵥ tclass B m i := by
  unfold tclass
  rw [mulVec_mulVec, ← coxPow_one_eq hskew hup]
  congr 1
  simp only [coxPow, add_comm m 1, _root_.zpow_add, zpow_one, Units.val_mul]

lemma tclass_zero' (B : Mat n) (i : Fin n) : tclass B 0 i = projClass B i := by
  simp [tclass, coxPow]

/-- `[P_i] - Σ_{i → j} b [P_j] = e_i`. -/
lemma projClass_sub_out (hskew : IsSkew B) (hup : UpperLabelled B) (i : Fin n) :
    projClass B i - ∑ j, pos (B i j) • projClass B j = simple i := by
  apply companionT_mulVec_inj B
  rw [mulVec_sub, mulVec_sum, companion_transpose_mulVec_projClass]
  simp only [mulVec_smul, companion_transpose_mulVec_projClass]
  ext c
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple, mulVec,
    dotProduct, transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, companion_eq_pos hskew hup]
  by_cases hc : c = i
  · subst hc
    have h0 : B c c = 0 := by have := hskew c c; omega
    simp [h0, pos]
  · simp [hc, Ne.symm hc]

/-- **Lemma 3.1 (mesh identity)** at the projectives:
`Φ[P_i] + [P_i] = Σ_{l → i} b Φ[P_l] + Σ_{i → j} b [P_j]`. -/
lemma mesh_proj (hskew : IsSkew B) (hup : UpperLabelled B) (i : Fin n) :
    coxeter B *ᵥ projClass B i + projClass B i =
      ∑ l, pos (B l i) • (coxeter B *ᵥ projClass B l) + ∑ j, pos (B i j) • projClass B j := by
  have hUΦ : ∀ v, companion B *ᵥ (coxeter B *ᵥ v) = -((companion B)ᵀ *ᵥ v) := fun v => by
    rw [mulVec_mulVec, companion_mul_coxeter hskew hup, neg_mulVec]
  have hout := projClass_sub_out hskew hup i
  apply companion_mulVec_injective B
  rw [mulVec_add, mulVec_add, hUΦ, companion_transpose_mulVec_projClass, mulVec_sum, mulVec_sum]
  simp only [mulVec_smul, hUΦ, companion_transpose_mulVec_projClass]
  have h2 : ∑ x, pos (B i x) • (companion B *ᵥ projClass B x) =
      companion B *ᵥ projClass B i - companion B *ᵥ simple i := by
    rw [← hout, mulVec_sub, mulVec_sum]
    simp only [mulVec_smul]; abel
  rw [h2]
  ext c
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, simple, mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, companion_eq_pos hskew hup]
  by_cases hc : c = i
  · subst hc
    have h0 : B c c = 0 := by have := hskew c c; omega
    simp [h0, pos]; ring
  · simp [hc]

/-- **Lemma 3.1 (mesh identity)** at level `m`. -/
lemma mesh (hskew : IsSkew B) (hup : UpperLabelled B) (m : ℤ) (i : Fin n) :
    tclass B (m + 1) i + tclass B m i =
      ∑ l, pos (B l i) • tclass B (m + 1) l + ∑ j, pos (B i j) • tclass B m j := by
  have hc : ∀ v, coxPow (companion_isUnitri B) m *ᵥ (coxeter B *ᵥ v) =
      coxeter B *ᵥ (coxPow (companion_isUnitri B) m *ᵥ v) := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, coxeter, cartan_eq_companion_add hskew hup,
      coxPow_commute]
  simp only [tclass_succ hskew hup]
  unfold tclass
  have := congrArg (coxPow (companion_isUnitri B) m *ᵥ ·) (mesh_proj hskew hup i)
  simp only [mulVec_add, mulVec_sum, mulVec_smul, hc] at this
  exact this

/-! ### Moves between sections -/

/-- Two sections differing at `i` by `±1`. -/
def IsMove (B : Mat n) (k k' : Fin n → ℤ) (i : Fin n) : Prop :=
  IsSection B k ∧ IsSection B k' ∧
    (k' = Function.update k i (k i + 1) ∨ k' = Function.update k i (k i - 1))

lemma IsMove.symm {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i) : IsMove B k' k i := by
  obtain ⟨hk, hk', h | h⟩ := h
  · refine ⟨hk', hk, Or.inr ?_⟩
    subst h; ext a
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]
  · refine ⟨hk', hk, Or.inl ?_⟩
    subst h; ext a
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]

lemma IsMove.eq_of_ne {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i) {a : Fin n}
    (ha : a ≠ i) : k' a = k a := by
  rcases h.2.2 with h | h <;> rw [h, Function.update_of_ne ha]

/-- At a move, the neighbours of `i` sit at the levels forced by the two section conditions. -/
lemma IsMove.levels (hskew : IsSkew B) {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i)
    {b : Fin n} :
    (0 < B b i → k' b = k b ∧ (k b = k i ∧ k' i = k i - 1 ∨ k b = k i + 1 ∧ k' i = k i + 1)) ∧
    (0 < B i b → k' b = k b ∧ (k b = k i ∧ k' i = k i + 1 ∨ k b = k i - 1 ∧ k' i = k i - 1)) := by
  obtain ⟨hk, hk', hm⟩ := h
  have hbi : ∀ (hb : 0 < B b i ∨ 0 < B i b), b ≠ i := fun hb hbi => by
    subst hbi; have := hskew b b; rcases hb with hb | hb <;> omega
  have key : ∀ {p q : Fin n}, 0 < B p q → (p = b ∧ q = i ∨ p = i ∧ q = b) →
      k' b = k b ∧ (k' i = k i + 1 ∨ k' i = k i - 1) := by
    intro p q hpq hpqi
    have hne : b ≠ i := hbi (by rcases hpqi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpq])
    refine ⟨by rcases hm with hm | hm <;> rw [hm, Function.update_of_ne hne], ?_⟩
    rcases hm with hm | hm
    · left; rw [hm, Function.update_self]
    · right; rw [hm, Function.update_self]
  constructor
  · intro hb
    obtain ⟨hb', hc⟩ := key hb (Or.inl ⟨rfl, rfl⟩)
    have h1 := hk b i hb
    have h2 := hk' b i hb
    refine ⟨hb', ?_⟩
    rcases hc with hi' | hi'
    · right; exact ⟨by omega, hi'⟩
    · left; exact ⟨by omega, hi'⟩
  · intro hb
    obtain ⟨hb', hc⟩ := key hb (Or.inr ⟨rfl, rfl⟩)
    have h1 := hk i b hb
    have h2 := hk' i b hb
    refine ⟨hb', ?_⟩
    rcases hc with hi' | hi'
    · left; exact ⟨by omega, hi'⟩
    · right; exact ⟨by omega, hi'⟩

/-- **The mesh at a move**: the new element is `x'_i = -x_i + Σ_b |b_ib| x_b`. -/
lemma IsMove.mesh (hskew : IsSkew B) (hup : UpperLabelled B) {k k' : Fin n → ℤ} {i : Fin n}
    (h : IsMove B k k' i) :
    tclass B (k' i) i = -tclass B (k i) i + ∑ b, |B i b| • tclass B (k b) b := by
  have hterm : ∀ b, |B i b| • tclass B (k b) b =
      if k' i = k i + 1 then pos (B b i) • tclass B (k i + 1) b + pos (B i b) • tclass B (k i) b
      else pos (B b i) • tclass B (k i) b + pos (B i b) • tclass B (k i - 1) b := by
    intro b
    obtain ⟨h1, h2⟩ := h.levels hskew (b := b)
    rcases lt_trichotomy (B i b) 0 with hib | hib | hib
    · have hbi : 0 < B b i := by have := hskew i b; omega
      have hp1 : pos (B b i) = |B i b| := by
        unfold pos; rw [max_eq_left hbi.le, abs_of_neg hib]; have := hskew i b; omega
      have hp2 : pos (B i b) = 0 := by unfold pos; rw [max_eq_right hib.le]
      simp only [hp1, hp2, zero_smul, add_zero]
      obtain ⟨-, hlev⟩ := h1 hbi
      split_ifs with hk
      · rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
        · omega
        · rw [h3]
      · rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
        · rw [h3]
        · omega
    · have hbi : B b i = 0 := by have := hskew i b; omega
      simp [hib, hbi, pos]
    · have hbi : B b i < 0 := by have := hskew i b; omega
      have hp1 : pos (B b i) = 0 := by unfold pos; rw [max_eq_right hbi.le]
      have hp2 : pos (B i b) = |B i b| := by
        unfold pos; rw [max_eq_left hib.le, abs_of_pos hib]
      simp only [hp1, hp2, zero_smul, zero_add]
      obtain ⟨-, hlev⟩ := h2 hib
      split_ifs with hk
      · rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
        · rw [h3]
        · omega
      · rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
        · omega
        · rw [h3]
  simp only [hterm]
  rcases h.2.2 with hk | hk
  · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
    simp only [hki, if_true, Finset.sum_add_distrib]
    rw [← QuiverMutation.mesh hskew hup]; abel
  · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
    have hne : ¬ (k i - 1 = k i + 1) := by omega
    simp only [hki, hne, if_false, Finset.sum_add_distrib]
    have := QuiverMutation.mesh hskew hup (k i - 1) i
    rw [sub_add_cancel] at this
    rw [← this]; abel

/-! ### Frames of sections (Lemma 3.2) -/

section Bil

variable (U : Mat n)

lemma bil_add_l (x y z : Vec n) : bil U (x + y) z = bil U x z + bil U y z := by
  simp [bil, add_dotProduct]
lemma bil_add_r (x y z : Vec n) : bil U x (y + z) = bil U x y + bil U x z := by
  simp [bil, mulVec_add, dotProduct_add]
lemma bil_neg_l (x y : Vec n) : bil U (-x) y = -bil U x y := by simp [bil]
lemma bil_neg_r (x y : Vec n) : bil U x (-y) = -bil U x y := by simp [bil, mulVec_neg]
lemma bil_sub_l (x y z : Vec n) : bil U (x - y) z = bil U x z - bil U y z := by
  simp [bil, sub_dotProduct]
lemma bil_sub_r (x y z : Vec n) : bil U x (y - z) = bil U x y - bil U x z := by
  simp [bil, mulVec_sub, dotProduct_sub]
lemma bil_smul_l (c : ℤ) (x y : Vec n) : bil U (c • x) y = c * bil U x y := by
  unfold bil; rw [smul_dotProduct, smul_eq_mul]
lemma bil_smul_r (c : ℤ) (x y : Vec n) : bil U x (c • y) = c * bil U x y := by
  unfold bil; rw [mulVec_smul, dotProduct_smul, smul_eq_mul]
lemma bil_sum_l (f : Fin n → Vec n) (y : Vec n) : bil U (∑ c, f c) y = ∑ c, bil U (f c) y := by
  simp [bil, sum_dotProduct]

end Bil

lemma bil_cartan_simple (i b : Fin n) : bil (cartan B) (simple i) (simple b) = cartan B i b := by
  rw [bil_simple_left]; simp [mulVec, dotProduct, simple, Pi.single_apply]

lemma refl_simple_mulVec (w : Mat n) (i b : Fin n) :
    (w * reflMat (cartan B) (simple i)) *ᵥ simple b =
      w *ᵥ simple b - cartan B i b • w *ᵥ simple i := by
  rw [← mulVec_mulVec, reflMat_mulVec, bil_cartan_simple, mulVec_sub, mulVec_smul]

/-- The reflected quiver `Q_k` of a section: arrows between vertices at the same level keep their
direction, arrows between adjacent levels are reversed. -/
def secQ (B : Mat n) (k : Fin n → ℤ) : Mat n := fun a b => if k a = k b then B a b else -B a b

/-- The Euler matrix of `Q_k`. -/
def secE (B : Mat n) (k : Fin n → ℤ) : Mat n := fun a b => if a = b then 1 else -pos (secQ B k a b)

/-- **A frame of the section `k`** (Lemma 3.2(a),(b)): `w ∈ W`, the `w e_b` form the `χ`-dual basis
of the `x_a = tclass B (k a) a`, and their Euler Gram matrix is the Euler matrix of `Q_k`. -/
def SecFrame (B : Mat n) (k : Fin n → ℤ) (w : Mat n) : Prop :=
  IsW (cartan B) w ∧
    (∀ a b, bil (companion B) (tclass B (k a) a) (w *ᵥ simple b) = if a = b then 1 else 0) ∧
    ∀ a b, bil (companion B) (w *ᵥ simple a) (w *ᵥ simple b) = secE B k a b

lemma secFrame_zero (hskew : IsSkew B) (hup : UpperLabelled B) : SecFrame B 0 1 := by
  refine ⟨IsW.one, fun a b => ?_, fun a b => ?_⟩
  · rw [one_mulVec, Pi.zero_apply, tclass_zero', bil_projClass]
    simp [simple, Pi.single_apply, eq_comm]
  · rw [one_mulVec, one_mulVec, bil_simple_left]
    simp only [mulVec, dotProduct, simple, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, secE, secQ, Pi.zero_apply, if_true,
      companion_eq_pos hskew hup]
    by_cases hab : a = b
    · subst hab; have h0 : B a a = 0 := by have := hskew a a; omega
      simp [h0, pos]
    · simp [hab]

lemma abs_self_zero (hskew : IsSkew B) (i : Fin n) : |B i i| = 0 := by
  have := hskew i i; rw [abs_eq_zero]; omega

/-- The Euler matrix of `Q_k` around the vertex of a move: `i` is a source of `Q_k` and a sink of
`Q_{k'}` (moving up), or the reverse (moving down). -/
lemma IsMove.euler (hskew : IsSkew B) {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i)
    {b : Fin n} (hb : b ≠ i) :
    (k' i = k i + 1 → secE B k i b = -|B i b| ∧ secE B k b i = 0 ∧ secE B k' i b = 0 ∧
      secE B k' b i = -|B i b|) ∧
    (k' i = k i - 1 → secE B k i b = 0 ∧ secE B k b i = -|B i b| ∧ secE B k' i b = -|B i b| ∧
      secE B k' b i = 0) := by
  obtain ⟨h1, h2⟩ := h.levels hskew (b := b)
  have hib : i ≠ b := Ne.symm hb
  simp only [QuiverMutation.secE, secQ, if_neg hb, if_neg hib]
  rcases lt_trichotomy (B i b) 0 with hlt | hz | hgt
  · have hbi : 0 < B b i := by have := hskew i b; omega
    have habs : |B i b| = B b i := by rw [abs_of_neg hlt]; have := hskew i b; omega
    obtain ⟨hb', hlev⟩ := h1 hbi
    rw [habs, hb']
    have e1 : pos (-B i b) = B b i := by unfold pos; rw [max_eq_left (by omega)]; have := hskew i b; omega
    have e2 : pos (B i b) = 0 := by unfold pos; rw [max_eq_right hlt.le]
    have e3 : pos (-B b i) = 0 := by unfold pos; rw [max_eq_right (by omega)]
    have e4 : pos (B b i) = B b i := by unfold pos; rw [max_eq_left hbi.le]
    constructor
    · intro hk'
      rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        simp [e1, e2, e3, e4]
    · intro hk'
      rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp [e1, e2, e3, e4]
      · omega
  · have hbi : B b i = 0 := by have := hskew i b; omega
    simp [hz, hbi, pos]
  · have hbi : B b i < 0 := by have := hskew i b; omega
    have habs : |B i b| = B i b := abs_of_pos hgt
    obtain ⟨hb', hlev⟩ := h2 hgt
    rw [habs, hb']
    have e1 : pos (-B i b) = 0 := by unfold pos; rw [max_eq_right (by omega)]
    have e2 : pos (B i b) = B i b := by unfold pos; rw [max_eq_left hgt.le]
    have e3 : pos (-B b i) = B i b := by unfold pos; rw [max_eq_left (by omega)]; have := hskew i b; omega
    have e4 : pos (B b i) = 0 := by unfold pos; rw [max_eq_right hbi.le]
    constructor
    · intro hk'
      rcases hlev with ⟨h3, -⟩ | ⟨-, h3⟩
      · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        simp [e1, e2, e3, e4]
      · omega
    · intro hk'
      rcases hlev with ⟨-, h3⟩ | ⟨h3, -⟩
      · omega
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
        simp [e1, e2, e3, e4]

lemma IsMove.euler_of_ne {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i) {a b : Fin n}
    (ha : a ≠ i) (hb : b ≠ i) : QuiverMutation.secE B k' a b = QuiverMutation.secE B k a b := by
  simp only [QuiverMutation.secE, secQ, h.eq_of_ne ha, h.eq_of_ne hb]

/-- **Lemma 3.2, inductive step**: a move at `i` replaces the frame `w` by `w s_i`. -/
theorem SecFrame.move (hskew : IsSkew B) (hup : UpperLabelled B) {k k' : Fin n → ℤ} {i : Fin n}
    {w : Mat n} (hw : SecFrame B k w) (h : IsMove B k k' i) :
    SecFrame B k' (w * reflMat (cartan B) (simple i)) := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have hC : ∀ b, b ≠ i → cartan B i b = -|B i b| := fun b hb => by
    simp [cartan, Ne.symm hb]
  have hCii : cartan B i i = 2 := by simp [cartan]
  have hx : ∀ b, bil (companion B) (tclass B (k' i) i) (w *ᵥ simple b) =
      -(if i = b then 1 else 0) + |B i b| := by
    intro b
    rw [h.mesh hskew hup, bil_add_l, bil_neg_l, bil_sum_l, hdual]
    simp only [bil_smul_l, hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  refine ⟨hW.comp (isW_simple i), fun a b => ?_, fun a b => ?_⟩
  · rw [refl_simple_mulVec, bil_sub_r, bil_smul_r]
    by_cases ha : a = i
    · rw [ha, hx, hx, abs_self_zero hskew]
      by_cases hb : b = i
      · rw [hb, hCii]; simp [abs_self_zero hskew]
      · rw [hC b hb]; simp [hb, Ne.symm hb]
    · rw [h.eq_of_ne ha, hdual, hdual]; simp [ha]
  · simp only [refl_simple_mulVec, bil_sub_l, bil_sub_r, bil_smul_l, bil_smul_r, hgram]
    have hii : secE B k i i = 1 := by simp [QuiverMutation.secE]
    have hii' : secE B k' i i = 1 := by simp [QuiverMutation.secE]
    rcases h.2.2 with hk | hk
    · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb, hii, hii', hCii]; ring
      · rw [ha]
        obtain ⟨e1, -, e3, -⟩ := (h.euler hskew hb).1 hki
        rw [hii, hCii, hC b hb, e1, e3]; ring
      · rw [hb]
        obtain ⟨-, e2, -, e4⟩ := (h.euler hskew ha).1 hki
        rw [hii, hCii, hC a ha, e2, e4]; ring
      · obtain ⟨-, e2a, -, -⟩ := (h.euler hskew ha).1 hki
        obtain ⟨e1b, -, -, -⟩ := (h.euler hskew hb).1 hki
        rw [hii, hC a ha, hC b hb, e2a, e1b, h.euler_of_ne ha hb]; ring
    · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
      by_cases ha : a = i <;> by_cases hb : b = i
      · rw [ha, hb, hii, hii', hCii]; ring
      · rw [ha]
        obtain ⟨e1, -, e3, -⟩ := (h.euler hskew hb).2 hki
        rw [hii, hCii, hC b hb, e1, e3]; ring
      · rw [hb]
        obtain ⟨-, e2, -, e4⟩ := (h.euler hskew ha).2 hki
        rw [hii, hCii, hC a ha, e2, e4]; ring
      · obtain ⟨-, e2a, -, -⟩ := (h.euler hskew ha).2 hki
        obtain ⟨e1b, -, -, -⟩ := (h.euler hskew hb).2 hki
        rw [hii, hC a ha, hC b hb, e2a, e1b, h.euler_of_ne ha hb]; ring

/-! ### Reachability of sections -/

/-- The distance `Σ |k_a - k'_a|` between two level functions. -/
def secDist (k k' : Fin n → ℤ) : ℕ := ∑ a, (k a - k' a).natAbs

lemma secDist_update_lt {k ks : Fin n → ℤ} {i : Fin n} {v : ℤ}
    (hv : (v - ks i).natAbs < (k i - ks i).natAbs) :
    secDist (Function.update k i v) ks < secDist k ks := by
  unfold secDist
  apply Finset.sum_lt_sum
  · intro a _
    by_cases ha : a = i
    · subst ha; rw [Function.update_self]; exact hv.le
    · rw [Function.update_of_ne ha]
  · exact ⟨i, Finset.mem_univ _, by rw [Function.update_self]; exact hv⟩

/-- **Reachability**: from a section `k ≠ k*` there is a move to a section closer to `k*`. Move
down at a vertex where `k - k*` is maximal (and positive), choosing the largest such vertex for the
order `(k_a, a)`; or move up at the smallest vertex where `k - k*` is minimal (and negative). -/
theorem exists_move_toward (hskew : IsSkew B) (hup : UpperLabelled B) {k ks : Fin n → ℤ}
    (hk : IsSection B k) (hks : IsSection B ks) (hne : k ≠ ks) :
    ∃ i k', IsMove B k k' i ∧ secDist k' ks < secDist k ks := by
  classical
  obtain ⟨a1, ha1⟩ := Function.ne_iff.1 hne
  have hn : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a1, Finset.mem_univ _⟩
  have hneq : ∀ p q, 0 < B p q → p ≠ q := fun p q hpq h => by
    subst h; have := hskew p p; omega
  by_cases hpos : ∃ a, 0 < k a - ks a
  · obtain ⟨a0, -, ha0⟩ := Finset.exists_max_image Finset.univ (fun a => k a - ks a) hn
    have ha0' : ∀ x, k x - ks x ≤ k a0 - ks a0 := fun x => ha0 x (Finset.mem_univ _)
    obtain ⟨a2, ha2⟩ := hpos
    have hd0 : 0 < k a0 - ks a0 := lt_of_lt_of_le ha2 (ha0' a2)
    obtain ⟨i, hiA, hi⟩ := (Finset.univ.filter (fun a => k a - ks a = k a0 - ks a0)).exists_max_image
      (fun a => toLex (k a, (a : ℕ))) ⟨a0, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiA hi
    refine ⟨i, Function.update k i (k i - 1), ⟨hk, ?_, Or.inr rfl⟩,
      secDist_update_lt (by omega)⟩
    intro p q hpq
    have hpq' := hneq p q hpq
    have h1 := hk p q hpq
    have h2 := hks p q hpq
    have hlt := lt_of_arrow hskew hup hpq
    by_cases hp : p = i
    · subst hp
      rw [Function.update_self, Function.update_of_ne (Ne.symm hpq')]
      rcases h1 with h1 | h1
      · exfalso
        have hq := hi q (le_antisymm (ha0' q) (by omega))
        rw [Prod.Lex.toLex_le_toLex] at hq
        rcases hq with h | ⟨-, h⟩
        · simp only at h; omega
        · simp only at h; exact absurd h (not_le.2 hlt)
      · left; omega
    · by_cases hq : q = i
      · subst hq
        rw [Function.update_self, Function.update_of_ne hp]
        rcases h1 with h1 | h1
        · right; omega
        · exfalso
          have hp' := hi p (le_antisymm (ha0' p) (by omega))
          rw [Prod.Lex.toLex_le_toLex] at hp'
          rcases hp' with h | ⟨h, -⟩ <;> simp only at h <;> omega
      · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact h1
  · push Not at hpos
    have hneg : ∃ a, k a - ks a < 0 := ⟨a1, lt_of_le_of_ne (hpos a1) (sub_ne_zero.2 ha1)⟩
    obtain ⟨a0, -, ha0⟩ := Finset.exists_min_image Finset.univ (fun a => k a - ks a) hn
    have ha0' : ∀ x, k a0 - ks a0 ≤ k x - ks x := fun x => ha0 x (Finset.mem_univ _)
    obtain ⟨a2, ha2⟩ := hneg
    have hd0 : k a0 - ks a0 < 0 := lt_of_le_of_lt (ha0' a2) ha2
    obtain ⟨i, hiA, hi⟩ := (Finset.univ.filter (fun a => k a - ks a = k a0 - ks a0)).exists_min_image
      (fun a => toLex (k a, (a : ℕ))) ⟨a0, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiA hi
    refine ⟨i, Function.update k i (k i + 1), ⟨hk, ?_, Or.inl rfl⟩,
      secDist_update_lt (by omega)⟩
    intro p q hpq
    have hpq' := hneq p q hpq
    have h1 := hk p q hpq
    have h2 := hks p q hpq
    have hlt := lt_of_arrow hskew hup hpq
    by_cases hp : p = i
    · subst hp
      rw [Function.update_self, Function.update_of_ne (Ne.symm hpq')]
      rcases h1 with h1 | h1
      · right; omega
      · exfalso
        have hq := hi q (le_antisymm (by omega) (ha0' q))
        rw [Prod.Lex.toLex_le_toLex] at hq
        rcases hq with h | ⟨h, -⟩ <;> simp only at h <;> omega
    · by_cases hq : q = i
      · subst hq
        rw [Function.update_self, Function.update_of_ne hp]
        rcases h1 with h1 | h1
        · exfalso
          have hp' := hi p (le_antisymm (by omega) (ha0' p))
          rw [Prod.Lex.toLex_le_toLex] at hp'
          rcases hp' with h | ⟨-, h⟩
          · simp only at h; omega
          · simp only at h; exact absurd h (not_le.2 hlt)
        · left; omega
      · rw [Function.update_of_ne hp, Function.update_of_ne hq]; exact h1

/-- **Induction over sections**: a property of sections that holds at one section and is
preserved by moves holds at every section. -/
theorem section_induction (hskew : IsSkew B) (hup : UpperLabelled B)
    {P : (Fin n → ℤ) → Prop} {ks : Fin n → ℤ} (hks : IsSection B ks) (h0 : P ks)
    (hmove : ∀ k k' i, IsMove B k k' i → P k → P k') {k : Fin n → ℤ} (hk : IsSection B k) :
    P k := by
  induction hd : secDist k ks using Nat.strong_induction_on generalizing k with
  | _ d ih =>
    by_cases hne : k = ks
    · subst hne; exact h0
    obtain ⟨i, k', hm, hlt⟩ := exists_move_toward hskew hup hk hks hne
    exact hmove k' k i hm.symm (ih _ (hd ▸ hlt) hm.2.1 rfl)

lemma isSection_zero (B : Mat n) : IsSection B 0 := fun _ _ _ => Or.inl (by simp)

/-- **Lemma 3.2(a),(b)**: every section has a frame. -/
theorem secFrame_exists (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) : ∃ w, SecFrame B k w :=
  section_induction (P := fun k => ∃ w, SecFrame B k w) hskew hup (isSection_zero B)
    ⟨1, secFrame_zero hskew hup⟩
    (fun _ _ _ hm ⟨w, hw⟩ => ⟨_, hw.move hskew hup hm⟩) hk

/-! ### Lemma 3.2(c): the frame in terms of the section -/

lemma bil_coxeter_right (hskew : IsSkew B) (hup : UpperLabelled B) (x y : Vec n) :
    bil (companion B) y (coxeter B *ᵥ x) = -bil (companion B) x y := by
  simp only [bil]
  rw [mulVec_mulVec, companion_mul_coxeter hskew hup, neg_mulVec, dotProduct_neg,
    dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

lemma eq_zero_of_bil_frame_left {w : Mat n} (hw : IsW (cartan B) w) (hskew : IsSkew B) {z : Vec n}
    (h : ∀ c, bil (companion B) z (w *ᵥ simple c) = 0) : z = 0 := by
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv (isCartanLike_cartan hskew)
  have hv : z ᵥ* (companion B * w) = 0 := by
    ext c
    have := h c
    simp only [bil, mulVec_mulVec, dotProduct_mulVec] at this
    rw [Pi.zero_apply, ← this]
    simp [dotProduct, simple, Pi.single_apply]
  have : z = (z ᵥ* (companion B * w)) ᵥ* (N * companionInv B) := by
    rw [vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc w, hwN, Matrix.one_mul,
      companion_mul_companionInv, vecMul_one]
  rw [this, hv, zero_vecMul]

lemma eq_zero_of_bil_frame_right {w : Mat n} (hw : IsW (cartan B) w) (hskew : IsSkew B)
    {z : Vec n} (h : ∀ c, bil (companion B) (w *ᵥ simple c) z = 0) : z = 0 := by
  obtain ⟨N, -, hNw, hwN⟩ := hw.exists_inv (isCartanLike_cartan hskew)
  have hv : (wᵀ * companion B) *ᵥ z = 0 := by
    ext c
    have := h c
    simp only [bil] at this
    rw [Pi.zero_apply, ← this, ← mulVec_mulVec]
    simp [mulVec, dotProduct, simple, Pi.single_apply, transpose_apply]
  have : z = (companionInv B * Nᵀ) *ᵥ ((wᵀ * companion B) *ᵥ z) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc Nᵀ, ← transpose_mul, hwN,
      transpose_one, Matrix.one_mul, companionInv_mul, one_mulVec]
  rw [this, hv, mulVec_zero]

/-- **Lemma 3.2(c), first form**: `γ_a = Σ_b E_k(a, b) x_b = x_a - Σ_{a → b ∈ Q_k} b x_b`. -/
theorem SecFrame.gamma_eq (hskew : IsSkew B) {k : Fin n → ℤ} {w : Mat n} (hw : SecFrame B k w)
    (a : Fin n) : w *ᵥ simple a = ∑ b, secE B k a b • tclass B (k b) b := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have := eq_zero_of_bil_frame_left hW hskew (z := ∑ b, secE B k a b • tclass B (k b) b -
    w *ᵥ simple a) fun c => by
      rw [bil_sub_l, bil_sum_l, hgram]
      simp only [bil_smul_l, hdual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, sub_self]
  exact (sub_eq_zero.1 this).symm

/-- **Lemma 3.2(c), second form**: `γ_a = -Σ_b E_k(b, a) Φx_b = -Φx_a + Σ_{b → a ∈ Q_k} b Φx_b`. -/
theorem SecFrame.gamma_eq' (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    {w : Mat n} (hw : SecFrame B k w) (a : Fin n) :
    w *ᵥ simple a = -∑ b, secE B k b a • (coxeter B *ᵥ tclass B (k b) b) := by
  obtain ⟨hW, hdual, hgram⟩ := hw
  have := eq_zero_of_bil_frame_right hW hskew (z := -∑ b, secE B k b a •
    (coxeter B *ᵥ tclass B (k b) b) - w *ᵥ simple a) fun c => by
      have hs : ∀ (f : Fin n → Vec n) (y : Vec n), bil (companion B) y (∑ b, f b) =
          ∑ b, bil (companion B) y (f b) := fun f y => by simp [bil, mulVec_sum, dotProduct_sum]
      rw [bil_sub_r, bil_neg_r, hs, hgram]
      simp only [bil_smul_r, bil_coxeter_right hskew hup, hdual, mul_neg, mul_ite, mul_one,
        mul_zero, Finset.sum_neg_distrib, neg_neg, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        sub_self]
  exact (sub_eq_zero.1 this).symm

/-! ### `u` on the transjective component -/

section TU

variable (hskew : IsSkew B) (hup : UpperLabelled B) (sd : SpectralData B)
include hskew hup

lemma tu_eq (x : ℤ × Fin n) : tu sd x = sd.ρ ^ (2 * x.1) * tu sd (0, x.2) := by
  simp only [tu]; exact uval_tclass hskew hup sd x.1 x.2

lemma tu_shift (x : ℤ × Fin n) (d : ℤ) :
    tu sd (x.1 + d, x.2) = sd.ρ ^ (2 * d) * tu sd x := by
  have hρ : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  rw [tu_eq hskew hup sd (x.1 + d, x.2), tu_eq hskew hup sd x]
  simp only
  rw [mul_add, zpow_add₀ hρ]; ring

lemma tu_succ (m : ℤ) (i : Fin n) : tu sd (m + 1, i) = sd.ρ ^ 2 * tu sd (m, i) := by
  have := tu_shift hskew hup sd (m, i) 1
  simpa using this

lemma ev_phiU_tclass (t : ℝ) (m : ℤ) (i : Fin n) :
    ev (phiU sd t) (tclass B m i) = ev (qF sd) (tclass B m i) * (t - tu sd (m, i)) := by
  rw [ev_phiU]
  have hq := (qF_tclass_pos hskew hup sd m i).ne'
  simp only [tu, uval]
  field_simp

lemma tlevel_lt {c : ℝ} (hc : 0 < c) : ∃ M0 : ℤ, ∀ z : ℤ × Fin n, z.1 ≤ M0 → tu sd z < c := by
  set C := ∑ i, tu sd (0, i) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑ i, tu sd (0, i) := Finset.sum_nonneg fun i _ => (tu_pos hskew hup sd _).le
    linarith
  have hρ1 := sd.one_lt
  have hr : (sd.ρ ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hc hC) hr
  refine ⟨-(N : ℤ), fun z hz => ?_⟩
  rw [tu_eq hskew hup sd]
  have hle : tu sd (0, z.2) ≤ C := by
    have := Finset.single_le_sum (f := fun i => tu sd (0, i))
      (fun i _ => (tu_pos hskew hup sd _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : sd.ρ ^ (2 * z.1) ≤ ((sd.ρ ^ 2)⁻¹) ^ N := by
    rw [← zpow_natCast, _root_.inv_zpow', ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  calc sd.ρ ^ (2 * z.1) * tu sd (0, z.2) ≤ ((sd.ρ ^ 2)⁻¹) ^ N * C :=
        mul_le_mul hpow hle (tu_pos hskew hup sd _).le (by positivity)
    _ < c / C * C := by gcongr
    _ = c := div_mul_cancel₀ c hC.ne'

lemma tlevel_gt (c : ℝ) : ∃ M1 : ℤ, ∀ z : ℤ × Fin n, M1 ≤ z.1 → c < tu sd z := by
  set C := ∑ i, |c| / tu sd (0, i) + 1
  have hρ1 := sd.one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt C (show 1 < sd.ρ ^ 2 by nlinarith)
  refine ⟨N, fun z hz => ?_⟩
  rw [tu_eq hskew hup sd]
  have hu := tu_pos hskew hup sd (0, z.2)
  have hle : |c| / tu sd (0, z.2) < C := by
    have := Finset.single_le_sum (f := fun i => |c| / tu sd (0, i))
      (fun i _ => div_nonneg (abs_nonneg c) (tu_pos hskew hup sd _).le) (Finset.mem_univ z.2)
    simp only at this; linarith
  have hpow : (sd.ρ ^ 2) ^ N ≤ sd.ρ ^ (2 * z.1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul]
    exact zpow_le_zpow_right₀ hρ1.le (by push_cast; omega)
  have : |c| < sd.ρ ^ (2 * z.1) * tu sd (0, z.2) := by
    have h1 : |c| < C * tu sd (0, z.2) := by rwa [div_lt_iff₀ hu] at hle
    calc |c| < C * tu sd (0, z.2) := h1
      _ ≤ (sd.ρ ^ 2) ^ N * tu sd (0, z.2) := by gcongr
      _ ≤ sd.ρ ^ (2 * z.1) * tu sd (0, z.2) := by gcongr
  exact lt_of_le_of_lt (le_abs_self c) this

variable (hconn : IsConnected B) (hwild : IsWild B) in
include hconn hwild in
/-- **Corollary 1.2 (Theorem M for arrows)**: `u` strictly decreases along every arrow of `T`. -/
theorem tu_arrow {x y : ℤ × Fin n} (h : TArrow B x y) : tu sd y < tu sd x := by
  have hρ1 := sd.one_lt
  rcases h with ⟨m, hij⟩ | ⟨m, hij⟩
  · obtain ⟨h1, -⟩ := arrow_ineq hskew hup hconn hwild sd hij
    rw [tu_eq hskew hup sd (m, _), tu_eq hskew hup sd (m, _), tu_zero hskew hup sd,
      tu_zero hskew hup sd]
    simp only
    have : 0 < sd.ρ ^ (2 * m) * (sd.ρ ^ 2)⁻¹ := by positivity
    nlinarith
  · rename_i i j
    obtain ⟨-, h2⟩ := arrow_ineq hskew hup hconn hwild sd hij
    rw [tu_eq hskew hup sd (m, i), tu_eq hskew hup sd (m - 1, j), tu_zero hskew hup sd i,
      tu_zero hskew hup sd j]
    simp only
    have hρ0 : sd.ρ ≠ 0 := by linarith
    set ri := sd.ym i / sd.yp i
    set rj := sd.ym j / sd.yp j
    set R := sd.ρ ^ 2 with hRdef
    have hR : 0 < R := by positivity
    have he : sd.ρ ^ (2 * (m - 1)) = sd.ρ ^ (2 * m) * R⁻¹ := by
      rw [show 2 * (m - 1) = 2 * m + (-2) by ring, zpow_add₀ hρ0, _root_.zpow_neg, zpow_two, hRdef,
        sq]
    rw [he]
    have hP : 0 < sd.ρ ^ (2 * m) := by positivity
    have h3 : R⁻¹ * rj < ri := by rw [inv_mul_lt_iff₀ hR]; linarith
    have h4 := mul_lt_mul_of_pos_left h3 (mul_pos hP (inv_pos.2 hR))
    have e : sd.ρ ^ (2 * m) * (R⁻¹ * ri) = sd.ρ ^ (2 * m) * R⁻¹ * ri := by ring
    rw [e]; exact h4

end TU

/-! ### Theorem 2: axis chambers are slice chambers -/

lemma secQ_skew (hskew : IsSkew B) (k : Fin n → ℤ) (a b : Fin n) :
    secQ B k b a = -secQ B k a b := by
  unfold secQ
  by_cases h : k a = k b
  · rw [if_pos h.symm, if_pos h, hskew a b]
  · rw [if_neg (Ne.symm h), if_neg h, hskew a b]

/-- An arrow `a → b` of `Q_k` is an arrow `x_b → x_a` of `T`. -/
lemma secQ_arrow (hskew : IsSkew B) {k : Fin n → ℤ} (hk : IsSection B k) {a b : Fin n}
    (h : 0 < secQ B k a b) : TArrow B (k b, b) (k a, a) := by
  unfold secQ at h
  split_ifs at h with hab
  · rw [← hab]; exact TArrow.down (k a) h
  · have hba : 0 < B b a := by have := hskew a b; omega
    have h1 := hk b a hba
    have := TArrow.up (B := B) (k b) hba
    rwa [show k b - 1 = k a by omega] at this

/-- A vertex of a connected wild quiver has a neighbour. -/
lemma exists_nbr (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (a : Fin n) : ∃ c, B a c ≠ 0 := by
  obtain ⟨z, hz⟩ := wild_deg3 hskew hup hwild
  obtain ⟨x, hx⟩ : ∃ x, B z x ≠ 0 := by
    by_contra h; push Not at h; simp [h] at hz
  have hzx : z ≠ x := fun h => by subst h; exact hx (by have := hskew z z; omega)
  obtain ⟨w, hw⟩ : ∃ w, w ≠ a := by
    by_cases h : z = a
    · exact ⟨x, fun h' => hzx (h.trans h'.symm)⟩
    · exact ⟨z, h⟩
  rcases Relation.ReflTransGen.cases_head (hconn a w) with h | ⟨c, hc, -⟩
  · exact absurd h.symm hw
  · exact ⟨c, hc⟩

section Thm2

variable (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B) (hwild : IsWild B)
  (sd : SpectralData B)
include hskew hup hconn hwild

/-- **Theorem 2, the walls**: `f_a(t) = φ_t(γ_a)` is nonnegative at `t = u(x_a)` and at
`t = u(Φx_a)`, and positive at one of them. -/
theorem SecFrame.ends {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n} (hw : SecFrame B k w)
    (a : Fin n) :
    0 ≤ ev (phiU sd (tu sd (k a, a))) (w *ᵥ simple a) ∧
      0 ≤ ev (phiU sd (tu sd (k a + 1, a))) (w *ᵥ simple a) ∧
      (0 < ev (phiU sd (tu sd (k a, a))) (w *ᵥ simple a) ∨
        0 < ev (phiU sd (tu sd (k a + 1, a))) (w *ᵥ simple a)) := by
  have hρ1 := sd.one_lt
  set A := tu sd (k a, a)
  set C := tu sd (k a + 1, a)
  have hA : ev (phiU sd A) (w *ᵥ simple a) = ∑ b, (secE B k a b : ℝ) *
      (ev (qF sd) (tclass B (k b) b) * (A - tu sd (k b, b))) := by
    rw [hw.gamma_eq hskew a, ev_sum_smul]
    simp only [ev_phiU_tclass hskew hup sd]
  have hC : ev (phiU sd C) (w *ᵥ simple a) = ∑ b, (-(secE B k b a : ℝ)) *
      (ev (qF sd) (tclass B (k b + 1) b) * (C - tu sd (k b + 1, b))) := by
    rw [hw.gamma_eq' hskew hup a, ev_neg, ev_sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← tclass_succ hskew hup, ev_phiU_tclass hskew hup sd]; ring
  -- the terms
  have tA : ∀ b, 0 ≤ (secE B k a b : ℝ) *
      (ev (qF sd) (tclass B (k b) b) * (A - tu sd (k b, b))) ∧
      (0 < secQ B k a b → 0 < (secE B k a b : ℝ) *
        (ev (qF sd) (tclass B (k b) b) * (A - tu sd (k b, b)))) := by
    intro b
    have hq := qF_tclass_pos hskew hup sd (k b) b
    by_cases hb : b = a
    · subst hb
      have h0 : secQ B k b b = 0 := by unfold secQ; simp; have := hskew b b; omega
      simp [A, h0]
    have hE : (secE B k a b : ℝ) = -(pos (secQ B k a b) : ℝ) := by
      simp [QuiverMutation.secE, Ne.symm hb]
    rw [hE]
    by_cases hs : 0 < secQ B k a b
    · have hlt := tu_arrow hskew hup sd hconn hwild (secQ_arrow hskew hk hs)
      have hpos : (pos (secQ B k a b) : ℝ) = secQ B k a b := by
        unfold pos; rw [max_eq_left hs.le]
      have hs' : (0 : ℝ) < secQ B k a b := by exact_mod_cast hs
      rw [hpos]
      have : 0 < (secQ B k a b : ℝ) * (ev (qF sd) (tclass B (k b) b) * (tu sd (k b, b) - A)) :=
        mul_pos hs' (mul_pos hq (by simp only [A]; linarith))
      constructor <;> [nlinarith; (intro; nlinarith)]
    · have hpos : (pos (secQ B k a b) : ℝ) = 0 := by
        unfold pos; rw [max_eq_right (not_lt.1 hs)]; simp
      rw [hpos]; simp [hs]
  have tC : ∀ b, 0 ≤ (-(secE B k b a : ℝ)) *
      (ev (qF sd) (tclass B (k b + 1) b) * (C - tu sd (k b + 1, b))) ∧
      (0 < secQ B k b a → 0 < (-(secE B k b a : ℝ)) *
        (ev (qF sd) (tclass B (k b + 1) b) * (C - tu sd (k b + 1, b)))) := by
    intro b
    have hq := qF_tclass_pos hskew hup sd (k b + 1) b
    by_cases hb : b = a
    · subst hb
      have h0 : secQ B k b b = 0 := by unfold secQ; simp; have := hskew b b; omega
      simp [C, h0]
    have hE : (-(secE B k b a : ℝ)) = (pos (secQ B k b a) : ℝ) := by
      simp [QuiverMutation.secE, hb]
    rw [hE]
    by_cases hs : 0 < secQ B k b a
    · have hlt := tu_arrow hskew hup sd hconn hwild (secQ_arrow hskew hk hs)
      have hpos : (pos (secQ B k b a) : ℝ) = secQ B k b a := by
        unfold pos; rw [max_eq_left hs.le]
      have hs' : (0 : ℝ) < secQ B k b a := by exact_mod_cast hs
      have hlt' : tu sd (k b + 1, b) < C := by
        simp only [C, tu_succ hskew hup sd]
        exact mul_lt_mul_of_pos_left hlt (by positivity)
      rw [hpos]
      have : 0 < (secQ B k b a : ℝ) * (ev (qF sd) (tclass B (k b + 1) b) *
          (C - tu sd (k b + 1, b))) := mul_pos hs' (mul_pos hq (by linarith))
      exact ⟨this.le, fun _ => this⟩
    · have hpos : (pos (secQ B k b a) : ℝ) = 0 := by
        unfold pos; rw [max_eq_right (not_lt.1 hs)]; simp
      rw [hpos]; simp [hs]
  rw [hA, hC]
  refine ⟨Finset.sum_nonneg fun b _ => (tA b).1, Finset.sum_nonneg fun b _ => (tC b).1, ?_⟩
  obtain ⟨c, hc⟩ := exists_nbr hskew hup hconn hwild a
  have hsc : secQ B k a c ≠ 0 := by unfold secQ; split_ifs <;> omega
  rcases lt_or_gt_of_ne hsc with h | h
  · right
    have h' : 0 < secQ B k c a := by rw [secQ_skew hskew k a c]; omega
    exact Finset.sum_pos' (fun b _ => (tC b).1) ⟨c, Finset.mem_univ _, (tC c).2 h'⟩
  · left
    exact Finset.sum_pos' (fun b _ => (tA b).1) ⟨c, Finset.mem_univ _, (tA c).2 h⟩

/-- **Theorem 2**: if `u(x_a) < u < u(Φx_a)` for all `a`, then `φ_u` is positive on the frame. -/
theorem SecFrame.phi_pos {k : Fin n → ℤ} (hk : IsSection B k) {w : Mat n} (hw : SecFrame B k w)
    {u : ℝ} (hlo : ∀ a, tu sd (k a, a) < u) (hhi : ∀ a, u < tu sd (k a + 1, a)) (a : Fin n) :
    0 < ev (phiU sd u) (w *ᵥ simple a) := by
  obtain ⟨h0, h1, h01⟩ := hw.ends hskew hup hconn hwild sd hk a
  set A := tu sd (k a, a)
  set C := tu sd (k a + 1, a)
  have hA := hlo a
  have hC := hhi a
  set v := w *ᵥ simple a
  simp only [ev_phiU] at h0 h1 h01 ⊢
  have key : (u * ev (qF sd) v - ev (pF sd) v) * (C - A) =
      (C - u) * (A * ev (qF sd) v - ev (pF sd) v) + (u - A) * (C * ev (qF sd) v - ev (pF sd) v) := by
    ring
  have hCA : 0 < C - A := by linarith
  have : 0 < (C - u) * (A * ev (qF sd) v - ev (pF sd) v) +
      (u - A) * (C * ev (qF sd) v - ev (pF sd) v) := by
    rcases h01 with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h) (mul_nonneg (by linarith) h1)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) h0) (mul_pos (by linarith) h)
  rw [← key] at this
  exact pos_of_mul_pos_left this hCA.le

end Thm2

/-- A functional positive on the simple roots `w e_a` of `wΔ⁺` has positive system `wΔ⁺`. -/
theorem posSys_eq_wPos_of_pos (hskew : IsSkew B) {w : Mat n} (hw : IsW (cartan B) w)
    {φ : Fin n → ℝ} (hpos : ∀ a, 0 < ev φ (w *ᵥ simple a)) :
    PosSys B φ = WPos B w ∧ Generic B φ := by
  have hS := isCartanLike_cartan hskew
  obtain ⟨N, hN, hNw, hwN⟩ := hw.exists_inv hS
  have hev : ∀ u : Vec n, ev φ (w *ᵥ u) = ∑ i, (u i : ℝ) * ev φ (w *ᵥ simple i) := fun u => by
    rw [mulVec_eq_sum_simple w u, ev_sum_smul]
  have hback : ∀ v : Vec n, w *ᵥ (N *ᵥ v) = v := fun v => by
    rw [mulVec_mulVec, hwN, one_mulVec]
  have hsign : ∀ v, IsRealRoot (cartan B) v →
      (Nonneg (N *ᵥ v) ∧ 0 < ev φ v) ∨ (Nonpos (N *ᵥ v) ∧ ev φ v < 0) := by
    intro v hv
    have hr := hN.isRealRoot hv
    have hne : N *ᵥ v ≠ 0 := realRoot_ne_zero hskew hr
    obtain ⟨i1, hi1⟩ : ∃ i, (N *ᵥ v) i ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    rcases (realRoot_nonneg_xor hskew hr).1 with hn | hn
    · left; refine ⟨hn, ?_⟩
      rw [← hback v, hev]
      exact lt_of_lt_of_le (mul_pos (by exact_mod_cast lt_of_le_of_ne (hn i1) (Ne.symm hi1))
        (hpos i1)) (Finset.single_le_sum (f := fun i => ((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i))
          (fun i _ => mul_nonneg (by exact_mod_cast hn i) (hpos i).le) (Finset.mem_univ i1))
    · right; refine ⟨hn, ?_⟩
      rw [← hback v, hev]
      have : ∑ i, ((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i) ≤
          ((N *ᵥ v) i1 : ℝ) * ev φ (w *ᵥ simple i1) := by
        have := Finset.single_le_sum (f := fun i => -(((N *ᵥ v) i : ℝ) * ev φ (w *ᵥ simple i)))
          (fun i _ => by
            have : ((N *ᵥ v) i : ℝ) ≤ 0 := by exact_mod_cast hn i
            nlinarith [hpos i]) (Finset.mem_univ i1)
        simp only [Finset.sum_neg_distrib] at this; linarith
      exact lt_of_le_of_lt this (mul_neg_of_neg_of_pos
        (by exact_mod_cast lt_of_le_of_ne (hn i1) hi1) (hpos i1))
  refine ⟨?_, fun v hv => ?_⟩
  · ext v
    constructor
    · rintro ⟨hv, hφ⟩
      rcases hsign v hv with ⟨hn, -⟩ | ⟨-, h⟩
      · exact ⟨N *ᵥ v, ⟨hN.isRealRoot hv, hn⟩, (hback v).symm⟩
      · linarith
    · rintro ⟨u, ⟨hu, hn⟩, rfl⟩
      have hv := hw.isRealRoot hu
      refine ⟨hv, ?_⟩
      rcases hsign _ hv with ⟨-, h⟩ | ⟨hn', -⟩
      · exact h
      · exfalso
        have : N *ᵥ (w *ᵥ u) = u := by rw [mulVec_mulVec, hNw, one_mulVec]
        rw [this] at hn'
        exact (realRoot_nonneg_xor hskew hu).2 ⟨hn, hn'⟩
  · rcases hsign v hv with ⟨-, h⟩ | ⟨-, h⟩ <;> [exact h.ne'; exact h.ne]

/-! ### The section of a generic value of `u` -/

/-- **Theorem 2, the section**: for `u > 0`, `{x : u(x) < u}` is `S'_k` for a section `k`; if `u` is
generic, `u(x_a) < u < u(Φx_a)` for every `a`. -/
theorem exists_section_of_u (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u) :
    ∃ k : Fin n → ℤ, IsSection B k ∧ (∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ k x.2) ∧
      (∀ a, tu sd (k a, a) < u) ∧ ((∀ x, tu sd x ≠ u) → ∀ a, u < tu sd (k a + 1, a)) := by
  obtain ⟨M0, hM0⟩ := tlevel_lt hskew hup sd hu
  obtain ⟨M1, hM1⟩ := tlevel_gt hskew hup sd u
  have hk : ∀ j : Fin n, ∃ kj : ℤ, tu sd (kj, j) < u ∧ ∀ m, tu sd (m, j) < u → m ≤ kj := by
    intro j
    obtain ⟨kj, hkj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => tu sd (m, j) < u)
      ⟨M1, fun m hm => by by_contra hc; push Not at hc; linarith [hM1 (m, j) hc.le]⟩
      ⟨M0, hM0 (M0, j) le_rfl⟩
    exact ⟨kj, hkj, hmax⟩
  choose k hk1 hk2 using hk
  have htail : ∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ k x.2 := by
    intro x
    refine ⟨fun h => hk2 x.2 x.1 h, fun h => ?_⟩
    have := tu_shift hskew hup sd x (k x.2 - x.1)
    simp only [add_sub_cancel] at this
    have h1 : 1 ≤ sd.ρ ^ (2 * (k x.2 - x.1)) := one_le_zpow₀ sd.one_lt.le (by omega)
    have h2 := hk1 x.2
    have h3 := tu_pos hskew hup sd x
    nlinarith
  have hsucc : ∀ x y, TArrow B x y → x ∈ {z | tu sd z < u} → y ∈ {z | tu sd z < u} := by
    intro x y hxy hx
    have := tu_arrow hskew hup sd hconn hwild hxy
    simp only [Set.mem_setOf_eq] at hx ⊢; linarith
  refine ⟨k, isSection_of_succClosed {z | tu sd z < u} hsucc k (fun x => htail x), htail, hk1,
    fun hgen a => ?_⟩
  have h := (htail (k a + 1, a)).not.2 (by simp)
  exact lt_of_le_of_ne (not_lt.1 h) (hgen _).symm

/-- **Theorem 2** (axis chambers are slice chambers): for generic `u > 0`, the positive system of
`φ_u` is `wΔ⁺` for a frame `w` of the section `{x : u(x) < u}`, and `φ_u` is generic. -/
theorem axis_chamber (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) {u : ℝ} (hu : 0 < u) (hgen : ∀ x, tu sd x ≠ u) :
    ∃ (k : Fin n → ℤ) (w : Mat n), IsSection B k ∧ (∀ x : ℤ × Fin n, tu sd x < u ↔ x.1 ≤ k x.2) ∧
      SecFrame B k w ∧ (∀ a, 0 < ev (phiU sd u) (w *ᵥ simple a)) ∧
      PosSys B (phiU sd u) = WPos B w ∧ Generic B (phiU sd u) := by
  obtain ⟨k, hk, htail, hlo, hhi⟩ := exists_section_of_u hskew hup hconn hwild sd hu
  obtain ⟨w, hw⟩ := secFrame_exists hskew hup hk
  have hpos := hw.phi_pos hskew hup hconn hwild sd hk hlo (hhi hgen)
  obtain ⟨hP, hG⟩ := posSys_eq_wPos_of_pos hskew hw.1 hpos
  exact ⟨k, w, hk, htail, hw, hpos, hP, hG⟩

/-! ### Slice chambers: triangular Euler matrix and mutation equivalence -/

/-- Mutation at a sink or a source reverses the arrows at that vertex. -/
lemma mutate_sinkSource {A : Mat n} (hA : IsSkew A) {i : Fin n}
    (hi : (∀ j, 0 ≤ A i j) ∨ (∀ j, A i j ≤ 0)) :
    mutate i A = fun a b => if a = i ∨ b = i then -A a b else A a b := by
  ext a b
  unfold mutate
  split_ifs with h
  · rfl
  · have hai : A a i = -A i a := hA i a
    rcases hi with hi | hi
    · have h1 : pos (A a i) = 0 := by unfold pos; have := hi a; rw [hai]; omega
      have h2 : pos (-A i b) = 0 := by unfold pos; have := hi b; omega
      rw [h1, h2]; ring
    · have h1 : pos (A i b) = 0 := by unfold pos; have := hi b; omega
      have h2 : pos (-A a i) = 0 := by unfold pos; have := hi a; rw [hai]; omega
      rw [h1, h2]; ring

/-- A move at `i` is the mutation of `Q_k` at `i`, a sink or source of `Q_k`. -/
lemma IsMove.secQ_mutate (hskew : IsSkew B) {k k' : Fin n → ℤ} {i : Fin n} (h : IsMove B k k' i) :
    secQ B k' = mutate i (secQ B k) := by
  have hsk : IsSkew (secQ B k) := fun a b => secQ_skew hskew k a b
  have hsrc : (∀ j, 0 ≤ secQ B k i j) ∨ (∀ j, secQ B k i j ≤ 0) := by
    have hrow : ∀ j, j ≠ i → (k' i = k i + 1 → 0 ≤ secQ B k i j) ∧
        (k' i = k i - 1 → secQ B k i j ≤ 0) := by
      intro j hj
      obtain ⟨e1, e2⟩ := h.euler hskew hj
      have habs : |secQ B k i j| = |B i j| := by
        unfold secQ; split_ifs <;> simp [abs_neg]
      constructor
      · intro hk'
        obtain ⟨h1, -⟩ := e1 hk'
        simp only [QuiverMutation.secE, if_neg (Ne.symm hj)] at h1
        by_contra hc; push Not at hc
        have : pos (secQ B k i j) = 0 := by unfold pos; rw [max_eq_right hc.le]
        rw [this] at h1
        have : |B i j| = 0 := by omega
        rw [← habs] at this; rw [abs_eq_zero] at this; omega
      · intro hk'
        obtain ⟨h1, -⟩ := e2 hk'
        simp only [QuiverMutation.secE, if_neg (Ne.symm hj)] at h1
        by_contra hc; push Not at hc
        have : pos (secQ B k i j) = secQ B k i j := by unfold pos; rw [max_eq_left hc.le]
        omega
    have hii : secQ B k i i = 0 := by unfold secQ; simp; have := hskew i i; omega
    rcases h.2.2 with hk | hk
    · have hki : k' i = k i + 1 := by rw [hk, Function.update_self]
      left; intro j
      by_cases hj : j = i
      · rw [hj, hii]
      · exact (hrow j hj).1 hki
    · have hki : k' i = k i - 1 := by rw [hk, Function.update_self]
      right; intro j
      by_cases hj : j = i
      · rw [hj, hii]
      · exact (hrow j hj).2 hki
  rw [mutate_sinkSource hsk hsrc]
  ext a b
  have hne : ∀ c, c ≠ i → k' c = k c := fun c hc => h.eq_of_ne hc
  by_cases hab : a = i ∨ b = i
  · rw [if_pos hab]
    -- the entry at a neighbour of `i` changes sign
    have key : ∀ c, secQ B k' i c = -secQ B k i c := by
      intro c
      by_cases hc : c = i
      · subst hc; unfold secQ; simp; have := hskew c c; omega
      obtain ⟨h1, h2⟩ := h.levels hskew (b := c)
      unfold secQ
      rw [hne c hc]
      rcases lt_trichotomy (B i c) 0 with hlt | hz | hgt
      · have hci : 0 < B c i := by have := hskew i c; omega
        obtain ⟨-, hl⟩ := h1 hci
        rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_pos (by omega), if_neg (by omega), neg_neg]
      · simp [hz]
      · obtain ⟨-, hl⟩ := h2 hgt
        rcases hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [if_neg (by omega), if_pos (by omega)]
        · rw [if_pos (by omega), if_neg (by omega), neg_neg]
    rcases hab with rfl | rfl
    · exact key b
    · rw [secQ_skew hskew k' b a, key a, secQ_skew hskew k b a]
  · rw [if_neg hab]
    push Not at hab
    unfold secQ; rw [hne a hab.1, hne b hab.2]

lemma secQ_zero (B : Mat n) : secQ B 0 = B := by ext a b; simp [secQ]

/-- `Q_k` is obtained from `Q₀` by reflections at sinks and sources. -/
theorem secQ_mutEquiv (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) : ∃ ks : List (Fin n), mutateSeq ks B = secQ B k :=
  section_induction (P := fun k => ∃ ks : List (Fin n), mutateSeq ks B = secQ B k) hskew hup
    (isSection_zero B) ⟨[], by rw [secQ_zero]; rfl⟩
    (fun k k' i hm ⟨ks, hks⟩ => ⟨ks ++ [i], by
      rw [mutateSeq_append, hks, hm.secQ_mutate hskew]; rfl⟩) hk

/-- The topological order of `Q_k`: by level, then by label. -/
def secKey (k : Fin n → ℤ) (a : Fin n) : ℤ ×ₗ ℕ := toLex (k a, (a : ℕ))

lemma secKey_injective (k : Fin n → ℤ) : Function.Injective (secKey k) := by
  intro a b h
  simp only [secKey, toLex_inj, Prod.mk.injEq] at h
  exact Fin.ext h.2

lemma secKey_lt_of_secQ (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) {c d : Fin n} (h : 0 < secQ B k c d) : secKey k c < secKey k d := by
  have ht := secQ_arrow hskew hk h
  generalize hx : (k d, d) = x at ht
  generalize hy : (k c, c) = y at ht
  cases ht with
  | down m hij =>
    simp only [Prod.mk.injEq] at hx hy
    obtain ⟨h1, rfl⟩ := hx
    obtain ⟨h2, rfl⟩ := hy
    rw [secKey, secKey, Prod.Lex.toLex_lt_toLex]
    right; exact ⟨by simp only; omega, Fin.lt_def.1 (lt_of_arrow hskew hup hij)⟩
  | up m hij =>
    simp only [Prod.mk.injEq] at hx hy
    rw [secKey, secKey, Prod.Lex.toLex_lt_toLex]
    left; simp only; omega

/-- **Lemma 3.2(b)** as slice-chamber data: in the topological order of `Q_k`, the Euler Gram
matrix of a frame is upper unitriangular with nonpositive entries, and its quiver is `Q_k`, which is
mutation equivalent to `Q₀`. -/
theorem SecFrame.sliceChamber (hskew : IsSkew B) (hup : UpperLabelled B) {k : Fin n → ℤ}
    (hk : IsSection B k) {w : Mat n} (hw : SecFrame B k w) :
    DerivedModel.IsSliceChamber B w (Tuple.sort (secKey k)) ∧
      quiverOfGram ((colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a))ᵀ * companion B *
        colMat fun a => w *ᵥ simple (Tuple.sort (secKey k) a)) =
        relabel (Tuple.sort (secKey k)) (secQ B k) := by
  set σ := Tuple.sort (secKey k)
  have hmono : StrictMono (secKey k ∘ σ) :=
    (Tuple.monotone_sort _).strictMono_of_injective ((secKey_injective k).comp σ.injective)
  have hG : ∀ a b, ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ a)) a b = secE B k (σ a) (σ b) := fun a b => by
    rw [transpose_colMat_mul_mul_apply]; exact hw.2.2 _ _
  have hnn : ∀ a b, a < b → 0 ≤ secQ B k (σ a) (σ b) := by
    intro a b hab
    by_contra hc; push Not at hc
    have h' : 0 < secQ B k (σ b) (σ a) := by rw [secQ_skew hskew k]; omega
    have := secKey_lt_of_secQ hskew hup hk h'
    exact absurd (hmono hab) (not_lt.2 this.le)
  have hdiag : ∀ c, secQ B k c c = 0 := fun c => by
    unfold secQ; simp; have := hskew c c; omega
  have hq : quiverOfGram ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion B *
      colMat fun a => w *ᵥ simple (σ a)) = relabel σ (secQ B k) := by
    ext a b
    simp only [quiverOfGram, hG, relabel, submatrix_apply]
    rcases lt_trichotomy a b with hab | rfl | hab
    · have hne : σ a ≠ σ b := fun h => (ne_of_lt hab) (σ.injective h)
      rw [if_pos hab]
      simp only [QuiverMutation.secE, if_neg hne, neg_neg]
      unfold pos; rw [max_eq_left (hnn a b hab)]
    · simp [hdiag]
    · have hne : σ b ≠ σ a := fun h => (ne_of_lt hab) (σ.injective h)
      rw [if_neg (not_lt.2 hab.le), if_pos hab]
      simp only [QuiverMutation.secE, if_neg hne]
      unfold pos; rw [max_eq_left (hnn b a hab), secQ_skew hskew k (σ a) (σ b), neg_neg]
  obtain ⟨ks, hks⟩ := secQ_mutEquiv hskew hup hk
  refine ⟨⟨hw.1, ⟨fun a => ?_, fun a b hba => ?_⟩, fun a b hab => ?_, ks, σ.symm, ?_⟩, hq⟩
  · rw [hG]; simp [QuiverMutation.secE]
  · have hne : σ a ≠ σ b := fun h => (ne_of_gt hba) (σ.injective h)
    rw [hG]; simp only [QuiverMutation.secE, if_neg hne, neg_eq_zero]
    unfold pos
    have : secQ B k (σ a) (σ b) ≤ 0 := by
      have := hnn b a hba; rw [secQ_skew hskew k] at this; omega
    rw [max_eq_right this]
  · have hne : σ a ≠ σ b := fun h => (ne_of_lt hab) (σ.injective h)
    rw [hG]; simp only [QuiverMutation.secE, if_neg hne]
    have : 0 ≤ pos (secQ B k (σ a) (σ b)) := le_max_right _ _
    omega
  · rw [hq, relabel_symm, hks]

end QuiverMutation
