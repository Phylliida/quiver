import QuiverMutation.UGCharge

/-!
# Log 28, local layer: the pattern potential, its contraction at resets, amplitude propagation

`docs/lean-ug/LIN28-BLUEPRINT.md` §1. A pattern `K` (positions `κ`, Gram matrix `G`, witness `v`, `|K| ≤ 10`,
`v ≤ 231`) is fixed; the moving root `y` is seen through its pairings `p i = ⟨y, σ_i⟩`. A run of `y` seen from `K`
(`KRun`) is a sequence of firings, each either at a node `j ∈ K` (amplitude `p j`, `p ↦ fire G p j`) or at a pivot
outside `K` that is obtuse to `K` (`p ↦ p − a c`, `c ≤ 0` on `K`). This is log 28 §5.1: the lower firing set is
obtuse and contains `K`, within-bin pivots are already folded over the lower bins, and affine macro-firings are
compositions of allowed firings.

* `PK_step`, `PK_run` (§5.1): `P_K(y) = Σ_K v_i p_i` never decreases, and grows by at least the amplitude of every
  firing at a node of `K`.
* `pair_fire_self`, `pair_mono`, `pair_ge_last`: right after a firing at `j`, `p_j = −a`; other steps never lower
  `p_j`.
* `reset_contraction`, `phase_reset_contraction` (§3): with the PE bound `P_K < 2310` at the end of a phase in which
  every node of `K` fires, the potential `F_K = log₂(D_K + 4620)`, `D_K = max(1, 2310 − P_K)`, drops by at least
  `1/7200`. (We use `P_end ≥ −2310 T`, coarser than log 28's `−231 T`; the factor `1 + 1/9240` still suffices.)
* `amp_le_neighbors` (§4): a firing at `i` of amplitude `a` between firings at a neighbour `j` of amplitudes
  `b₋, b₊` has `a ≤ b₋ + b₊`.
* `amplitude_propagation`, `defK_after_central`, `FK_after_central` (§4): over `2R+1` phases each firing at every
  node of `K`, with every firing at `i*` of amplitude `≤ C`, the firings of the central phase have amplitude
  `≤ 2^R C`, so after it `D_K ≤ 2310 + 2310·2^R C` and (for `R ≤ 9`, `C ≥ 1`) `F_K ≤ 21 + log₂ C`.
-/

namespace QuiverMutation.Lin28

open UGCharge

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ### Definitions -/

/-- The pattern hypotheses: `G` is a generalized Cartan matrix on `K`, `(K, v)` is a witness with `v ≤ 231`, and
`|K| ≤ 10` (pattern lemma `UGPattern.pattern_lemma`). -/
structure PatOK (G : Matrix κ κ ℤ) (K : Finset κ) (v : κ → ℤ) : Prop where
  diag : ∀ i ∈ K, G i i = 2
  off : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0
  wit : Witness G K v 231
  card : K.card ≤ 10

/-- The charge `P_K(y) = ⟨y, z_K⟩ = Σ_{i ∈ K} v_i ⟨y, σ_i⟩`. -/
def PK (K : Finset κ) (v p : κ → ℤ) : ℤ := L K v p

/-- The deficit `D_K = max(1, 2310 − P_K)`. -/
def defK (P : ℤ) : ℤ := max 1 (2310 - P)

/-- The potential `F_K = log₂(D_K + 4620)`. -/
noncomputable def FK (P : ℤ) : ℝ := Real.logb 2 ((defK P : ℝ) + 4620)

/-- **A run of `y` seen from `K`** on `[s, e)`: at time `t` the amplitude is `aa t > 0`; a firing at a node `j ∈ K`
(`jj t = some j`) has amplitude `p t j` and updates `p` by `fire G`; a firing at an outside pivot (`jj t = none`)
subtracts `aa t • c` with `c ≤ 0` on `K` (the pivot is obtuse to `K`). -/
structure KRun (G : Matrix κ κ ℤ) (K : Finset κ) (p : ℕ → κ → ℤ) (jj : ℕ → Option κ) (aa : ℕ → ℤ)
    (s e : ℕ) : Prop where
  pos : ∀ t, s ≤ t → t < e → 0 < aa t
  fireK : ∀ t, s ≤ t → t < e → ∀ j, jj t = some j → j ∈ K ∧ aa t = p t j ∧ p (t + 1) = fire G (p t) j
  out : ∀ t, s ≤ t → t < e → jj t = none → ∃ c : κ → ℤ, (∀ i ∈ K, c i ≤ 0) ∧ p (t + 1) = p t - aa t • c

/-- The total amplitude of the firings at nodes of `K` on `[s, e)`. -/
def ampK (jj : ℕ → Option κ) (aa : ℕ → ℤ) (s e : ℕ) : ℤ :=
  ∑ t ∈ Finset.Ico s e, if (jj t).isSome then aa t else 0

/-! ### Helpers -/

lemma exists_last {P : ℕ → Prop} [DecidablePred P] {s e : ℕ} (h : ∃ t, s ≤ t ∧ t < e ∧ P t) :
    ∃ t, s ≤ t ∧ t < e ∧ P t ∧ ∀ t', t < t' → t' < e → ¬ P t' := by
  have hne : ((Finset.Ico s e).filter P).Nonempty := by
    obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, by simp [h1, h2, h3]⟩
  set m := ((Finset.Ico s e).filter P).max' hne
  have hm := Finset.max'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_Ico] at hm
  refine ⟨m, hm.1.1, hm.1.2, hm.2, fun t' h1 h2 hp => ?_⟩
  have : t' ≤ m := Finset.le_max' _ t' (by simp [hp, h2, le_trans hm.1.1 h1.le])
  omega

lemma exists_first {P : ℕ → Prop} [DecidablePred P] {s e : ℕ} (h : ∃ t, s ≤ t ∧ t < e ∧ P t) :
    ∃ t, s ≤ t ∧ t < e ∧ P t ∧ ∀ t', s ≤ t' → t' < t → ¬ P t' := by
  have hne : ((Finset.Ico s e).filter P).Nonempty := by
    obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, by simp [h1, h2, h3]⟩
  set m := ((Finset.Ico s e).filter P).min' hne
  have hm := Finset.min'_mem _ hne
  simp only [Finset.mem_filter, Finset.mem_Ico] at hm
  refine ⟨m, hm.1.1, hm.1.2, hm.2, fun t' h1 h2 hp => ?_⟩
  have : m ≤ t' := Finset.min'_le _ t' (by simp [hp, h1, lt_trans h2 hm.1.2])
  omega

section Run

variable {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {p : ℕ → κ → ℤ} {jj : ℕ → Option κ} {aa : ℕ → ℤ}
  {s e : ℕ}

lemma PK_sub_smul (hP : PatOK G K v) (q c : κ → ℤ) (a : ℤ) (ha : 0 ≤ a) (hc : ∀ i ∈ K, c i ≤ 0) :
    PK K v q ≤ PK K v (q - a • c) := by
  have h : PK K v (q - a • c) = PK K v q - a * ∑ i ∈ K, v i * c i := by
    simp only [PK, L, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hs : ∑ i ∈ K, v i * c i ≤ 0 :=
    Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (by linarith [hP.wit.pos i hi]) (hc i hi)
  rw [h]; nlinarith

/-- **§5.1** One step: `P_K` grows by at least the amplitude of a firing at a node of `K`, and never decreases. -/
lemma PK_step (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {t : ℕ} (h1 : s ≤ t) (h2 : t < e) :
    PK K v (p t) + (if (jj t).isSome then aa t else 0) ≤ PK K v (p (t + 1)) := by
  cases hj : jj t with
  | some j =>
    obtain ⟨hjK, ha, hp⟩ := hr.fireK t h1 h2 j hj
    simp only [Option.isSome_some, if_true]
    rw [hp, ha]
    exact L_fire_ge_add hP.wit hjK (by rw [← ha]; exact hr.pos t h1 h2)
  | none =>
    obtain ⟨c, hc, hp⟩ := hr.out t h1 h2 hj
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, add_zero]
    rw [hp]; exact PK_sub_smul hP _ c _ (hr.pos t h1 h2).le hc

/-- **§5.1** Along a run, `P_K` grows by at least the total amplitude at `K`. -/
lemma PK_run (hP : PatOK G K v) (hr : KRun G K p jj aa s e) :
    ∀ e', s ≤ e' → e' ≤ e → PK K v (p s) + ampK jj aa s e' ≤ PK K v (p e') := by
  intro e' hse he'
  induction e', hse using Nat.le_induction with
  | base => simp [ampK]
  | succ m hm ih =>
    have := PK_step hP hr hm (by omega)
    rw [ampK, Finset.sum_Ico_succ_top hm, ← ampK]
    linarith [ih (by omega)]

/-- Right after a firing at `j`, `p_j = −a`. -/
lemma pair_fire_self (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {t : ℕ} (h1 : s ≤ t) (h2 : t < e)
    {j : κ} (hj : jj t = some j) : p (t + 1) j = -aa t := by
  obtain ⟨hjK, ha, hp⟩ := hr.fireK t h1 h2 j hj
  rw [hp, fire, hP.diag j hjK, ha]; ring

/-- A step that does not fire at `j ∈ K` does not lower `p_j`. -/
lemma pair_step_ge (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {t : ℕ} (h1 : s ≤ t) (h2 : t < e)
    {j : κ} (hjK : j ∈ K) (hne : jj t ≠ some j) : p t j ≤ p (t + 1) j := by
  cases hi : jj t with
  | some i =>
    obtain ⟨hiK, ha, hp⟩ := hr.fireK t h1 h2 i hi
    have hij : j ≠ i := fun h => hne (by rw [hi, h])
    rw [hp, fire]
    have := hP.off j hjK i hiK hij
    have : 0 < p t i := by rw [← ha]; exact hr.pos t h1 h2
    nlinarith
  | none =>
    obtain ⟨c, hc, hp⟩ := hr.out t h1 h2 hi
    rw [hp]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := hc j hjK
    have := hr.pos t h1 h2
    nlinarith

/-- Between firings at `j`, `p_j` never decreases. -/
lemma pair_mono (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {j : κ} (hjK : j ∈ K) {u w : ℕ}
    (hsu : s ≤ u) (huw : u ≤ w) (hwe : w ≤ e) (hno : ∀ t, u ≤ t → t < w → jj t ≠ some j) :
    p u j ≤ p w j := by
  induction w, huw using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    exact (ih (by omega) fun t h1 h2 => hno t h1 (by omega)).trans
      (pair_step_ge hP hr (by omega) (by omega) hjK (hno m hm (by omega)))

/-- After the last firing at `j` (amplitude `a`), `p_j ≥ −a`. -/
lemma pair_ge_last (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {j : κ} (hjK : j ∈ K) {t w : ℕ}
    (hst : s ≤ t) (htw : t < w) (hwe : w ≤ e) (hjt : jj t = some j)
    (hno : ∀ t', t < t' → t' < w → jj t' ≠ some j) : -aa t ≤ p w j := by
  rw [← pair_fire_self hP hr hst (by omega) hjt]
  exact pair_mono hP hr hjK (by omega) (by omega) hwe fun t' h1 h2 => hno t' (by omega) h2

/-! ### §3 The contraction at a completed reset -/

lemma logb_ratio_ge {x y : ℝ} (hy : 0 < y) (hxy : y * (1 + 1 / 9240) ≤ x) :
    1 / 7200 ≤ Real.logb 2 x - Real.logb 2 y := by
  have hx : 0 < x := by nlinarith
  rw [← Real.logb_div hx.ne' hy.ne', Real.logb, le_div_iff₀ (Real.log_pos one_lt_two)]
  have h1 : (9241 / 9240 : ℝ) ≤ x / y := by rw [le_div_iff₀ hy]; linarith
  have h2 : Real.log (9241 / 9240) ≤ Real.log (x / y) := Real.log_le_log (by norm_num) h1
  have h3 : 1 - (9241 / 9240 : ℝ)⁻¹ ≤ Real.log (9241 / 9240) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h4 := Real.log_two_lt_d9
  norm_num at h3
  linarith

/-- **§3 The deficit contraction per completed reset** (abstract form). -/
theorem reset_contraction {Ps Pe T : ℤ} (hT : 1 ≤ T) (hgain : Ps + T ≤ Pe) (hlow : -2310 * T ≤ Pe)
    (hPE : Pe < 2310) : 1 / 7200 ≤ FK Ps - FK Pe := by
  have hDe : defK Pe = 2310 - Pe := max_eq_right (by omega)
  have hDs : 2310 - Ps ≤ defK Ps := le_max_right _ _
  apply logb_ratio_ge
  · have : (1 : ℝ) ≤ defK Pe := by exact_mod_cast le_max_left 1 (2310 - Pe)
    linarith
  · have e1 : ((defK Pe : ℤ) : ℝ) = 2310 - Pe := by rw [hDe]; push_cast; ring
    have e2 : (2310 - Ps : ℝ) ≤ defK Ps := by exact_mod_cast hDs
    have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
    have hg : (Ps : ℝ) + T ≤ Pe := by exact_mod_cast hgain
    have hl : -2310 * (T : ℝ) ≤ Pe := by exact_mod_cast hlow
    rw [e1]; nlinarith

/-- **§3 The contraction for a phase**: a run on `[s, e)` in which every node of `K` fires, ending with
`P_K < 2310` (the PE bound), lowers `F_K` by at least `1/7200`. -/
theorem phase_reset_contraction (hP : PatOK G K v) (hr : KRun G K p jj aa s e)
    (hfire : ∀ i ∈ K, ∃ t, s ≤ t ∧ t < e ∧ jj t = some i) (hK : K.Nonempty)
    (hPE : PK K v (p e) < 2310) : 1 / 7200 ≤ FK (PK K v (p s)) - FK (PK K v (p e)) := by
  have hse : s ≤ e := by
    obtain ⟨i, hi⟩ := hK; obtain ⟨t, h1, h2, -⟩ := hfire i hi; omega
  have hterm : ∀ t ∈ Finset.Ico s e, 0 ≤ (if (jj t).isSome then aa t else 0) := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    split_ifs
    · exact (hr.pos t ht.1 ht.2).le
    · exact le_rfl
  have hle : ∀ t, s ≤ t → t < e → (jj t).isSome → aa t ≤ ampK jj aa s e := by
    intro t h1 h2 hs
    have := Finset.single_le_sum hterm (Finset.mem_Ico.2 ⟨h1, h2⟩)
    simpa [hs] using this
  have hT : 1 ≤ ampK jj aa s e := by
    obtain ⟨i, hi⟩ := hK
    obtain ⟨t, h1, h2, h3⟩ := hfire i hi
    have := hle t h1 h2 (by rw [h3]; rfl)
    have := hr.pos t h1 h2
    omega
  -- `p_e i ≥ −T` for every node of `K`
  have hpe : ∀ i ∈ K, -ampK jj aa s e ≤ p e i := by
    intro i hi
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_last (P := fun t => jj t = some i) (hfire i hi)
    have := pair_ge_last hP hr hi h1 h2 le_rfl h3 h4
    have := hle t h1 h2 (by rw [h3]; rfl)
    omega
  have hlow : -2310 * ampK jj aa s e ≤ PK K v (p e) := by
    have hv : ∑ i ∈ K, v i ≤ 2310 := by
      calc ∑ i ∈ K, v i ≤ ∑ _i ∈ K, (231 : ℤ) := Finset.sum_le_sum fun i hi => hP.wit.le i hi
        _ = 231 * K.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2310 := by have := hP.card; omega
    have h1 : ∑ i ∈ K, v i * (-ampK jj aa s e) ≤ PK K v (p e) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpe i hi) (by linarith [hP.wit.pos i hi])
    have h2 : ∑ i ∈ K, v i * (-ampK jj aa s e) = -(ampK jj aa s e) * ∑ i ∈ K, v i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2] at h1
    nlinarith
  exact reset_contraction hT (PK_run hP hr e hse le_rfl) hlow hPE

/-! ### §4 Amplitude propagation -/

/-- **§4** `a ≤ b₋ + b₊`: a firing at `i` between the nearest firings at a neighbour `j`. -/
lemma amp_le_neighbors (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {i j : κ} (hjK : j ∈ K)
    (hG : G j i ≤ -1) {tm t tp : ℕ} (hs : s ≤ tm) (h1 : tm < t) (h2 : t < tp) (he : tp < e)
    (hjm : jj tm = some j) (hit : jj t = some i) (hjp : jj tp = some j)
    (hno : ∀ t', tm < t' → t' < tp → jj t' ≠ some j) : aa t ≤ aa tm + aa tp := by
  have e1 := pair_fire_self hP hr hs (by omega) hjm
  have m1 : p (tm + 1) j ≤ p t j :=
    pair_mono hP hr hjK (by omega) (by omega) (by omega) fun t' h1' h2' => hno t' (by omega) (by omega)
  obtain ⟨-, ha, hp⟩ := hr.fireK t (by omega) (by omega) i hit
  have e2 : p (t + 1) j = p t j - G j i * p t i := by rw [hp, fire]
  have m2 : p (t + 1) j ≤ p tp j :=
    pair_mono hP hr hjK (by omega) (by omega) (by omega) fun t' h1' h2' => hno t' (by omega) h2'
  obtain ⟨-, hap, -⟩ := hr.fireK tp (by omega) (by omega) j hjp
  have hpos := hr.pos t (by omega) (by omega)
  rw [← ha] at e2
  nlinarith

/-- The hypotheses of the amplitude propagation lemma: `2R+1` phases `[b k, b (k+1))` inside the run, each with a
firing at every node of `K`; a distance function `d` to the node `i*` with neighbours `nb` one step closer
(`G (nb i) i ≤ −1`); and the bound `C` on the amplitudes of the firings at `i*`. -/
structure PropData (G : Matrix κ κ ℤ) (K : Finset κ) (jj : ℕ → Option κ) (aa : ℕ → ℤ) (s e R : ℕ)
    (b : ℕ → ℕ) (istar : κ) (d : κ → ℕ) (nb : κ → κ) (C : ℝ) : Prop where
  b0 : s ≤ b 0
  be : b (2 * R + 1) ≤ e
  mono : Monotone b
  phase : ∀ k < 2 * R + 1, ∀ i ∈ K, ∃ t, b k ≤ t ∧ t < b (k + 1) ∧ jj t = some i
  istar_mem : istar ∈ K
  d0 : ∀ i ∈ K, d i = 0 → i = istar
  dR : ∀ i ∈ K, d i ≤ R
  nbr : ∀ i ∈ K, 0 < d i → nb i ∈ K ∧ nb i ≠ i ∧ d (nb i) + 1 = d i ∧ G (nb i) i ≤ -1
  bound : ∀ t, b 0 ≤ t → t < b (2 * R + 1) → jj t = some istar → (aa t : ℝ) ≤ C

/-- **§4 Amplitude propagation**: every firing in the central phase has amplitude `≤ 2^R C`. -/
theorem amplitude_propagation (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {R : ℕ} {b : ℕ → ℕ}
    {istar : κ} {d : κ → ℕ} {nb : κ → κ} {C : ℝ} (hD : PropData G K jj aa s e R b istar d nb C) :
    ∀ t, b R ≤ t → t < b (R + 1) → ∀ i, jj t = some i → (aa t : ℝ) ≤ 2 ^ R * C := by
  -- `C ≥ 0`
  have hC : 0 ≤ C := by
    obtain ⟨t, h1, h2, h3⟩ := hD.phase 0 (by omega) istar hD.istar_mem
    rw [zero_add] at h2
    have := hD.bound t h1 (lt_of_lt_of_le h2 (hD.mono (by omega))) h3
    have := hr.pos t (le_trans hD.b0 h1) (by have := hD.mono (show 1 ≤ 2 * R + 1 by omega); have := hD.be; omega)
    have : (0 : ℝ) < aa t := by exact_mod_cast this
    linarith
  have hin : ∀ t, b 0 ≤ t → t < b (2 * R + 1) → s ≤ t ∧ t < e := fun t h1 h2 =>
    ⟨le_trans hD.b0 h1, lt_of_lt_of_le h2 hD.be⟩
  -- the claim, by induction on the distance
  have claim : ∀ m, m ≤ R → ∀ i ∈ K, d i ≤ m → ∀ t, b m ≤ t → t < b (2 * R - m + 1) →
      jj t = some i → (aa t : ℝ) ≤ 2 ^ m * C := by
    intro m
    induction m with
    | zero =>
      intro _ i hi hdi t h1 h2 hjt
      have := hD.d0 i hi (by omega)
      subst this
      simpa using hD.bound t h1 (by simpa using h2) hjt
    | succ m ih =>
      intro hmR i hi hdi t h1 h2 hjt
      have hbm : b m ≤ b (m + 1) := hD.mono (by omega)
      have hbw : b (2 * R - (m + 1) + 1) ≤ b (2 * R - m + 1) := hD.mono (by omega)
      have hw0 : b 0 ≤ b m := hD.mono (by omega)
      have hwe : b (2 * R - m + 1) ≤ b (2 * R + 1) := hD.mono (by omega)
      rcases Nat.lt_or_ge m (d i) with hlt | hge
      · -- `d i = m + 1`: propagate from the neighbour `j = nb i`
        obtain ⟨hjK, hji, hdj, hG⟩ := hD.nbr i hi (by omega)
        set j := nb i
        have hdjm : d j ≤ m := by omega
        obtain ⟨t1, ht1a, ht1b, ht1c⟩ := hD.phase m (by omega) j hjK
        obtain ⟨t2, ht2a, ht2b, ht2c⟩ := hD.phase (2 * R - m) (by omega) j hjK
        have ht1t : t1 < t := lt_of_lt_of_le ht1b h1
        have htt2 : t < t2 := lt_of_lt_of_le h2 (by rw [show 2 * R - (m + 1) + 1 = 2 * R - m by omega]; exact ht2a)
        obtain ⟨tm, htm1, htm2, htm3, htm4⟩ :=
          exists_last (P := fun t' => jj t' = some j) ⟨t1, le_rfl, ht1t, ht1c⟩
        obtain ⟨tp, htp1, htp2, htp3, htp4⟩ :=
          exists_first (P := fun t' => jj t' = some j) (s := t + 1) (e := t2 + 1) ⟨t2, htt2, by omega, ht2c⟩
        have hno : ∀ t', tm < t' → t' < tp → jj t' ≠ some j := by
          intro t' ha hb
          rcases lt_trichotomy t' t with hc | rfl | hc
          · exact htm4 t' ha hc
          · rw [hjt]; exact fun h => hji (Option.some_injective _ h).symm
          · exact htp4 t' (by omega) hb
        have hint := hin tm (le_trans hw0 (le_trans ht1a htm1)) (by
          have : tm < b (2 * R + 1) := lt_of_lt_of_le (lt_trans htm2 htt2) (le_trans (by omega) (le_trans
            (le_of_lt ht2b) hwe))
          exact this)
        have hinp : tp < e := by
          have : tp < b (2 * R - m + 1) := lt_of_le_of_lt (by omega) ht2b
          exact lt_of_lt_of_le this (le_trans hwe hD.be)
        have key := amp_le_neighbors hP hr hjK hG hint.1 htm2 (by omega) hinp htm3 hjt htp3 hno
        have bm := ih (by omega) j hjK hdjm tm (le_trans ht1a htm1)
          (lt_of_lt_of_le (lt_trans htm2 htt2) (le_of_lt ht2b)) htm3
        have bp := ih (by omega) j hjK hdjm tp (le_trans (le_trans hbm h1) (by omega)) (by omega) htp3
        have key' : (aa t : ℝ) ≤ aa tm + aa tp := by exact_mod_cast key
        rw [pow_succ]; linarith
      · -- `d i ≤ m`
        have := ih (by omega) i hi hge t (le_trans hbm h1) (lt_of_lt_of_le h2 hbw) hjt
        have h2m : (2 : ℝ) ^ m * C ≤ 2 ^ (m + 1) * C :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hC
        linarith
  intro t h1 h2 i hjt
  have hiK : i ∈ K := (hr.fireK t (le_trans hD.b0 (le_trans (hD.mono (by omega)) h1))
    (lt_of_lt_of_le h2 (le_trans (hD.mono (by omega)) hD.be)) i hjt).1
  exact claim R le_rfl i hiK (hD.dR i hiK) t h1 (by rwa [show 2 * R - R + 1 = R + 1 by omega]) hjt

/-- **§4 The deficit after the central phase**: `D_K ≤ 2310 + 2310 · 2^R C`. -/
theorem defK_after_central (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {R : ℕ} {b : ℕ → ℕ}
    {istar : κ} {d : κ → ℕ} {nb : κ → κ} {C : ℝ} (hD : PropData G K jj aa s e R b istar d nb C) :
    (defK (PK K v (p (b (R + 1)))) : ℝ) ≤ 2310 + 2310 * 2 ^ R * C := by
  have hamp := amplitude_propagation hP hr hD
  have hC : 0 ≤ C := by
    obtain ⟨t, h1, h2, h3⟩ := hD.phase R (by omega) istar hD.istar_mem
    have := hamp t h1 h2 istar h3
    have := hr.pos t (le_trans hD.b0 (le_trans (hD.mono (by omega)) h1))
      (lt_of_lt_of_le h2 (le_trans (hD.mono (by omega)) hD.be))
    have : (0 : ℝ) < aa t := by exact_mod_cast this
    have : (0 : ℝ) < 2 ^ R * C := by linarith
    exact le_of_lt (pos_of_mul_pos_right this (by positivity))
  -- every node of `K` has `p ≥ −2^R C` at the end of the central phase
  have hpe : ∀ i ∈ K, -(2 ^ R * C) ≤ (p (b (R + 1)) i : ℝ) := by
    intro i hi
    obtain ⟨t, h1, h2, h3, h4⟩ := exists_last (P := fun t => jj t = some i) (hD.phase R (by omega) i hi)
    have hs : s ≤ t := le_trans hD.b0 (le_trans (hD.mono (by omega)) h1)
    have := pair_ge_last hP hr hi hs h2 (le_trans (hD.mono (by omega)) hD.be) h3 h4
    have hb := hamp t h1 h2 i h3
    have : (-(aa t) : ℝ) ≤ p (b (R + 1)) i := by exact_mod_cast this
    linarith
  have hv : ∑ i ∈ K, (v i : ℝ) ≤ 2310 := by
    have : ∑ i ∈ K, v i ≤ 2310 := by
      calc ∑ i ∈ K, v i ≤ ∑ _i ∈ K, (231 : ℤ) := Finset.sum_le_sum fun i hi => hP.wit.le i hi
        _ = 231 * K.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 2310 := by have := hP.card; omega
    exact_mod_cast this
  have hPK : -(2310 * 2 ^ R * C) ≤ (PK K v (p (b (R + 1))) : ℝ) := by
    have h1 : ∑ i ∈ K, (v i : ℝ) * (-(2 ^ R * C)) ≤ ∑ i ∈ K, (v i : ℝ) * (p (b (R + 1)) i : ℝ) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hpe i hi) (by
        have := hP.wit.pos i hi; exact_mod_cast (show (0 : ℤ) ≤ v i by omega))
    have h2 : ∑ i ∈ K, (v i : ℝ) * (-(2 ^ R * C)) = -(2 ^ R * C) * ∑ i ∈ K, (v i : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (PK K v (p (b (R + 1))) : ℝ) = ∑ i ∈ K, (v i : ℝ) * (p (b (R + 1)) i : ℝ) := by
      simp [PK, L]
    rw [h2] at h1
    rw [h3]
    have : 0 ≤ 2 ^ R * C := by positivity
    nlinarith
  have : (defK (PK K v (p (b (R + 1)))) : ℝ) =
      max 1 (2310 - (PK K v (p (b (R + 1))) : ℝ)) := by simp [defK]
  rw [this]
  refine max_le (by have : (0 : ℝ) ≤ 2310 * 2 ^ R * C := by positivity
                    linarith) (by linarith)

/-- **§4 Consequence**: after the central phase, `F_K ≤ 21 + log₂ C` (for `R ≤ 9`, i.e. `|K| ≤ 10`, and `C ≥ 1`). -/
theorem FK_after_central (hP : PatOK G K v) (hr : KRun G K p jj aa s e) {R : ℕ} {b : ℕ → ℕ}
    {istar : κ} {d : κ → ℕ} {nb : κ → κ} {C : ℝ} (hD : PropData G K jj aa s e R b istar d nb C)
    (hR : R ≤ 9) (hC1 : 1 ≤ C) : FK (PK K v (p (b (R + 1)))) ≤ 21 + Real.logb 2 C := by
  have h := defK_after_central hP hr hD
  have hpow : (2 : ℝ) ^ R ≤ 2 ^ 9 := pow_le_pow_right₀ (by norm_num) hR
  have hD1 : (1 : ℝ) ≤ defK (PK K v (p (b (R + 1)))) := by
    exact_mod_cast le_max_left 1 (2310 - PK K v (p (b (R + 1))))
  have hbound : (defK (PK K v (p (b (R + 1)))) : ℝ) + 4620 ≤ 2 ^ 21 * C := by nlinarith
  have hC0 : 0 < C := by linarith
  calc FK (PK K v (p (b (R + 1)))) ≤ Real.logb 2 (2 ^ 21 * C) :=
        Real.logb_le_logb_of_le one_lt_two (by linarith) hbound
    _ = 21 + Real.logb 2 C := by
        rw [Real.logb_mul (by positivity) hC0.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring

end Run

end QuiverMutation.Lin28
