import QuiverMutation.Paper.Descent.Fuel

/-!
# Paper §5.2: Theorem 5.8 (running time), determinism, and the remark on `-w`

* `chosen_unique`, `step_det`: Algorithm 5.2 is deterministic;
* `terminates`: on every input the run reaches `done W` or `fail` (strong induction on the potential `Φ`);
* entry and contact bounds along the run (`entry_bound`, `cand_bound`, `contact_bound`);
* `thm_5_8`; `neg_w`: replacing `w` by `-w` negates all vectors and changes nothing else.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen bitLen_mono bitLen_pos)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### Determinism -/

theorem chosen_unique {st : DState n} {x y x' y' : Fin n} (h : Chosen U w st x y)
    (h' : Chosen U w st x' y') : x = x' ∧ y = y' := by
  have hy : y = y' := by
    rcases h.2.1 y' ⟨x', h'.1⟩ with e | h1
    · exact e.symm
    rcases h'.2.1 y ⟨x, h.1⟩ with e | h2
    · exact e
    exact absurd h2 (lowerPrio_asymm h1)
  subst hy
  refine ⟨?_, rfl⟩
  rcases h.2.2 x' h'.1 with e | h1 | ⟨h1, h1'⟩
  · exact e.symm
  · rcases h'.2.2 x h.1 with e | h2 | ⟨h2, -⟩
    · exact e
    · omega
    · omega
  · rcases h'.2.2 x h.1 with e | h2 | ⟨-, h2'⟩
    · exact e
    · omega
    · exact absurd h2' (lowerPrio_asymm h1')

/-- **Algorithm 5.2 is deterministic.** -/
theorem step_det {c c1 c2 : Cfg n} {e1 e2 : Ev} (h1 : Step U w c e1 c1) (h2 : Step U w c e2 c2) :
    c1 = c2 ∧ e1 = e2 := by
  cases h1 with
  | stop st hn =>
    cases h2 with
    | stop => exact ⟨rfl, rfl⟩
    | startFail _ x y hch _ => exact absurd ⟨x, hch.1⟩ (hn y)
    | start _ x y hch _ => exact absurd ⟨x, hch.1⟩ (hn y)
  | startFail st x y hch heq =>
    cases h2 with
    | stop _ hn => exact absurd ⟨x, hch.1⟩ (hn y)
    | startFail => exact ⟨rfl, rfl⟩
    | start _ x' y' hch' hne =>
      obtain ⟨rfl, rfl⟩ := chosen_unique hch hch'; exact absurd heq hne
  | start st x y hch hne =>
    cases h2 with
    | stop _ hn => exact absurd ⟨x, hch.1⟩ (hn y)
    | startFail _ x' y' hch' heq =>
      obtain ⟨rfl, rfl⟩ := chosen_unique hch hch'; exact absurd heq hne
    | start _ x' y' hch' _ =>
      obtain ⟨rfl, rfl⟩ := chosen_unique hch hch'; exact ⟨rfl, rfl⟩
  | complete st t g hm =>
    cases h2 with
    | complete => exact ⟨rfl, rfl⟩
    | moveFail _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveNext _ _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveStop _ _ _ _ hm' => rw [hm] at hm'; cases hm'
  | moveFail st t g hm =>
    cases h2 with
    | complete _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveFail => exact ⟨rfl, rfl⟩
    | moveNext _ _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveStop _ _ _ _ hm' => rw [hm] at hm'; cases hm'
  | moveNext st st' t g hm =>
    cases h2 with
    | complete _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveFail _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveNext _ _ _ _ hm' => rw [hm] at hm'; cases hm'; exact ⟨rfl, rfl⟩
    | moveStop _ _ _ _ hm' => rw [hm] at hm'; cases hm'
  | moveStop st st' t g hm =>
    cases h2 with
    | complete _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveFail _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveNext _ _ _ _ hm' => rw [hm] at hm'; cases hm'
    | moveStop _ _ _ _ hm' => rw [hm] at hm'; cases hm'; exact ⟨rfl, rfl⟩

/-- `done` and `fail` are terminal. -/
lemma terminal_done {W : Mat n} {e : Ev} {c : Cfg n} : ¬ Step U w (.done W) e c := by
  intro h; cases h

lemma terminal_fail {e : Ev} {c : Cfg n} : ¬ Step U w .fail e c := by
  intro h; cases h

/-! ### Termination -/

/-- The run from a reached `choose st` (with its block of completed sweeps) reaches `done` or `fail`. -/
theorem terminates_from (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) :
    ∀ N : ℕ, ∀ st stb : DState n, ∀ blk, Phi w st blk = N → Reach U w (.choose st) →
      Reach U w (.choose stb) → CompRun U w stb blk st →
      ∃ c, (c = .fail ∨ ∃ W, c = .done W) ∧ Relation.ReflTransGen (Step' U w) (.choose st) c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro st stb blk hN hr hrb hcr
  by_cases hp : ∃ y, HasPartner U w st y
  swap
  · push Not at hp
    exact ⟨_, Or.inr ⟨_, rfl⟩, Relation.ReflTransGen.single ⟨_, Step.stop st hp⟩⟩
  obtain ⟨x, y, hch⟩ := exists_chosen hp
  by_cases heq : st.ht w x = st.ht w y
  · exact ⟨_, Or.inl rfl, Relation.ReflTransGen.single ⟨_, Step.startFail st x y hch heq⟩⟩
  obtain ⟨hpos, -⟩ := reach_inv hU hw hr rfl
  have hn : 1 ≤ n := by have := x.isLt; omega
  -- the sweep
  have inner : ∀ M j st', n ≤ j + M →
      SweepPath U w (trav w st x y) (st.pos (goalL w st x y)) st j st' →
      ∃ c, (c = .fail ∨ ∃ W, c = .done W) ∧
        Relation.ReflTransGen (Step' U w) (.sweep st' (trav w st x y) (st.pos (goalL w st x y))) c := by
    intro M
    induction M with
    | zero =>
      intro j st' hj hpath
      have := sinv_len_le (sinv_path hch heq hpos hpath); omega
    | succ M ihM =>
      intro j st' hj hpath
      have hreach' : Reach U w (.sweep st' (trav w st x y) (st.pos (goalL w st x y))) :=
        sweepPath_reach hpath (hr.tail ⟨_, Step.start st x y hch heq⟩)
      rcases hm : moveRes U w (trav w st x y) (st.pos (goalL w st x y)) st' with _ | _ | st'' | st''
      · -- arrive: a completed sweep
        have hcs : CompSweep U w st (x, y) st' := ⟨hch, heq, j, hpath, hm⟩
        have hcr' := compRun_append hcr hcs
        have hlen := compRun_length hU hw hcr' hrb
        have hbl := (sweep_complete hch heq hpos hpath hm).2.2.2.2.2.2.2.2.2.2
        have hb : bsum w st' = bsum w st := by unfold bsum; congr 1; ext ℓ; exact hbl ℓ
        have hphi := phi_complete (p := (x, y)) hb hlen
        obtain ⟨c, hc, hrc⟩ := IH _ (by omega) st' stb (blk ++ [(x, y)]) rfl
          (compSweep_reach hcs hr) hrb hcr'
        exact ⟨c, hc, Relation.ReflTransGen.head ⟨_, Step.complete _ _ _ hm⟩ hrc⟩
      · exact ⟨_, Or.inl rfl, Relation.ReflTransGen.single ⟨_, Step.moveFail _ _ _ hm⟩⟩
      · have hj' : n ≤ (j + 1) + M := by omega
        obtain ⟨c, hc, hrc⟩ := ihM (j + 1) st'' hj' (hpath.step hm)
        exact ⟨c, hc, Relation.ReflTransGen.head ⟨_, Step.moveNext _ _ _ _ hm⟩ hrc⟩
      · obtain ⟨hb, hpos'⟩ := bsum_interrupt hpath hpos hm
        have hphi := phi_interrupt (blk := blk) hb (bsum_ge st'' hpos')
        have hr'' : Reach U w (.choose st'') := hreach'.tail ⟨_, Step.moveStop _ _ _ _ hm⟩
        obtain ⟨c, hc, hrc⟩ := IH _ (by omega) st'' st'' [] rfl hr'' hr'' (CompRun.nil _)
        exact ⟨c, hc, Relation.ReflTransGen.head ⟨_, Step.moveStop _ _ _ _ hm⟩ hrc⟩
  obtain ⟨c, hc, hrc⟩ := inner n 0 st (by omega) SweepPath.refl
  exact ⟨c, hc, Relation.ReflTransGen.head ⟨_, Step.start st x y hch heq⟩ hrc⟩

/-- **Termination on every input**: Algorithm 5.2 outputs some `W` or fails. -/
theorem terminates (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) : (∃ W, Outputs U w W) ∨ Fails U w := by
  obtain ⟨c, hc, hrc⟩ := terminates_from hU hw _ (initState w) (initState w) [] rfl
    Relation.ReflTransGen.refl Relation.ReflTransGen.refl (CompRun.nil _)
  rcases hc with rfl | ⟨W, rfl⟩
  · exact Or.inr hrc
  · exact Or.inl ⟨W, hrc⟩

/-! ### Size bounds -/

/-- `h̄ = max_ℓ |w_ℓ|`. -/
def hbar (w : Vec n) : ℕ := Finset.univ.sup fun ℓ => (w ℓ).natAbs

lemma abs_le_hbar (w : Vec n) (ℓ : Fin n) : |w ℓ| ≤ (hbar w : ℤ) := by
  have : (w ℓ).natAbs ≤ hbar w := Finset.le_sup (f := fun ℓ => (w ℓ).natAbs) (Finset.mem_univ ℓ)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

/-- In a crossing that passes (5.1), `c ≤ b`. -/
lemma gap_c_le {a b c : ℤ} (ha : 0 < a) (hc : 0 < c) (hg : gapOK a b c) : c ≤ b := by
  obtain ⟨hab, hgap⟩ := hg
  by_contra h
  push Not at h
  have h1 : (b + 1) * a * b ≤ c * a * b := by
    apply mul_le_mul_of_nonneg_right _ (by omega)
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  nlinarith

lemma abs_comb_le {p q x y M : ℤ} (hx : |x| ≤ M) (hy : |y| ≤ M) :
    |p * x - q * y| ≤ (|p| + |q|) * M := by
  calc |p * x - q * y| ≤ |p * x| + |q * y| := abs_sub _ _
    _ = |p| * |x| + |q| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |p| * M + |q| * M := by
        gcongr
    _ = (|p| + |q|) * M := by ring

/-- A crossing replaces vectors by combinations with coefficient sums `≤ 2h̄ + 3`. -/
lemma crossVecs_bound {st : DState n} {u v : Fin n} {M h : ℤ} (huv : u ≠ v) (hM : 0 ≤ M)
    (hb : ∀ ℓ i, |st.v ℓ i| ≤ M) (ha : 0 < st.ht w u) (hbh : st.ht w v ≤ h)
    (hc : 0 < st.con U u v) (hg : gapOK (st.ht w u) (st.ht w v) (st.con U u v)) :
    ∀ ℓ i, |crossVecs U w st u v ℓ i| ≤ (2 * h + 3) * M := by
  have hab := hg.1
  have hcb := gap_c_le ha hc hg
  have hh : 1 ≤ h := by omega
  have hM' : ∀ ℓ i, |st.v ℓ i| ≤ (2 * h + 3) * M := fun ℓ i =>
    (hb ℓ i).trans (le_mul_of_one_le_left hM (by omega))
  intro ℓ i
  by_cases hd : IsDiv (st.ht w u) (st.ht w v) (st.con U u v)
  · rw [crossVecs_div huv hd]
    have hk0 : 0 ≤ st.ht w u / (st.ht w v - st.ht w u) := Int.ediv_nonneg (by omega) (by omega)
    have hka : st.ht w u / (st.ht w v - st.ht w u) ≤ st.ht w u := Int.ediv_le_self _ (by omega)
    by_cases hℓv : ℓ = v
    · rw [hℓv]
      simp only [Function.update_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_comb_le (hb _ i) (hb _ i)).trans ?_
      rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
      exact mul_le_mul_of_nonneg_right (by omega) hM
    · rw [Function.update_of_ne hℓv]
      by_cases hℓu : ℓ = u
      · rw [hℓu]
        simp only [Function.update_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        refine (abs_comb_le (hb _ i) (hb _ i)).trans ?_
        rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]
        exact mul_le_mul_of_nonneg_right (by omega) hM
      · rw [Function.update_of_ne hℓu]; exact hM' ℓ i
  · rw [crossVecs_refl hd]
    by_cases hℓv : ℓ = v
    · rw [hℓv]
      simp only [Function.update_self, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have he : |eta (st.ht w u) (st.ht w v) (st.con U u v)| = 1 := by unfold eta; split_ifs <;> simp
      rw [abs_mul, he, one_mul]
      have := abs_comb_le (p := 1) (q := st.con U u v) (hb v i) (hb u i)
      rw [one_mul, abs_one, abs_of_pos hc] at this
      refine this.trans (mul_le_mul_of_nonneg_right (by omega) hM)
    · rw [Function.update_of_ne hℓv]; exact hM' ℓ i

/-- The pairing of two vectors with entries `≤ M`: `|(x, y)_U| ≤ 2ū n² M²`. -/
lemma pair_bound {x y : Vec n} {M : ℤ} {ub : ℕ} (hM : 0 ≤ M) (hUb : ∀ i j, |U i j| ≤ ub)
    (hx : ∀ i, |x i| ≤ M) (hy : ∀ i, |y i| ≤ M) : |pair U x y| ≤ 2 * ub * n ^ 2 * M ^ 2 := by
  have hG : ∀ i j, |(U + Uᵀ) i j| ≤ 2 * ub := by
    intro i j
    simp only [Matrix.add_apply, transpose_apply]
    calc |U i j + U j i| ≤ |U i j| + |U j i| := abs_add_le _ _
      _ ≤ ub + ub := add_le_add (hUb i j) (hUb j i)
      _ = 2 * ub := by ring
  have hinner : ∀ i, |((U + Uᵀ) *ᵥ y) i| ≤ n * (2 * ub * M) := by
    intro i
    simp only [mulVec, dotProduct]
    calc |∑ j, (U + Uᵀ) i j * y j| ≤ ∑ j, |(U + Uᵀ) i j * y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, 2 * (ub : ℤ) * M := by
          apply Finset.sum_le_sum; intro j _
          rw [abs_mul]
          exact mul_le_mul (hG i j) (hy j) (abs_nonneg _) (by positivity)
      _ = n * (2 * ub * M) := by simp
  unfold pair
  simp only [dotProduct]
  calc |∑ i, x i * ((U + Uᵀ) *ᵥ y) i| ≤ ∑ i, |x i * ((U + Uᵀ) *ᵥ y) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, M * (n * (2 * ub * M)) := by
        apply Finset.sum_le_sum; intro i _
        rw [abs_mul]
        exact mul_le_mul (hx i) (hinner i) (abs_nonneg _) hM
    _ = 2 * ub * n ^ 2 * M ^ 2 := by simp; ring

/-! ### Bounds along the run -/

lemma reach_runC {c : Cfg n} (h : Reach U w c) : ∃ s m k, RunC U w c s m k := by
  induction h with
  | refl => exact ⟨0, 0, 0, RunC.init⟩
  | tail _ hs ih =>
    obtain ⟨s, m, k, hr⟩ := ih
    obtain ⟨e, hs⟩ := hs
    by_cases h1 : e = .start
    · subst h1; exact ⟨_, _, _, hr.start hs⟩
    by_cases h2 : e = .move
    · subst h2; exact ⟨_, _, _, hr.move hs⟩
    exact ⟨_, _, _, hr.other hs h1 h2⟩

lemma entry_init (w : Vec n) (ℓ i : Fin n) : |(initState w).v ℓ i| ≤ 1 := by
  simp only [initState, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
  split_ifs
  · rw [mul_one]
    rcases Int.sign_trichotomy (w ℓ) with h | h | h <;> rw [h] <;> norm_num
  · simp

/-- One crossing from a reached state: the candidate vectors are bounded by `(2h̄+3) M`. -/
lemma cand_bound_step {st : DState n} {t z : Fin n} {M : ℤ} (htz : t ≠ z) (hM : 0 ≤ M)
    (hpos : ∀ ℓ, 0 < st.ht w ℓ) (hh : ∀ ℓ, st.ht w ℓ ≤ hbar w) (hb : ∀ ℓ i, |st.v ℓ i| ≤ M)
    (hc : 0 < st.con U t z)
    (hg : gapOK (st.ht w (crossU w st t z)) (st.ht w (crossV w st t z))
      (st.con U (crossU w st t z) (crossV w st t z))) :
    ∀ ℓ i, |(crossCand U w st t z).v ℓ i| ≤ (2 * hbar w + 3) * M := by
  have hc' : 0 < st.con U (crossU w st t z) (crossV w st t z) := by rw [con_crossUV]; exact hc
  exact crossVecs_bound (crossU_ne_crossV w st htz) hM hb (hpos _) (hh _) hc' hg

/-- **Entries along the run**: heights at most `h̄`, entries at most `(2h̄+3)^m` after `m` moves. -/
theorem entry_inv (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {c : Cfg n} {s m k : ℕ}
    (h : RunC U w c s m k) {st : DState n} (hst : c.state = some st) :
    (∀ ℓ, st.ht w ℓ ≤ hbar w) ∧ ∀ ℓ i, |st.v ℓ i| ≤ (2 * hbar w + 3 : ℤ) ^ m := by
  induction h generalizing st with
  | init =>
    cases hst
    exact ⟨fun ℓ => by rw [ht_initState]; exact abs_le_hbar w ℓ,
      fun ℓ i => by rw [pow_zero]; exact entry_init w ℓ i⟩
  | @start c c' s m k hr hs ih =>
    cases hs with
    | startFail => cases hst
    | start st0 x y => cases hst; exact ih rfl
  | @move c c' s m k hr hs ih =>
    have hreach := runC_reach hr
    have hB : (1 : ℤ) ≤ 2 * hbar w + 3 := by omega
    cases hs with
    | moveFail => cases hst
    | moveNext st0 st' t g hm =>
      cases hst
      obtain ⟨hh, hb⟩ := ih rfl
      obtain ⟨hpos, -⟩ := reach_inv hU hw hreach rfl
      refine ⟨fun ℓ => (moveRes_ht_le (Or.inl hm) ℓ).trans (hh ℓ), ?_⟩
      rcases moveRes_cases hm with ⟨-, h1⟩ | ⟨hg, h1⟩
      · cases h1
      rcases h1 with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨hc, ⟨-, h2⟩ | ⟨st'', hcr, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;> cases h2
      · intro ℓ i
        exact (hb ℓ i).trans (pow_le_pow_right₀ hB (Nat.le_succ m))
      · obtain ⟨hgap, rfl, -, -⟩ := crossing_some hcr
        intro ℓ i
        rw [pow_succ, mul_comm]
        exact cand_bound_step (nb_ne hg) (by positivity) hpos hh hb hc hgap ℓ i
    | moveStop st0 st' t g hm =>
      cases hst
      obtain ⟨hh, hb⟩ := ih rfl
      obtain ⟨hpos, -⟩ := reach_inv hU hw hreach rfl
      refine ⟨fun ℓ => (moveRes_ht_le (Or.inr hm) ℓ).trans (hh ℓ), ?_⟩
      rcases moveRes_cases hm with ⟨-, h1⟩ | ⟨hg, h1⟩
      · cases h1
      rcases h1 with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨hc, ⟨-, h2⟩ | ⟨st'', hcr, ⟨-, h2⟩ | ⟨-, h2⟩⟩⟩ <;> cases h2
      · obtain ⟨hgap, rfl, -, -⟩ := crossing_some hcr
        intro ℓ i
        rw [pow_succ, mul_comm]
        exact cand_bound_step (nb_ne hg) (by positivity) hpos hh hb hc hgap ℓ i
  | @other c c' e s m k hr hs he1 he2 ih =>
    cases hs with
    | stop => cases hst
    | startFail => exact absurd rfl he1
    | start => exact absurd rfl he1
    | complete st0 t g => cases hst; exact ih rfl
    | moveFail => exact absurd rfl he2
    | moveNext => exact absurd rfl he2
    | moveStop => exact absurd rfl he2

/-! ### Theorem 5.8 -/

/-- `Ω = (1 + Σ_ℓ bl(w_ℓ)) (n(n-1)/2 + 1)`. -/
def Omega (w : Vec n) : ℕ := (1 + ∑ ℓ, bitLen (w ℓ)) * (n * (n - 1) / 2 + 1)

lemma phi0_le (w : Vec n) : Phi0 w + 1 ≤ Omega w := by
  unfold Phi0 Phi Omega
  rw [bsum_init]
  simp only [List.length_nil, Nat.sub_zero]
  unfold Kn
  set S := ∑ ℓ, bitLen (w ℓ)
  set K := n * (n - 1) / 2
  have : (S - n + 1) * (K + 1) ≤ (1 + S) * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have e : (S - n + 1) * (K + 1) = (S - n) * (K + 1) + K + 1 := by ring
  omega

lemma size_le_of_le_pow {x : ℤ} {B E : ℕ} (hx : |x| ≤ (B : ℤ) ^ E) :
    Nat.size x.natAbs ≤ E * Nat.size B + 1 := by
  rcases Nat.eq_zero_or_pos E with rfl | hE
  · have : x.natAbs ≤ 1 := by
      have : (x.natAbs : ℤ) ≤ 1 := by rw [Int.natCast_natAbs]; simpa using hx
      exact_mod_cast this
    have := Nat.size_le_size this
    rw [Nat.size_one] at this; omega
  · have h1 : x.natAbs ≤ B ^ E := by
      have : (x.natAbs : ℤ) ≤ (B : ℤ) ^ E := by rw [Int.natCast_natAbs]; exact hx
      exact_mod_cast this
    have h2 : B < 2 ^ Nat.size B := Nat.lt_size_self B
    have h3 : B ^ E < (2 ^ Nat.size B) ^ E := Nat.pow_lt_pow_left h2 (by omega)
    rw [← pow_mul] at h3
    have := Nat.size_le.2 (lt_of_le_of_lt h1 h3)
    rw [mul_comm] at this; omega

lemma size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- **Theorem 5.8** (`thm:fuel`, running time). On every input (`U` upper unitriangular, `w` an integer row
without zero entry, `ū` bounding the entries of `U` (the paper takes `ū ≥ 1`; not needed), `h̄ = max |w_ℓ|`),
Algorithm 5.2 stops (outputs
some `W` or fails), after at most `Ω = (1 + Σ_ℓ bl(w_ℓ))(n(n-1)/2 + 1)` sweeps, each with at most `n - 1`
moves (`RunC` counts started sweeps `s`, moves `m` and moves `k` of the current sweep, along every run).
Heights are positive integers at most `h̄`. Every entry of every vector the algorithm computes (the states
of the run, and the vectors formed by a crossing that passes (5.1)) is at most `(2h̄+3)^((n-1)Ω)` in
absolute value, and every contact at most `2ūn²(2h̄+3)^(2(n-1)Ω)`. In particular all these integers have
bit length polynomial in `n`, `log h̄`, `log ū` (the last three clauses). -/
theorem thm_5_8 (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) (ub : ℕ) (hUb : ∀ i j, |U i j| ≤ ub) :
    ((∃ W, Outputs U w W) ∨ Fails U w) ∧
    (∀ c s m k, RunC U w c s m k → s ≤ Omega w ∧ k ≤ n - 1 ∧ m ≤ (n - 1) * Omega w) ∧
    (∀ c, Reach U w c → ∀ st, c.state = some st →
      (∀ ℓ, 0 < st.ht w ℓ ∧ st.ht w ℓ ≤ hbar w) ∧
      (∀ ℓ i, |st.v ℓ i| ≤ (2 * hbar w + 3 : ℤ) ^ ((n - 1) * Omega w)) ∧
      (∀ ℓ ℓ', |st.con U ℓ ℓ'| ≤ 2 * ub * n ^ 2 * (2 * hbar w + 3 : ℤ) ^ (2 * ((n - 1) * Omega w)))) ∧
    (∀ st t g, Reach U w (.sweep st t g) → st.pos t ≠ g →
      0 < st.con U t (st.slot (nbSlot (st.pos t) g)) →
      gapOK (st.ht w (crossU w st t (st.slot (nbSlot (st.pos t) g))))
        (st.ht w (crossV w st t (st.slot (nbSlot (st.pos t) g))))
        (st.con U (crossU w st t (st.slot (nbSlot (st.pos t) g)))
          (crossV w st t (st.slot (nbSlot (st.pos t) g)))) →
      ∀ ℓ i, |(crossCand U w st t (st.slot (nbSlot (st.pos t) g))).v ℓ i| ≤
        (2 * hbar w + 3 : ℤ) ^ ((n - 1) * Omega w)) ∧
    Omega w ≤ (1 + n * Nat.size (hbar w)) * (n * n + 1) ∧
    (∀ c, Reach U w c → ∀ st, c.state = some st → ∀ ℓ i,
      Nat.size (st.v ℓ i).natAbs ≤ (n - 1) * Omega w * Nat.size (2 * hbar w + 3) + 1) ∧
    (∀ c, Reach U w c → ∀ st, c.state = some st → ∀ ℓ ℓ',
      Nat.size (st.con U ℓ ℓ').natAbs ≤
        Nat.size (2 * ub * n ^ 2) + (2 * ((n - 1) * Omega w) * Nat.size (2 * hbar w + 3) + 1)) := by
  have hΩ := phi0_le w
  have hB : (1 : ℤ) ≤ 2 * hbar w + 3 := by omega
  -- entries of reached states
  have hent : ∀ c, Reach U w c → ∀ st, c.state = some st →
      (∀ ℓ, st.ht w ℓ ≤ hbar w) ∧ ∀ ℓ i, |st.v ℓ i| ≤ (2 * hbar w + 3 : ℤ) ^ ((n - 1) * Omega w) := by
    intro c hc st hst
    obtain ⟨s, m, k, hr⟩ := reach_runC hc
    obtain ⟨hh, hb⟩ := entry_inv hU hw hr hst
    obtain ⟨hs, -, hm⟩ := runC_bounds hU hw hr
    refine ⟨hh, fun ℓ i => (hb ℓ i).trans (pow_le_pow_right₀ hB ?_)⟩
    calc m ≤ (n - 1) * s := hm
      _ ≤ (n - 1) * Omega w := Nat.mul_le_mul_left _ (by omega)
  have hcon : ∀ c, Reach U w c → ∀ st, c.state = some st → ∀ ℓ ℓ',
      |st.con U ℓ ℓ'| ≤ 2 * ub * n ^ 2 * (2 * hbar w + 3 : ℤ) ^ (2 * ((n - 1) * Omega w)) := by
    intro c hc st hst ℓ ℓ'
    have hb := (hent c hc st hst).2
    have := pair_bound (U := U) (M := (2 * hbar w + 3 : ℤ) ^ ((n - 1) * Omega w)) (by positivity) hUb
      (hb ℓ) (hb ℓ')
    rwa [← pow_mul, mul_comm _ 2] at this
  refine ⟨terminates hU hw, fun c s m k hr => ?_, fun c hc st hst => ?_, fun st t g hc hg hpos' hgap => ?_,
    ?_, fun c hc st hst ℓ i => ?_, fun c hc st hst ℓ ℓ' => ?_⟩
  · obtain ⟨hs, hk, hm⟩ := runC_bounds hU hw hr
    refine ⟨by omega, hk, hm.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · obtain ⟨hpos, -⟩ := reach_inv hU hw hc hst
    exact ⟨fun ℓ => ⟨hpos ℓ, (hent c hc st hst).1 ℓ⟩, (hent c hc st hst).2, hcon c hc st hst⟩
  · obtain ⟨s, m, k, hr⟩ := reach_runC hc
    obtain ⟨hh, hb⟩ := entry_inv hU hw hr rfl
    obtain ⟨hposs, -⟩ := reach_inv hU hw hc rfl
    -- the move is counted: `m + 1 ≤ (n - 1) s`
    have hstep : ∃ c', Step U w (.sweep st t g) .move c' := by
      rcases hm : moveRes U w t g st with _ | _ | st'' | st''
      · exact absurd (moveRes_arrive_iff.1 hm) hg
      · exact ⟨_, Step.moveFail _ _ _ hm⟩
      · exact ⟨_, Step.moveNext _ _ _ _ hm⟩
      · exact ⟨_, Step.moveStop _ _ _ _ hm⟩
    obtain ⟨c', hs'⟩ := hstep
    obtain ⟨hs1, -, hm1⟩ := runC_bounds hU hw (hr.move hs')
    have hm' : m + 1 ≤ (n - 1) * Omega w := hm1.trans (Nat.mul_le_mul_left _ (by omega))
    intro ℓ i
    have := cand_bound_step (nb_ne hg) (by positivity) hposs hh hb hpos' hgap ℓ i
    rw [← pow_succ'] at this
    exact this.trans (pow_le_pow_right₀ hB hm')
  · unfold Omega
    have h1 : ∑ ℓ, bitLen (w ℓ) ≤ n * Nat.size (hbar w) := by
      have : ∀ ℓ, bitLen (w ℓ) ≤ Nat.size (hbar w) := fun ℓ => by
        unfold bitLen
        apply Nat.size_le_size
        have := abs_le_hbar w ℓ
        rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      calc ∑ ℓ, bitLen (w ℓ) ≤ ∑ _ℓ : Fin n, Nat.size (hbar w) := Finset.sum_le_sum fun ℓ _ => this ℓ
        _ = n * Nat.size (hbar w) := by simp
    have h2 : n * (n - 1) / 2 ≤ n * n := (Nat.div_le_self _ _).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact Nat.mul_le_mul (by omega) (by omega)
  · have := (hent c hc st hst).2 ℓ i
    exact size_le_of_le_pow (B := 2 * hbar w + 3) (by exact_mod_cast this)
  · have h1 := hcon c hc st hst ℓ ℓ'
    set E := 2 * ((n - 1) * Omega w)
    have h2 : (st.con U ℓ ℓ').natAbs ≤ (2 * ub * n ^ 2) * (2 * hbar w + 3) ^ E := by
      have : ((st.con U ℓ ℓ').natAbs : ℤ) ≤ ((2 * ub * n ^ 2 * (2 * hbar w + 3) ^ E : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; push_cast; exact h1
      exact_mod_cast this
    have h3 := Nat.size_le_size h2
    have h4 := size_mul_le (2 * ub * n ^ 2) ((2 * hbar w + 3) ^ E)
    have h5 := size_le_of_le_pow (x := (((2 * hbar w + 3) ^ E : ℕ) : ℤ)) (B := 2 * hbar w + 3) (E := E)
      (by push_cast; rw [abs_of_nonneg (by positivity)])
    simp only [Int.natAbs_natCast] at h5
    omega

end QuiverMutation.Paper
