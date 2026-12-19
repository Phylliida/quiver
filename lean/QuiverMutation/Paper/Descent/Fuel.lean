import QuiverMutation.Paper.Descent.NoRepeat
import QuiverMutation.DyadicDescent.Fuel

/-!
# Paper §5.2: Theorem 5.8 (running time on every input) — preparations

* `moveRes_cases`: the shape of one move;
* heights never increase along moves; a marked sweep lowers `bsum = Σ_ℓ bl(h_ℓ)`, and a sweep path along which
  `bsum` stays is unmarked (`nlpath_of_bsum`);
* `prioN`: priority as a natural number (`LowerPrio ↔ prioN <`), `exists_chosen` (step 2 always chooses a pair
  when some label has a partner);
* the potential `Phi st blk = (bsum - n)(K + 1) + (K - |blk|)`, `K = n(n-1)/2`, where `blk` lists the pairs
  completed unmarked since the last marked sweep (ghost data, not part of the algorithm).
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen bitLen_mono bitLen_pos)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### The shape of one move -/

lemma moveRes_cases {t g : Fin n} {st : DState n} {r : MRes n} (h : moveRes U w t g st = r) :
    (st.pos t = g ∧ r = .arrive) ∨
    (st.pos t ≠ g ∧
      ((st.con U t (st.slot (nbSlot (st.pos t) g)) < 0 ∧ r = .fail) ∨
       (st.con U t (st.slot (nbSlot (st.pos t) g)) = 0 ∧
          r = .next (st.swapSlots t (st.slot (nbSlot (st.pos t) g)))) ∨
       (0 < st.con U t (st.slot (nbSlot (st.pos t) g)) ∧
        ((crossing U w st t (st.slot (nbSlot (st.pos t) g)) = none ∧ r = .fail) ∨
         ∃ st'', crossing U w st t (st.slot (nbSlot (st.pos t) g)) = some st'' ∧ r = .next st'')))) := by
  subst h
  unfold moveRes
  by_cases hg : st.pos t = g
  · left; exact ⟨hg, by rw [if_pos hg]⟩
  right
  refine ⟨hg, ?_⟩
  rw [if_neg hg]
  simp only
  by_cases hneg : st.con U t (st.slot (nbSlot (st.pos t) g)) < 0
  · left; exact ⟨hneg, by rw [if_pos hneg]⟩
  rw [if_neg hneg]
  by_cases h0 : st.con U t (st.slot (nbSlot (st.pos t) g)) = 0
  · right; left; exact ⟨h0, by rw [if_pos h0]⟩
  rw [if_neg h0]
  right; right
  refine ⟨by omega, ?_⟩
  rcases hcr : crossing U w st t (st.slot (nbSlot (st.pos t) g)) with _ | st''
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨st'', rfl, rfl⟩

lemma nb_ne {t g : Fin n} {st : DState n} (hg : st.pos t ≠ g) : t ≠ st.slot (nbSlot (st.pos t) g) := by
  intro e
  have := nbSlot_ne hg
  apply this
  conv_rhs => rw [e]
  simp

/-- Heights never increase along moves. -/
lemma moveRes_ht_le {t g : Fin n} {st st' : DState n} (h : moveRes U w t g st = .next st') :
    ∀ ℓ, st'.ht w ℓ ≤ st.ht w ℓ := by
  rcases moveRes_cases h with ⟨-, h1⟩ | ⟨hg, h1⟩
  · cases h1
  rcases h1 with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨hc, ⟨-, h2⟩ | ⟨st'', hcr, h2⟩⟩ <;> cases h2
  · exact fun _ => le_refl _
  · exact (lemma_5_5 (nb_ne hg) hc hcr).2.2.2.1

/-! ### The bit-length sum -/

/-- `Σ_ℓ bl(h_ℓ)`. -/
def bsum (w : Vec n) (st : DState n) : ℕ := ∑ ℓ, bitLen (st.ht w ℓ)

lemma bsum_ge (st : DState n) (hpos : ∀ ℓ, 0 < st.ht w ℓ) : n ≤ bsum w st := by
  have : ∑ _ℓ : Fin n, 1 ≤ bsum w st := Finset.sum_le_sum fun ℓ _ => bitLen_pos (hpos ℓ)
  simpa using this

lemma bsum_init (w : Vec n) : bsum w (initState w) = ∑ ℓ, bitLen (w ℓ) := by
  unfold bsum
  congr 1; ext ℓ
  rw [ht_initState]; unfold bitLen; rw [Int.natAbs_abs]

lemma bitLen_le_of {st st' : DState n} (hpos : ∀ ℓ, 0 < st'.ht w ℓ)
    (hle : ∀ ℓ, st'.ht w ℓ ≤ st.ht w ℓ) (ℓ : Fin n) : bitLen (st'.ht w ℓ) ≤ bitLen (st.ht w ℓ) :=
  bitLen_mono (le_of_lt (hpos ℓ)) (hle ℓ)

lemma bsum_le_of {st st' : DState n} (hpos : ∀ ℓ, 0 < st'.ht w ℓ)
    (hle : ∀ ℓ, st'.ht w ℓ ≤ st.ht w ℓ) : bsum w st' ≤ bsum w st :=
  Finset.sum_le_sum fun ℓ _ => bitLen_le_of hpos hle ℓ

lemma bsum_lt_of {st st' : DState n} (hpos : ∀ ℓ, 0 < st'.ht w ℓ)
    (hle : ∀ ℓ, st'.ht w ℓ ≤ st.ht w ℓ) (hl : BitLoss w st st') : bsum w st' < bsum w st := by
  obtain ⟨ℓ, hℓ⟩ := hl
  exact Finset.sum_lt_sum (fun i _ => bitLen_le_of hpos hle i) ⟨ℓ, Finset.mem_univ _, hℓ⟩

/-- Along the moves of a sweep heights stay positive and never increase. -/
lemma sweepPath_ht {t g : Fin n} {st0 st : DState n} {j : ℕ} (hp : SweepPath U w t g st0 j st)
    (hpos : ∀ ℓ, 0 < st0.ht w ℓ) : (∀ ℓ, 0 < st.ht w ℓ) ∧ ∀ ℓ, st.ht w ℓ ≤ st0.ht w ℓ := by
  induction hp with
  | refl => exact ⟨hpos, fun _ => le_refl _⟩
  | step _ hm ih =>
    exact ⟨moveRes_pos ih.1 hm, fun ℓ => (moveRes_ht_le hm ℓ).trans (ih.2 ℓ)⟩

/-- A sweep path along which `bsum` does not decrease is unmarked: no move of it decreases a bit length. -/
lemma nlpath_of_bsum {t g : Fin n} {st0 st : DState n} {j : ℕ} (hp : SweepPath U w t g st0 j st)
    (hpos : ∀ ℓ, 0 < st0.ht w ℓ) (hb : bsum w st0 ≤ bsum w st) : NLPath U w t g st0 j st := by
  induction hp with
  | refl => exact .refl
  | @step j st st' hp hm ih =>
    obtain ⟨hp1, hp2⟩ := sweepPath_ht hp hpos
    have hpos' := moveRes_pos hp1 hm
    have h1 := bsum_le_of hpos' (moveRes_ht_le hm)
    have h2 := bsum_le_of hp1 hp2
    have hno : ¬ BitLoss w st st' := fun hl => by
      have := bsum_lt_of hpos' (moveRes_ht_le hm) hl; omega
    exact (ih (by omega)).step hm hno

/-! ### Priorities as numbers; existence of the chosen pair -/

/-- The priority `(bl(h_ℓ), ℓ)` encoded as `bl(h_ℓ) n + ℓ`. -/
def prioN (w : Vec n) (st : DState n) (ℓ : Fin n) : ℕ := bitLen (st.ht w ℓ) * n + ℓ.val

lemma lowerPrio_iff_prioN {st : DState n} {a b : Fin n} :
    LowerPrio w st a b ↔ prioN w st a < prioN w st b := by
  unfold LowerPrio prioN
  have ha := a.isLt
  have hb := b.isLt
  set A := bitLen (st.ht w a)
  set B := bitLen (st.ht w b)
  constructor
  · rintro (h | ⟨h, h'⟩)
    · have : (A + 1) * n ≤ B * n := Nat.mul_le_mul_right n h
      have e : (A + 1) * n = A * n + n := by ring
      have : (a : ℕ) < n := ha
      omega
    · rw [h]; exact Nat.add_lt_add_left h' _
  · intro h
    rcases lt_trichotomy A B with h1 | h1 | h1
    · exact Or.inl h1
    · right; rw [h1] at h; exact ⟨h1, by omega⟩
    · exfalso
      have : (B + 1) * n ≤ A * n := Nat.mul_le_mul_right n h1
      have e : (B + 1) * n = B * n + n := by ring
      omega

lemma prioN_injective (st : DState n) : Function.Injective (prioN w st) := by
  intro a b h
  unfold prioN at h
  have h1 : (bitLen (st.ht w a) * n + a.val) % n = (bitLen (st.ht w b) * n + b.val) % n := by rw [h]
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2, Nat.mul_comm, Nat.mul_add_mod,
    Nat.mod_eq_of_lt b.2] at h1
  exact Fin.ext h1

/-- Step 2 always chooses a pair when some label has a partner. -/
theorem exists_chosen {st : DState n} (h : ∃ y, HasPartner U w st y) : ∃ x y, Chosen U w st x y := by
  classical
  set S := (Finset.univ : Finset (Fin n)).filter fun y => HasPartner U w st y
  have hS : S.Nonempty := by obtain ⟨y, hy⟩ := h; exact ⟨y, by simp [S, hy]⟩
  obtain ⟨y, hyS, hymin⟩ := Finset.exists_min_image S (prioN w st) hS
  have hyP : HasPartner U w st y := by simpa [S] using hyS
  set T := (Finset.univ : Finset (Fin n)).filter fun x => IsPartner U w st x y
  have hT : T.Nonempty := by obtain ⟨x, hx⟩ := hyP; exact ⟨x, by simp [T, hx]⟩
  obtain ⟨x0, hx0T, hx0min⟩ := Finset.exists_min_image T (fun x => st.dist x y) hT
  set T' := T.filter fun x => st.dist x y = st.dist x0 y
  have hT' : T'.Nonempty := ⟨x0, by simp [T', hx0T]⟩
  obtain ⟨x, hxT', hxmin⟩ := Finset.exists_min_image T' (prioN w st) hT'
  have hxT : x ∈ T := (Finset.mem_filter.1 hxT').1
  have hxd : st.dist x y = st.dist x0 y := (Finset.mem_filter.1 hxT').2
  refine ⟨x, y, by simpa [T] using hxT, fun y' hy' => ?_, fun x' hx' => ?_⟩
  · have := hymin y' (by simp [S, hy'])
    rcases lt_or_eq_of_le this with h1 | h1
    · exact Or.inr (lowerPrio_iff_prioN.2 h1)
    · exact Or.inl (prioN_injective st h1).symm
  · have hx'T : x' ∈ T := by simp [T, hx']
    have hd := hx0min x' hx'T
    rcases lt_or_eq_of_le hd with h1 | h1
    · right; left; omega
    · have := hxmin x' (by simp [T', hx'T, h1])
      rcases lt_or_eq_of_le this with h2 | h2
      · right; right; exact ⟨by omega, lowerPrio_iff_prioN.2 h2⟩
      · left; exact (prioN_injective st h2).symm

/-! ### Completed-sweep blocks -/

lemma compRun_append {st st1 st2 : DState n} {blk : List (Fin n × Fin n)} {p : Fin n × Fin n}
    (h : CompRun U w st blk st1) (hs : CompSweep U w st1 p st2) : CompRun U w st (blk ++ [p]) st2 := by
  induction h with
  | nil st => exact CompRun.cons hs (CompRun.nil _)
  | cons h1 _ ih => exact CompRun.cons h1 (ih hs)

/-- Along a block of completed sweeps from a reached state: the end is reached, priorities do not change, the
pairs are of increasing priority (at the end), and `bsum` is unchanged. -/
lemma compRun_facts (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {st st' : DState n}
    {blk : List (Fin n × Fin n)} (h : CompRun U w st blk st') (hr : Reach U w (.choose st)) :
    Reach U w (.choose st') ∧ (∀ a b, LowerPrio w st' a b ↔ LowerPrio w st a b) ∧
      (∀ p ∈ blk, LowerPrio w st' p.1 p.2) ∧ bsum w st' = bsum w st := by
  induction h with
  | nil st => exact ⟨hr, fun _ _ => Iff.rfl, by simp, rfl⟩
  | @cons st st1 st2 p ps hs _ ih =>
    obtain ⟨hpos, hnorm⟩ := reach_inv hU hw hr rfl
    have hF := compFacts_of hpos hnorm (show CompSweep U w st (p.1, p.2) st1 from hs)
    obtain ⟨hr2, hpr, hps, hb⟩ := ih (compSweep_reach hs hr)
    obtain ⟨hch, hne, j, hp, harr⟩ := hs
    have hbl := (sweep_complete hch hne hpos hp harr).2.2.2.2.2.2.2.2.2.2
    refine ⟨hr2, fun a b => (hpr a b).trans (hF.prio a b), fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact (hpr _ _).2 ((hF.prio _ _).2 hch.x_lt)
      · exact hps q hq
    · rw [hb]; unfold bsum; congr 1; ext ℓ; exact hbl ℓ

/-- `K = n(n-1)/2`. -/
def Kn (n : ℕ) : ℕ := n * (n - 1) / 2

/-- A block of completed sweeps has at most `K` pairs (Lemma 5.7). -/
lemma compRun_length (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {st st' : DState n}
    {blk : List (Fin n × Fin n)} (h : CompRun U w st blk st') (hr : Reach U w (.choose st)) :
    blk.length ≤ Kn n := by
  have hnd := lemma_5_7 hU hw hr h
  obtain ⟨-, -, hps, -⟩ := compRun_facts hU hw h hr
  exact QuiverMutation.DyadicDescent.length_le_of_prio (prioN w st') (prioN_injective st') blk hnd
    fun p hp => lowerPrio_iff_prioN.1 (hps p hp)

/-! ### The potential -/

/-- `Φ = (bsum - n)(K + 1) + (K - |blk|)`; here `bsum - n = Σ_ℓ (bl(h_ℓ) - 1)`. -/
def Phi (w : Vec n) (st : DState n) (blk : List (Fin n × Fin n)) : ℕ :=
  (bsum w st - n) * (Kn n + 1) + (Kn n - blk.length)

lemma phi_complete {st0 st1 : DState n} {blk : List (Fin n × Fin n)} {p : Fin n × Fin n}
    (hb : bsum w st1 = bsum w st0) (hlen : (blk ++ [p]).length ≤ Kn n) :
    Phi w st1 (blk ++ [p]) + 1 = Phi w st0 blk := by
  unfold Phi; rw [hb]; simp only [List.length_append, List.length_singleton] at hlen ⊢; omega

lemma phi_interrupt {st0 st1 : DState n} {blk : List (Fin n × Fin n)}
    (hb : bsum w st1 < bsum w st0) (hn : n ≤ bsum w st1) :
    Phi w st1 [] + 1 ≤ Phi w st0 blk := by
  unfold Phi
  simp only [List.length_nil, Nat.sub_zero]
  have h1 : bsum w st1 - n + 1 ≤ bsum w st0 - n := by omega
  have h2 : (bsum w st1 - n + 1) * (Kn n + 1) ≤ (bsum w st0 - n) * (Kn n + 1) :=
    Nat.mul_le_mul_right _ h1
  have e : (bsum w st1 - n + 1) * (Kn n + 1) = (bsum w st1 - n) * (Kn n + 1) + Kn n + 1 := by ring
  omega

/-! ### Lengths of sweeps -/

lemma pinv_len_le {st0 st : DState n} {t goal : Fin n} {j : ℕ} (hI : PInv st0 t goal j st) :
    j ≤ n - 1 := by
  have h1 := hI.len
  have h2 := posZ_lt st0 t
  have h3 := posZ_nonneg st0 t
  have h4 : ((goal : Fin n) : ℕ) < n := goal.isLt
  have : (j : ℤ) ≤ n - 1 := by
    unfold dirZ at h1; split_ifs at h1 <;> push_cast at h1 ⊢ <;> omega
  omega

lemma pinv_next_le {st0 st : DState n} {t goal : Fin n} {j : ℕ} (hI : PInv st0 t goal j st)
    (hne : st.pos t ≠ goal) : j + 1 ≤ n - 1 := by
  have hlen1 : (j + 1 : ℤ) ≤ dirZ st0 t goal * ((goal : ℕ) - posZ st0 t) := by
    have hlen := hI.len
    have hpost := hI.post
    have hne' : posZ st t ≠ (goal : ℕ) := by
      intro e; apply hne; apply Fin.ext; unfold posZ at e; exact_mod_cast e
    have := posZ_lt st t
    have := posZ_nonneg st t
    unfold dirZ at hlen hpost ⊢
    split_ifs at hlen hpost ⊢ with h
    · simp only [one_mul] at hlen hpost ⊢; omega
    · simp only [neg_one_mul, neg_mul] at hlen hpost ⊢; omega
  have h2 := posZ_lt st0 t
  have h3 := posZ_nonneg st0 t
  have h4 : ((goal : Fin n) : ℕ) < n := goal.isLt
  have : (j : ℤ) + 1 ≤ n - 1 := by
    unfold dirZ at hlen1; split_ifs at hlen1 <;> push_cast at hlen1 ⊢ <;> omega
  omega

/-! ### The counting invariant along the run -/

/-- `Φ₀ = Φ(initial state, [])`. -/
def Phi0 (w : Vec n) : ℕ := Phi w (initState w) []

/-- The counting invariant (ghost data: the block of completed unmarked sweeps since the last marked one). -/
def GoodC (U : Mat n) (w : Vec n) : Cfg n → ℕ → ℕ → ℕ → Prop
  | .choose st, s, m, k => Reach U w (.choose st) ∧ k ≤ n - 1 ∧ m ≤ (n - 1) * s ∧
      ∃ stb blk, Reach U w (.choose stb) ∧ CompRun U w stb blk st ∧ s + Phi w st blk ≤ Phi0 w
  | .sweep st t g, s, m, k => ∃ st0 x y stb blk, Reach U w (.choose st0) ∧ Reach U w (.choose stb) ∧
      CompRun U w stb blk st0 ∧ 1 ≤ s ∧ (s - 1) + Phi w st0 blk ≤ Phi0 w ∧ Chosen U w st0 x y ∧
      st0.ht w x ≠ st0.ht w y ∧ t = trav w st0 x y ∧ g = st0.pos (goalL w st0 x y) ∧
      SweepPath U w t g st0 k st ∧ m ≤ (n - 1) * (s - 1) + k
  | .done _, s, m, k => s ≤ Phi0 w + 1 ∧ m ≤ (n - 1) * s ∧ k ≤ n - 1
  | .fail, s, m, k => s ≤ Phi0 w + 1 ∧ m ≤ (n - 1) * s ∧ k ≤ n - 1

lemma runC_reach {c : Cfg n} {s m k : ℕ} (h : RunC U w c s m k) : Reach U w c := by
  induction h with
  | init => exact Relation.ReflTransGen.refl
  | start _ hs ih => exact ih.tail ⟨_, hs⟩
  | move _ hs ih => exact ih.tail ⟨_, hs⟩
  | other _ hs _ _ ih => exact ih.tail ⟨_, hs⟩

theorem goodC_run (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {c : Cfg n} {s m k : ℕ}
    (h : RunC U w c s m k) : GoodC U w c s m k := by
  induction h with
  | init =>
    exact ⟨Relation.ReflTransGen.refl, by omega, by simp, initState w, [],
      Relation.ReflTransGen.refl, CompRun.nil _, by simp [Phi0]⟩
  | @start c c' s m k hr hs ih =>
    cases hs with
    | startFail st x y hch heq =>
      obtain ⟨-, -, hm, stb, blk, -, -, hphi⟩ := ih
      refine ⟨by omega, ?_, by omega⟩
      calc m ≤ (n - 1) * s := hm
        _ ≤ (n - 1) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    | start st x y hch hne =>
      obtain ⟨hrst, -, hm, stb, blk, hrb, hcr, hphi⟩ := ih
      exact ⟨st, x, y, stb, blk, hrst, hrb, hcr, by omega, by simpa using hphi, hch, hne, rfl, rfl,
        SweepPath.refl, by simpa using hm⟩
  | @move c c' s m k hr hs ih =>
    have hreach := runC_reach hr
    cases hs with
    | moveFail st t g hm =>
      obtain ⟨st0, x, y, stb, blk, hr0, -, -, hs1, hphi, hch, hne, rfl, rfl, hp, hmk⟩ := ih
      have hng : st.pos (trav w st0 x y) ≠ st0.pos (goalL w st0 x y) := by
        intro e; rw [moveRes_arrive_iff.2 e] at hm; cases hm
      have hk := pinv_next_le (pinv_path hp) hng
      refine ⟨by omega, ?_, by omega⟩
      have : (n - 1) * (s - 1) + (n - 1) = (n - 1) * s := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
    | moveNext st st' t g hm =>
      obtain ⟨st0, x, y, stb, blk, hr0, hrb, hcr, hs1, hphi, hch, hne, rfl, rfl, hp, hmk⟩ := ih
      exact ⟨st0, x, y, stb, blk, hr0, hrb, hcr, hs1, hphi, hch, hne, rfl, rfl, hp.step hm, by omega⟩
  | @other c c' e s m k hr hs he1 he2 ih =>
    have hreach := runC_reach hr
    cases hs with
    | stop st hn =>
      obtain ⟨-, hk, hm, _, _, -, -, hphi⟩ := ih
      exact ⟨by omega, hm, hk⟩
    | startFail => exact absurd rfl he1
    | start => exact absurd rfl he1
    | complete st t g harr =>
      obtain ⟨st0, x, y, stb, blk, hr0, hrb, hcr, hs1, hphi, hch, hne, rfl, rfl, hp, hmk⟩ := ih
      obtain ⟨hpos, -⟩ := reach_inv hU hw hr0 rfl
      have hk := pinv_len_le (pinv_path hp)
      have : (n - 1) * (s - 1) + (n - 1) = (n - 1) * s := by
        rw [← Nat.mul_succ]; congr 1; omega
      have hmk' : m ≤ (n - 1) * s := by
        have : (n - 1) * (s - 1) + k ≤ (n - 1) * s := by omega
        omega
      have hreach' : Reach U w (.choose st) := hreach.tail ⟨_, Step.complete _ _ _ harr⟩
      obtain ⟨hp1, hp2⟩ := sweepPath_ht hp hpos
      have hble := bsum_le_of hp1 hp2
      by_cases hb : bsum w st0 ≤ bsum w st
      · -- an unmarked sweep: one more pair in the block
        have hcs : CompSweep U w st0 (x, y) st := ⟨hch, hne, k, nlpath_of_bsum hp hpos hb, harr⟩
        have hcr' := compRun_append hcr hcs
        have hlen := compRun_length hU hw hcr' hrb
        have hphi' := phi_complete (p := (x, y)) (show bsum w st = bsum w st0 by omega) hlen
        exact ⟨hreach', hk, hmk', stb, blk ++ [(x, y)], hrb, hcr', by omega⟩
      · -- a marked sweep: `bsum` decreases, a new block starts
        have hphi' := phi_interrupt (blk := blk) (show bsum w st < bsum w st0 by omega) (bsum_ge st hp1)
        exact ⟨hreach', hk, hmk', st, [], hreach', CompRun.nil _, by omega⟩
    | moveFail => exact absurd rfl he2
    | moveNext => exact absurd rfl he2

/-- Counters along every run: `s ≤ Φ₀ + 1` sweeps, `k ≤ n - 1` moves in the current sweep, `m ≤ (n-1)s`
moves in total. -/
theorem runC_bounds (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {c : Cfg n} {s m k : ℕ}
    (h : RunC U w c s m k) : s ≤ Phi0 w + 1 ∧ k ≤ n - 1 ∧ m ≤ (n - 1) * s := by
  have hg := goodC_run hU hw h
  cases c with
  | choose st =>
    obtain ⟨-, hk, hm, _, _, -, -, hphi⟩ := hg
    exact ⟨by omega, hk, hm⟩
  | sweep st t g =>
    obtain ⟨st0, x, y, stb, blk, hr0, -, -, hs1, hphi, hch, hne, rfl, rfl, hp, hmk⟩ := hg
    have hk := pinv_len_le (pinv_path hp)
    have : (n - 1) * (s - 1) + (n - 1) = (n - 1) * s := by
      rw [← Nat.mul_succ]; congr 1; omega
    exact ⟨by omega, hk, by omega⟩
  | done W => exact ⟨hg.1, hg.2.2, hg.2.1⟩
  | fail => exact ⟨hg.1, hg.2.2, hg.2.1⟩

end QuiverMutation.Paper
