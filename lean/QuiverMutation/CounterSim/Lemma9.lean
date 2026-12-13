import QuiverMutation.CounterSim.Upper
import QuiverMutation.CounterSim.Persist
import QuiverMutation.CounterSim.Syllable

/-!
# Lemma 9 and the single-copy walk theorem (P6 proof, §5.1)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §5.1 (Lemma 9) and the paragraph after it.

* Forward syllable lists (`FOK`, `fwdS`), obtained from `reduceW` by reversal.
* `bad_syllable`: the first syllable that is not a legal complete gate yields the persistent
  condition on the control row (readout subset / proper gate subset) or the phase row (illegal
  complete gate), with an overall sign.
* `lemma9`: if the control and phase averages return to the hub, every syllable is a legal complete
  gate.
* `walk_of_states` (**single-copy walk theorem**): a site word carrying the unscaled single-copy
  state `(xrow ∅, yrow (enc c) 0)` to `(xrow ∅, yrow (enc c') 0)` has length `≥ 92 n` for an undirected
  lifted walk of `n` steps from `c` to `c'`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

/-! ### Forward syllable lists -/

section Fwd
variable {S O κ : Type*} [DecidableEq S] [DecidableEq O] [DecidableEq κ]

/-- Forward well-formedness, given the block of the previous syllable. -/
def FOK (blk : S → κ) : Option κ → List (κ × Finset S) → Prop
  | _, [] => True
  | p, (k, U) :: F => p ≠ some k ∧ U.Nonempty ∧ (∀ a ∈ U, blk a = k) ∧ FOK blk (some k) F

/-- Block of the last syllable (or `p` for the empty list). -/
def lastBlk : Option κ → List (κ × Finset S) → Option κ
  | p, [] => p
  | _, (k, _) :: F => lastBlk (some k) F

lemma lastBlk_append_single (p : Option κ) (F : List (κ × Finset S)) (q : κ × Finset S) :
    lastBlk p (F ++ [q]) = some q.1 := by
  induction F generalizing p with
  | nil => rfl
  | cons a F ih => obtain ⟨k, U⟩ := a; exact ih _

lemma FOK_append_single (blk : S → κ) :
    ∀ (p : Option κ) (F : List (κ × Finset S)) (k : κ) (U : Finset S),
      FOK blk p F → lastBlk p F ≠ some k → U.Nonempty → (∀ a ∈ U, blk a = k) →
      FOK blk p (F ++ [(k, U)])
  | _, [], _, _, _, hl, hU, hUk => ⟨hl, hU, hUk, trivial⟩
  | _, (k', _) :: F, k, U, ⟨h1, h2, h3, h4⟩, hl, hU, hUk =>
    ⟨h1, h2, h3, FOK_append_single blk (some k') F k U h4 hl hU hUk⟩

lemma FOK_reverse (blk : S → κ) : ∀ R : List (κ × Finset S), RevOK blk R →
    FOK blk none R.reverse ∧ lastBlk none R.reverse = R.head?.map Prod.fst
  | [], _ => ⟨trivial, rfl⟩
  | (k, U) :: R, ⟨hU, hUk, hR, hd⟩ => by
    obtain ⟨h1, h2⟩ := FOK_reverse blk R hR
    rw [List.reverse_cons]
    refine ⟨FOK_append_single blk none _ k U h1 ?_ hU hUk, lastBlk_append_single _ _ _⟩
    rw [h2]
    cases R with
    | nil => simp
    | cons q R =>
      obtain ⟨k', U'⟩ := q
      simp only [List.head?_cons, Option.map_some]
      exact fun h => hd (Option.some.inj h).symm

lemma sylOK_of_FOK (blk : S → κ) :
    ∀ (k : κ) (F : List (κ × Finset S)), FOK blk (some k) F → SylOK blk k F
  | _, [], _ => trivial
  | k, (k', _) :: F, ⟨h1, h2, h3, h4⟩ =>
    ⟨fun h => h1 (by rw [h]), h2, h3, sylOK_of_FOK blk k' F h4⟩

/-- Firing a forward syllable list on states. -/
def fwdS (E : Matrix S S ℤ) (F : List (κ × Finset S)) (st : SSt S O) : SSt S O :=
  F.foldl (fun st p => fireS E p.2 st) st

lemma actRev_eq_fwdS (E : Matrix S S ℤ) :
    ∀ (R : List (κ × Finset S)) (st : SSt S O), actRev E R st = fwdS E R.reverse st
  | [], _ => rfl
  | (k, U) :: R, st => by
    show fireS E U (actRev E R st) = _
    rw [actRev_eq_fwdS E R st, List.reverse_cons, fwdS, fwdS, List.foldl_append]; rfl

lemma fwdS_X [Fintype S] (E : Matrix S S ℤ) (o : O) :
    ∀ (F : List (κ × Finset S)) (st : SSt S O),
      (fwdS E F st).2.1 o = fireAs (fun a b => |E a b|) F (st.2.1 o)
  | [], _ => rfl
  | (k, U) :: F, st => by
    have : fwdS E ((k, U) :: F) st = fwdS E F (fireS E U st) := rfl
    rw [this, fwdS_X E o F]; rfl

lemma sizeR_eq : ∀ R : List (κ × Finset S), sizeR R = (R.map fun p => p.2.card).sum
  | [] => rfl
  | (k, U) :: R => by simp only [sizeR, List.map_cons, List.sum_cons, sizeR_eq R]

end Fwd

/-! ### Blocks of sites and magnitudes -/

variable {m s : ℕ}

/-- The block of a site: its gate, or `none` for the readout. -/
def blkS : Site m s → Option (Gate (Br s))
  | .inl (i, _) => some i
  | .inr _ => none

/-- The `h` weight of a site (`1` on the readout). -/
def hS : Site m s → ℤ
  | .inl (_, y) => hl y
  | .inr _ => 1

lemma one_le_hS (a : Site m s) : 1 ≤ hS a := by
  rcases a with ⟨i, y⟩ | c
  · exact (hl_pos y).1
  · exact le_rfl

variable (M : Machine m s)

/-- Magnitudes `|E_ab|`. -/
def absE (a b : Site m s) : ℤ := |Esite M a b|

lemma Esite_zero_of_blk {a b : Site m s} (h : blkS a = blkS b) : Esite M a b = 0 := by
  rcases a with ⟨i, x⟩ | c <;> rcases b with ⟨j, y⟩ | d
  · simp only [blkS, Option.some.injEq] at h; subst h; exact Esite_gate_self M i x y
  · simp [blkS] at h
  · simp [blkS] at h
  · rfl

lemma Esite_diag (a : Site m s) : Esite M a a = 0 := Esite_zero_of_blk M rfl

lemma absE_zero_of_blk {a b : Site m s} (h : blkS a = blkS b) : absE M a b = 0 := by
  rw [absE, Esite_zero_of_blk M h, abs_zero]

lemma H_pos : (0 : ℤ) < H := by unfold H; norm_num

/-- Away from its gate, a gate site has magnitude `H h_a h_b` up to `22`. -/
lemma absE_gate_approx {i : Gate (Br s)} {a b : Site m s} (ha : blkS a = some i)
    (hb : blkS b ≠ some i) : |absE M a b - H * hS a * hS b| ≤ 22 := by
  rcases a with ⟨i', x⟩ | c
  · simp only [blkS, Option.some.injEq] at ha; subst ha
    rcases b with ⟨j, y⟩ | d
    · have hij : i' ≠ j := fun h => hb (by rw [h]; rfl)
      simp only [absE, Esite, abs_Egg M hij, Lmag, hS]
      rw [show H * hl x * hl y + Rl (decide (i'.2 = j.2)) (decide (i'.1 = j.1)) x y - H * hl x * hl y
        = Rl (decide (i'.2 = j.2)) (decide (i'.1 = j.1)) x y by ring]
      exact abs_Rl_le _ _ _ _
    · have hpos : 0 < H * hl x := mul_pos H_pos (by linarith [(hl_pos x).1])
      have e : absE M (.inl (i', x)) (.inr d) = H * hl x := by
        simp only [absE, Esite]; rw [abs_mul, abs_sgnR, one_mul, abs_of_pos hpos]
      rw [e]; simp [hS]
  · simp [blkS] at ha

/-- Between different blocks the magnitudes are at least `H - 22`. -/
lemma big_absE {a b : Site m s} (h : blkS a ≠ blkS b) : 1002 ≤ absE M a b := by
  have key : ∀ {a b : Site m s} (i : Gate (Br s)), blkS a = some i → blkS b ≠ some i →
      1002 ≤ absE M a b := by
    intro a b i ha hb
    have h1 := abs_le.1 (absE_gate_approx M ha hb)
    have h2 := one_le_hS a
    have h3 := one_le_hS b
    have h4 : H ≤ H * hS a * hS b := by
      have : 1 ≤ hS a * hS b := one_le_mul_of_one_le_of_one_le h2 h3
      have := H_pos
      nlinarith
    have hH : H = 1024 := rfl
    linarith [h1.1]
  rcases ha : blkS a with _ | i
  · rcases hb : blkS b with _ | j
    · rw [ha, hb] at h; exact absE_zero_of_blk M (ha.trans hb.symm) ▸ absurd rfl h
    · have := key j hb (by rw [ha]; simp)
      rwa [absE, Esite_skew, abs_neg] at this
  · exact key i ha (by rw [← ha]; exact Ne.symm h)

lemma two_le_absE {a b : Site m s} (h : blkS a ≠ blkS b) : 2 ≤ absE M a b := by
  have := big_absE M h; omega

/-! ### Sums over a subset of a gate -/

lemma filter_blk_gate (i : Gate (Br s)) :
    Finset.univ.filter (fun a : Site m s => blkS a = some i) = (gateList i).toFinset := by
  ext a
  rw [mem_gateList, Finset.mem_filter]
  rcases a with ⟨j, y⟩ | c
  · simp only [blkS, Finset.mem_univ, true_and, Option.some.injEq, Sum.inl.injEq, Prod.mk.injEq]
    constructor
    · rintro rfl; exact ⟨y, rfl, rfl⟩
    · rintro ⟨_, h, _⟩; exact h
  · simp [blkS]

lemma card_gate (i : Gate (Br s)) : ((gateList (m := m) i).toFinset).card = 23 := by
  rw [List.toFinset_card_of_nodup (gateList_nodup i)]
  simp [gateList, lsites]

lemma card_le_23 {i : Gate (Br s)} {U : Finset (Site m s)} (hUk : ∀ a ∈ U, blkS a = some i) :
    U.card ≤ 23 := by
  rw [← card_gate (m := m) i]
  apply Finset.card_le_card
  intro a ha
  rw [← filter_blk_gate, Finset.mem_filter]
  exact ⟨Finset.mem_univ a, hUk a ha⟩

/-! ### The persistent condition after a bad syllable -/

lemma fireA_in_block {U : Finset (Site m s)} {k : Option (Gate (Br s))} (hUk : ∀ a ∈ U, blkS a = k)
    (x : Site m s → ℤ) {b : Site m s} (hb : blkS b = k) (hbU : b ∉ U) :
    fireA (absE M) U x b = x b := by
  unfold fireA
  rw [if_neg hbU, Finset.sum_eq_zero (fun a ha => by
    rw [absE_zero_of_blk M ((hUk a ha).trans hb.symm), zero_mul]), add_zero]

/-- Persistence after a gate syllable with a large weighted sum. -/
lemma persist_gate {i : Gate (Br s)} {U : Finset (Site m s)} (hUk : ∀ a ∈ U, blkS a = some i)
    {x : Site m s → ℤ} {c t : ℤ} (hc : ∀ b, |x b| ≤ c) (ht0 : 0 ≤ t)
    (ht : t ≤ ∑ a ∈ U, hS a * x a) (hbig : 530 * c < H * t) :
    Persist blkS (fireA (absE M) U x) (some i) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc (.inr (.inr none)))
  -- the negative mass of the fired block is at most `23 c`
  have hneg : negMass blkS (fireA (absE M) U x) (some i) ≤ 23 * c := by
    unfold negMass
    rw [filter_blk_gate]
    calc ∑ a ∈ (gateList i).toFinset, max 0 (-fireA (absE M) U x a)
        ≤ ∑ _a ∈ (gateList (m := m) i).toFinset, c := by
          apply Finset.sum_le_sum
          intro a ha
          have hab : |fireA (absE M) U x a| ≤ c := by
            by_cases haU : a ∈ U
            · unfold fireA; rw [if_pos haU, abs_neg]; exact hc a
            · have hba : blkS a = some i := by
                rw [← filter_blk_gate (m := m), Finset.mem_filter] at ha; exact ha.2
              rw [fireA_in_block M hUk x hba haU]; exact hc a
          exact max_le hc0 (by have := neg_abs_le (fireA (absE M) U x a); linarith)
      _ = 23 * c := by rw [Finset.sum_const, card_gate, nsmul_eq_mul]; norm_num
  intro b hb
  have hbU : b ∉ U := fun h => hb (hUk b h)
  have hcard := card_le_23 hUk
  -- the sum of the corrections
  have hsum : H * t - 506 * c ≤ ∑ a ∈ U, absE M a b * x a := by
    have e : ∑ a ∈ U, absE M a b * x a =
        H * hS b * ∑ a ∈ U, hS a * x a + ∑ a ∈ U, (absE M a b - H * hS a * hS b) * x a := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    have hr : -(506 * c) ≤ ∑ a ∈ U, (absE M a b - H * hS a * hS b) * x a := by
      have : ∀ a ∈ U, -(22 * c) ≤ (absE M a b - H * hS a * hS b) * x a := by
        intro a ha
        have h1 := absE_gate_approx M (hUk a ha) hb
        have h2 := hc a
        have h3 : |(absE M a b - H * hS a * hS b) * x a| ≤ 22 * c := by
          rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        linarith [neg_abs_le ((absE M a b - H * hS a * hS b) * x a)]
      have := Finset.card_nsmul_le_sum U _ _ this
      rw [nsmul_eq_mul] at this
      have : (U.card : ℤ) ≤ 23 := by exact_mod_cast hcard
      nlinarith
    have hmain : H * t ≤ H * hS b * ∑ a ∈ U, hS a * x a := by
      have h1 := one_le_hS b
      have h2 := H_pos
      have : t ≤ hS b * ∑ a ∈ U, hS a * x a := by nlinarith
      nlinarith
    rw [e]; linarith
  have hfb : fireA (absE M) U x b = x b + ∑ a ∈ U, absE M a b * x a := by
    unfold fireA; rw [if_neg hbU]
  rw [hfb]
  have hxb := hc b
  rw [abs_le] at hxb
  constructor <;> linarith

/-- Persistence after a readout syllable (control row). -/
lemma persist_ro {U : Finset (Site m s)} (hU : U.Nonempty) (hUk : ∀ a ∈ U, blkS a = none)
    {x : Site m s → ℤ} (hc : ∀ b, |x b| ≤ 1) (hro : ∀ b, blkS b = none → x b = 1) :
    Persist blkS (fireA (absE M) U x) none := by
  have hneg : negMass blkS (fireA (absE M) U x) none ≤ U.card := by
    unfold negMass
    calc ∑ a ∈ Finset.univ.filter (fun a : Site m s => blkS a = none), max 0 (-fireA (absE M) U x a)
        ≤ ∑ a ∈ Finset.univ.filter (fun a : Site m s => blkS a = none), if a ∈ U then 1 else 0 := by
          apply Finset.sum_le_sum
          intro a ha
          rw [Finset.mem_filter] at ha
          by_cases haU : a ∈ U
          · rw [if_pos haU]; unfold fireA; rw [if_pos haU, hro a ha.2]; norm_num
          · rw [if_neg haU, fireA_in_block M hUk x ha.2 haU, hro a ha.2]; norm_num
      _ ≤ ∑ a ∈ U, (1 : ℤ) := by
          rw [Finset.sum_ite_mem, Finset.sum_const, Finset.sum_const]
          simp only [nsmul_eq_mul, mul_one, Nat.cast_le]
          exact Finset.card_le_card Finset.inter_subset_right
      _ = U.card := by simp
  intro b hb
  have hbU : b ∉ U := fun h => hb (hUk b h)
  have hsum : 2 * (U.card : ℤ) ≤ ∑ a ∈ U, absE M a b * x a := by
    have : ∀ a ∈ U, (2 : ℤ) ≤ absE M a b * x a := by
      intro a ha
      rw [hro a (hUk a ha), mul_one]
      exact two_le_absE M (by rw [hUk a ha]; exact Ne.symm hb)
    have := Finset.card_nsmul_le_sum U _ _ this
    rw [nsmul_eq_mul] at this; linarith
  have hcard : (1 : ℤ) ≤ U.card := by exact_mod_cast Finset.card_pos.2 hU
  have hfb : fireA (absE M) U x b = x b + ∑ a ∈ U, absE M a b * x a := by
    unfold fireA; rw [if_neg hbU]
  rw [hfb]
  have hxb := hc b
  rw [abs_le] at hxb
  constructor <;> linarith

/-! ### The control and phase rows -/

lemma abs_cl (y : LSite) : |cl y| = 1 := by revert y; decide

lemma abs_xrow_ctrl (N : Finset (Gate (Br s))) (b : Site m s) : |xrow (m := m) N (.inl 1) b| ≤ 1 := by
  rcases b with ⟨i, y⟩ | a
  · rw [xrow_ctrl_g, abs_mul, abs_cl, mul_one]
    rcases chi_cases N i with h | h <;> rw [h] <;> norm_num
  · rw [xrow_ctrl_r]; norm_num

lemma abs_ll_le {χ τ ρ ε : ℤ} (hχ : χ = 1 ∨ χ = -1) (hτ : τ = 1 ∨ τ = -1) (hρ : ρ = 1 ∨ ρ = -1)
    (hε : ε = 1 ∨ ε = -1) (y : LSite) : |ll χ τ ρ ε y| ≤ 2 := by
  rcases hχ with rfl | rfl <;> rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;>
    rcases hε with rfl | rfl <;> revert y <;> decide

lemma abs_xrow_ph (N : Finset (Gate (Br s))) (b : Site m s) : |xrow (m := m) N (.inl 2) b| ≤ 2 := by
  rcases b with ⟨i, y⟩ | a
  · rw [xrow_ph_g]
    exact abs_ll_le (chi_cases N i) (neg_one_pow_cases _) (neg_one_pow_cases _) (eps_cases N) y
  · rw [xrow_ph_r]; norm_num

/-- `h_x c_x` is positive except at the last site. -/
lemma hc_pos (y : LSite) (hy : y ≠ .inr 10) : 0 < hl y * cl y := by
  revert y; decide

lemma hc_last : hl (.inr 10) * cl (.inr 10) = -26 := by decide

/-- The control column on gate sites (`0` on the readout). -/
def cS : Site m s → ℤ
  | .inl (_, y) => cl y
  | .inr _ => 0

/-- A sum over a subset of a gate as an indicator sum over local sites. -/
lemma sum_sub_gate {i : Gate (Br s)} {U : Finset (Site m s)} (hUk : ∀ a ∈ U, blkS a = some i)
    (F : Site m s → ℤ) :
    ∑ a ∈ U, F a = ∑ y : LSite, if (.inl (i, y) : Site m s) ∈ U then F (.inl (i, y)) else 0 := by
  rw [← sum_gate i (fun a => if a ∈ U then F a else 0), Finset.sum_ite_mem]
  congr 1
  ext a
  rw [Finset.mem_inter]
  constructor
  · intro ha
    refine ⟨?_, ha⟩
    rw [← filter_blk_gate, Finset.mem_filter]; exact ⟨Finset.mem_univ a, hUk a ha⟩
  · exact fun h => h.2

/-- **(8)**: a nonempty proper subset of a gate has nonzero weighted control sum. -/
lemma ctrl_sum_ne {i : Gate (Br s)} {U : Finset (Site m s)} (hUk : ∀ a ∈ U, blkS a = some i)
    (hU : U.Nonempty) (hfull : U ≠ (gateList i).toFinset) :
    ∑ a ∈ U, hS a * cS a ≠ 0 := by
  rw [sum_sub_gate hUk]
  simp only [hS, cS]
  set P : LSite → Prop := fun y => (.inl (i, y) : Site m s) ∈ U
  by_cases h10 : P (.inr 10)
  · -- the sum is minus the sum over the complement, which is positive
    obtain ⟨y0, hy0⟩ : ∃ y0, ¬ P y0 := by
      by_contra hc'
      have hc : ∀ y, P y := fun y => by_contra (fun h => hc' ⟨y, h⟩)
      apply hfull
      ext a
      rw [mem_gateList]
      constructor
      · intro ha
        have := hUk a ha
        rcases a with ⟨j, y⟩ | c
        · simp only [blkS, Option.some.injEq] at this; subst this; exact ⟨y, rfl⟩
        · simp [blkS] at this
      · rintro ⟨y, rfl⟩; exact hc y
    have hy10 : y0 ≠ .inr 10 := fun h => hy0 (h ▸ h10)
    have htot : ∑ y : LSite, (if P y then hl y * cl y else 0) +
        ∑ y : LSite, (if P y then 0 else hl y * cl y) = 0 := by
      rw [← Finset.sum_add_distrib]
      have e : ∀ y : LSite, (if P y then hl y * cl y else 0) + (if P y then 0 else hl y * cl y) =
          hl y * cl y := by
        intro y; split_ifs <;> ring
      simp only [e]; exact hc_zero
    have hpos : 0 < ∑ y : LSite, (if P y then 0 else hl y * cl y) := by
      have hnn : ∀ y ∈ Finset.univ, 0 ≤ (if P y then 0 else hl y * cl y) := by
        intro y _
        split_ifs with hp
        · exact le_rfl
        · exact (hc_pos y (fun h => hp (h ▸ h10))).le
      have := Finset.single_le_sum hnn (Finset.mem_univ y0)
      rw [if_neg hy0] at this
      linarith [hc_pos y0 hy10]
    intro h0
    linarith
  · obtain ⟨a, ha⟩ := hU
    have hai := hUk a ha
    rcases a with ⟨j, y0⟩ | c
    · simp only [blkS, Option.some.injEq] at hai; subst hai
      have hy10 : y0 ≠ .inr 10 := fun h => h10 (h ▸ ha)
      have hnn : ∀ y ∈ Finset.univ, 0 ≤ (if P y then hl y * cl y else 0) := by
        intro y _
        split_ifs with hp
        · exact (hc_pos y (fun h => h10 (h ▸ hp))).le
        · exact le_rfl
      have := Finset.single_le_sum hnn (Finset.mem_univ y0)
      have hP0 : P y0 := ha
      rw [if_pos hP0] at this
      have := hc_pos y0 hy10
      intro h0
      linarith
    · simp [blkS] at hai

lemma xrow_ctrl_eq (N : Finset (Gate (Br s))) (i : Gate (Br s)) (a : Site m s) (ha : blkS a = some i) :
    xrow N (.inl 1) a = chi N i * cS a := by
  rcases a with ⟨j, y⟩ | c
  · simp only [blkS, Option.some.injEq] at ha; subst ha; rfl
  · simp [blkS] at ha

lemma two_le_abs_phase {χ τ ρ ε : ℤ} (hχ : χ = 1 ∨ χ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hρ : ρ = 1 ∨ ρ = -1) (hε : ε = 1 ∨ ε = -1) (h : ¬ (χ = τ ∧ ρ = ε)) :
    2 ≤ |χ - τ + 2 * ρ - 2 * ε| := by
  rcases hχ with rfl | rfl <;> rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;>
    rcases hε with rfl | rfl <;> first | (exfalso; exact h ⟨rfl, rfl⟩) | norm_num

/-- The first bad syllable gives the persistent condition on the control or phase row. -/
lemma bad_syllable (N : Finset (Gate (Br s))) (k : Option (Gate (Br s))) (U : Finset (Site m s))
    (hU : U.Nonempty) (hUk : ∀ a ∈ U, blkS a = k)
    (hbad : ¬ ∃ i, k = some i ∧ U = (gateList i).toFinset ∧ Legal N i) :
    ∃ o : Row m s, (o = .inl 1 ∨ o = .inl 2) ∧
      (Persist blkS (fireA (absE M) U (xrow N o)) k ∨
        Persist blkS (fireA (absE M) U (fun b => -xrow N o b)) k) := by
  rcases k with _ | i
  · exact ⟨.inl 1, Or.inl rfl, Or.inl (persist_ro M hU hUk (abs_xrow_ctrl N) (fun b hb => by
      rcases b with ⟨j, y⟩ | a
      · simp [blkS] at hb
      · exact xrow_ctrl_r N a))⟩
  · by_cases hfull : U = (gateList i).toFinset
    · -- an illegal complete gate: the phase row
      have hL : ¬ Legal N i := fun hL => hbad ⟨i, rfl, hfull, hL⟩
      set S := ∑ a ∈ U, hS a * xrow N (.inl 2) a with hS_def
      have hSv : S = chi N i - tau N i + 2 * rho N i - 2 * eps N := by
        rw [hS_def, hfull, sum_gate]
        simp only [hS, xrow_ph_g]
        exact hl_eq _ _ _ _
      have hS2 : 2 ≤ |S| := by
        rw [hSv]
        exact two_le_abs_phase (chi_cases N i) (neg_one_pow_cases _) (neg_one_pow_cases _)
          (eps_cases N) hL
      refine ⟨.inl 2, Or.inr rfl, ?_⟩
      rcases le_or_gt 0 S with hSp | hSn
      · left
        refine persist_gate M hUk (c := 2) (t := 2) (abs_xrow_ph N) (by norm_num) ?_ (by unfold H; norm_num)
        rw [← hS_def]; rw [abs_of_nonneg hSp] at hS2; exact hS2
      · right
        refine persist_gate M hUk (c := 2) (t := 2) (fun b => by rw [abs_neg]; exact abs_xrow_ph N b)
          (by norm_num) ?_ (by unfold H; norm_num)
        have : ∑ a ∈ U, hS a * -xrow N (.inl 2) a = -S := by
          rw [hS_def, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [this]; rw [abs_of_neg hSn] at hS2; exact hS2
    · -- a proper subset of a gate: the control row
      have hne := ctrl_sum_ne hUk hU hfull
      set S := ∑ a ∈ U, hS a * xrow N (.inl 1) a with hS_def
      have hSv : S = chi N i * ∑ a ∈ U, hS a * cS a := by
        rw [hS_def, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun a ha => by rw [xrow_ctrl_eq N i a (hUk a ha)]; ring)
      have hS1 : 1 ≤ |S| := by
        rw [hSv, abs_mul]
        rcases chi_cases N i with h | h <;> rw [h] <;> simp only [abs_one, abs_neg, one_mul] <;>
          exact Int.one_le_abs hne
      refine ⟨.inl 1, Or.inl rfl, ?_⟩
      rcases le_or_gt 0 S with hSp | hSn
      · left
        refine persist_gate M hUk (c := 1) (t := 1) (abs_xrow_ctrl N) (by norm_num) ?_ (by unfold H; norm_num)
        rw [← hS_def]; rw [abs_of_nonneg hSp] at hS1; exact hS1
      · right
        refine persist_gate M hUk (c := 1) (t := 1) (fun b => by rw [abs_neg]; exact abs_xrow_ctrl N b)
          (by norm_num) ?_ (by unfold H; norm_num)
        have : ∑ a ∈ U, hS a * -xrow N (.inl 1) a = -S := by
          rw [hS_def, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun a _ => by ring)
        rw [this]; rw [abs_of_neg hSn] at hS1; exact hS1

/-- At the hub, the control and phase rows have a nonpositive entry on every gate. -/
lemma no_persist {x : Site m s → ℤ} {k' : Option (Gate (Br s))}
    (hx : ∀ g : Gate (Br s), ∃ y, x (.inl (g, y)) ≤ 0) : ¬ Persist blkS x k' := by
  intro hP
  obtain ⟨g, hg⟩ : ∃ g : Gate (Br s), some g ≠ k' := by
    by_cases h : k' = some (none, false)
    · exact ⟨(none, true), by rw [h]; simp⟩
    · exact ⟨(none, false), fun h' => h h'.symm⟩
  obtain ⟨y, hy⟩ := hx g
  have := (hP (.inl (g, y)) hg).1
  omega

lemma hub_bad_pos (o : Row m s) (ho : o = .inl 1 ∨ o = .inl 2) (g : Gate (Br s)) :
    ∃ y, xrow (∅ : Finset (Gate (Br s))) o (.inl (g, y)) ≤ 0 := by
  rcases ho with rfl | rfl
  · refine ⟨.inr 10, ?_⟩
    rw [xrow_ctrl_g]; simp only [chi, Finset.notMem_empty, if_false]; decide
  · refine ⟨.inl (0, 0), ?_⟩
    rw [xrow_ph_g]; simp only [ll]; exact le_rfl

lemma hub_bad_neg (o : Row m s) (ho : o = .inl 1 ∨ o = .inl 2) (g : Gate (Br s)) :
    ∃ y, -xrow (∅ : Finset (Gate (Br s))) o (.inl (g, y)) ≤ 0 := by
  rcases ho with rfl | rfl
  · refine ⟨.inr 0, ?_⟩
    rw [xrow_ctrl_g]; simp only [chi, Finset.notMem_empty, if_false]; decide
  · refine ⟨.inl (0, 0), ?_⟩
    rw [xrow_ph_g]; simp only [ll]; norm_num

/-- The syllable of a complete firing of gate `i`. -/
def gsyl (i : Gate (Br s)) : Option (Gate (Br s)) × Finset (Site m s) := (some i, (gateList i).toFinset)

lemma fireA_xrow {N : Finset (Gate (Br s))} {i : Gate (Br s)} (hL : Legal N i) (o : Row m s) :
    fireA (absE M) (gateList i).toFinset (xrow N o) = xrow (tog N i) o :=
  funext fun b => fireX_xrow M hL o b

/-- **Lemma 9.** If the control and phase rows return to the hub, every syllable fires a complete
gate at a legal phase. -/
theorem lemma9 : ∀ (F : List (Option (Gate (Br s)) × Finset (Site m s))) (N : Finset (Gate (Br s)))
    (p : Option (Option (Gate (Br s)))), FOK blkS p F →
    fireAs (absE M) F (xrow N (.inl 1)) = xrow ∅ (.inl 1) →
    fireAs (absE M) F (xrow N (.inl 2)) = xrow ∅ (.inl 2) →
    ∃ G : List (Gate (Br s)), F = G.map gsyl ∧ LegalRun N G
  | [], _, _, _, _, _ => ⟨[], rfl, trivial⟩
  | (k, U) :: F, N, p, ⟨_, hU, hUk, hF⟩, hc, hp => by
    by_cases hgood : ∃ i, k = some i ∧ U = (gateList i).toFinset ∧ Legal N i
    · obtain ⟨i, rfl, rfl, hL⟩ := hgood
      simp only [fireAs] at hc hp
      rw [fireA_xrow M hL] at hc hp
      obtain ⟨G, hG, hLG⟩ := lemma9 F (tog N i) _ hF hc hp
      exact ⟨i :: G, by rw [hG]; rfl, hL, hLG⟩
    · exfalso
      obtain ⟨o, ho, hP⟩ := bad_syllable M N k U hU hUk hgood
      have hfin : fireAs (absE M) F (fireA (absE M) U (xrow N o)) = xrow ∅ o := by
        rcases ho with rfl | rfl
        · exact hc
        · exact hp
      have hA0 : ∀ a b, blkS a = blkS b → absE M a b = 0 := fun a b h => absE_zero_of_blk M h
      have hA2 : ∀ a b, blkS a ≠ blkS b → 2 ≤ absE M a b := fun a b h => two_le_absE M h
      rcases hP with hP | hP
      · obtain ⟨k', hk'⟩ := persist_list blkS (absE M) hA0 hA2 F k _ (sylOK_of_FOK blkS k F hF) hP
        rw [hfin] at hk'
        exact no_persist (hub_bad_pos o ho) hk'
      · obtain ⟨k', hk'⟩ := persist_list blkS (absE M) hA0 hA2 F k _ (sylOK_of_FOK blkS k F hF) hP
        rw [fireA_neg, fireAs_neg, hfin] at hk'
        exact no_persist (hub_bad_neg o ho) hk'

end CounterSim
