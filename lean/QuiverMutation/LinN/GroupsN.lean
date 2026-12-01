import QuiverMutation.LinN.CausalN
import QuiverMutation.LinN.Count
import QuiverMutation.LinN.Certificate
import QuiverMutation.Lin28.Strategy

/-!
# Theorem N, n⁵ part §3–§5: grouping completed resets by reference time (abstract)

`docs/lean-ug/LINN-BLUEPRINT.md`, assembly step E; `prover-logs/reduce-n-power.txt`, n⁵ part §3–§5.

The run data are explicit structures:
* `RunCore ι α`: the roots `g t k` of a run of length `T`, heights `ht`, bins `bin` (with `bin a ≤ bin b ⇒
  h(a) < 2h(b)`), the causal-chain hypothesis `CausalHypN` on `[0, T]`, `h_min ≤ h ≤ H₀` at time `0`.
* `Resets C ℓ`: the completed resets of one tracked position `ℓ`, indexed by their **end times** `R ∈ Rs`, with
  phase starts `st R < R`, patterns `K R` (in lower bins at the phase start), and `Lst ⊆ Rs` the ends of the last
  completed reset of each fold call. The strategy facts used are: a completed phase consists of *quiet* steps (only
  `ℓ` changes, its bin does not), and so do the steps from a completed reset to the next completed reset of the same
  fold call (`call_quiet`); the lower set is obtuse at reset ends (`clean`).

Defined from these: the failure predicate `FailPos i u` (position `i` changes at step `u`, or the bin of `ℓ` drops to
that of `i`), the failure event `fail R` (first failure of a member of `K R` at a step `≥ st R`, or `T`), the
anchor `anc R`, the reference time `ref R` (the last reset end `≤ fail R`), the group key (`none` = terminal), and
per group `sG`, `tG`, `uG`, `dG`, `lamG`, `logM`.

Main results:
* `ref_mem_Lst`, `card_grps`: at most `|Lst| + 1` groups (n⁵ Lemma 3.1);
* `overlap_le`: at most `|ι|` group intervals `[s_G, t_G)` contain a time (Lemma 4.1);
* `overlap_lam`: the intervals `[t_G, u_G)` of nonterminal groups are disjoint;
* `anchor_ratio`: `log₂(H_G / h(γ_{i_R}(s_R))) ≤ log₂ M_G = 1 + d_G + 2λ_G` (Lemma 4.2, via `causal_chain_N`);
* `sum_logM`, `sum_overlap`: the sums of Lemmas 4.2, 4.3 (via `overlap_telescope`);
* `sum_segs`: segments (split at the exceptional steps `Ex` of `ℓ`) number `≤ #groups + |ι|·|Ex|` (Lemma 5.1).
-/

namespace QuiverMutation.LinN

open Finset Lin28

set_option linter.unusedSectionVars false

/-! ### Run data -/

/-- The shared data of a run. -/
structure RunCore (ι α : Type*) [Fintype ι] [DecidableEq ι] where
  T : ℕ
  g : ℕ → ι → α
  ht : α → ℝ
  bin : α → ℤ
  Pos : α → α → Prop
  Comp : ℕ → Prop
  hmin : ℝ
  H0 : ℝ
  hmin_pos : 0 < hmin
  hmin_H0 : hmin ≤ H0
  causal : CausalHypN g ht Pos Comp 0 T
  hmin_le : ∀ t ≤ T, ∀ k, hmin ≤ ht (g t k)
  H0_ge : ∀ k, ht (g 0 k) ≤ H0
  bin_half : ∀ t ≤ T, ∀ t' ≤ T, ∀ i j, bin (g t i) ≤ bin (g t' j) → ht (g t i) < 2 * ht (g t' j)

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- A *quiet* step for `ℓ`: only `ℓ` may change, and its bin does not. -/
def Quiet (C : RunCore ι α) (ℓ : ι) (u : ℕ) : Prop :=
  (∀ k, k ≠ ℓ → C.g (u + 1) k = C.g u k) ∧ C.bin (C.g (u + 1) ℓ) = C.bin (C.g u ℓ)

/-- Position `i` *fails* (for the tracked `ℓ`) at step `u`: it changes, or `ℓ` is no longer in a higher bin. -/
def FailPos (C : RunCore ι α) (ℓ i : ι) (u : ℕ) : Prop :=
  C.g (u + 1) i ≠ C.g u i ∨ C.bin (C.g (u + 1) ℓ) ≤ C.bin (C.g (u + 1) i)

/-- The completed resets of one tracked position `ℓ`, indexed by their end times. -/
structure Resets (C : RunCore ι α) (ℓ : ι) where
  Rs : Finset ℕ
  st : ℕ → ℕ
  K : ℕ → Finset ι
  Lst : Finset ℕ
  st_lt : ∀ R ∈ Rs, st R < R
  le_T : ∀ R ∈ Rs, R ≤ C.T
  disj : ∀ R ∈ Rs, ∀ R' ∈ Rs, R < R' → R ≤ st R'
  K_ne : ∀ R ∈ Rs, (K R).Nonempty
  K_low : ∀ R ∈ Rs, ∀ i ∈ K R, i ≠ ℓ ∧ C.bin (C.g (st R) i) < C.bin (C.g (st R) ℓ)
  phase_quiet : ∀ R ∈ Rs, ∀ u, st R ≤ u → u < R → Quiet C ℓ u
  call_quiet : ∀ t ∈ Rs, t ∉ Lst → ∃ t' ∈ Rs, t < t' ∧ ∀ u, t ≤ u → u < t' → Quiet C ℓ u
  clean : ∀ t ∈ Rs, ∀ a b, a ≠ b → C.bin (C.g t a) < C.bin (C.g t ℓ) → C.bin (C.g t b) < C.bin (C.g t ℓ) →
    ¬ C.Pos (C.g t a) (C.g t b)

variable {C : RunCore ι α} {ℓ : ι}

namespace RunCore

variable (C : RunCore ι α)

/-- `X = log₂(H₀ / h_min)`. -/
noncomputable def X : ℝ := Real.logb 2 (C.H0 / C.hmin)

/-- The height potential `L`. -/
noncomputable def L (t : ℕ) : ℝ := heightPot C.g C.ht C.hmin t

lemma X_nonneg : 0 ≤ C.X :=
  Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ C.hmin_pos]; linarith [C.hmin_H0])

lemma ht_pos {t : ℕ} (ht : t ≤ C.T) (k : ι) : 0 < C.ht (C.g t k) := C.causal.pos t (zero_le _) ht k

lemma ht_anti {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ C.T) (k : ι) : C.ht (C.g t' k) ≤ C.ht (C.g t k) :=
  C.causal.toCausalHyp.mono_le (zero_le _) h h' k

lemma causalW {t₀ t₁ : ℕ} (h1 : t₁ ≤ C.T) : CausalHypN C.g C.ht C.Pos C.Comp t₀ t₁ :=
  ⟨fun t _ h k => C.causal.pos t (zero_le _) (h.trans h1) k,
    fun t _ h k => C.causal.mono t (zero_le _) (by omega) k,
    fun t _ h i hch => C.causal.partner t (zero_le _) (by omega) i hch,
    fun t _ h hc => C.causal.comp_drop t (zero_le _) (by omega) hc⟩

lemma L_sub {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ C.T) :
    C.L t - C.L t' = ∑ k, Real.logb 2 (C.ht (C.g t k) / C.ht (C.g t' k)) :=
  heightPot_sub C.hmin C.hmin_pos (fun k => C.ht_pos (h.trans h') k) (fun k => C.ht_pos h' k)

lemma logb_ratio_nonneg {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ C.T) (k : ι) :
    0 ≤ Real.logb 2 (C.ht (C.g t k) / C.ht (C.g t' k)) :=
  Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ (C.ht_pos h' k)]; linarith [C.ht_anti h h' k])

lemma L_drop {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ C.T) (k : ι) :
    Real.logb 2 (C.ht (C.g t k) / C.ht (C.g t' k)) ≤ C.L t - C.L t' := by
  rw [C.L_sub h h']
  exact single_le_sum (f := fun k => Real.logb 2 (C.ht (C.g t k) / C.ht (C.g t' k)))
    (fun k _ => C.logb_ratio_nonneg h h' k) (mem_univ k)

lemma L_anti {t t' : ℕ} (h : t ≤ t') (h' : t' ≤ C.T) : C.L t' ≤ C.L t := by
  rw [← sub_nonneg, C.L_sub h h']
  exact sum_nonneg fun k _ => C.logb_ratio_nonneg h h' k

lemma L_nonneg {t : ℕ} (h : t ≤ C.T) : 0 ≤ C.L t :=
  sum_nonneg fun k _ => Real.logb_nonneg one_lt_two
    (by rw [le_div_iff₀ C.hmin_pos]; linarith [C.hmin_le t h k])

lemma L_zero_le : C.L 0 ≤ Fintype.card ι * C.X := by
  unfold L heightPot X
  calc ∑ k, Real.logb 2 (C.ht (C.g 0 k) / C.hmin) ≤ ∑ _k : ι, Real.logb 2 (C.H0 / C.hmin) := by
        refine sum_le_sum fun k _ => Real.logb_le_logb_of_le one_lt_two
          (div_pos (C.ht_pos (zero_le _) k) C.hmin_pos) ?_
        exact div_le_div_of_nonneg_right (C.H0_ge k) C.hmin_pos.le
    _ = Fintype.card ι * Real.logb 2 (C.H0 / C.hmin) := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The potential of one position, `log₂(h_ℓ(t)/h_min)`, frozen after `T`. -/
noncomputable def fpos (ℓ : ι) (t : ℕ) : ℝ := Real.logb 2 (C.ht (C.g (min t C.T) ℓ) / C.hmin)

lemma fpos_anti (ℓ : ι) (t : ℕ) : C.fpos ℓ (t + 1) ≤ C.fpos ℓ t := by
  unfold fpos
  exact Real.logb_le_logb_of_le one_lt_two (div_pos (C.ht_pos (min_le_right _ _) ℓ) C.hmin_pos)
    (div_le_div_of_nonneg_right (C.ht_anti (by omega) (min_le_right _ _) ℓ) C.hmin_pos.le)

lemma fpos_sub {t t' : ℕ} (h' : t' ≤ C.T) (h : t ≤ t') (ℓ : ι) :
    C.fpos ℓ t - C.fpos ℓ t' = Real.logb 2 (C.ht (C.g t ℓ) / C.ht (C.g t' ℓ)) := by
  unfold fpos
  rw [min_eq_left (h.trans h'), min_eq_left h', ← Real.logb_div (div_pos (C.ht_pos (h.trans h') ℓ) C.hmin_pos).ne'
    (div_pos (C.ht_pos h' ℓ) C.hmin_pos).ne', div_div_div_cancel_right₀ C.hmin_pos.ne']

lemma sum_fpos : ∑ ℓ, (C.fpos ℓ 0 - C.fpos ℓ C.T) = C.L 0 - C.L C.T := by
  rw [C.L_sub (zero_le _) le_rfl]
  exact sum_congr rfl fun ℓ _ => C.fpos_sub le_rfl (zero_le _) ℓ

/-- `L` frozen after `T`. -/
noncomputable def Lc (t : ℕ) : ℝ := C.L (min t C.T)

lemma Lc_anti (t : ℕ) : C.Lc (t + 1) ≤ C.Lc t := C.L_anti (by omega) (min_le_right _ _)

end RunCore

namespace Resets

variable (D : Resets C ℓ)

open Classical in
/-- The failure event of the reset ending at `R`: the first step `u ∈ [st R, T)` at which a member of `K R` fails;
`T` if there is none (terminal-valid). -/
noncomputable def fail (R : ℕ) : ℕ :=
  if h : ∃ u, D.st R ≤ u ∧ u < C.T ∧ ∃ i ∈ D.K R, FailPos C ℓ i u then Nat.find h else C.T

open Classical in
/-- The anchor: a member of `K R` failing at `fail R` (any member if none does). -/
noncomputable def anc (R : ℕ) : ι :=
  if h : ∃ i ∈ D.K R, FailPos C ℓ i (D.fail R) then Classical.choose h
  else if h' : ∃ i, i ∈ D.K R then Classical.choose h' else ℓ

open Classical in
/-- The reference time: the last reset end `≤ fail R`. -/
noncomputable def ref (R : ℕ) : ℕ :=
  if h : (D.Rs.filter (· ≤ D.fail R)).Nonempty then (D.Rs.filter (· ≤ D.fail R)).max' h else 0

open Classical in
/-- The group key: the reference time, or `none` for a terminal-valid reset. -/
noncomputable def key (R : ℕ) : Option ℕ := if D.fail R < C.T then some (D.ref R) else none

/-- The groups. -/
noncomputable def grps : Finset (Option ℕ) := D.Rs.image D.key

open Classical in
/-- The members of a group. -/
noncomputable def mem (G : Option ℕ) : Finset ℕ := D.Rs.filter fun R => D.key R = G

open Classical in
/-- The first reset of a group. -/
noncomputable def firstR (G : Option ℕ) : ℕ := if h : (D.mem G).Nonempty then (D.mem G).min' h else 0

/-- `s_G`: the start of the first reset phase of the group. -/
noncomputable def sG (G : Option ℕ) : ℕ := D.st (D.firstR G)

/-- `t_G`: the reference time (`T` for the terminal group). -/
def tG (_D : Resets C ℓ) (G : Option ℕ) : ℕ := G.getD C.T

open Classical in
/-- The next reset end after `t` (or `T`). -/
noncomputable def nextR (t : ℕ) : ℕ :=
  if h : (D.Rs.filter (t < ·)).Nonempty then (D.Rs.filter (t < ·)).min' h else C.T

/-- `u_G`: the end of the next completed reset after `t_G`. -/
noncomputable def uG (G : Option ℕ) : ℕ := D.nextR (D.tG G)

/-! #### Failure events -/

lemma fail_le (R : ℕ) : D.fail R ≤ C.T := by
  classical
  unfold fail
  split_ifs with h
  · exact (Nat.find_spec h).2.1.le
  · exact le_rfl

lemma valid_of_lt {R u : ℕ} (h1 : D.st R ≤ u) (h2 : u < D.fail R) : ∀ i ∈ D.K R, ¬ FailPos C ℓ i u := by
  classical
  intro i hi hf
  unfold fail at h2
  split_ifs at h2 with h
  · exact Nat.find_min h h2 ⟨h1, lt_of_lt_of_le h2 (Nat.find_spec h).2.1.le, i, hi, hf⟩
  · exact h ⟨u, h1, h2, i, hi, hf⟩

lemma fail_spec {R : ℕ} (h : D.fail R < C.T) : D.st R ≤ D.fail R ∧ ∃ i ∈ D.K R, FailPos C ℓ i (D.fail R) := by
  classical
  unfold fail at h ⊢
  split_ifs at h ⊢ with hh
  · exact ⟨(Nat.find_spec hh).1, (Nat.find_spec hh).2.2⟩
  · exact absurd h (lt_irrefl _)

lemma fail_eq_T {R : ℕ} (h : ¬ D.fail R < C.T) : D.fail R = C.T := le_antisymm (D.fail_le R) (not_lt.1 h)

lemma anc_mem {R : ℕ} (hR : R ∈ D.Rs) : D.anc R ∈ D.K R := by
  classical
  unfold anc
  split_ifs with h h'
  · exact (Classical.choose_spec h).1
  · exact Classical.choose_spec h'
  · exact absurd (D.K_ne R hR) (by rintro ⟨i, hi⟩; exact h' ⟨i, hi⟩)

lemma anc_fail {R : ℕ} (h : D.fail R < C.T) : FailPos C ℓ (D.anc R) (D.fail R) := by
  classical
  obtain ⟨-, hex⟩ := D.fail_spec h
  unfold anc
  rw [dif_pos hex]
  exact (Classical.choose_spec hex).2

/-- A quiet step does not create a failure of a lower position. -/
lemma not_failPos_of_quiet {u : ℕ} {i : ι} (hq : Quiet C ℓ u) (hi : i ≠ ℓ)
    (hlow : C.bin (C.g u i) < C.bin (C.g u ℓ)) : ¬ FailPos C ℓ i u := by
  rintro (h | h)
  · exact h (hq.1 i hi)
  · rw [hq.2, hq.1 i hi] at h; omega

/-- Failures propagate backwards through quiet steps. -/
lemma failPos_back {u : ℕ} {i : ι} (hq : Quiet C ℓ (u + 1)) (hi : i ≠ ℓ) (hf : FailPos C ℓ i (u + 1)) :
    FailPos C ℓ i u := by
  rcases hf with h | h
  · exact absurd (hq.1 i hi) h
  · right; rw [hq.2, hq.1 i hi] at h; exact h

lemma failPos_down {a : ℕ} {i : ι} (hi : i ≠ ℓ) :
    ∀ k, (∀ w, a + 1 ≤ w → w ≤ a + 1 + k → Quiet C ℓ w) → FailPos C ℓ i (a + 1 + k) → FailPos C ℓ i a := by
  intro k
  induction k with
  | zero => intro hq hf; exact failPos_back (hq (a + 1) le_rfl le_rfl) hi hf
  | succ k ih =>
    intro hq hf
    have h1 : FailPos C ℓ i (a + 1 + k) :=
      failPos_back (u := a + 1 + k) (hq _ (by omega) (by omega)) hi (by rwa [show a + 1 + k + 1 = a + 1 + (k + 1) by ring])
    exact ih (fun w h1 h2 => hq w h1 (by omega)) h1

/-- No member of the pattern fails inside the phase. -/
lemma no_fail_phase {R : ℕ} (hR : R ∈ D.Rs) : ∀ u, D.st R ≤ u → u < R → ∀ i ∈ D.K R, ¬ FailPos C ℓ i u := by
  intro u hu1 hu2 i hi hf
  obtain ⟨hiℓ, hlow⟩ := D.K_low R hR i hi
  rcases Nat.eq_or_lt_of_le hu1 with h | h
  · subst h; exact not_failPos_of_quiet (D.phase_quiet R hR _ le_rfl (D.st_lt R hR)) hiℓ hlow hf
  · have := failPos_down (a := D.st R) hiℓ (u - D.st R - 1)
      (fun w h1 h2 => D.phase_quiet R hR w (by omega) (by omega)) (by rwa [show D.st R + 1 + (u - D.st R - 1) = u by omega])
    exact not_failPos_of_quiet (D.phase_quiet R hR _ le_rfl (D.st_lt R hR)) hiℓ hlow this

lemma le_fail {R : ℕ} (hR : R ∈ D.Rs) : R ≤ D.fail R := by
  by_contra hc
  push Not at hc
  have hT : D.fail R < C.T := lt_of_lt_of_le hc (D.le_T R hR)
  obtain ⟨h1, i, hi, hf⟩ := D.fail_spec hT
  exact D.no_fail_phase hR _ h1 hc i hi hf

/-- On the validity interval the pattern roots are frozen and in lower bins. -/
lemma frozen_low {R : ℕ} (hR : R ∈ D.Rs) {i : ι} (hi : i ∈ D.K R) :
    ∀ u, D.st R ≤ u → u ≤ D.fail R → C.g u i = C.g (D.st R) i ∧ C.bin (C.g u i) < C.bin (C.g u ℓ) := by
  intro u hu1 hu2
  induction u, hu1 using Nat.le_induction with
  | base => exact ⟨rfl, (D.K_low R hR i hi).2⟩
  | succ u hu ih =>
    have hnf := D.valid_of_lt hu (by omega) i hi
    unfold FailPos at hnf
    push Not at hnf
    obtain ⟨h1, h2⟩ := ih (by omega)
    exact ⟨hnf.1.trans h1, hnf.2⟩

/-! #### Reference times and the group count -/

lemma ref_spec {R : ℕ} (hR : R ∈ D.Rs) :
    D.ref R ∈ D.Rs ∧ D.ref R ≤ D.fail R ∧ R ≤ D.ref R ∧ ∀ t ∈ D.Rs, t ≤ D.fail R → t ≤ D.ref R := by
  classical
  have hne : (D.Rs.filter (· ≤ D.fail R)).Nonempty := ⟨R, mem_filter.2 ⟨hR, D.le_fail hR⟩⟩
  have hm := max'_mem _ hne
  rw [mem_filter] at hm
  unfold ref
  rw [dif_pos hne]
  exact ⟨hm.1, hm.2, le_max' _ _ (mem_filter.2 ⟨hR, D.le_fail hR⟩),
    fun t ht htf => le_max' _ _ (mem_filter.2 ⟨ht, htf⟩)⟩

/-- **The reference time is the end of the last completed reset of a fold call.** -/
theorem ref_mem_Lst {R : ℕ} (hR : R ∈ D.Rs) (hT : D.fail R < C.T) : D.ref R ∈ D.Lst := by
  by_contra hL
  obtain ⟨hrR, hrf, hRr, hmax⟩ := D.ref_spec hR
  obtain ⟨t', ht', hlt, hq⟩ := D.call_quiet _ hrR hL
  have hft : D.fail R < t' := by
    by_contra hc; push Not at hc; have := hmax t' ht' hc; omega
  obtain ⟨h1, i, hi, hf⟩ := D.fail_spec hT
  have hiℓ := (D.K_low R hR i hi).1
  have hsr := D.st_lt R hR
  -- push the failure back to step `ref R − 1 ≥ st R`
  have hback : FailPos C ℓ i (D.ref R - 1) :=
    failPos_down (a := D.ref R - 1) hiℓ (D.fail R - D.ref R)
      (fun w h1 h2 => hq w (by omega) (by omega)) (by rwa [show D.ref R - 1 + 1 + (D.fail R - D.ref R) = D.fail R by omega])
  exact D.valid_of_lt (u := D.ref R - 1) (by omega) (by omega) i hi hback

lemma key_some {R t : ℕ} (h : D.key R = some t) : D.fail R < C.T ∧ D.ref R = t := by
  unfold key at h
  split_ifs at h with hh
  · exact ⟨hh, Option.some_injective _ h⟩

lemma key_none {R : ℕ} (h : D.key R = none) : D.fail R = C.T := by
  unfold key at h
  split_ifs at h with hh
  · exact D.fail_eq_T hh

/-- **At most `|Lst| + 1` groups** (n⁵ Lemma 3.1). -/
theorem card_grps : D.grps.card ≤ D.Lst.card + 1 := by
  classical
  have hsub : D.grps ⊆ insert none (D.Lst.image some) := by
    intro G hG
    obtain ⟨R, hR, rfl⟩ := mem_image.1 hG
    rcases hk : D.key R with _ | t
    · exact mem_insert_self _ _
    · obtain ⟨hT, hr⟩ := D.key_some hk
      exact mem_insert_of_mem (mem_image.2 ⟨t, hr ▸ D.ref_mem_Lst hR hT, rfl⟩)
  calc D.grps.card ≤ (insert none (D.Lst.image some)).card := card_le_card hsub
    _ ≤ (D.Lst.image some).card + 1 := card_insert_le _ _
    _ ≤ D.Lst.card + 1 := by have := card_image_le (s := D.Lst) (f := some); omega


/-! #### Group intervals -/

lemma mem_iff {G : Option ℕ} {R : ℕ} : R ∈ D.mem G ↔ R ∈ D.Rs ∧ D.key R = G := by
  classical
  unfold mem; rw [mem_filter]

lemma mem_ne {G : Option ℕ} (hG : G ∈ D.grps) : (D.mem G).Nonempty := by
  obtain ⟨R, hR, rfl⟩ := mem_image.1 hG
  exact ⟨R, D.mem_iff.2 ⟨hR, rfl⟩⟩

lemma firstR_mem {G : Option ℕ} (hG : G ∈ D.grps) : D.firstR G ∈ D.mem G := by
  classical
  unfold firstR; rw [dif_pos (D.mem_ne hG)]; exact min'_mem _ _

lemma firstR_le {G : Option ℕ} {R : ℕ} (hR : R ∈ D.mem G) : D.firstR G ≤ R := by
  classical
  unfold firstR; rw [dif_pos ⟨R, hR⟩]; exact min'_le _ _ hR

lemma sG_le {G : Option ℕ} {R : ℕ} (hG : G ∈ D.grps) (hR : R ∈ D.mem G) : D.sG G ≤ D.st R := by
  have h1 := D.firstR_le hR
  have hf := D.mem_iff.1 (D.firstR_mem hG)
  have hR' := D.mem_iff.1 hR
  unfold sG
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · rw [h]
  · exact (D.st_lt _ hf.1).le.trans (D.disj _ hf.1 R hR'.1 h)

lemma le_tG {G : Option ℕ} {R : ℕ} (hR : R ∈ D.mem G) : R ≤ D.tG G := by
  obtain ⟨hRs, hk⟩ := D.mem_iff.1 hR
  subst hk
  rcases hk : D.key R with _ | t
  · simp only [tG, Option.getD_none]; exact D.le_T R hRs
  · obtain ⟨-, hr⟩ := D.key_some hk
    simp only [tG, Option.getD_some]; rw [← hr]; exact (D.ref_spec hRs).2.2.1

lemma tG_le_fail {G : Option ℕ} {R : ℕ} (hR : R ∈ D.mem G) : D.tG G ≤ D.fail R := by
  obtain ⟨hRs, hk⟩ := D.mem_iff.1 hR
  subst hk
  rcases hk : D.key R with _ | t
  · simp only [tG, Option.getD_none]; rw [D.key_none hk]
  · obtain ⟨-, hr⟩ := D.key_some hk
    simp only [tG, Option.getD_some]; rw [← hr]; exact (D.ref_spec hRs).2.1

lemma tG_le_T {G : Option ℕ} (hG : G ∈ D.grps) : D.tG G ≤ C.T :=
  (D.tG_le_fail (D.firstR_mem hG)).trans (D.fail_le _)

lemma sG_lt_tG {G : Option ℕ} (hG : G ∈ D.grps) : D.sG G < D.tG G :=
  lt_of_lt_of_le (D.st_lt _ (D.mem_iff.1 (D.firstR_mem hG)).1) (D.le_tG (D.firstR_mem hG))

lemma some_mem_Rs {t : ℕ} (hG : some t ∈ D.grps) : t ∈ D.Rs := by
  obtain ⟨R, hR, hk⟩ := mem_image.1 hG
  obtain ⟨-, hr⟩ := D.key_some hk
  rw [← hr]; exact (D.ref_spec hR).1

lemma nextR_le {t t' : ℕ} (ht' : t' ∈ D.Rs) (h : t < t') : D.nextR t ≤ t' := by
  classical
  have hne : (D.Rs.filter (t < ·)).Nonempty := ⟨t', mem_filter.2 ⟨ht', h⟩⟩
  unfold nextR; rw [dif_pos hne]; exact min'_le _ _ (mem_filter.2 ⟨ht', h⟩)

lemma nextR_spec {t : ℕ} (ht : t ≤ C.T) : t ≤ D.nextR t ∧ D.nextR t ≤ C.T ∧
    ((∀ t' ∈ D.Rs, ¬ t < t') ∨ (D.nextR t ∈ D.Rs ∧ t < D.nextR t)) := by
  classical
  unfold nextR
  split_ifs with hne
  · have hm := mem_filter.1 (min'_mem _ hne)
    exact ⟨hm.2.le, D.le_T _ hm.1, Or.inr hm⟩
  · refine ⟨ht, le_rfl, Or.inl fun t' ht' hlt => hne ⟨t', mem_filter.2 ⟨ht', hlt⟩⟩⟩

lemma fail_lt_uG {G : Option ℕ} {R : ℕ} (hR : R ∈ D.mem G) (hT : D.fail R < C.T) : D.fail R < D.uG G := by
  have hRR := D.mem_iff.1 hR
  have hG : G = some (D.ref R) := by rw [← hRR.2]; unfold key; rw [if_pos hT]
  have htG : D.tG G = D.ref R := by rw [hG]; rfl
  obtain ⟨hrR, hrf, -, hmax⟩ := D.ref_spec hRR.1
  unfold uG; rw [htG]
  rcases (D.nextR_spec (hrf.trans (D.fail_le R))).2.2 with h | ⟨h1, h2⟩
  · unfold nextR
    rw [dif_neg (by rintro ⟨t', ht'⟩; exact h t' (mem_filter.1 ht').1 (mem_filter.1 ht').2)]
    exact hT
  · by_contra hc; push Not at hc; have := hmax _ h1 hc; omega

lemma tG_le_uG {G : Option ℕ} (hG : G ∈ D.grps) : D.tG G ≤ D.uG G ∧ D.uG G ≤ C.T := by
  obtain ⟨h1, h2, -⟩ := D.nextR_spec (D.tG_le_T hG)
  exact ⟨h1, h2⟩

/-! #### Overlap (n⁵ Lemma 4.1) -/

/-- Two resets cannot share the anchor of the earlier failure. -/
lemma no_shared {R1 R2 : ℕ} (hT : D.fail R1 < C.T) (hs : D.st R2 ≤ D.fail R1)
    (hlt : D.fail R1 < D.fail R2) : D.anc R1 ∉ D.K R2 :=
  fun hm => D.valid_of_lt hs hlt _ hm (D.anc_fail hT)

lemma sep_core {R1 R2 t1 : ℕ} (hR1 : R1 ∈ D.Rs) (hR2 : R2 ∈ D.Rs) (hk1 : D.key R1 = some t1)
    (hst : D.st R2 < t1) (hord : D.key R2 = none ∨ ∃ t2, D.key R2 = some t2 ∧ t1 < t2) : D.anc R1 ≠ D.anc R2 := by
  obtain ⟨hT1, hr1⟩ := D.key_some hk1
  obtain ⟨-, hrf1, -, hmax1⟩ := D.ref_spec hR1
  have hf12 : D.fail R1 < D.fail R2 := by
    rcases hord with hk2 | ⟨t2, hk2, ht12⟩
    · rw [D.key_none hk2]; exact hT1
    · obtain ⟨-, hr2⟩ := D.key_some hk2
      obtain ⟨hrR2, hrf2, -, -⟩ := D.ref_spec hR2
      rw [hr2] at hrR2 hrf2
      have : D.fail R1 < t2 := by
        by_contra hc; push Not at hc; have := hmax1 t2 hrR2 hc; omega
      omega
  have hs : D.st R2 ≤ D.fail R1 := by omega
  intro he
  exact D.no_shared hT1 hs hf12 (he ▸ D.anc_mem hR2)

lemma sep_aux {G1 G2 : Option ℕ} (h1 : G1 ∈ D.grps) (h2 : G2 ∈ D.grps) (hG1 : G1 ≠ none)
    (hst : D.sG G2 < D.tG G1) (hord : G2 = none ∨ D.tG G1 < D.tG G2) :
    D.anc (D.firstR G1) ≠ D.anc (D.firstR G2) := by
  obtain ⟨hR1, hk1⟩ := D.mem_iff.1 (D.firstR_mem h1)
  obtain ⟨hR2, hk2⟩ := D.mem_iff.1 (D.firstR_mem h2)
  obtain ⟨t1, rfl⟩ := Option.ne_none_iff_exists'.1 hG1
  refine D.sep_core hR1 hR2 hk1 hst ?_
  rcases hord with rfl | hord
  · exact Or.inl hk2
  · rcases G2 with _ | t2
    · exact Or.inl hk2
    · exact Or.inr ⟨t2, hk2, hord⟩

/-- **Bounded overlap** (n⁵ Lemma 4.1): at most `|ι|` group intervals `[s_G, t_G)` contain a given time. -/
theorem overlap_le (t : ℕ) : (D.grps.filter fun G => D.sG G ≤ t ∧ t < D.tG G).card ≤ Fintype.card ι := by
  classical
  rw [← card_univ]
  refine card_le_card_of_injOn (fun G => D.anc (D.firstR G)) (fun _ _ => mem_coe.2 (mem_univ _)) ?_
  intro G1 hG1 G2 hG2 heq
  simp only [coe_filter, Set.mem_setOf_eq] at hG1 hG2
  by_contra hne
  rcases G1 with _ | t1 <;> rcases G2 with _ | t2
  · exact hne rfl
  · exact D.sep_aux hG2.1 hG1.1 (by simp) (by omega) (Or.inl rfl) heq.symm
  · exact D.sep_aux hG1.1 hG2.1 (by simp) (by omega) (Or.inl rfl) heq
  · have h12 : t1 ≠ t2 := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne h12 with h | h
    · exact D.sep_aux hG1.1 hG2.1 (by simp) (by omega) (Or.inr h) heq
    · exact D.sep_aux hG2.1 hG1.1 (by simp) (by omega) (Or.inr h) heq.symm

/-- The intervals `[t_G, u_G)` of the nonterminal groups are pairwise disjoint. -/
theorem overlap_lam (t : ℕ) :
    ((D.grps.filter fun G => G.isSome).filter fun G => D.tG G ≤ t ∧ t < D.uG G).card ≤ 1 := by
  classical
  refine card_le_one.2 fun G1 hG1 G2 hG2 => ?_
  simp only [mem_filter] at hG1 hG2
  obtain ⟨t1, rfl⟩ := Option.isSome_iff_exists.1 hG1.1.2
  obtain ⟨t2, rfl⟩ := Option.isSome_iff_exists.1 hG2.1.2
  by_contra hne
  have h12 : t1 ≠ t2 := fun h => hne (by rw [h])
  have hm1 := D.some_mem_Rs hG1.1.1
  have hm2 := D.some_mem_Rs hG2.1.1
  have e1 : D.tG (some t1) = t1 := rfl
  have e2 : D.tG (some t2) = t2 := rfl
  have u1 : D.uG (some t1) = D.nextR t1 := rfl
  have u2 : D.uG (some t2) = D.nextR t2 := rfl
  rw [e1, u1] at hG1; rw [e2, u2] at hG2
  rcases lt_or_gt_of_ne h12 with h | h
  · have := D.nextR_le hm2 h; omega
  · have := D.nextR_le hm1 h; omega


/-! #### The common height bound (n⁵ Lemma 4.2) -/

/-- `d_G = log₂(h_ℓ(s_G)/h_ℓ(t_G))`. -/
noncomputable def dG (G : Option ℕ) : ℝ := Real.logb 2 (C.ht (C.g (D.sG G) ℓ) / C.ht (C.g (D.tG G) ℓ))

/-- `λ_G = L(t_G) − L(u_G)`. -/
noncomputable def lamG (G : Option ℕ) : ℝ := C.L (D.tG G) - C.L (D.uG G)

/-- `log₂ M_G`: `1 + d_G + 2λ_G` for a nonterminal group, `X` for the terminal one. -/
noncomputable def logM : Option ℕ → ℝ
  | none => C.X
  | some t => 1 + D.dG (some t) + 2 * D.lamG (some t)

lemma dG_nonneg {G : Option ℕ} (hG : G ∈ D.grps) : 0 ≤ D.dG G :=
  C.logb_ratio_nonneg (D.sG_lt_tG hG).le (D.tG_le_T hG) ℓ

lemma lamG_nonneg {G : Option ℕ} (hG : G ∈ D.grps) : 0 ≤ D.lamG G := by
  have := D.tG_le_uG hG
  unfold lamG; linarith [C.L_anti this.1 this.2]

lemma logM_nonneg {G : Option ℕ} (hG : G ∈ D.grps) : 0 ≤ D.logM G := by
  rcases G with _ | t
  · exact C.X_nonneg
  · show 0 ≤ 1 + D.dG (some t) + 2 * D.lamG (some t)
    linarith [D.dG_nonneg hG, D.lamG_nonneg hG]

/-- The key estimate at the reference time: `log₂(h_ℓ(t_G)/h_i(t_G)) ≤ 1 + 2λ_G` for the anchor `i`. -/
lemma anchor_at_ref {t R : ℕ} (hR : R ∈ D.mem (some t)) :
    Real.logb 2 (C.ht (C.g t ℓ) / C.ht (C.g t (D.anc R))) ≤ 1 + 2 * D.lamG (some t) := by
  classical
  obtain ⟨hRs, hk⟩ := D.mem_iff.1 hR
  obtain ⟨hT, hr⟩ := D.key_some hk
  obtain ⟨htR, htf, hRt, -⟩ := D.ref_spec hRs
  rw [hr] at htR htf hRt
  set i := D.anc R with hi_def
  set f := D.fail R
  have hiK : i ∈ D.K R := D.anc_mem hRs
  have hiℓ : i ≠ ℓ := (D.K_low R hRs i hiK).1
  have hsR := D.st_lt R hRs
  have hu := D.fail_lt_uG hR hT
  have huT : D.uG (some t) ≤ C.T := (D.tG_le_uG (mem_image.2 ⟨R, hRs, hk⟩)).2
  have hut : D.uG (some t) = D.nextR t := rfl
  have hlam : D.lamG (some t) = C.L t - C.L (D.uG (some t)) := rfl
  obtain ⟨hfr_t, hlow_t⟩ := D.frozen_low hRs hiK t (by omega) htf
  obtain ⟨hfr_f, -⟩ := D.frozen_low hRs hiK f (by omega) le_rfl
  have hlam0 : 0 ≤ D.lamG (some t) := by rw [hlam]; linarith [C.L_anti (show t ≤ D.uG (some t) by omega) huT]
  have hfail := D.anc_fail hT
  by_cases hch : C.g (f + 1) i ≠ C.g f i
  · -- the anchor changes: the causal chain from `t`
    have hc := C.causalW (t₀ := t) huT
    set S : Finset ι := univ.filter fun k => C.bin (C.g t k) < C.bin (C.g t ℓ)
    have hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ C.Pos (C.g t a) (C.g t b) := by
      intro a ha b hb hab
      exact D.clean t htR a b hab (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have htT : t ≤ C.T := by omega
    have hout : ∀ k ∉ S, C.ht (C.g t ℓ) / 2 ≤ C.ht (C.g t k) := by
      intro k hk
      have hb : C.bin (C.g t ℓ) ≤ C.bin (C.g t k) := by
        by_contra hc; push Not at hc; exact hk (mem_filter.2 ⟨mem_univ _, hc⟩)
      have := C.bin_half t htT t htT ℓ k hb
      linarith
    have := causal_chain_N hc S hS (C.ht (C.g t ℓ)) (C.ht_pos htT ℓ) hout i (mem_filter.2 ⟨mem_univ _, hlow_t⟩)
      ⟨f, htf, by omega, hch⟩ C.hmin C.hmin_pos
    rw [hlam]; exact this
  · -- the tracked root crosses the anchor's bin
    push Not at hch
    have hbin : C.bin (C.g (f + 1) ℓ) ≤ C.bin (C.g (f + 1) i) := by
      rcases hfail with h | h
      · exact absurd hch h
      · exact h
    have hf1T : f + 1 ≤ C.T := by omega
    have hhalf := C.bin_half _ hf1T _ hf1T ℓ i hbin
    rw [hch, hfr_f, ← hfr_t] at hhalf
    have hpℓ := C.ht_pos hf1T ℓ
    have hpi := C.ht_pos (show t ≤ C.T by omega) i
    have hptℓ := C.ht_pos (show t ≤ C.T by omega) ℓ
    have h1 : C.ht (C.g t ℓ) / C.ht (C.g t i) ≤ 2 * (C.ht (C.g t ℓ) / C.ht (C.g (f + 1) ℓ)) := by
      rw [div_le_iff₀ hpi]
      calc C.ht (C.g t ℓ) = C.ht (C.g t ℓ) / C.ht (C.g (f + 1) ℓ) * C.ht (C.g (f + 1) ℓ) := by field_simp
        _ ≤ C.ht (C.g t ℓ) / C.ht (C.g (f + 1) ℓ) * (2 * C.ht (C.g t i)) := by
            gcongr
        _ = 2 * (C.ht (C.g t ℓ) / C.ht (C.g (f + 1) ℓ)) * C.ht (C.g t i) := by ring
    have h2 := Real.logb_le_logb_of_le one_lt_two (div_pos hptℓ hpi) h1
    rw [Real.logb_mul (by norm_num) (div_pos hptℓ hpℓ).ne', Real.logb_self_eq_one one_lt_two] at h2
    have h3 := C.L_drop (show t ≤ f + 1 by omega) hf1T ℓ
    have h4 := C.L_anti (show f + 1 ≤ D.uG (some t) by omega) huT
    rw [hlam] at hlam0 ⊢
    linarith

/-- **The common height bound** (n⁵ Lemma 4.2, (4.1) and (4.3)): for every reset `R` of a group `G`,
`log₂(H_G / h(γ_{i_R}(s_R))) ≤ log₂ M_G`. -/
theorem anchor_ratio {G : Option ℕ} {R : ℕ} (hG : G ∈ D.grps) (hR : R ∈ D.mem G) :
    Real.logb 2 (C.ht (C.g (D.sG G) ℓ) / C.ht (C.g (D.st R) (D.anc R))) ≤ D.logM G := by
  obtain ⟨hRs, hk⟩ := D.mem_iff.1 hR
  have hiK : D.anc R ∈ D.K R := D.anc_mem hRs
  have hsT : D.sG G ≤ C.T := (D.sG_lt_tG hG).le.trans (D.tG_le_T hG)
  have hstT : D.st R ≤ C.T := (D.st_lt R hRs).le.trans (D.le_T R hRs)
  have hpi := C.ht_pos hstT (D.anc R)
  have hps := C.ht_pos hsT ℓ
  rcases G with _ | t
  · -- terminal group: `M_G = H₀ / h_min`
    show _ ≤ C.X
    refine Real.logb_le_logb_of_le one_lt_two (div_pos hps hpi) ?_
    calc C.ht (C.g (D.sG none) ℓ) / C.ht (C.g (D.st R) (D.anc R))
        ≤ C.H0 / C.ht (C.g (D.st R) (D.anc R)) :=
          div_le_div_of_nonneg_right ((C.ht_anti (zero_le _) hsT ℓ).trans (C.H0_ge ℓ)) hpi.le
      _ ≤ C.H0 / C.hmin := div_le_div_of_nonneg_left (C.hmin_pos.le.trans C.hmin_H0) C.hmin_pos (C.hmin_le _ hstT _)
  · show _ ≤ 1 + D.dG (some t) + 2 * D.lamG (some t)
    obtain ⟨hT, hr⟩ := D.key_some hk
    obtain ⟨-, htf, hRt, -⟩ := D.ref_spec hRs
    rw [hr] at htf hRt
    have htT : t ≤ C.T := htf.trans (D.fail_le R)
    obtain ⟨hfr, -⟩ := D.frozen_low hRs hiK t (by have := D.st_lt R hRs; omega) htf
    rw [← hfr]
    have hkey := D.anchor_at_ref hR
    have htG : D.tG (some t) = t := rfl
    have hd : D.dG (some t) = Real.logb 2 (C.ht (C.g (D.sG (some t)) ℓ) / C.ht (C.g t ℓ)) := by
      unfold dG; rw [htG]
    have hpt := C.ht_pos htT ℓ
    have hpit := C.ht_pos htT (D.anc R)
    have : C.ht (C.g (D.sG (some t)) ℓ) / C.ht (C.g t (D.anc R)) =
        C.ht (C.g (D.sG (some t)) ℓ) / C.ht (C.g t ℓ) * (C.ht (C.g t ℓ) / C.ht (C.g t (D.anc R))) := by
      field_simp
    rw [this, Real.logb_mul (div_pos hps hpt).ne' (div_pos hpt hpit).ne', ← hd]
    linarith

/-! #### The sums (n⁵ (4.5)–(4.7)) -/

/-- **Bounded-overlap telescoping over the groups**: for `f` nonincreasing,
`Σ_G (f(s_G) − f(t_G)) ≤ |ι| (f 0 − f T)` (gives `Σ d_G` and Lemma 4.3 `Σ q_G`). -/
theorem sum_overlap (f : ℕ → ℝ) (hf : ∀ t, f (t + 1) ≤ f t) :
    ∑ G ∈ D.grps, (f (D.sG G) - f (D.tG G)) ≤ Fintype.card ι * (f 0 - f C.T) :=
  overlap_telescope D.grps D.sG D.tG f (fun _ hG => (D.sG_lt_tG hG).le) (fun _ hG => D.tG_le_T hG) hf
    (fun t _ => D.overlap_le t)

theorem sum_dG : ∑ G ∈ D.grps, D.dG G ≤ Fintype.card ι * (C.fpos ℓ 0 - C.fpos ℓ C.T) := by
  refine le_trans (le_of_eq (sum_congr rfl fun G hG => ?_)) (D.sum_overlap (C.fpos ℓ) (C.fpos_anti ℓ))
  exact (C.fpos_sub (D.tG_le_T hG) (D.sG_lt_tG hG).le ℓ).symm

theorem sum_lamG : ∑ G ∈ D.grps.filter (fun G => G.isSome), D.lamG G ≤ C.L 0 - C.L C.T := by
  classical
  have h := overlap_telescope (D.grps.filter fun G => G.isSome) D.tG D.uG C.Lc
    (fun G hG => (D.tG_le_uG (mem_filter.1 hG).1).1) (fun G hG => (D.tG_le_uG (mem_filter.1 hG).1).2)
    C.Lc_anti (fun t _ => D.overlap_lam t)
  have e : ∀ G ∈ D.grps.filter (fun G => G.isSome), C.Lc (D.tG G) - C.Lc (D.uG G) = D.lamG G := by
    intro G hG
    have h1 := D.tG_le_uG (mem_filter.1 hG).1
    unfold RunCore.Lc lamG
    rw [min_eq_left (h1.1.trans h1.2), min_eq_left h1.2]
  rw [sum_congr rfl e] at h
  unfold RunCore.Lc at h
  simpa using h

/-- **The summed height bounds of one position** (n⁵ (4.2) before summing over `ℓ`). -/
theorem sum_logM : ∑ G ∈ D.grps, D.logM G ≤
    D.grps.card + Fintype.card ι * (C.fpos ℓ 0 - C.fpos ℓ C.T) + 2 * (C.L 0 - C.L C.T) + C.X := by
  classical
  rw [← sum_filter_add_sum_filter_not D.grps (fun G => G.isSome)]
  have h1 : ∑ G ∈ D.grps.filter (fun G => G.isSome), D.logM G =
      ∑ G ∈ D.grps.filter (fun G => G.isSome), (1 + D.dG G + 2 * D.lamG G) := by
    refine sum_congr rfl fun G hG => ?_
    obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hG).2
    rfl
  have h2 : ∑ G ∈ D.grps.filter (fun G => ¬ G.isSome), D.logM G ≤ C.X := by
    have hsub : D.grps.filter (fun G => ¬ G.isSome) ⊆ {none} := by
      intro G hG
      have := (mem_filter.1 hG).2
      rw [mem_singleton]; simpa using this
    calc ∑ G ∈ D.grps.filter (fun G => ¬ G.isSome), D.logM G ≤ ∑ G ∈ ({none} : Finset (Option ℕ)), D.logM G :=
          sum_le_sum_of_subset_of_nonneg hsub fun G hG _ => by rw [mem_singleton.1 hG]; exact C.X_nonneg
      _ = C.X := by simp [logM]
  have h3 : ∑ G ∈ D.grps.filter (fun G => G.isSome), D.dG G ≤ ∑ G ∈ D.grps, D.dG G :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun G hG _ => D.dG_nonneg hG
  have h4 : ((D.grps.filter fun G => G.isSome).card : ℝ) ≤ D.grps.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  rw [h1, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum]
  linarith [D.sum_dG, D.sum_lamG]

/-! #### Segments (n⁵ Lemma 5.1) -/

open Classical in
/-- The segment index of a reset: the number of exceptional steps of `ℓ` before its phase. -/
noncomputable def segIdx (Ex : Finset ℕ) (R : ℕ) : ℕ := (Ex.filter (· < D.st R)).card

/-- The segments of a group (their indices). -/
noncomputable def segs (Ex : Finset ℕ) (G : Option ℕ) : Finset ℕ := (D.mem G).image (D.segIdx Ex)

lemma card_segs (Ex : Finset ℕ) {G : Option ℕ} (hG : G ∈ D.grps) :
    (D.segs Ex G).card ≤ (Ex.filter fun x => D.sG G ≤ x ∧ x < D.tG G).card + 1 := by
  classical
  set c : ℕ → ℕ := fun τ => (Ex.filter (· < τ)).card with hc
  have hmono : ∀ a b, a ≤ b → c a ≤ c b := fun a b hab =>
    card_le_card fun x hx => by
      simp only [mem_filter] at hx ⊢; exact ⟨hx.1, lt_of_lt_of_le hx.2 hab⟩
  have hsplit : c (D.tG G) = c (D.sG G) + (Ex.filter fun x => D.sG G ≤ x ∧ x < D.tG G).card := by
    simp only [hc]
    rw [← card_union_of_disjoint]
    · congr 1; ext x; simp only [mem_filter, mem_union]
      have := (D.sG_lt_tG hG).le
      constructor
      · rintro ⟨hx, hlt⟩; by_cases h : x < D.sG G
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega, hlt⟩
      · rintro (⟨hx, h⟩ | ⟨hx, -, h⟩) <;> exact ⟨hx, by omega⟩
    · rw [disjoint_filter]; intro x _ h1 h2; omega
  have hsub : D.segs Ex G ⊆ Icc (c (D.sG G)) (c (D.tG G)) := by
    intro k hk
    obtain ⟨R, hR, rfl⟩ := mem_image.1 hk
    have hRs := (D.mem_iff.1 hR).1
    rw [mem_Icc]
    exact ⟨hmono _ _ (D.sG_le hG hR), hmono _ _ ((D.st_lt R hRs).le.trans (D.le_tG hR))⟩
  have := card_le_card hsub
  rw [Nat.card_Icc] at this
  omega

/-- **The segment count of one position**: `Σ_G #segments ≤ #groups + |ι| |Ex|`. -/
theorem sum_segs (Ex : Finset ℕ) : ∑ G ∈ D.grps, (D.segs Ex G).card ≤ D.grps.card + Fintype.card ι * Ex.card := by
  classical
  calc ∑ G ∈ D.grps, (D.segs Ex G).card
      ≤ ∑ G ∈ D.grps, ((Ex.filter fun x => D.sG G ≤ x ∧ x < D.tG G).card + 1) :=
        sum_le_sum fun G hG => D.card_segs Ex hG
    _ = D.grps.card + ∑ x ∈ Ex, (D.grps.filter fun G => D.sG G ≤ x ∧ x < D.tG G).card := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, add_comm]
        congr 1
        simp only [card_filter]
        exact sum_comm
    _ ≤ D.grps.card + ∑ _x ∈ Ex, Fintype.card ι := by
        gcongr with x hx; exact D.overlap_le x
    _ = D.grps.card + Fintype.card ι * Ex.card := by rw [sum_const, smul_eq_mul, mul_comm]

end Resets


/-! ### Segments as `SegHyp` instances (n⁵ Lemma 5.2) -/

/-- The chronological enumeration of a finite set of times. -/
noncomputable def enum (A : Finset ℕ) (a : ℕ) : ℕ := if h : a < A.card then A.orderEmbOfFin rfl ⟨a, h⟩ else 0

lemma enum_mem {A : Finset ℕ} {a : ℕ} (h : a < A.card) : enum A a ∈ A := by
  unfold enum; rw [dif_pos h]; exact orderEmbOfFin_mem _ _ _

lemma enum_lt {A : Finset ℕ} {a b : ℕ} (hab : a < b) (hb : b < A.card) : enum A a < enum A b := by
  unfold enum; rw [dif_pos (by omega), dif_pos hb]
  exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.2 hab)

lemma enum_le {A : Finset ℕ} {a b : ℕ} (hab : a ≤ b) (hb : b < A.card) : enum A a ≤ enum A b := by
  rcases Nat.eq_or_lt_of_le hab with rfl | h
  · exact le_rfl
  · exact (enum_lt h hb).le

lemma enum_surj {A : Finset ℕ} {R : ℕ} (hR : R ∈ A) : ∃ a < A.card, enum A a = R := by
  have : R ∈ Set.range (A.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hR
  obtain ⟨⟨a, ha⟩, he⟩ := this
  exact ⟨a, ha, by unfold enum; rw [dif_pos ha]; exact he⟩

lemma enum_first {A : Finset ℕ} {R : ℕ} (hR : R ∈ A) : enum A 0 ≤ R := by
  obtain ⟨a, ha, rfl⟩ := enum_surj hR
  exact enum_le (zero_le a) ha

/-- In a BFS datum, the root has distance `0`. -/
lemma connData_root {κ : Type*} {G : Matrix κ κ ℤ} {K : Finset κ} {istar : κ} {d : κ → ℕ} {nb : κ → κ}
    (h : ConnData G K istar d nb) (hi : istar ∈ K) : d istar = 0 := by
  have key : ∀ k, ∀ i ∈ K, d i = k → ∃ j ∈ K, d j = 0 := by
    intro k
    induction k with
    | zero => exact fun i hi h0 => ⟨i, hi, h0⟩
    | succ k ih =>
      intro i hi hk
      obtain ⟨h1, -, h2, -⟩ := h.nbr i hi (by omega)
      exact ih _ h1 (by omega)
  obtain ⟨j, hj, h0⟩ := key _ istar hi rfl
  rw [← h.d0 j hj h0]; exact h0

variable {C : RunCore ι α} {ℓ : ι}

/-- The firing data of the tracked position `ℓ` (what `SegHyp` needs from the strategy): `fired x = some v` when
step `x` fires `ℓ` at `v` with amplitude `amp x`; `pr` is the pairing; `Ex` the exceptional steps modifying `ℓ`
(sign reversals, compressions). -/
structure SegData (C : RunCore ι α) (ℓ : ι) (D : Resets C ℓ) where
  pr : α → α → ℤ
  fired : ℕ → Option ι
  amp : ℕ → ℤ
  Ex : Finset ℕ
  Ex_lt : ∀ x ∈ Ex, x < C.T
  Ex_phase : ∀ R ∈ D.Rs, ∀ x ∈ Ex, ¬ (D.st R ≤ x ∧ x < R)
  amp_pos : ∀ x < C.T, ∀ v, fired x = some v → 0 < amp x
  fire_self : ∀ x < C.T, ∀ v, fired x = some v →
    amp x = pr (C.g x ℓ) (C.g x v) ∧ pr (C.g (x + 1) ℓ) (C.g (x + 1) v) = pr (C.g x ℓ) (C.g x v) - 2 * amp x
  other : ∀ x < C.T, x ∉ Ex → ∀ u, u ≠ ℓ → C.g (x + 1) u = C.g x u → C.bin (C.g x u) < C.bin (C.g x ℓ) →
    fired x ≠ some u → pr (C.g x ℓ) (C.g x u) ≤ pr (C.g (x + 1) ℓ) (C.g (x + 1) u)
  nbr : ∀ x < C.T, ∀ u v, fired x = some v → u ≠ ℓ → C.g (x + 1) u = C.g x u → pr (C.g x u) (C.g x v) ≤ -1 →
    pr (C.g x ℓ) (C.g x u) + amp x ≤ pr (C.g (x + 1) ℓ) (C.g (x + 1) u)
  fire_ht : ∀ x < C.T, ∀ v, fired x = some v → C.ht (C.g (x + 1) ℓ) + amp x * C.ht (C.g x v) ≤ C.ht (C.g x ℓ)
  pat_fired : ∀ R ∈ D.Rs, ∀ u ∈ D.K R, ∃ x, D.st R ≤ x ∧ x < R ∧ fired x = some u
  fair : ∀ R ∈ D.Rs, ∀ u, u ≠ ℓ → C.bin (C.g (D.st R) u) < C.bin (C.g (D.st R) ℓ) →
    0 < pr (C.g (D.st R) ℓ) (C.g (D.st R) u) →
    ∃ x, D.st R ≤ x ∧ x < R ∧ fired x = some u ∧ pr (C.g (D.st R) ℓ) (C.g (D.st R) u) ≤ amp x
  K_card : ∀ R ∈ D.Rs, (D.K R).card ≤ 10
  K_conn : ∀ R ∈ D.Rs, ∀ i ∈ D.K R, ∃ d nb, ConnData (fun u v => pr (C.g R u) (C.g R v)) (D.K R) i d nb

namespace SegData

variable {D : Resets C ℓ} (S : SegData C ℓ D)

/-- The pairing of the tracked root with position `u` at time `x`. -/
def p (x : ℕ) (u : ι) : ℤ := S.pr (C.g x ℓ) (C.g x u)

open Classical in
/-- The first exceptional step `≥ τ` (or `T`). -/
noncomputable def nextEx (τ : ℕ) : ℕ :=
  if h : (S.Ex.filter (τ ≤ ·)).Nonempty then (S.Ex.filter (τ ≤ ·)).min' h else C.T

lemma nextEx_le_T (τ : ℕ) : S.nextEx τ ≤ C.T := by
  classical
  unfold nextEx; split_ifs with h
  · exact (S.Ex_lt _ (mem_filter.1 (min'_mem _ h)).1).le
  · exact le_rfl

lemma not_mem_Ex {τ x : ℕ} (h1 : τ ≤ x) (h2 : x < S.nextEx τ) : x ∉ S.Ex := by
  classical
  intro hx
  have hne : (S.Ex.filter (τ ≤ ·)).Nonempty := ⟨x, mem_filter.2 ⟨hx, h1⟩⟩
  unfold nextEx at h2; rw [dif_pos hne] at h2
  exact absurd h2 (not_lt.2 (min'_le _ _ (mem_filter.2 ⟨hx, h1⟩)))

open Classical in
/-- The resets of segment `c` of group `G`. -/
noncomputable def seg (G : Option ℕ) (c : ℕ) : Finset ℕ := (D.mem G).filter fun R => D.segIdx S.Ex R = c

/-- The end of a segment: the reference time, or the next exceptional step. -/
noncomputable def Tseg (G : Option ℕ) (c : ℕ) : ℕ := min (D.tG G) (S.nextEx (D.st (enum (S.seg G c) 0)))

lemma seg_sub {G : Option ℕ} {c : ℕ} : S.seg G c ⊆ D.mem G := filter_subset _ _

lemma le_nextEx {G : Option ℕ} {c R₀ R : ℕ} (hR₀ : R₀ ∈ S.seg G c) (hR : R ∈ S.seg G c) (h : R₀ ≤ R) :
    R ≤ S.nextEx (D.st R₀) := by
  classical
  have hR₀' := mem_filter.1 hR₀
  have hR' := mem_filter.1 hR
  have hRs := (D.mem_iff.1 hR'.1).1
  have hR₀s := (D.mem_iff.1 hR₀'.1).1
  have hst : D.st R₀ ≤ D.st R := by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (D.st_lt _ hR₀s).le.trans (D.disj _ hR₀s _ hRs hlt)
  unfold nextEx
  split_ifs with hne
  · by_contra hc; push Not at hc
    set x := (S.Ex.filter (D.st R₀ ≤ ·)).min' hne
    have hx := mem_filter.1 (min'_mem _ hne)
    by_cases hxs : x < D.st R
    · -- one more exceptional step before `st R` than before `st R₀`
      have hsub : insert x (S.Ex.filter (· < D.st R₀)) ⊆ S.Ex.filter (· < D.st R) := by
        intro y hy
        rcases mem_insert.1 hy with rfl | hy
        · exact mem_filter.2 ⟨hx.1, hxs⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hy).1, by have := (mem_filter.1 hy).2; omega⟩
      have hcard := card_le_card hsub
      rw [card_insert_of_notMem (by simp only [mem_filter, not_and, not_lt]; exact fun _ => hx.2)] at hcard
      have e1 : D.segIdx S.Ex R₀ = c := hR₀'.2
      have e2 : D.segIdx S.Ex R = c := hR'.2
      unfold Resets.segIdx at e1 e2
      omega
    · exact S.Ex_phase R hRs x hx.1 ⟨by omega, hc⟩
  · exact D.le_T R hRs

lemma enum_seg {G : Option ℕ} {c a : ℕ} (ha : a < (S.seg G c).card) :
    enum (S.seg G c) a ∈ D.Rs ∧ enum (S.seg G c) a ∈ D.mem G :=
  ⟨(D.mem_iff.1 (S.seg_sub (enum_mem ha))).1, S.seg_sub (enum_mem ha)⟩

lemma le_Tseg {G : Option ℕ} {c a : ℕ} (ha : a < (S.seg G c).card) : enum (S.seg G c) a ≤ S.Tseg G c := by
  have h0 : 0 < (S.seg G c).card := by omega
  exact le_min (D.le_tG (S.enum_seg ha).2)
    (S.le_nextEx (enum_mem h0) (enum_mem ha) (enum_le (zero_le a) ha))

lemma Tseg_le_fail {G : Option ℕ} {c a : ℕ} (ha : a < (S.seg G c).card) :
    S.Tseg G c ≤ D.fail (enum (S.seg G c) a) :=
  (min_le_left _ _).trans (D.tG_le_fail (S.enum_seg ha).2)

/-- On a segment, before its end, a step is not exceptional. -/
lemma notEx_seg {G : Option ℕ} {c a x : ℕ} (ha : a < (S.seg G c).card) (h1 : D.st (enum (S.seg G c) a) ≤ x)
    (h2 : x < S.Tseg G c) : x ∉ S.Ex := by
  have h0 : 0 < (S.seg G c).card := by omega
  have hR0 := (S.enum_seg h0).1
  have hRa := (S.enum_seg ha).1
  have hst : D.st (enum (S.seg G c) 0) ≤ D.st (enum (S.seg G c) a) := by
    rcases Nat.eq_or_lt_of_le (zero_le a) with h | h
    · rw [← h]
    · exact (D.st_lt _ hR0).le.trans (D.disj _ hR0 _ hRa (enum_lt h ha))
  exact S.not_mem_Ex (hst.trans h1) (lt_of_lt_of_le h2 (min_le_right _ _))

open Classical in
/-- BFS distances in the pattern from the anchor. -/
noncomputable def cdist (R : ℕ) : ι → ℕ :=
  if h : ∃ d nb, ConnData (fun u v => S.pr (C.g R u) (C.g R v)) (D.K R) (D.anc R) d nb then Classical.choose h
  else fun _ => 0

open Classical in
/-- BFS predecessors in the pattern. -/
noncomputable def cnb (R : ℕ) : ι → ι :=
  if h : ∃ d nb, ConnData (fun u v => S.pr (C.g R u) (C.g R v)) (D.K R) (D.anc R) d nb then
    Classical.choose (Classical.choose_spec h) else id

lemma cconn {R : ℕ} (hR : R ∈ D.Rs) :
    ConnData (fun u v => S.pr (C.g R u) (C.g R v)) (D.K R) (D.anc R) (S.cdist R) (S.cnb R) := by
  classical
  have h := S.K_conn R hR _ (D.anc_mem hR)
  unfold cdist cnb; rw [dif_pos h, dif_pos h]
  exact Classical.choose_spec (Classical.choose_spec h)

/-- The integer height bound `M = ⌊M_G⌋`. -/
noncomputable def Mint (_ : SegData C ℓ D) (G : Option ℕ) : ℤ := ⌊(2 : ℝ) ^ D.logM G⌋

lemma ampSum_telescope {x₀ x₁ : ℕ} {i : ι} (h01 : x₀ ≤ x₁) (hx : x₁ ≤ C.T) (hhi : ∀ x, x₀ ≤ x → x < x₁ → C.ht (C.g x i) = C.ht (C.g x₀ i)) :
    (ampSum S.fired S.amp i x₀ x₁ : ℝ) * C.ht (C.g x₀ i) ≤ C.ht (C.g x₀ ℓ) - C.ht (C.g x₁ ℓ) := by
  have key : ∀ y, x₀ ≤ y → y ≤ x₁ →
      (ampSum S.fired S.amp i x₀ y : ℝ) * C.ht (C.g x₀ i) ≤ C.ht (C.g x₀ ℓ) - C.ht (C.g y ℓ) := by
    intro y hy hy1
    induction y, hy using Nat.le_induction with
    | base => simp [ampSum]
    | succ y hy ih =>
      have ih := ih (by omega)
      have hyT : y < C.T := by omega
      unfold ampSum at ih ⊢
      rw [sum_Ico_succ_top hy]
      push_cast
      by_cases hf : S.fired y = some i
      · rw [if_pos hf]
        have := S.fire_ht y hyT i hf
        rw [hhi y hy (by omega)] at this
        push_cast at ih ⊢
        nlinarith
      · rw [if_neg hf]
        have := C.ht_anti (Nat.le_succ y) (show y + 1 ≤ C.T by omega) ℓ
        push_cast at ih ⊢
        linarith
  exact key x₁ (by omega) le_rfl

/-- The anchor bound of a segment: `T_{i_R}` from the phase start to the segment end is `≤ ⌊M_G⌋`. -/
lemma anchor_seg {G : Option ℕ} {c a : ℕ} (hG : G ∈ D.grps) (ha : a < (S.seg G c).card) :
    ampSum S.fired S.amp (D.anc (enum (S.seg G c) a)) (D.st (enum (S.seg G c) a)) (S.Tseg G c) ≤ S.Mint G := by
  set R := enum (S.seg G c) a
  obtain ⟨hRs, hRm⟩ := S.enum_seg ha
  set i := D.anc R
  have hiK : i ∈ D.K R := D.anc_mem hRs
  have hTf := S.Tseg_le_fail ha
  have hRT := S.le_Tseg ha
  have hsR := D.st_lt R hRs
  have hTT : S.Tseg G c ≤ C.T := hTf.trans (D.fail_le R)
  have hfr : ∀ x, D.st R ≤ x → x < S.Tseg G c → C.ht (C.g x i) = C.ht (C.g (D.st R) i) := by
    intro x h1 h2; rw [(D.frozen_low hRs hiK x h1 (by omega)).1]
  have h1 := S.ampSum_telescope (x₀ := D.st R) (by omega) hTT hfr
  have hstT : D.st R ≤ C.T := by omega
  have hpi := C.ht_pos hstT i
  have hsGT : D.sG G ≤ C.T := (D.sG_lt_tG hG).le.trans (D.tG_le_T hG)
  have hle : C.ht (C.g (D.st R) ℓ) ≤ C.ht (C.g (D.sG G) ℓ) := C.ht_anti (D.sG_le hG hRm) hstT ℓ
  have hTpos := C.ht_pos hTT ℓ
  have hrat := D.anchor_ratio hG hRm
  rw [Real.logb_le_iff_le_rpow one_lt_two (div_pos (C.ht_pos hsGT ℓ) hpi)] at hrat
  unfold Mint
  rw [Int.le_floor]
  calc (ampSum S.fired S.amp i (D.st R) (S.Tseg G c) : ℝ)
      ≤ C.ht (C.g (D.sG G) ℓ) / C.ht (C.g (D.st R) i) := by
        rw [le_div_iff₀ hpi]; linarith
    _ ≤ (2 : ℝ) ^ D.logM G := hrat

/-- **The `SegHyp` instance of a segment.** -/
theorem segHyp {G : Option ℕ} (hG : G ∈ D.grps) (c : ℕ) :
    SegHyp (S.seg G c).card (fun a => D.st (enum (S.seg G c) a)) (enum (S.seg G c)) (S.Tseg G c) S.fired S.amp
      S.p (fun a => D.K (enum (S.seg G c) a)) (fun a => D.anc (enum (S.seg G c) a))
      (fun a => S.cdist (enum (S.seg G c) a)) (fun a => S.cnb (enum (S.seg G c) a)) (S.Mint G) := by
  have hTT : S.Tseg G c ≤ C.T := (min_le_left _ _).trans (D.tG_le_T hG)
  -- frozen pattern roots on a segment
  have hfz : ∀ a < (S.seg G c).card, ∀ u ∈ D.K (enum (S.seg G c) a), ∀ x, D.st (enum (S.seg G c) a) ≤ x → x ≤ S.Tseg G c →
      C.g x u = C.g (D.st (enum (S.seg G c) a)) u ∧ C.bin (C.g x u) < C.bin (C.g x ℓ) := fun a ha u hu x h1 h2 =>
    D.frozen_low (S.enum_seg ha).1 hu x h1 (h2.trans (S.Tseg_le_fail ha))
  refine
    { st := fun a ha => (D.st_lt _ (S.enum_seg ha).1).le
      ts := fun a ha => D.disj _ (S.enum_seg (by omega : a < (S.seg G c).card)).1 _ (S.enum_seg ha).1 (enum_lt (by omega) ha)
      tT := fun a ha => S.le_Tseg ha
      amp_pos := fun x hx u hf => S.amp_pos x (by omega) u hf
      self_fire := fun a ha u hu x h1 h2 hf => S.fire_self x (by omega) u hf
      other := fun a ha u hu x h1 h2 hf => ?_
      nbr := fun b hb v hv hd x h1 h2 hf => ?_
      pat_fired := fun a ha u hu => S.pat_fired _ (S.enum_seg ha).1 u hu
      fair := fun c' hc a hac u hu hpos => ?_
      anc_mem := fun b hb => D.anc_mem (S.enum_seg hb).1
      dist_anc := fun b hb => connData_root (S.cconn (S.enum_seg hb).1) (D.anc_mem (S.enum_seg hb).1)
      dist0 := fun b hb v hv h0 => (S.cconn (S.enum_seg hb).1).d0 v hv h0
      dist_le := fun b hb v hv => ?_
      nb_mem := fun b hb v hv hd => ?_
      anchor := fun b hb => S.anchor_seg hG hb }
  · -- other operations
    have hRs := (S.enum_seg ha).1
    obtain ⟨e1, hlow⟩ := hfz a ha u hu x (by omega) (by omega)
    obtain ⟨e2, -⟩ := hfz a ha u hu (x + 1) (by omega) (by omega)
    exact S.other x (by omega) (S.notEx_seg ha h1 h2) u (D.K_low _ hRs u hu).1 (e2.trans e1.symm) hlow hf
  · -- neighbours
    have hRs := (S.enum_seg hb).1
    obtain ⟨hnbK, -, -, hG1⟩ := (S.cconn hRs).nbr v hv hd
    set w := S.cnb (enum (S.seg G c) b) v
    have hRT : enum (S.seg G c) b ≤ S.Tseg G c := S.le_Tseg hb
    have hsR : D.st (enum (S.seg G c) b) < enum (S.seg G c) b := D.st_lt _ hRs
    obtain ⟨e1, -⟩ := hfz b hb w hnbK x (by omega) (by omega)
    obtain ⟨e2, -⟩ := hfz b hb w hnbK (x + 1) (by omega) (by omega)
    obtain ⟨e3, -⟩ := hfz b hb v hv x (by omega) (by omega)
    obtain ⟨e4, -⟩ := hfz b hb w hnbK (enum (S.seg G c) b) (by omega) hRT
    obtain ⟨e5, -⟩ := hfz b hb v hv (enum (S.seg G c) b) (by omega) hRT
    have hpr : S.pr (C.g x w) (C.g x v) ≤ -1 := by
      rw [e1, e3, ← e4, ← e5]; exact hG1
    exact S.nbr x (by omega) w v hf (D.K_low _ hRs w hnbK).1 (e2.trans e1.symm) hpr
  · -- fairness
    have hRc := (S.enum_seg hc).1
    have hRa := (S.enum_seg (by omega : a < (S.seg G c).card)).1
    have hst : D.st (enum (S.seg G c) a) ≤ D.st (enum (S.seg G c) c') := by
      rcases Nat.eq_or_lt_of_le hac with h | h
      · rw [h]
      · exact (D.st_lt _ hRa).le.trans (D.disj _ hRa _ hRc (enum_lt h hc))
    have hcT : D.st (enum (S.seg G c) c') ≤ S.Tseg G c := (D.st_lt _ hRc).le.trans (S.le_Tseg hc)
    obtain ⟨-, hlow⟩ := hfz a (by omega) u hu _ hst hcT
    exact S.fair _ hRc u (D.K_low _ hRa u hu).1 hlow hpos
  · have hRs := (S.enum_seg hb).1
    have := (S.cconn hRs).dR v hv
    have := S.K_card _ hRs
    omega
  · obtain ⟨h1, -, h2, -⟩ := (S.cconn (S.enum_seg hb).1).nbr v hv hd
    exact ⟨h1, h2⟩

/-- **Bad resets per segment** (n⁵ Lemma 5.2): at most `10|ι| + 10` resets of a segment have a pattern member
with phase amplitude `> 4⁹ ⌊M_G⌋`. -/
theorem seg_bad {G : Option ℕ} (hG : G ∈ D.grps) (c : ℕ) :
    ((S.seg G c).filter fun R => ∃ v ∈ D.K R, 4 ^ 9 * S.Mint G < ampSum S.fired S.amp v (D.st R) R).card ≤
      10 * Fintype.card ι + 10 := by
  classical
  have hc := cert_count (S.segHyp hG c) (Int.floor_nonneg.2 (by positivity))
  refine le_trans (card_le_card ?_) ((card_image_le (f := enum (S.seg G c))).trans hc)
  intro R hR
  obtain ⟨hRA, v, hv, hlt⟩ := by simpa only [mem_filter] using hR
  obtain ⟨a, ha, rfl⟩ := enum_surj hRA
  exact mem_image.2 ⟨a, mem_filter.2 ⟨mem_range.2 ha, v, hv, hlt⟩, rfl⟩

end SegData

end QuiverMutation.LinN
