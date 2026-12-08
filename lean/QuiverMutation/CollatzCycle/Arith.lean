import QuiverMutation.Collatz.Map

/-!
# The arithmetic of the 16-state Collatz-cycle machine

The machine of `CollatzCycle/Machine.lean` (Mira-Cult/math, adapted from C. Reams) runs through "rounds"
`(M, v)`: a candidate maximum `M` and the current value `v` of the shortcut orbit of `M`. This file is the purely
arithmetic part of the proof (our own; the round structure and the least-cycle-maximum idea follow the README of
Mira-Cult/math and Reams's weak-Collatz construction).

* `sc`: the shortcut Collatz map `T(n) = n / 2` (even `n`), `(3 n + 1) / 2` (odd `n`);
* `mstep : Option (ℕ × ℕ) → Option (Option (ℕ × ℕ))`, one round step: `(M, 1) ↦ (M+1, M+1)`; for `v ≠ 1`,
  `(M, v) ↦ (M, T v)` if `T v < M`, *halt* (`none`) if `T v = M`, `(M+1, M+1)` if `T v > M`;
* **`mstep_dom_iff : (eval mstep (some (2, 2))).Dom ↔ ShortcutCycle`**, where
  `ShortcutCycle := ∃ n k, 3 ≤ n ∧ 0 < k ∧ T^[k] n = n`;
* **`shortcutCycle_iff : ShortcutCycle ↔ NontrivialCollatzCycle`**, where
  `NontrivialCollatzCycle := ∃ n k, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4` (`Collatz.collatz`).
-/

namespace CollatzCycle

open Collatz

/-- The shortcut Collatz map `T(n) = n / 2` for even `n` and `(3 n + 1) / 2` for odd `n`. -/
def sc (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem sc_even {n : ℕ} (h : n % 2 = 0) : sc n = n / 2 := if_pos h

theorem sc_odd {n : ℕ} (h : n % 2 = 1) : sc n = (3 * n + 1) / 2 := if_neg (by omega)

theorem sc_pos {n : ℕ} (h : 0 < n) : 0 < sc n := by
  unfold sc; split_ifs <;> omega

theorem sc_iterate_pos {n : ℕ} (h : 0 < n) (i : ℕ) : 0 < sc^[i] n := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact sc_pos ih

/-- The shortcut orbit of `1` is `1, 2, 1, 2, …`. -/
theorem sc_iterate_one (r : ℕ) : sc^[r] 1 ≤ 2 := by
  have : ∀ r, sc^[r] 1 = 1 ∨ sc^[r] 1 = 2 := by
    intro r
    induction r with
    | zero => left; rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h] <;> decide
  rcases this r with h | h <;> omega

/-- The ordinary orbit of `1` is `1, 4, 2, 1, …`. -/
theorem collatz_iterate_one (r : ℕ) : collatz^[r] 1 = 1 ∨ collatz^[r] 1 = 2 ∨ collatz^[r] 1 = 4 := by
  induction r with
  | zero => left; rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

/-- A nontrivial shortcut cycle: a periodic point `n ≥ 3` of `T` (the only cycle of `T` on `{1, 2}` is
`{1, 2}`). -/
def ShortcutCycle : Prop := ∃ n k : ℕ, 3 ≤ n ∧ 0 < k ∧ sc^[k] n = n

/-- **A nontrivial positive cycle of the Collatz map**: a positive `n ∉ {1, 2, 4}` with `collatz^[k] n = n`
for some `k > 0`. -/
def NontrivialCollatzCycle : Prop :=
  ∃ n k : ℕ, 0 < n ∧ 0 < k ∧ collatz^[k] n = n ∧ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4

/-! ### Rounds -/

/-- One round step of the machine, on `(M, v)` (`none` = halted). -/
def mstep : Option (ℕ × ℕ) → Option (Option (ℕ × ℕ))
  | none => none
  | some (M, v) =>
    if v = 1 then some (some (M + 1, M + 1))
    else if sc v < M then some (some (M, sc v))
    else if sc v = M then some none
    else some (some (M + 1, M + 1))

theorem mstep_some_ne_none (p : ℕ × ℕ) : mstep (some p) ≠ none := by
  obtain ⟨M, v⟩ := p
  simp only [mstep]
  split_ifs <;> simp

/-- The invariant of the reachable rounds: `v = T^j M` with the values `T^i M`, `0 < i ≤ j`, below `M` and the
values `T^i M`, `i < j`, different from `1`; once halted, a nontrivial cycle exists. -/
def Inv : Option (ℕ × ℕ) → Prop
  | none => ShortcutCycle
  | some (M, v) => 2 ≤ M ∧ ∃ j, sc^[j] M = v ∧ (∀ i, 0 < i → i ≤ j → sc^[i] M < M) ∧
      ∀ i, i < j → sc^[i] M ≠ 1

theorem inv_step {a b : Option (ℕ × ℕ)} (h : b ∈ mstep a) (ha : Inv a) : Inv b := by
  rcases a with _ | ⟨M, v⟩
  · cases h
  obtain ⟨hM, j, hj, hlt, hne⟩ := ha
  simp only [mstep] at h
  split_ifs at h with h1 h2 h3
  · cases h
    exact ⟨by omega, 0, rfl, fun i hi hij => by omega, fun i hi => by omega⟩
  · cases h
    refine ⟨hM, j + 1, by rw [Function.iterate_succ_apply', hj], fun i hi hij => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge i (j + 1) with h | h
      · exact hlt i hi (by omega)
      · rw [show i = j + 1 by omega, Function.iterate_succ_apply', hj]; exact h2
    · rcases Nat.lt_or_ge i j with h | h
      · exact hne i h
      · rw [show i = j by omega, hj]; exact h1
  · cases h
    refine ⟨M, j + 1, ?_, by omega, by rw [Function.iterate_succ_apply', hj]; exact h3⟩
    by_contra hM3
    have hM2 : M = 2 := by omega
    subst hM2
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      simp only [Function.iterate_zero, id_eq] at hj
      subst hj
      revert h3; decide
    · have h1' : sc^[1] 2 = 1 := by decide
      rcases Nat.lt_or_ge 1 j with hj1 | hj1
      · exact hne 1 hj1 h1'
      · rw [show j = 1 by omega, h1'] at hj
        exact h1 hj.symm
  · cases h
    exact ⟨by omega, 0, rfl, fun i hi hij => by omega, fun i hi => by omega⟩

/-- **Halting rounds give a nontrivial cycle.** -/
theorem shortcutCycle_of_dom (h : (StateTransition.eval mstep (some (2, 2))).Dom) : ShortcutCycle := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.1 h
  obtain ⟨hr, hn⟩ := StateTransition.mem_eval.1 hb
  have hinv : ∀ b, StateTransition.Reaches mstep (some (2, 2)) b → Inv b := by
    intro b hr
    induction hr with
    | refl => exact ⟨le_refl _, 0, rfl, fun i hi hij => by omega, fun i hi => by omega⟩
    | tail _ hstep ih => exact inv_step hstep ih
  replace hinv := hinv b hr
  rcases b with _ | p
  · exact hinv
  · exact absurd hn (mstep_some_ne_none p)

/-! ### Cycles make the rounds halt (least cycle maximum) -/

/-- `m ≥ 3` is periodic and the maximum of its orbit. -/
def IsMaxCyc (m : ℕ) : Prop := 3 ≤ m ∧ (∃ k, 0 < k ∧ sc^[k] m = m) ∧ ∀ i, sc^[i] m ≤ m

theorem iterate_mod {n k : ℕ} (hc : sc^[k] n = n) (i : ℕ) : sc^[i] n = sc^[i % k] n :=
  (Function.IsPeriodicPt.iterate_mod_apply (f := sc) (x := n) hc i).symm

/-- The maximum of a nontrivial cycle. -/
theorem exists_maxCyc {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) (hc : sc^[k] n = n) :
    ∃ i, IsMaxCyc (sc^[i] n) := by
  set S := (Finset.range k).image (fun i => sc^[i] n) with hS
  have hne : S.Nonempty := ⟨n, Finset.mem_image.2 ⟨0, Finset.mem_range.2 hk, rfl⟩⟩
  obtain ⟨i₀, hi₀, hm⟩ := Finset.mem_image.1 (S.max'_mem hne)
  have hle : ∀ j, sc^[j] n ≤ S.max' hne := fun j => by
    rw [iterate_mod hc j]
    exact S.le_max' _ (Finset.mem_image.2 ⟨j % k, Finset.mem_range.2 (Nat.mod_lt _ hk), rfl⟩)
  refine ⟨i₀, ?_, ⟨k, hk, ?_⟩, fun i => ?_⟩
  · rw [hm]; exact le_trans hn (hle 0)
  · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hc]
  · rw [← Function.iterate_add_apply, hm]; exact hle _

/-- Inside a round: as long as the orbit avoids `1` and stays below `M`, the rounds follow it. -/
theorem walk (M j : ℕ) (h1 : ∀ i, i < j → sc^[i] M ≠ 1) (h2 : ∀ i, 0 < i → i ≤ j → sc^[i] M < M) :
    StateTransition.Reaches mstep (some (M, M)) (some (M, sc^[j] M)) := by
  induction j with
  | zero => exact Relation.ReflTransGen.refl
  | succ j ih =>
    refine (ih (fun i hi => h1 i (by omega)) (fun i hi hij => h2 i hi (by omega))).tail ?_
    have hv : sc^[j] M ≠ 1 := h1 j (by omega)
    have hlt : sc (sc^[j] M) < M := by
      rw [← Function.iterate_succ_apply' sc j M]; exact h2 (j + 1) (by omega) le_rfl
    show _ ∈ mstep _
    simp only [mstep, hv, hlt, if_false, if_true, Function.iterate_succ_apply']
    rfl

theorem mstep_up {M v : ℕ} (h : v = 1 ∨ M < sc v) : some (some (M + 1, M + 1)) = mstep (some (M, v)) := by
  simp only [mstep]
  rcases h with h | h
  · simp [h]
  · split_ifs <;> first | rfl | omega

/-- A round `M` below the least cycle maximum ends by moving to `M + 1`. -/
theorem round_lt {m M : ℕ} (hmin : ∀ m', m' < m → ¬IsMaxCyc m') (hM : 2 ≤ M) (hMm : M < m) :
    StateTransition.Reaches mstep (some (M, M)) (some (M + 1, M + 1)) := by
  have hpos : ∀ i, 0 < sc^[i] M := sc_iterate_pos (by omega)
  have hex : ∃ j, sc^[j] M = 1 ∨ M ≤ sc^[j + 1] M := by
    by_contra hno
    push Not at hno
    -- all of `T^1 M, …, T^(M-1) M` lie in `[2, M-1]`
    have hmaps : ∀ a ∈ Finset.range (M - 1), sc^[a + 1] M ∈ Finset.Icc 2 (M - 1) := by
      intro a _
      have h1 := (hno (a + 1)).1
      have h2 := (hno a).2
      have h3 := hpos (a + 1)
      rw [Finset.mem_Icc]; omega
    have hcard : (Finset.Icc 2 (M - 1)).card < (Finset.range (M - 1)).card := by
      simp only [Nat.card_Icc, Finset.card_range]; omega
    obtain ⟨a, -, b, -, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
    -- a periodic point below `M`
    have key : ∀ a b, a < b → sc^[a + 1] M = sc^[b + 1] M → False := by
      intro a b hab heq
      set c := sc^[a + 1] M with hc
      have hcyc : sc^[b - a] c = c := by
        rw [hc, ← Function.iterate_add_apply, show b - a + (a + 1) = b + 1 by omega, ← heq]
      have hc3 : 3 ≤ c := by
        have h1 := (hno (a + 1)).1
        have h2 := (hno (a + 2)).1
        have h3 := hpos (a + 1)
        by_contra hlt
        have : c = 2 := by omega
        apply h2
        rw [show a + 2 = 1 + (a + 1) by omega, Function.iterate_add_apply, ← hc, this]; rfl
      obtain ⟨i, hi⟩ := exists_maxCyc hc3 (by omega) hcyc
      apply hmin _ _ hi
      rw [hc, ← Function.iterate_add_apply, show i + (a + 1) = (i + a) + 1 by omega]
      have := (hno (i + a)).2
      omega
    rcases Nat.lt_or_gt_of_ne hab with h | h
    · exact key a b h heq
    · exact key b a h heq.symm
  classical
  let j := Nat.find hex
  have hj : sc^[j] M = 1 ∨ M ≤ sc^[j + 1] M := Nat.find_spec hex
  have hbefore : ∀ i, i < j → sc^[i] M ≠ 1 ∧ sc^[i + 1] M < M := fun i hi => by
    have := Nat.find_min hex hi
    push Not at this
    exact this
  have hw := walk M j (fun i hi => (hbefore i hi).1) (fun i hi hij => by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact (hbefore i' (by omega)).2)
  refine hw.tail ?_
  show _ ∈ mstep _
  rw [← mstep_up]
  · rfl
  by_cases hv : sc^[j] M = 1
  · left; exact hv
  have h : M ≤ sc^[j + 1] M := hj.resolve_left hv
  right
  rw [Function.iterate_succ_apply'] at h
  rcases Nat.lt_or_ge M (sc (sc^[j] M)) with h' | h'
  · exact h'
  exfalso
  have heq : sc^[j + 1] M = M := by rw [Function.iterate_succ_apply']; omega
  have hlt : ∀ i, 0 < i → i ≤ j → sc^[i] M < M := fun i hi hij => by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact (hbefore i' (by omega)).2
  apply hmin M hMm
  refine ⟨?_, ⟨j + 1, by omega, heq⟩, fun i => ?_⟩
  · by_contra hM3
    have hM2 : M = 2 := by omega
    subst hM2
    have h1' : sc^[1] 2 = 1 := by decide
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0] at heq; revert heq; decide
    · rcases Nat.lt_or_ge 1 j with hj1 | hj1
      · exact (hbefore 1 hj1).1 h1'
      · have hj1' : j = 1 := by omega
        rw [hj1'] at hv; exact hv h1'
  · rw [iterate_mod heq i]
    rcases Nat.eq_zero_or_pos (i % (j + 1)) with h0 | h0
    · rw [h0]; exact le_rfl
    · exact le_of_lt (hlt _ h0 (Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))))

/-- The round of the least cycle maximum halts. -/
theorem round_eq {m : ℕ} (hm : IsMaxCyc m) :
    StateTransition.Reaches mstep (some (m, m)) none := by
  obtain ⟨hm3, hex, hle⟩ := hm
  obtain ⟨k, hk, hc⟩ := hex
  have hne1 : ∀ i, sc^[i] m ≠ 1 := by
    intro i hi
    have hper : sc^[k * (i + 1)] m = m := Function.IsPeriodicPt.mul_const (f := sc) hc (i + 1)
    have hki : i ≤ k * (i + 1) := by nlinarith
    rw [show k * (i + 1) = (k * (i + 1) - i) + i by omega, Function.iterate_add_apply, hi] at hper
    have := sc_iterate_one (k * (i + 1) - i)
    omega
  classical
  have hex' : ∃ j, 0 < j ∧ sc^[j] m = m := ⟨k, hk, hc⟩
  let j₀ := Nat.find hex'
  have hj₀ : 0 < j₀ ∧ sc^[j₀] m = m := Nat.find_spec hex'
  have hw := walk m (j₀ - 1) (fun i _ => hne1 i) (fun i hi hij => by
    have := Nat.find_min hex' (show i < j₀ by omega)
    push Not at this
    exact lt_of_le_of_ne (hle i) (this hi))
  refine hw.tail ?_
  have hlast : sc (sc^[j₀ - 1] m) = m := by
    rw [← Function.iterate_succ_apply' sc (j₀ - 1) m, show (j₀ - 1).succ = j₀ by omega]; exact hj₀.2
  show _ ∈ mstep _
  simp only [mstep, hne1, hlast, lt_irrefl, if_false, if_true]
  rfl

/-- **Nontrivial cycles make the rounds halt.** -/
theorem dom_of_shortcutCycle (h : ShortcutCycle) : (StateTransition.eval mstep (some (2, 2))).Dom := by
  obtain ⟨n, k, hn, hk, hc⟩ := h
  classical
  have hex : ∃ m, IsMaxCyc m := by
    obtain ⟨i, hi⟩ := exists_maxCyc hn hk hc
    exact ⟨_, hi⟩
  let m := Nat.find hex
  have hm : IsMaxCyc m := Nat.find_spec hex
  have hmin : ∀ m', m' < m → ¬IsMaxCyc m' := fun m' h => Nat.find_min hex h
  have hchain : ∀ d, 2 + d ≤ m → StateTransition.Reaches mstep (some (2, 2)) (some (2 + d, 2 + d)) := by
    intro d
    induction d with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (round_lt hmin (by omega) (by omega))
  have h2m := hchain (m - 2) (by have := hm.1; omega)
  rw [show 2 + (m - 2) = m by have := hm.1; omega] at h2m
  exact Part.dom_iff_mem.2 ⟨none, StateTransition.mem_eval.2 ⟨h2m.trans (round_eq hm), rfl⟩⟩

/-- **The rounds halt iff a nontrivial shortcut cycle exists.** -/
theorem mstep_dom_iff : (StateTransition.eval mstep (some (2, 2))).Dom ↔ ShortcutCycle :=
  ⟨shortcutCycle_of_dom, dom_of_shortcutCycle⟩

/-! ### Shortcut cycles and ordinary cycles -/

theorem collatz_pos {n : ℕ} (h : 0 < n) : 0 < collatz n := by
  unfold collatz; split_ifs <;> omega

theorem collatz_iterate_pos {n : ℕ} (h : 0 < n) (i : ℕ) : 0 < collatz^[i] n := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact collatz_pos ih

/-- One shortcut step is one or two ordinary steps. -/
theorem sc_eq_collatz (n : ℕ) : sc n = collatz n ∨ sc n = collatz (collatz n) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · left; rw [sc_even h, collatz_of_even h]
  · right
    rw [sc_odd h, collatz_of_odd h, collatz_of_even (by omega)]

/-- The shortcut orbit is a subsequence of the ordinary orbit. -/
theorem sc_iterate_eq (r x : ℕ) : ∃ s, r ≤ s ∧ collatz^[s] x = sc^[r] x := by
  induction r with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ r ih =>
    obtain ⟨s, hs, he⟩ := ih
    rw [Function.iterate_succ_apply', ← he]
    rcases sc_eq_collatz (collatz^[s] x) with h | h
    · exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply', h]⟩
    · exact ⟨s + 2, by omega, by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]⟩

/-- The shortcut orbit passes through every odd point of the ordinary orbit. -/
theorem sc_hits_odd : ∀ t x : ℕ, collatz^[t] x % 2 = 1 → ∃ r, (0 < t → 0 < r) ∧ sc^[r] x = collatz^[t] x := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro x hx
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact ⟨0, fun h => absurd h (lt_irrefl 0), rfl⟩
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · -- even `x`: `T x = collatz x`
      have hT : sc x = collatz x := by rw [sc_even h, collatz_of_even h]
      have hx' : collatz^[t - 1] (collatz x) % 2 = 1 := by
        rw [← Function.iterate_succ_apply, show (t - 1).succ = t by omega]; exact hx
      obtain ⟨r, -, hr⟩ := ih (t - 1) (by omega) (collatz x) hx'
      refine ⟨r + 1, fun _ => by omega, ?_⟩
      rw [Function.iterate_succ_apply, hT, hr, ← Function.iterate_succ_apply,
        show (t - 1).succ = t by omega]
    · -- odd `x`: `T x = collatz (collatz x)`, and `collatz x` is even, so `t ≥ 2`
      have hT : sc x = collatz (collatz x) := by
        rw [sc_odd h, collatz_of_odd h, collatz_of_even (by omega)]
      have ht2 : 2 ≤ t := by
        by_contra ht2
        have : t = 1 := by omega
        subst this
        simp only [Function.iterate_one, collatz_of_odd h] at hx
        omega
      have hx' : collatz^[t - 2] (collatz (collatz x)) % 2 = 1 := by
        rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply,
          show (t - 2).succ.succ = t by omega]; exact hx
      obtain ⟨r, -, hr⟩ := ih (t - 2) (by omega) _ hx'
      refine ⟨r + 1, fun _ => by omega, ?_⟩
      rw [Function.iterate_succ_apply, hT, hr, ← Function.iterate_succ_apply,
        ← Function.iterate_succ_apply, show (t - 2).succ.succ = t by omega]

/-- **Nontrivial shortcut cycles are nontrivial ordinary Collatz cycles.** -/
theorem shortcutCycle_iff : ShortcutCycle ↔ NontrivialCollatzCycle := by
  constructor
  · rintro ⟨n, k, hn, hk, hc⟩
    obtain ⟨s, hs, he⟩ := sc_iterate_eq k n
    refine ⟨n, s, by omega, by omega, by rw [he, hc], by omega, by omega, ?_⟩
    rintro rfl
    have : sc^[k] 4 ≤ 2 := by
      rw [show k = (k - 1) + 1 by omega, Function.iterate_succ_apply, show sc 4 = sc 1 by decide,
        ← Function.iterate_succ_apply]
      exact sc_iterate_one _
    omega
  · rintro ⟨n, k, hn, hk, hc, h1, h2, h4⟩
    -- an odd point of the cycle
    have hodd : ∃ i, collatz^[i] n % 2 = 1 := by
      by_contra hno
      push Not at hno
      have hdec : ∀ i, collatz^[i] n + i ≤ n := by
        intro i
        induction i with
        | zero => simp
        | succ i ih =>
          have he : collatz^[i] n % 2 = 0 := by have := hno i; omega
          have hp := collatz_iterate_pos hn i
          rw [Function.iterate_succ_apply', collatz_of_even he]
          omega
      have := hdec k
      omega
    obtain ⟨i, hi⟩ := hodd
    set o := collatz^[i] n with ho
    have hoc : collatz^[k] o = o := by
      rw [ho, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hc]
    have ho1 : o ≠ 1 := by
      intro ho1
      have hper : collatz^[k * (i + 1)] n = n := Function.IsPeriodicPt.mul_const (f := collatz) hc (i + 1)
      have hki : i ≤ k * (i + 1) := by nlinarith
      rw [show k * (i + 1) = (k * (i + 1) - i) + i by omega, Function.iterate_add_apply, ← ho, ho1]
        at hper
      rcases collatz_iterate_one (k * (i + 1) - i) with h | h | h <;> omega
    obtain ⟨r, hr, hre⟩ := sc_hits_odd k o (by rw [hoc]; exact hi)
    exact ⟨o, r, by omega, hr hk, by rw [hre, hoc]⟩

end CollatzCycle
