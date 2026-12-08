import QuiverMutation.CollatzCycle.Machine
import QuiverMutation.CollatzCycle.Arith

/-!
# Simulation of the 16-state Collatz-cycle machine

Our own simulation proof for the machine `cycle16TM` (`CollatzCycle/Machine.lean`; Mira-Cult/math, adapted from
C. Reams), in the absolute tape model `ACfg`. The tape `holes M a b` has ones exactly on `[0, M)` minus the cells
`a, b`; the canonical configuration `cfgC M v` (state `D`, head `0`, tape `holes M (v-1) (v-1)`) encodes the round
`(M, v)` of `CollatzCycle/Arith.lean`.

* `phase1_even`, `phase1_odd`: the left hole moves right, the right hole moves left (states `E F G H`);
* `phase2`: the left hole moves left by one, the right hole right by two (states `I J K L M`), ending with the
  check of the right end (`N O`, halting when the value equals `M`) or an overflow (`A P`);
* **`mstep_respects : Respects mstep (astep cycle16TM) MTr`**: one round step is one or more machine steps, and
  the halting round is a halting configuration;
* **`aeval_iff_mstep`**: from the blank tape the machine halts iff the rounds from `(2, 2)` halt.
-/

namespace CollatzCycle

open WordProblem

/-- Reachability for the 16-state machine in the absolute model. -/
abbrev RR : ACfg → ACfg → Prop := StateTransition.Reaches (astep cycle16TM)

theorem astep_eq {q : ℕ} {h : ℤ} {t : ℤ → ℕ} {s w q' : ℕ} {D : Turing.Dir}
    (hs : t h = s) (hδ : cycle16TM.δ q s = some (w, D, q')) :
    astep cycle16TM ⟨q, h, t⟩ = some ⟨q', h + dz D, Function.update t h w⟩ := by
  simp only [astep, hs, hδ, Option.map_some]

/-- One machine step, with the next position and tape given explicitly. -/
theorem rstep {q : ℕ} {h : ℤ} {t : ℤ → ℕ} {s w q' : ℕ} {D : Turing.Dir} {e : ACfg} (h' : ℤ)
    (t' : ℤ → ℕ) (hs : t h = s) (hδ : cycle16TM.δ q s = some (w, D, q')) (hh : h + dz D = h')
    (ht : Function.update t h w = t') (hr : RR ⟨q', h', t'⟩ e) : RR ⟨q, h, t⟩ e := by
  subst hh ht
  exact Relation.ReflTransGen.head (astep_eq hs hδ) hr

/-- One machine step that rewrites the scanned symbol. -/
theorem rstep_same {q : ℕ} {h : ℤ} {t : ℤ → ℕ} {s q' : ℕ} {D : Turing.Dir} {e : ACfg} (h' : ℤ)
    (hs : t h = s) (hδ : cycle16TM.δ q s = some (s, D, q')) (hh : h + dz D = h')
    (hr : RR ⟨q', h', t⟩ e) : RR ⟨q, h, t⟩ e :=
  rstep h' t hs hδ hh (by rw [← hs]; exact Function.update_eq_self h t) hr

/-- A right-moving run over ones. -/
theorem runR {q : ℕ} (hq : cycle16TM.δ q 1 = some (1, .right, q)) {t : ℤ → ℕ} :
    ∀ (n : ℕ) (h : ℤ), (∀ i, h ≤ i → i < h + n → t i = 1) → RR ⟨q, h, t⟩ ⟨q, h + n, t⟩
  | 0, h, _ => by simpa using Relation.ReflTransGen.refl
  | n + 1, h, ht => rstep_same (h + 1) (ht h le_rfl (by omega)) hq rfl
      (by
        have := runR hq n (h + 1) (fun i h1 h2 => ht i (by omega) (by omega))
        rwa [show h + 1 + (n : ℤ) = h + ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this)

theorem runR' {q : ℕ} (hq : cycle16TM.δ q 1 = some (1, .right, q)) {t : ℤ → ℕ} {h h' : ℤ}
    (hle : h ≤ h') (ht : ∀ i, h ≤ i → i < h' → t i = 1) : RR ⟨q, h, t⟩ ⟨q, h', t⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, h' = h + n := ⟨(h' - h).toNat, by omega⟩
  exact runR hq n h ht

/-- A left-moving run over ones. -/
theorem runL {q : ℕ} (hq : cycle16TM.δ q 1 = some (1, .left, q)) {t : ℤ → ℕ} :
    ∀ (n : ℕ) (h : ℤ), (∀ i, h - n < i → i ≤ h → t i = 1) → RR ⟨q, h, t⟩ ⟨q, h - n, t⟩
  | 0, h, _ => by simpa using Relation.ReflTransGen.refl
  | n + 1, h, ht => rstep_same (h - 1) (ht h (by omega) le_rfl) hq (by simp; ring)
      (by
        have := runL hq n (h - 1) (fun i h1 h2 => ht i (by omega) (by omega))
        rwa [show h - 1 - (n : ℤ) = h - ((n + 1 : ℕ) : ℤ) by push_cast; ring] at this)

theorem runL' {q : ℕ} (hq : cycle16TM.δ q 1 = some (1, .left, q)) {t : ℤ → ℕ} {h h' : ℤ}
    (hle : h' ≤ h) (ht : ∀ i, h' < i → i ≤ h → t i = 1) : RR ⟨q, h, t⟩ ⟨q, h', t⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, h' = h - n := ⟨(h - h').toNat, by omega⟩
  exact runL hq n h ht

/-! ### Tapes -/

/-- Ones exactly on `[0, M)` minus the cells `a` and `b`. -/
def holes (M : ℕ) (a b : ℤ) : ℤ → ℕ := fun i => if 0 ≤ i ∧ i < M ∧ i ≠ a ∧ i ≠ b then 1 else 0

/-- Discharges `holes M a b i = s`. -/
macro "hv" : tactic => `(tactic| (simp only [holes]; split_ifs <;> omega))

/-- Discharges equalities of updated `holes` tapes. -/
macro "hu" : tactic =>
  `(tactic| (funext i; simp only [Function.update_apply, holes]; split_ifs <;> omega))

theorem holes_eq {M : ℕ} {a b a' b' : ℤ} (ha : a = a') (hb : b = b') : holes M a b = holes M a' b' := by
  subst ha hb; rfl

/-- The canonical configuration of the round `(M, v)`: state `D`, head `0`, one hole at `v - 1`. -/
def cfgC (M v : ℕ) : ACfg := ⟨3, 0, holes M ((v : ℤ) - 1) ((v : ℤ) - 1)⟩

theorem cfgC_succ (M : ℕ) : cfgC (M + 1) (M + 1) = ⟨3, 0, holes M (-1) (-1)⟩ := by
  simp only [cfgC, ACfg.mk.injEq, true_and]
  hu

/-! ### The common tails -/

/-- `C` runs left to `-1` and enters `D` at `0`. -/
theorem tailC {t : ℤ → ℕ} {r : ℤ} (hr : -1 ≤ r) (h1 : ∀ i, 0 ≤ i → i ≤ r → t i = 1) (h0 : t (-1) = 0) :
    RR ⟨2, r, t⟩ ⟨3, 0, t⟩ :=
  (runL' rfl hr (fun i hi hi' => h1 i (by omega) hi')).trans
    (rstep_same 0 h0 rfl (by simp) Relation.ReflTransGen.refl)

/-- `P` on the full tape runs right to `M`, then `C` returns: the round `(M + 1, M + 1)`. -/
theorem fromP {M : ℕ} {r : ℤ} (hM : 1 ≤ M) (h0 : 0 ≤ r) (hr : r ≤ M) :
    RR ⟨15, r, holes M (-1) (-1)⟩ ⟨3, 0, holes M (-1) (-1)⟩ :=
  (runR' rfl hr (fun i hi hi' => by hv)).trans
    (rstep_same (s := 0) ((M : ℤ) - 1) (by hv) rfl (by simp; ring)
      (tailC (by omega) (fun i hi hi' => by hv) (by hv)))

/-- `A` runs left to the hole `a`, fills it, and `P` finishes: the round `(M + 1, M + 1)`. -/
theorem fromA {M : ℕ} {a r : ℤ} (ha : 0 ≤ a) (har : a ≤ r) (hr : r < M) :
    RR ⟨0, r, holes M a a⟩ ⟨3, 0, holes M (-1) (-1)⟩ :=
  (runL' rfl har (fun i hi hi' => by hv)).trans
    (rstep (s := 0) (a + 1) (holes M (-1) (-1)) (by hv) rfl rfl (by hu) (fromP (by omega) (by omega) (by omega)))

/-! ### Phase 1: the two holes meet -/

theorem phase1_step {M : ℕ} {p b : ℤ} (hp : 1 ≤ p) (hpb : p + 2 ≤ b) (hb : b < M) :
    RR ⟨4, p, holes M b b⟩ ⟨4, p + 1, holes M (b - 1) (b - 1)⟩ :=
  -- E: `0RF`
  rstep (s := 1) (p + 1) (holes M b p) (by hv) rfl rfl (by hu) <|
  -- F runs right to the hole `b`, `1LG`
  (runR' rfl (show p + 1 ≤ b by omega) (fun i hi hi' => by hv)).trans <|
  rstep (s := 0) (b - 1) (holes M p p) (by hv) rfl (by simp; ring) (by hu) <|
  -- G: `0LH`
  rstep (s := 1) (b - 2) (holes M p (b - 1)) (by hv) rfl (by simp; ring) (by hu) <|
  -- H runs left to the hole `p`, `1RE`
  (runL' rfl (show p ≤ b - 2 by omega) (fun i hi hi' => by hv)).trans <|
  rstep (s := 0) (p + 1) (holes M (b - 1) (b - 1)) (by hv) rfl rfl (by hu) Relation.ReflTransGen.refl

/-- Even distance: the holes merge at `p + k`, leaving the hole `p + k - 1` (the round `(M, p + k)`). -/
theorem phase1_even {M : ℕ} (k : ℕ) : ∀ p b e : ℤ, 1 ≤ p → b = p + 2 * k → b < M → e = p + k - 1 →
    RR ⟨4, p, holes M b b⟩ ⟨3, 0, holes M e e⟩ := by
  induction k with
  | zero =>
    intro p b e hp hb hbM he
    -- E reads the hole: `1LB`; B: `0LC`; C returns
    exact rstep (s := 0) (p - 1) (holes M (-1) (-1)) (by hv) rfl (by simp; ring) (by hu) <|
      rstep (s := 1) (p - 2) (holes M e e) (by hv) rfl (by simp; ring) (by hu) <|
      tailC (by omega) (fun i hi hi' => by hv) (by hv)
  | succ k ih =>
    intro p b e hp hb hbM he
    exact (phase1_step hp (by omega) hbM).trans (ih (p + 1) (b - 1) e (by omega) (by omega) (by omega) (by omega))

/-- Odd distance: the holes become adjacent; `G` reads the left hole and enters phase 2 (`I`). -/
theorem phase1_odd {M : ℕ} (k : ℕ) : ∀ p b a p' : ℤ, 1 ≤ p → b = p + 2 * k + 1 → b < M → a = p + k →
    p' = p + k + 1 → RR ⟨4, p, holes M b b⟩ ⟨8, p', holes M a a⟩ := by
  induction k with
  | zero =>
    intro p b a p' hp hb hbM ha hp'
    -- E: `0RF`; F reads the hole: `1LG`; G reads the hole: `0RI`
    exact rstep (s := 1) (p + 1) (holes M b p) (by hv) rfl rfl (by hu) <|
      rstep (s := 0) p (holes M a a) (by hv) rfl (by simp) (by hu) <|
      rstep_same (s := 0) p' (by hv) rfl (by simp; omega) Relation.ReflTransGen.refl
  | succ k ih =>
    intro p b a p' hp hb hbM ha hp'
    exact (phase1_step hp (by omega) hbM).trans
      (ih (p + 1) (b - 1) a p' (by omega) (by omega) (by omega) (by omega) (by omega))

/-! ### Phase 2: the right hole moves out -/

/-- The three possible ends of a round with the new value `y`. -/
def Out (M : ℕ) (y : ℤ) (c : ACfg) : Prop :=
  (y < M → RR c ⟨3, 0, holes M (y - 1) (y - 1)⟩) ∧
  (y = M → ∃ c', RR c c' ∧ astep cycle16TM c' = none) ∧
  (M < y → RR c ⟨3, 0, holes M (-1) (-1)⟩)

theorem Out.pre {M : ℕ} {y : ℤ} {c c' : ACfg} (h : RR c c') (ho : Out M y c') : Out M y c :=
  ⟨fun hy => h.trans (ho.1 hy), fun hy => (ho.2.1 hy).imp fun _ hc => ⟨h.trans hc.1, hc.2⟩,
    fun hy => h.trans (ho.2.2 hy)⟩

theorem out_up {M : ℕ} {y : ℤ} {c : ACfg} (hy : M < y) (h : RR c ⟨3, 0, holes M (-1) (-1)⟩) :
    Out M y c :=
  ⟨fun h' => absurd h' (by omega), fun h' => absurd h' (by omega), fun _ => h⟩

theorem phase2 {M : ℕ} (a : ℕ) : ∀ ai p y : ℤ, ai = a → ai < p → p ≤ M → y = p + 2 * ai + 1 →
    Out M y ⟨8, p, holes M ai ai⟩ := by
  induction a with
  | zero =>
    intro ai p y hai hp hpM hy
    rcases eq_or_lt_of_le hpM with hpM | hpM
    · -- I reads blank at `M`: `0LA`, overflow
      exact out_up (by omega) <| rstep_same (s := 0) (p - 1) (by hv) rfl (by simp; ring) <|
        fromA (by omega) (by omega) (by omega)
    -- I: `0LJ`; J runs left to the hole `0`: `1LK`; K reads blank at `-1`: `0RN`; N runs right: `0RO`
    refine Out.pre (c' := ⟨14, p + 1, holes M p p⟩) ?_ ?_
    · exact rstep (s := 1) (p - 1) (holes M ai p) (by hv) rfl (by simp; ring) (by hu) <|
        (runL' rfl (show ai ≤ p - 1 by omega) (fun i hi hi' => by hv)).trans <|
        rstep (s := 0) (ai - 1) (holes M p p) (by hv) rfl (by simp; ring) (by hu) <|
        rstep_same (s := 0) 0 (by hv) rfl (by simp; omega) <|
        (runR' rfl (show (0 : ℤ) ≤ p by omega) (fun i hi hi' => by hv)).trans <|
        rstep_same (s := 0) (p + 1) (by hv) rfl rfl Relation.ReflTransGen.refl
    refine ⟨fun hyM => ?_, fun hyM => ⟨_, Relation.ReflTransGen.refl, ?_⟩, fun hyM => absurd hyM (by omega)⟩
    · -- O reads `1`: `1LB`; B: `0LC`; C returns with the hole `p = y - 1`
      exact rstep_same (s := 1) p (by hv) rfl (by simp) <|
        rstep_same (s := 0) (p - 1) (by hv) rfl (by simp; ring) <|
        (holes_eq (M := M) (show p = y - 1 by omega) (show p = y - 1 by omega)) ▸
          tailC (by omega) (fun i hi hi' => by hv) (by hv)
    · -- O reads blank at `M`: halt
      have h0 : holes M p p (p + 1) = 0 := by hv
      simp only [astep, h0]
      rfl
  | succ a ih =>
    intro ai p y hai hp hpM hy
    rcases eq_or_lt_of_le hpM with hpM | hpM
    · exact out_up (by omega) <| rstep_same (s := 0) (p - 1) (by hv) rfl (by simp; ring) <|
        fromA (by omega) (by omega) (by omega)
    -- I: `0LJ`; J runs left to the hole `ai`: `1LK`; K: `0RL`; L runs right to the hole `p`: `1RM`
    refine Out.pre (c' := ⟨12, p + 1, holes M (ai - 1) (ai - 1)⟩) ?_ ?_
    · exact rstep (s := 1) (p - 1) (holes M ai p) (by hv) rfl (by simp; ring) (by hu) <|
        (runL' rfl (show ai ≤ p - 1 by omega) (fun i hi hi' => by hv)).trans <|
        rstep (s := 0) (ai - 1) (holes M p p) (by hv) rfl (by simp; ring) (by hu) <|
        rstep (s := 1) ai (holes M p (ai - 1)) (by hv) rfl (by simp) (by hu) <|
        (runR' rfl (show ai ≤ p by omega) (fun i hi hi' => by hv)).trans <|
        rstep (s := 0) (p + 1) (holes M (ai - 1) (ai - 1)) (by hv) rfl rfl (by hu) Relation.ReflTransGen.refl
    rcases eq_or_lt_of_le (show p + 1 ≤ M by omega) with hpM' | hpM'
    · -- M reads blank at `M`: `0LA`, overflow
      exact out_up (by omega) <| rstep_same (s := 0) p (by hv) rfl (by simp) <|
        fromA (by omega) (by omega) (by omega)
    · -- M: `1RI`, next phase-2 configuration
      exact Out.pre (rstep_same (s := 1) (p + 2) (by hv) rfl (by simp; ring) Relation.ReflTransGen.refl)
        (ih (ai - 1) (p + 2) y (by omega) (by omega) (by omega) (by omega))

/-! ### Rounds -/

/-- The first step of a round `(M, v)` with `v ≥ 2`: `D` reads `1`, `1RE`. -/
theorem astep_cfgC {M v : ℕ} (hM : 1 ≤ M) (hv : 2 ≤ v) :
    astep cycle16TM (cfgC M v) = some ⟨4, 1, holes M ((v : ℤ) - 1) ((v : ℤ) - 1)⟩ := by
  rw [cfgC, astep_eq (s := 1) (by hv) rfl]
  have h1 : holes M ((v : ℤ) - 1) ((v : ℤ) - 1) 0 = 1 := by hv
  rw [← h1, Function.update_eq_self]
  rfl

/-- The first step of a round `(M, 1)`: `D` fills the hole, `1RP`. -/
theorem astep_cfgC_one {M : ℕ} (hM : 1 ≤ M) :
    astep cycle16TM (cfgC M 1) = some ⟨15, 1, holes M (-1) (-1)⟩ := by
  rw [cfgC, astep_eq (s := 0) (by hv) rfl]
  congr 2
  hu

/-- **A round `(M, v)`, `2 ≤ v ≤ M`, after its first step, ends according to `T v`.** -/
theorem round {M v : ℕ} (hv : 2 ≤ v) (hvM : v ≤ M) :
    Out M (sc v) ⟨4, 1, holes M ((v : ℤ) - 1) ((v : ℤ) - 1)⟩ := by
  rcases Nat.even_or_odd' v with ⟨k, rfl | rfl⟩
  · -- `v = 2k`, `T v = k`
    have hsc : sc (2 * k) = k := by rw [sc_even (by omega)]; omega
    rw [hsc]
    refine ⟨fun hk => ?_, fun hk => absurd hk (by omega), fun hk => absurd hk (by omega)⟩
    exact phase1_even (k - 1) 1 _ _ le_rfl (by omega) (by omega) (by omega)
  · -- `v = 2k + 1`, `T v = 3k + 2`
    have hsc : sc (2 * k + 1) = 3 * k + 2 := by rw [sc_odd (by omega)]; omega
    rw [hsc]
    exact Out.pre (phase1_odd (k - 1) 1 _ k (k + 1) le_rfl (by omega) (by omega) (by omega) (by omega))
      (phase2 k k (k + 1) _ rfl (by omega) (by omega) (by push_cast; ring))

end CollatzCycle
