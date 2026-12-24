import QuiverMutation.SimpleDesc.PhaseRule

/-!
# LEVICT: the PD replay with a free order (specification)

`LEVICT-PROOF.md` §0.2 step 5 (PD): "while some `i ∈ J` has `p_i > 0`, fire `i` with amount `p_i` *(any `i`)*, height
check after each firing". In the implementation (Lemma 2.3) this positive play is run as a *replay* only when the
bulk endpoint fails its height check. This file fixes what the proofs need of a replay, for **any** firing order:

* `PPlay c C W ks W'`: firing the labels `ks` in order, each in `C` with positive pairing, leads from `W` to `W'`;
  `PlayLt c C W k`: every such play from `W` has fewer than `k` firings.
* `RP c C W o`: `o` is the outcome of a checked positive play on `C` from `W`: it continues only at a settled point
  (`Settled`: no positive label of `C`, given the diagonal `2` on `C`), and otherwise ends at the first failed height
  check; running out of fuel is always allowed by `RP`.
* `ReplayOK R`: every outcome of `R` satisfies `RP`, and `R` does not run out of fuel when every positive play has
  fewer firings than the fuel. `Rep`: a replay bundled with its proof.
* `Rep.least`: PHASE's `Ctx.pdSort` (least positive label first), the replay of the original LEVICT rule.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Phase

variable {n : ℕ}

/-- The members of a set as an increasing list. -/
def toL (P : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (fun l => decide (l ∈ P))

lemma mem_toL {P : Finset (Fin n)} {l : Fin n} : l ∈ toL P ↔ l ∈ P := by simp [toL]

lemma toL_nodup (P : Finset (Fin n)) : (toL P).Nodup := (List.nodup_finRange n).filter _

lemma toL_toFinset (P : Finset (Fin n)) : (toL P).toFinset = P := by ext; simp [toL]

lemma toL_length (P : Finset (Fin n)) : (toL P).length = P.card := by
  rw [← List.toFinset_card_of_nodup (toL_nodup P), toL_toFinset]

/-- **A positive play on `C`**: fire the labels `ks` in order, each in `C` with positive pairing. -/
def PPlay (c : Ctx n) (C : Finset (Fin n)) : Vec n → List (Fin n) → Vec n → Prop
  | W, [], W' => W' = W
  | W, l :: ks, W' => l ∈ C ∧ 0 < c.p W l ∧ PPlay c C (c.fire W l) ks W'

/-- Every positive play on `C` from `W` has fewer than `k` firings. -/
def PlayLt (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) (k : ℕ) : Prop :=
  ∀ ks W', PPlay c C W ks W' → ks.length < k

/-- `C` is settled at `W`: no label of `C` pairs positively (provided `G` has diagonal `2` on `C`). -/
def Settled (c : Ctx n) (C : Finset (Fin n)) (W : Vec n) : Prop :=
  (∀ l ∈ C, c.G l l = 2) → ∀ l ∈ C, c.p W l ≤ 0

/-- **Outcomes of a checked positive play on `C` from `W`** (any order): continue at a settled point; fire a
positive label of `C` and continue after a passed check; end with a failed check; or run out of fuel. -/
inductive RP (c : Ctx n) (C : Finset (Fin n)) : Vec n → PO n → Prop
  | done {W : Vec n} : Settled c C W → RP c C W (.cont W)
  | step {W : Vec n} {l : Fin n} {o : PO n} : l ∈ C → 0 < c.p W l →
      c.chk (c.fire W l) = .cont (c.fire W l) → RP c C (c.fire W l) o → RP c C W o
  | halt {W : Vec n} {l : Fin n} : l ∈ C → 0 < c.p W l → (∀ W', c.chk (c.fire W l) ≠ .cont W') →
      RP c C W (c.chk (c.fire W l))
  | oof {W : Vec n} : RP c C W .oof

/-- The type of replays: `R n c C fuel W`. -/
abbrev RepF : Type := (n : ℕ) → Ctx n → Finset (Fin n) → ℕ → Vec n → PO n

/-- **The replay specification.** -/
structure ReplayOK (R : RepF) : Prop where
  play : ∀ {n : ℕ} (c : Ctx n) (C : Finset (Fin n)) (k : ℕ) (W : Vec n), RP c C W (R n c C k W)
  fuel : ∀ {n : ℕ} (c : Ctx n) (C : Finset (Fin n)) (k : ℕ) (W : Vec n), PlayLt c C W k → R n c C k W ≠ .oof

/-- A replay with its specification. -/
structure Rep where
  f : RepF
  ok : ReplayOK f

/-! ### Basic facts -/

lemma PPlay.cons {c : Ctx n} {C : Finset (Fin n)} {W W' : Vec n} {l : Fin n} {ks : List (Fin n)}
    (hl : l ∈ C) (hp : 0 < c.p W l) (h : PPlay c C (c.fire W l) ks W') : PPlay c C W (l :: ks) W' :=
  ⟨hl, hp, h⟩

/-- After a positive firing on `C` the play bound drops by one. -/
lemma PlayLt.fire {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {k : ℕ} {l : Fin n} (h : PlayLt c C W (k + 1))
    (hl : l ∈ C) (hp : 0 < c.p W l) : PlayLt c C (c.fire W l) k := fun ks W' hks => by
  have := h (l :: ks) W' ⟨hl, hp, hks⟩
  simp only [List.length_cons] at this
  omega

lemma PlayLt.pos {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {k : ℕ} (h : PlayLt c C W k) : 0 < k :=
  h [] W rfl

/-- A height check never resets and never runs out of fuel. -/
lemma chk_ne_reset (c : Ctx n) (X W : Vec n) (A : Finset (Fin n)) : c.chk X ≠ .reset W A := by
  unfold Ctx.chk; split <;> simp

lemma chk_ne_oof (c : Ctx n) (X : Vec n) : c.chk X ≠ .oof := by
  unfold Ctx.chk; split <;> simp

lemma chk_cont_self {c : Ctx n} {X W : Vec n} (h : c.chk X = .cont W) : W = X := by
  unfold Ctx.chk at h; split at h <;> simp_all

/-- A failed check ends the play: `bind` returns the check's outcome. -/
lemma bind_of_not_cont {o : PO n} (f : Vec n → PO n) (h : ∀ W, o ≠ .cont W) : o.bind f = o := by
  cases o with
  | cont W => exact absurd rfl (h W)
  | _ => rfl

/-- A checked positive play that continues changes `W` only on `C`. -/
lemma rp_supp {c : Ctx n} {C : Finset (Fin n)} {W W' : Vec n} {o : PO n} (h : RP c C W o)
    (ho : o = .cont W') : ∀ l, l ∉ C → W' l = W l := by
  induction h with
  | done _ => obtain rfl := PO.cont.inj ho; intro _ _; rfl
  | @step W l o hl _ _ _ ih =>
    intro m hm
    rw [ih ho m hm]
    have : m ≠ l := fun e => hm (e ▸ hl)
    simp [Ctx.fire, ev, this]
  | @halt W l _ _ hnc => exact absurd ho (hnc W')
  | oof => simp at ho

/-! ### The least-first replay of PHASE -/

lemma pdSort_rp (c : Ctx n) (C : Finset (Fin n)) : ∀ (k : ℕ) (W : Vec n), RP c C W (c.pdSort C k W)
  | 0, W => by simp only [Ctx.pdSort]; exact RP.oof
  | k + 1, W => by
    unfold Ctx.pdSort
    split
    · rename_i hf
      refine RP.done fun _ l hl => ?_
      have := List.find?_eq_none.1 hf l (List.mem_finRange l)
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at this
      exact this hl
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      by_cases hc : ∃ W', c.chk (c.fire W l) = .cont W'
      · obtain ⟨W', hW'⟩ := hc
        have e := chk_cont_self hW'; subst e
        rw [hW']
        exact RP.step hl'.1 hl'.2 hW' (pdSort_rp c C k _)
      · push Not at hc
        rw [bind_of_not_cont _ hc]
        exact RP.halt hl'.1 hl'.2 hc

lemma pdSort_fuel (c : Ctx n) (C : Finset (Fin n)) : ∀ (k : ℕ) (W : Vec n), PlayLt c C W k → c.pdSort C k W ≠ .oof
  | 0, W, h => absurd h.pos (Nat.lt_irrefl 0)
  | k + 1, W, h => by
    unfold Ctx.pdSort
    split
    · simp
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      by_cases hc : ∃ W', c.chk (c.fire W l) = .cont W'
      · obtain ⟨W', hW'⟩ := hc
        have e := chk_cont_self hW'; subst e
        rw [hW']
        exact pdSort_fuel c C k _ (h.fire hl'.1 hl'.2)
      · push Not at hc
        rw [bind_of_not_cont _ hc]
        exact chk_ne_oof c _

/-- PHASE's least-first PD sort satisfies the replay specification. -/
theorem pdSort_replayOK : ReplayOK (fun _ c => c.pdSort) :=
  ⟨fun c C k W => pdSort_rp c C k W, fun c C k W h => pdSort_fuel c C k W h⟩

/-- **The least-first replay** (the original LEVICT rule). -/
def Rep.least : Rep := ⟨fun _ c => c.pdSort, pdSort_replayOK⟩

end QuiverMutation.SimpleDesc.Evict
