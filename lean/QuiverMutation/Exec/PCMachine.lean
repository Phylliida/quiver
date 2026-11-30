import Mathlib

/-!
# A small-step continuation machine for `Nat.Partrec.Code` (milestone E2)

Milestone E2 of `docs/executable/BLUEPRINT-E.md`, §1.2(ii). Every step does a bounded amount of
work (one constructor of the code, or one frame of the continuation), so that the step function
can be programmed in `ToPartrec` by the interpreter of E3.

* Frames `K`: `halt | pair₁ cg n k | pair₂ x k | comp cf k | prec cg a y d k | rfind cf a s k`.
* Configurations `Cfg`: `eval c n k | ret k x | halt x`.
* `step : Cfg → Option Cfg` (only `halt x` is final).
* `K.eval : K → ℕ →. ℕ`, the meaning of a continuation.
* Main theorems: `eval_step_eval :
  StateTransition.eval step (Cfg.eval c n k) = Cfg.halt <$> (c.eval n >>= k.eval)`,
  `eval_step_ret`, and the corollary `eval_step_eval_halt :
  StateTransition.eval step (Cfg.eval c n .halt) = Cfg.halt <$> c.eval n`.

## Differences from the blueprint's frames (chosen for E3)

* `prec cg a y d k` stores the number `d` of iterations still to do (the blueprint stores the top
  value `t`): the exit test is a zero test (`case`, no comparison code), and every configuration
  is meaningful (with `y = t` as the test, states with `y > t` would loop).
* `rfind cf a s k` stores the current argument `s = j + m` (the blueprint stores `m` and `j`):
  no addition is needed.
* `eval (rfind' cf) n k ↦ eval cf n (rfind cf a m k)` with `(a, m) = unpair n`, using
  `pair a m = n`: no pairing is needed.

Code fields have type `Nat.Partrec.Code`; E3 serialises them by `Encodable.encode`
(`= Nat.Partrec.Code.encodeCode`). Values and the other fields are natural numbers.

## Proof method

Soundness: the denotation `Cfg.den` is invariant under `step` (`step_den`), so every final state
reached is in the denotation. Completeness: by induction on codes (`code_ok`), if `x ∈ c.eval n`
then `eval c n k` reaches `ret k x`, with loop lemmas for `prec` (induction on the remaining count)
and `rfind` (induction on the result of `Nat.rfind`); then by induction on continuations
(`cont_ok`). Together: `StateTransition.eval step s = s.den` for every `s` (`eval_step_eq_den`).
-/

namespace Exec

namespace PC

open Nat.Partrec (Code)

/-- Continuation frames. -/
inductive K
  /-- the empty continuation -/
  | halt
  /-- waiting for `cf n` in `pair cf cg`; then run `cg n` -/
  | pair₁ (cg : Code) (n : ℕ) (k : K)
  /-- waiting for `cg n` in `pair cf cg`, with `x = cf n` -/
  | pair₂ (x : ℕ) (k : K)
  /-- waiting for `cg n` in `comp cf cg`; then run `cf` on it -/
  | comp (cf : Code) (k : K)
  /-- in `prec cf cg` on `pair a t`: the value at `y` is coming, `d` steps remain (`y + d = t`) -/
  | prec (cg : Code) (a y d : ℕ) (k : K)
  /-- in `rfind' cf`: waiting for `cf (pair a s)` -/
  | rfind (cf : Code) (a s : ℕ) (k : K)

/-- Configurations. -/
inductive Cfg
  /-- evaluate `c` on `n`, then continue with `k` -/
  | eval (c : Code) (n : ℕ) (k : K)
  /-- return `x` to `k` -/
  | ret (k : K) (x : ℕ)
  /-- final state -/
  | halt (x : ℕ)

/-- One step of the machine. -/
def step : Cfg → Option Cfg
  | .eval .zero _ k => some (.ret k 0)
  | .eval .succ n k => some (.ret k (n + 1))
  | .eval .left n k => some (.ret k n.unpair.1)
  | .eval .right n k => some (.ret k n.unpair.2)
  | .eval (.pair cf cg) n k => some (.eval cf n (.pair₁ cg n k))
  | .eval (.comp cf cg) n k => some (.eval cg n (.comp cf k))
  | .eval (.prec cf cg) n k => some (.eval cf n.unpair.1 (.prec cg n.unpair.1 0 n.unpair.2 k))
  | .eval (.rfind' cf) n k => some (.eval cf n (.rfind cf n.unpair.1 n.unpair.2 k))
  | .ret .halt x => some (.halt x)
  | .ret (.pair₁ cg n k) x => some (.eval cg n (.pair₂ x k))
  | .ret (.pair₂ x k) y => some (.ret k (Nat.pair x y))
  | .ret (.comp cf k) y => some (.eval cf y k)
  | .ret (.prec _ _ _ 0 k) i => some (.ret k i)
  | .ret (.prec cg a y (d + 1) k) i =>
      some (.eval cg (Nat.pair a (Nat.pair y i)) (.prec cg a (y + 1) d k))
  | .ret (.rfind _ _ s k) 0 => some (.ret k s)
  | .ret (.rfind cf a s k) (_ + 1) => some (.eval cf (Nat.pair a (s + 1)) (.rfind cf a (s + 1) k))
  | .halt _ => none

/-- The rest of a primitive recursion: from the value `i` at `y`, do `d` more steps of `cg`. -/
def precFwd (cg : Code) (a : ℕ) : ℕ → ℕ → ℕ → Part ℕ
  | _, i, 0 => pure i
  | y, i, d + 1 => cg.eval (Nat.pair a (Nat.pair y i)) >>= fun j => precFwd cg a (y + 1) j d

/-- The rest of an unbounded search: the least `n ≥ s` with `cf (pair a n) = 0`. -/
def rfindFrom (cf : Code) (a s : ℕ) : Part ℕ :=
  (Nat.rfind fun n => (fun m => m = 0) <$> cf.eval (Nat.pair a (n + s))).map (· + s)

/-- The meaning of a continuation. -/
def K.eval : K → ℕ →. ℕ
  | .halt => pure
  | .pair₁ cg n k => fun x => cg.eval n >>= fun y => k.eval (Nat.pair x y)
  | .pair₂ x k => fun y => k.eval (Nat.pair x y)
  | .comp cf k => fun y => cf.eval y >>= k.eval
  | .prec cg a y d k => fun i => precFwd cg a y i d >>= k.eval
  | .rfind cf a s k => fun v => if v = 0 then k.eval s else rfindFrom cf a (s + 1) >>= k.eval

/-- The meaning of a configuration (its final state). -/
def Cfg.den : Cfg → Part Cfg
  | .eval c n k => Cfg.halt <$> (c.eval n >>= k.eval)
  | .ret k x => Cfg.halt <$> k.eval x
  | .halt x => pure (.halt x)

/-! ## Semantic lemmas -/

theorem precFwd_succ (cg : Code) (a : ℕ) (d : ℕ) : ∀ y i, precFwd cg a y i (d + 1) =
    precFwd cg a y i d >>= fun j => cg.eval (Nat.pair a (Nat.pair (y + d) j)) := by
  induction d with
  | zero => intro y i; simp [precFwd]
  | succ d ih =>
    intro y i
    have e1 : precFwd cg a y i (d + 1 + 1) = cg.eval (Nat.pair a (Nat.pair y i)) >>=
        fun j => precFwd cg a (y + 1) j (d + 1) := rfl
    have e2 : precFwd cg a y i (d + 1) = cg.eval (Nat.pair a (Nat.pair y i)) >>=
        fun j => precFwd cg a (y + 1) j d := rfl
    rw [e1, e2, bind_assoc]
    congr 1
    funext j
    rw [ih, show y + 1 + d = y + (d + 1) by omega]

/-- `prec` in forward form. -/
theorem prec_eval_fwd (cf cg : Code) (a t : ℕ) :
    (Code.prec cf cg).eval (Nat.pair a t) = cf.eval a >>= fun i => precFwd cg a 0 i t := by
  induction t with
  | zero => simp [precFwd]
  | succ t ih =>
    rw [Code.eval_prec_succ, ih, bind_assoc]
    congr 1
    funext i
    rw [precFwd_succ, Nat.zero_add]

theorem rfind'_eval (cf : Code) (n : ℕ) :
    (Code.rfind' cf).eval n = rfindFrom cf n.unpair.1 n.unpair.2 := rfl

/-- One unfolding of the search. -/
theorem rfindFrom_unfold (cf : Code) (a s : ℕ) : rfindFrom cf a s =
    cf.eval (Nat.pair a s) >>= fun v => if v = 0 then pure s else rfindFrom cf a (s + 1) := by
  ext x
  simp only [rfindFrom]
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := Part.mem_map_iff _ |>.1 hx
    obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hr
    cases r with
    | zero =>
      obtain ⟨v, hv, hv0⟩ := Part.mem_map_iff _ |>.1 h1
      simp only [decide_eq_true_eq] at hv0
      subst hv0
      refine Part.mem_bind_iff.2 ⟨0, by simpa using hv, ?_⟩
      simp
    | succ r =>
      obtain ⟨v, hv, hv0⟩ := Part.mem_map_iff _ |>.1 (h2 (Nat.zero_lt_succ r))
      simp only [decide_eq_false_iff_not] at hv0
      refine Part.mem_bind_iff.2 ⟨v, by simpa using hv, ?_⟩
      rw [if_neg hv0]
      refine Part.mem_map_iff _ |>.2 ⟨r, Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩, by omega⟩
      · simpa [Nat.add_right_comm, Nat.add_assoc] using h1
      · simpa [Nat.add_right_comm, Nat.add_assoc] using h2 (Nat.succ_lt_succ hm)
  · intro hx
    obtain ⟨v, hv, hx⟩ := Part.mem_bind_iff.1 hx
    by_cases h0 : v = 0
    · subst h0
      rw [if_pos rfl] at hx
      have hx : x = s := Part.mem_some_iff.1 hx
      subst hx
      refine Part.mem_map_iff _ |>.2 ⟨0, Nat.mem_rfind.2 ⟨?_, fun {m} hm => absurd hm (by omega)⟩,
        by omega⟩
      exact Part.mem_map_iff _ |>.2 ⟨0, by simpa using hv, by simp⟩
    · rw [if_neg h0] at hx
      obtain ⟨r, hr, rfl⟩ := Part.mem_map_iff _ |>.1 hx
      obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hr
      refine Part.mem_map_iff _ |>.2 ⟨r + 1, Nat.mem_rfind.2 ⟨?_, fun {m} hm => ?_⟩, by omega⟩
      · simpa [Nat.add_right_comm, Nat.add_assoc] using h1
      · cases m with
        | zero => exact Part.mem_map_iff _ |>.2 ⟨v, by simpa using hv, by simpa using h0⟩
        | succ m =>
          simpa [Nat.add_right_comm, Nat.add_assoc] using h2 (Nat.lt_of_succ_lt_succ hm)

/-! ## Soundness: the denotation is invariant -/

theorem eval_zero_apply (n : ℕ) : Code.eval .zero n = Part.some 0 := rfl

theorem step_den {s s' : Cfg} (h : step s = some s') : s.den = s'.den := by
  match s, h with
  | .eval .zero n k, h => simp [step] at h; subst h; simp [Cfg.den, eval_zero_apply]
  | .eval .succ n k, h => simp [step] at h; subst h; simp [Cfg.den, Code.eval]
  | .eval .left n k, h => simp [step] at h; subst h; simp [Cfg.den, Code.eval]
  | .eval .right n k, h => simp [step] at h; subst h; simp [Cfg.den, Code.eval]
  | .eval (.pair cf cg) n k, h =>
    simp [step] at h; subst h
    simp [Cfg.den, Code.eval, K.eval, seq_eq_bind_map, Part.bind_assoc, Part.bind_map]
  | .eval (.comp cf cg) n k, h =>
    simp [step] at h; subst h; simp [Cfg.den, Code.eval, K.eval, Part.bind_assoc]
  | .eval (.prec cf cg) n k, h =>
    simp [step] at h; subst h
    conv_lhs => rw [Cfg.den, ← Nat.pair_unpair n, prec_eval_fwd]
    simp only [Cfg.den, K.eval, bind_assoc]
  | .eval (.rfind' cf) n k, h =>
    simp [step] at h; subst h
    conv_lhs => rw [Cfg.den, rfind'_eval, rfindFrom_unfold, Nat.pair_unpair]
    simp only [Cfg.den, K.eval, bind_assoc]
    congr 2
    funext v
    split_ifs <;> simp
  | .ret .halt x, h => simp [step] at h; subst h; simp [Cfg.den, K.eval]
  | .ret (.pair₁ cg n k) x, h => simp [step] at h; subst h; simp [Cfg.den, K.eval]
  | .ret (.pair₂ x k) y, h => simp [step] at h; subst h; simp [Cfg.den, K.eval]
  | .ret (.comp cf k) y, h => simp [step] at h; subst h; simp [Cfg.den, K.eval]
  | .ret (.prec cg a y 0 k) i, h => simp [step] at h; subst h; simp [Cfg.den, K.eval, precFwd]
  | .ret (.prec cg a y (d + 1) k) i, h =>
    simp [step] at h; subst h; simp [Cfg.den, K.eval, precFwd, Part.bind_assoc]
  | .ret (.rfind cf a s k) 0, h => simp [step] at h; subst h; simp [Cfg.den, K.eval]
  | .ret (.rfind cf a s k) (v + 1), h =>
    simp [step] at h; subst h
    simp only [Cfg.den, K.eval, Nat.add_one_ne_zero, if_false]
    rw [rfindFrom_unfold, bind_assoc]
    congr 2
    funext v
    split_ifs <;> simp
  | .halt x, h => simp [step] at h

theorem reaches_den {s t : Cfg} (h : StateTransition.Reaches step s t) : s.den = t.den := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (step_den h)

theorem step_eq_none {s : Cfg} (h : step s = none) : ∃ x, s = .halt x := by
  match s, h with
  | .halt x, _ => exact ⟨x, rfl⟩
  | .eval c n k, h => cases c <;> simp [step] at h
  | .ret k x, h =>
    cases k with
    | prec cg a y d k => cases d <;> simp [step] at h
    | rfind cf a s k => cases x <;> simp [step] at h
    | _ => simp [step] at h

theorem mem_den_of_mem_eval {s t : Cfg} (h : t ∈ StateTransition.eval step s) : t ∈ s.den := by
  obtain ⟨hr, ht⟩ := StateTransition.mem_eval.1 h
  obtain ⟨x, rfl⟩ := step_eq_none ht
  rw [reaches_den hr]
  exact Part.mem_some _

/-! ## Completeness -/

theorem eval_eq_of_step {s s' : Cfg} (h : step s = some s') :
    StateTransition.eval step s = StateTransition.eval step s' :=
  StateTransition.reaches_eval (Relation.ReflTransGen.single (show s' ∈ step s from h))

theorem eval_halt (x : ℕ) : StateTransition.eval step (.halt x) = pure (.halt x) :=
  Part.eq_some_iff.2 (StateTransition.mem_eval.2 ⟨Relation.ReflTransGen.refl, rfl⟩)

/-- Every code terminates correctly in the machine. -/
def Ok (c : Code) : Prop :=
  ∀ n k x, x ∈ c.eval n → StateTransition.eval step (.eval c n k) = StateTransition.eval step (.ret k x)

theorem precLoop_ok {cg : Code} (hcg : Ok cg) (a : ℕ) (k : K) :
    ∀ d y i x, x ∈ precFwd cg a y i d →
      StateTransition.eval step (.ret (.prec cg a y d k) i) = StateTransition.eval step (.ret k x) := by
  intro d
  induction d with
  | zero =>
    intro y i x hx
    have : x = i := Part.mem_some_iff.1 hx
    subst this
    exact eval_eq_of_step rfl
  | succ d ih =>
    intro y i x hx
    obtain ⟨j, hj, hx⟩ := Part.mem_bind_iff.1 hx
    rw [eval_eq_of_step rfl, hcg _ _ _ hj, ih _ _ _ hx]

theorem rfindLoop_ok {cf : Code} (hcf : Ok cf) (a : ℕ) (k : K) :
    ∀ r s, r ∈ Nat.rfind (fun n => (fun m => m = 0) <$> cf.eval (Nat.pair a (n + s))) →
      ∀ v ∈ cf.eval (Nat.pair a s),
      StateTransition.eval step (.ret (.rfind cf a s k) v) =
        StateTransition.eval step (.ret k (r + s)) := by
  intro r
  induction r with
  | zero =>
    intro s hr v hv
    obtain ⟨h1, -⟩ := Nat.mem_rfind.1 hr
    obtain ⟨w, hw, hw0⟩ := Part.mem_map_iff _ |>.1 h1
    simp only [decide_eq_true_eq, Nat.zero_add] at hw0 hw
    subst hw0
    have : v = 0 := Part.mem_unique hv hw
    subst this
    rw [eval_eq_of_step rfl, Nat.zero_add]
  | succ r ih =>
    intro s hr v hv
    obtain ⟨h1, h2⟩ := Nat.mem_rfind.1 hr
    obtain ⟨w, hw, hw0⟩ := Part.mem_map_iff _ |>.1 (h2 (Nat.zero_lt_succ r))
    simp only [decide_eq_false_iff_not, Nat.zero_add] at hw0 hw
    have hv0 : v ≠ 0 := by rw [Part.mem_unique hv hw]; exact hw0
    obtain ⟨v', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv0
    have hr' : r ∈ Nat.rfind (fun n => (fun m => m = 0) <$> cf.eval (Nat.pair a (n + (s + 1)))) :=
      Nat.mem_rfind.2 ⟨by simpa [Nat.add_right_comm, Nat.add_assoc] using h1,
        fun {m} hm => by simpa [Nat.add_right_comm, Nat.add_assoc] using h2 (Nat.succ_lt_succ hm)⟩
    obtain ⟨u, hu⟩ : ∃ u, u ∈ cf.eval (Nat.pair a (s + 1)) := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · obtain ⟨u, hu, -⟩ := Part.mem_map_iff _ |>.1 (Nat.mem_rfind.1 hr').1
        exact ⟨u, by simpa using hu⟩
      · obtain ⟨u, hu, -⟩ := Part.mem_map_iff _ |>.1 ((Nat.mem_rfind.1 hr').2 hpos)
        exact ⟨u, by simpa using hu⟩
    rw [eval_eq_of_step rfl, hcf _ _ _ hu, ih _ hr' _ hu, Nat.add_right_comm, Nat.add_assoc]

theorem rfindFrom_loop_ok {cf : Code} (hcf : Ok cf) (a s : ℕ) (k : K) {x : ℕ}
    (hx : x ∈ rfindFrom cf a s) {v : ℕ} (hv : v ∈ cf.eval (Nat.pair a s)) :
    StateTransition.eval step (.ret (.rfind cf a s k) v) = StateTransition.eval step (.ret k x) := by
  obtain ⟨r, hr, rfl⟩ := Part.mem_map_iff _ |>.1 hx
  exact rfindLoop_ok hcf a k r s hr v hv

theorem rfindFrom_dom {cf : Code} {a s x : ℕ} (hx : x ∈ rfindFrom cf a s) :
    ∃ v, v ∈ cf.eval (Nat.pair a s) := by
  rw [rfindFrom_unfold] at hx
  obtain ⟨v, hv, -⟩ := Part.mem_bind_iff.1 hx
  exact ⟨v, hv⟩

theorem code_ok (c : Code) : Ok c := by
  induction c with
  | zero =>
    intro n k x hx
    have : x = 0 := Part.mem_some_iff.1 hx
    subst this; exact eval_eq_of_step rfl
  | succ =>
    intro n k x hx
    have : x = n + 1 := Part.mem_some_iff.1 hx
    subst this; exact eval_eq_of_step rfl
  | left =>
    intro n k x hx
    have : x = n.unpair.1 := Part.mem_some_iff.1 hx
    subst this; exact eval_eq_of_step rfl
  | right =>
    intro n k x hx
    have : x = n.unpair.2 := Part.mem_some_iff.1 hx
    subst this; exact eval_eq_of_step rfl
  | pair cf cg hf hg =>
    intro n k x hx
    simp only [Code.eval, seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc] at hx
    obtain ⟨x1, hx1, hx⟩ := Part.mem_bind_iff.1 hx
    simp only [Function.comp, pure_bind] at hx
    obtain ⟨x2, hx2, hx⟩ := Part.mem_bind_iff.1 hx
    have : x = Nat.pair x1 x2 := Part.mem_some_iff.1 hx
    subst this
    rw [eval_eq_of_step rfl, hf _ _ _ hx1, eval_eq_of_step rfl, hg _ _ _ hx2, eval_eq_of_step rfl]
  | comp cf cg hf hg =>
    intro n k x hx
    obtain ⟨y, hy, hx⟩ := Part.mem_bind_iff.1 hx
    rw [eval_eq_of_step rfl, hg _ _ _ hy, eval_eq_of_step rfl, hf _ _ _ hx]
  | prec cf cg hf hg =>
    intro n k x hx
    rw [← Nat.pair_unpair n, prec_eval_fwd] at hx
    obtain ⟨i, hi, hx⟩ := Part.mem_bind_iff.1 hx
    rw [eval_eq_of_step rfl, hf _ _ _ hi, precLoop_ok hg _ _ _ _ _ _ hx]
  | rfind' cf hf =>
    intro n k x hx
    rw [rfind'_eval] at hx
    obtain ⟨v, hv⟩ := rfindFrom_dom hx
    rw [Nat.pair_unpair] at hv
    rw [eval_eq_of_step rfl, hf _ _ _ hv]
    rw [← Nat.pair_unpair n] at hv
    exact rfindFrom_loop_ok hf _ _ k hx hv

theorem cont_ok (k : K) : ∀ x z, z ∈ k.eval x →
    StateTransition.eval step (.ret k x) = pure (.halt z) := by
  induction k with
  | halt =>
    intro x z hz
    have : z = x := Part.mem_some_iff.1 hz
    subst this
    rw [eval_eq_of_step rfl, eval_halt]
  | pair₁ cg n k ih =>
    intro x z hz
    obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 hz
    rw [eval_eq_of_step rfl, code_ok cg _ _ _ hy, eval_eq_of_step rfl, ih _ _ hz]
  | pair₂ x0 k ih =>
    intro x z hz
    rw [eval_eq_of_step rfl, ih _ _ hz]
  | comp cf k ih =>
    intro x z hz
    obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 hz
    rw [eval_eq_of_step rfl, code_ok cf _ _ _ hy, ih _ _ hz]
  | prec cg a y d k ih =>
    intro x z hz
    obtain ⟨r, hr, hz⟩ := Part.mem_bind_iff.1 hz
    rw [precLoop_ok (code_ok cg) a k d y x r hr, ih _ _ hz]
  | rfind cf a s k ih =>
    intro x z hz
    cases x with
    | zero =>
      simp only [K.eval, if_true] at hz
      rw [eval_eq_of_step rfl, ih _ _ hz]
    | succ v =>
      simp only [K.eval, Nat.add_one_ne_zero, if_false] at hz
      obtain ⟨r, hr, hz⟩ := Part.mem_bind_iff.1 hz
      obtain ⟨u, hu⟩ := rfindFrom_dom hr
      rw [eval_eq_of_step rfl, code_ok cf _ _ _ hu, rfindFrom_loop_ok (code_ok cf) _ _ k hr hu,
        ih _ _ hz]

/-! ## Main theorems -/

/-- The machine computes the denotation of every configuration. -/
theorem eval_step_eq_den (s : Cfg) : StateTransition.eval step s = s.den := by
  ext t
  constructor
  · exact mem_den_of_mem_eval
  · intro ht
    match s, ht with
    | .halt x, ht => rw [eval_halt]; exact ht
    | .ret k x, ht =>
      obtain ⟨z, hz, rfl⟩ := Part.mem_map_iff _ |>.1 ht
      rw [cont_ok k x z hz]; exact Part.mem_some _
    | .eval c n k, ht =>
      obtain ⟨z, hz, rfl⟩ := Part.mem_map_iff _ |>.1 ht
      obtain ⟨y, hy, hz⟩ := Part.mem_bind_iff.1 hz
      rw [code_ok c n k y hy, cont_ok k y z hz]; exact Part.mem_some _

/-- Correctness of the machine: `eval c n k` halts with `c.eval n >>= k.eval`. -/
theorem eval_step_eval (c : Code) (n : ℕ) (k : K) :
    StateTransition.eval step (.eval c n k) = Cfg.halt <$> (c.eval n >>= k.eval) :=
  eval_step_eq_den _

theorem eval_step_ret (k : K) (x : ℕ) :
    StateTransition.eval step (.ret k x) = Cfg.halt <$> k.eval x :=
  eval_step_eq_den _

/-- Corollary: started on `eval c n halt`, the machine halts with `c.eval n`. -/
theorem eval_step_eval_halt (c : Code) (n : ℕ) :
    StateTransition.eval step (.eval c n .halt) = Cfg.halt <$> c.eval n := by
  rw [eval_step_eval]
  simp [K.eval, Part.bind_some_eq_map]

end PC

end Exec
