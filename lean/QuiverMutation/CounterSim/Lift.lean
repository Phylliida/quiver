import QuiverMutation.CounterSim.Machine

/-!
# State splitting, branches and tests (P6 proof, §§1.1–1.2, Lemma 1)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §1.

We use a *uniform* state split (a variant of §1.1 that splits every non-halting state): the lifted
states are `q^0, q^1` for `q < s` and one copy `HALT^0` (`LState s = Option (Fin s × Bool)`, `none` =
HALT). Every branch goes from `q^e` to `p^{1-e}` (or to HALT), so source and destination always differ.
Branches are indexed by `Br s = Option (Fin s × Bool × Bool)`: `some (q, e, false)` is the INC resp.
decrement branch at `q^e`, `some (q, e, true)` the zero branch (a dummy for INC states), and `none` is a
global dummy (so there are always `J = 4s + 1 ≥ 1` branches, `2J ≥ 2` gates).

* `Machine.lstep`, `step_proj`: lifted steps project to machine steps; `haltsIn_proj_iff`.
* `enc`: the vector `z = (counters, one-hot state)`.
* `BrD.ell`, `BrD.lam`, `BrD.tval`: the tests `ℓ_{rg}`, coefficients `λ_{rg}`, `t_r` (table of §1.2).
* `BrD.tval_enc` (**Lemma 1**): `t_r = 1` on the domain, `-1` on the image, `0` elsewhere.
-/

namespace CounterSim

variable {m s : ℕ}

/-- Lifted states: `some (q, e)` is `q^e`, `none` is `HALT^0`. -/
abbrev LState (s : ℕ) := Option (Fin s × Bool)

/-- Coordinates of `z`: counters, then one-hot lifted states. -/
abbrev Coord (m s : ℕ) := Fin m ⊕ LState s

/-- Branch indices (`none` is the global dummy branch). -/
abbrev Br (s : ℕ) := Option (Fin s × Bool × Bool)

/-- The copy `q^e` of a state (HALT has the single copy `none`). -/
def liftQ (q : Fin (s + 1)) (e : Bool) : LState s :=
  if h : (q : ℕ) < s then some (⟨q, h⟩, e) else none

/-- Forget the superscript. -/
def projQ : LState s → Fin (s + 1)
  | none => Fin.last s
  | some (q, _) => q.castSucc

@[simp] lemma projQ_liftQ (q : Fin (s + 1)) (e : Bool) : projQ (liftQ q e) = q := by
  unfold liftQ
  split_ifs with h
  · ext; simp [projQ]
  · ext; simp [projQ]; omega

lemma liftQ_ne_some (q : Fin (s + 1)) (e : Bool) (p : Fin s) : liftQ q (!e) ≠ some (p, e) := by
  unfold liftQ
  split_ifs
  · simp
  · simp

/-- Lifted configurations. -/
@[ext] structure LConfig (m s : ℕ) where
  q : LState s
  r : Fin m → ℕ
  deriving DecidableEq

/-- Projection to machine configurations. -/
def LConfig.proj (c : LConfig m s) : Config m s := ⟨projQ c.q, c.r⟩

/-- The lift of a configuration, in copy zero. -/
def liftC (C : Config m s) : LConfig m s := ⟨liftQ C.q false, C.r⟩

/-- The lifted terminal configuration `(HALT^0, 0)`. -/
def lterminal : LConfig m s := ⟨none, 0⟩

@[simp] lemma proj_liftC (C : Config m s) : (liftC C).proj = C := by
  simp [liftC, LConfig.proj]

lemma proj_eq_terminal_iff (c : LConfig m s) : c.proj = terminal ↔ c = lterminal := by
  constructor
  · intro h
    rcases c with ⟨q, r⟩
    simp only [LConfig.proj, terminal, Config.mk.injEq] at h
    obtain ⟨hq, rfl⟩ := h
    cases q with
    | none => rfl
    | some p =>
      simp only [projQ] at hq
      have := congrArg Fin.val hq
      simp at this; omega
  · rintro rfl; rfl

@[simp] lemma liftC_terminal : liftC (terminal : Config m s) = lterminal := by
  simp [liftC, terminal, lterminal, liftQ]

namespace Machine

variable (M : Machine m s)

/-- One lifted step: `q^e` executes the instruction of `q` and moves to copy `1 - e`. -/
def lstep (c : LConfig m s) : Option (LConfig m s) :=
  match c.q with
  | none => none
  | some (q, e) =>
    match M q with
    | .inc i q' => some ⟨liftQ q' (!e), Function.update c.r i (c.r i + 1)⟩
    | .jzdec i q' q'' =>
      if c.r i = 0 then some ⟨liftQ q'' (!e), c.r⟩
      else some ⟨liftQ q' (!e), Function.update c.r i (c.r i - 1)⟩

/-- Lifted steps project to machine steps (§1.1). -/
theorem step_proj (c : LConfig m s) : M.step c.proj = (M.lstep c).map LConfig.proj := by
  rcases c with ⟨q, r⟩
  cases q with
  | none => simp [step, lstep, LConfig.proj, projQ]
  | some p =>
    obtain ⟨q, e⟩ := p
    have hq : ((q.castSucc : Fin (s + 1)) : ℕ) < s := by simp
    have hM : M ⟨(q.castSucc : Fin (s + 1)), hq⟩ = M q := rfl
    simp only [step, LConfig.proj, projQ, lstep, dif_pos hq, hM]
    cases M q with
    | inc i q' => simp [LConfig.proj]
    | jzdec i q' q'' => by_cases h : r i = 0 <;> simp [h, LConfig.proj]

/-- Lifted runs. -/
def lrunN : ℕ → LConfig m s → Option (LConfig m s)
  | 0, c => some c
  | t + 1, c => (M.lstep c).bind (lrunN t)

theorem runN_proj (t : ℕ) (c : LConfig m s) : M.runN t c.proj = (M.lrunN t c).map LConfig.proj := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [runN, lrunN, step_proj]
    cases M.lstep c with
    | none => rfl
    | some c' => simp [ih]

/-- Halting is preserved by lifting, with the same running time. -/
theorem haltsIn_proj_iff (t : ℕ) (c : LConfig m s) :
    M.HaltsIn c.proj t ↔ M.lrunN t c = some lterminal := by
  rw [HaltsIn, runN_proj]
  cases M.lrunN t c with
  | none => simp
  | some c' => simp [proj_eq_terminal_iff]

/-- Undirected lifted walks (with stutters) project to undirected machine walks. -/
inductive LWalk : ℕ → LConfig m s → LConfig m s → Prop
  | nil (c : LConfig m s) : LWalk 0 c c
  | cons {n : ℕ} {c c' c'' : LConfig m s} :
      (c = c' ∨ M.lstep c = some c' ∨ M.lstep c' = some c) → LWalk n c' c'' → LWalk (n + 1) c c''

theorem LWalk.proj {n : ℕ} {c c' : LConfig m s} (h : M.LWalk n c c') : M.UWalk n c.proj c'.proj := by
  induction h with
  | nil c => exact UWalk.nil _
  | @cons n c c' c'' hs _ ih =>
    refine UWalk.cons ?_ ih
    rcases hs with rfl | hf | hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (by rw [step_proj, hf]; rfl))
    · exact Or.inr (Or.inr (by rw [step_proj, hb]; rfl))

end Machine

/-! ### The vector `z` -/

/-- `z(c)`: counters followed by the one-hot lifted state. -/
def enc (c : LConfig m s) : Coord m s → ℤ
  | .inl i => (c.r i : ℤ)
  | .inr p => if c.q = p then 1 else 0

lemma enc_injective : Function.Injective (enc : LConfig m s → Coord m s → ℤ) := by
  intro c c' h
  rcases c with ⟨q, r⟩
  rcases c' with ⟨q', r'⟩
  have hr : r = r' := by
    funext i
    have := congrFun h (.inl i)
    simp only [enc] at this
    exact_mod_cast this
  have hq : q = q' := by
    have := congrFun h (.inr q)
    simp only [enc, if_pos rfl] at this
    by_contra hne
    rw [if_neg (Ne.symm hne)] at this
    exact one_ne_zero this
  rw [hr, hq]

/-! ### Branch descriptors and tests -/

/-- The kind of a (non-dummy) branch. -/
inductive Kind
  | inc | dec | zero
  deriving DecidableEq

/-- A non-dummy branch: kind, source `a`, destination `b`, counter `n`. -/
structure BrD (m s : ℕ) where
  kind : Kind
  a : LState s
  b : LState s
  n : Fin m

namespace BrD

variable (d : BrD m s)

/-- The tests `ℓ_{r1}, ℓ_{r2}, ℓ_{r3}` (indices `0, 1, 2`), table of §1.2. -/
def ell (g : Fin 3) (z : Coord m s → ℤ) : ℤ :=
  match d.kind, g with
  | .inc, 0 => z (.inr d.a) - z (.inr d.b)
  | .inc, 1 => z (.inl d.n) + z (.inr d.b)
  | .inc, 2 => z (.inl d.n)
  | .dec, 0 => z (.inr d.a) - z (.inr d.b)
  | .dec, 1 => z (.inl d.n) + z (.inr d.a)
  | .dec, 2 => z (.inl d.n)
  | .zero, 0 => z (.inl d.n) + z (.inr d.a)
  | .zero, 1 => z (.inl d.n) + z (.inr d.b)
  | .zero, 2 => 0

/-- The coefficients `λ_{rg}`. -/
def lam (g : Fin 3) : ℤ :=
  match d.kind, g with
  | .inc, 0 => 1 | .inc, 1 => 1 | .inc, 2 => -1
  | .dec, 0 => 1 | .dec, 1 => -1 | .dec, 2 => 1
  | .zero, 0 => 1 | .zero, 1 => -1 | .zero, 2 => 0

/-- `δ`: `+1` for increments, `-1` for decrements, `0` for zero branches. -/
def delta : ℤ := match d.kind with | .inc => 1 | .dec => -1 | .zero => 0

/-- The displacement `d_r = e_b - e_a + δ e_n`. -/
def disp : Coord m s → ℤ := fun c =>
  (if c = .inr d.b then 1 else 0) - (if c = .inr d.a then 1 else 0) +
    d.delta * (if c = .inl d.n then 1 else 0)

/-- `t_r(z) = Σ_g λ_{rg} sgn ℓ_{rg}(z)`. -/
def tval (z : Coord m s → ℤ) : ℤ :=
  d.lam 0 * (d.ell 0 z).sign + d.lam 1 * (d.ell 1 z).sign + d.lam 2 * (d.ell 2 z).sign

/-- The tests are linear. -/
lemma ell_add_smul (g : Fin 3) (z w : Coord m s → ℤ) (c : ℤ) :
    d.ell g (z + c • w) = d.ell g z + c * d.ell g w := by
  rcases d with ⟨k, a, b, n⟩
  fin_cases g <;> cases k <;> simp [ell] <;> ring

/-- Branch domain: the configurations at which this branch is taken. -/
def Dom (c : LConfig m s) : Prop :=
  c.q = d.a ∧ match d.kind with
    | .inc => True
    | .dec => 0 < c.r d.n
    | .zero => c.r d.n = 0

/-- Branch image. -/
def Img (c : LConfig m s) : Prop :=
  c.q = d.b ∧ match d.kind with
    | .inc => 0 < c.r d.n
    | .dec => True
    | .zero => c.r d.n = 0

/-- The counter update of the branch. -/
def upd (r : Fin m → ℕ) : Fin m → ℕ :=
  match d.kind with
  | .inc => Function.update r d.n (r d.n + 1)
  | .dec => Function.update r d.n (r d.n - 1)
  | .zero => r

/-- Taking the branch. -/
def fwd (c : LConfig m s) : LConfig m s := ⟨d.b, d.upd c.r⟩

/-- The inverse counter update. -/
def dnd (r : Fin m → ℕ) : Fin m → ℕ :=
  match d.kind with
  | .inc => Function.update r d.n (r d.n - 1)
  | .dec => Function.update r d.n (r d.n + 1)
  | .zero => r

/-- Undoing the branch. -/
def bwd (c : LConfig m s) : LConfig m s := ⟨d.a, d.dnd c.r⟩

private lemma sign_natCast_add_one (N : ℕ) : ((N : ℤ) + 1).sign = 1 :=
  Int.sign_eq_one_of_pos (by omega)

open Classical in
/-- **Lemma 1.** On valid lifted configurations `t_r` is `1` on the branch domain, `-1` on its
image and `0` elsewhere. -/
theorem tval_enc (hab : d.a ≠ d.b) (c : LConfig m s) :
    d.tval (enc c) = if d.Dom c then 1 else if d.Img c then -1 else 0 := by
  rcases d with ⟨k, a, b, n⟩
  simp only at hab
  rcases c with ⟨q, r⟩
  simp only [tval, ell, lam, Dom, Img, enc]
  by_cases hqa : q = a
  · subst hqa
    have hqb : ¬ q = b := hab
    rcases Nat.eq_zero_or_pos (r n) with h0 | hpos
    · cases k <;> simp [hqb, h0]
    · have h1 : ((r n : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hpos)
      have h2 : ((r n : ℤ) + 1).sign = 1 := sign_natCast_add_one _
      have hne : r n ≠ 0 := by omega
      cases k <;> simp [hqb, h1, h2, hne, hpos]
  · by_cases hqb : q = b
    · subst hqb
      rcases Nat.eq_zero_or_pos (r n) with h0 | hpos
      · cases k <;> simp [hqa, h0]
      · have h1 : ((r n : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hpos)
        have h2 : ((r n : ℤ) + 1).sign = 1 := sign_natCast_add_one _
        have hne : r n ≠ 0 := by omega
        cases k <;> simp [hqa, h1, h2, hne, hpos]
    · cases k <;> simp [hqa, hqb]

lemma enc_fwd (hab : d.a ≠ d.b) {c : LConfig m s} (hc : d.Dom c) :
    enc (d.fwd c) = enc c + d.disp := by
  rcases d with ⟨k, a, b, n⟩
  simp only at hab
  rcases c with ⟨q, r⟩
  obtain ⟨rfl, hk⟩ := hc
  dsimp only at hab hk
  funext x
  rcases x with i | p
  · by_cases hi : i = n
    · subst hi
      cases k <;> simp [enc, fwd, upd, disp, delta] at hk ⊢
      omega
    · cases k <;> simp [enc, fwd, upd, disp, hi]
  · by_cases hpb : p = b
    · subst hpb; simp [enc, fwd, disp, hab, Ne.symm hab]
    · by_cases hpq : p = q
      · subst hpq; simp [enc, fwd, disp, hpb, hab, Ne.symm hab]
      · simp [enc, fwd, disp, hpb, hpq, Ne.symm hpb, Ne.symm hpq]

lemma dom_bwd {c : LConfig m s} (hc : d.Img c) : d.Dom (d.bwd c) ∧ d.fwd (d.bwd c) = c := by
  rcases d with ⟨k, a, b, n⟩
  rcases c with ⟨q, r⟩
  obtain ⟨rfl, hk⟩ := hc
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · cases k <;> simp [bwd, dnd] at hk ⊢
    exact hk
  · cases k
    · simp only [fwd, bwd, upd, dnd]
      congr 1
      funext i; by_cases hi : i = n
      · subst hi; simp at hk ⊢; omega
      · simp [hi]
    · simp only [fwd, bwd, upd, dnd]
      congr 1
      funext i; by_cases hi : i = n
      · subst hi; simp
      · simp [hi]
    · rfl

lemma img_fwd (hab : d.a ≠ d.b) {c : LConfig m s} (hc : d.Dom c) : d.Img (d.fwd c) ∧ ¬ d.Dom (d.fwd c) := by
  rcases d with ⟨k, a, b, n⟩
  simp only at hab
  rcases c with ⟨q, r⟩
  obtain ⟨rfl, hk⟩ := hc
  refine ⟨⟨rfl, ?_⟩, fun h => Ne.symm hab h.1⟩
  cases k <;> simp [fwd, upd] at hk ⊢
  exact hk

end BrD

end CounterSim
