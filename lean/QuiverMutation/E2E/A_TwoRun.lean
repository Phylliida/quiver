import QuiverMutation.E2E.A_TwoCert

/-!
# E2E (A2): the checked runner

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A2). The two-test certificate is sound only for bases whose roots generate
every `e_k` (`RR`). For an arbitrary input the computable macro-step `jumpC` is a strategy step only when its input
satisfies `Inv` and `GDivOK` (`val_jumpC`, `jumpN_spec`), so the runner `runWildC2` checks both before every step
(`validC`: norms `2` and heights in `[h_min, h_min 2^X]`, `2n` sign queries; the Euclidean quotient bound of every
positive pair, `3n²` sign queries), besides the entry cap of `runWildC`.

* `validC_iff`: with an exact oracle, `validC` decides `Inv ∧ GDivOK`;
* `runWildC2_sound`: a `true` answer comes from a checked trace (`TraceV`) whose end the certificate accepts;
* **`traceV_RR`**: along a checked trace driven by an exact oracle, the generated roots only grow (`val_jumpC`,
  `jumpN_spec`, `gpath_RR`);
* `runWildC2_complete`: the copy of `runWildC_complete`, the checks being discharged by `Inv`/`GDivOK`;
* `cost_runWildC2_le`: fuel `f` costs at most `f (n² + C_valid + C_jump) + C_cert`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The validity check -/

section Valid

variable (A : Mat n) (O : RawO n) (D : ℕ) (w : Vec n) (X E : ℕ)

/-- One position: norm `2` and height in `[h_min, h_min 2^X]` (`h_min = ψ(w)/D`), two sign queries. -/
def posOkC (v : Vec n) : Costed Bool := do
  tick (2 * n * n + 4 * n)
  let s1 ← O.lin ((D : ℤ) • v - w)
  let s2 ← O.lin ((2 : ℤ) ^ X • w - (D : ℤ) • v)
  pure (decide (bil A v v = 2) && decide (s1 ≠ SignType.neg) && decide (s2 ≠ SignType.neg))

/-- One ordered pair: the Euclidean quotient bound of `GDivOK`, three sign queries. -/
def pairOkC (x y : Vec n) : Costed Bool := do
  tick (4 * n * n + 6 * n)
  let s1 ← O.lin (y - x)
  let s2 ← O.lin ((2 : ℤ) • x - y)
  let s3 ← O.lin (x - ((2 * E + 2 : ℕ) : ℤ) • (y - x))
  pure (!(decide (0 < bil A x y) && decide (s1 = SignType.pos) && decide (bil A y x = 2) &&
      decide (s2 = SignType.pos)) || decide (s3 = SignType.neg))

/-- **The validity check** of a configuration (`Inv` and `GDivOK`). -/
def validC (c : GCfg n) : Costed Bool := do
  let a ← allC (List.finRange n) fun k => posOkC A O D w X (c.st k)
  let b ← allC (List.finRange n) fun i => allC (List.finRange n) fun j =>
    if i = j then pure true else pairOkC A O E (c.st i) (c.st j)
  pure (a && b)

end Valid

section ValidSpec

variable {A : Mat n} {φ : Fin n → ℝ} (O : Oracle φ) {D : ℕ} {w : Vec n} {X E : ℕ} {hmin : ℝ}

lemma val_posOkC (hD : 0 < D) (hmw : hmin = ev φ w / D) (v : Vec n) :
    (posOkC A O.toRawO D w X v).val = true ↔
      bil A v v = 2 ∧ hmin ≤ ev φ v ∧ ev φ v ≤ hmin * 2 ^ X := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold posOkC
  simp only [val_bind, val_pure, O.lin_spec, ne_eq, sign_eq_neg_iff', not_lt, Bool.and_eq_true,
    decide_eq_true_eq]
  rw [ev_sub', ev_sub', ev_smul, ev_smul]
  push_cast
  have e1 : hmin ≤ ev φ v ↔ 0 ≤ (D : ℝ) * ev φ v - ev φ w := by
    rw [hmw, div_le_iff₀ hD']; constructor <;> intro h <;> linarith
  have e2 : ev φ v ≤ hmin * 2 ^ X ↔ 0 ≤ 2 ^ X * ev φ w - (D : ℝ) * ev φ v := by
    rw [hmw, div_mul_eq_mul_div, le_div_iff₀ hD']; constructor <;> intro h <;> linarith
  rw [e1, e2]
  tauto

lemma val_pairOkC (x y : Vec n) :
    (pairOkC A O.toRawO E x y).val = true ↔
      (0 < bil A x y → ev φ x < ev φ y → bil A y x = 2 → ev φ y < 2 * ev φ x →
        ev φ (x - ((2 * E + 2 : ℕ) : ℤ) • (y - x)) < 0) := by
  unfold pairOkC
  simp only [val_bind, val_pure, O.lin_spec, sign_eq_pos_iff', sign_eq_neg_iff', Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq]
  rw [ev_sub', ev_sub', ev_smul]
  push_cast
  constructor
  · rintro (h | h) h1 h2 h3 h4
    · rcases h with ((h | h) | h) | h
      · exact absurd h1 h
      · exact absurd (by linarith) h
      · exact absurd h3 h
      · exact absurd (by linarith) h
    · exact h
  · intro h
    by_cases h1 : 0 < bil A x y
    · by_cases h2 : ev φ x < ev φ y
      · by_cases h3 : bil A y x = 2
        · by_cases h4 : ev φ y < 2 * ev φ x
          · exact Or.inr (h h1 h2 h3 h4)
          · exact Or.inl (Or.inr (by linarith))
        · exact Or.inl (Or.inl (Or.inr h3))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (by linarith))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))

/-- **The validity check decides `Inv ∧ GDivOK`**, for an exact oracle and `h_min = ψ(w)/D > 0`. -/
theorem validC_iff (hD : 0 < D) (hmw : hmin = ev φ w / D) (hm : 0 < hmin) (c : GCfg n) :
    (validC A O.toRawO D w X E c).val = true ↔ Inv A φ hmin X c ∧ GDivOK A φ E c.st := by
  unfold validC
  simp only [val_bind, val_pure, val_allC, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_imp_iff]
  have hpair : ∀ i j, ((if i = j then pure true else pairOkC A O.toRawO E (c.st i) (c.st j) : Costed Bool).val
      = true ↔ (i ≠ j → (0 < bil A (c.st i) (c.st j) → ev φ (c.st i) < ev φ (c.st j) →
        bil A (c.st j) (c.st i) = 2 → ev φ (c.st j) < 2 * ev φ (c.st i) →
        ev φ (c.st i - ((2 * E + 2 : ℕ) : ℤ) • (c.st j - c.st i)) < 0))) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · rw [if_neg hij, val_pairOkC]; simp [hij]
  simp only [val_posOkC O hD hmw, hpair]
  constructor
  · rintro ⟨hpos, hpr⟩
    have hI : Inv A φ hmin X c := ⟨fun k => (hpos k).1, fun k => (hpos k).2.1, fun k => (hpos k).2.2⟩
    refine ⟨hI, fun i j hij h1 h2 ⟨h3, h4⟩ => ?_⟩
    have hneg := hpr i j hij h1 h2 h3 h4
    rw [ev_sub', ev_smul, ev_sub'] at hneg
    have hx : 0 < ev φ (c.st i) := lt_of_lt_of_le hm (hI.hle i)
    have hyx : 0 < ev φ (c.st j - c.st i) := by rw [ev_sub']; linarith
    unfold divK
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg hx.le hyx.le)
    · have h' : ev φ (c.st i) / ev φ (c.st j - c.st i) < (((2 * (E : ℤ) + 1 + 1 : ℤ)) : ℝ) := by
        rw [div_lt_iff₀ hyx, ev_sub']; push_cast at hneg ⊢; linarith
      have := Int.floor_lt.2 h'
      omega
  · rintro ⟨hI, hdiv⟩
    refine ⟨fun k => ⟨hI.diag k, hI.hle k, hI.hX k⟩, fun i j hij h1 h2 h3 h4 => ?_⟩
    obtain ⟨-, hk⟩ := hdiv i j hij h1 h2 ⟨h3, h4⟩
    have hx : 0 < ev φ (c.st i) := lt_of_lt_of_le hm (hI.hle i)
    have hyx : 0 < ev φ (c.st j - c.st i) := by rw [ev_sub']; linarith
    unfold divK at hk
    have h1 := Int.lt_floor_add_one (ev φ (c.st i) / ev φ (c.st j - c.st i))
    have h2 : ((⌊ev φ (c.st i) / ev φ (c.st j - c.st i)⌋ : ℤ) : ℝ) ≤ ((2 * E + 1 : ℤ) : ℝ) := by
      exact_mod_cast hk
    have hlt : ev φ (c.st i) / ev φ (c.st j - c.st i) < 2 * (E : ℝ) + 2 := by push_cast at h2; linarith
    rw [div_lt_iff₀ hyx] at hlt
    rw [ev_sub', ev_smul, ev_sub']
    rw [ev_sub'] at hlt
    push_cast
    nlinarith

end ValidSpec

/-! ### The runner -/

section Runner

variable (A : Mat n) (O : RawO n) (D : ℕ) (w : Vec n) (X E : ℕ) (cert : (Fin n → Vec n) → Costed Bool)

/-- **The checked runner**: with fuel `f`, the entry cap `E`, the validity check, one macro-step `jumpC`; at `none`
the certificate `cert` on the state, at `some c'` continue. Out of fuel, over the cap, or invalid: `false`. -/
def runWildC2 : ℕ → GCfg n → Costed Bool
  | 0, _ => pure false
  | f + 1, c => do
    tick (n * n)
    if ∀ i a, |c.st i a| ≤ (E : ℤ) then do
      let ok ← validC A O D w X E c
      if ok then do
        let r ← jumpC A O D w X E c
        match r with
        | none => cert c.st
        | some c' => runWildC2 f c'
      else pure false
    else pure false

/-- **Checked traces**: from `c`, valid states joined by `jumpC` steps, ending where `jumpC` answers `none`. -/
inductive TraceV : GCfg n → (Fin n → Vec n) → Prop
  | stop {c : GCfg n} : (validC A O D w X E c).val = true → (jumpC A O D w X E c).val = none → TraceV c c.st
  | next {c c' : GCfg n} {Γ : Fin n → Vec n} : (validC A O D w X E c).val = true →
      (jumpC A O D w X E c).val = some c' → TraceV c' Γ → TraceV c Γ

variable {A O D w X E cert}

/-- **Soundness of the runner**: a `true` answer is a `true` answer of the certificate at the end of a checked
trace. -/
theorem runWildC2_sound : ∀ (f : ℕ) (c : GCfg n), (runWildC2 A O D w X E cert f c).val = true →
    ∃ Γ, TraceV A O D w X E c Γ ∧ (cert Γ).val = true := by
  intro f
  induction f with
  | zero => intro c h; simp [runWildC2] at h
  | succ f ih =>
    intro c h
    simp only [runWildC2, val_bind] at h
    split_ifs at h with hc
    · simp only [val_bind] at h
      split_ifs at h with hv
      · simp only [val_bind] at h
        split at h
        · rename_i hj; exact ⟨_, TraceV.stop hv hj, h⟩
        · rename_i c' hj
          obtain ⟨Γ, hT, hΓ⟩ := ih _ h
          exact ⟨Γ, TraceV.next hv hj hT, hΓ⟩

/-- **The generated roots grow along a checked trace** driven by an exact oracle (with `JHyp`). -/
theorem traceV_RR {φ : Fin n → ℝ} {hmin : ℝ} (O' : Oracle φ) (hO : O'.toRawO = O) (hJ : JHyp A φ hmin D w)
    {c : GCfg n} {Γ : Fin n → Vec n} (hT : TraceV A O D w X E c Γ) : ∀ x, RR A c.st x → RR A Γ x := by
  induction hT with
  | stop => exact fun x hx => hx
  | @next c c' Γ hv hj _ ih =>
    rw [← hO] at hv hj
    obtain ⟨hI, hdiv⟩ := (validC_iff O' hJ.hD hJ.hmw hJ.hm c).1 hv
    rw [val_jumpC O' hJ hI hdiv] at hj
    obtain ⟨k, hp, -, -⟩ := jumpN_spec hJ hI hj
    obtain ⟨-, hgrow⟩ := gpath_RR hJ.sym hp hI.diag
    exact fun x hx => ih x (hgrow x hx)

/-- **Completeness of the checked runner** (copy of `runWildC_complete`; the validity checks pass by `Inv` and
`GDivOK`). -/
theorem runWildC2_complete {φ : Fin n → ℝ} {hmin : ℝ} (O : Oracle φ) (hJ : JHyp A φ hmin D w) {c0 : GCfg n}
    (hInv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → Inv A φ hmin X (g T))
    (hDiv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → GDivOK A φ E (g T).st)
    (hCap : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → ∀ i a, |(g T).st i a| ≤ (E : ℤ))
    {N : ℕ} (hN : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → gcount A φ hmin g T ≤ N)
    (hcert : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → GHalted A φ hmin (g T) →
      (cert (g T).st).val = true) {f : ℕ} (hf : N + 2 ≤ f) :
    (runWildC2 A O D w X E cert f c0).val = true := by
  obtain ⟨T, hT, hnone, hsome, -, L, g, hg0, hg, hgL⟩ := jtrace_halts (O := O) hJ hInv hN
  set tr := gtrace (jumpN A φ hmin O D w X) c0 with htr
  have hfacts : ∀ j ≤ T, Inv A φ hmin X (tr j) ∧ GDivOK A φ E (tr j).st ∧ ∀ i a, |(tr j).st i a| ≤ (E : ℤ) := by
    intro j hj
    obtain ⟨L', g', hg0', hg', hgL', -⟩ := jtrace_run (O := O) hJ hInv j fun t ht => hsome t (by omega)
    rw [show tr j = g' L' from hgL'.symm]
    exact ⟨hInv L' g' hg0' hg', hDiv L' g' hg0' hg', hCap L' g' hg0' hg'⟩
  have key : ∀ k j, j + k = T → ∀ f, k + 1 ≤ f → (runWildC2 A O D w X E cert f (tr j)).val = true := by
    intro k
    induction k with
    | zero =>
      intro j hj f hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨hI, hdv, hcp⟩ := hfacts j (by omega)
      have hj' : j = T := by omega
      subst hj'
      simp only [runWildC2, val_bind]
      rw [if_pos hcp]
      simp only [val_bind]
      rw [if_pos ((validC_iff O hJ.hD hJ.hmw hJ.hm _).2 ⟨hI, hdv⟩)]
      simp only [val_bind]
      rw [val_jumpC O hJ hI hdv, hnone]
      rw [← hgL]
      exact hcert L g hg0 hg (by rw [hgL]; exact jumpN_halt hnone)
    | succ k ih =>
      intro j hj f hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨hI, hdv, hcp⟩ := hfacts j (by omega)
      obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hsome j (by omega))
      have hnext : tr (j + 1) = c' := by
        simp only [htr, gtrace]; rw [hc']; rfl
      simp only [runWildC2, val_bind]
      rw [if_pos hcp]
      simp only [val_bind]
      rw [if_pos ((validC_iff O hJ.hD hJ.hmw hJ.hm _).2 ⟨hI, hdv⟩)]
      simp only [val_bind]
      rw [val_jumpC O hJ hI hdv, hc']
      simp only
      rw [← hnext]
      exact ih (j + 1) (by omega) f (by omega)
  exact key T 0 (by omega) f (by omega)

/-- **The cost of the checked runner**: fuel `f` costs at most `f (n² + Cv + Cj) + Cc`. -/
theorem cost_runWildC2_le {Cv Cj Cc : ℕ}
    (hv : ∀ c : GCfg n, (∀ i, Small E (c.st i)) → (validC A O D w X E c).cost ≤ Cv)
    (hj : ∀ c : GCfg n, (∀ i, Small E (c.st i)) → (jumpC A O D w X E c).cost ≤ Cj)
    (hc : ∀ Γ, (cert Γ).cost ≤ Cc) :
    ∀ (f : ℕ) (c : GCfg n), (runWildC2 A O D w X E cert f c).cost ≤ f * (n * n + Cv + Cj) + Cc := by
  intro f
  induction f with
  | zero => intro c; simp [runWildC2]
  | succ f ih =>
    intro c
    simp only [runWildC2, cost_bind, cost_tick]
    split_ifs with hcap
    · simp only [cost_bind]
      have h0 := hv c fun i a => hcap i a
      split_ifs with hok
      · simp only [cost_bind]
        have h1 := hj c fun i a => hcap i a
        split
        · have := hc c.st; nlinarith
        · rename_i c' _
          have := ih c'; nlinarith
      · simp only [cost_pure]; nlinarith
    · simp only [cost_pure]; nlinarith

end Runner

/-! ### The cost of the validity check -/

/-- The steps of the validity check, with `Co` per sign query. -/
def cValid (n Co : ℕ) : ℕ := n * (2 * n * n + 4 * n + 2 * Co) + n * (n * (4 * n * n + 6 * n + 3 * Co))

theorem cost_validC_le {A : Mat n} (O : RawO n) {D : ℕ} {w : Vec n} {X E V Co W : ℕ} (hw : Small W w)
    (hV1 : D * E + 2 ^ X * W ≤ V) (hV2 : qV n 0 E ≤ V)
    (hlin : ∀ v : Vec n, Small V v → (O.lin v).cost ≤ Co) {c : GCfg n} (hc : ∀ i, Small E (c.st i)) :
    (validC A O D w X E c).cost ≤ cValid n Co := by
  have hpos : ∀ k, (posOkC A O D w X (c.st k)).cost ≤ 2 * n * n + 4 * n + 2 * Co := by
    intro k
    have h1 : Small V ((D : ℤ) • c.st k - w) := fun i => by
      have := hc k i; have := hw i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc |(D : ℤ) * c.st k i - w i| ≤ |(D : ℤ) * c.st k i| + |w i| := abs_sub _ _
        _ = D * |c.st k i| + |w i| := by rw [abs_mul, Nat.abs_cast]
        _ ≤ D * E + W := by gcongr
        _ ≤ D * E + 2 ^ X * W := by
            have : (W : ℤ) ≤ 2 ^ X * W := le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
            linarith
        _ ≤ V := by exact_mod_cast hV1
    have h2 : Small V ((2 : ℤ) ^ X • w - (D : ℤ) • c.st k) := fun i => by
      have := hc k i; have := hw i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc |(2 : ℤ) ^ X * w i - (D : ℤ) * c.st k i| ≤ |(2 : ℤ) ^ X * w i| + |(D : ℤ) * c.st k i| := abs_sub _ _
        _ = 2 ^ X * |w i| + D * |c.st k i| := by rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]; norm_num
        _ ≤ 2 ^ X * W + D * E := by gcongr
        _ ≤ V := by
            have hV1' : (D : ℤ) * E + 2 ^ X * W ≤ V := by exact_mod_cast hV1
            linarith
    unfold posOkC
    simp only [cost_bind, cost_tick, cost_pure]
    have := hlin _ h1; have := hlin _ h2; omega
  have hq : ∀ x y : Vec n, Small E x → Small E y → (pairOkC A O E x y).cost ≤ 4 * n * n + 6 * n + 3 * Co := by
    intro x y hx hy
    have hE : ((4 * E * E + 5 * E : ℕ) : ℤ) ≤ (V : ℤ) := by
      have : 4 * E * E + 5 * E ≤ qV n 0 E := by
        unfold qV; rw [cube_eq]; simp only [mul_zero, zero_add]; nlinarith [Nat.zero_le (E * E * E)]
      exact_mod_cast this.trans hV2
    have h1 : Small V (y - x) := fun i => by
      have := hx i; have := hy i
      simp only [Pi.sub_apply]
      calc |y i - x i| ≤ |y i| + |x i| := abs_sub _ _
        _ ≤ ((4 * E * E + 5 * E : ℕ) : ℤ) := by push_cast; nlinarith [abs_nonneg (x i)]
        _ ≤ V := hE
    have h2 : Small V ((2 : ℤ) • x - y) := fun i => by
      have := hx i; have := hy i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc |2 * x i - y i| ≤ |2 * x i| + |y i| := abs_sub _ _
        _ = 2 * |x i| + |y i| := by rw [abs_mul]; norm_num
        _ ≤ ((4 * E * E + 5 * E : ℕ) : ℤ) := by push_cast; nlinarith [abs_nonneg (x i)]
        _ ≤ V := hE
    have h3 : Small V (x - ((2 * E + 2 : ℕ) : ℤ) • (y - x)) := fun i => by
      have := hx i; have := hy i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hyx : |y i - x i| ≤ 2 * E := by
        calc |y i - x i| ≤ |y i| + |x i| := abs_sub _ _
          _ ≤ 2 * E := by linarith
      calc |x i - ((2 * E + 2 : ℕ) : ℤ) * (y i - x i)| ≤ |x i| + |((2 * E + 2 : ℕ) : ℤ) * (y i - x i)| :=
            abs_sub _ _
        _ = |x i| + (2 * E + 2) * |y i - x i| := by rw [abs_mul, Nat.abs_cast]; push_cast; ring
        _ ≤ E + (2 * E + 2) * (2 * E) := by gcongr
        _ = ((4 * E * E + 5 * E : ℕ) : ℤ) := by push_cast; ring
        _ ≤ V := hE
    unfold pairOkC
    simp only [cost_bind, cost_tick, cost_pure]
    have := hlin _ h1; have := hlin _ h2; have := hlin _ h3; omega
  unfold validC
  simp only [cost_bind, cost_pure]
  have ha := cost_allC_le (List.finRange n) (fun k => posOkC A O D w X (c.st k)) _ (fun k _ => hpos k)
  have hb := cost_allC_le (List.finRange n) (fun i => allC (List.finRange n) fun j =>
      if i = j then pure true else pairOkC A O E (c.st i) (c.st j)) (n * (4 * n * n + 6 * n + 3 * Co))
    (fun i _ => by
      have := cost_allC_le (List.finRange n) (fun j =>
        (if i = j then pure true else pairOkC A O E (c.st i) (c.st j) : Costed Bool))
        (4 * n * n + 6 * n + 3 * Co) (fun j _ => by
          dsimp only
          split_ifs
          · simp
          · exact hq _ _ (hc i) (hc j))
      rwa [List.length_finRange] at this)
  rw [List.length_finRange] at ha hb
  unfold cValid
  omega

end QuiverMutation.E2E.A
