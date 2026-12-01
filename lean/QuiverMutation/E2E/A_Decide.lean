import QuiverMutation.E2E.A_Div
import QuiverMutation.E2E.A_StepCost

/-!
# E2E (A): the computable wild runner and `decidePolyN`

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A) status, items 3(b), 3(c), 4. The macro-step `jumpC` is iterated from
the normalized start `ginit (startU ψ)` at most `NN + 2` times (`runWildC`). Before each call the state entries
are compared with the cap `E = n! · DW^n`: on any input the run stops (answering `false`) as soon as an entry
exceeds `E`, so the cost bound of `cost_jumpC_le` applies to **every** call on **every** input. When `jumpC`
answers `none` the certificate stage runs on the final basis.

* `runWildC_sound`: a `true` answer comes from an accepting certificate (whatever `jumpC` did);
* **`runWildC_complete`**: under `JHyp`, `Inv`/`GDivOK`/entry caps along runs, the every-run budget `N` and
  certification of halted run ends, the runner with fuel `N + 2` answers `true` (`val_jumpC` turns the computed
  trace into the trace of `jumpN`, `jtrace_halts` makes it halt within `N + 1` jumps at a run end);
* `cost_runWildC_le`: fuel `f` costs at most `f (n² + C_jump) + C_cert`.

Then the decision procedure (`decidePWN'`, `decideConnN`, `decideCompN`, `decidePolyN`) mirrors `decidePoly` with
`runOneN` (exact oracle, normalized start, `runWildC`, `certStageC'`) in place of ACCEL-R, and the oracle
existence on YES inputs (`wild_every_run_oracle`, a copy of `wild_every_run_div` with the exact oracle of
`decidePW_complete`) gives completeness.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The runner -/

section Runner

variable (A : Mat n) (O : RawO n) (D : ℕ) (w : Vec n) (X E : ℕ) (cert : (Fin n → Vec n) → Costed Bool)

/-- **The wild runner**: with fuel `f`, check the entry cap `E` (`n²` comparisons), make one macro-step `jumpC`;
at `none` run the certificate stage `cert` on the state, at `some c'` continue from `c'`. Out of fuel or over the
cap: `false`. -/
def runWildC : ℕ → GCfg n → Costed Bool
  | 0, _ => pure false
  | f + 1, c => do
    tick (n * n)
    if ∀ i a, |c.st i a| ≤ (E : ℤ) then do
      let r ← jumpC A O D w X E c
      match r with
      | none => cert c.st
      | some c' => runWildC f c'
    else pure false

variable {A O D w X E cert}

/-- **Soundness of the runner**: a `true` answer is a `true` answer of the certificate stage on some basis. -/
theorem runWildC_sound : ∀ (f : ℕ) (c : GCfg n), (runWildC A O D w X E cert f c).val = true →
    ∃ Γ, (cert Γ).val = true := by
  intro f
  induction f with
  | zero => intro c h; simp [runWildC] at h
  | succ f ih =>
    intro c h
    simp only [runWildC, val_bind] at h
    split_ifs at h with hc
    · simp only [val_bind] at h
      split at h
      · exact ⟨_, h⟩
      · exact ih _ h

/-- **The cost of the runner**: fuel `f` costs at most `f (n² + Cj) + Cc` when one macro-step on a state with
entries `≤ E` costs `≤ Cj` and the certificate stage costs `≤ Cc`. -/
theorem cost_runWildC_le {Cj Cc : ℕ} (hj : ∀ c : GCfg n, (∀ i, Small E (c.st i)) → (jumpC A O D w X E c).cost ≤ Cj)
    (hc : ∀ Γ, (cert Γ).cost ≤ Cc) :
    ∀ (f : ℕ) (c : GCfg n), (runWildC A O D w X E cert f c).cost ≤ f * (n * n + Cj) + Cc := by
  intro f
  induction f with
  | zero => intro c; simp [runWildC]
  | succ f ih =>
    intro c
    simp only [runWildC, cost_bind, cost_tick]
    split_ifs with hcap
    · simp only [cost_bind]
      have h1 := hj c fun i a => hcap i a
      split
      · have := hc c.st; nlinarith
      · rename_i c' _
        have := ih c'; nlinarith
    · simp only [cost_pure]; nlinarith

/-- **Completeness of the runner.** For an exact oracle `O` of `φ`, under `JHyp`, if every run of the strategy
from `c₀` ends at a configuration with `Inv`, `GDivOK` at `E` and entries `≤ E`, makes at most `N` counted steps,
and certifies once halted, then the runner with fuel `f ≥ N + 2` answers `true`. -/
theorem runWildC_complete {φ : Fin n → ℝ} {hmin : ℝ} (O : Oracle φ) (hJ : JHyp A φ hmin D w) {c0 : GCfg n}
    (hInv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → Inv A φ hmin X (g T))
    (hDiv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → GDivOK A φ E (g T).st)
    (hCap : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → ∀ i a, |(g T).st i a| ≤ (E : ℤ))
    {N : ℕ} (hN : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → gcount A φ hmin g T ≤ N)
    (hcert : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → GHalted A φ hmin (g T) →
      (cert (g T).st).val = true) {f : ℕ} (hf : N + 2 ≤ f) :
    (runWildC A O D w X E cert f c0).val = true := by
  obtain ⟨T, hT, hnone, hsome, -, L, g, hg0, hg, hgL⟩ := jtrace_halts (O := O) hJ hInv hN
  set tr := gtrace (jumpN A φ hmin O D w X) c0 with htr
  -- facts at every trace state up to `T`
  have hfacts : ∀ j ≤ T, Inv A φ hmin X (tr j) ∧ GDivOK A φ E (tr j).st ∧ ∀ i a, |(tr j).st i a| ≤ (E : ℤ) := by
    intro j hj
    obtain ⟨L', g', hg0', hg', hgL', -⟩ := jtrace_run (O := O) hJ hInv j fun t ht => hsome t (by omega)
    rw [show tr j = g' L' from hgL'.symm]
    exact ⟨hInv L' g' hg0' hg', hDiv L' g' hg0' hg', hCap L' g' hg0' hg'⟩
  have key : ∀ k j, j + k = T → ∀ f, k + 1 ≤ f → (runWildC A O D w X E cert f (tr j)).val = true := by
    intro k
    induction k with
    | zero =>
      intro j hj f hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨hI, hdv, hcp⟩ := hfacts j (by omega)
      have hj' : j = T := by omega
      subst hj'
      simp only [runWildC, val_bind]
      rw [if_pos hcp]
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
      simp only [runWildC, val_bind]
      rw [if_pos hcp]
      simp only [val_bind]
      rw [val_jumpC O hJ hI hdv, hc']
      simp only
      rw [← hnext]
      exact ih (j + 1) (by omega) f (by omega)
  exact key T 0 (by omega) f (by omega)

end Runner

/-! ### The decision procedure -/

/-- The entry cap of the runner, `E = n! · DW^n` (`RunsValid.entry_cap`). -/
def EW (n β : ℕ) : ℕ := n.factorial * DW n β ^ n

/-- The steps of the runner's parameters: `DW = n BnC` and `EW = n! DW^n` (`O(n)` products), `XW = size DW + 1`
by halving, `s = size (maxAbs B')` by halving, `NN n s` (a bounded number of products). -/
def cParamN (n β s : ℕ) : ℕ := 4 * (n + 1) + 4 * XW n β + 4 * s + 40

/-- The fuel of the runner, `NN n s + 2` (`irreducible_def`: the kernel must never unfold the literal
`4·10⁹` inside `NN` while reducing the structural recursion of `runWildC`). -/
irreducible_def fuelN (n s : ℕ) : ℕ := NN n s + 2

/-- **One run of the n⁵ descent**: the exact oracle of the grid point, the normalized start (`n` sign queries),
the runner with fuel `fuelN n s = NN n s + 2` (cap `EW`, `D = DW`, `w` = the signs of the start, `X = XW`), and the
certificate stage `certStageC'` on the final basis. -/
def runOneN (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ)
    (ch : Fin n × Fin n × ℤ × ℤ × ℕ) : Costed Bool := do
  let O := rawO fch (Sb n β) Bs ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2
  let Γ0 ← tupC fun a => normPosC O (simple a)
  runWildC (U + Uᵀ) O (DW n β) (fun a => Γ0 a a) (XW n β) (EW n β)
    (certStageC' U (reflProd (U + Uᵀ) simple) (capW n β) (fuelW n β)) (fuelN n s) (ginit Γ0)

/-- **At the candidate order `σ`**: the parameters, the characteristic polynomial and adjugate data of `Φ`, and
every grid point. -/
def runSeedN (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParamN n (betaW B') (Nat.size (maxAbs B')))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  anyL (choices n) (runOneN U fch Bs (betaW B') (Nat.size (maxAbs B')))

/-- **The wild branch with the n⁵ descent** (SELECT charged). -/
def decidePWN' (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedN B')

/-- **The connected case**: at most two vertices (always acyclic), the finite/affine decider `decideUnitC`, or
the wild branch. (Answering `true` directly for `n ≤ 2` keeps the wild branch on inputs with `n ≥ 3`, where the
constants of its cost bound are cheaper in powers of `n + s + 3`.) -/
def decideConnN (B : Mat n) : Costed Bool :=
  if n ≤ 2 then pure true else
    decideUnitC B >>= fun a => if a then pure true else decidePWN' B

/-- **The decision procedure**: the component of vertex `0` by `decideConnN`, the rest recursively. -/
def decideCompN : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnN (Comp.subM B (Comp.closure B 0)) >>= fun a =>
    decideCompN _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact Comp.length_compl_lt B

/-! ### Correctness -/

/-- **Soundness of the wild branch** (only the certificate is used). -/
theorem decidePWN'_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePWN' B').val = true) :
    MutationAcyclic B' := by
  simp only [decidePWN', val_bind, SelC.val_candidatesC] at h
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  simp only [runSeedN, val_bind] at hσ
  obtain ⟨ch, -, hch⟩ := (val_anyL _ _).1 hσ
  simp only [runOneN, val_bind] at hch
  obtain ⟨Γ, hΓ⟩ := runWildC_sound _ _ hch
  rw [val_certStageC'] at hΓ
  obtain ⟨c, hc'⟩ := certStageC_sound hΓ
  rw [transpose_sub_companionAt hB'] at hc'
  have h1 := Certificate.mutationAcyclic_of_check hc'
  have h2 := mutationAcyclic_relabel h1 σ.symm
  have e : relabel σ.symm (relabel σ B') = B' := by
    ext i j; simp [relabel_apply]
  rwa [e] at h2

/-- A quiver with at most two vertices is acyclic. -/
lemma mutationAcyclic_of_le_two {B : Mat n} (hB : IsSkew B) (hn : n ≤ 2) : MutationAcyclic B := by
  refine ⟨[], ?_⟩
  show IsAcyclic B
  interval_cases n
  · exact ⟨1, fun i => i.elim0⟩
  · refine isAcyclic_of_height hB (fun _ => 0) (fun i j _ => Subsingleton.elim i j) fun i j h => ?_
    obtain rfl : i = j := Subsingleton.elim i j
    have := hB i i; omega
  · refine isAcyclic_of_height hB (fun x => if 0 < B 0 1 then x.val else 1 - x.val) ?_ ?_
    · intro i j h
      have hi := i.isLt
      have hj := j.isLt
      apply Fin.ext
      by_cases hc : 0 < B 0 1
      · simpa [hc] using h
      · simp only [hc, if_false] at h; omega
    · have h00 := hB 0 0
      have h11 := hB 1 1
      have h10 := hB 1 0
      intro i j h
      revert h
      revert i j
      simp only [Fin.forall_fin_two]
      by_cases hc : 0 < B 0 1 <;> simp [hc] <;> omega

end QuiverMutation.E2E.A
