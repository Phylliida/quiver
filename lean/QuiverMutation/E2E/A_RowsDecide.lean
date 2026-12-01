import QuiverMutation.E2E.A_RowsFrame
import QuiverMutation.E2E.A_TwoDecide
import QuiverMutation.SelectCost

/-!
# E2E (A4): `decidePolyN3`, the two-test procedure with the rows computed once

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, (A4). `decidePolyN3` is `decidePolyN2` (`A_TwoFinal.lean`) with one change
in the wild branch: instead of running over all `choices n` (`4n²(2n+1)` tuples `(r₊, r₋, σ, ε, j)`), at each
candidate order it first computes a pair of rows `(r₊, r₋)` (`rowsC`) and then runs only over the `4(2n+1)` tuples
`(r₊, r₋, σ, ε, j)` with these rows (`choicesR`).

* **The rows** (`rowsC`): the exact signs (`SelC.sgnC` = `Sel.sgnAt`, i.e. `Exact.signOf` at `t = ρ`, `q = 1`) of all
  entries of `adj(ρI − Φ)` (`Sel.adjEntry`) and of `ρ^{n−1} adj(ρ⁻¹I − Φ)` (`adjEntryM`, the reversed coefficient
  lists), `2n²` queries, and the first row of each table with a nonzero entry (`pickRow`). If one table has no
  nonzero row the branch answers `false` at this order.
* **Soundness** (`decidePWN3_sound`): `choicesR n r₊ r₋ ⊆ choices n`, so `runOneN2_sound` applies verbatim.
* **Completeness** (`wild_every_run_rows`, `decidePWN3_complete`): at the order of `select_stage`, the sign oracle is
  exact (`Sel.sgnAt_spec`), so by `exists_nonzero_rows` both tables have a nonzero row and the computed rows have
  nonzero adjugate rows; `wild_frame_rows` (`A_RowsFrame.lean`) at these rows replaces `wild_frame` in the proof of
  `wild_every_run_two`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac LinN CertStage DecideW Accel Costed

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### The reversed adjugate entries -/

/-- The coefficient list of `X^{ℓ−1} adj(X⁻¹I − Φ)_{ra}` (`ℓ = Bs.length`): `adjEntry` with reversed exponents. -/
def adjEntryM (Bs : List (Mat n)) (r a : Fin n) : List ℤ :=
  Exact.sumL (fun k => Exact.mono (Bs.length - 1 - k) ((Bs.getD k 0) r a)) Bs.length

lemma eval_adjEntryM (A : Mat n) {μ : ℝ} (hμ : μ ≠ 0) (r a : Fin n) :
    LP.eval μ (adjEntryM (LinAlg.adjC n A).val r a) =
      μ ^ ((LinAlg.adjC n A).val.length - 1) * adjugate (scalar (Fin n) μ⁻¹ - toReal A) r a := by
  rw [adjugate_scalar_sub_eq, adjEntryM, Exact.eval_sumL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Exact.eval_mono]
  simp only [Finset.mem_range] at hk
  have e : μ ^ ((LinAlg.adjC n A).val.length - 1) =
      μ ^ ((LinAlg.adjC n A).val.length - 1 - k) * μ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hk0 : μ ^ k ≠ 0 := pow_ne_zero _ hμ
  rw [e, inv_pow]
  simp only [algebraMap_int_eq, eq_intCast]
  field_simp

lemma adjEntryM_length (Bs : List (Mat n)) (r a : Fin n) : (adjEntryM Bs r a).length ≤ Bs.length :=
  Exact.length_sumL _ _ fun k hk => by rw [Exact.length_mono]; omega

lemma adjEntryM_lnorm (Bs : List (Mat n)) (r a : Fin n) {β : ℕ} (hB : ∀ k, |(Bs.getD k 0) r a| ≤ β) :
    Exact.lnorm (adjEntryM Bs r a) ≤ ((Bs.length * β : ℕ) : ℤ) := by
  refine (Exact.lnorm_sumL _ _).trans ?_
  calc ∑ k ∈ Finset.range Bs.length, Exact.lnorm (Exact.mono (Bs.length - 1 - k) ((Bs.getD k 0) r a))
      ≤ ∑ _k ∈ Finset.range Bs.length, (β : ℤ) := Finset.sum_le_sum fun k _ => by
        rw [Exact.lnorm_mono]; exact hB k
    _ = ((Bs.length * β : ℕ) : ℤ) := by simp

/-! ### The rows -/

/-- The first row of a sign table with a nonzero entry. -/
def pickRow (sg : Fin n → Fin n → SignType) : Option (Fin n) :=
  (List.finRange n).find? fun r => (List.finRange n).any fun a => sg r a != 0

lemma pickRow_spec {sg : Fin n → Fin n → SignType} {r : Fin n} (h : pickRow sg = some r) : ∃ a, sg r a ≠ 0 := by
  have hp := List.find?_some h
  rw [List.any_eq_true] at hp
  obtain ⟨a, -, ha⟩ := hp
  exact ⟨a, by rwa [bne_iff_ne] at ha⟩

lemma pickRow_isSome {sg : Fin n → Fin n → SignType} (h : ∃ r a, sg r a ≠ 0) : ∃ r, pickRow sg = some r := by
  obtain ⟨r, a, ha⟩ := h
  have hfind : (pickRow sg).isSome := by
    unfold pickRow
    rw [List.find?_isSome]
    exact ⟨r, List.mem_finRange _, List.any_eq_true.2 ⟨a, List.mem_finRange _, by rwa [bne_iff_ne]⟩⟩
  exact Option.isSome_iff_exists.1 hfind

/-- The pair of first nonzero rows of two sign tables. -/
def pairRows (sp sm : Fin n → Fin n → SignType) : Option (Fin n × Fin n) :=
  (pickRow sp).bind fun rp => (pickRow sm).map fun rm => (rp, rm)

lemma pairRows_eq {sp sm : Fin n → Fin n → SignType} {rp rm : Fin n} (hp : pickRow sp = some rp)
    (hm : pickRow sm = some rm) : pairRows sp sm = some (rp, rm) := by
  simp [pairRows, hp, hm]

/-- **The rows**: the exact signs of the entries of `adj(ρI − Φ)` and of `ρ^{n−1} adj(ρ⁻¹I − Φ)` (`2n²` calls of
`SelC.sgnC`, each after building its coefficient list, `adjTick n` steps), and the first nonzero row of each table
(`2n²` steps). `fch`, `Bs`: the characteristic polynomial and the adjugate coefficients of `Φ = phiIn B' σ`. -/
def rowsC (B' : Mat n) (σ : Equiv.Perm (Fin n)) (fch : List ℤ) (Bs : List (Mat n)) :
    Costed (Option (Fin n × Fin n)) :=
  tick (SelC.rowTick n) >>= fun _ =>
  SelC.tupG (fun r => SelC.tupG fun a => tick (SelC.adjTick n) >>= fun _ =>
    SelC.sgnC B' σ fch (Sel.adjEntry Bs r a)) >>= fun sp =>
  SelC.tupG (fun r => SelC.tupG fun a => tick (SelC.adjTick n) >>= fun _ =>
    SelC.sgnC B' σ fch (adjEntryM Bs r a)) >>= fun sm =>
  tick (2 * (n * n)) >>= fun _ =>
  pure (pairRows sp sm)

lemma val_rowsC (B' : Mat n) (σ : Equiv.Perm (Fin n)) (fch : List ℤ) (Bs : List (Mat n)) :
    (rowsC B' σ fch Bs).val = pairRows (fun r a => (SelC.sgnC B' σ fch (Sel.adjEntry Bs r a)).val)
      (fun r a => (SelC.sgnC B' σ fch (adjEntryM Bs r a)).val) := by
  simp only [rowsC, val_bind, SelC.val_tupG]
  rfl

/-! ### The choices at fixed rows -/

/-- The `4(2n+1)` choices `(r₊, r₋, σ, ε, j)` with the rows fixed. -/
def choicesR (n : ℕ) (rp rm : Fin n) : List (Fin n × Fin n × ℤ × ℤ × ℕ) :=
  [(1 : ℤ), -1].flatMap fun sg => [(1 : ℤ), -1].flatMap fun ε =>
    (List.range (2 * n + 1)).map fun j => (rp, rm, sg, ε, j)

lemma choicesR_sub {rp rm : Fin n} {ch : Fin n × Fin n × ℤ × ℤ × ℕ} (h : ch ∈ choicesR n rp rm) :
    ch ∈ choices n := by
  simp only [choicesR, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at h
  obtain ⟨sg, hsg, ε, hε, j, hj, rfl⟩ := h
  exact mem_choices hsg hε (by omega)

lemma mem_choicesR {rp rm : Fin n} {sg ε : ℤ} {j : ℕ} (hsg : sg = 1 ∨ sg = -1) (hε : ε = 1 ∨ ε = -1)
    (hj : j ≤ 2 * n) : (rp, rm, sg, ε, j) ∈ choicesR n rp rm := by
  simp only [choicesR, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]
  exact ⟨sg, hsg, ε, hε, j, by omega, rfl⟩

lemma length_choicesR (n : ℕ) (rp rm : Fin n) : (choicesR n rp rm).length = 2 * (2 * (2 * n + 1)) := by
  simp [choicesR]
  ring

/-! ### The procedure -/

/-- The runs at the computed rows (`false` if the row search failed). -/
def runRows (U : Mat n) (fch : List ℤ) (Bs : List (Mat n)) (β s : ℕ) : Option (Fin n × Fin n) → Costed Bool
  | none => pure false
  | some rr => anyL (choicesR n rr.1 rr.2) (runOneN2 U fch Bs β s)

/-- At the candidate order `σ`: `runSeedN2` with the row search `rowsC` and the runs over `choicesR`. -/
def runSeedN3 (B' : Mat n) (σ : Equiv.Perm (Fin n)) : Costed Bool := do
  tick (cPre n + cParam n (betaW B') + cParamN n (betaW B') (Nat.size (maxAbs B')))
  let U := companionAt B' σ
  let fch ← LinAlg.berkC n (reflProd (U + Uᵀ) simple)
  let Bs ← LinAlg.adjC n (reflProd (U + Uᵀ) simple)
  let rows ← rowsC B' σ fch Bs
  runRows U fch Bs (betaW B') (Nat.size (maxAbs B')) rows

/-- **The wild branch with the rows computed once** (SELECT charged). -/
def decidePWN3 (B' : Mat n) : Costed Bool :=
  SelC.candidatesC B' >>= fun cs => anyL cs (runSeedN3 B')

/-- The connected case. -/
def decideConnN3 (B : Mat n) : Costed Bool :=
  if n ≤ 2 then pure true else
    decideUnitC B >>= fun a => if a then pure true else decidePWN3 B

/-- The components. -/
def decideCompN3 : (n : ℕ) → Mat n → Costed Bool
  | 0, _ => pure true
  | n + 1, B =>
    tick ((n + 2) ^ 4) >>= fun _ =>
    decideConnN3 (Comp.subM B (Comp.closure B 0)) >>= fun a =>
    decideCompN3 _ (Comp.subM B (Comp.closure B 0)ᶜ) >>= fun b => pure (a && b)
termination_by n => n
decreasing_by all_goals exact Comp.length_compl_lt B

/-! ### Soundness -/

lemma runRows_sound {U : Mat n} {fch : List ℤ} {Bs : List (Mat n)} {β s : ℕ} {rows : Option (Fin n × Fin n)}
    (h : (runRows U fch Bs β s rows).val = true) : ∃ ch ∈ choices n, (runOneN2 U fch Bs β s ch).val = true := by
  cases rows with
  | none => simp [runRows] at h
  | some rr =>
    obtain ⟨ch, hch, hrun⟩ := (val_anyL _ _).1 h
    exact ⟨ch, choicesR_sub hch, hrun⟩

/-- **Soundness of the wild branch** (every input). -/
theorem decidePWN3_sound {B' : Mat n} (hB' : IsSkew B') (h : (decidePWN3 B').val = true) : MutationAcyclic B' := by
  simp only [decidePWN3, val_bind, SelC.val_candidatesC] at h
  obtain ⟨σ, -, hσ⟩ := (val_anyL _ _).1 h
  simp only [runSeedN3, val_bind, LinAlg.val_berkC] at hσ
  obtain ⟨ch, hch, hrun⟩ := runRows_sound hσ
  exact runOneN2_sound hB' hch hrun

/-! ### Completeness -/

/-- **`wild_every_run_two` at the computed rows**: at the order of `select_stage` the row search succeeds, and some
choice with the computed rows has the every-run property, the run facts and an exact oracle. -/
theorem wild_every_run_rows {B' : Mat n} (hB' : IsSkew B') (hconn' : IsConnected B') {B0 : Mat n}
    (hskew : IsSkew B0) (hup : UpperLabelled B0) (hconn : IsConnected B0) (hwild : IsWild B0)
    (hnpsd : ¬ IsPSD (cartan B0)) {ks : List (Fin n)} {π : Equiv.Perm (Fin n)}
    (hks : mutateSeq ks B0 = relabel π B') :
    ∃ σ ∈ candidates B', ∃ rp rm : Fin n,
      (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      ∃ ch ∈ choicesR n rp rm,
        EveryRunOK2 (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) ch ∧
        RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) ∧
        ∃ O : Oracle (beaconN (companionAt B' σ) ch),
          O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
            (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
            ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 := by
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨σ, hσmem, L, ⟨hgram, hU, hcox, hroots, hgen⟩, -, -, hpass⟩ :=
    select_stage hB' hconn' hskew hup hconn hwild sd hks
  set U := companionAt B' σ with hUdef
  set β := betaW B' with hβdef
  have hβ : ∀ i k, |U i k| ≤ (β : ℤ) := abs_companionAt_le B' σ
  have hn : 0 < n := pos_of_spectralData sd
  have hρ1 := sd.one_lt
  have hρ0 : 0 < sd.ρ := by linarith
  set Φ := reflProd (U + Uᵀ) simple with hΦ
  -- the rows: the sign tables are exact, and both have a nonzero row
  have hsgn := Sel.sgnAt_spec sd hgram hU hcox
  set sp : Fin n → Fin n → SignType :=
    fun r a => (SelC.sgnC B' σ (LinAlg.berk n Φ) (Sel.adjEntry (LinAlg.adjC n Φ).val r a)).val with hspdef
  set sm : Fin n → Fin n → SignType :=
    fun r a => (SelC.sgnC B' σ (LinAlg.berk n Φ) (adjEntryM (LinAlg.adjC n Φ).val r a)).val with hsmdef
  have hsp : ∀ r a, sp r a = SignType.sign (adjugate (scalar (Fin n) sd.ρ - toReal Φ) r a) := fun r a => by
    show Sel.sgnAt Φ _ = _
    rw [hsgn, Sel.eval_adjEntry]
  have hsm : ∀ r a, sm r a = SignType.sign (adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal Φ) r a) := fun r a => by
    show Sel.sgnAt Φ _ = _
    rw [hsgn, eval_adjEntryM Φ hρ0.ne', sign_mul, sign_pos (pow_pos hρ0 _), one_mul]
  obtain ⟨⟨rp0, a0, ha0⟩, ⟨rm0, b0, hb0⟩⟩ := exists_nonzero_rows hskew hup hconn hwild sd hgram hU hcox
  obtain ⟨rp, hrp⟩ := pickRow_isSome (sg := sp) ⟨rp0, a0, by rw [hsp, ne_eq, sign_eq_zero_iff]; exact ha0⟩
  obtain ⟨rm, hrm⟩ := pickRow_isSome (sg := sm) ⟨rm0, b0, by rw [hsm, ne_eq, sign_eq_zero_iff]; exact hb0⟩
  have hp0 : ∃ a, adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp a ≠ 0 := by
    obtain ⟨a, ha⟩ := pickRow_spec hrp
    rw [hsp, ne_eq, sign_eq_zero_iff] at ha
    exact ⟨a, ha⟩
  have hm0 : ∃ a, adjugate (scalar (Fin n) sd.ρ⁻¹ - toReal Φ) rm a ≠ 0 := by
    obtain ⟨a, ha⟩ := pickRow_spec hrm
    rw [hsm, ne_eq, sign_eq_zero_iff] at ha
    exact ⟨a, ha⟩
  have hrows : (rowsC B' σ (LinAlg.berk n Φ) (LinAlg.adjC n Φ).val).val = some (rp, rm) := by
    rw [val_rowsC]; exact pairRows_eq hrp hrm
  -- the frame at these rows (as in `wild_every_run_two`)
  set t : ℝ := sd.ρ ^ ((1 : ℝ) / (2 * n + 1 : ℕ)) with htdef
  have ht : 0 < t := Real.rpow_pos_of_pos hρ0 _
  have htq : t ^ (2 * n + 1) = sd.ρ := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have : (1 : ℝ) / ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 1 : ℕ) : ℝ) = 1 := by
      field_simp
    rw [this, Real.rpow_one]
  have htU : tU U = t := by rw [tU, rhoU_eq sd hgram hU hcox]
  obtain ⟨-, sg, ε, j, hsg, hε, hj, w0, φt, hs, hfn, hd0, hcert⟩ :=
    wild_frame_rows hskew hup hconn hwild sd ⟨0, hn⟩ hgram hU hcox hroots hgen ht htq hβ rp rm hp0 hm0
  obtain ⟨hgramC, hdetL⟩ := frame_change hskew hup hgram hU
  have hW := wildRunFacts_chamber hn hs hgramC hfn hdetL hd0
  have hvalid := runsDiv_of_frame hs hgramC hfn hdetL hd0
  have hψ : beaconN U (rp, rm, sg, ε, j) = psiAt U rp rm sg ε j t := by
    simp only [beaconN, htU, psiAt]
  -- the oracle (as in `decidePW_complete`)
  obtain ⟨hmon, hdeg, hroot, hdom, ⟨w, hw0, hw⟩, -, -, htS⟩ :=
    seed_oracle_inputs sd hgram hU hcox (q := 2 * n + 1) (by omega) htq
  have hSb1 : (1 : ℚ) ≤ (Sb n β : ℚ) := by
    have : 1 ≤ Sb n β := by unfold Sb; omega
    exact_mod_cast this
  have hrowS := rowS_Phi_le hβ
  have hc : ∀ k, ∑ l, (|Φ k l| : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := fun k => by
    have := rowsum_Phi_le hβ k
    push_cast at this ⊢
    unfold Sb; push_cast; linarith
  have hhi : t < (((Sb n β : ℕ) : ℚ) : ℝ) := by
    have : ((rowS Φ : ℚ) : ℝ) ≤ (((Sb n β : ℕ) : ℚ) : ℝ) := by exact_mod_cast hrowS
    linarith
  set O0 := Exact.mkOracle (LinAlg.berk n Φ) n (qW n) ((Sb n β : ℕ) : ℚ) 0 ((Sb n β : ℕ) : ℚ)
    (LinAlg.adjC n Φ).val rp rm ε j (t := t) (by unfold qW; omega) hmon hdeg hroot hdom ht htq Φ hw0 hw hSb1 hc
    le_rfl (by simp [ht.le]) hhi le_rfl with hO0
  obtain ⟨O', hO'⟩ := exists_oracle O0 rfl hsg
  -- the `λ₊` row `r₊`
  set lp : Fin n → ℝ := fun k => adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp k with hlpdef
  have hlp : ∀ k, ((lamO (LinAlg.berk n Φ) (LinAlg.adjC n Φ).val β rp).lin (simple k)).val =
      SignType.sign (lp k) := fun k => lamO_exact sd hgram hU hcox hβ rp k
  have hne : ∀ k, lp k ≠ 0 := by
    obtain ⟨⟨ap, hap⟩, -⟩ := Caps.adj_rows hskew hup hconn hwild sd hgram hU hcox rp
    obtain ⟨a1, ha1⟩ := hp0
    have hap0 : ap ≠ 0 := fun h0 => ha1 (by rw [hap, h0, zero_mul])
    intro k
    show adjugate (scalar (Fin n) sd.ρ - toReal Φ) rp k ≠ 0
    rw [hap]
    exact mul_ne_zero hap0 (Caps.ell_ne hskew hup hconn hwild sd hroots k).1
  obtain ⟨gs, hgs, hst⟩ := hpass rp hp0
  refine ⟨σ, hσmem, rp, rm, hrows, (rp, rm, sg, ε, j), mem_choicesR hsg hε hj, ?_, ?_, ?_⟩
  · intro T g hg0 hrun
    rw [hψ] at hg0 hrun ⊢
    obtain ⟨hcnt, hhalt⟩ := hW T g hg0 hrun
    refine ⟨le_NN (size_betaW_le B') hcnt, fun hh => ?_⟩
    obtain ⟨π0, hπ0⟩ := hhalt hh
    obtain ⟨π', hG1, hG2, -⟩ := hcert (g T).st π0 hπ0
    have hS : ∀ i j, bil (U + Uᵀ) ((g T).st i) ((g T).st j) = cartan B0 (π0 i) (π0 j) := by
      intro i j
      rw [← hgramC, ← bil_mulVec_mulVec, hπ0, hπ0, IsW.bil_mulVec (isCartanLike_cartan hskew) hs.w,
        bil_simple_simple]
    exact certTwo_complete hskew hconn hnpsd hS hG1 hG2 hlp hne hgs hst
  · rw [hψ]; exact hvalid
  · rw [hψ]; exact ⟨O', hO'⟩

/-- **The interface at the computed rows**: on a connected mutation-acyclic input rejected by `decideUnitC`. -/
theorem every_run_of_yes_rows {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) :
    ∃ σ ∈ candidates B', ∃ rp rm : Fin n,
      (rowsC B' σ (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
        (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val).val = some (rp, rm) ∧
      ∃ ch ∈ choicesR n rp rm,
        EveryRunOK2 (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) ch ∧
        RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch) ∧
        ∃ O : Oracle (beaconN (companionAt B' σ) ch),
          O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
            (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
            ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2 := by
  have hn : n ≠ 0 := hn0.ne'
  obtain ⟨Q0, ks, π, hQs, hQup, hks, hmut⟩ := exists_acyclic_seed hB' h
  obtain ⟨ks', π', heq⟩ := hmut
  have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hconn' heq
  by_cases hpsd : IsPSD (cartan Q0)
  · obtain ⟨C⟩ := compSys_of hQs hQup hQconn hpsd (Nat.pos_of_ne_zero hn) hks
    exact absurd (decideUnitC_complete B' hB' C) (by simp [hu])
  · exact wild_every_run_rows hB' hconn' hQs hQup hQconn (isWild_of_not_psd Q0 hQs hQup hQconn hpsd) hpsd hks

/-- **One run accepts** at a choice with the every-run property, the run facts and an exact oracle (the tail of
`decidePWN2_complete`). -/
theorem runOneN2_complete {B' : Mat n} {σ : Equiv.Perm (Fin n)} {ch : Fin n × Fin n × ℤ × ℤ × ℕ}
    (hok : EveryRunOK2 (companionAt B' σ) (betaW B') (NN n (Nat.size (maxAbs B'))) ch)
    (hD : RunsDiv (companionAt B' σ) (betaW B') (beaconN (companionAt B' σ) ch))
    (O : Oracle (beaconN (companionAt B' σ) ch))
    (hO : O.toRawO = rawO (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (Sb n (betaW B')) (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val
      ch.1 ch.2.1 ch.2.2.1 ch.2.2.2.1 ch.2.2.2.2) :
    (runOneN2 (companionAt B' σ) (LinAlg.berk n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple))
      (LinAlg.adjC n (reflProd (companionAt B' σ + (companionAt B' σ)ᵀ) simple)).val (betaW B')
      (Nat.size (maxAbs B')) ch).val = true := by
  simp only [runOneN2, val_bind]
  rw [← hO]
  have hΓ0 : (tupC fun a => normPosC O.toRawO (simple a)).val = startU (beaconN (companionAt B' σ) ch) := by
    funext a; simp only [tupC]; exact val_normPosC O (simple a)
  rw [hΓ0, diag_startU]
  have hV := hD.toRunsValid
  have hsw : (O.toRawO.lin (wU (beaconN (companionAt B' σ) ch))).val = SignType.pos := by
    rw [O.lin_spec, sign_eq_pos_iff']
    obtain ⟨hDW, hS⟩ := hminU_facts hV.jhyp.hm
    rw [ev_wU, hS]
    exact mul_pos hV.jhyp.hm (by exact_mod_cast hDW)
  rw [if_pos hsw]
  exact runWildC2_complete O hV.jhyp (fun T g hg0 hrun => hV.inv T g hg0 hrun)
    (fun T g hg0 hrun => hD.gdivok T g hg0 hrun T le_rfl)
    (fun T g hg0 hrun i a => hV.entry_cap hg0 hrun i a)
    (fun T g hg0 hrun => (hok T g hg0 hrun).1) (fun T g hg0 hrun hh => (hok T g hg0 hrun).2 hh)
    (fuelN_def _ _).ge

/-- **Completeness of the wild branch**: on a connected mutation-acyclic input rejected by `decideUnitC`. -/
theorem decidePWN3_complete {B' : Mat n} (hn0 : 0 < n) (hB' : IsSkew B') (hconn' : IsConnected B')
    (h : MutationAcyclic B') (hu : (decideUnitC B').val = false) : (decidePWN3 B').val = true := by
  obtain ⟨σ, hσ, rp, rm, hrows, ch, hch, hok, hD, O, hO⟩ := every_run_of_yes_rows hn0 hB' hconn' h hu
  simp only [decidePWN3, val_bind, SelC.val_candidatesC]
  refine (val_anyL _ _).2 ⟨σ, hσ, ?_⟩
  simp only [runSeedN3, val_bind, LinAlg.val_berkC]
  rw [hrows]
  exact (val_anyL _ _).2 ⟨ch, hch, runOneN2_complete hok hD O hO⟩

/-! ### The connected case and the components -/

theorem decideConnN3_iff {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) :
    (decideConnN3 B).val = true ↔ MutationAcyclic B := by
  unfold decideConnN3
  by_cases hn : n ≤ 2
  · rw [if_pos hn, val_pure]
    exact iff_of_true rfl (mutationAcyclic_of_le_two hB hn)
  rw [if_neg hn, val_bind]
  constructor
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · exact decideUnitC_sound B hB ha
    · rw [if_neg ha] at h; exact decidePWN3_sound hB h
  · intro h
    by_cases ha : (decideUnitC B).val = true
    · rw [if_pos ha, val_pure]
    · rw [if_neg ha]
      exact decidePWN3_complete (by omega) hB hconn h (by simpa using ha)

/-- **Correctness of `decideCompN3`.** -/
theorem decideCompN3_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B →
    ((decideCompN3 n B).val = true ↔ MutationAcyclic B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  cases n with
  | zero =>
    rw [decideCompN3, val_pure]
    exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | succ n =>
    rw [decideCompN3]
    simp only [val_bind, val_pure, Bool.and_eq_true]
    rw [decideConnN3_iff (Comp.subM_skew hB _) (Comp.isConnected_subM_closure hB 0),
      ih _ (Comp.length_compl_lt B) _ (Comp.subM_skew hB _),
      Comp.mutationAcyclic_iff_split hB (Comp.closed_closure hB 0)]

end QuiverMutation.E2E.A
