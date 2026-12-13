import QuiverMutation.CounterSim.Main

/-!
# Trace extraction (P6 proof, §5.2)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, Theorem (P6), trace part, and §5.2 (10) and its last
paragraph.

* `FwdRun C l`: `l` is the forward run from `C` to `C_*` (configurations in order).
* `fwdRun_of_haltsIn`: a halting run has a forward-run list of length `T + 1`; it is unique.
* `fwdRun_sublist`: every undirected walk (with stutters) from `C` to `C_*`, as a list of vertices,
  contains the forward run from `C` as a sublist (in order).
* **`trace_extraction`**: every word of length `L` carrying `B(C)` to a relabelling of `B(C_*)`
  yields a walk from `C` to `C_*` with at most `L / 368` edges which contains the entire forward
  run in order.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

namespace Machine

variable (M : Machine m s)

/-- `l` is the forward run from `C`, ending at `C_*`. -/
inductive FwdRun : Config m s → List (Config m s) → Prop
  | halt : FwdRun terminal [terminal]
  | step {C C' : Config m s} {l : List (Config m s)} : M.step C = some C' → FwdRun C' l →
      FwdRun C (C :: l)

theorem fwdRun_of_haltsIn : ∀ (T : ℕ) (C : Config m s), M.HaltsIn C T →
    ∃ l, M.FwdRun C l ∧ l.length = T + 1
  | 0, C, h => by
    simp only [HaltsIn, runN, Option.some.injEq] at h
    subst h
    exact ⟨[terminal], FwdRun.halt, rfl⟩
  | T + 1, C, h => by
    unfold HaltsIn at h
    cases hs : M.step C with
    | none => simp [runN, hs] at h
    | some C' =>
      rw [runN_succ' M T C C' hs] at h
      obtain ⟨l, hl, hlen⟩ := fwdRun_of_haltsIn T C' h
      exact ⟨C :: l, FwdRun.step hs hl, by simp [hlen]⟩

theorem fwdRun_unique {C : Config m s} {l l' : List (Config m s)} (h : M.FwdRun C l)
    (h' : M.FwdRun C l') : l = l' := by
  induction h generalizing l' with
  | halt =>
    cases h' with
    | halt => rfl
    | step hs _ => rw [step_terminal] at hs; exact absurd hs (by simp)
  | @step C C' l hs _ ih =>
    cases h' with
    | halt => rw [step_terminal] at hs; exact absurd hs (by simp)
    | step hs' hl' =>
      rw [hs] at hs'
      cases (Option.some.inj hs')
      rw [ih hl']

/-- Undirected walks contain the forward run in order. -/
theorem fwdRun_sublist : ∀ (p : List (Config m s)) (C : Config m s) (l : List (Config m s)),
    (C :: p).IsChain M.UStep → (C :: p).getLast (List.cons_ne_nil _ _) = terminal →
    M.FwdRun C l → l.Sublist (C :: p)
  | [], C, l, _, hlast, hl => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    cases hl with
    | halt => exact List.Sublist.refl _
    | step hs _ => rw [step_terminal] at hs; exact absurd hs (by simp)
  | C' :: p, C, l, hc, hlast, hl => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨hst, hc'⟩ := hc
    have hlast' : (C' :: p).getLast (List.cons_ne_nil _ _) = terminal := by
      rw [← hlast, List.getLast_cons (a := C) (List.cons_ne_nil C' p)]
    rcases hst with rfl | hf | hb
    · exact (fwdRun_sublist p C l hc' hlast' hl).cons C
    · cases hl with
      | halt => rw [step_terminal] at hf; exact absurd hf (by simp)
      | @step _ C'' l' hs hl' =>
        rw [hf] at hs
        cases (Option.some.inj hs)
        exact (fwdRun_sublist p C' l' hc' hlast' hl').cons_cons C
    · have h1 := fwdRun_sublist p C' (C' :: l) hc' hlast' (FwdRun.step hb hl)
      have h2 : l.Sublist p := (List.cons_sublist_cons.1 h1)
      exact (h2.cons C').cons C

/-- Walks as vertex lists. -/
theorem UWalk.toList {n : ℕ} {C C' : Config m s} (h : M.UWalk n C C') :
    ∃ p : List (Config m s), (C :: p).length = n + 1 ∧ (C :: p).IsChain M.UStep ∧
      (C :: p).getLast (List.cons_ne_nil _ _) = C' := by
  induction h with
  | nil C => exact ⟨[], rfl, List.IsChain.singleton _, rfl⟩
  | @cons n C C' C'' hs _ ih =>
    obtain ⟨p, hlen, hc, hlast⟩ := ih
    refine ⟨C' :: p, by simp only [List.length_cons] at hlen ⊢; omega, ?_, ?_⟩
    · rw [List.isChain_cons_cons]; exact ⟨hs, hc⟩
    · rw [List.getLast_cons]; exact hlast

end Machine

variable (M : Machine m s)

/-- **Trace extraction (P6).** A word of length `L` carrying `B(C)` to a relabelling of `B(C_*)`
gives a configuration walk from `C` to `C_*` (steps: stutter, forward or backward machine step) with
at most `L / 368` edges, which contains the entire forward run from `C` in order. -/
theorem trace_extraction {C : Config m s} {ks : List (Vtx m s)} {π : Equiv.Perm (Vtx m s)}
    (h : gmutateSeq ks (Bmat M C) = grelabel π (Bmat M terminal)) :
    ∃ p : List (Config m s), (C :: p).IsChain M.UStep ∧
      (C :: p).getLast (List.cons_ne_nil _ _) = terminal ∧ 368 * p.length ≤ ks.length ∧
      ∃ T l, M.HaltsIn C T ∧ M.FwdRun C l ∧ l.length = T + 1 ∧ l.Sublist (C :: p) := by
  have hπ := perm_fix_out M h
  obtain ⟨u, d, hlen, hlet, hrows, hcopy⟩ := extract_copies M h
  obtain ⟨n0, h0, hw0⟩ := copy_walk M hπ hcopy (hlet false) (hrows false)
  obtain ⟨n1, h1, hw1⟩ := copy_walk M hπ hcopy (hlet true) (hrows true)
  have hU : ∀ {n : ℕ}, M.LWalk n (liftC C) (liftC terminal) → M.UWalk n C terminal := by
    intro n hw
    have := hw.proj
    rwa [proj_liftC, liftC_terminal, (proj_eq_terminal_iff _).2 rfl] at this
  obtain ⟨n, hn, hw⟩ : ∃ n, 368 * n ≤ ks.length ∧ M.UWalk n C terminal := by
    rcases le_total n0 n1 with h01 | h01
    · exact ⟨n0, by omega, hU hw0⟩
    · exact ⟨n1, by omega, hU hw1⟩
  obtain ⟨p, hplen, hpc, hplast⟩ := hw.toList
  obtain ⟨T, _, hT⟩ := hw.haltsIn
  obtain ⟨l, hl, hllen⟩ := M.fwdRun_of_haltsIn T C hT
  refine ⟨p, hpc, hplast, ?_, T, l, hT, hl, hllen, M.fwdRun_sublist p C l hpc hplast hl⟩
  simp only [List.length_cons] at hplen
  omega

end CounterSim
