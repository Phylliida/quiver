import QuiverMutation.WordProblem.PowerPres
import QuiverMutation.WordProblem.SimulateStd

/-!
# The compressed presentation of a standard machine (bit-size reduction, part of B-E1)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.4 and §3.1.

For the modular machine `simStd T` of a standard machine every target `c` is `< MS²`
(`simStd_c_lt`), so `cmax (simStd T) = MS²` and the number of binary levels is `⌊log₂ MS²⌋`:

* `cmax_simStd`, `nE_simStd`;
* **`presRelsP_simStd_length : 4 (2Q+2)(nS+1) + 2 ⌊log₂ (nS+Q+3)²⌋ + 6`**;
* `isTrivial_commWordP_std`: `T` halts on `l` iff the (uncompressed) input word is trivial in the
  compressed presentation.
-/

namespace WordProblem

theorem lmaxN_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : lmaxN l ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih =>
    simp only [lmaxN, List.foldr_cons] at *
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

end WordProblem

namespace StdSim

open WordProblem

variable (T : StdTM)

theorem lt_MS_sq {X Y : ℕ} (hX : X ≤ T.nS) (hY : Y < MS T) : X * MS T + Y < MS T ^ 2 := by
  have h1 := nS_lt_MS T
  have h2 : X * MS T ≤ T.nS * MS T := Nat.mul_le_mul_right _ hX
  have h3 : T.nS * MS T + MS T ≤ MS T * MS T := by
    have : (T.nS + 1) * MS T ≤ MS T * MS T := Nat.mul_le_mul_right _ h1
    linarith
  rw [sq]; omega

theorem stdRule_c_lt {q d c : ℕ} {D : Turing.Dir} (hd : d ≤ T.nS) (h : stdRule T q d = some (c, D)) :
    c < MS T ^ 2 := by
  unfold stdRule at h
  rcases hδ : T.δ q (d - 1) with _ | ⟨w, D', q'⟩ <;> rw [hδ] at h <;>
    simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, -⟩ := h
  · exact lt_MS_sq T (by have := T.nS_pos; omega) (glD_lt T)
  · have := T.δ_bound q (d - 1) w D' q' hδ
    exact lt_MS_sq T (by omega) (stD_lt T this.2)

theorem δS_c_lt {a b c : ℕ} {D : Turing.Dir} (h : δS T a b = some (c, D)) : c < MS T ^ 2 := by
  have hMS : MS T < MS T ^ 2 := by
    have h : 3 ≤ MS T := by unfold MS; omega
    have : MS T * 1 < MS T * MS T := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    rw [sq]; omega
  unfold δS at h
  split_ifs at h with h1 h2 h3 h4 h5 h6
  · exact stdRule_c_lt T (by omega) h
  · exact stdRule_c_lt T (by omega) h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact (erD_lt T).trans hMS
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact lt_MS_sq T (by omega) (glD_lt T)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact (Nat.zero_le _).trans_lt hMS
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h
    exact (erD_lt T).trans hMS

/-- **Every target of `simStd T` is `< MS²`.** -/
theorem simStd_c_lt {q : ℕ × ℕ × ℕ × Turing.Dir} (hq : q ∈ (simStd T).quads) : q.2.2.1 < MS T ^ 2 := by
  obtain ⟨_, _, hδ⟩ := ((simStd T).mem_quads q).1 hq
  exact δS_c_lt T hδ

theorem cmax_simStd : cmax (simStd T) = MS T ^ 2 := by
  unfold cmax
  have hM : (simStd T).M = MS T := rfl
  rw [hM]
  refine max_eq_left (lmaxN_le fun x hx => ?_)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact (simStd_c_lt T hq).le

theorem nE_simStd : nE (simStd T) = Nat.log 2 ((T.nS + T.nQ + 3) ^ 2) := by
  rw [nE, cmax_simStd]; rfl

/-- **The number of compressed relators of a standard machine.** -/
theorem presRelsP_simStd_length :
    (presRelsP (simStd T)).length =
      4 * ((2 * T.nQ + 2) * (T.nS + 1)) + 2 * Nat.log 2 ((T.nS + T.nQ + 3) ^ 2) + 6 := by
  rw [presRelsP_length, simStd_quads_length, nE_simStd]

/-- `T` halts on `l` iff the input word is trivial in the compressed presentation. -/
theorem isTrivial_commWordP_std (l : List ℕ) (hl : ∀ s ∈ l, s < T.nS) :
    IsTrivial (presRelsP (simStd T))
        (liftWP (simStd T) (commWord (simStd T).quads.length (stD T 0) (tapeValS T l))) ↔
      T.Halts l :=
  (isTrivial_commWordP _ _ _).trans (simStd_halts_iff T l hl)

end StdSim

/-
Axiom check (`lean/scratch-BF/AxiomsW3.lean`, 2026-11-30): `simStd_c_lt`, `cmax_simStd`,
`presRelsP_simStd_length`, `isTrivial_commWordP_std` depend on [propext, Classical.choice, Quot.sound].
Check (same file): `(presRelsP (simStd antihydraTM)).length = 186` by `presRelsP_simStd_length; decide`.
-/
