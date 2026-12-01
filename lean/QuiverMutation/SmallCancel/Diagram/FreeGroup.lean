import QuiverMutation.SmallCancel.Diagram.Weak
import QuiverMutation.SmallCancel.Diagram.VanKampen

/-!
# The gate: weak Greendlinger for free groups

`docs/small-cancellation/BLUEPRINT-SC.md`, §5.2 (the gate). Letters `α × Bool`, `finv (a, b) = (a, !b)`. For a
symmetrized set `R` of words satisfying the letter version of C′(1/6) (`SCHyp`), **no letter lies in the normal
closure of `R`** (`letter_not_mem_normalClosure`). Proof: van Kampen (`vanKampen`), folding the outer face down to
the reduced word `[k]` (`fold_boundary`), and the weak Greendlinger statement `no_monogon`.
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {α : Type*} [DecidableEq α]

/-- The inverse letter. -/
def finv (a : α × Bool) : α × Bool := (a.1, !a.2)

theorem finv_finv (a : α × Bool) : finv (finv a) = a := by simp [finv]

/-- A letter as an element of the free group. -/
def fev (a : α × Bool) : FreeGroup α := FreeGroup.mk [a]

theorem fev_finv (a : α × Bool) : fev (finv a) = (fev a)⁻¹ := by
  simp [fev, finv, FreeGroup.inv_mk, FreeGroup.invRev]

theorem evW_fev (l : List (α × Bool)) : evW fev l = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show a :: l = [a] ++ l from rfl, evW_append, ih]
    simp [evW, fev, FreeGroup.mul_mk]

theorem fev_surj (g : FreeGroup α) : ∃ c, evW fev c = g := ⟨g.toWord, by rw [evW_fev, FreeGroup.mk_toWord]⟩

theorem mk_pair (a : α × Bool) : FreeGroup.mk [a, finv a] = 1 := by
  rw [← evW_fev, show [a, finv a] = [a] ++ [finv a] from rfl, evW_append]
  simp [evW, fev_finv]

theorem not_isReduced {ω : List (α × Bool)} (h : ¬ FreeGroup.IsReduced ω) :
    ∃ P a S, ω = P ++ a :: finv a :: S := by
  induction ω with
  | nil => exact absurd FreeGroup.IsReduced.nil h
  | cons a ω ih =>
    cases ω with
    | nil => exact absurd FreeGroup.IsReduced.singleton h
    | cons b ω =>
      rw [FreeGroup.isReduced_cons_cons, not_and_or] at h
      rcases h with h | h
      · refine ⟨[], a, ω, ?_⟩
        push_neg at h
        obtain ⟨a1, a2⟩ := a
        obtain ⟨b1, b2⟩ := b
        simp only at h
        obtain ⟨rfl, h2⟩ := h
        cases a2 <;> cases b2 <;> simp_all [finv]
      · obtain ⟨P, c, S, hP⟩ := ih h
        exact ⟨a :: P, c, S, by rw [hP]; rfl⟩

theorem eq_of_isReduced {L₁ L₂ : List (α × Bool)} (h₁ : FreeGroup.IsReduced L₁) (h₂ : FreeGroup.IsReduced L₂)
    (h : FreeGroup.mk L₁ = FreeGroup.mk L₂) : L₁ = L₂ := by
  obtain ⟨L, hL₁, hL₂⟩ := FreeGroup.Red.exact.1 h
  rw [h₁.red_iff_eq] at hL₁
  rw [h₂.red_iff_eq] at hL₂
  rw [← hL₁, hL₂]

theorem Cyc.of_append {D : Type*} [DecidableEq D] {π : Perm D} {x y : D} {X U W : List D}
    (h : Cyc π x X) (hX : x :: X = U ++ y :: W) : Cyc π y (W ++ U) := by
  cases U with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hX
    obtain ⟨rfl, rfl⟩ := hX
    simpa using h
  | cons u U' =>
    simp only [List.cons_append, List.cons.injEq] at hX
    obtain ⟨rfl, rfl⟩ := hX
    exact h.rotate

variable {E : Type*} [Fintype E] [DecidableEq E] {R : Set (List (α × Bool))}

/-- Folding the outer face down to the reduced word `[k]`. -/
theorem fold_boundary (k : α × Bool) : ∀ (n : ℕ) (D : Diag E (α × Bool)) (Ω : List (E × Bool)),
    Ω.length = n → Inv finv (· ∈ R) D D.o → Cyc D.φ D.o Ω →
    FreeGroup.mk ((D.o :: Ω).map D.lab) = FreeGroup.mk [k] →
    ∃ D' : Diag E (α × Bool), Inv finv (· ∈ R) D' D'.o ∧ Cyc D'.φ D'.o [] := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D Ω hn hI hc hmk
    by_cases hred : FreeGroup.IsReduced ((D.o :: Ω).map D.lab)
    · have := eq_of_isReduced hred FreeGroup.IsReduced.singleton hmk
      have hΩ : Ω = [] := by
        have h := congrArg List.length this; simpa using h
      subst hΩ
      exact ⟨D, hI, hc⟩
    · obtain ⟨P, a, S, hPS⟩ := not_isReduced hred
      obtain ⟨LP, LR, hL, hLP, hLR⟩ := List.map_eq_append_iff.1 hPS
      obtain ⟨d₁, LR', rfl, hd₁, hLR'⟩ := List.map_eq_cons_iff.1 hLR
      obtain ⟨d₂, LS, rfl, hd₂, hLS⟩ := List.map_eq_cons_iff.1 hLR'
      have hM : Cyc D.φ d₁ (d₂ :: (LS ++ LP)) := by
        have := hc.of_append hL; simpa using this
      have hlab : D.lab d₂ = finv (D.lab d₁) := by rw [hd₁, hd₂]
      have hmk1 : FreeGroup.mk ((D.o :: Ω).map D.lab) = FreeGroup.mk (P ++ S) := by
        rw [hPS, ← evW_fev, ← evW_fev, show P ++ a :: finv a :: S = P ++ [a, finv a] ++ S by simp,
          evW_append, evW_append, evW_append, evW_fev [a, finv a], mk_pair, mul_one]
      have hk1 : FreeGroup.mk [k] ≠ 1 := by
        intro h
        have := eq_of_isReduced FreeGroup.IsReduced.singleton FreeGroup.IsReduced.nil h
        simp at this
      have hLSP : LS ++ LP ≠ [] := by
        intro h
        rw [List.append_eq_nil_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        have hP : P = [] := by simpa using hLP.symm
        have hS : S = [] := by simpa using hLS.symm
        rw [hmk1, hP, hS] at hmk
        exact hk1 (hmk.symm.trans rfl)
      have hoM : D.φ.SameCycle D.o d₁ := (hc.sameCycle_iff).2 (by rw [hL]; simp)
      have hl : ¬ ghost D.φ d₁ := by
        intro hg
        have hc' : Cyc D.φ d₁ [rev d₁] := hg.cyc
        have := hM.unique hc'
        simp only [List.cons.injEq] at this
        exact hLSP this.2
      obtain ⟨φ', hlive, hrest, hinv'⟩ := fold_outer finv_finv hI hM hoM hl hlab
      obtain ⟨q, Q', hq⟩ : ∃ q Q', LS ++ LP = q :: Q' := by
        cases h : LS ++ LP with
        | nil => exact absurd h hLSP
        | cons q Q' => exact ⟨q, Q', rfl⟩
      have hR := hrest q Q' hq
      -- the new outer face, read from the start of `LP ++ LS`
      obtain ⟨o', Ω', ho', hΩ'⟩ : ∃ o' Ω', o' :: Ω' = (LP ++ LS).map (sub d₂ d₁) ∧
          Cyc φ' o' Ω' := by
        cases LP with
        | nil =>
          simp only [List.append_nil] at hq
          refine ⟨sub d₂ d₁ q, Q'.map (sub d₂ d₁), by simp [hq], hR⟩
        | cons p LP' =>
          refine ⟨sub d₂ d₁ p, LP'.map (sub d₂ d₁) ++ LS.map (sub d₂ d₁), by simp, ?_⟩
          have := hR.of_append (U := LS.map (sub d₂ d₁)) (y := sub d₂ d₁ p)
            (W := LP'.map (sub d₂ d₁)) (by rw [← List.map_cons, ← hq]; simp)
          exact this
      have hsc : φ'.SameCycle (sub d₂ d₁ q) o' := by
        apply (hR.sameCycle_iff).2
        have : o' ∈ (LP ++ LS).map (sub d₂ d₁) := by rw [← ho']; exact List.mem_cons_self
        rw [← List.map_cons, ← hq]
        simp only [List.mem_map, List.mem_append] at this ⊢
        obtain ⟨w, hw, rfl⟩ := this
        exact ⟨w, by tauto, rfl⟩
      have hI' := hinv' o' ⟨q, Q', hq, hsc⟩
      have hreading : (o' :: Ω').map D.lab = P ++ S := by
        rw [ho', map_lab_map fun w _ => lab_sub finv_finv hI hlab w, List.map_append, hLP, hLS]
      refine ih Ω'.length ?_ ⟨φ', D.lab, o'⟩ Ω' rfl hI' hΩ' ?_
      · have h1 := congrArg List.length hL
        have h2 := congrArg List.length ho'
        simp at h1 h2
        omega
      · show FreeGroup.mk ((o' :: Ω').map D.lab) = _
        rw [hreading, ← hmk1, hmk]

/-- **The gate theorem** (weak Greendlinger for free groups): under the letter version of C′(1/6), no
letter lies in the normal closure of the relators. -/
theorem letter_not_mem_normalClosure (hR : SCHyp finv R) (k : α × Bool) :
    FreeGroup.mk [k] ∉ Subgroup.normalClosure (FreeGroup.mk '' R) := by
  intro hk
  have hset : FreeGroup.mk '' R = evW fev '' R := by
    ext g; simp only [Set.mem_image]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨r, hr, by rw [evW_fev, h]⟩, fun ⟨r, hr, h⟩ => ⟨r, hr, by rw [← evW_fev, h]⟩⟩
  rw [hset] at hk
  obtain ⟨K, D, Ω, hI, hc, hev⟩ := vanKampen fev fev_finv fev_surj finv_finv hR.rinv_mem hR.rot
    (fun r hr h => by have := hR.len r hr; simp [h] at this) k hk
  rw [evW_fev] at hev
  obtain ⟨D', hI', hc'⟩ := fold_boundary (R := R) k _ D Ω rfl hI hc hev
  exact no_monogon hR _ D' rfl hI' hc'

end SmallCancel.Diagram
