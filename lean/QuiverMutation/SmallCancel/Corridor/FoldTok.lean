import QuiverMutation.SmallCancel.Corridor.VKTok
import QuiverMutation.SmallCancel.Diagram.FreeGroup

/-!
# Folding the boundary, with tokens (corridor layer, part 5)

`docs/collatz/BAND-BLUEPRINT.md`, §8. `fold_outer_tok`: folding a cancelling pair on the outer face keeps the
token invariant (inner faces are only renamed by `sub`; the new token map is `tok` updated at `d₁`), and the
tokens of the new inner faces are tokens of old inner faces. `fold_reduce_tok`: the outer reading can be folded
down to any reduced word with the same value.
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {A : Type*} {inv : A → A} {Good : List A → Prop}
variable {φ φ' : Perm (E × Bool)} {d₁ d₂ : E × Bool} {Q : List (E × Bool)}

theorem tok_sub {tok : E × Bool → ℕ} {w : E × Bool} (hw : w ∉ d₁ :: d₂ :: Q) :
    Function.update tok d₁ (tok (rev d₂)) (sub d₂ d₁ w) = tok w := by
  by_cases h : w = rev d₂
  · rw [sub, if_pos h, Function.update_self, h]
  · rw [sub, if_neg h, Function.update_of_ne]
    intro e; exact hw (by rw [e]; exact List.mem_cons_self)

/-- **Folding on the outer face keeps the tokens.** -/
theorem fold_outer_tok (hinv : ∀ a, inv (inv a) = a) {D : Diag E A} (hI : Inv inv Good D D.o)
    {tok : E × Bool → ℕ} {Fc : ℕ → List A → Prop} (hT : TokInv D D.o tok Fc)
    (hM : Cyc D.φ d₁ (d₂ :: Q)) (ho : D.φ.SameCycle D.o d₁) (hl : ¬ ghost D.φ d₁)
    (hlab : D.lab d₂ = inv (D.lab d₁)) :
    ∃ φ', FoldRest φ' d₁ d₂ Q ∧ ∀ o', (∃ q Q', Q = q :: Q' ∧ φ'.SameCycle (sub d₂ d₁ q) o') →
      Inv inv Good ⟨φ', D.lab, o'⟩ o' ∧
      TokInv ⟨φ', D.lab, o'⟩ o' (Function.update tok d₁ (tok (rev d₂))) Fc ∧
      ∀ z, Inner ⟨φ', D.lab, o'⟩ o' z → ∃ z₀, Inner D D.o z₀ ∧
        Function.update tok d₁ (tok (rev d₂)) z = tok z₀ := by
  obtain ⟨φ', he', hg, hold, hrest, -, -⟩ := fold_core hM hI.1 hl
  refine ⟨φ', hrest, fun o' ho' => ?_⟩
  obtain ⟨q₀, Q₀, hQ₀, hq₀⟩ := ho'
  -- an inner face of the new diagram is the image of an inner face of the old one
  have hcl : ∀ z C, Cyc φ' z C → ¬ ghost φ' z → ¬ φ'.SameCycle o' z →
      ∃ z₀ C₀, Cyc D.φ z₀ C₀ ∧ (∀ w ∈ z₀ :: C₀, w ∉ d₁ :: d₂ :: Q) ∧ sub d₂ d₁ z₀ = z ∧
        C = C₀.map (sub d₂ d₁) ∧ Inner D D.o z₀ := by
    intro z C hz hzg hzo
    rcases fold_classify hM hg hold hrest hz hzg with ⟨q, Q', hQ, hq⟩ | ⟨z₀, C₀, h0, hdis, hs, hC⟩
    · rw [hQ] at hQ₀
      obtain ⟨rfl, rfl⟩ := List.cons.inj hQ₀
      exact absurd (hq₀.symm.trans hq) hzo
    · have hno : ¬ D.φ.SameCycle D.o z₀ := fun h =>
        hdis z₀ List.mem_cons_self ((hM.sameCycle_iff).1 (ho.symm.trans h))
      have hng : ¬ ghost D.φ z₀ := by
        intro hgz
        have hC0 : C₀ = [rev z₀] := h0.unique hgz.cyc
        have h1 : z₀ ≠ rev d₂ := fun e => hdis (rev z₀) (by simp [hC0]) (by rw [e, rev_rev]; simp)
        have h2 : rev z₀ ≠ rev d₂ := fun e => hdis z₀ (by simp) (by
          have : z₀ = d₂ := by rw [← rev_rev z₀, e, rev_rev]
          rw [this]; simp)
        apply hzg
        rw [← hs, hC, hC0] at hz
        simp only [List.map_cons, List.map_nil, sub_of_ne h1, sub_of_ne h2] at hz
        rw [← hs, sub_of_ne h1]
        exact hz.ghost
      exact ⟨z₀, C₀, h0, hdis, hs, hC, hng, hno, hno⟩
  have hInv : Inv inv Good ⟨φ', D.lab, o'⟩ o' := by
    refine ⟨he', hI.2.1, fun z C hz hzg hzo _ => ?_⟩
    obtain ⟨z₀, C₀, h0, -, hs, hC, hin⟩ := hcl z C hz hzg hzo
    rw [← hs, hC, ← List.map_cons, map_lab_map fun w _ => lab_sub hinv hI hlab w]
    exact hI.2.2 z₀ C₀ h0 hin.1 hin.2.1 hin.2.1
  refine ⟨hInv, ⟨fun z w hz hzw => ?_, fun z C hz hin => ?_, fun z z' hz hz' hzz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨C, hC'⟩ := exists_cyc φ' z
    obtain ⟨z₀, C₀, h0, hdis, hs, hC, hin⟩ := hcl z C hC' hz.1 hz.2.1
    have hw : w ∈ (z₀ :: C₀).map (sub d₂ d₁) := by
      rw [List.map_cons, hs, ← hC]; exact (hC'.sameCycle_iff).1 hzw
    obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
    rw [tok_sub (hdis w₀ hw₀), ← hs, tok_sub (hdis z₀ List.mem_cons_self)]
    exact hT.const z₀ w₀ hin ((h0.sameCycle_iff).2 hw₀)
  · obtain ⟨z₀, C₀, h0, hdis, hs, hC, hin⟩ := hcl z C hz hin.1 hin.2.1
    rw [← hs, tok_sub (hdis z₀ List.mem_cons_self), hC, ← List.map_cons,
      map_lab_map fun w _ => lab_sub hinv hI hlab w]
    exact hT.face z₀ C₀ h0 hin
  · obtain ⟨C, hC'⟩ := exists_cyc φ' z
    obtain ⟨C', hC''⟩ := exists_cyc φ' z'
    obtain ⟨z₀, C₀, h0, hdis, hs, hC, hin⟩ := hcl z C hC' hz.1 hz.2.1
    obtain ⟨z₀', C₀', h0', hdis', hs', hC2, hin'⟩ := hcl z' C' hC'' hz'.1 hz'.2.1
    rw [← hs, ← hs', tok_sub (hdis z₀ List.mem_cons_self), tok_sub (hdis' z₀' List.mem_cons_self)] at hzz
    have hsc := hT.inj z₀ z₀' hin hin' hzz
    have hm : z₀' ∈ z₀ :: C₀ := (h0.sameCycle_iff).1 hsc
    refine (hC'.sameCycle_iff).2 ?_
    rw [← hs', hC, ← hs, ← List.map_cons]
    exact List.mem_map_of_mem hm
  · obtain ⟨C, hC'⟩ := exists_cyc φ' z
    obtain ⟨z₀, C₀, h0, hdis, hs, hC, hin⟩ := hcl z C hC' hz.1 hz.2.1
    exact ⟨z₀, hin, by rw [← hs, tok_sub (hdis z₀ List.mem_cons_self)]⟩

section Reduce

variable {α : Type*} [DecidableEq α] {G : List (α × Bool) → Prop}

/-- **Folding the outer reading down to a reduced word**, keeping the tokens. -/
theorem fold_reduce_tok {Fc : ℕ → List (α × Bool) → Prop} {w : List (α × Bool)} (hw : FreeGroup.IsReduced w)
    (hw0 : w ≠ []) :
    ∀ (n : ℕ) (D : Diag E (α × Bool)) (Ω : List (E × Bool)) (tok : E × Bool → ℕ), Ω.length = n →
      Inv finv G D D.o → TokInv D D.o tok Fc → Cyc D.φ D.o Ω →
      FreeGroup.mk ((D.o :: Ω).map D.lab) = FreeGroup.mk w →
      ∃ (D' : Diag E (α × Bool)) (Ω' : List (E × Bool)) (tok' : E × Bool → ℕ), D'.lab = D.lab ∧
        Inv finv G D' D'.o ∧ TokInv D' D'.o tok' Fc ∧ Cyc D'.φ D'.o Ω' ∧ (D'.o :: Ω').map D'.lab = w ∧
        ∀ z, Inner D' D'.o z → ∃ z₀, Inner D D.o z₀ ∧ tok' z = tok z₀ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro D Ω tok hn hI hT hc hmk
    by_cases hred : FreeGroup.IsReduced ((D.o :: Ω).map D.lab)
    · exact ⟨D, Ω, tok, rfl, hI, hT, hc, eq_of_isReduced hred hw hmk, fun z hz => ⟨z, hz, rfl⟩⟩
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
      have hLSP : LS ++ LP ≠ [] := by
        intro h
        rw [List.append_eq_nil_iff] at h
        obtain ⟨rfl, rfl⟩ := h
        have hP : P = [] := by simpa using hLP.symm
        have hS : S = [] := by simpa using hLS.symm
        rw [hmk1, hP, hS] at hmk
        exact hw0 (eq_of_isReduced hw FreeGroup.IsReduced.nil hmk.symm)
      have hoM : D.φ.SameCycle D.o d₁ := (hc.sameCycle_iff).2 (by rw [hL]; simp)
      have hl : ¬ ghost D.φ d₁ := by
        intro hg
        have hc' : Cyc D.φ d₁ [rev d₁] := hg.cyc
        have := hM.unique hc'
        simp only [List.cons.injEq] at this
        exact hLSP this.2
      obtain ⟨φ', hrest, hinv'⟩ := fold_outer_tok finv_finv hI hT hM hoM hl hlab
      obtain ⟨q, Q', hq⟩ : ∃ q Q', LS ++ LP = q :: Q' := by
        cases h : LS ++ LP with
        | nil => exact absurd h hLSP
        | cons q Q' => exact ⟨q, Q', rfl⟩
      have hR := hrest q Q' hq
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
      obtain ⟨hI', hT', hsub⟩ := hinv' o' ⟨q, Q', hq, hsc⟩
      have hreading : (o' :: Ω').map D.lab = P ++ S := by
        rw [ho', map_lab_map fun w _ => lab_sub finv_finv hI hlab w, List.map_append, hLP, hLS]
      obtain ⟨D'', Ω'', tok'', hlab'', hI'', hT'', hc'', hread'', hsub''⟩ :=
        ih Ω'.length (by
          have h1 := congrArg List.length hL
          have h2 := congrArg List.length ho'
          simp at h1 h2
          omega) ⟨φ', D.lab, o'⟩ Ω' _ rfl hI' hT' hΩ' (by
          show FreeGroup.mk ((o' :: Ω').map D.lab) = _
          rw [hreading, ← hmk1, hmk])
      refine ⟨D'', Ω'', tok'', hlab'', hI'', hT'', hc'', hread'', fun z hz => ?_⟩
      obtain ⟨z₁, hz₁, h1⟩ := hsub'' z hz
      obtain ⟨z₀, hz₀, h0⟩ := hsub z₁ hz₁
      exact ⟨z₀, hz₀, h1.trans h0⟩

end Reduce

end SmallCancel.Diagram
