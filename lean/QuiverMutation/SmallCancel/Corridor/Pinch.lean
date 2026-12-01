import QuiverMutation.SmallCancel.Corridor.Walk

/-!
# The corridor lemma: an innermost pinch avoiding a given segment (corridor layer, part 10)

`docs/collatz/BAND-BLUEPRINT.md`, §8. **`pinch_linear`**: if the outer face reads `s ++ τ` with `s` stable-free and
`τ` containing stable letters, then some corridor joins two stable letters of `τ` whose arc `u` (inside `τ`) is
stable-free. Moreover `sideB ++ u` and the word `s ++ τ₁ ++ sideA ++ τ₂` (the pinch `x u x'` replaced by the other
side) have derivations whose tokens, together with the corridor tokens, are distinct tokens of inner faces.

The proof walks the corridor from the first stable letter of `τ`. If its arc still contains stable letters, it
recurses into the first piece (kept as a diagram by `final_split`) and reglues (`reglue`).
-/

namespace SmallCancel.Diagram

open Equiv

variable {E : Type*} [Fintype E] [DecidableEq E] {α : Type*} [DecidableEq α]

/-- The token bookkeeping of a pinch. -/
def PinchTok (D : Diag E (α × Bool)) (tok : E × Bool → ℕ) (Fc : ℕ → List (α × Bool) → Prop)
    (out : List (FreeGroup α × List (α × Bool) × ℕ)) (sides : List (Side α)) : Prop :=
  ((out.map fun e => e.2.2) ++ sides.map fun q => q.2.2.2.2).Nodup ∧
    (∀ e ∈ out, Fc e.2.2 e.2.1 ∧ ∃ y, Inner D D.o y ∧ tok y = e.2.2) ∧
    ∀ q ∈ sides, ∃ y, Inner D D.o y ∧ tok y = q.2.2.2.2

theorem first_st {st : α × Bool → Bool} : ∀ (τ : List (α × Bool)), 0 < τ.countP st →
    ∃ τ₀ x τ', τ = τ₀ ++ x :: τ' ∧ τ₀.countP st = 0 ∧ st x
  | [], h => by simp at h
  | y :: τ, h => by
    by_cases hy : st y
    · exact ⟨[], y, τ, rfl, rfl, hy⟩
    · simp only [List.countP_cons, hy] at h
      obtain ⟨τ₀, x, τ', rfl, h0, hx⟩ := first_st τ (by simpa using h)
      exact ⟨y :: τ₀, x, τ', rfl, by simp [hy, h0], hx⟩

theorem countP_sideB {st : α × Bool → Bool} {sides : List (Side α)}
    (h : ∀ q ∈ sides, q.2.2.2.1.countP st = 0) : (sideB sides).countP st = 0 := by
  induction sides with
  | nil => rfl
  | cons q l ih =>
    rw [sideB_cons, List.countP_append, ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')),
      h q List.mem_cons_self]

theorem cval_map_conj (g : FreeGroup α) (o : List (FreeGroup α × List (α × Bool) × ℕ)) :
    (o.map fun e => (g * e.1, e.2.1, e.2.2)).map (fun e => e.2.2) = o.map fun e => e.2.2 := by
  simp [List.map_map, Function.comp_def]

theorem map_tok_conj (g : FreeGroup α) (o : List (FreeGroup α × List (α × Bool) × ℕ)) :
    (o.map fun e => (g * e.1, e.2.1, e.2.2)).map (fun e => e.2.2) = o.map fun e => e.2.2 := by
  simp [List.map_map, Function.comp_def]

theorem mem_conj {g : FreeGroup α} {o : List (FreeGroup α × List (α × Bool) × ℕ)}
    {e : FreeGroup α × List (α × Bool) × ℕ} (he : e ∈ o.map fun e => (g * e.1, e.2.1, e.2.2)) :
    ∃ e' ∈ o, e.2.1 = e'.2.1 ∧ e.2.2 = e'.2.2 := by
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact ⟨e', he', rfl, rfl⟩

/-- **The corridor lemma (linear form).** -/
theorem pinch_linear {Fc : ℕ → List (α × Bool) → Prop} (st : α × Bool → Bool)
    (hst : ∀ a, st (finv a) = st a) (hF2 : ∀ i l, Fc i l → l.countP st = 0 ∨ l.countP st = 2) :
    ∀ (k : ℕ) (D : Diag E (α × Bool)) (Ω : List (E × Bool)) (tok : E × Bool → ℕ) (s τ : List (α × Bool)),
      τ.countP st = k → 0 < k → s.countP st = 0 → TD D finv tok Fc → Cyc D.φ D.o Ω →
      (D.o :: Ω).map D.lab = s ++ τ →
      ∃ (τ₁ u τ₂ : List (α × Bool)) (x x' : α × Bool) (sides : List (Side α))
        (oU oR : List (FreeGroup α × List (α × Bool) × ℕ)),
        τ = τ₁ ++ x :: (u ++ x' :: τ₂) ∧ u.countP st = 0 ∧ st x ∧ SChain (finv x) sides x' ∧
        (∀ q ∈ sides, Fc q.2.2.2.2 (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP st = 0 ∧
          q.2.2.2.1.countP st = 0) ∧
        FreeGroup.mk (sideB sides ++ u) = cval oU ∧ FreeGroup.mk (s ++ τ₁ ++ sideA sides ++ τ₂) = cval oR ∧
        PinchTok D tok Fc (oU ++ oR) sides := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro D Ω tok s τ hk hk0 hs hD hc hread
    obtain ⟨τ₀, x, τ', rfl, hτ₀, hx⟩ := first_st τ (by rw [hk]; exact hk0)
    rw [show s ++ (τ₀ ++ x :: τ') = (s ++ τ₀) ++ x :: τ' by simp] at hread
    obtain ⟨DU, DR, hDL, hDU, hDR⟩ := List.map_eq_append_iff.1 hread
    obtain ⟨d, DW, rfl, hd, hDW⟩ := List.map_eq_cons_iff.1 hDR
    have hcd : Cyc D.φ d (DW ++ DU) := hc.of_append' hDL
    have hod : D.φ.SameCycle D.o d := (hc.sameCycle_iff).2 (by rw [hDL]; simp)
    have hD' := hD.change_o hod
    have hin_eq : ∀ y, Inner ⟨D.φ, D.lab, d⟩ d y ↔ Inner D D.o y := fun y => inner_change_o hod
    obtain ⟨sides, Df, X₁, X₂, P₁, P₂, hlab, hDf, hcf, hX₁, hX₂, hrd, hsEnd, hchain, hsides, hnd, hwit,
      hinner⟩ := walk_corridor st hst hF2 _ ⟨D.φ, D.lab, d⟩ (DW ++ DU) tok rfl hD' hcd
        (by show st (D.lab d) = true; rw [hd]; exact hx)
    have hrd' : τ' ++ (s ++ τ₀) = P₁ ++ D.lab (rev Df.o) :: P₂ := by
      have := hrd
      simp only [List.map_cons, List.map_append, hd, hDW, hDU, List.cons.injEq] at this
      simpa using this.2
    obtain ⟨Q₁, τ₂, hτ', hP₁, hP₂⟩ := locate_st hsEnd [] τ' (s ++ τ₀) P₁ P₂ (by simp)
      (by rw [List.countP_append, hs, hτ₀]) (by simpa using hrd')
    simp only [List.nil_append] at hP₁
    subst hP₁; subst hP₂
    have hchain' : SChain (finv x) sides (D.lab (rev Df.o)) := by
      have : (⟨D.φ, D.lab, d⟩ : Diag E (α × Bool)).lab d = x := hd
      rw [this] at hchain; exact hchain
    by_cases hu : P₁.countP st = 0
    · -- the arc is stable-free: cut here
      obtain ⟨out₁, out₂, h1, h2, hok⟩ := split_pieces_tok hDf hcf (Perm.SameCycle.refl _ _)
      rw [hlab] at h1 h2
      rw [hX₁] at h1
      rw [hX₂] at h2
      refine ⟨τ₀, P₁, τ₂, x, D.lab (rev Df.o), sides, out₁,
        out₂.map (fun e => ((FreeGroup.mk τ₂)⁻¹ * e.1, e.2.1, e.2.2)), by rw [hτ'], hu, hx, hchain', hsides,
        h1, ?_, ?_⟩
      · rw [cval_conj, ← h2]
        simp only [← FreeGroup.mul_mk]
        group
      · refine ⟨?_, fun e he => ?_, fun q hq => ?_⟩
        · rw [List.map_append, map_tok_conj, List.nodup_append]
          refine ⟨by simpa [List.map_append] using hok.1, hnd, fun i hi j hj hij => ?_⟩
          rw [← List.map_append] at hi
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
          obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
          obtain ⟨-, y, hy, hyt⟩ := hok.2 e (by simpa using he)
          exact (hinner y hy).2 q hq (hyt.trans hij)
        · have he' : ∃ e' ∈ out₁ ++ out₂, e.2.1 = e'.2.1 ∧ e.2.2 = e'.2.2 := by
            rcases List.mem_append.1 he with h | h
            · exact ⟨e, List.mem_append_left _ h, rfl, rfl⟩
            · obtain ⟨e', he', h1, h2⟩ := mem_conj h
              exact ⟨e', List.mem_append_right _ he', h1, h2⟩
          obtain ⟨e', he', h1, h2⟩ := he'
          obtain ⟨hf, y, hy, hyt⟩ := hok.2 e' he'
          exact ⟨by rw [h1, h2]; exact hf, y, (hin_eq y).1 (hinner y hy).1, by rw [h2]; exact hyt⟩
        · obtain ⟨y, hy, hyt⟩ := hwit q hq
          exact ⟨y, (hin_eq y).1 hy, hyt⟩
    · -- recurse into the first piece
      have hX₁ne : X₁ ≠ [] := by
        intro h
        rw [h] at hX₁
        have hP : P₁ = [] := by
          have := congrArg List.length hX₁; simp at this; exact List.length_eq_zero_iff.1 (by omega)
        exact hu (by rw [hP]; rfl)
      obtain ⟨D₁, Ω₁, out₂, hlab₁, hD₁, hc₁, hX₁', h2, hok₂, hinner₁⟩ := final_split hDf hcf hX₁ne
      rw [hlab, hX₂] at h2
      have hread₁ : (D₁.o :: Ω₁).map D₁.lab = sideB sides ++ P₁ := by
        rw [hX₁', hlab₁, hlab]; exact hX₁
      have hsB : (sideB sides).countP st = 0 := countP_sideB (fun q hq => (hsides q hq).2.2)
      have hk' : P₁.countP st < k := by
        rw [← hk, hτ']
        simp only [List.countP_append, List.countP_cons, hx, hsEnd, if_true]
        omega
      obtain ⟨τ₁', u, τ₂', y, y', sides', oU', oR', hP, hu', hy, hch', hsides', hoU, hoR, hpt⟩ :=
        ih _ hk' D₁ Ω₁ tok (sideB sides) P₁ rfl (Nat.pos_of_ne_zero hu) hsB hD₁ hc₁ hread₁
      obtain ⟨C, g₁, g₂, hCt, hCf, hC⟩ := reglue sides x _ hchain'
      have e1 := hC (τ₁' ++ sideA sides' ++ τ₂') (τ₂ ++ (s ++ τ₀))
      set oR : List (FreeGroup α × List (α × Bool) × ℕ) :=
        (C ++ oR'.map (fun e => (g₁ * e.1, e.2.1, e.2.2)) ++ out₂.map (fun e => (g₂ * e.1, e.2.1, e.2.2))).map
          (fun e => (FreeGroup.mk (s ++ τ₀) * e.1, e.2.1, e.2.2))
      refine ⟨τ₀ ++ x :: τ₁', u, τ₂' ++ D.lab (rev Df.o) :: τ₂, y, y', sides', oU', oR, ?_, hu', hy, hch',
        hsides', hoU, ?_, ?_⟩
      · rw [hτ', hP]; simp
      · rw [cval_conj, cval_append, cval_append, cval_conj, cval_conj, ← h2, ← hoR,
          show sideB sides ++ τ₁' ++ sideA sides' ++ τ₂' = sideB sides ++ (τ₁' ++ sideA sides' ++ τ₂') by simp,
          ← e1]
        rw [show s ++ (τ₀ ++ x :: τ₁') ++ sideA sides' ++ (τ₂' ++ D.lab (rev Df.o) :: τ₂) =
            (s ++ τ₀) ++ ([x] ++ τ₁' ++ sideA sides' ++ τ₂' ++ [D.lab (rev Df.o)] ++ τ₂) by simp,
          show x :: (τ₁' ++ sideA sides' ++ τ₂' ++ D.lab (rev Df.o) :: (τ₂ ++ (s ++ τ₀))) =
            ([x] ++ τ₁' ++ sideA sides' ++ τ₂' ++ [D.lab (rev Df.o)] ++ τ₂) ++ (s ++ τ₀) by simp]
        simp only [← FreeGroup.mul_mk]
        group
      · have hD1 : ∀ y, Inner D₁ D₁.o y → Inner D D.o y := fun y hy =>
          (hin_eq y).1 (hinner y (hinner₁ y hy).1).1
        have hDf : ∀ y, Inner Df Df.o y → Inner D D.o y := fun y hy => (hin_eq y).1 (hinner y hy).1
        -- tokens of the three groups
        have hT1 : ∀ i ∈ (oU' ++ oR').map (fun e => e.2.2) ++ sides'.map (fun q => q.2.2.2.2),
            ∃ y, Inner D₁ D₁.o y ∧ tok y = i := by
          intro i hi
          rcases List.mem_append.1 hi with hi | hi
          · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
            obtain ⟨-, y, hy, hyt⟩ := hpt.2.1 e he
            exact ⟨y, hy, hyt⟩
          · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
            exact hpt.2.2 q hq
        have hperm : ((oU' ++ oR).map (fun e => e.2.2) ++ sides'.map (fun q => q.2.2.2.2)).Perm
            (((oU' ++ oR').map (fun e => e.2.2) ++ sides'.map (fun q => q.2.2.2.2)) ++
              (sides.map (fun q => q.2.2.2.2) ++ out₂.map (fun e => e.2.2))) := by
          rw [List.perm_iff_count]
          intro a
          simp only [oR, List.map_append, map_tok_conj, hCt, List.count_append]
          omega
        refine ⟨hperm.nodup_iff.2 ?_, fun e he => ?_, fun q hq => ?_⟩
        · rw [List.nodup_append]
          refine ⟨hpt.1, ?_, fun i hi j hj hij => ?_⟩
          · rw [List.nodup_append]
            refine ⟨hnd, hok₂.1, fun i hi j hj hij => ?_⟩
            obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
            obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
            obtain ⟨-, z, hz, hzt⟩ := hok₂.2 e he
            exact (hinner z hz).2 q hq (hzt.trans hij.symm)
          · obtain ⟨y, hy, rfl⟩ := hT1 i hi
            rcases List.mem_append.1 hj with hj | hj
            · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
              exact (hinner y (hinner₁ y hy).1).2 q hq hij
            · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
              exact (hinner₁ y hy).2 e he hij
        · rcases List.mem_append.1 he with he | he
          · obtain ⟨hf, y, hy, hyt⟩ := hpt.2.1 e (List.mem_append_left _ he)
            exact ⟨hf, y, hD1 y hy, hyt⟩
          · obtain ⟨e₀, he₀, h1, h2⟩ := mem_conj he
            rw [h1, h2]
            rcases List.mem_append.1 he₀ with he₀ | he₀
            · rcases List.mem_append.1 he₀ with he₀ | he₀
              · obtain ⟨q, hq, hr, ht⟩ := hCf e₀ he₀
                obtain ⟨y, hy, hyt⟩ := hwit q hq
                exact ⟨by rw [hr, ht]; exact (hsides q hq).1, y, (hin_eq y).1 hy, by rw [ht]; exact hyt⟩
              · obtain ⟨e₁, he₁, h1', h2'⟩ := mem_conj he₀
                obtain ⟨hf, y, hy, hyt⟩ := hpt.2.1 e₁ (List.mem_append_right _ he₁)
                exact ⟨by rw [h1', h2']; exact hf, y, hD1 y hy, by rw [h2']; exact hyt⟩
            · obtain ⟨e₁, he₁, h1', h2'⟩ := mem_conj he₀
              obtain ⟨hf, y, hy, hyt⟩ := hok₂.2 e₁ he₁
              exact ⟨by rw [h1', h2']; exact hf, y, hDf y hy, by rw [h2']; exact hyt⟩
        · obtain ⟨y, hy, hyt⟩ := hpt.2.2 q hq
          exact ⟨y, hD1 y hy, hyt⟩

end SmallCancel.Diagram
