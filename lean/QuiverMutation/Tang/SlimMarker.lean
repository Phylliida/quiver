import QuiverMutation.Tang.PairMove

/-!
# Marker–marker entries are invariant under pair moves (size reduction, milestone S-A1)

`docs/size-reduction/BLUEPRINT-S.md`, §2.2 (Lemma A.1, Corollary A.2) and §2.3.

Along the pair moves that realise a row orbit (`reach5_of_rowOrbit`), the entries between two markers
never change: the marker rows are supported on their own pair, so in each of the two corrections of a
pair move one factor vanishes (or the two factors are opposite). Hence the gadgets of marker–marker
pairs are never needed (reduction (A) of the blueprint).

* `mm_pairMove`: a pair move leaves every entry `B (mk s₁) (mk s₂)` unchanged (for any `B` with
  `Shape`, skew).
* `MM0`, `mm0_pairMove`: the marker–marker block vanishes, and stays so under pair moves.
* `reach5MM_of_rowOrbit`: every row orbit is realised by pair moves ending in `Shape` **and** with a
  zero marker–marker block.
-/

namespace Tang

open QuiverMutation Matrix

variable {K R : Type*} [DecidableEq K] [DecidableEq R]

/-- **Lemma A.1.** A pair move leaves every marker–marker entry unchanged. -/
theorem mm_pairMove {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (hB : GIsSkew B) (h : Shape E B σ d) (s s₁ s₂ : K) :
    gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false))) B) (mk s₁) (mk s₂) =
      B (mk s₁) (mk s₂) := by
  have hEss : E s s = 0 := by have := hE s s; omega
  have hkj : (kp (σ.symm (s, false)) : I6 K R) ≠ kp (σ.symm (s, true)) := by simp
  have h1 : B (kp (σ.symm (s, false))) (kp (σ.symm (s, true))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  have h2 : B (kp (σ.symm (s, true))) (kp (σ.symm (s, false))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  have hm : ∀ (s' : K) (e : Bool),
      B (mk s') (kp (σ.symm (s, e))) = if s = s' then 4 * sgn e else 0 := by
    intro s' e; rw [h.mark]; simp [mkRow]
  have hm' : ∀ (s' : K) (e : Bool),
      B (kp (σ.symm (s, e))) (mk s') = -(if s = s' then 4 * sgn e else 0) := by
    intro s' e; rw [hB, hm]
  rw [gmutate_pair_off hkj h1 h2 (by simp) (by simp), if_neg (by simp), hm, hm', hm, hm']
  by_cases ha : s = s₁ <;> by_cases hb : s = s₂
  · subst ha; subst hb; norm_num [corr, pos, sgn]
  · rw [if_pos ha, if_neg hb, if_pos ha, if_neg hb]; simp [corr_zero_right]
  · rw [if_neg ha, if_neg ha]; simp [corr_zero_left]
  · rw [if_neg ha, if_neg ha]; simp [corr_zero_left]

/-- The marker–marker block vanishes. -/
def MM0 (B : Matrix (I6 K R) (I6 K R) ℤ) : Prop := ∀ s s' : K, B (mk s) (mk s') = 0

lemma mm0_M6 (E : Matrix K K ℤ) (d : R → K → ℤ) : MM0 (M6 E d) := fun _ _ => rfl

/-- A zero marker–marker block stays zero under a pair move. -/
theorem mm0_pairMove {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (hB : GIsSkew B) (h : Shape E B σ d) (h0 : MM0 B) (s : K) :
    MM0 (gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false))) B)) :=
  fun s₁ s₂ => (mm_pairMove hE hB h s s₁ s₂).trans (h0 s₁ s₂)

/-- **Corollary A.2.** A word of row reflections is realised by pair moves that end in `Shape` with a
zero marker–marker block. -/
theorem reach5MM_of_rowOrbit {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) {X Y : R → K → ℤ}
    (h : RowOrbit (Dof E) X Y) :
    ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)),
      Shape E (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) σ Y ∧
      MM0 (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) := by
  obtain ⟨l, hl⟩ := h
  have key : ∀ l : List K, ∃ (ks : List (Kp K)) (σ : Equiv.Perm (Kp K)),
      Shape E (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) σ (fun c => rowAct (Dof E) l (X c)) ∧
      MM0 (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => exact ⟨[], 1, shape_M6 E X, mm0_M6 E X⟩
    | append_singleton l s ih =>
      obtain ⟨ks, σ, hsh, hmm⟩ := ih
      refine ⟨ks ++ [σ.symm (s, false), σ.symm (s, true)],
        σ.trans (Equiv.swap (s, false) (s, true)), ?_⟩
      have e : gmutateSeq ((ks ++ [σ.symm (s, false), σ.symm (s, true)]).map (kp (R := R)))
          (M6 E X) = gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false)))
            (gmutateSeq (ks.map (kp (R := R))) (M6 E X))) := by
        rw [List.map_append, gmutateSeq_append]; rfl
      have hd : (fun c => rowAct (Dof E) (l ++ [s]) (X c)) =
          fun c => rowRefl (Dof E) s (rowAct (Dof E) l (X c)) := by
        funext c; rw [rowAct_concat]
      have hB : GIsSkew (gmutateSeq (ks.map (kp (R := R))) (M6 E X)) :=
        (M6_skew hE X).gmutateSeq _
      rw [e, hd]
      exact ⟨shape_pairMove hE hsh s, mm0_pairMove hE hB hsh hmm s⟩
  obtain ⟨ks, σ, hsh, hmm⟩ := key l
  refine ⟨ks, σ, ?_, hmm⟩
  have : (fun c => rowAct (Dof E) l (X c)) = Y := funext hl
  rwa [this] at hsh

end Tang

/-
Axiom check (`lean/scratch-SA/AxiomsA1.lean`, 2026-11-30): `mm_pairMove`, `mm0_pairMove`,
`reach5MM_of_rowOrbit` depend on [propext, Classical.choice, Quot.sound].
-/
