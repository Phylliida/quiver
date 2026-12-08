import QuiverMutation.Surfaces.Gluing
import QuiverMutation.Surfaces.FlipLocal

/-!
# Flips and mutations (SURF, milestone M2)

[FST, Def 3.5] A flip removes an arc `γ` of an ideal triangulation and replaces it by the other diagonal of the
quadrilateral formed by the two triangles adjacent to `γ`; the folded side of a self-folded triangle cannot be
flipped.  In the dart model the arc `{e1, e2}` (`e2 = α e1`) is flippable iff `e2` is not in the triangle of
`e1`; writing `x_i = σ e_i`, `y_i = σ² e_i`, the quadrilateral has sides `x1 y1 x2 y2` (in this cyclic order) and
the new triangles are `(e1, y1, x2)` and `(e2, y2, x1)`.  The gluing `α` is unchanged, so the arcs keep their
labels, and the new diagonal keeps the label of the old one.

Main result: `flip_Bmat` = [FST, Prop 4.8]: `B(f_k T) = μ_k(B(T))`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open FlipLocal

namespace FlipLocal

lemma alphaRel_zero_right (b : Pat) (u : Fin 6) : alphaRel b u 0 = true ↔ u = 3 := by
  cases b; fin_cases u <;> simp [alphaRel]

lemma alphaRel_three_right (b : Pat) (u : Fin 6) : alphaRel b u 3 = true ↔ u = 0 := by
  cases b; fin_cases u <;> simp [alphaRel]

lemma alphaRel_zero_left (b : Pat) (v : Fin 6) : alphaRel b 0 v = true ↔ v = 3 := by
  cases b; fin_cases v <;> simp [alphaRel]

lemma alphaRel_three_left (b : Pat) (v : Fin 6) : alphaRel b 3 v = true ↔ v = 0 := by
  cases b; fin_cases v <;> simp [alphaRel]

lemma oldSucc_ne1 (u : Fin 6) : u ≠ oldSucc u := by fin_cases u <;> decide
lemma oldSucc_ne2 (u : Fin 6) : oldSucc (oldSucc u) ≠ u := by fin_cases u <;> decide
lemma newSucc_ne1 (u : Fin 6) : u ≠ newSucc u := by fin_cases u <;> decide
lemma newSucc_ne2 (u : Fin 6) : newSucc (newSucc u) ≠ u := by fin_cases u <;> decide

lemma oldSF_iff (b : Pat) (u : Fin 6) :
    (alphaRel b u (oldSucc u) = true ∨ alphaRel b (oldSucc u) (oldSucc (oldSucc u)) = true ∨
      alphaRel b (oldSucc (oldSucc u)) u = true) ↔ oldSF b u = true := by
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert u g12 g14 g15 g24 g25 g45
    decide +kernel

lemma newSF_iff (b : Pat) (u : Fin 6) :
    (alphaRel b u (newSucc u) = true ∨ alphaRel b (newSucc u) (newSucc (newSucc u)) = true ∨
      alphaRel b (newSucc (newSucc u)) u = true) ↔ newSF b u = true := by
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert u g12 g14 g15 g24 g25 g45
    decide +kernel

lemma valid_of_functional (b : Pat)
    (hb : ∀ u v w : Fin 6, v ≠ w → alphaRel b u v = true → alphaRel b u w = true → False) : b.valid = true := by
  cases b with
  | mk g12 g14 g15 g24 g25 g45 =>
    revert g12 g14 g15 g24 g25 g45
    decide +kernel

lemma exists_of_unmatched_false (b : Pat) (u : Fin 6) (hu : unmatched b u = false) :
    ∃ x, alphaRel b u x = true := by
  unfold unmatched at hu
  simp only [Bool.not_eq_eq_eq_not, Bool.not_false, Bool.or_eq_true] at hu
  rcases hu with ((((h | h) | h) | h) | h) | h <;> exact ⟨_, h⟩

lemma unmatched_of_forall (b : Pat) (u : Fin 6) (hu : ∀ x, alphaRel b u x = false) : unmatched b u = true := by
  simp [unmatched, hu]

lemma piOld_zero (b : Pat) : piOld b 0 = 0 := by cases b; rfl

lemma piNew_zero (b : Pat) : piNew b 0 = 0 := by cases b; rfl

end FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D)

/-- The arc of the dart `e` can be flipped ([FST, Def 3.5]): `e` is glued, and not to a side of its own triangle. -/
def Flippable (e : D) : Prop := G.α e ≠ e ∧ ¬ G.Fold e

instance (e : D) : Decidable (G.Flippable e) := by unfold Flippable; infer_instance

lemma α_eq_comm {x y : D} : G.α x = y ↔ G.α y = x := by
  constructor
  · rintro rfl; exact G.α2 x
  · rintro rfl; exact G.α2 y

/-- The six darts `e1, x1, y1, e2, x2, y2` of the quadrilateral of the arc of `e`. -/
def sixPos (e : D) (u : Fin 6) : D :=
  ![e, G.σ e, G.σ (G.σ e), G.α e, G.σ (G.α e), G.σ (G.σ (G.α e))] u

/-- The new successor map after flipping the arc of `e`. -/
def flipσ (e x : D) : D :=
  if x = e then G.σ (G.σ e)
  else if x = G.σ (G.σ e) then G.σ (G.α e)
  else if x = G.σ (G.α e) then e
  else if x = G.α e then G.σ (G.σ (G.α e))
  else if x = G.σ (G.σ (G.α e)) then G.σ e
  else if x = G.σ e then G.α e
  else G.σ x

/-- The gluing pattern of the four sides of the quadrilateral. -/
def pat (e : D) : Pat :=
  ⟨decide (G.α (G.σ e) = G.σ (G.σ e)), decide (G.α (G.σ e) = G.σ (G.α e)),
    decide (G.α (G.σ e) = G.σ (G.σ (G.α e))), decide (G.α (G.σ (G.σ e)) = G.σ (G.α e)),
    decide (G.α (G.σ (G.σ e)) = G.σ (G.σ (G.α e))), decide (G.α (G.σ (G.α e)) = G.σ (G.σ (G.α e)))⟩

variable {G} {e : D}

omit [Fintype D] [DecidableEq D] in
lemma σ_sixPos (u : Fin 6) : G.σ (G.sixPos e u) = G.sixPos e (oldSucc u) := by
  fin_cases u <;> simp [sixPos, oldSucc, G.σ3]

section six

variable (h : G.Flippable e)
include h

lemma Flippable.six_ne :
    e ≠ G.σ e ∧ e ≠ G.σ (G.σ e) ∧ e ≠ G.α e ∧ e ≠ G.σ (G.α e) ∧ e ≠ G.σ (G.σ (G.α e)) ∧
    G.σ e ≠ G.σ (G.σ e) ∧ G.σ e ≠ G.α e ∧ G.σ e ≠ G.σ (G.α e) ∧ G.σ e ≠ G.σ (G.σ (G.α e)) ∧
    G.σ (G.σ e) ≠ G.α e ∧ G.σ (G.σ e) ≠ G.σ (G.α e) ∧ G.σ (G.σ e) ≠ G.σ (G.σ (G.α e)) ∧
    G.α e ≠ G.σ (G.α e) ∧ G.α e ≠ G.σ (G.σ (G.α e)) ∧ G.σ (G.α e) ≠ G.σ (G.σ (G.α e)) := by
  have hae : G.α e ≠ e := h.1
  have h1 : G.α e ≠ G.σ e := fun h' => h.2 (Or.inl h')
  have h2 : G.α e ≠ G.σ (G.σ e) := fun h' => h.2 (Or.inr h')
  have e_x2 : e ≠ G.σ (G.α e) := by
    intro h'; apply h2; have := congrArg (fun x => G.σ (G.σ x)) h'; simp only [G.σ3] at this; exact this.symm
  have e_y2 : e ≠ G.σ (G.σ (G.α e)) := by
    intro h'; apply h1; have := congrArg G.σ h'; rw [G.σ3] at this; exact this.symm
  refine ⟨fun h' => G.σne e h'.symm, fun h' => G.σσ_ne e h'.symm, fun h' => hae h'.symm, e_x2, e_y2,
    G.σ_ne_σσ e, fun h' => h1 h'.symm, fun h' => hae (G.σ_injective h').symm, ?_, fun h' => h2 h'.symm, ?_, ?_,
    fun h' => G.σne _ h'.symm, fun h' => G.σσ_ne _ h'.symm, G.σ_ne_σσ _⟩
  · intro h'; exact e_x2 (G.σ_injective h')
  · intro h'; apply h1; exact (G.σ_injective h').symm
  · intro h'; exact hae (G.σ_injective (G.σ_injective h')).symm

lemma sixPos_injective : Function.Injective (G.sixPos e) := by
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h.six_ne
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp_all [sixPos]

lemma flipσ_sixPos (u : Fin 6) : G.flipσ e (G.sixPos e u) = G.sixPos e (newSucc u) := by
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h.six_ne
  fin_cases u <;> simp [sixPos, newSucc, flipσ, h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34,
    h35, h45, h01.symm, h02.symm, h03.symm, h04.symm, h05.symm, h12.symm, h13.symm, h14.symm, h15.symm, h23.symm,
    h24.symm, h25.symm, h34.symm, h35.symm, h45.symm]

end six

lemma flipσ_out {x : D} (hx : ∀ u, G.sixPos e u ≠ x) : G.flipσ e x = G.σ x := by
  have h0 : e ≠ x := hx 0
  have h1 : G.σ e ≠ x := hx 1
  have h2 : G.σ (G.σ e) ≠ x := hx 2
  have h3 : G.α e ≠ x := hx 3
  have h4 : G.σ (G.α e) ≠ x := hx 4
  have h5 : G.σ (G.σ (G.α e)) ≠ x := hx 5
  simp [flipσ, Ne.symm h0, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5]

lemma σ_out {x : D} (hx : ∀ u, G.sixPos e u ≠ x) : ∀ u, G.sixPos e u ≠ G.σ x := by
  intro u hu
  apply hx (oldSucc (oldSucc u))
  rw [← σ_sixPos, ← σ_sixPos, hu, G.σ3]

lemma newSucc_three (u : Fin 6) : newSucc (newSucc (newSucc u)) = u := by fin_cases u <;> rfl

lemma newSucc_ne (u : Fin 6) : newSucc u ≠ u := by fin_cases u <;> decide

lemma flipσ_three (h : G.Flippable e) (x : D) : G.flipσ e (G.flipσ e (G.flipσ e x)) = x := by
  by_cases hx : ∃ u, G.sixPos e u = x
  · obtain ⟨u, rfl⟩ := hx
    rw [flipσ_sixPos h, flipσ_sixPos h, flipσ_sixPos h, newSucc_three]
  · simp only [not_exists] at hx
    rw [flipσ_out hx, flipσ_out (σ_out hx), flipσ_out (σ_out (σ_out hx)), G.σ3]

lemma flipσ_ne (h : G.Flippable e) (x : D) : G.flipσ e x ≠ x := by
  by_cases hx : ∃ u, G.sixPos e u = x
  · obtain ⟨u, rfl⟩ := hx
    rw [flipσ_sixPos h]
    exact fun h' => newSucc_ne u (sixPos_injective h h')
  · simp only [not_exists] at hx
    rw [flipσ_out hx]; exact G.σne x

/-- The flip of the arc of `e` ([FST, Def 3.5]); the identity if the arc is not flippable.  The gluing `α`
is unchanged (literally), so the arcs, and their labels, are the same before and after the flip. -/
def flip (G : Gluing D) (e : D) : Gluing D where
  σ := if G.Flippable e then G.flipσ e else G.σ
  α := G.α
  σ3 := by
    by_cases h : G.Flippable e
    · simp only [if_pos h]; exact flipσ_three h
    · simp only [if_neg h]; exact G.σ3
  σne := by
    by_cases h : G.Flippable e
    · simp only [if_pos h]; exact flipσ_ne h
    · simp only [if_neg h]; exact G.σne
  α2 := G.α2

/-- The flip of a flippable arc. -/
abbrev flipCore (h : G.Flippable e) : Gluing D := G.flip e

@[simp] lemma flipCore_α (h : G.Flippable e) : (G.flipCore h).α = G.α := rfl

lemma flipCore_σ (h : G.Flippable e) : (G.flipCore h).σ = G.flipσ e := by
  simp only [flipCore, flip, if_pos h]

@[simp] lemma flip_α (G : Gluing D) (e : D) : (G.flip e).α = G.α := rfl

lemma flip_eq_flipCore (h : G.Flippable e) : G.flip e = G.flipCore h := rfl

lemma flip_of_not {G : Gluing D} {e : D} (h : ¬ G.Flippable e) : G.flip e = G := by
  unfold flip; cases G; simp only [if_neg h]

/-! ### The gluing pattern -/

section pattern

variable (h : G.Flippable e)
include h

omit h in
lemma sixPos_three : G.sixPos e 3 = G.α (G.sixPos e 0) := rfl

omit h in
lemma sixPos_zero : G.sixPos e 0 = G.α (G.sixPos e 3) := (G.α2 e).symm

lemma alpha_sixPos_zero_iff (u : Fin 6) : G.α (G.sixPos e u) = G.sixPos e 0 ↔ u = 3 := by
  rw [sixPos_zero, (G.α_injective).eq_iff]
  exact (sixPos_injective h).eq_iff

lemma alpha_sixPos_three_iff (u : Fin 6) : G.α (G.sixPos e u) = G.sixPos e 3 ↔ u = 0 := by
  rw [sixPos_three, (G.α_injective).eq_iff]
  exact (sixPos_injective h).eq_iff

/-- Gluings between positions of the quadrilateral are recorded by the pattern. -/
lemma alpha_sixPos_iff {u v : Fin 6} (huv : u ≠ v) :
    G.α (G.sixPos e u) = G.sixPos e v ↔ alphaRel (G.pat e) u v = true := by
  by_cases hv0 : v = 0
  · subst hv0; rw [alpha_sixPos_zero_iff h, alphaRel_zero_right]
  by_cases hv3 : v = 3
  · subst hv3; rw [alpha_sixPos_three_iff h, alphaRel_three_right]
  by_cases hu0 : u = 0
  · subst hu0
    rw [show G.sixPos e 0 = G.α (G.sixPos e 3) from sixPos_zero, G.α2, (sixPos_injective h).eq_iff,
      alphaRel_zero_left]
    exact eq_comm
  by_cases hu3 : u = 3
  · subst hu3
    rw [show G.sixPos e 3 = G.α (G.sixPos e 0) from sixPos_three, G.α2, (sixPos_injective h).eq_iff,
      alphaRel_three_left]
    exact eq_comm
  fin_cases u <;> fin_cases v <;> simp_all [sixPos, alphaRel, pat] <;> rw [G.α_eq_comm]

lemma pat_valid : (G.pat e).valid = true := by
  apply valid_of_functional
  intro u v w hvw huv huw
  have hv : u ≠ v := fun h' => by subst h'; simp [alphaRel_self] at huv
  have hw : u ≠ w := fun h' => by subst h'; simp [alphaRel_self] at huw
  have e1 := (alpha_sixPos_iff h hv).mpr huv
  have e2 := (alpha_sixPos_iff h hw).mpr huw
  exact hvw (sixPos_injective h (e1.symm.trans e2))

/-- Self-folded triangles before the flip, read off the pattern. -/
lemma SF_sixPos (u : Fin 6) : G.SF (G.sixPos e u) ↔ oldSF (G.pat e) u = true := by
  unfold SF
  simp only [σ_sixPos]
  rw [alpha_sixPos_iff h (oldSucc_ne1 u), alpha_sixPos_iff h (oldSucc_ne1 _),
    alpha_sixPos_iff h (oldSucc_ne2 u)]
  exact oldSF_iff _ u

/-- Self-folded triangles after the flip, read off the pattern. -/
lemma SF'_sixPos (u : Fin 6) : (G.flipCore h).SF (G.sixPos e u) ↔ newSF (G.pat e) u = true := by
  unfold SF
  simp only [flipCore_σ, flipCore_α, flipσ_sixPos h]
  rw [alpha_sixPos_iff h (newSucc_ne1 u), alpha_sixPos_iff h (newSucc_ne1 _),
    alpha_sixPos_iff h (newSucc_ne2 u)]
  exact newSF_iff _ u

lemma piD_sixPos (u : Fin 6) : G.piD (G.sixPos e u) = arcOf G.α (G.sixPos e (piOld (G.pat e) u)) := by
  unfold piD piOld
  simp only [σ_sixPos]
  by_cases h1 : alphaRel (G.pat e) u (oldSucc u) = true
  · rw [if_pos ((alpha_sixPos_iff h (oldSucc_ne1 u)).mpr h1), if_pos h1]
  · rw [if_neg (fun hh => h1 ((alpha_sixPos_iff h (oldSucc_ne1 u)).mp hh)), if_neg h1]
    by_cases h2 : alphaRel (G.pat e) u (oldSucc (oldSucc u)) = true
    · rw [if_pos ((alpha_sixPos_iff h (oldSucc_ne2 u).symm).mpr h2), if_pos h2]
    · rw [if_neg (fun hh => h2 ((alpha_sixPos_iff h (oldSucc_ne2 u).symm).mp hh)), if_neg h2]

lemma piD'_sixPos (u : Fin 6) :
    (G.flipCore h).piD (G.sixPos e u) = arcOf G.α (G.sixPos e (piNew (G.pat e) u)) := by
  unfold piD piNew
  simp only [flipCore_σ, flipCore_α, flipσ_sixPos h]
  by_cases h1 : alphaRel (G.pat e) u (newSucc u) = true
  · rw [if_pos ((alpha_sixPos_iff h (newSucc_ne1 u)).mpr h1), if_pos h1]
  · rw [if_neg (fun hh => h1 ((alpha_sixPos_iff h (newSucc_ne1 u)).mp hh)), if_neg h1]
    by_cases h2 : alphaRel (G.pat e) u (newSucc (newSucc u)) = true
    · rw [if_pos ((alpha_sixPos_iff h (newSucc_ne2 u).symm).mpr h2), if_pos h2]
    · rw [if_neg (fun hh => h2 ((alpha_sixPos_iff h (newSucc_ne2 u).symm).mp hh)), if_neg h2]

lemma piD'_out {d : D} (hd : ∀ u, G.sixPos e u ≠ d) : (G.flipCore h).piD d = G.piD d := by
  unfold piD
  simp only [flipCore_σ, flipCore_α, flipσ_out hd, flipσ_out (σ_out hd)]

omit h in
lemma piD_out {d : D} (hd : ∀ u, G.sixPos e u ≠ d) :
    ∃ d', (∀ u, G.sixPos e u ≠ d') ∧ G.piD d = arcOf G.α d' := by
  unfold piD
  split_ifs
  · exact ⟨_, σ_out (σ_out hd), rfl⟩
  · exact ⟨_, σ_out hd, rfl⟩
  · exact ⟨_, hd, rfl⟩

/-- The trace of the arc of a glued position. -/
lemma trace_sixPos (w : Fin 6) (hw : G.α (G.sixPos e w) ≠ G.sixPos e w) :
    Finset.univ.filter (fun v => (arcOf G.α (G.sixPos e v)).isSome ∧
      arcOf G.α (G.sixPos e v) = arcOf G.α (G.sixPos e w)) = traceOfPos (G.pat e) w := by
  obtain ⟨c, hc⟩ := arcOf_some_of_ne hw
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, traceOfPos, Finset.mem_insert]
  constructor
  · rintro ⟨-, hv⟩
    rw [hc] at hv
    rcases eq_or_eq_alpha_of_arcOf hc hv with h1 | h1
    · exact Or.inl (sixPos_injective h h1)
    · by_cases hvw : v = w
      · exact Or.inl hvw
      · exact Or.inr ((alpha_sixPos_iff h (Ne.symm hvw)).mp h1.symm)
  · rintro (rfl | hv)
    · exact ⟨by rw [hc]; rfl, rfl⟩
    · have hvw : w ≠ v := fun h' => by subst h'; simp [alphaRel_self] at hv
      have h1 := (alpha_sixPos_iff h hvw).mpr hv
      rw [← h1, arcOf_alpha G.α2, hc]
      exact ⟨rfl, rfl⟩

end pattern

/-! ### The local profile of an arc and the decomposition of `B` -/

section decomp

variable (h : G.Flippable e)
include h

/-- The flipped arc. -/
def kArc : Arc G.α := ⟨s(e, G.α e), e, h.1, rfl⟩

lemma arcOf_kArc : arcOf G.α e = some (kArc h) := by
  unfold arcOf kArc; rw [dif_neg h.1]

lemma arcOf_alpha_kArc : arcOf G.α (G.α e) = some (kArc h) := by
  rw [arcOf_alpha G.α2]; exact arcOf_kArc h

omit h in
/-- The set of positions carrying `π(a)`. -/
noncomputable def prof (H : Gluing D) (pv : Fin 6 → D) (a : Arc H.α) : Finset (Fin 6) :=
  Finset.univ.filter (fun u => (arcOf H.α (pv u)).isSome ∧ arcOf H.α (pv u) = H.piA a)

omit h in
lemma chi_pv (H : Gluing D) (pv : Fin 6 → D) (a : Arc H.α) (u : Fin 6) :
    H.chi a (pv u) = ind (prof H pv a) u := by
  unfold chi ind prof
  simp

omit h in
/-- One summand of `B a b`. -/
noncomputable def wt (H : Gluing D) (a b : Arc H.α) (d : D) : ℤ :=
  if H.SF d then 0 else H.chi a d * H.chi b (H.σ d) - H.chi b d * H.chi a (H.σ d)

omit h in
lemma Bmat_eq_wt (H : Gluing D) (a b : Arc H.α) : H.Bmat a b = ∑ d, wt H a b d := rfl

/-- Splitting a sum over darts into the quadrilateral and the rest. -/
lemma sum_split (f : D → ℤ) :
    ∑ d, f d = ∑ u, f (G.sixPos e u) + ∑ d ∈ Finset.univ.filter (fun d => ∀ u, G.sixPos e u ≠ d), f d := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun d => ∃ u, G.sixPos e u = d)]
  congr 1
  · have : Finset.univ.filter (fun d => ∃ u, G.sixPos e u = d) = Finset.univ.image (G.sixPos e) := by
      ext d; simp
    rw [this, Finset.sum_image (fun x _ y _ hxy => sixPos_injective h hxy)]
  · congr 1
    ext d; simp

lemma local_old (a b : Arc G.α) :
    ∑ u, wt G a b (G.sixPos e u) =
      L oldSucc (oldSF (G.pat e)) (prof G (G.sixPos e) a) (prof G (G.sixPos e) b) := by
  unfold L wt
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [σ_sixPos, chi_pv, chi_pv, chi_pv, chi_pv]
  by_cases hs : oldSF (G.pat e) u = true
  · rw [if_pos ((SF_sixPos h u).mpr hs), if_pos hs]
  · rw [if_neg (fun hh => hs ((SF_sixPos h u).mp hh)), if_neg hs]

lemma local_new (a b : Arc G.α) :
    ∑ u, wt (G.flipCore h) a b (G.sixPos e u) =
      L newSucc (newSF (G.pat e)) (prof (G.flipCore h) (G.sixPos e) a)
        (prof (G.flipCore h) (G.sixPos e) b) := by
  unfold L wt
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [flipCore_σ, flipσ_sixPos h, chi_pv, chi_pv, chi_pv, chi_pv]
  by_cases hs : newSF (G.pat e) u = true
  · rw [if_pos ((SF'_sixPos h u).mpr hs), if_pos hs]
  · rw [if_neg (fun hh => hs ((SF'_sixPos h u).mp hh)), if_neg hs]

/-- No dart outside the quadrilateral carries the arc of a position that is `e1`, `e2`, or a side glued to
another position. -/
lemma not_carry_out {w : Fin 6} (hw : w = 0 ∨ w = 3 ∨ unmatched (G.pat e) w = false) {d : D}
    (hd : ∀ u, G.sixPos e u ≠ d) : ¬ ((arcOf G.α d).isSome ∧ arcOf G.α d = arcOf G.α (G.sixPos e w)) := by
  rintro ⟨hs, heq⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  rw [hc] at heq
  rcases eq_or_eq_alpha_of_arcOf heq.symm hc with h1 | h1
  · exact hd w h1.symm
  · rcases hw with rfl | rfl | hw
    · exact hd 3 (by rw [h1]; rfl)
    · exact hd 0 (by rw [h1, sixPos_three, G.α2])
    · obtain ⟨x, hx⟩ := exists_of_unmatched_false _ _ hw
      have hwx : w ≠ x := fun h' => by subst h'; simp [alphaRel_self] at hx
      exact hd x (by rw [h1, (alpha_sixPos_iff h hwx).mpr hx])

/-- Kind analysis for an arc `a ≠ k` whose representative is a side of the quadrilateral. -/
lemma rep_side {a : Arc G.α} (hak : a ≠ kArc h) {u : Fin 6} (hu : G.sixPos e u = rep a) : isSide u = true := by
  have h0 : u ≠ 0 := by
    rintro rfl
    apply hak
    have := arcOf_rep a
    rw [← hu] at this
    exact Option.some_injective _ (this.symm.trans (arcOf_kArc h))
  have h3 : u ≠ 3 := by
    rintro rfl
    apply hak
    have := arcOf_rep a
    rw [← hu] at this
    exact Option.some_injective _ (this.symm.trans (arcOf_alpha_kArc h))
  revert h0 h3; fin_cases u <;> decide

lemma glued_of_mem {a : Arc G.α} {u w : Fin 6} (hu : G.sixPos e u = rep a) (hw : w = u ∨ w = 0 ∨ w = 3) :
    G.α (G.sixPos e w) ≠ G.sixPos e w := by
  rcases hw with rfl | rfl | rfl
  · rw [hu]; exact (rep_spec a).1
  · exact h.1
  · show G.α (G.α e) ≠ G.α e
    rw [G.α2]; exact fun h' => h.1 h'.symm

/-- `π` changes only on arcs carried by the quadrilateral, and only between arcs carried by it. -/
lemma chi'_out (a : Arc G.α) {d : D} (hd : ∀ u, G.sixPos e u ≠ d) : (G.flipCore h).chi a d = G.chi a d := by
  by_cases hrep : ∃ u, G.sixPos e u = rep a
  · obtain ⟨u, hu⟩ := hrep
    have hpi : G.piA a = arcOf G.α (G.sixPos e (piOld (G.pat e) u)) := by
      rw [piA, ← hu, piD_sixPos h]
    have hpi' : (G.flipCore h).piA a = arcOf G.α (G.sixPos e (piNew (G.pat e) u)) := by
      show (G.flipCore h).piD (rep a) = _
      rw [← hu, piD'_sixPos h]
    by_cases hak : a = kArc h
    · -- the flipped arc: `π` is the identity on it before and after
      have hu03 : u = 0 ∨ u = 3 := by
        have := arcOf_rep a
        rw [← hu] at this
        by_contra hne
        push_neg at hne
        have hk := arcOf_kArc h
        rw [← hak] at hk
        rcases eq_or_eq_alpha_of_arcOf hk this with h1 | h1
        · exact hne.1 (sixPos_injective h h1)
        · exact hne.2 (sixPos_injective h h1)
      have hside : piOld (G.pat e) u = piNew (G.pat e) u := by
        rcases hu03 with rfl | rfl <;> cases G.pat e <;> rfl
      unfold chi
      rw [hpi', hpi, hside]; rfl
    · have hs := side_kinds _ (pat_valid h) u (rep_side h hak hu)
      by_cases heq : piOld (G.pat e) u = piNew (G.pat e) u
      · unfold chi; rw [hpi, hpi', heq]; rfl
      · have hum := hs.2.2.1 heq
        have hw1 : piOld (G.pat e) u = 0 ∨ piOld (G.pat e) u = 3 ∨
            unmatched (G.pat e) (piOld (G.pat e) u) = false := by
          rcases hs.1 with h1 | h1 | h1
          · exact Or.inr (Or.inr (by rw [h1]; exact hum))
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        have hw2 : piNew (G.pat e) u = 0 ∨ piNew (G.pat e) u = 3 ∨
            unmatched (G.pat e) (piNew (G.pat e) u) = false := by
          rcases hs.2.1 with h1 | h1 | h1
          · exact Or.inr (Or.inr (by rw [h1]; exact hum))
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        unfold chi
        rw [hpi, hpi']
        exact (if_neg (not_carry_out h hw2 hd)).trans (if_neg (not_carry_out h hw1 hd)).symm
  · simp only [not_exists] at hrep
    have hpp : (G.flipCore h).piA a = G.piA a := piD'_out h hrep
    unfold chi
    rw [hpp]; rfl

lemma wt_out (a b : Arc G.α) {d : D} (hd : ∀ u, G.sixPos e u ≠ d) :
    wt (G.flipCore h) a b d = wt G a b d := by
  unfold wt
  have hsf : (G.flipCore h).SF d ↔ G.SF d := by
    unfold SF
    simp only [flipCore_σ, flipCore_α, flipσ_out hd, flipσ_out (σ_out hd)]
  simp only [flipCore_σ, flipσ_out hd, chi'_out h a hd, chi'_out h b hd, chi'_out h a (σ_out hd),
    chi'_out h b (σ_out hd)]
  by_cases hs : G.SF d
  · rw [if_pos (hsf.mpr hs), if_pos hs]
  · rw [if_neg (fun hh => hs (hsf.mp hh)), if_neg hs]

lemma piA_kArc : G.piA (kArc h) = arcOf G.α e := by
  rw [piA_eq G (arcOf_kArc h)]
  have := piD_sixPos h 0
  rw [piOld_zero] at this
  exact this

lemma piA'_kArc : (G.flipCore h).piA (kArc (G := G) h) = arcOf G.α e := by
  rw [piA_eq (G.flipCore h) (arcOf_kArc h)]
  have := piD'_sixPos h 0
  rw [piNew_zero] at this
  exact this

lemma prof_kArc : prof G (G.sixPos e) (kArc h) = K := by
  unfold prof
  rw [piA_kArc h]
  exact (trace_sixPos h 0 h.1).trans (traceOfPos_zero _)

lemma prof'_kArc : prof (G.flipCore h) (G.sixPos e) (kArc (G := G) h) = K := by
  unfold prof
  rw [piA'_kArc h]
  exact (trace_sixPos h 0 h.1).trans (traceOfPos_zero _)

lemma chi_kArc_out {d : D} (hd : ∀ u, G.sixPos e u ≠ d) : G.chi (kArc h) d = 0 := by
  unfold chi
  rw [piA_kArc h]
  exact if_neg (not_carry_out h (Or.inl rfl) hd)

/-- Every arc `a ≠ k` has an admissible kind. -/
lemma kind_mem {a : Arc G.α} (hak : a ≠ kArc h) :
    (prof G (G.sixPos e) a, prof (G.flipCore h) (G.sixPos e) a) ∈ kinds (G.pat e) := by
  by_cases hrep : ∃ u, G.sixPos e u = rep a
  · obtain ⟨u, hu⟩ := hrep
    have hs := side_kinds _ (pat_valid h) u (rep_side h hak hu)
    have hpi : G.piA a = arcOf G.α (G.sixPos e (piOld (G.pat e) u)) := by
      rw [piA, ← hu, piD_sixPos h]
    have hpi' : (G.flipCore h).piA a = arcOf G.α (G.sixPos e (piNew (G.pat e) u)) := by
      show (G.flipCore h).piD (rep a) = _
      rw [← hu, piD'_sixPos h]
    have e1 : prof G (G.sixPos e) a = traceOfPos (G.pat e) (piOld (G.pat e) u) := by
      unfold prof; rw [hpi]; exact trace_sixPos h _ (glued_of_mem h hu hs.1)
    have e2 : prof (G.flipCore h) (G.sixPos e) a = traceOfPos (G.pat e) (piNew (G.pat e) u) := by
      unfold prof; rw [hpi']; exact trace_sixPos h _ (glued_of_mem h hu hs.2.1)
    rw [e1, e2]; exact hs.2.2.2
  · simp only [not_exists] at hrep
    obtain ⟨d', hd', hpd⟩ := piD_out hrep
    have hpi : G.piA a = arcOf G.α d' := hpd
    have hpi' : (G.flipCore h).piA a = arcOf G.α d' := by
      show (G.flipCore h).piD (rep a) = _
      rw [piD'_out h hrep]; exact hpd
    have e2 : prof (G.flipCore h) (G.sixPos e) a = prof G (G.sixPos e) a := by
      unfold prof; rw [hpi, hpi']; rfl
    rw [e2]
    have hk := outer_kinds _ (pat_valid h)
    by_cases hnone : arcOf G.α d' = none
    · have : prof G (G.sixPos e) a = ∅ := by
        unfold prof; rw [hpi, hnone]
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hs, heq⟩
        rw [heq] at hs
        simp at hs
      rw [this]; exact hk.1
    · by_cases hv0 : ∃ v0, G.sixPos e v0 = G.α d'
      · obtain ⟨v0, hv0⟩ := hv0
        have : prof G (G.sixPos e) a = {v0} := by
          unfold prof; rw [hpi]
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨hs, heq⟩
            obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
            rw [hc] at heq
            rcases eq_or_eq_alpha_of_arcOf heq.symm hc with h1 | h1
            · exact absurd h1 (hd' v)
            · exact sixPos_injective h (h1.trans hv0.symm)
          · rintro rfl
            rw [hv0, arcOf_alpha G.α2]
            exact ⟨Option.ne_none_iff_isSome.mp hnone, rfl⟩
        rw [this]
        apply hk.2
        apply unmatched_of_forall
        intro x
        by_contra hx
        rw [Bool.not_eq_false] at hx
        have hvx : v0 ≠ x := fun h' => by subst h'; simp [alphaRel_self] at hx
        have h1 := (alpha_sixPos_iff h hvx).mpr hx
        rw [hv0, G.α2] at h1
        exact hd' x h1.symm
      · simp only [not_exists] at hv0
        have : prof G (G.sixPos e) a = ∅ := by
          unfold prof; rw [hpi]
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hs, heq⟩
          obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
          rw [hc] at heq
          rcases eq_or_eq_alpha_of_arcOf heq.symm hc with h1 | h1
          · exact hd' v h1
          · exact hv0 v h1
        rw [this]; exact hk.1

end decomp

/-! ### Flips are mutations -/

/-- **[FST, Prop 4.8]** If `T'` is obtained from `T` by the flip of the arc `k` (the labels of all other arcs,
and of the new diagonal, being unchanged), then `B(T') = μ_k(B(T))`.  Here `T` is the gluing `G`, `k` is the arc of
the dart `e` (`kArc h`), and `T'` is `G.flipCore h`; self-folded triangles are allowed. -/
theorem flipCore_Bmat (h : G.Flippable e) :
    (G.flipCore h).Bmat = Tang.gmutate (kArc (G := G) h) G.Bmat := by
  funext a b
  rw [Tang.gmutate_apply]
  set S := Finset.univ.filter (fun d => ∀ u, G.sixPos e u ≠ d) with hS
  have hout : ∀ x y : Arc G.α, ∑ d ∈ S, wt (G.flipCore h) x y d = ∑ d ∈ S, wt G x y d := by
    intro x y
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hS, Finset.mem_filter] at hd
    exact wt_out h x y hd.2
  have hB : ∀ x y : Arc G.α, G.Bmat x y =
      L oldSucc (oldSF (G.pat e)) (prof G (G.sixPos e) x) (prof G (G.sixPos e) y) + ∑ d ∈ S, wt G x y d := by
    intro x y
    rw [Bmat_eq_wt, sum_split h, local_old h]
  have hB' : ∀ x y : Arc G.α, (G.flipCore h).Bmat x y =
      L newSucc (newSF (G.pat e)) (prof (G.flipCore h) (G.sixPos e) x)
        (prof (G.flipCore h) (G.sixPos e) y) + ∑ d ∈ S, wt G x y d := by
    intro x y
    rw [Bmat_eq_wt, sum_split h, local_new h, hout]
  have hzero : ∀ y : Arc G.α, ∑ d ∈ S, wt G (kArc h) y d = 0 := by
    intro y
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hS, Finset.mem_filter] at hd
    unfold wt
    rw [chi_kArc_out h hd.2, chi_kArc_out h (σ_out hd.2)]
    split_ifs <;> ring
  have hzero' : ∀ x : Arc G.α, ∑ d ∈ S, wt G x (kArc h) d = 0 := by
    intro x
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [hS, Finset.mem_filter] at hd
    unfold wt
    rw [chi_kArc_out h hd.2, chi_kArc_out h (σ_out hd.2)]
    split_ifs <;> ring
  by_cases hak : a = kArc h
  · subst hak
    rw [if_pos (Or.inl rfl)]
    by_cases hbk : b = kArc h
    · subst hbk
      rw [(G.flipCore h).Bmat_skew.diag, G.Bmat_skew.diag, neg_zero]
    · have hI := local_identity _ (pat_valid h) _ (kind_mem h hbk) _ (kind_mem h hbk)
      rw [hB', hB, hzero, prof_kArc h, prof'_kArc h, hI.2.1]
      ring
  · by_cases hbk : b = kArc h
    · subst hbk
      rw [if_pos (Or.inr rfl)]
      have hI := local_identity _ (pat_valid h) _ (kind_mem h hak) _ (kind_mem h hak)
      rw [hB', hB, hzero', prof_kArc h, prof'_kArc h, hI.2.2]
      ring
    · rw [if_neg (by rintro (h1 | h1) <;> contradiction)]
      have hI := (local_identity _ (pat_valid h) _ (kind_mem h hak) _ (kind_mem h hbk)).1
      rw [hB' a b, hB a b, hB a (kArc h), hB (kArc h) b, hzero, hzero', prof_kArc h, add_zero, add_zero]
      unfold Tang.corr
      simp only at hI
      linarith

/-- [FST, Prop 4.8] for `flip`: `B(f_k T) = μ_k(B(T))` when the arc `k` of `e` is flippable. -/
theorem flip_Bmat (h : G.Flippable e) : (G.flip e).Bmat = Tang.gmutate (kArc (G := G) h) G.Bmat :=
  flipCore_Bmat h

end Gluing


end QuiverMutation.Surfaces
