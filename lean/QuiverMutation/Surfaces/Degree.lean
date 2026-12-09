import QuiverMutation.Surfaces.SurfaceType

/-!
# Degrees of marked points and flips that lower them (SURF, milestone M5)

`vsize G v` is the number of corners at the marked point `v` (the degree of `v`, counting both ends of loops,
plus one for a marked point on the boundary).  `vsize_flip` computes the effect of a flip.

* `exists_flip_lower_bdry` (degree reduction at a boundary marked point whose boundary component has at least two
  marked points) and `exists_ear`: by flips one can make any such marked point the apex of an *ear* (a triangle
  with two boundary sides).
* `Connected.flip`: flips preserve connectedness.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

noncomputable instance (G : Gluing D) : DecidableEq G.Vtx := Classical.decEq _

/-- The number of corners at a marked point. -/
noncomputable def vsize (G : Gluing D) (v : G.Vtx) : ℕ := (Finset.univ.filter (fun d => (⟦d⟧ : G.Vtx) = v)).card

variable (G : Gluing D)

lemma vsize_eq_sum (v : G.Vtx) :
    (G.vsize v : ℤ) = ∑ d, if (⟦d⟧ : G.Vtx) = v then 1 else 0 := by
  unfold vsize
  rw [Finset.card_filter]
  push_cast
  rfl

lemma one_le_vsize (d : D) : 1 ≤ G.vsize ⟦d⟧ :=
  Finset.card_pos.mpr ⟨d, by simp⟩

/-- Effect of a flip on the number of corners at a marked point (represented by a dart `q` which is not a dart
of the flipped arc). -/
lemma vsize_flip {e : D} (h : G.Flippable e) (q : D) (hq1 : q ≠ e) (hq2 : q ≠ G.α e) :
    ((G.flip e).vsize ⟦q⟧ : ℤ) = G.vsize ⟦q⟧
      - (if (⟦e⟧ : G.Vtx) = ⟦q⟧ then 1 else 0) - (if (⟦G.α e⟧ : G.Vtx) = ⟦q⟧ then 1 else 0)
      + (if (⟦G.σ (G.σ (G.α e))⟧ : G.Vtx) = ⟦q⟧ then 1 else 0)
      + (if (⟦G.σ (G.σ e)⟧ : G.Vtx) = ⟦q⟧ then 1 else 0) := by
  rw [vsize_eq_sum, vsize_eq_sum]
  have hiff : ∀ d, ((⟦d⟧ : (G.flip e).Vtx) = ⟦q⟧) ↔ G.flipLabel e d = ⟦q⟧ := by
    intro d; rw [flip_vtx_eq_iff h, flipLabel_of_ne hq1 hq2]
  simp only [hiff]
  have hae : G.α e ≠ e := h.1
  have hmem1 : e ∈ (Finset.univ : Finset D) := Finset.mem_univ _
  have hmem2 : G.α e ∈ (Finset.univ : Finset D).erase e := Finset.mem_erase.mpr ⟨hae, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2,
    ← Finset.add_sum_erase _ (fun d => if (⟦d⟧ : G.Vtx) = ⟦q⟧ then (1:ℤ) else 0) hmem1,
    ← Finset.add_sum_erase _ (fun d => if (⟦d⟧ : G.Vtx) = ⟦q⟧ then (1:ℤ) else 0) hmem2]
  have hrest : ∑ x ∈ ((Finset.univ : Finset D).erase e).erase (G.α e),
      (if G.flipLabel e x = ⟦q⟧ then (1:ℤ) else 0) =
      ∑ x ∈ ((Finset.univ : Finset D).erase e).erase (G.α e), (if (⟦x⟧ : G.Vtx) = ⟦q⟧ then 1 else 0) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hx
    rw [flipLabel_of_ne hx.2.1 hx.1]
  rw [hrest]
  have h1 : G.flipLabel e e = ⟦G.σ (G.σ (G.α e))⟧ := by unfold flipLabel; rw [if_pos rfl]
  have h2 : G.flipLabel e (G.α e) = ⟦G.σ (G.σ e)⟧ := by unfold flipLabel; rw [if_neg hae, if_pos rfl]
  rw [h1, h2]
  ring

/-- If no rotation step ends or starts at `s`, its class is `{s}`. -/
lemma eq_of_vtx_of_isolated {s : D} (hs : ∀ x, ¬ G.RotStep x s) (hs' : ∀ y, ¬ G.RotStep s y) {d : D}
    (hd : (⟦d⟧ : G.Vtx) = ⟦s⟧) : d = s := by
  have key : ∀ a b, EqvGen G.RotStep a b → (a = s ↔ b = s) := by
    intro a b hab
    induction hab with
    | rel x y hxy =>
      constructor
      · rintro rfl; exact absurd hxy (hs' y)
      · rintro rfl; exact absurd hxy (hs x)
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key _ _ (Quotient.exact hd)).mpr rfl

/-- A boundary segment whose marked point has only one corner is preceded, in its triangle, by a boundary
segment: an ear. -/
lemma ear_of_vsize_one {s : D} (hs : G.α s = s) (h1 : G.vsize ⟦s⟧ = 1) :
    G.α (G.σ (G.σ s)) = G.σ (G.σ s) := by
  by_contra ha
  -- `x = α a` rotates onto `s`
  have hx : G.RotStep (G.α (G.σ (G.σ s))) s := by
    refine ⟨by rw [G.α2]; exact fun h' => ha h'.symm, ?_⟩
    rw [G.α2, G.σ3]
  have hmem : G.α (G.σ (G.σ s)) ∈ Finset.univ.filter (fun d => (⟦d⟧ : G.Vtx) = ⟦s⟧) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Quotient.sound (EqvGen.rel _ _ hx)
  have hmem2 : s ∈ Finset.univ.filter (fun d => (⟦d⟧ : G.Vtx) = ⟦s⟧) := by simp
  have hne : G.α (G.σ (G.σ s)) ≠ s := fun h' => by
    have := hx.1; rw [h'] at this; exact this hs
  have := Finset.one_lt_card.mpr ⟨_, hmem, _, hmem2, hne⟩
  unfold vsize at h1
  omega

/-! ### Degree reduction at a boundary marked point -/

/-- **Degree reduction at a boundary marked point**: if the outgoing boundary segment `s` at a marked point `Q`
lies on a boundary component with at least two marked points and `Q` has at least two corners, some flip lowers
the number of corners at `Q`. -/
theorem exists_flip_lower_bdry {s : D} (hs : G.α s = s) (hss : G.bsucc s ≠ s) (h2 : 2 ≤ G.vsize ⟦s⟧) :
    ∃ e, G.Flippable e ∧ (G.flip e).vsize ⟦s⟧ < G.vsize ⟦s⟧ := by
  set a := G.σ (G.σ s) with ha_def
  -- `a` is glued, since `Q` has a second corner
  have hag : G.α a ≠ a := by
    intro hab
    have hiso : ∀ x, ¬ G.RotStep x s := by
      rintro x ⟨hx, hxs⟩
      have h1 : G.α x = a := by rw [ha_def, hxs, G.σ3]
      have h2 : x = a := by
        calc x = G.α (G.α x) := (G.α2 x).symm
          _ = G.α a := by rw [h1]
          _ = a := hab
      exact hx (by rw [h2]; exact hab)
    have hiso' : ∀ y, ¬ G.RotStep s y := fun y hy => hy.1 hs
    have hsub : Finset.univ.filter (fun d => (⟦d⟧ : G.Vtx) = ⟦s⟧) ⊆ {s} := by
      intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      simp [G.eq_of_vtx_of_isolated hiso hiso' hd]
    have := Finset.card_le_card hsub
    unfold vsize at h2
    simp at this
    omega
  have hσa : G.σ a = s := by rw [ha_def, G.σ3]
  -- `⟦σ s⟧ ≠ ⟦s⟧` since the boundary component has two marked points
  have hσs : (⟦G.σ s⟧ : G.Vtx) ≠ ⟦s⟧ := by
    intro h'
    exact hss ((G.bsucc_eq_iff hs hs).mpr h'.symm)
  have hfa : G.Flippable a := by
    refine ⟨hag, ?_⟩
    rintro (h' | h')
    · rw [hσa] at h'
      have : a = s := by rw [← G.α2 a, h', hs]
      exact G.σσ_ne s this
    · rw [hσa] at h'
      apply hσs
      have hg : G.α (G.σ s) ≠ G.σ s := by
        rw [← h', G.α2]; exact fun h'' => hag h''.symm
      rw [vtx_step G hg, ← h', G.α2, hσa]
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hfa.six_ne
  have hsa : s ≠ a := fun h' => hag (by rw [← h']; exact hs)
  have hsaa : s ≠ G.α a := fun h' => by
    have h3 : a = s := by
      calc a = G.α (G.α a) := (G.α2 a).symm
        _ = G.α s := by rw [h']
        _ = s := hs
    exact hag (h'.symm.trans h3.symm)
  have hvaa : (⟦G.α a⟧ : G.Vtx) = ⟦s⟧ := by
    rw [vtx_step G (show G.α (G.α a) ≠ G.α a by rw [G.α2]; exact fun h' => hag h'.symm), G.α2, hσa]
  have hσσa : G.σ (G.σ a) = G.σ s := by rw [hσa]
  have hf1 := vsize_flip G hfa s hsa hsaa
  rw [if_pos hvaa, hσσa, if_neg hσs] at hf1
  by_cases hy : (⟦G.σ (G.σ (G.α a))⟧ : G.Vtx) = ⟦s⟧
  · by_cases hA : (⟦a⟧ : G.Vtx) = ⟦s⟧
    · refine ⟨a, hfa, ?_⟩
      rw [if_pos hy, if_pos hA] at hf1
      omega
    · -- flip the loop `y2` at `Q` instead
      have hx2 : (⟦G.σ (G.α a)⟧ : G.Vtx) = ⟦a⟧ := (vtx_step G hag).symm
      have hσy : G.σ (G.σ (G.σ (G.α a))) = G.α a := G.σ3 _
      have hσσy : G.σ (G.σ (G.σ (G.σ (G.α a)))) = G.σ (G.α a) := by rw [G.σ3]
      have hyg : G.α (G.σ (G.σ (G.α a))) ≠ G.σ (G.σ (G.α a)) := by
        intro h'
        exact h15 (G.eq_of_bdry_of_vtx (by rw [hσa]; exact hs) h' (by rw [hσa]; exact hy.symm))
      have hfy : G.Flippable (G.σ (G.σ (G.α a))) := by
        refine ⟨hyg, ?_⟩
        rintro (h' | h')
        · rw [hσy] at h'
          exact h05 (G.α_injective h').symm
        · rw [hσσy] at h'
          apply hA
          have h'' : G.α (G.σ (G.α a)) = G.σ (G.σ (G.α a)) := G.α_eq_comm.mp h'
          have hg : G.α (G.σ (G.α a)) ≠ G.σ (G.α a) := by
            rw [h'']; exact fun h3 => h45 h3.symm
          rw [← hx2, vtx_step G hg, h'', hσy, hvaa]
      have hsy : s ≠ G.σ (G.σ (G.α a)) := fun h' => h15 (by rw [hσa]; exact h')
      have hsyy : s ≠ G.α (G.σ (G.σ (G.α a))) := fun h' =>
        hyg (by have h3 := hs; rw [h', G.α2] at h3; exact h3.symm)
      have hvy : (⟦G.α (G.σ (G.σ (G.α a)))⟧ : G.Vtx) = ⟦s⟧ := by
        rw [vtx_step G (show G.α (G.α (G.σ (G.σ (G.α a)))) ≠ G.α (G.σ (G.σ (G.α a))) by
          rw [G.α2]; exact fun h' => hyg h'.symm), G.α2, hσy, hvaa]
      have hf2 := vsize_flip G hfy s hsy hsyy
      rw [if_pos hy, if_pos hvy, hσσy, hx2, if_neg hA] at hf2
      refine ⟨_, hfy, ?_⟩
      split_ifs at hf2 <;> omega
  · refine ⟨a, hfa, ?_⟩
    rw [if_neg hy] at hf1
    split_ifs at hf1 <;> omega

/-- Flip sequences preserve boundary segments' successors. -/
lemma bsucc_flipSeq (es : List D) {b : D} (hb : G.α b = b) : (G.flipSeq es).bsucc b = G.bsucc b := by
  induction es using List.reverseRecOn with
  | nil => rw [flipSeq_nil]
  | append_singleton es e ih =>
    rw [flipSeq_append, bsucc_flip (G.flipSeq es) e (show (G.flipSeq es).α b = b from hb), ih]

/-- **Ears exist after flips**: if the boundary component of the boundary segment `s` has at least two marked
points, some flip sequence makes the start of `s` the apex of an ear. -/
theorem exists_ear {s : D} (hs : G.α s = s) (hss : G.bsucc s ≠ s) :
    ∃ es : List D, (G.flipSeq es).vsize ⟦s⟧ = 1 := by
  suffices key : ∀ n, ∀ H : Gluing D, H.α = G.α → H.bsucc s ≠ s → H.vsize ⟦s⟧ ≤ n →
      ∃ es : List D, (H.flipSeq es).vsize ⟦s⟧ = 1 by
    obtain ⟨es, hes⟩ := key _ G rfl hss le_rfl
    exact ⟨es, hes⟩
  intro n
  induction n with
  | zero => intro H _ _ h0; have := H.one_le_vsize s; omega
  | succ n ih =>
    intro H hHα hHs hle
    by_cases h1 : H.vsize ⟦s⟧ = 1
    · exact ⟨[], by rw [flipSeq_nil]; exact h1⟩
    · have hs' : H.α s = s := by rw [hHα]; exact hs
      obtain ⟨e, -, he⟩ := H.exists_flip_lower_bdry hs' hHs (by have := H.one_le_vsize s; omega)
      obtain ⟨es, hes⟩ := ih (H.flip e) (by rw [flip_α, hHα]) (by rw [bsucc_flip _ e hs']; exact hHs)
        (by omega)
      exact ⟨e :: es, hes⟩

end Gluing

end QuiverMutation.Surfaces
