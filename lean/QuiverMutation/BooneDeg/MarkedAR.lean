import QuiverMutation.BooneDeg.MarkedSem
import QuiverMutation.BooneDeg.PresIso

/-!
# BOONEDEG, part A6: the marked subgroup of `AffineReach`

For a rule list and a goal, with `S = {p | Connected rules p goal}`:
* `good_labSub`: `labSub S` is good for every rule (`hom_mem_labSub` and `connected_rule`);
* `marked_eq`: `marked rules goal = ⟨emb (labSub S), letters⟩`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach FreeGroup

variable {d : ℕ}

theorem isReduced_map {α β : Type} {f : α → β} (hf : Function.Injective f) {L : List (α × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (L.map fun x => (f x.1, x.2)) := by
  unfold FreeGroup.IsReduced at hL ⊢
  rw [List.isChain_map]
  exact hL.imp fun a b h e => h (hf e)

theorem toWord_map_inj {α β : Type} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (u : FreeGroup α) :
    (map f u).toWord = u.toWord.map fun x => (f x.1, x.2) := by
  conv_lhs => rw [← mk_toWord (x := u)]
  rw [map.mk, toWord_mk]
  exact (isReduced_map hf isReduced_toWord).reduce_eq

theorem hom_mem_labSub {r : ℕ} (f : Embedding r d) (S : Set (Vec d)) (g : Base r) :
    f.hom g ∈ labSub S ↔ g ∈ labSub (f.point ⁻¹' S) := by
  rw [mem_labSub_iff, mem_labSub_iff, mem_closure_iff_labels, mem_closure_iff_labels]
  have h1 : (f.hom g).right = 1 ↔ g.right = 1 := by
    have hinj : Function.Injective f.linear.toMultiplicative := f.inj
    change f.linear.toMultiplicative g.right = 1 ↔ _
    rw [← _root_.map_one f.linear.toMultiplicative, hinj.eq_iff]
  have h2 : (f.hom g).left = map f.point g.left := rfl
  rw [h1, h2, toWord_map_inj f.point_inj]
  constructor
  · rintro ⟨hr, hl⟩
    exact ⟨hr, fun pb hpb => hl _ (List.mem_map_of_mem hpb)⟩
  · rintro ⟨hr, hl⟩
    refine ⟨hr, fun pb hpb => ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hpb
    exact hl q hq

variable (rules : List (Rule d)) (goal : Vec d)

/-- The goal component. -/
def compS : Set (Vec d) := {p | Connected rules p goal}

theorem good_labSub : Good (rules.map Rule.datum) (labSub (compS rules goal)) := by
  intro D hD
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hD
  rintro ⟨_, g, rfl⟩
  rw [Rule.datum_apply, hom_mem_labSub, hom_mem_labSub]
  have hpre : r.src.point ⁻¹' compS rules goal = r.dst.point ⁻¹' compS rules goal := by
    ext v
    have he := connected_rule hr v
    exact ⟨he.symm.trans _ _ _, he.trans _ _ _⟩
  rw [hpre]

theorem letter_mem_marked (j : Fin rules.length) : (stepsTower rules).letter j ∈ marked rules goal :=
  Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by
    rw [stepsTower, tower_letters_length, List.length_map]; exact j.isLt)))

theorem label_mem_marked {p : Vec d} (hp : Connected rules p goal) :
    (stepsTower rules).emb (label p) ∈ marked rules goal := by
  have key : ∀ {a b}, Connected rules a b →
      ((stepsTower rules).emb (label a) ∈ marked rules goal ↔
        (stepsTower rules).emb (label b) ∈ marked rules goal) := by
    intro a b h
    induction h with
    | rel a b hab =>
      obtain ⟨r, hr, v, rfl, rfl⟩ := hab
      obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hr
      have hrel := stepsTowerRel rules j (label v)
      rw [Embedding.hom_label, Embedding.hom_label] at hrel
      have hl := letter_mem_marked rules goal j
      have he : (stepsTower rules).emb (label ((rules.get j).dst.point v)) =
          (stepsTower rules).letter j * (stepsTower rules).emb (label ((rules.get j).src.point v)) *
            ((stepsTower rules).letter j)⁻¹ := by rw [hrel, mul_inv_cancel_right]
      rw [he]
      constructor
      · intro h; exact mul_mem (mul_mem hl h) (inv_mem hl)
      · intro h
        have := mul_mem (mul_mem (inv_mem hl) h) hl
        simpa [mul_assoc] using this
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key hp).2 (Subgroup.subset_closure (Or.inl rfl))

theorem marked_eq : marked rules goal = (stepsTower rules).closure (labSub (compS rules goal)) := by
  apply le_antisymm
  · rw [marked, Subgroup.closure_le]
    rintro x (hx | hx)
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.subset_closure (Or.inl ⟨label goal,
        ⟨FreeGroup.of goal, Subgroup.subset_closure ⟨goal, Relation.EqvGen.refl _, rfl⟩, rfl⟩, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr hx)
  · rw [Tower.closure, Subgroup.closure_le]
    rintro x (⟨b, hb, rfl⟩ | hx)
    · obtain ⟨w, hw, rfl⟩ := hb
      have hle : (Subgroup.closure (FreeGroup.of '' compS rules goal)).map
          ((stepsTower rules).emb.comp SemidirectProduct.inl) ≤ marked rules goal := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        exact label_mem_marked rules goal hp
      exact hle ⟨w, hw, rfl⟩
    · exact Subgroup.subset_closure (Or.inr hx)

end BooneDeg
