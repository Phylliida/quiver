import QuiverMutation.WordProblem.HNN

/-!
# Towers of one-letter HNN extensions

Milestone N5 (second half) of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.8.

A group with several stable letters, all of whose associated subgroups live in a fixed base group `G`,
is built as an iterated one-letter HNN extension over a list of data `ds : List (HNNData G)`.
`tower G (d :: ds) = (tower G ds).ext d`, so the outermost stable letter belongs to `d = ds[0]`, and
letter `i` of the tower belongs to datum `ds[i]`.

Main results:
* `tower_letter_rel`: `letter i * emb h = emb (ds[i].φ h) * letter i` for `h ∈ ds[i].H`;
* `tower_good`: if `A ≤ G` is good for every datum, then `emb g ∈ ⟨emb A, letters⟩ ↔ g ∈ A`;
* `towerLift`, `towerLift_emb`, `towerLift_letter`: the universal property.
-/

namespace WordProblem

open HNNExtension

/-- Data of a one-letter HNN extension of `G`: an isomorphism `φ : H ≃* K` of subgroups. -/
structure HNNData (G : Type) [Group G] where
  H : Subgroup G
  K : Subgroup G
  φ : H ≃* K

/-- A group `P` with an embedding of `G` and a list of distinguished elements (stable letters). -/
structure Tower (G : Type) [Group G] where
  P : Type
  [grp : Group P]
  emb : G →* P
  inj : Function.Injective emb
  letters : List P

attribute [instance] Tower.grp

variable {G : Type} [Group G]

/-- Transport of HNN data along an injective hom `f : G →* Q`: `f H ≃* f K`, `f h ↦ f (φ h)`. -/
noncomputable def HNNData.transport (d : HNNData G) {Q : Type} [Group Q] (f : G →* Q)
    (hf : Function.Injective f) : d.H.map f ≃* d.K.map f :=
  (d.H.equivMapOfInjective f hf).symm.trans (d.φ.trans (d.K.equivMapOfInjective f hf))

theorem transport_apply (d : HNNData G) {Q : Type} [Group Q] (f : G →* Q)
    (hf : Function.Injective f) (h : d.H) (hh : f h ∈ d.H.map f) :
    (d.transport f hf ⟨f h, hh⟩ : Q) = f (d.φ h) := by
  have e : (⟨f h, hh⟩ : d.H.map f) = d.H.equivMapOfInjective f hf h := Subtype.ext rfl
  rw [e]
  simp [HNNData.transport]

/-- Version of `transport_apply` for an element given by its coercion. -/
theorem transport_apply' (d : HNNData G) {Q : Type} [Group Q] (f : G →* Q)
    (hf : Function.Injective f) (a : d.H.map f) (h : G) (hh : h ∈ d.H) (ha : (a : Q) = f h) :
    (d.transport f hf a : Q) = f (d.φ ⟨h, hh⟩) := by
  have e : a = ⟨f (⟨h, hh⟩ : d.H), Subgroup.mem_map_of_mem f hh⟩ := Subtype.ext ha
  rw [e, transport_apply]

/-- One more stable letter: the HNN extension of `E.P` along the transport of `d` by `E.emb`.
The new letter `t` goes in front of the list. -/
@[reducible] noncomputable def Tower.ext (E : Tower G) (d : HNNData G) : Tower G where
  P := HNNExtension E.P (d.H.map E.emb) (d.K.map E.emb) (d.transport E.emb E.inj)
  emb := HNNExtension.of.comp E.emb
  inj := (HNNExtension.of_injective _).comp E.inj
  letters := HNNExtension.t :: E.letters.map HNNExtension.of

/-- The iterated extension; structurally recursive so that `tower G (d :: ds)` unfolds
definitionally to `(tower G ds).ext d`. -/
noncomputable def tower (G : Type) [Group G] : List (HNNData G) → Tower G
  | [] => ⟨G, MonoidHom.id G, Function.injective_id, []⟩
  | d :: ds => (tower G ds).ext d

theorem tower_cons (d : HNNData G) (ds : List (HNNData G)) :
    tower G (d :: ds) = (tower G ds).ext d := rfl

theorem tower_letters_length (ds : List (HNNData G)) :
    (tower G ds).letters.length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [tower, Tower.ext, ih]

/-- Letter `i` of a tower (`1` if out of range). -/
def Tower.letter (E : Tower G) (i : ℕ) : E.P := E.letters.getD i 1

theorem Tower.letter_mem (E : Tower G) {i : ℕ} (hi : i < E.letters.length) :
    E.letter i ∈ E.letters := by
  rw [Tower.letter, List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem Tower.ext_emb (E : Tower G) (d : HNNData G) (g : G) :
    (E.ext d).emb g = (HNNExtension.of (E.emb g) : (E.ext d).P) := rfl

theorem Tower.ext_letter_zero (E : Tower G) (d : HNNData G) :
    (E.ext d).letter 0 = (HNNExtension.t : (E.ext d).P) := rfl

theorem Tower.ext_letter_succ (E : Tower G) (d : HNNData G) (i : ℕ) :
    (E.ext d).letter (i + 1) = (HNNExtension.of (E.letter i) : (E.ext d).P) := by
  simp only [Tower.letter, Tower.ext, List.getD_cons_succ]
  have e := List.getD_map (l := E.letters) (n := i) (d := 1)
    (HNNExtension.of : E.P →* (E.ext d).P)
  rw [map_one] at e
  exact e

/-- The defining relation of stable letter `i`: `letter i * emb h = emb (φᵢ h) * letter i`. -/
theorem tower_letter_rel (ds : List (HNNData G)) (i : ℕ) (hi : i < ds.length) (h : (ds[i]).H) :
    (tower G ds).letter i * (tower G ds).emb h =
      (tower G ds).emb ((ds[i]).φ h) * (tower G ds).letter i := by
  induction ds generalizing i with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      have key := t_mul_of (φ := d.transport (tower G ds).emb (tower G ds).inj)
        ⟨(tower G ds).emb h, Subgroup.mem_map_of_mem _ h.2⟩
      rw [transport_apply] at key
      exact key
    | succ j =>
      have hj : j < ds.length := by simpa using hi
      have e := ih j hj h
      rw [tower_cons, Tower.ext_letter_succ, Tower.ext_emb, Tower.ext_emb]
      exact (map_mul _ _ _).symm.trans ((congrArg _ e).trans (map_mul _ _ _))

/-- The subgroup generated by `emb A` and the letters. -/
def Tower.closure (E : Tower G) (A : Subgroup G) : Subgroup E.P :=
  Subgroup.closure (E.emb '' (A : Set G) ∪ {x | x ∈ E.letters})

theorem closure_ext (E : Tower G) (d : HNNData G) (A : Subgroup G) :
    (E.ext d).closure A =
      Subgroup.closure (HNNExtension.of '' (E.closure A : Set E.P) ∪
        {(HNNExtension.t : HNNExtension E.P (d.H.map E.emb) (d.K.map E.emb)
          (d.transport E.emb E.inj))}) := by
  apply le_antisymm
  · rw [Tower.closure, Subgroup.closure_le]
    rintro x (⟨g, hg, rfl⟩ | hx)
    · exact Subgroup.subset_closure
        (Or.inl ⟨E.emb g, Subgroup.subset_closure (Or.inl ⟨g, hg, rfl⟩), rfl⟩)
    · have hx' : x ∈ (HNNExtension.t :: E.letters.map HNNExtension.of) := hx
      rcases List.mem_cons.1 hx' with rfl | hx'
      · exact Subgroup.subset_closure (Or.inr rfl)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx'
        exact Subgroup.subset_closure (Or.inl ⟨y, Subgroup.subset_closure (Or.inr hy), rfl⟩)
  · rw [Subgroup.closure_le]
    rintro x (⟨y, hy, rfl⟩ | hx)
    · have hle : (E.closure A).map (HNNExtension.of : E.P →* (E.ext d).P) ≤ (E.ext d).closure A := by
        rw [Tower.closure, MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨z, hz, rfl⟩
        rcases hz with ⟨g, hg, rfl⟩ | hz
        · exact Subgroup.subset_closure (Or.inl ⟨g, hg, rfl⟩)
        · exact Subgroup.subset_closure
            (Or.inr (List.mem_cons_of_mem _ (List.mem_map_of_mem hz)))
      exact hle ⟨y, hy, rfl⟩
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      exact Subgroup.subset_closure (Or.inr List.mem_cons_self)

/-- **Goodness for the whole tower** (Simpson's `A′ ∩ G = A`). -/
theorem tower_good (ds : List (HNNData G)) (A : Subgroup G)
    (hds : ∀ d ∈ ds, ∀ h : d.H, (h : G) ∈ A ↔ (d.φ h : G) ∈ A) (g : G) :
    (tower G ds).emb g ∈ (tower G ds).closure A ↔ g ∈ A := by
  induction ds generalizing g with
  | nil =>
    show g ∈ Subgroup.closure (MonoidHom.id G '' (A : Set G) ∪ {x | x ∈ ([] : List G)}) ↔ g ∈ A
    simp
  | cons d ds ih =>
    have ih' := ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd'))
    have hB : ∀ a : ↥(d.H.map (tower G ds).emb),
        (a : (tower G ds).P) ∈ (tower G ds).closure A ↔
          (d.transport (tower G ds).emb (tower G ds).inj a : (tower G ds).P) ∈
            (tower G ds).closure A := by
      intro a
      obtain ⟨h, hh, ha⟩ := Subgroup.mem_map.1 a.2
      rw [transport_apply' d _ _ a h hh ha.symm, ← ha, ih', ih']
      exact hds d List.mem_cons_self ⟨h, hh⟩
    rw [tower_cons, Tower.ext_emb, closure_ext]
    exact (of_mem_closure_iff_of_good _ _ hB _).trans (ih' g)

/-- Auxiliary for `towerLift`: the lift together with its values on `emb` and on the letters. -/
noncomputable def towerLiftAux {Q : Type} [Group Q] :
    (ds : List (HNNData G)) → (f : G →* Q) → (ys : ℕ → Q) →
      (∀ i (hi : i < ds.length) (h : (ds[i]).H), ys i * f h = f ((ds[i]).φ h) * ys i) →
      {F : (tower G ds).P →* Q // (∀ g, F ((tower G ds).emb g) = f g) ∧
        ∀ i, i < ds.length → F ((tower G ds).letter i) = ys i}
  | [], f, _, _ => ⟨f, fun _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | d :: ds, f, ys, hys =>
    let F := towerLiftAux ds f (fun i => ys (i + 1))
      (fun i hi h => hys (i + 1) (by simpa using hi) h)
    -- the side condition of `HNNExtension.lift` reduces to `hys 0` on elements `emb h`
    have hc : ∀ a : ↥(d.H.map (tower G ds).emb),
        ys 0 * F.1 a = F.1 (d.transport (tower G ds).emb (tower G ds).inj a) * ys 0 := by
      intro a
      obtain ⟨h, hh, ha⟩ := Subgroup.mem_map.1 a.2
      rw [transport_apply' d _ _ a h hh ha.symm, ← ha, F.2.1, F.2.1]
      exact hys 0 (by simp) ⟨h, hh⟩
    ⟨HNNExtension.lift F.1 (ys 0) hc,
      fun g => (HNNExtension.lift_of F.1 (ys 0) hc ((tower G ds).emb g)).trans (F.2.1 g),
      fun i hi => by
        cases i with
        | zero => exact HNNExtension.lift_t F.1 (ys 0) hc
        | succ j =>
          have hl : (tower G (d :: ds)).letter (j + 1) =
              (HNNExtension.of ((tower G ds).letter j) : ((tower G ds).ext d).P) :=
            Tower.ext_letter_succ _ _ _
          rw [hl]
          exact (HNNExtension.lift_of F.1 (ys 0) hc _).trans (F.2.2 j (by simpa using hi))⟩

/-- **Universal property of a tower.** Given `f : G →* Q` and images `ys i` of the letters
satisfying the relations, the induced hom `(tower G ds).P →* Q`. -/
noncomputable def towerLift {Q : Type} [Group Q] (ds : List (HNNData G)) (f : G →* Q) (ys : ℕ → Q)
    (hys : ∀ i (hi : i < ds.length) (h : (ds[i]).H), ys i * f h = f ((ds[i]).φ h) * ys i) :
    (tower G ds).P →* Q :=
  (towerLiftAux ds f ys hys).1

theorem towerLift_emb {Q : Type} [Group Q] (ds : List (HNNData G)) (f : G →* Q) (ys : ℕ → Q)
    (hys : ∀ i (hi : i < ds.length) (h : (ds[i]).H), ys i * f h = f ((ds[i]).φ h) * ys i) (g : G) :
    towerLift ds f ys hys ((tower G ds).emb g) = f g :=
  (towerLiftAux ds f ys hys).2.1 g

theorem towerLift_letter {Q : Type} [Group Q] (ds : List (HNNData G)) (f : G →* Q) (ys : ℕ → Q)
    (hys : ∀ i (hi : i < ds.length) (h : (ds[i]).H), ys i * f h = f ((ds[i]).φ h) * ys i)
    (i : ℕ) (hi : i < ds.length) :
    towerLift ds f ys hys ((tower G ds).letter i) = ys i :=
  (towerLiftAux ds f ys hys).2.2 i hi

end WordProblem
