import QuiverMutation.Surfaces.Degree

/-!
# Removing an ear (SURF, milestone M5, engine E2)

Helpers: flips preserve connectedness, concatenation of flip sequences, injectivity of `bsucc`.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

/-! ### Flip sequences -/

lemma flipSeq_append_list (G : Gluing D) (l1 l2 : List D) :
    G.flipSeq (l1 ++ l2) = (G.flipSeq l1).flipSeq l2 := by
  induction l2 using List.reverseRecOn with
  | nil => rw [List.append_nil, flipSeq_nil]
  | append_singleton l2 e ih =>
    rw [← List.append_assoc, flipSeq_append, ih, flipSeq_append]

lemma flipSeq_cons (G : Gluing D) (e : D) (l : List D) : G.flipSeq (e :: l) = (G.flip e).flipSeq l := rfl

/-! ### Connectedness -/

/-- One step of the connectivity relation. -/
def CStep (G : Gluing D) (x y : D) : Prop := y = G.σ x ∨ y = G.α x

lemma Connected.of_step {G H : Gluing D} (hG : G.Connected)
    (hstep : ∀ x y, G.CStep x y → ReflTransGen H.CStep x y) : H.Connected := by
  intro d d'
  have := hG d d'
  induction this with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)

lemma reach_six_flip {G : Gluing D} {e : D} (h : G.Flippable e) (u v : Fin 6) :
    ReflTransGen (G.flip e).CStep (G.sixPos e u) (G.sixPos e v) := by
  have hσ : (G.flip e).σ = G.flipσ e := flipCore_σ h
  have st : ∀ a, ReflTransGen (G.flip e).CStep (G.sixPos e a) (G.sixPos e (newSucc a)) := fun a =>
    ReflTransGen.single (Or.inl (by rw [hσ, flipσ_sixPos h]))
  have a03 : ReflTransGen (G.flip e).CStep (G.sixPos e 0) (G.sixPos e 3) :=
    ReflTransGen.single (Or.inr rfl)
  have a30 : ReflTransGen (G.flip e).CStep (G.sixPos e 3) (G.sixPos e 0) :=
    ReflTransGen.single (Or.inr (G.α2 e).symm)
  have hub : ∀ u, ReflTransGen (G.flip e).CStep (G.sixPos e 0) (G.sixPos e u) := by
    intro u
    fin_cases u
    · exact ReflTransGen.refl
    · exact (a03.trans (st 3)).trans (st 5)
    · exact st 0
    · exact a03
    · exact (st 0).trans (st 2)
    · exact a03.trans (st 3)
  have tohub : ∀ u, ReflTransGen (G.flip e).CStep (G.sixPos e u) (G.sixPos e 0) := by
    intro u
    fin_cases u
    · exact ReflTransGen.refl
    · exact (st 1).trans a30
    · exact (st 2).trans (st 4)
    · exact a30
    · exact st 4
    · exact ((st 5).trans (st 1)).trans a30
  exact (tohub u).trans (hub v)

lemma Connected.flip {G : Gluing D} (hG : G.Connected) (e : D) : (G.flip e).Connected := by
  by_cases h : G.Flippable e
  · refine hG.of_step fun x y hxy => ?_
    rcases hxy with rfl | rfl
    · by_cases hx : ∃ u, G.sixPos e u = x
      · obtain ⟨u, rfl⟩ := hx
        rw [σ_sixPos]
        exact reach_six_flip h u _
      · simp only [not_exists] at hx
        have hσ : (G.flip e).σ = G.flipσ e := flipCore_σ h
        exact ReflTransGen.single (Or.inl (by rw [hσ, flipσ_out hx]))
    · exact ReflTransGen.single (Or.inr rfl)
  · rw [flip_of_not h]; exact hG

lemma Connected.flipSeq {G : Gluing D} (hG : G.Connected) (es : List D) : (G.flipSeq es).Connected := by
  induction es using List.reverseRecOn with
  | nil => rw [flipSeq_nil]; exact hG
  | append_singleton es e ih => rw [flipSeq_append]; exact ih.flip e

/-! ### Injectivity of the boundary successor -/

section bsuccInj

variable (G : Gluing D)

/-- Rotation backwards around the start vertex, stopping after an incoming boundary segment. -/
def rotB (d : D) : D := if G.α (G.σ (G.σ d)) = G.σ (G.σ d) then d else G.α (G.σ (G.σ d))

/-- Ends of the backward rotation chain from `d`. -/
def BdB (d : D) : Set D := {x | G.α (G.σ (G.σ x)) = G.σ (G.σ x) ∧ ∃ k, (G.rotB)^[k] d = x}

lemma BdB_step {d d' : D} (h : G.RotStep d d') : G.BdB d = G.BdB d' := by
  obtain ⟨hd, rfl⟩ := h
  have hσσ : G.σ (G.σ (G.σ (G.α d))) = G.α d := G.σ3 _
  have hgl : G.α (G.σ (G.σ (G.σ (G.α d)))) ≠ G.σ (G.σ (G.σ (G.α d))) := by
    rw [hσσ, G.α2]; exact fun h' => hd h'.symm
  have hr : G.rotB (G.σ (G.α d)) = d := by
    unfold rotB; rw [if_neg hgl, hσσ, G.α2]
  ext b
  simp only [BdB, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hb, k, hk⟩
    exact ⟨hb, k + 1, by rw [Function.iterate_succ_apply, hr]; exact hk⟩
  · rintro ⟨hb, k, hk⟩
    refine ⟨hb, ?_⟩
    cases k with
    | zero => simp only [Function.iterate_zero, id_eq] at hk; subst hk; exact absurd hb hgl
    | succ k => exact ⟨k, by rw [Function.iterate_succ_apply, hr] at hk; exact hk⟩

lemma BdB_eqv {d d' : D} (h : EqvGen G.RotStep d d') : G.BdB d = G.BdB d' := by
  induction h with
  | rel x y hxy => exact G.BdB_step hxy
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

lemma BdB_σ_bdry {b : D} (hb : G.α b = b) : G.BdB (G.σ b) = {G.σ b} := by
  have hσσ : G.σ (G.σ (G.σ b)) = b := G.σ3 b
  have hfix : G.rotB (G.σ b) = G.σ b := by unfold rotB; rw [if_pos (by rw [hσσ, hb])]
  have hit : ∀ k, (G.rotB)^[k] (G.σ b) = G.σ b := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hfix]
  ext x
  simp only [BdB, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, k, hk⟩; rw [← hk, hit]
  · rintro rfl; exact ⟨by rw [hσσ, hb], 0, rfl⟩

/-- Two boundary segments ending at the same marked point coincide; hence `bsucc` is injective. -/
lemma bsucc_injective {b1 b2 : D} (h1 : G.α b1 = b1) (h2 : G.α b2 = b2) (h : G.bsucc b1 = G.bsucc b2) :
    b1 = b2 := by
  have e1 := (G.bsucc_spec h1).2
  have e2 := (G.bsucc_spec h2).2
  rw [h] at e1
  have := G.BdB_eqv (Quotient.exact (e1.symm.trans e2))
  rw [G.BdB_σ_bdry h1, G.BdB_σ_bdry h2] at this
  exact G.σ_injective (Set.singleton_injective this)

end bsuccInj

/-! ### The ear removal -/

section earRemoval

variable {G : Gluing D} {s : D} {T : Finset D}

/-- The darts of the ear triangle. -/
def earT (G : Gluing D) (s : D) : Finset D := {s, G.σ s, G.σ (G.σ s)}

lemma mem_earT {d : D} : d ∈ earT G s ↔ d = s ∨ d = G.σ s ∨ d = G.σ (G.σ s) := by
  simp [earT]

/-- An ear at the start of the boundary segment `s`, with triangle `T`: the side `σ² s` preceding `s` in its
triangle is also a boundary segment, and the third side `u = σ s` is an arc. -/
structure IsEar (G : Gluing D) (s : D) (T : Finset D) : Prop where
  hs : G.α s = s
  ha : G.α (G.σ (G.σ s)) = G.σ (G.σ s)
  hu : G.α (G.σ s) ≠ G.σ s
  hT : ∀ d, d ∈ T ↔ d = s ∨ d = G.σ s ∨ d = G.σ (G.σ s)

namespace IsEar

variable (hE : IsEar G s T)
include hE

lemma σ_not_mem {d : D} (hd : d ∉ T) : G.σ d ∉ T := by
  rw [hE.hT] at hd ⊢
  rintro (h | h | h)
  · apply hd; right; right; rw [← h, G.σ3]
  · exact hd (Or.inl (G.σ_injective h))
  · exact hd (Or.inr (Or.inl (G.σ_injective h)))

lemma alpha_mem_earT {d : D} (hd : d ∉ T) (h : G.α d ∈ T) : d = G.α (G.σ s) := by
  rw [hE.hT] at h hd
  rcases h with h | h | h
  · exact absurd (Or.inl (by rw [← G.α2 d, h, hE.hs])) hd
  · rw [← h, G.α2]
  · exact absurd (Or.inr (Or.inr (by rw [← G.α2 d, h, hE.ha]))) hd

lemma au_not_mem : G.α (G.σ s) ∉ T := by
  rw [hE.hT]
  rintro (h | h | h)
  · have : G.σ s = s := by
      calc G.σ s = G.α (G.α (G.σ s)) := (G.α2 _).symm
        _ = G.α s := by rw [h]
        _ = s := hE.hs
    exact G.σne s this
  · exact hE.hu h
  · have : G.σ s = G.σ (G.σ s) := by
      calc G.σ s = G.α (G.α (G.σ s)) := (G.α2 _).symm
        _ = G.α (G.σ (G.σ s)) := by rw [h]
        _ = G.σ (G.σ s) := hE.ha
    exact G.σ_ne_σσ s this

lemma s_isolated_in : ∀ x, ¬ G.RotStep x s := by
  rintro x ⟨hx, hxs⟩
  have h1 : G.α x = G.σ (G.σ s) := by rw [hxs, G.σ3]
  have h2 : x = G.σ (G.σ s) := by rw [← G.α2 x, h1, hE.ha]
  exact hx (by rw [h2]; exact hE.ha)

lemma vtx_eq_s {d : D} (hd : (⟦d⟧ : G.Vtx) = ⟦s⟧) : d = s :=
  G.eq_of_vtx_of_isolated hE.s_isolated_in (fun _ hy => hy.1 hE.hs) hd

end IsEar

/-- The gluing obtained by removing the ear (the arc `u` becomes a boundary segment). -/
def earRemove (hE : IsEar G s T) : Gluing {d : D // d ∉ T} where
  σ := fun d => ⟨G.σ d.1, hE.σ_not_mem d.2⟩
  α := fun d => if h : G.α d.1 ∈ T then d else ⟨G.α d.1, h⟩
  σ3 := fun d => Subtype.ext (G.σ3 d.1)
  σne := fun d h => G.σne d.1 (congrArg Subtype.val h)
  α2 := by
    intro d
    by_cases h : G.α d.1 ∈ T
    · simp only [dif_pos h]
    · simp only [dif_neg h]
      rw [dif_neg (by rw [G.α2]; exact d.2)]
      exact Subtype.ext (G.α2 d.1)

namespace IsEar

variable (hE : IsEar G s T)
include hE

@[simp] lemma earRemove_σ (d : {d : D // d ∉ T}) : ((earRemove hE).σ d).1 = G.σ d.1 := rfl

lemma earRemove_α_of_not {d : {d : D // d ∉ T}} (h : G.α d.1 ∉ T) :
    ((earRemove hE).α d).1 = G.α d.1 := by
  show (if h : G.α d.1 ∈ T then d else ⟨G.α d.1, h⟩).1 = _
  rw [dif_neg h]

lemma earRemove_α_of_mem {d : {d : D // d ∉ T}} (h : G.α d.1 ∈ T) :
    (earRemove hE).α d = d := by
  show (if h : G.α d.1 ∈ T then d else ⟨G.α d.1, h⟩) = _
  rw [dif_pos h]

/-- `earRemove` steps are steps of `G`. -/
lemma rotStep_of_remove {x y : {d : D // d ∉ T}} (h : (earRemove hE).RotStep x y) :
    G.RotStep x.1 y.1 := by
  obtain ⟨hx, rfl⟩ := h
  by_cases hm : G.α x.1 ∈ T
  · exact absurd (hE.earRemove_α_of_mem hm) hx
  · refine ⟨fun h' => hx (Subtype.ext (by rw [hE.earRemove_α_of_not hm]; exact h')), ?_⟩
    show G.σ ((earRemove hE).α x).1 = _
    rw [hE.earRemove_α_of_not hm]

/-- The retraction of darts onto the complement of the ear. -/
def retr (d : D) : {d : D // d ∉ T} :=
  if h : d ∉ T then ⟨d, h⟩
  else if d = G.σ s then ⟨G.σ (G.α (G.σ s)), hE.σ_not_mem hE.au_not_mem⟩
  else ⟨G.α (G.σ s), hE.au_not_mem⟩

lemma retr_of_not {d : D} (h : d ∉ T) : hE.retr d = ⟨d, h⟩ := by
  unfold retr; rw [dif_pos h]

lemma eqv_retr {x y : D} (h : G.RotStep x y) : EqvGen (earRemove hE).RotStep (hE.retr x) (hE.retr y) := by
  obtain ⟨hx, rfl⟩ := h
  by_cases hxT : x ∈ T
  · -- `x` is the glued side `u` of the ear
    have hxu : x = G.σ s := by
      rcases (hE.hT _).mp hxT with h | h | h
      · exact absurd (by rw [h]; exact hE.hs : G.α x = x) hx
      · exact h
      · exact absurd (by rw [h]; exact hE.ha : G.α x = x) hx
    subst hxu
    have hyT : G.σ (G.α (G.σ s)) ∉ T := hE.σ_not_mem hE.au_not_mem
    unfold retr
    rw [dif_neg (not_not.mpr hxT), if_pos rfl, dif_pos hyT]
    exact EqvGen.refl _
  · by_cases hαT : G.α x ∈ T
    · have hxa := hE.alpha_mem_earT hxT hαT
      subst hxa
      have hy : G.σ (G.α (G.α (G.σ s))) = G.σ (G.σ s) := by rw [G.α2]
      rw [hy]
      have hyT : G.σ (G.σ s) ∈ T := (hE.hT _).mpr (Or.inr (Or.inr rfl))
      unfold retr
      rw [dif_pos hxT, dif_neg (not_not.mpr hyT), if_neg (fun h' => G.σ_ne_σσ s h'.symm)]
      exact EqvGen.refl _
    · have hyT : G.σ (G.α x) ∉ T := hE.σ_not_mem hαT
      rw [hE.retr_of_not hxT, hE.retr_of_not hyT]
      refine EqvGen.rel _ _ ⟨fun h' => ?_, ?_⟩
      · apply hx
        have := congrArg Subtype.val h'
        rw [hE.earRemove_α_of_not hαT] at this
        exact this
      · apply Subtype.ext
        show G.σ (G.α x) = G.σ ((earRemove hE).α ⟨x, hxT⟩).1
        rw [hE.earRemove_α_of_not hαT]

/-- Marked points of the ear removal are those of `G` other than the apex of the ear. -/
lemma vtx_remove_iff (x y : {d : D // d ∉ T}) :
    (⟦x⟧ : (earRemove hE).Vtx) = ⟦y⟧ ↔ (⟦x.1⟧ : G.Vtx) = ⟦y.1⟧ := by
  rw [Quotient.eq, Quotient.eq]
  constructor
  · intro h
    show EqvGen _ _ _
    change EqvGen _ x y at h
    induction h with
    | rel a b hab => exact EqvGen.rel _ _ (hE.rotStep_of_remove hab)
    | refl a => exact EqvGen.refl _
    | symm a b _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro h
    change EqvGen _ x.1 y.1 at h
    have key : ∀ a b, EqvGen G.RotStep a b → EqvGen (earRemove hE).RotStep (hE.retr a) (hE.retr b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact hE.eqv_retr hab
      | refl a => exact EqvGen.refl _
      | symm a b _ ih => exact EqvGen.symm _ _ ih
      | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    have := key _ _ h
    rw [hE.retr_of_not x.2, hE.retr_of_not y.2] at this
    exact this

end IsEar

end earRemoval

namespace IsEar

variable {G : Gluing D} {s : D} {T : Finset D} (hE : IsEar G s T)
include hE

lemma s_mem : s ∈ T := (hE.hT s).mpr (Or.inl rfl)
lemma u_mem : G.σ s ∈ T := (hE.hT _).mpr (Or.inr (Or.inl rfl))
lemma a_mem : G.σ (G.σ s) ∈ T := (hE.hT _).mpr (Or.inr (Or.inr rfl))

lemma vtx_a : (⟦G.σ (G.σ s)⟧ : G.Vtx) = ⟦G.α (G.σ s)⟧ := by
  rw [vtx_step G (show G.α (G.α (G.σ s)) ≠ G.α (G.σ s) by rw [G.α2]; exact fun h => hE.hu h.symm), G.α2]

lemma vtx_u : (⟦G.σ s⟧ : G.Vtx) = ⟦G.σ (G.α (G.σ s))⟧ := vtx_step G hE.hu

/-- Removing the ear removes exactly one marked point (its apex). -/
lemma numV_remove : (earRemove hE).numV + 1 = G.numV := by
  classical
  let f : (earRemove hE).Vtx → G.Vtx :=
    Quotient.lift (fun x => (⟦x.1⟧ : G.Vtx)) (fun a b hab => (hE.vtx_remove_iff a b).mp (Quotient.sound hab))
  have hf : ∀ x : {d : D // d ∉ T}, f ⟦x⟧ = ⟦x.1⟧ := fun _ => rfl
  have hinj : Function.Injective f := by
    intro p q hpq
    induction p using Quotient.inductionOn
    induction q using Quotient.inductionOn
    exact (hE.vtx_remove_iff _ _).mpr hpq
  have hne : ∀ p, f p ≠ ⟦s⟧ := by
    intro p
    induction p using Quotient.inductionOn with
    | h x =>
      intro hx
      exact x.2 (by rw [hE.vtx_eq_s hx]; exact hE.s_mem)
  have hsurj : ∀ v : G.Vtx, v ≠ ⟦s⟧ → ∃ p, f p = v := by
    intro v hv
    induction v using Quotient.inductionOn with
    | h d =>
      by_cases hd : d ∈ T
      · rcases (hE.hT d).mp hd with rfl | rfl | rfl
        · exact absurd rfl hv
        · exact ⟨⟦⟨_, hE.σ_not_mem hE.au_not_mem⟩⟧, by rw [hf, hE.vtx_u]⟩
        · exact ⟨⟦⟨_, hE.au_not_mem⟩⟧, by rw [hf, hE.vtx_a]⟩
      · exact ⟨⟦⟨d, hd⟩⟧, rfl⟩
  let g : (earRemove hE).Vtx → {v : G.Vtx // v ≠ ⟦s⟧} := fun p => ⟨f p, hne p⟩
  have hg : Function.Bijective g := by
    refine ⟨fun p q h => hinj (congrArg Subtype.val h), fun v => ?_⟩
    obtain ⟨p, hp⟩ := hsurj v.1 v.2
    exact ⟨p, Subtype.ext hp⟩
  unfold numV
  rw [Fintype.card_of_bijective hg, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe _)

/-- The ear removal of a connected gluing is connected. -/
lemma connected_remove (hG : G.Connected) : (earRemove hE).Connected := by
  let r : D → {d : D // d ∉ T} := fun d => if h : d ∈ T then ⟨_, hE.au_not_mem⟩ else ⟨d, h⟩
  have hr : ∀ (d : D) (h : d ∉ T), r d = ⟨d, h⟩ := fun d h => dif_neg h
  have hstep : ∀ x y, G.CStep x y → ReflTransGen (earRemove hE).CStep (r x) (r y) := by
    intro x y hxy
    by_cases hx : x ∈ T
    · rcases hxy with rfl | rfl
      · have : G.σ x ∈ T := by
          by_contra h'
          exact h' (by
            rcases (hE.hT x).mp hx with rfl | rfl | rfl
            · exact hE.u_mem
            · exact hE.a_mem
            · rw [G.σ3]; exact hE.s_mem)
        simp only [r, dif_pos hx, dif_pos this]; exact ReflTransGen.refl
      · by_cases hαx : G.α x ∈ T
        · simp only [r, dif_pos hx, dif_pos hαx]; exact ReflTransGen.refl
        · have hxu : x = G.σ s := by
            rcases (hE.hT x).mp hx with rfl | rfl | rfl
            · exact absurd (by rw [hE.hs]; exact hE.s_mem) hαx
            · rfl
            · exact absurd (by rw [hE.ha]; exact hE.a_mem) hαx
          subst hxu
          simp only [r, dif_pos hx, dif_neg hαx]; exact ReflTransGen.refl
    · rcases hxy with rfl | rfl
      · rw [hr x hx, hr _ (hE.σ_not_mem hx)]
        exact ReflTransGen.single (Or.inl rfl)
      · by_cases hαx : G.α x ∈ T
        · have hxa := hE.alpha_mem_earT hx hαx
          simp only [r, dif_neg hx, dif_pos hαx]
          subst hxa; exact ReflTransGen.refl
        · rw [hr x hx, hr _ hαx]
          exact ReflTransGen.single (Or.inr (Subtype.ext (hE.earRemove_α_of_not (d := ⟨x, hx⟩) hαx).symm))
  intro d d'
  have := hG d.1 d'.1
  have key : ∀ a b, ReflTransGen G.CStep a b → ReflTransGen (earRemove hE).CStep (r a) (r b) := by
    intro a b hab
    induction hab with
    | refl => exact ReflTransGen.refl
    | tail _ hbc ih => exact ih.trans (hstep _ _ hbc)
  have := key _ _ this
  rwa [hr _ d.2, hr _ d'.2] at this

/-- The boundary successor of the ear removal. -/
lemma bsucc_remove_iff {b b' : {d : D // d ∉ T}} (hb : (earRemove hE).α b = b)
    (hb' : (earRemove hE).α b' = b') :
    (earRemove hE).bsucc b = b' ↔ (⟦b'.1⟧ : G.Vtx) = ⟦G.σ b.1⟧ := by
  rw [(earRemove hE).bsucc_eq_iff hb hb', hE.vtx_remove_iff]
  rfl

end IsEar

/-! ### Flips commute with the ear removal -/

lemma Gluing.ext' {D' : Type*} {G H : Gluing D'} (hσ : G.σ = H.σ) (hα : G.α = H.α) : G = H := by
  cases G; cases H; simp only at hσ hα; subst hσ; subst hα; rfl

namespace IsEar

variable {G : Gluing D} {s : D} {T : Finset D} (hE : IsEar G s T)
include hE

lemma flippable_of_remove {e : {d : D // d ∉ T}} (he : (earRemove hE).Flippable e) :
    G.Flippable e.1 ∧ G.α e.1 ∉ T := by
  obtain ⟨h1, h2⟩ := he
  have hαT : G.α e.1 ∉ T := fun h => h1 (hE.earRemove_α_of_mem h)
  have hα : ((earRemove hE).α e).1 = G.α e.1 := hE.earRemove_α_of_not hαT
  refine ⟨⟨fun h => h1 (Subtype.ext (by rw [hα]; exact h)), fun h => h2 ?_⟩, hαT⟩
  rcases h with h | h
  · left; apply Subtype.ext; rw [hα]; exact h
  · right; apply Subtype.ext; rw [hα]; exact h

lemma flip_isEar {e : {d : D // d ∉ T}} (he : (earRemove hE).Flippable e) : IsEar (G.flip e.1) s T := by
  obtain ⟨hf, hαT⟩ := hE.flippable_of_remove he
  have hσ : (G.flip e.1).σ = G.flipσ e.1 := flipCore_σ hf
  -- the six darts of the flip avoid `T`
  have hout : ∀ x ∈ T, ∀ u, G.sixPos e.1 u ≠ x := by
    intro x hx u hu
    subst hu
    have h0 : e.1 ∉ T := e.2
    have h3 : G.α e.1 ∉ T := hαT
    fin_cases u
    · exact h0 hx
    · exact hE.σ_not_mem h0 hx
    · exact hE.σ_not_mem (hE.σ_not_mem h0) hx
    · exact h3 hx
    · exact hE.σ_not_mem h3 hx
    · exact hE.σ_not_mem (hE.σ_not_mem h3) hx
  have hs1 : (G.flip e.1).σ s = G.σ s := by rw [hσ, flipσ_out (hout _ hE.s_mem)]
  have hs2 : (G.flip e.1).σ (G.σ s) = G.σ (G.σ s) := by rw [hσ, flipσ_out (hout _ hE.u_mem)]
  refine ⟨hE.hs, ?_, ?_, ?_⟩
  · rw [hs1, hs2]; exact hE.ha
  · rw [hs1]; exact hE.hu
  · intro d; rw [hs1, hs2]; exact hE.hT d

lemma flip_remove {e : {d : D // d ∉ T}} (he : (earRemove hE).Flippable e) :
    earRemove (hE.flip_isEar he) = (earRemove hE).flip e := by
  obtain ⟨hf, hαT⟩ := hE.flippable_of_remove he
  have hα : ((earRemove hE).α e).1 = G.α e.1 := hE.earRemove_α_of_not hαT
  refine Gluing.ext' ?_ rfl
  funext d
  apply Subtype.ext
  show (G.flip e.1).σ d.1 = ((earRemove hE).flip e).σ d
  rw [flipCore_σ hf, flipCore_σ he]
  simp only [flipσ, apply_ite Subtype.val, Subtype.ext_iff, hE.earRemove_σ, hα]

/-- Lifting a flip sequence of the ear removal to the gluing (non-flippable steps become flips at the boundary
segment `s`, which do nothing). -/
noncomputable def liftSeq (s : D) : Gluing {d : D // d ∉ T} → List {d : D // d ∉ T} → List D
  | _, [] => []
  | H, e :: es => (if H.Flippable e then e.1 else s) :: liftSeq s (H.flip e) es

end IsEar

namespace IsEar

variable {G : Gluing D} {s : D} {T : Finset D}

lemma earRemove_congr {G H : Gluing D} (h : G = H) (hE : IsEar G s T) (hE' : IsEar H s T) :
    earRemove hE = earRemove hE' := by
  subst h; rfl

lemma not_flippable_bdry {H : Gluing D} {b : D} (hb : H.α b = b) : ¬ H.Flippable b := fun h => h.1 hb

/-- Flip sequences of the ear removal lift to flip sequences of the gluing. -/
theorem lift_flipSeq : ∀ (es : List {d : D // d ∉ T}) (G : Gluing D) (hE : IsEar G s T)
    (H : Gluing {d : D // d ∉ T}), earRemove hE = H →
    ∃ hE' : IsEar (G.flipSeq (liftSeq s H es)) s T, earRemove hE' = H.flipSeq es
  | [], G, hE, H, hH => ⟨(flipSeq_nil G).symm ▸ hE, by
      rw [flipSeq_nil H, ← hH]; exact earRemove_congr (flipSeq_nil G) _ _⟩
  | e :: es, G, hE, H, hH => by
    by_cases he : H.Flippable e
    · have he' : (earRemove hE).Flippable e := hH ▸ he
      have hE1 := hE.flip_isEar he'
      obtain ⟨hE', h'⟩ := lift_flipSeq es (G.flip e.1) hE1 (H.flip e) (by rw [flip_remove hE he', hH])
      refine ⟨?_, ?_⟩
      · show IsEar ((G.flip (if H.Flippable e then e.1 else s)).flipSeq (liftSeq s (H.flip e) es)) s T
        rw [if_pos he]; exact hE'
      · show earRemove _ = (H.flip e).flipSeq es
        rw [← h']
        apply earRemove_congr
        show (G.flip (if H.Flippable e then e.1 else s)).flipSeq _ = _
        rw [if_pos he]
    · have hGs : G.flip s = G := flip_of_not (not_flippable_bdry hE.hs)
      have hHe : H.flip e = H := flip_of_not he
      obtain ⟨hE', h'⟩ := lift_flipSeq es G hE H hH
      refine ⟨?_, ?_⟩
      · show IsEar ((G.flip (if H.Flippable e then e.1 else s)).flipSeq (liftSeq s (H.flip e) es)) s T
        rw [if_neg he, hGs, hHe]; exact hE'
      · show earRemove _ = (H.flip e).flipSeq es
        refine (earRemove_congr ?_ _ hE').trans (h'.trans (by rw [hHe]))
        show (G.flip (if H.Flippable e then e.1 else s)).flipSeq (liftSeq s (H.flip e) es) = _
        rw [if_neg he, hGs, hHe]

end IsEar

/-! ### Extending an isomorphism over the ears -/

section isoExt

variable {D2 : Type*} [Fintype D2] [DecidableEq D2]
variable {G1 : Gluing D} {G2 : Gluing D2} {s1 : D} {s2 : D2} {T1 : Finset D} {T2 : Finset D2}

/-- The bijection of the two ear triangles. -/
def tmap (G1 : Gluing D) (G2 : Gluing D2) (s1 : D) (s2 : D2) (d : D) : D2 :=
  if d = s1 then s2 else if d = G1.σ s1 then G2.σ s2 else G2.σ (G2.σ s2)

lemma tmap_mem (hE1 : IsEar G1 s1 T1) (hE2 : IsEar G2 s2 T2) (d : D) : tmap G1 G2 s1 s2 d ∈ T2 := by
  unfold tmap; split_ifs
  · exact hE2.s_mem
  · exact hE2.u_mem
  · exact hE2.a_mem

lemma tmap_tmap (hE1 : IsEar G1 s1 T1) {d : D} (hd : d ∈ T1) :
    tmap G2 G1 s2 s1 (tmap G1 G2 s1 s2 d) = d := by
  have m1 := G1.σne s1; have m2 := G1.σσ_ne s1; have m3 := (G1.σ_ne_σσ s1).symm
  have n1 := G2.σne s2; have n2 := G2.σσ_ne s2; have n3 := (G2.σ_ne_σσ s2).symm
  rcases (hE1.hT d).mp hd with h | h | h <;> rw [h] <;> simp [tmap, m1, m2, m3, n1, n2, n3]

lemma tmap_σ (hE1 : IsEar G1 s1 T1) {d : D} (hd : d ∈ T1) :
    tmap G1 G2 s1 s2 (G1.σ d) = G2.σ (tmap G1 G2 s1 s2 d) := by
  have m1 := G1.σne s1; have m2 := G1.σσ_ne s1; have m3 := (G1.σ_ne_σσ s1).symm
  rcases (hE1.hT d).mp hd with h | h | h <;> rw [h] <;> simp [tmap, m1, m2, m3, G1.σ3, G2.σ3]

lemma IsEar.σ_mem (hE1 : IsEar G1 s1 T1) {d : D} (hd : d ∈ T1) : G1.σ d ∈ T1 := by
  rcases (hE1.hT d).mp hd with h | h | h <;> rw [h]
  · exact hE1.u_mem
  · exact hE1.a_mem
  · rw [G1.σ3]; exact hE1.s_mem

/-- Extending an isomorphism of ear removals over the ears. -/
def isoExtend (hE1 : IsEar G1 s1 T1) (hE2 : IsEar G2 s2 T2) (ψ : Iso (earRemove hE1) (earRemove hE2))
    (hψ : (ψ.toEquiv ⟨G1.α (G1.σ s1), hE1.au_not_mem⟩).1 = G2.α (G2.σ s2)) : Iso G1 G2 where
  toEquiv :=
    { toFun := fun d => if h : d ∈ T1 then tmap G1 G2 s1 s2 d else (ψ.toEquiv ⟨d, h⟩).1
      invFun := fun d => if h : d ∈ T2 then tmap G2 G1 s2 s1 d else (ψ.toEquiv.symm ⟨d, h⟩).1
      left_inv := by
        intro d
        by_cases h : d ∈ T1
        · simp only [dif_pos h, dif_pos (tmap_mem hE1 hE2 d)]; exact tmap_tmap hE1 h
        · simp only [dif_neg h, dif_neg (ψ.toEquiv ⟨d, h⟩).2]; simp
      right_inv := by
        intro d
        by_cases h : d ∈ T2
        · simp only [dif_pos h, dif_pos (tmap_mem hE2 hE1 d)]; exact tmap_tmap hE2 h
        · simp only [dif_neg h, dif_neg (ψ.toEquiv.symm ⟨d, h⟩).2]; simp }
  map_σ := by
    intro d
    simp only [Equiv.coe_fn_mk]
    by_cases h : d ∈ T1
    · rw [dif_pos (hE1.σ_mem h), dif_pos h]; exact tmap_σ hE1 h
    · rw [dif_neg (hE1.σ_not_mem h), dif_neg h]
      have := ψ.map_σ ⟨d, h⟩
      exact congrArg Subtype.val this
  map_α := by
    intro d
    simp only [Equiv.coe_fn_mk]
    by_cases h : d ∈ T1
    · rcases (hE1.hT d).mp h with hd | hd | hd
      · subst hd
        rw [hE1.hs, dif_pos h]
        unfold tmap; rw [if_pos rfl, hE2.hs]
      · subst hd
        rw [dif_neg hE1.au_not_mem, dif_pos h, hψ]
        unfold tmap; rw [if_neg (G1.σne s1), if_pos rfl]
      · subst hd
        rw [hE1.ha, dif_pos h]
        unfold tmap
        rw [if_neg (G1.σσ_ne s1), if_neg (G1.σ_ne_σσ s1).symm, hE2.ha]
    · by_cases hα : G1.α d ∈ T1
      · have hd := hE1.alpha_mem_earT h hα
        subst hd
        rw [dif_pos hα, dif_neg h, hψ, G1.α2, G2.α2]
        unfold tmap; rw [if_neg (G1.σne s1), if_pos rfl]
      · rw [dif_neg hα, dif_neg h]
        have h1 : (earRemove hE1).α ⟨d, h⟩ = ⟨G1.α d, hα⟩ :=
          Subtype.ext (hE1.earRemove_α_of_not (d := ⟨d, h⟩) hα)
        have := congrArg Subtype.val (ψ.map_α ⟨d, h⟩)
        rw [h1] at this
        rw [this]
        by_cases hy : G2.α (ψ.toEquiv ⟨d, h⟩).1 ∈ T2
        · exfalso
          have hy2 := hE2.alpha_mem_earT (ψ.toEquiv ⟨d, h⟩).2 hy
          have : ψ.toEquiv ⟨d, h⟩ = ψ.toEquiv ⟨G1.α (G1.σ s1), hE1.au_not_mem⟩ := Subtype.ext (by rw [hy2, hψ])
          have hd : d = G1.α (G1.σ s1) := congrArg Subtype.val (ψ.toEquiv.injective this)
          apply hα; rw [hd, G1.α2]; exact hE1.u_mem
        · exact hE2.earRemove_α_of_not (d := ψ.toEquiv ⟨d, h⟩) hy

lemma isoExtend_apply_of_not (hE1 : IsEar G1 s1 T1) (hE2 : IsEar G2 s2 T2)
    (ψ : Iso (earRemove hE1) (earRemove hE2)) (hψ) {d : D} (h : d ∉ T1) :
    (isoExtend hE1 hE2 ψ hψ).toEquiv d = (ψ.toEquiv ⟨d, h⟩).1 := by
  show (if h : d ∈ T1 then _ else _) = _
  rw [dif_neg h]

lemma isoExtend_apply_of_mem (hE1 : IsEar G1 s1 T1) (hE2 : IsEar G2 s2 T2)
    (ψ : Iso (earRemove hE1) (earRemove hE2)) (hψ) {d : D} (h : d ∈ T1) :
    (isoExtend hE1 hE2 ψ hψ).toEquiv d = tmap G1 G2 s1 s2 d := by
  show (if h : d ∈ T1 then _ else _) = _
  rw [dif_pos h]

end isoExt

end Gluing

end QuiverMutation.Surfaces
