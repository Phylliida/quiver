import QuiverMutation.SimpleDesc.EvictSort5Defs
import QuiverMutation.SimpleDesc.PhaseEnd
import QuiverMutation.SimpleDesc.EvictTotal
import QuiverMutation.SimpleDesc.PhaseCorr

/-!
# LEVICT step 5: verified identification of a block with a model, and transport of sorts

A candidate identification of the block `C` with a model (index type `J`, Gram matrix `Gm`, model neighbour lists
`mnb`) is a map `π : J → Fin n` with an inverse table `pos`. The check `VChk` looks only at the neighbour lists of
the block (`O(m)` entries); `vchk_sound` shows that a passing candidate is a bijection `J ≃ C` carrying `Gm` to the
Gram matrix of `C` **entrywise** (the off-list entries vanish by the neighbour-list property and a counting
argument). `endTot_transport` moves sorted totals along such a bijection, so the model procedures of
`EvictCoord*` (`coordA_spec`, …) give the sorted total of the actual block.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset Phase Evict

variable {n : ℕ}

/-! ### Transport of plays along a relabelling -/

section Transport

variable {J K : Type*} [DecidableEq J] [DecidableEq K] (e : J ≃ K) {G : Matrix K K ℤ} {Gm : Matrix J J ℤ}

lemma fireG_comp (hG : ∀ i j, Gm i j = G (e i) (e j)) (q : K → ℤ) (i : J) :
    Affine.fireG Gm (q ∘ e) i = Affine.fireG G q (e i) ∘ e := by
  funext j; simp [Affine.fireG, hG]

lemma playG_comp (hG : ∀ i j, Gm i j = G (e i) (e j)) :
    ∀ (w : List J) (q : K → ℤ), Affine.playG Gm (q ∘ e) w = Affine.playG G q (w.map e) ∘ e
  | [], _ => rfl
  | i :: w, q => by
    simp only [Affine.playG, List.map_cons]
    rw [fireG_comp e hG, playG_comp hG w]

lemma posPlay_comp (hG : ∀ i j, Gm i j = G (e i) (e j)) :
    ∀ (w : List J) (q : K → ℤ), Affine.PosPlay Gm (q ∘ e) w ↔ Affine.PosPlay G q (w.map e)
  | [], _ => Iff.rfl
  | i :: w, q => by
    simp only [Affine.PosPlay, List.map_cons, Function.comp_apply]
    rw [fireG_comp e hG, posPlay_comp hG w]

lemma regG_comp (hG : ∀ i j, Gm i j = G (e i) (e j)) :
    ∀ (w : List J) (q : K → ℤ), Affine.regG Gm (q ∘ e) w = Affine.regG G q (w.map e) ∘ e
  | [], _ => rfl
  | i :: w, q => by
    simp only [Affine.regG, List.map_cons]
    rw [fireG_comp e hG, regG_comp hG w]
    funext j
    simp only [Pi.add_apply, Function.comp_apply, Pi.single_apply, e.apply_eq_iff_eq]

/-- **Transport of sorted totals** along a relabelling `e` carrying `Gm` to `G`. -/
theorem endTot_transport (hG : ∀ i j, Gm i j = G (e i) (e j)) {q : K → ℤ} {t : J → ℤ}
    (h : EndTot Gm (q ∘ e) t) : EndTot G q (t ∘ e.symm) := by
  obtain ⟨w, ⟨hpos, hle⟩, hR⟩ := h
  refine ⟨w.map e, ⟨(posPlay_comp e hG w q).1 hpos, fun k => ?_⟩, ?_⟩
  · have := hle (e.symm k)
    rw [playG_comp e hG] at this
    simpa using this
  · rw [← hR, regG_comp e hG]
    funext k; simp

end Transport

/-! ### The identification check -/

section Check

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **The identification check** of a candidate `π : J → Fin n` (with inverse table `pos`) against a model with
Gram matrix `Gm` and neighbour lists `mnb`: the sizes agree; for every model node `i`, `pos (π i) = i`, `π i ∈ C`,
the diagonal entries agree, the neighbour list of `π i` has the model degree, and each listed neighbour `l` is
`π j` for a model neighbour `j` of `i` with `G_{π i, l} = Gm i j`. -/
def VChk (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J)
    (π : J → Fin n) (pos : Fin n → Option J) : Prop :=
  Fintype.card J = C.card ∧ ∀ i, pos (π i) = some i ∧ π i ∈ C ∧ c.G (π i) (π i) = Gm i i ∧
    (nb (π i)).length = (mnb i).length ∧
    ∀ l ∈ nb (π i), ∀ j, pos l = some j → π j = l ∧ j ∈ mnb i ∧ c.G (π i) l = Gm i j

instance (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) (Gm : Matrix J J ℤ) (mnb : J → List J)
    (π : J → Fin n) (pos : Fin n → Option J) : Decidable (VChk c C nb Gm mnb π pos) := by
  unfold VChk; infer_instance

/-- Neighbour-list property of the block (the `nbr`, `nbNodup` fields of `BlkOK`). -/
def NbOK (c : Ctx n) (C : Finset (Fin n)) (nb : Fin n → List (Fin n)) : Prop :=
  (∀ j ∈ C, ∀ l, l ∈ nb j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0)) ∧ ∀ j ∈ C, (nb j).Nodup

/-- Model neighbour lists: exactly the off-diagonal nonzero entries, without repetition. -/
def MnbOK (Gm : Matrix J J ℤ) (mnb : J → List J) : Prop :=
  (∀ i j, j ∈ mnb i ↔ (j ≠ i ∧ Gm i j ≠ 0)) ∧ ∀ i, (mnb i).Nodup

/-- **Soundness of the check**: `π` is a bijection onto `C` carrying `Gm` to `G` entrywise. -/
theorem vchk_sound {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {π : J → Fin n} {pos : Fin n → Option J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (h : VChk c C nb Gm mnb π pos) :
    Function.Injective π ∧ (∀ i, π i ∈ C) ∧ (∀ l ∈ C, ∃ i, π i = l) ∧ ∀ i j, c.G (π i) (π j) = Gm i j := by
  obtain ⟨hcard, h⟩ := h
  have hinj : Function.Injective π := fun i j hij => by
    have h1 := (h i).1; have h2 := (h j).1
    rw [hij, h2] at h1; exact (Option.some.inj h1).symm
  have hC : ∀ i, π i ∈ C := fun i => (h i).2.1
  have hsurj : ∀ l ∈ C, ∃ i, π i = l := by
    have himg : univ.image π = C := by
      refine eq_of_subset_of_card_le (fun l hl => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hl; exact hC i
      · rw [card_image_of_injective _ hinj, card_univ, hcard]
    intro l hl
    rw [← himg] at hl
    obtain ⟨i, -, hi⟩ := mem_image.1 hl
    exact ⟨i, hi⟩
  refine ⟨hinj, hC, hsurj, fun i j => ?_⟩
  obtain ⟨-, hiC, hdiag, hlen, hl⟩ := h i
  by_cases hij : i = j
  · subst hij; exact hdiag
  by_cases hmem : π j ∈ nb (π i)
  · obtain ⟨j', hj'⟩ : ∃ j', pos (π j) = some j' := ⟨j, (h j).1⟩
    obtain ⟨hπ, -, hG⟩ := hl _ hmem j' hj'
    rw [hinj hπ] at hG; exact hG
  · have h0 : c.G (π i) (π j) = 0 := by
      by_contra hne
      exact hmem ((hnb.1 _ hiC _).2 ⟨hC j, fun e => hij (hinj e).symm, hne⟩)
    rw [h0]
    by_contra hGm
    -- the listed neighbours map injectively onto the model neighbours
    have hjm : j ∈ mnb i := (hm.1 i j).2 ⟨fun e => hij e.symm, Ne.symm hGm⟩
    set f : Fin n → J := fun l => ((pos l).getD i) with hf
    have hfl : ∀ l ∈ nb (π i), π (f l) = l ∧ f l ∈ mnb i := by
      intro l hlm
      obtain ⟨j', hj'⟩ : ∃ j', pos l = some j' := by
        obtain ⟨hlC, -, -⟩ := (hnb.1 _ hiC l).1 hlm
        obtain ⟨k, rfl⟩ := hsurj l hlC
        exact ⟨k, (h k).1⟩
      obtain ⟨hπ, hjm', -⟩ := hl l hlm j' hj'
      simp only [hf, hj', Option.getD_some]; exact ⟨hπ, hjm'⟩
    have hsub : ((nb (π i)).map f).toFinset ⊆ (mnb i).toFinset := fun x hx => by
      obtain ⟨l, hl', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact List.mem_toFinset.2 (hfl l hl').2
    have hinjf : Set.InjOn f {l | l ∈ nb (π i)} := fun a ha b hb hab => by
      have := congrArg π hab
      rwa [(hfl a ha).1, (hfl b hb).1] at this
    have hnd : ((nb (π i)).map f).Nodup := (hnb.2 _ hiC).map_on fun a ha b hb hab => hinjf ha hb hab
    have hcardeq : ((nb (π i)).map f).toFinset.card = (mnb i).toFinset.card := by
      rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup (hm.2 i), List.length_map, hlen]
    have heq := eq_of_subset_of_card_le hsub hcardeq.ge
    have : j ∈ ((nb (π i)).map f).toFinset := by rw [heq]; exact List.mem_toFinset.2 hjm
    obtain ⟨l, hl', hfl'⟩ := List.mem_map.1 (List.mem_toFinset.1 this)
    have := (hfl l hl').1
    rw [hfl'] at this
    exact hmem (this ▸ hl')

/-- The bijection `J ≃ C` of a passing candidate. -/
noncomputable def vEquiv {C : Finset (Fin n)} {π : J → Fin n} (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hsurj : ∀ l ∈ C, ∃ i, π i = l) : J ≃ C :=
  Equiv.ofBijective (fun i => ⟨π i, hC i⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun l => by
      obtain ⟨i, hi⟩ := hsurj l l.2; exact ⟨i, Subtype.ext hi⟩⟩

omit [Fintype J] [DecidableEq J] in
@[simp] lemma vEquiv_apply {C : Finset (Fin n)} {π : J → Fin n} (hinj : Function.Injective π)
    (hC : ∀ i, π i ∈ C) (hsurj : ∀ l ∈ C, ∃ i, π i = l) (i : J) :
    ((vEquiv hinj hC hsurj i : C) : Fin n) = π i := rfl

/-- **Transport of a model sorted total to the block** (the lifted total `t ∘ π⁻¹`, zero off `C`). -/
theorem endTot_of_vchk {c : Ctx n} {C : Finset (Fin n)} {nb : Fin n → List (Fin n)} {Gm : Matrix J J ℤ}
    {mnb : J → List J} {π : J → Fin n} {pos : Fin n → Option J} (hnb : NbOK c C nb) (hm : MnbOK Gm mnb)
    (h : VChk c C nb Gm mnb π pos) {W : Vec n} {t : J → ℤ}
    (ht : EndTot Gm (fun i => c.p W (π i)) t) :
    EndTot (GJ c C) (qW c C W) (fun a => ((pos a).map t).getD 0) := by
  obtain ⟨hinj, hC, hsurj, hG⟩ := vchk_sound hnb hm h
  set e := vEquiv hinj hC hsurj
  have hGe : ∀ i j, Gm i j = GJ c C (e i) (e j) := fun i j => by
    rw [← hG i j]; rfl
  have hq : (fun i => c.p W (π i)) = qW c C W ∘ e := by funext i; rfl
  rw [hq] at ht
  have := endTot_transport e hGe ht
  convert this using 1
  funext a
  simp only [Function.comp_apply]
  obtain ⟨i, hi⟩ := hsurj a a.2
  have he : e.symm a = i := by
    rw [Equiv.symm_apply_eq]; exact Subtype.ext hi.symm
  rw [← hi, (h.2 i).1, Option.map_some, Option.getD_some, he]

end Check

end QuiverMutation.SimpleDesc.EvictSort5
