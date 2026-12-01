import QuiverMutation.SmallCancel.Diagram.Map

/-!
# Operations on maps (diagram layer, part 3)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §6. Each operation is one or two swaps of an allowed kind, so it
preserves the Euler invariant; its effect on faces is described by cycle lists.

* `Cyc.unique`, `Cyc.isRotated_of_mem`: a cycle list is determined by its first dart;
* `attach_spec`: hang a ghost edge into a corner;
* `deleteEdge_spec`: delete an edge between two different faces (it becomes a ghost);
* **`fold_spec`**: fold two consecutive darts `d₁ d₂` of a face (identify the edges of `d₁` and `d₂`); every
  other face is renamed by `sub d₂ d₁` (`rev d₂ ↦ d₁`).
-/

namespace SmallCancel.Diagram

open Equiv

set_option linter.unusedSectionVars false

variable {E : Type*} [Fintype E] [DecidableEq E]

/-! ### Cycle lists: uniqueness -/

namespace Cyc

variable {D : Type*} [DecidableEq D] {π : Perm D} {x : D} {A B : List D}

theorem apply_head {b : D} (h : Cyc π x (b :: A)) : π x = b := by
  have := h.2
  simp only [List.cons_append, List.isChain_cons_cons] at this
  exact this.1

theorem apply_self (h : Cyc π x []) : π x = x := by
  have := h.2
  simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at this
  exact this.1

/-- The cycle list starting at the next dart. -/
theorem next (h : Cyc π x A) : ∃ A', Cyc π (π x) A' ∧ π x :: A' = A ++ [x] := by
  cases A with
  | nil => exact ⟨[], by rw [h.apply_self]; exact h, by simp [h.apply_self]⟩
  | cons b A =>
    refine ⟨A ++ [x], ?_, by rw [h.apply_head]; simp⟩
    rw [h.apply_head]
    exact Cyc.rotate (A := []) (B := A) (by simpa using h)

theorem getElem_eq_pow : ∀ {l : List D} {x : D}, (x :: l).IsChain (fun a b => π a = b) →
    ∀ (i : ℕ) (hi : i < (x :: l).length), (x :: l)[i] = (π ^ i) x
  | [], x, _, 0, _ => rfl
  | b :: l, x, h, 0, _ => rfl
  | b :: l, x, h, i + 1, hi => by
    rw [List.isChain_cons_cons] at h
    simp only [List.getElem_cons_succ]
    rw [getElem_eq_pow h.2 i (by simpa using hi), pow_succ, Perm.mul_apply, h.1]

variable [Finite D]

theorem unique (h1 : Cyc π x A) (h2 : Cyc π x B) : A = B := by
  have hperm : (x :: A).Perm (x :: B) := by
    rw [List.perm_ext_iff_of_nodup h1.nodup h2.nodup]
    intro a
    rw [← h1.sameCycle_iff, ← h2.sameCycle_iff]
  have hlen : (x :: A).length = (x :: B).length := hperm.length_eq
  have : x :: A = x :: B := by
    apply List.ext_getElem hlen
    intro i hi1 hi2
    rw [getElem_eq_pow h1.chain_last.1, getElem_eq_pow h2.chain_last.1]
  exact List.cons.inj this |>.2

theorem isRotated_of_mem {z : D} (h : Cyc π x A) (hz : z ∈ x :: A) (hc : Cyc π z B) :
    (z :: B).IsRotated (x :: A) := by
  rcases List.mem_cons.1 hz with rfl | hz
  · rw [h.unique hc]
  · obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hz
    have hr := h.rotate
    rw [hc.unique hr]
    have : z :: (A₂ ++ x :: A₁) = (z :: A₂) ++ (x :: A₁) := by simp
    rw [this, show x :: (A₁ ++ z :: A₂) = (x :: A₁) ++ (z :: A₂) by simp]
    exact List.isRotated_append

theorem disjoint_of_not_sameCycle {y : D} (hx : Cyc π x A) (hy : Cyc π y B) (h : ¬ π.SameCycle x y) :
    (x :: A).Disjoint (y :: B) := fun a ha hb =>
  h (((hx.sameCycle_iff).2 ha).trans ((hy.sameCycle_iff).2 hb).symm)

end Cyc

/-! ### Attaching a ghost edge at a corner -/

variable {φ : Perm (E × Bool)}

/-- Hang the ghost edge `g` into the corner before `c`: the face of `c` becomes `c :: A ++ [g, rev g]`. -/
theorem attach_spec {g c : E × Bool} (hg : ghost φ g) (hc1 : c ≠ g) (hc2 : c ≠ rev g) (he : Euler φ) :
    Euler (swap c g * φ) ∧ (∀ A, Cyc φ c A → Cyc (swap c g * φ) c (A ++ [g, rev g])) ∧
      (∀ z C, Cyc φ z C → c ∉ z :: C → g ∉ z :: C → Cyc (swap c g * φ) z C) := by
  have hF : ¬ φ.SameCycle c g := fun h => by
    rcases (hg.sameCycle_iff).1 h.symm with h | h <;> contradiction
  refine ⟨euler_swap_cross hF ?_ ?_ he, ?_, fun z C hz h1 h2 => hz.of_not_mem h1 h2⟩
  · intro h
    exact hc1 ((hg.vtx_sameCycle_iff).1 h.symm)
  · intro h
    rcases (hg.comp_iff).1 ((compSetoid φ rev).symm h) with h | h <;> contradiction
  · intro A hA
    have hgc : Cyc φ g [rev g] := by
      refine ⟨by simpa using Ne.symm (rev_ne g), ?_⟩
      simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
        and_true]
      exact ⟨hg.1, hg.2⟩
    exact hA.merge hgc (hA.disjoint_of_not_sameCycle hgc hF)

/-! ### Deleting an edge between two different faces -/

/-- Delete the edge of `a`, whose two sides are different faces `a :: X` and `rev a :: Y`: the faces merge into
`X ++ Y`, and the edge becomes a ghost. -/
theorem deleteEdge_spec {a : E × Bool} {X Y : List (E × Bool)} (hX : Cyc φ a X) (hY : Cyc φ (rev a) Y)
    (hne : ¬ φ.SameCycle a (rev a)) (he : Euler φ) :
    ∃ φ', Euler φ' ∧ ghost φ' a ∧ (∀ z Z, X ++ Y = z :: Z → Cyc φ' z Z) ∧
      (∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ a :: X ∧ w ∉ rev a :: Y) → Cyc φ' z C) := by
  obtain ⟨Y', hY', hYe⟩ := hY.next
  set y₁ := φ (rev a) with hy₁
  have hdis : (a :: X).Disjoint (rev a :: Y) := hX.disjoint_of_not_sameCycle hY hne
  have hmemY : ∀ w, w ∈ y₁ :: Y' ↔ w ∈ rev a :: Y := by
    intro w; rw [hYe]; simp [or_comm]
  have hdis' : (a :: X).Disjoint (y₁ :: Y') := fun w h1 h2 => hdis h1 ((hmemY w).1 h2)
  have hay : a ≠ y₁ := fun h => hdis' List.mem_cons_self (h ▸ List.mem_cons_self)
  -- first swap: merge the two faces (type B)
  set φ₁ := swap a y₁ * φ with hφ₁
  have hm := hX.merge hY' hdis'
  rw [hYe] at hm
  have he₁ : Euler φ₁ :=
    euler_swap_mergeSplit hay (fun h => hdis' ((hX.sameCycle_iff).1 h) List.mem_cons_self)
      ⟨1, by simp [hy₁]⟩ he
  have hrot : Cyc φ₁ (rev a) ([] ++ a :: (X ++ Y)) :=
    Cyc.rotate (A := X ++ Y) (B := []) (by simpa using hm)
  simp only [List.nil_append] at hrot
  -- second swap: split off the ghost
  set φ₂ := swap (rev a) (φ₁ a) * φ₁ with hφ₂
  have hgen : ∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ a :: X ∧ w ∉ rev a :: Y) → Cyc φ₂ z C := by
    intro z C hz hw
    have h1 : Cyc φ₁ z C := hz.of_not_mem (fun h => (hw a h).1 List.mem_cons_self)
      (fun h => (hw y₁ h).2 ((hmemY y₁).1 List.mem_cons_self))
    have hφa : φ₁ a ∈ rev a :: (a :: (X ++ Y)) := hrot.closed _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine h1.of_not_mem (fun h => (hw (rev a) h).2 List.mem_cons_self) (fun h => ?_)
    have hw' := hw _ h
    simp only [List.mem_cons, List.mem_append] at hφa
    rcases hφa with e | e | e | e
    · exact hw'.2 (by rw [e]; exact List.mem_cons_self)
    · exact hw'.1 (by rw [e]; exact List.mem_cons_self)
    · exact hw'.1 (List.mem_cons_of_mem _ e)
    · exact hw'.2 (List.mem_cons_of_mem _ e)
  cases hL : X ++ Y with
  | nil =>
    have h1 : φ₁ a = rev a := by rw [hL] at hrot; exact hrot.chain_last.2
    have h2 : φ₁ (rev a) = a := by rw [hL] at hrot; exact hrot.apply_head
    have e : φ₂ = φ₁ := by rw [hφ₂, h1, swap_self, Perm.refl_mul]
    refine ⟨φ₂, e ▸ he₁, ⟨by rw [e, h1], by rw [e, h2]⟩, fun z Z h => absurd h (by simp), hgen⟩
  | cons z Z =>
    rw [hL] at hrot
    have hza : φ₁ a = z := by
      have := hrot.2
      simp only [List.cons_append, List.isChain_cons_cons] at this
      exact this.2.1
    have hsp := Cyc.split (A := [a]) (B := Z) (by simpa using hrot)
    have hφ₂z : φ₂ = swap (rev a) z * φ₁ := by rw [hφ₂, hza]
    have hnd := hrot.nodup
    have hrz : rev a ≠ z := by
      intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1 h
    refine ⟨φ₂, ?_, ?_, ?_, hgen⟩
    · rw [hφ₂z]
      exact euler_swap_split hrz ((hrot.sameCycle_iff).2 (by simp)) he₁
    · have hg := hsp.1
      rw [hφ₂z]
      exact ⟨by simpa using hg.chain_last.2, hg.apply_head⟩
    · intro z' Z' h
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [hφ₂z]
      exact hsp.2

/-! ### Folding two consecutive darts of a face -/

/-- Renaming after a fold: the dart `rev d₂` is replaced by `d₁`. -/
def sub (d₂ d₁ z : E × Bool) : E × Bool := if z = rev d₂ then d₁ else z

theorem sub_of_ne {d₂ d₁ z : E × Bool} (h : z ≠ rev d₂) : sub d₂ d₁ z = z := if_neg h

theorem map_sub_of_not_mem {d₂ d₁ : E × Bool} {C : List (E × Bool)} (h : rev d₂ ∉ C) :
    C.map (sub d₂ d₁) = C := by
  conv_rhs => rw [← List.map_id C]
  exact List.map_congr_left fun z hz => sub_of_ne fun e => h (e ▸ hz)

/-- Splitting off the digon `d₁ d₂` of the face `d₁ :: d₂ :: Q`. -/
theorem digon_spec {d₁ d₂ : E × Bool} {Q : List (E × Bool)} (hM : Cyc φ d₁ (d₂ :: Q)) (he : Euler φ) :
    Euler (swap d₁ (φ d₂) * φ) ∧ Cyc (swap d₁ (φ d₂) * φ) d₁ [d₂] ∧
      (∀ q Q', Q = q :: Q' → Cyc (swap d₁ (φ d₂) * φ) q Q') ∧
      (∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ d₁ :: d₂ :: Q) → Cyc (swap d₁ (φ d₂) * φ) z C) := by
  have hgen : ∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ d₁ :: d₂ :: Q) → Cyc (swap d₁ (φ d₂) * φ) z C := by
    intro z C hz hw
    refine hz.of_not_mem (fun h => hw _ h List.mem_cons_self) (fun h => hw _ h ?_)
    exact hM.closed _ (List.mem_cons_of_mem _ List.mem_cons_self)
  cases Q with
  | nil =>
    have h1 : φ d₂ = d₁ := by
      have := hM.chain_last.2; simpa using this
    rw [h1, swap_self, Perm.refl_mul]
    exact ⟨he, hM, fun q Q' h => absurd h (by simp), fun z C hz hw => hz⟩
  | cons q Q' =>
    have hq : φ d₂ = q := by
      have := hM.2
      simp only [List.cons_append, List.isChain_cons_cons] at this
      exact this.2.1
    have hsp := Cyc.split (A := [d₂]) (B := Q') (by simpa using hM)
    rw [hq]
    rw [hq] at hgen
    have hnd := hM.nodup
    have hdq : d₁ ≠ q := by
      intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.2.1 h
    refine ⟨euler_swap_split hdq ((hM.sameCycle_iff).2 (by simp)) he, hsp.1, ?_, hgen⟩
    intro q' Q'' h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact hsp.2

/-- **Folding** the consecutive darts `d₁ d₂` of the face `d₁ :: d₂ :: Q`: the edges of `d₁` and `d₂` are
identified (the edge of `d₂` becomes a ghost, `d₁` takes the place of `rev d₂`); the face becomes `Q`, every other
face is renamed by `sub d₂ d₁`. (For a spur, `d₂ = rev d₁`, the renaming is the identity.) -/
theorem fold_spec {d₁ d₂ : E × Bool} {Q : List (E × Bool)} (hM : Cyc φ d₁ (d₂ :: Q)) (he : Euler φ) :
    ∃ φ', Euler φ' ∧ ghost φ' d₂ ∧
      (∀ z C, Cyc φ z C → (∀ w ∈ z :: C, w ∉ d₁ :: d₂ :: Q) →
        Cyc φ' (sub d₂ d₁ z) (C.map (sub d₂ d₁))) ∧
      (∀ q Q', Q = q :: Q' → Cyc φ' (sub d₂ d₁ q) (Q'.map (sub d₂ d₁))) := by
  obtain ⟨heA, hdig, hrest, hold⟩ := digon_spec hM he
  set φa := swap d₁ (φ d₂) * φ
  have hnd := hM.nodup
  have hd12 : d₁ ≠ d₂ := by
    intro h; simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.1.1 h
  have hdQ : ∀ w ∈ Q, w ≠ d₁ ∧ w ≠ d₂ := by
    intro w hw
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    exact ⟨fun h => hnd.1.2 (h ▸ hw), fun h => hnd.2.1 (h ▸ hw)⟩
  by_cases hsp : d₂ = rev d₁
  · -- spur: the digon is already a ghost
    have hsub : ∀ z, sub d₂ d₁ z = z := by
      intro z; unfold sub; split_ifs with h
      · rw [h, hsp, rev_rev]
      · rfl
    have hgh : ghost φa d₂ := by
      have hr : rev d₂ = d₁ := by rw [hsp, rev_rev]
      refine ⟨?_, ?_⟩
      · rw [hr]; simpa using hdig.chain_last.2
      · rw [hr]; exact hdig.apply_head
    refine ⟨φa, heA, hgh, ?_, ?_⟩
    · intro z C hz hw
      rw [hsub, List.map_congr_left (fun w _ => hsub w), List.map_id']
      exact hold z C hz hw
    · intro q Q' h
      rw [hsub, List.map_congr_left (fun w _ => hsub w), List.map_id']
      exact hrest q Q' h
  · -- delete the edge of `d₂` from the digon
    have hX : Cyc φa d₂ [d₁] := Cyc.rotate (A := []) (B := []) (by simpa using hdig)
    obtain ⟨Y, hY⟩ := exists_cyc φa (rev d₂)
    have hr1 : rev d₂ ≠ d₁ := fun h => hsp (by rw [← h, rev_rev])
    have hne : ¬ φa.SameCycle d₂ (rev d₂) := by
      rw [hX.sameCycle_iff]; simp [hr1, rev_ne]
    obtain ⟨φ', he', hgh, hmerge, hkeep⟩ := deleteEdge_spec hX hY hne heA
    have hYnd := hY.nodup
    have key : ∀ w W, Cyc φa w W → (∀ v ∈ w :: W, v ≠ d₁ ∧ v ≠ d₂) →
        Cyc φ' (sub d₂ d₁ w) (W.map (sub d₂ d₁)) := by
      intro w W hw hv
      by_cases hr : rev d₂ ∈ w :: W
      · have hm1 : Cyc φ' d₁ Y := hmerge d₁ Y (by simp)
        have hwnd := hw.nodup
        rcases List.mem_cons.1 hr with h | h
        · rw [← h] at hw
          rw [← hw.unique hY] at hm1
          have hnot : rev d₂ ∉ W := by rw [← h] at hwnd; exact (List.nodup_cons.1 hwnd).1
          rw [← h, map_sub_of_not_mem hnot]
          simpa [sub] using hm1
        · obtain ⟨W₁, W₂, rfl⟩ := List.append_of_mem h
          have hrot := hw.rotate
          rw [← hrot.unique hY] at hm1
          have hm2 := hm1.rotate
          have hwr : w ≠ rev d₂ := by
            intro e; rw [e] at hwnd
            simp only [List.nodup_cons, List.mem_append, List.mem_cons, true_or, or_true,
              not_true_eq_false, false_and] at hwnd
          have h1 : rev d₂ ∉ W₁ := by
            intro hh
            rw [← List.cons_append, List.nodup_append] at hwnd
            exact hwnd.2.2 _ (List.mem_cons_of_mem _ hh) _ List.mem_cons_self rfl
          have h2 : rev d₂ ∉ W₂ := by
            intro hh
            have := (List.nodup_cons.1 (List.nodup_append.1 (List.nodup_cons.1 hwnd).2).2.1).1
            exact this hh
          rw [sub_of_ne hwr, List.map_append, List.map_cons, map_sub_of_not_mem h1,
            map_sub_of_not_mem h2]
          simpa [sub] using hm2
      · have hd : (w :: W).Disjoint (rev d₂ :: Y) :=
          hw.disjoint_of_not_sameCycle hY (fun h => hr ((hw.sameCycle_iff).1 h))
        have hk := hkeep w W hw fun v hvm => ⟨by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨(hv v hvm).2, (hv v hvm).1⟩, fun h => hd hvm h⟩
        have hwr : w ≠ rev d₂ := fun e => hr (e ▸ List.mem_cons_self)
        have hWr : rev d₂ ∉ W := fun h => hr (List.mem_cons_of_mem _ h)
        rw [sub_of_ne hwr, map_sub_of_not_mem hWr]
        exact hk
    refine ⟨φ', he', hgh, ?_, ?_⟩
    · intro z C hz hw
      refine key z C (hold z C hz hw) fun v hv => ?_
      have := hw v hv
      simp only [List.mem_cons, not_or] at this
      exact ⟨this.1, this.2.1⟩
    · intro q Q' h
      refine key q Q' (hrest q Q' h) fun v hv => hdQ v ?_
      rw [h]; exact hv

end SmallCancel.Diagram
