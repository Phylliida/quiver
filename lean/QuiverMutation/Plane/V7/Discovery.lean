import QuiverMutation.Plane.Laurent.Cochain

/-! The FIFO interface needed by the signed two-number winding table.
Rather than renumbering vertices by queue positions, record the processed
prefix. During a visit we count the current vertex as processed: it is the
only possible neighbor of a new child in that prefix. -/
namespace QuiverMutation.Plane.V7
open Dyadic Dyadic.Wind
variable {m : ℕ} {B : Mat (m+1)}

abbrev Parent (n : ℕ) := Fin n → Option (Fin n)

/-- `P` is a prefix of popped vertices; `L` the list of all discoveries.
The final parent map is read only at vertices already discovered. -/
inductive History (B : Mat (m+1)) (par : Parent (m+1)) :
    List (Fin (m+1)) → List (Fin (m+1)) → Prop
  | start (h : par 0 = none) : History B par [] [0]
  | pop {P L p} (old : History B par P L) (mem : p ∈ L) : History B par (P ++ [p]) L
  | push {P L p y} (old : History B par P L) (hp : p ∈ P) (fresh : y ∉ L)
      (edge : B p y ≠ 0) (parent : par y = some p)
      (first : ∀ z ∈ P, z ≠ p → B z y = 0) : History B par P (L ++ [y])

lemma History.subset {par : Parent (m+1)} {P L} (h : History B par P L) : P ⊆ L := by
  induction h with
  | start => simp
  | pop _ mem ih => exact List.append_subset.mpr ⟨ih, by simpa using mem⟩
  | push _ _ _ _ _ _ ih => exact ih.trans (List.subset_append_left _ _)

private def Past (B : Mat (m+1)) (P : List (Fin (m+1))) (s : BState (m+1)) : Prop :=
  ∀ par : Parent (m+1), (∀ i ∈ s.order, par i = s.par i) → History B par P s.order

private lemma during {P : List (Fin (m+1))} {x : Fin (m+1)} {s : BState (m+1)}
    (core : Core B s) (mem : x ∈ s.order)
    (past : Past B (P ++ [x]) s)
    (closed : ∀ z ∈ P, ∀ y, B z y ≠ 0 → y ∈ s.seen) (ys : List (Fin (m+1))) :
    Past B (P ++ [x]) (ys.foldl (vstep B x) s) := by
  induction ys generalizing s with
  | nil => exact past
  | cons y ys ih =>
    obtain ⟨hc,⟨E,e,-⟩,hs,-⟩ := vstep_spec core mem y
    have mx : x ∈ (vstep B x s y).order := by rw [e]; exact List.mem_append_left _ mem
    apply ih hc mx _ (fun z hz a h => hs (closed z hz a h))
    unfold vstep
    split
    · rename_i h
      intro par agree
      change ∀ i ∈ s.order ++ [y], par i = Function.update s.par y (some x) i at agree
      have fresh : y ∉ s.order := fun hy => h.2 ((core.seen_iff y).2 hy)
      have hp : par y = some x := by simpa using agree y (by simp)
      refine History.push (p := x) (past par ?_) (by simp) fresh h.1 hp ?_
      · intro i hi
        have ne : i ≠ y := by rintro rfl; exact fresh hi
        simpa only [Function.update_of_ne ne] using agree i (List.mem_append_left _ hi)
      · intro z hz ne
        have hmem : z ∈ P := by simpa [ne] using hz
        by_contra nz
        exact h.2 (closed z hmem y nz)
    · exact past

private lemma loop_past (f t : ℕ) (s : BState (m+1))
    (inv : BInv B t s) (past : Past B (s.order.take t) s) :
    ∃ P, Past B P (bfsLoop B f s) := by
  induction f generalizing t s with
  | zero => exact ⟨_,past⟩
  | succ f ih =>
    rw [bfsLoop]
    split
    · exact ⟨_,past⟩
    · rename_i x q eq
      have pop := pop_spec inv eq
      have hq := inv.2.1
      rw [eq] at hq
      have hl : t < s.order.length := by
        by_contra! h
        rw [List.drop_eq_nil_of_le h] at hq
        contradiction
      rw [List.drop_eq_getElem_cons hl] at hq
      have hx : s.order[t] = x := (List.cons.inj hq).1.symm
      have mem : x ∈ s.order := hx ▸ List.getElem_mem hl
      have step : Past B (s.order.take t ++ [x]) {s with queue := q} :=
        fun par h => History.pop (past par h) mem
      have hcore : Core B {s with queue := q} :=
        ⟨inv.1.nodup, inv.1.seen_iff, inv.1.head, inv.1.par_none, inv.1.par_root, inv.1.par_some⟩
      have e := during (B := B) (s := {s with queue := q}) hcore mem step inv.2.2
        (List.finRange (m+1))
      apply ih (t+1) _ pop
      obtain ⟨-,⟨E,ext,-⟩,-⟩ := fold_vstep (B := B) (List.finRange (m+1))
        {s with queue := q} hcore mem
      rw [visit_eq, ext]
      dsimp only
      rw [List.take_append_of_le_length (by omega),List.take_add_one,
        List.getElem?_eq_getElem hl,hx,Option.toList_some]
      exact e

/-- Actual root-zero BFS, not a postulated labeling. No connectivity required. -/
theorem bfs_history (B : Mat (m+1)) : ∃ P, History B (bfs B).par P (bfs B).order := by
  have inv : BInv B 0 ⟨{0},fun _ => none,[0],[0]⟩ := by
    refine ⟨⟨by simp,by simp,⟨[],rfl⟩,fun _ _ => rfl,rfl,?_⟩,by simp,by simp⟩
    intro v hv hne; simp at hv; contradiction
  obtain ⟨P,h⟩ := loop_past (m+1) 0 _ inv (fun par a => History.start (a 0 (by simp)))
  exact ⟨P,h _ (fun _ _ => rfl)⟩

lemma bfs_mem (co : IsConnected B) (v : Fin (m+1)) : v ∈ (bfs B).order := by
  obtain ⟨-,⟨L,e⟩,-,par⟩ := bfs_spec co
  by_cases h : v = 0
  · simp [e,h]
  obtain ⟨_,_,_,a,b,g,_⟩ := par v h
  simp [g]

end QuiverMutation.Plane.V7
