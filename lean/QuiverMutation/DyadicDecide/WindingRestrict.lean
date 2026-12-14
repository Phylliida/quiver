import QuiverMutation.DyadicDecide.WindingEdges
import QuiverMutation.DyadicDecide.WindingBFS
import QuiverMutation.DyadicDecide.WindingTree

/-!
# Even-degree vectors and the BFS tree (DYAD3)

`degL B v X` is the parity of the degree of `v` in the edge set `X` (indices of `edgesL`). Cycle vectors have
even degrees (`degL_csum`). **Tree lemma** (`tree_lemma`): an even-degree vector vanishing on the non-tree edges
vanishes (its deepest tree edge would give an odd degree at the child).
-/

namespace QuiverMutation.Dyadic.Wind

open Matrix

variable {n : ℕ}

lemma steps_eq_ofFn (cs : List (Fin n)) :
    steps cs = List.ofFn (fun i : Fin cs.length => (cs[i], cs[finRotate cs.length i])) := by
  apply List.ext_getElem
  · simp [steps]
  · intro i h1 h2
    simp only [steps, List.getElem_zip, List.getElem_ofFn, List.getElem_rotate]
    congr 2
    rw [finRotate_val]

lemma mem_steps {cs : List (Fin n)} {e : Fin n × Fin n} (h : e ∈ steps cs) :
    ∃ i : Fin cs.length, e = (cs[i], cs[finRotate cs.length i]) := by
  rw [steps_eq_ofFn, List.mem_ofFn] at h
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, rfl⟩

/-- The degree parity of `v` in an edge vector. -/
def degL (B : Mat n) (v : Fin n) : (ℕ → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun X := ∑ j : Fin (edgesL B).length, if v = (edgesL B)[j].1 ∨ v = (edgesL B)[j].2 then X j else 0
  map_add' X Y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  map_smul' c X := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp

lemma degL_eF {B : Mat n} (hB : IsSkew B) (v : Fin n) {a b : Fin n} (h : B a b ≠ 0) :
    degL B v (eF B a b) = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  show (∑ j : Fin (edgesL B).length, _) = _
  rw [Finset.sum_eq_single (⟨edgeIdx B a b, edgeIdx_lt hB h⟩ : Fin (edgesL B).length)]
  · simp only [eF_apply, if_true, Fin.getElem_fin]
    rw [edgesL_edgeIdx hB h]
    have hne : a ≠ b := ne_of_joined hB h
    rcases lt_or_gt_of_ne hne with hab | hab
    · simp only [min_eq_left hab.le, max_eq_right hab.le]
      by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
    · simp only [min_eq_right hab.le, max_eq_left hab.le]
      by_cases h1 : v = a <;> by_cases h2 : v = b <;> simp_all
  · intro j _ hj
    rw [eF_apply, if_neg (fun e => hj (Fin.ext e))]; simp
  · simp

lemma sum_count_rotate (v : Fin n) (cs : List (Fin n)) :
    ((cs.rotate 1).map fun x => if v = x then (1 : ZMod 2) else 0).sum =
      (cs.map fun x => if v = x then (1 : ZMod 2) else 0).sum :=
  ((List.rotate_perm cs 1).map _).sum_eq

/-- Cycle vectors have even degrees. -/
lemma degL_csum {B : Mat n} (hB : IsSkew B) (v : Fin n) {cs : List (Fin n)}
    (hj : ∀ e ∈ steps cs, B e.1 e.2 ≠ 0) : degL B v (csum (eF B) cs) = 0 := by
  unfold csum
  rw [map_list_sum, List.map_map]
  have e : ∀ e ∈ steps cs, (degL B v ∘ fun e : Fin n × Fin n => eF B e.1 e.2) e =
      (if v = e.1 then 1 else 0) + (if v = e.2 then 1 else 0) := fun e he => degL_eF hB v (hj e he)
  rw [List.map_congr_left e, List.sum_map_add]
  have h1 : (steps cs).map (fun e : Fin n × Fin n => if v = e.1 then (1 : ZMod 2) else 0) =
      cs.map (fun x => if v = x then (1 : ZMod 2) else 0) := by
    have := List.map_fst_zip (l₁ := cs) (l₂ := cs.rotate 1) (by simp)
    conv_rhs => rw [← this]
    rw [List.map_map]; rfl
  have h2 : (steps cs).map (fun e : Fin n × Fin n => if v = e.2 then (1 : ZMod 2) else 0) =
      (cs.rotate 1).map (fun x => if v = x then (1 : ZMod 2) else 0) := by
    have := List.map_snd_zip (l₁ := cs) (l₂ := cs.rotate 1) (by simp)
    conv_rhs => rw [← this]
    rw [List.map_map]; rfl
  rw [h1, h2, sum_count_rotate]
  have : ∀ t : ZMod 2, t + t = 0 := by decide
  exact this _

lemma csum_apply (F : Fin n → Fin n → ℕ → ZMod 2) (cs : List (Fin n)) (j : ℕ) :
    csum F cs j = csum (fun a b => F a b j) cs := by
  unfold csum
  rw [Pi.list_sum_apply, List.map_map]; rfl

lemma csum_eF_high {B : Mat n} (hB : IsSkew B) {cs : List (Fin n)} (hj : ∀ e ∈ steps cs, B e.1 e.2 ≠ 0)
    {j : ℕ} (hjE : (edgesL B).length ≤ j) : csum (eF B) cs j = 0 := by
  rw [csum_apply]
  unfold csum
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  have := edgeIdx_lt hB (hj e he)
  show eF B e.1 e.2 j = 0
  rw [eF_apply, if_neg (by omega)]

/-! ### The tree lemma -/

variable {m : ℕ} {B : Mat (m + 1)}

/-- The child endpoint of a tree pair. -/
def child (par : Fin (m + 1) → Option (Fin (m + 1))) (e : Fin (m + 1) × Fin (m + 1)) : Fin (m + 1) :=
  if par e.1 = some e.2 then e.1 else e.2

lemma child_of_fst {par : Fin (m + 1) → Option (Fin (m + 1))} {e : Fin (m + 1) × Fin (m + 1)}
    (h : par e.1 = some e.2) : child par e = e.1 := if_pos h

lemma child_of_not {par : Fin (m + 1) → Option (Fin (m + 1))} {e : Fin (m + 1) × Fin (m + 1)}
    (h : ¬ par e.1 = some e.2) : child par e = e.2 := if_neg h

/-- **Tree lemma**: an even-degree edge vector vanishing on the non-tree edges vanishes. -/
theorem tree_lemma (hB : IsSkew B) (hconn : IsConnected B) (X : ℕ → ZMod 2) (hdeg : ∀ v, degL B v X = 0)
    (hnt : ∀ j (hj : j < (edgesL B).length), ¬ isTreeE (bfs B).par (edgesL B)[j] → X j = 0) :
    ∀ j < (edgesL B).length, X j = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, hj0, hX0⟩ := hcon
  obtain ⟨-, htree⟩ := depth_spec hconn
  set par := (bfs B).par
  set dep := depthF (bfs B)
  set S := Finset.univ.filter (fun j : Fin (edgesL B).length => X j ≠ 0)
  have hS : S.Nonempty := ⟨⟨j0, hj0⟩, by simp [S, hX0]⟩
  obtain ⟨js, hjs, hmax⟩ := Finset.exists_max_image S (fun j => dep (child par (edgesL B)[j])) hS
  have hXs : X js ≠ 0 := (Finset.mem_filter.1 hjs).2
  have hord : ∀ j : Fin (edgesL B).length, (edgesL B)[j].1 < (edgesL B)[j].2 :=
    fun j => (mem_edgesL.1 (List.getElem_mem _)).1
  have htr : ∀ j : Fin (edgesL B).length, X j ≠ 0 → isTreeE par (edgesL B)[j] := fun j hj => by
    by_contra h; exact hj (hnt j j.isLt h)
  -- the deepest tree edge `{v, w}`, `par v = some w`
  obtain ⟨v, w, hvw, hch, hes⟩ : ∃ v w, par v = some w ∧ child par (edgesL B)[js] = v ∧
      ((edgesL B)[js] = (v, w) ∨ (edgesL B)[js] = (w, v)) := by
    have h := htr js hXs
    unfold isTreeE at h
    by_cases h1 : par (edgesL B)[js].1 = some (edgesL B)[js].2
    · exact ⟨_, _, h1, child_of_fst h1, Or.inl rfl⟩
    · have h2 := h.resolve_left h1
      exact ⟨_, _, h2, child_of_not h1, Or.inr rfl⟩
  have hdv := (htree v w hvw).2
  have hsame : ∀ j : Fin (edgesL B).length, ((edgesL B)[j] = (v, w) ∨ (edgesL B)[j] = (w, v)) → j = js := by
    intro j hj
    have e : (edgesL B)[j] = (edgesL B)[js] := by
      have h1 := hord j; have h2 := hord js
      rcases hj with hj | hj <;> rcases hes with he | he <;> rw [hj, he] <;> rw [hj] at h1 <;> rw [he] at h2 <;>
        simp only at h1 h2 <;> first | rfl | exact absurd (lt_trans h1 h2) (lt_irrefl _)
    exact Fin.ext ((nodup_edgesL B).getElem_inj_iff.1 e)
  have hsum : degL B v X = X js := by
    show (∑ j : Fin (edgesL B).length, _) = _
    rw [Finset.sum_eq_single js]
    · rw [if_pos]
      rcases hes with he | he <;> rw [he] <;> simp
    · intro j _ hj
      split_ifs with hv
      · by_contra hXj
        have hjS : j ∈ S := by simp [S, hXj]
        have hm := hmax j hjS
        simp only at hm
        have ht := htr j hXj
        unfold isTreeE at ht
        by_cases h1 : par (edgesL B)[j].1 = some (edgesL B)[j].2
        · have hcj : child par (edgesL B)[j] = (edgesL B)[j].1 := child_of_fst h1
          rw [hcj, hch] at hm
          rcases hv with hv | hv
          · rw [← hv, hvw, Option.some.injEq] at h1
            exact hj (hsame j (Or.inl (Prod.ext hv.symm h1.symm)))
          · rw [← hv] at h1
            have := (htree _ _ h1).2; omega
        · have h2 := ht.resolve_left h1
          have hcj : child par (edgesL B)[j] = (edgesL B)[j].2 := child_of_not h1
          rw [hcj, hch] at hm
          rcases hv with hv | hv
          · rw [← hv] at h2
            have := (htree _ _ h2).2; omega
          · rw [← hv, hvw, Option.some.injEq] at h2
            exact hj (hsame j (Or.inr (Prod.ext h2.symm hv.symm)))
      · rfl
    · simp
  exact hXs (by rw [← hsum]; exact hdeg v)

end QuiverMutation.Dyadic.Wind
