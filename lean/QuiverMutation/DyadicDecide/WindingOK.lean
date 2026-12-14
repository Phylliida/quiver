import QuiverMutation.DyadicDecide.WindingMatrix
import QuiverMutation.DyadicDecide.WindingBF
import QuiverMutation.DyadicDecide.Complete

/-!
# `winding_order` finds an order of `Λ(B)` (DYAD3)

**`windingOK : WindingOK`** (DYAD2's obligation in `Complete.lean`): for skew connected `B` with `Λ(B) ≠ ∅`,
`Wind.windingOrder B = some o0` with `o0 ∈ Λ(B)` (writeup page 3, `winding_order` in `mutation_acyclic.py`).

Proof (`docs/dyadic-descent/WINDING-PROOF.md`): for `o ∈ Λ(B)` let `κ = η_o + δh` be its wrap cochain normalized
to vanish on the BFS tree (`h` by recursion on the BFS depth). The chordless basis (`basis_spec`, `fam0_finv`) has
`k = |colL B|` members; `κ` restricted to the non-tree arrows solves the rational system (`row_eqs`), which is
injective (odd determinant, `rows_inj`), so Gauss–Jordan returns it (`gaussJordan_spec`); it is integral. The
difference constraints with `N = n + 1` are feasible (`windingorder_complete`), so Python's Bellman–Ford returns a
solution (`bfLoop_some`), and sorting by `Y mod N` gives an order of `Λ(B)` (`Sel.windingorder_sound_of`).
-/

namespace QuiverMutation.Dyadic

open Matrix Wind

variable {m : ℕ} {B : Mat (m + 1)}

/-- Integration along the tree: `hpot (f+1) v = hpot f p + g p v` for `par v = some p`. -/
def hpot (par : Fin (m + 1) → Option (Fin (m + 1))) (g : Fin (m + 1) → Fin (m + 1) → ℤ) :
    ℕ → Fin (m + 1) → ℤ
  | 0, _ => 0
  | f + 1, v => match par v with
    | none => 0
    | some p => hpot par g f p + g p v

/-- The wrap cochain of `o`, normalized to vanish on the BFS tree. -/
def kapT (B : Mat (m + 1)) (o : Equiv.Perm (Fin (m + 1))) (u v : Fin (m + 1)) : ℤ :=
  eta B o u v + hpot (bfs B).par (eta B o) (depthF (bfs B) u) u -
    hpot (bfs B).par (eta B o) (depthF (bfs B) v) v

lemma kapT_anti (hB : IsSkew B) (o : Equiv.Perm (Fin (m + 1))) (u v : Fin (m + 1)) :
    kapT B o v u = -kapT B o u v := by
  unfold kapT; rw [eta_anti hB o]; ring

lemma kapT_tree (hconn : IsConnected B) (o : Equiv.Perm (Fin (m + 1))) {u v : Fin (m + 1)}
    (h : (bfs B).par v = some u) : kapT B o u v = 0 := by
  have hd := ((bfs_tree hconn).1 v u h).2
  unfold kapT
  rw [hd]
  simp only [hpot, h]
  ring

lemma kapT_tree' (hB : IsSkew B) (hconn : IsConnected B) (o : Equiv.Perm (Fin (m + 1))) {u v : Fin (m + 1)}
    (h : isTreeE (bfs B).par (u, v)) : kapT B o u v = 0 := by
  rcases h with h | h
  · rw [← neg_eq_zero, ← kapT_anti hB]; exact kapT_tree hconn o h
  · exact kapT_tree hconn o h

lemma kapT_period (hB : IsSkew B) {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B o) :
    ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → period (kapT B o) w = windTarget B w := by
  intro ℓ w hw
  set q : Fin (m + 1) → ℤ := fun v => hpot (bfs B).par (eta B o) (depthF (bfs B) v) v
  have e : period (kapT B o) w = wind B o w - ∑ i, (q (w (finRotate ℓ i)) - q (w i)) := by
    rw [wind_eq_sum_eta, period, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold kapT; ring
  rw [e, sum_rot_sub (fun i => q (w i)), sub_zero, ho ℓ w hw]; rfl

/-! ### The constraint list -/

/-- `k_e` of an arrow, as computed by `consL`. -/
def keOf (B : Mat (m + 1)) (kc : List ℚ) (e : Fin (m + 1) × Fin (m + 1)) : ℤ :=
  if e ∈ colL B then (kc.getD ((colL B).idxOf e) 0).num else 0

lemma consL_feasible (κ : Fin (m + 1) → Fin (m + 1) → ℤ) {kc : List ℚ}
    (hke : ∀ e : Fin (m + 1) × Fin (m + 1), 0 < B e.1 e.2 → keOf B kc e = κ e.1 e.2) (Y : Fin (m + 1) → ℤ) :
    (∀ c ∈ consL B kc, Y c.2.1 ≤ Y c.1 + c.2.2) ↔ ∀ u v, 0 < B u v →
      1 ≤ Y v - Y u + ((m : ℤ) + 2) * κ u v ∧ Y v - Y u + ((m : ℤ) + 2) * κ u v ≤ ((m : ℤ) + 2) - 1 := by
  have hmem : ∀ c, c ∈ consL B kc ↔ ∃ e : Fin (m + 1) × Fin (m + 1), 0 < B e.1 e.2 ∧
      (c = (e.1, e.2, ((m : ℤ) + 2) * (1 - keOf B kc e) - 1) ∨ c = (e.2, e.1, ((m : ℤ) + 2) * keOf B kc e - 1)) := by
    intro c
    simp only [consL, List.mem_flatMap, mem_arrowsL, List.mem_cons, List.not_mem_nil, or_false, keOf]
  constructor
  · intro h u v huv
    have h1 := h _ ((hmem _).2 ⟨(u, v), huv, Or.inl rfl⟩)
    have h2 := h _ ((hmem _).2 ⟨(u, v), huv, Or.inr rfl⟩)
    simp only [hke (u, v) huv] at h1 h2
    constructor <;> linarith
  · intro h c hc
    obtain ⟨e, he, rfl | rfl⟩ := (hmem c).1 hc
    · have := h e.1 e.2 he; simp only [hke e he]; linarith
    · have := h e.1 e.2 he; simp only [hke e he]; linarith

/-- **`winding_order` finds an order of `Λ(B)`** whenever `Λ(B) ≠ ∅` (writeup page 3). -/
theorem windingOK : WindingOK := by
  intro m B hB hconn ⟨o, ho⟩
  set κ := kapT B o
  have hanti : ∀ v w, κ w v = -κ v w := kapT_anti hB o
  have htree0 : ∀ u v, isTreeE (bfs B).par (u, v) → κ u v = 0 := fun u v h => kapT_tree' hB hconn o h
  have hper := kapT_period hB ho
  -- the basis
  obtain ⟨hI, hlen, hch⟩ := basis_spec hB (fam0_finv hB hconn)
  have hF : (chordlessBasis B).length = (colL B).length := by rw [hlen, length_fam0 hB]
  set k := (colL B).length
  set rows := (chordlessBasis B).map (rowOf B)
  set xs : Fin k → ℚ := fun c => (κ (colL B)[c].1 (colL B)[c].2 : ℚ)
  obtain ⟨rows', hgj, hsol⟩ := gaussJordan_spec (wf_rows hF) (xs := xs)
    (row_eqs hB hF hI hch κ hanti htree0 hper) (rows_inj hB hconn hF hI)
  -- the solution read off
  have hkc : kcOf k rows' = (List.range k).map fun c => (if h : c < k then xs ⟨c, h⟩ else 0) := by
    unfold kcOf
    refine List.map_congr_left fun c hc => ?_
    have hc' := List.mem_range.1 hc
    rw [dif_pos hc']
    exact hsol ⟨c, hc'⟩
  have hall : (kcOf k rows').all (fun x => x.den == 1) = true := by
    rw [hkc, List.all_eq_true]
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    rw [dif_pos (List.mem_range.1 hc)]
    simp [xs]
  have hke : ∀ e : Fin (m + 1) × Fin (m + 1), 0 < B e.1 e.2 → keOf B (kcOf k rows') e = κ e.1 e.2 := by
    intro e he
    unfold keOf
    split_ifs with hm
    · have hi := List.idxOf_lt_length_of_mem hm
      rw [hkc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp only [Option.map_some, Option.getD_some]
      rw [dif_pos (show (colL B).idxOf e < k from hi)]
      have := List.getElem_idxOf hi
      simp only [xs, Fin.getElem_fin, this, Rat.num_intCast]
    · exact (htree0 _ _ (by by_contra h; exact hm (mem_colL.2 ⟨he, h⟩))).symm
  -- Bellman–Ford
  obtain ⟨Z, hZ⟩ := windingorder_complete hB ho κ hanti hper
  have hZ' : ∀ c ∈ consL B (kcOf k rows'), Z c.2.1 ≤ Z c.1 + c.2.2 := by
    rw [consL_feasible κ hke Z]
    intro u v huv
    have := hZ u v huv
    push_cast at this
    constructor <;> linarith [this.1, this.2]
  obtain ⟨Y, hbf, hY⟩ := bfLoop_some hZ'
  rw [consL_feasible κ hke Y] at hY
  -- the order
  refine ⟨Sel.sortBy fun v => Y v % ((m : ℤ) + 2), ?_, ?_⟩
  · show windingOrderS B = _
    unfold windingOrderS
    simp only
    rw [hgj]
    simp only
    rw [if_pos hall, hbf]
  · exact Sel.windingorder_sound_of hB κ hanti hper (by positivity) Y hY _
      (fun u v h => Sel.opos_sortBy_lt h)

end QuiverMutation.Dyadic
