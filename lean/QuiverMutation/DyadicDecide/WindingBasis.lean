import QuiverMutation.DyadicDecide.WindingCyc
import QuiverMutation.DyadicDecide.WindingGF2
import QuiverMutation.DyadicDecide.WindingGJ

/-!
# The splitting loop of `chordless_cycle_basis` (DYAD3)

`FInv fam vecs`: `vecs = fam.map vecC`, every member is a list cycle, and the GF(2) vectors are independent.
`splitLoop_spec`: the loop for index `idx` keeps `FInv`, changes only `fam[idx]`, and ends with a chordless
`fam[idx]` (fuel: lengths decrease strictly and are `≥ 3`). `basis_spec`: if the fundamental cycles satisfy
`FInv`, so does `chordlessBasis B`, all of whose members have no chord, and the length is unchanged.
The key step (`split_spec`): `bits(vec c) = bits(vec h1) + bits(vec h2)`; if the `h1` family is dependent the
`h2` family is independent (`LI_update`).
-/

namespace QuiverMutation.Dyadic.Wind

variable {m : ℕ} {B : Mat (m + 1)}

/-- The GF(2) vector of one step. -/
def eF {n : ℕ} (B : Mat n) (a b : Fin n) : ℕ → ZMod 2 := bitsOf (1 <<< edgeIdx B a b)

lemma bitsOf_foldl_xor {α : Type*} (g : α → ℕ) : ∀ (L : List α) (v0 : ℕ),
    bitsOf (L.foldl (fun v e => v ^^^ g e) v0) = bitsOf v0 + (L.map fun e => bitsOf (g e)).sum
  | [], v0 => by simp
  | e :: L, v0 => by
    rw [List.foldl_cons, bitsOf_foldl_xor g L, bitsOf_xor, List.map_cons, List.sum_cons]; abel

lemma bitsOf_vecC {n : ℕ} (B : Mat n) (cs : List (Fin n)) : bitsOf (vecC B cs) = csum (eF B) cs := by
  unfold vecC csum
  rw [bitsOf_foldl_xor (fun e : Fin n × Fin n => 1 <<< edgeIdx B e.1 e.2), bitsOf_zero, zero_add]
  rfl

lemma eF_anti {n : ℕ} (B : Mat n) (a b : Fin n) : eF B a b + eF B b a = 0 := by
  have e : edgeIdx B b a = edgeIdx B a b := by unfold edgeIdx; rw [min_comm, max_comm]
  unfold eF; rw [e]
  funext j
  have : ∀ t : ZMod 2, t + t = 0 := by decide
  exact this _

lemma getD_eq_getElem' {α : Type*} {l : List α} {i : ℕ} {d : α} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- One chord split. -/
lemma split_spec (hB : IsSkew B) {cs : List (Fin (m + 1))} (h : LCyc B cs) {ij : ℕ × ℕ}
    (hc : findChordP B cs = some ij) :
    LCyc B ((cs.drop ij.1).take (ij.2 - ij.1 + 1)) ∧ LCyc B (cs.drop ij.2 ++ cs.take (ij.1 + 1)) ∧
    ((cs.drop ij.1).take (ij.2 - ij.1 + 1)).length < cs.length ∧
    (cs.drop ij.2 ++ cs.take (ij.1 + 1)).length < cs.length ∧
    bitsOf (vecC B cs) = bitsOf (vecC B ((cs.drop ij.1).take (ij.2 - ij.1 + 1))) +
      bitsOf (vecC B (cs.drop ij.2 ++ cs.take (ij.1 + 1))) := by
  obtain ⟨i, j⟩ := ij
  obtain ⟨hij, hj, hne, hpq⟩ := findChordP_some hc
  simp only at hij hj hne hpq ⊢
  rw [getD_eq_getElem' (by omega), getD_eq_getElem' hj] at hpq
  obtain ⟨e1, e2, e3, e4⟩ := chord_lists cs hij hj
  rw [e2, e3]
  set A := cs.take i
  set M := (cs.drop (i + 1)).take (j - i - 1)
  set Z := cs.drop (j + 1)
  have hM : M ≠ [] := by intro e; rw [e] at e4; simp at e4; omega
  have hAZ : A ≠ [] ∨ Z ≠ [] := by
    by_contra hc'
    push Not at hc'
    have ha := congrArg List.length hc'.1
    have hz := congrArg List.length hc'.2
    simp only [A, Z, List.length_take, List.length_drop, List.length_nil] at ha hz
    exact hne (by simp only [Prod.mk.injEq]; omega)
  have h' : LCyc B (A ++ cs[i] :: (M ++ cs[j] :: Z)) := e1 ▸ h
  obtain ⟨l1, l2, s1, s2⟩ := split_lcyc hB h' hpq hM hAZ
  refine ⟨l1, l2, ?_, ?_, ?_⟩
  · conv_rhs => rw [e1]
    exact s1
  · conv_rhs => rw [e1]
    exact s2
  · rw [bitsOf_vecC, bitsOf_vecC, bitsOf_vecC]
    conv_lhs => rw [e1]
    exact csum_split (eF B) (eF_anti B) A M Z _ _

/-- The invariant of the splitting loops. -/
structure FInv (B : Mat (m + 1)) (fam : List (List (Fin (m + 1)))) (vecs : List ℕ) : Prop where
  vecs_eq : vecs = fam.map (vecC B)
  lcyc : ∀ cs ∈ fam, LCyc B cs
  indep : LIL vecs

lemma LIL_set {l : List ℕ} {idx : ℕ} (hi : idx < l.length) (a : ℕ) :
    LIL (l.set idx a) ↔ LinearIndependent (ZMod 2)
      (Function.update (fun i : Fin l.length => bitsOf l[i]) ⟨idx, hi⟩ (bitsOf a)) := by
  unfold LIL
  refine linearIndependent_equiv' (finCongr (List.length_set ..)) ?_
  funext i
  simp only [Function.comp_apply, finCongr_apply, Fin.getElem_fin, List.getElem_set]
  by_cases h : idx = i
  · rw [if_pos h]
    have : (Fin.cast (List.length_set ..) i : Fin l.length) = ⟨idx, hi⟩ := Fin.ext (by simp [h])
    rw [this, Function.update_self]
  · rw [if_neg h, Function.update_of_ne]; · rfl
    intro e; apply h; rw [Fin.ext_iff] at e; simp at e; omega

lemma mem_set_of {α : Type*} {l : List α} {i : ℕ} {a x : α} (h : x ∈ l.set i a) : x ∈ l ∨ x = a := by
  rcases List.mem_or_eq_of_mem_set h with h | h
  · exact Or.inl h
  · exact Or.inr h

lemma splitLoop_spec (hB : IsSkew B) {idx : ℕ} : ∀ (f : ℕ) (fam : List (List (Fin (m + 1)))) (vecs : List ℕ),
    FInv B fam vecs → idx < fam.length → (fam.getD idx []).length ≤ f + 2 →
    FInv B (splitLoop B idx f fam vecs).1 (splitLoop B idx f fam vecs).2 ∧
    (splitLoop B idx f fam vecs).1.length = fam.length ∧
    findChordP B ((splitLoop B idx f fam vecs).1.getD idx []) = none ∧
    ∀ i, i ≠ idx → (splitLoop B idx f fam vecs).1.getD i [] = fam.getD i []
  | 0, fam, vecs, hI, hidx, hlen => by
    have := (hI.lcyc (fam.getD idx []) (by rw [getD_eq_getElem' hidx]; exact List.getElem_mem hidx)).three
    omega
  | f + 1, fam, vecs, hI, hidx, hlen => by
    have hcyc : LCyc B (fam.getD idx []) := hI.lcyc _ (by rw [getD_eq_getElem' hidx]; exact List.getElem_mem hidx)
    have hvl : vecs.length = fam.length := by rw [hI.vecs_eq, List.length_map]
    rcases hc : findChordP B (fam.getD idx []) with _ | ij
    · simp only [splitLoop, hc, true_and, implies_true]; exact ⟨hI, trivial⟩
    · simp only [splitLoop, hc]
      obtain ⟨l1, l2, s1, s2, hbits⟩ := split_spec hB hcyc hc
      set cyc := fam.getD idx []
      set h1 := (cyc.drop ij.1).take (ij.2 - ij.1 + 1)
      set h2 := cyc.drop ij.2 ++ cyc.take (ij.1 + 1)
      have hmem : ∀ h, LCyc B h → ∀ cs ∈ fam.set idx h, LCyc B cs := fun h hh cs hcs => by
        rcases mem_set_of hcs with hcs | rfl
        · exact hI.lcyc cs hcs
        · exact hh
      have hget : ∀ h : List (Fin (m + 1)), (fam.set idx h).getD idx [] = h := fun h => by
        rw [getD_set_eq hidx, if_pos rfl]
      have hoth : ∀ (h : List (Fin (m + 1))) i, i ≠ idx → (fam.set idx h).getD i [] = fam.getD i [] :=
        fun h i hi => by rw [getD_set_eq hidx, if_neg hi]
      split_ifs with hind
      · have hI' : FInv B (fam.set idx h1) (vecs.set idx (vecC B h1)) :=
          ⟨by rw [hI.vecs_eq, List.map_set], hmem h1 l1, (independent_iff _).1 hind⟩
        obtain ⟨r1, r2, r3, r4⟩ := splitLoop_spec hB f _ _ hI' (by simpa using hidx) (by rw [hget]; omega)
        exact ⟨r1, by rw [r2, List.length_set], r3, fun i hi => by rw [r4 i hi, hoth h1 i hi]⟩
      · have hind' : LIL (vecs.set idx (vecC B h2)) := by
          have hidx' : idx < vecs.length := by omega
          rw [LIL_set hidx']
          refine LI_update hI.indep ⟨idx, hidx'⟩ (x := bitsOf (vecC B h1)) ?_ ?_
          · simp only [Fin.getElem_fin]
            rw [show vecs[idx] = vecC B cyc by
              simp only [hI.vecs_eq, List.getElem_map, cyc, getD_eq_getElem' hidx]]
            exact hbits
          · rw [← LIL_set hidx', ← independent_iff]; simpa using hind
        have hI' : FInv B (fam.set idx h2) (vecs.set idx (vecC B h2)) :=
          ⟨by rw [hI.vecs_eq, List.map_set], hmem h2 l2, hind'⟩
        obtain ⟨r1, r2, r3, r4⟩ := splitLoop_spec hB f _ _ hI' (by simpa using hidx) (by rw [hget]; omega)
        exact ⟨r1, by rw [r2, List.length_set], r3, fun i hi => by rw [r4 i hi, hoth h2 i hi]⟩

lemma basis_fold (hB : IsSkew B) (F0 : List (List (Fin (m + 1)))) (hI0 : FInv B F0 (F0.map (vecC B))) :
    ∀ t ≤ F0.length,
      FInv B ((List.range t).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (F0, F0.map (vecC B))).1
        ((List.range t).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (F0, F0.map (vecC B))).2 ∧
      ((List.range t).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (F0, F0.map (vecC B))).1.length =
        F0.length ∧
      ∀ i < t, findChordP B
        (((List.range t).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (F0, F0.map (vecC B))).1.getD
          i []) = none := by
  intro t
  induction t with
  | zero => intro _; exact ⟨hI0, rfl, fun i hi => absurd hi (by omega)⟩
  | succ t ih =>
    intro ht
    obtain ⟨hI, hl, hch⟩ := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set r := (List.range t).foldl (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (F0, F0.map (vecC B))
    have htl : t < r.1.length := by rw [hl]; omega
    have hlen : (r.1.getD t []).length ≤ m + 1 + 2 := by
      have hc := hI.lcyc (r.1.getD t []) (by rw [getD_eq_getElem' htl]; exact List.getElem_mem htl)
      have := hc.nodup.length_le_card
      simp only [Fintype.card_fin] at this; omega
    obtain ⟨r1, r2, r3, r4⟩ := splitLoop_spec hB (m + 1) r.1 r.2 hI htl hlen
    refine ⟨r1, by rw [r2, hl], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [r4 i (by omega)]; exact hch i hi
    · exact r3

/-- **`chordless_cycle_basis`**: independent chordless list cycles, as many as the fundamental cycles. -/
theorem basis_spec (hB : IsSkew B) (hI0 : FInv B (fam0 B) ((fam0 B).map (vecC B))) :
    FInv B (chordlessBasis B) ((chordlessBasis B).map (vecC B)) ∧
      (chordlessBasis B).length = (fam0 B).length ∧ ∀ cs ∈ chordlessBasis B, findChordP B cs = none := by
  obtain ⟨hI, hl, hch⟩ := basis_fold hB (fam0 B) hI0 _ le_rfl
  have e : chordlessBasis B = ((List.range (fam0 B).length).foldl
      (fun fv idx => splitLoop B idx (m + 1) fv.1 fv.2) (fam0 B, (fam0 B).map (vecC B))).1 := rfl
  rw [← e] at hI hl hch
  refine ⟨?_, hl, fun cs hcs => ?_⟩
  · rw [← hI.vecs_eq]; exact hI
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcs
    have := hch i (by omega)
    rwa [getD_eq_getElem' hi] at this

end QuiverMutation.Dyadic.Wind
