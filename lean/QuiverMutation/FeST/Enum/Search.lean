import QuiverMutation.FeST.Enum.Code
import QuiverMutation.FeST.Three

/-!
# Certified one-vertex extensions (SURF4, FeST enumerations)

For a quiver `R = dec m cR`, every mutation-finite connected extension `B` of `R` by a last vertex has a
row (`B last j`, `j < m`) with entries in `[-2, 2]` (`fest_thm_2_6`) passing the 3-vertex test
(`tri_allowed_of_mutFinite`) on every triple `(a, b, last)`.  `iter m cR m [[]]` enumerates exactly these
rows by a pruned search (`iter_complete`); `ext_of_chunks` turns certificates (`Ct`) for all nonzero rows
into: every connected mutation-finite extension is mutation equivalent to one of the target codes.
The search may be cut into chunks by a prefix of length `d` (`iter_split`).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-! ### The 3-vertex test -/

/-- Index of a triple with entries in `[-2, 2]`. -/
def triIdx (x y z : ℤ) : ℕ := 25 * (x + 2).toNat + 5 * (y + 2).toNat + (z + 2).toNat

/-- Bit mask of the triples that are disconnected or in `allowed3`. -/
def triMask : ℕ := 21605147582972798001720918750338748481

/-- The 3-vertex test. -/
def triOK (x y z : ℤ) : Bool := Nat.testBit triMask (triIdx x y z)

lemma triOK_spec : ∀ a b c : Fin 5, triOK ((a : ℤ) - 2) ((b : ℤ) - 2) ((c : ℤ) - 2) = true ↔
    (Conn3 ((a : ℤ) - 2) ((b : ℤ) - 2) ((c : ℤ) - 2) →
      (((a : ℤ) - 2), ((b : ℤ) - 2), ((c : ℤ) - 2)) ∈ allowed3) := by decide

lemma triOK_of {x y z : ℤ} (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hz : |z| ≤ 2)
    (h : Conn3 x y z → (x, y, z) ∈ allowed3) : triOK x y z = true := by
  rw [abs_le] at hx hy hz
  have ha : ∃ a : Fin 5, x = (a : ℤ) - 2 := ⟨⟨(x + 2).toNat, by omega⟩, by simp; omega⟩
  have hb : ∃ a : Fin 5, y = (a : ℤ) - 2 := ⟨⟨(y + 2).toNat, by omega⟩, by simp; omega⟩
  have hc : ∃ a : Fin 5, z = (a : ℤ) - 2 := ⟨⟨(z + 2).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨a, rfl⟩ := ha; obtain ⟨b, rfl⟩ := hb; obtain ⟨c, rfl⟩ := hc
  exact (triOK_spec a b c).2 h

/-! ### The search -/

lemma getD_eq {l : List ℤ} {i : ℕ} (h : i < l.length) {d : ℤ} : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

lemma getD_of_le {l : List ℤ} {i : ℕ} (h : l.length ≤ i) {d : ℤ} : l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- Admissible entries. -/
def vals : List ℤ := [-2, -1, 0, 1, 2]

/-- Entry `x` at position `pre.length`, tested against all triples `(a, pre.length, last)`, `a < pre.length`. -/
def okNew (m cR : ℕ) (pre : List ℤ) (x : ℤ) : Bool :=
  allBelow pre.length (fun a => triOK (ent m cR a pre.length) (-x) (pre.getD a 0))

/-- One search step for a test `ok` (prefix, new entry). -/
def step (ok : List ℤ → ℤ → Bool) (L : List (List ℤ)) : List (List ℤ) :=
  L.flatMap (fun pre => (vals.filter (ok pre)).map (fun x => pre ++ [x]))

/-- `d` search steps. -/
def iter (ok : List ℤ → ℤ → Bool) : ℕ → List (List ℤ) → List (List ℤ)
  | 0, L => L
  | d + 1, L => step ok (iter ok d L)

variable {ok : List ℤ → ℤ → Bool}

lemma mem_step {L : List (List ℤ)} {l : List ℤ} :
    l ∈ step ok L ↔ ∃ pre ∈ L, ∃ x ∈ vals, ok pre x = true ∧ l = pre ++ [x] := by
  simp only [step, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨pre, hp, x, ⟨hx, hok⟩, rfl⟩; exact ⟨pre, hp, x, hx, hok, rfl⟩
  · rintro ⟨pre, hp, x, hx, hok, rfl⟩; exact ⟨pre, hp, x, ⟨hx, hok⟩, rfl⟩

lemma step_append (A B : List (List ℤ)) : step ok (A ++ B) = step ok A ++ step ok B := by
  simp [step, List.flatMap_append]

lemma iter_append (d : ℕ) (A B : List (List ℤ)) : iter ok d (A ++ B) = iter ok d A ++ iter ok d B := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [iter, ih, step_append]

lemma iter_add (d e : ℕ) (L : List (List ℤ)) : iter ok (d + e) L = iter ok e (iter ok d L) := by
  induction e with
  | zero => rfl
  | succ e ih => rw [show d + (e + 1) = (d + e) + 1 from rfl, iter, ih]; rfl

lemma iter_nil (e : ℕ) : iter ok e [] = [] := by
  induction e with
  | zero => rfl
  | succ e ih => simp [iter, ih, step]

lemma mem_iter_flatMap {e : ℕ} {L : List (List ℤ)} {l : List ℤ} (h : l ∈ iter ok e L) :
    ∃ pre ∈ L, l ∈ iter ok e [pre] := by
  induction L with
  | nil => simp [iter_nil] at h
  | cons a L ih =>
    rw [show a :: L = [a] ++ L from rfl, iter_append, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨pre, hp, h'⟩ := ih h; exact ⟨pre, List.mem_cons_of_mem _ hp, h'⟩

lemma iter_split {d k : ℕ} (hd : d ≤ k) {l : List ℤ} (h : l ∈ iter ok k [[]]) :
    ∃ pre ∈ iter ok d [[]], l ∈ iter ok (k - d) [pre] := by
  rw [show k = d + (k - d) by omega, iter_add] at h
  exact mem_iter_flatMap (by simpa using h)

/-- Completeness of the search. -/
lemma iter_complete (col : List ℤ) (hv : ∀ x ∈ col, x ∈ vals)
    (ht : ∀ b < col.length, ok (col.take b) (col.getD b 0) = true) :
    ∀ k ≤ col.length, col.take k ∈ iter ok k [[]] := by
  intro k hk
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter, mem_step]
    refine ⟨col.take k, ih (by omega), col.getD k 0, hv _ ?_, ht k (by omega), ?_⟩
    · rw [getD_eq (by omega)]; exact List.getElem_mem _
    · rw [getD_eq (by omega), List.take_succ, List.getElem?_eq_getElem (by omega)]; rfl

/-! ### Extension codes and the main soundness theorem -/

/-- The code of the extension of `dec m cR` by a last vertex `v` with `B v j = col[j]`. -/
def extCode (m cR : ℕ) (col : List ℤ) : ℕ := encode (m + 1) (fun i j =>
  if i < m then (if j < m then fld m cR i j else (2 - col.getD i 0).toNat)
  else (if j < m then (col.getD j 0 + 2).toNat else 2))

/-- Nonzero rows. -/
def nz (col : List ℤ) : Bool := col.any (· != 0)

/-- A chunk of the search (completions of `pre` by `e` entries) with aligned certificates. -/
def chunkOK (ok : List ℤ → ℤ → Bool) (m cR : ℕ) (targets : List ℕ) (e : ℕ) (pre : List ℤ) (cts : List Ct) :
    Bool :=
  ((iter ok e [pre]).filter nz).length == cts.length &&
    (((iter ok e [pre]).filter nz).zip cts).all (fun p => ctOK (m + 1) (extCode m cR p.1) targets p.2)

/-- The conclusion of a valid chunk. -/
def ChunkGood (ok : List ℤ → ℤ → Bool) (m cR : ℕ) (targets : List ℕ) (e : ℕ) (pre : List ℤ) : Prop :=
  ∀ col ∈ iter ok e [pre], nz col = true →
    (∃ ks' : List (Fin (m + 1)), ∃ i j : Fin (m + 1), 3 ≤ |mutateSeq ks' (dec (m + 1) (extCode m cR col)) i j|) ∨
      ∃ cT ∈ targets, MutEquiv (dec (m + 1) (extCode m cR col)) (dec (m + 1) cT)

theorem chunkOK_sound {m cR : ℕ} {targets : List ℕ} {e : ℕ} {pre : List ℤ} {cts : List Ct}
    (h : chunkOK ok m cR targets e pre cts = true) : ChunkGood ok m cR targets e pre := by
  intro col hcol hnz
  simp only [chunkOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  have hmem : col ∈ (iter ok e [pre]).filter nz := List.mem_filter.2 ⟨hcol, hnz⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hi' : i < cts.length := h.1 ▸ hi
  have := h.2 (((iter ok e [pre]).filter nz)[i], cts[i]) (by
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [hi, hi'], by simp⟩)
  exact ctOK_sound this

lemma abs_le_two_of_mutFinite {n : ℕ} {B : Mat n} (hB : IsSkew B) (hc : QConn B) (hn : 3 ≤ n)
    (hf : MutFinite B) (i j : Fin n) : |B i j| ≤ 2 :=
  (fest_thm_2_6 B hB hc hn).1 hf [] i j

lemma ent_eq_of_fld {n c : ℕ} {i j : ℕ} {z : ℤ} (h : fld n c i j = (z + 2).toNat) (hz : -2 ≤ z) :
    ent n c i j = z := by
  simp only [ent, h]; omega

/-- The row of the last vertex. -/
def rowOf {m : ℕ} (B : Mat (m + 1)) : List ℤ := List.ofFn (fun j : Fin m => B (Fin.last m) j.castSucc)

lemma rowOf_length {m : ℕ} (B : Mat (m + 1)) : (rowOf B).length = m := by simp [rowOf]

lemma rowOf_getD {m : ℕ} (B : Mat (m + 1)) (j : ℕ) (hj : j < m) :
    (rowOf B).getD j 0 = B (Fin.last m) ⟨j, by omega⟩ := by
  rw [getD_eq (by rw [rowOf_length]; omega)]
  simp [rowOf, Fin.castSucc]

/-- The row of a connected mutation-finite extension passes the 3-vertex test. -/
lemma okNew_sound {m cR : ℕ} (hm : 2 ≤ m) {B : Mat (m + 1)} (hB : IsSkew B) (hc : QConn B)
    (hR : ∀ i j : Fin m, B i.castSucc j.castSucc = dec m cR i j) (hf : MutFinite B) :
    ∀ b < m, okNew m cR ((rowOf B).take b) ((rowOf B).getD b 0) = true := by
  have h2 := abs_le_two_of_mutFinite hB hc (by omega) hf
  intro b hb
  simp only [okNew, List.length_take, rowOf_length, Nat.min_eq_left hb.le]
  refine (allBelow_iff _ _).2 (fun a ha => ?_)
  rw [getD_eq (l := (rowOf B).take b) (i := a) (by simp [rowOf_length]; omega), List.getElem_take,
    ← getD_eq (d := 0) (by rw [rowOf_length]; omega), rowOf_getD B a (by omega), rowOf_getD B b hb]
  let g : Fin 3 ↪ Fin (m + 1) := ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, Fin.last m], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega⟩
  have hab : B ⟨a, by omega⟩ ⟨b, by omega⟩ = ent m cR a b := hR ⟨a, by omega⟩ ⟨b, hb⟩
  have hsk : B ⟨b, by omega⟩ (Fin.last m) = -B (Fin.last m) ⟨b, by omega⟩ := hB _ _
  have key : Conn3 (B ⟨a, by omega⟩ ⟨b, by omega⟩) (B ⟨b, by omega⟩ (Fin.last m))
      (B (Fin.last m) ⟨a, by omega⟩) → (B ⟨a, by omega⟩ ⟨b, by omega⟩, B ⟨b, by omega⟩ (Fin.last m),
      B (Fin.last m) ⟨a, by omega⟩) ∈ allowed3 := tri_allowed_of_mutFinite hB hf g
  rw [hab, hsk] at key
  refine triOK_of ?_ ?_ ?_ key
  · rw [← hab]; exact h2 _ _
  · rw [abs_neg]; exact h2 _ _
  · exact h2 _ _

/-- **Certified extensions.** If every chunk of the search is valid and the row of every connected
mutation-finite extension passes the test `ok`, every such extension of `dec m cR` by a last vertex is mutation
equivalent to one of the targets. -/
theorem ext_of_chunks {m cR d : ℕ} {targets : List ℕ} (hm : 2 ≤ m) (hd : d ≤ m)
    (hch : ∀ pre ∈ iter ok d [[]], ChunkGood ok m cR targets (m - d) pre)
    (B : Mat (m + 1)) (hB : IsSkew B) (hc : QConn B)
    (hR : ∀ i j : Fin m, B i.castSucc j.castSucc = dec m cR i j) (hf : MutFinite B)
    (hok : ∀ b < m, ok ((rowOf B).take b) ((rowOf B).getD b 0) = true) :
    ∃ cT ∈ targets, MutEquiv B (dec (m + 1) cT) := by
  have h2 := abs_le_two_of_mutFinite hB hc (by omega) hf
  set col : List ℤ := rowOf B with hcol
  have hlen : col.length = m := rowOf_length B
  have hget : ∀ j (hj : j < m), col.getD j 0 = B (Fin.last m) ⟨j, by omega⟩ := rowOf_getD B
  -- the row passes the search
  have hv : ∀ x ∈ col, x ∈ vals := by
    intro x hx
    rw [hcol, rowOf, List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    have := h2 (Fin.last m) j.castSucc
    rw [abs_le] at this
    simp only [vals, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have ht : ∀ b < col.length, ok (col.take b) (col.getD b 0) = true := by
    intro b hb; rw [hlen] at hb; exact hok b hb
  have hmem := iter_complete col hv ht m (by omega)
  rw [show col.take m = col by rw [← hlen, List.take_length]] at hmem
  obtain ⟨pre, hpre, hcolpre⟩ := iter_split hd hmem
  -- the row is nonzero
  have hnz : nz col = true := by
    obtain ⟨u, w, hu, hw, huw⟩ := exists_edge_out hc (fun x => x ≠ Fin.last m) (a := 0) (b := Fin.last m)
      (by simp [Fin.ext_iff]; omega) (by simp)
    simp only [ne_eq, not_not] at hw hu
    subst hw
    have hu' : u.1 < m := by have := u.2; have : u.1 ≠ m := fun h => hu (Fin.ext h); omega
    simp only [nz, List.any_eq_true, bne_iff_ne]
    refine ⟨col.getD u.1 0, ?_, ?_⟩
    · rw [getD_eq (by omega)]; exact List.getElem_mem _
    · rw [hget u.1 hu', ← neg_ne_zero, ← hB]; exact huw
  have hcb : ∀ i, -2 ≤ col.getD i 0 ∧ col.getD i 0 ≤ 2 := by
    intro i
    by_cases hi : i < col.length
    · have := hv (col.getD i 0) (by rw [getD_eq hi]; exact List.getElem_mem _)
      simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · rw [getD_of_le (by omega)]; omega
  -- `B` is the decoded extension
  have hBdec : B = dec (m + 1) (extCode m cR col) := by
    have hfl : ∀ i < m + 1, ∀ j < m + 1, (fun i j =>
        if i < m then (if j < m then fld m cR i j else (2 - col.getD i 0).toNat)
        else (if j < m then (col.getD j 0 + 2).toNat else 2)) i j < 8 := by
      intro i _ j _
      simp only
      split_ifs
      · exact lt_of_le_of_lt (fld_le _ _ _ _) (by norm_num)
      all_goals (have := hcb i; have := hcb j; omega)
    funext i j
    simp only [dec]
    unfold extCode
    rw [ent, fld_encode _ _ hfl i.2 j.2]
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m <;> simp only [hi, hj, if_true, if_false]
    · have := hR ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Fin.castSucc_mk, Fin.eta] at this
      rw [this]; rfl
    · have hj' : j = Fin.last m := Fin.ext (by simp; omega)
      have := h2 (Fin.last m) i
      rw [hget i hi, hj', hB]
      have e : (⟨i.1, by omega⟩ : Fin (m + 1)) = i := rfl
      rw [e]; rw [abs_le] at this; omega
    · have hi' : i = Fin.last m := Fin.ext (by simp; omega)
      have := h2 (Fin.last m) j
      rw [hget j hj, hi']
      have e : (⟨j.1, by omega⟩ : Fin (m + 1)) = j := rfl
      rw [e]; rw [abs_le] at this; omega
    · have hi' : i = Fin.last m := Fin.ext (by simp; omega)
      have hj' : j = Fin.last m := Fin.ext (by simp; omega)
      subst hi' hj'
      have := hB (Fin.last m) (Fin.last m); simp; omega
  rcases hch pre hpre col hcolpre hnz with ⟨ks', i, j, hbig⟩ | ⟨cT, hcT, heq⟩
  · rw [← hBdec] at hbig
    have := (fest_thm_2_6 B hB hc (by omega)).1 hf ks' i j
    omega
  · exact ⟨cT, hcT, hBdec ▸ heq⟩

/-- `ext_of_chunks` for the 3-vertex test. -/
theorem ext3_of_chunks {m cR d : ℕ} {targets : List ℕ} (hm : 2 ≤ m) (hd : d ≤ m)
    (hch : ∀ pre ∈ iter (okNew m cR) d [[]], ChunkGood (okNew m cR) m cR targets (m - d) pre)
    (B : Mat (m + 1)) (hB : IsSkew B) (hc : QConn B)
    (hR : ∀ i j : Fin m, B i.castSucc j.castSucc = dec m cR i j) (hf : MutFinite B) :
    ∃ cT ∈ targets, MutEquiv B (dec (m + 1) cT) :=
  ext_of_chunks hm hd hch B hB hc hR hf (okNew_sound hm hB hc hR hf)

end QuiverMutation.FeST.Enum
