import QuiverMutation.SmallCancel.Band.Basic

/-!
# The band count, part 2: corridor faces of the `t,s`-relators

`docs/collatz/BAND-BLUEPRINT.md`, §8. Every rotation of a `t`- or `s`-relator (or its inverse) that starts with a
stable letter `σ` reads `σ · Ya · σ⁻¹ · Yb`. Here `Ya` is a letter of the side generators `(a^M, p, b_c)` and
`Yb⁻¹` is the same letter of `(a^{M'}, p, b_{c'})`, with `(M, c, M', c')` fixed by `σ`. This is checked by `decide`
on the explicit relators (`face_table`). Consequently a whole corridor has sides
`valB sideA = evalW (sideGen M c) w` and `valB sideB = (evalW (sideGen M' c') w)⁻¹`, with `|w|` the number of faces
(`corridor_sides`).
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem

/-- The charged `c`-free relators. -/
def tsRels : List (Word 6) := ternRels.filter fun r => charged r && !isCRel r

/-- All rotations. -/
def allRots (r : Word 6) : List (Word 6) := (List.range r.length).map (r.rotate ·)

/-- The side generator words `a^M`, `p`, `b_c = a^c b a^{-c}`. -/
def genW (M c : ℕ) : Fin 3 → Word 6 :=
  ![List.replicate M (0, true), [(5, true)], List.replicate c (0, true) ++ (1, true) :: List.replicate c (0, false)]

/-- A signed side letter. -/
def sgnW (w : Word 6) (ε : Bool) : Word 6 := if ε then w else rinv finv w

/-- The data of a stable letter. -/
def dat (σ : Fin 6 × Bool) : ℕ × ℕ × ℕ × ℕ :=
  if σ.1 = 2 then (if σ.2 then (1, 0, 2, 0) else (2, 0, 1, 0)) else (if σ.2 then (6, 4, 2, 1) else (2, 1, 6, 4))

/-- The entry of the table for a face read from `σ`. -/
def TabOK (σ : Fin 6 × Bool) (Ya : Word 6) (σ' : Fin 6 × Bool) (Yb : Word 6) : Prop :=
  σ' = finv σ ∧ ∃ j : Fin 3, ∃ ε : Bool, Ya = sgnW (genW (dat σ).1 (dat σ).2.1 j) ε ∧
    Yb = rinv finv (sgnW (genW (dat σ).2.2.1 (dat σ).2.2.2 j) ε)

instance (σ : Fin 6 × Bool) (Ya : Word 6) (σ' : Fin 6 × Bool) (Yb : Word 6) : Decidable (TabOK σ Ya σ' Yb) := by
  unfold TabOK; infer_instance

/-- Split a face read from its first letter at the next stable letter. -/
def splitFace (l : Word 6) : Option (Fin 6 × Bool × Word 6 × (Fin 6 × Bool) × Word 6) :=
  match l with
  | [] => none
  | σ :: rest =>
    match rest.dropWhile (fun q => !stTS q) with
    | [] => none
    | σ' :: Yb => some (σ.1, σ.2, rest.takeWhile (fun q => !stTS q), σ', Yb)

/-- The table condition for a face read from its first letter. -/
def faceOK (l : Word 6) : Prop :=
  match splitFace l with
  | none => False
  | some (j, b, Ya, σ', Yb) => TabOK (j, b) Ya σ' Yb

instance (l : Word 6) : Decidable (faceOK l) := by
  unfold faceOK; split <;> infer_instance

/-- **The face table**, checked by the kernel. -/
theorem face_table : ∀ r ∈ tsRels, ∀ l ∈ allRots r ++ allRots (rinv finv r), stTS (l.headD (0, true)) = true →
    faceOK l := by
  decide +kernel

theorem tsRels_count : ∀ r ∈ tsRels, r.countP stTS = 2 := by decide +kernel

theorem mem_allRots {r l : Word 6} (h : l.IsRotated r) (hl : l ≠ []) : l ∈ allRots r := by
  obtain ⟨m, hm⟩ := h.symm
  have hr : r ≠ [] := by rintro rfl; simp at hm; exact hl hm
  simp only [allRots, List.mem_map, List.mem_range]
  refine ⟨m % r.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hr), ?_⟩
  rw [List.rotate_mod, hm]

theorem takeWhile_split : ∀ (Ya : Word 6) (σ' : Fin 6 × Bool) (Yb : Word 6), (∀ a ∈ Ya, stTS a = false) →
    stTS σ' = true → (Ya ++ σ' :: Yb).takeWhile (fun q => !stTS q) = Ya ∧
      (Ya ++ σ' :: Yb).dropWhile (fun q => !stTS q) = σ' :: Yb
  | [], σ', Yb, _, h => by simp [h]
  | y :: Ya, σ', Yb, h0, h => by
    have hy : stTS y = false := h0 y List.mem_cons_self
    have := takeWhile_split Ya σ' Yb (fun a ha => h0 a (List.mem_cons_of_mem _ ha)) h
    simp [hy, this.1, this.2]

/-- **The structure of a corridor face.** -/
theorem face_struct {r : Word 6} (hr : r ∈ tsRels) {σ σ' : Fin 6 × Bool} {Ya Yb : Word 6}
    (hrot : (σ :: (Ya ++ σ' :: Yb)).IsRotated r ∨ (σ :: (Ya ++ σ' :: Yb)).IsRotated (rinv finv r))
    (hσ : stTS σ = true) (ha : Ya.countP stTS = 0) (hb : Yb.countP stTS = 0) :
    TabOK σ Ya σ' Yb := by
  have hσ' : stTS σ' = true := by
    have hc : (σ :: (Ya ++ σ' :: Yb)).countP stTS = 2 := by
      rcases hrot with h | h
      · rw [countP_rotated h]; exact tsRels_count r hr
      · rw [countP_rotated h, countP_rinv stTS_finv]; exact tsRels_count r hr
    simp only [List.countP_cons, List.countP_append, ha, hb, hσ, if_true] at hc
    by_contra hn
    simp [hn] at hc
  have hmem : σ :: (Ya ++ σ' :: Yb) ∈ allRots r ++ allRots (rinv finv r) := by
    rcases hrot with h | h
    · exact List.mem_append_left _ (mem_allRots h (List.cons_ne_nil _ _))
    · exact List.mem_append_right _ (mem_allRots h (List.cons_ne_nil _ _))
  have hok := face_table r hr _ hmem (by simpa using hσ)
  have ha' : ∀ a ∈ Ya, stTS a = false := fun a hm => by
    by_contra hc
    have := List.countP_pos_iff.2 ⟨a, hm, by simpa using hc⟩
    omega
  obtain ⟨h1, h2⟩ := takeWhile_split Ya σ' Yb ha' hσ'
  simp only [faceOK, splitFace, h1, h2] at hok
  exact hok

/-! ### `B3`-values of the sides -/

theorem valB_rinv (w : Word 6) : valB (rinv finv w) = (valB w)⁻¹ := by
  induction w with
  | nil => simp [valB, rinv]
  | cons q w ih =>
    rw [show rinv finv (q :: w) = rinv finv w ++ [finv q] by simp [rinv]]
    rw [valB_append, ih]
    rcases q with ⟨j, b⟩
    cases b <;> simp [valB, finv]

theorem valB_sgnW (w : Word 6) (ε : Bool) : valB (sgnW w ε) = if ε then valB w else (valB w)⁻¹ := by
  cases ε <;> simp [sgnW, valB_rinv]

theorem valB_replicate (M : ℕ) (b : Bool) :
    valB (List.replicate M (0, b)) = if b then A3 ^ M else (A3 ^ M)⁻¹ := by
  induction M with
  | zero => cases b <;> simp [valB]
  | succ M ih =>
    rw [List.replicate_succ]
    show valB ([(0, b)] ++ List.replicate M (0, b)) = _
    rw [valB_append, ih]
    cases b <;> simp [valB, vB, pow_succ', mul_inv_rev] <;> group

theorem valB_genW (M c : ℕ) (j : Fin 3) : valB (genW M c j) = sideGen (M : ℤ) (c : ℤ) j := by
  fin_cases j
  · show valB (List.replicate M (0, true)) = A3 ^ (M : ℤ)
    rw [valB_replicate]; simp
  · show valB [(5, true)] = P3
    simp [valB, vB]
  · show valB (List.replicate c (0, true) ++ (1, true) :: List.replicate c (0, false)) = bb3 (cΓ (c : ℤ))
    rw [valB_append]
    show valB (List.replicate c (0, true)) * valB ([((1 : Fin 6), true)] ++ List.replicate c ((0 : Fin 6), false)) = _
    rw [valB_append, valB_replicate, valB_replicate, bb3_aΓ_pow]
    simp [valB, vB, mul_assoc]

theorem evalW_single (f : Fin 3 → B3) (j : Fin 3) (ε : Bool) :
    evalW f [(j, ε)] = if ε then f j else (f j)⁻¹ := by
  cases ε <;> simp

/-- **The sides of a corridor of `t,s`-faces.** -/
theorem corridor_sides {x x' : Fin 6 × Bool} (hx : stTS x = true) :
    ∀ (sides : List (Side (Fin 6))), SChain (finv x) sides x' →
      (∀ q ∈ sides, (∃ r ∈ tsRels, (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)).IsRotated r ∨
          (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)).IsRotated (rinv finv r)) ∧
        q.2.1.countP stTS = 0 ∧ q.2.2.2.1.countP stTS = 0) →
      x' = finv x ∧ ∃ w : List (Fin 3 × Bool), w.length = sides.length ∧
        valB (sideA sides) = evalW (sideGen ((dat (finv x)).1 : ℤ) ((dat (finv x)).2.1 : ℤ)) w ∧
        valB (sideB sides) = (evalW (sideGen ((dat (finv x)).2.2.1 : ℤ) ((dat (finv x)).2.2.2 : ℤ)) w)⁻¹
  | [], h, _ => by
    simp only [SChain] at h
    exact ⟨h, [], rfl, by simp [sideA, valB], by simp [sideB, valB]⟩
  | q :: l, h, hF => by
    obtain ⟨hq, hl⟩ := h
    obtain ⟨⟨r, hr, hrot⟩, ha, hb⟩ := hF q List.mem_cons_self
    have hσ : stTS q.1 = true := by rw [hq, stTS_finv]; exact hx
    obtain ⟨hσ', j, ε, hYa, hYb⟩ := face_struct hr hrot hσ ha hb
    rw [hq] at hσ' hYa hYb
    have hx2 : finv q.2.2.1 = finv x := by rw [hσ', finv_finv]
    rw [hx2] at hl
    obtain ⟨hx', w, hw, hA, hB⟩ := corridor_sides hx l hl (fun q' hq' => hF q' (List.mem_cons_of_mem _ hq'))
    refine ⟨hx', (j, ε) :: w, by simp [hw], ?_, ?_⟩
    · rw [sideA_cons, valB_append, hA, hYa, valB_sgnW, valB_genW, evalW_cons]
      cases ε <;> simp
    · rw [sideB_cons, valB_append, hB, hYb, valB_rinv, valB_sgnW, valB_genW, evalW_cons]
      cases ε <;> simp [mul_inv_rev]

end SmallCancel.Band
