import QuiverMutation.SignCoherence.Block

/-!
# Checkpoints and block letters (sign-coherence counterexample, S1)

`docs/sign-coherence/ESC-COUNTEREXAMPLE-PROOF.md`, Steps 1–2. Vertices are `(P, i, s, e) ∈ Fin 2⁴` (panel, block,
`σ = sg s`, `ε = sg e`), numbered `8P + 4i + 2s + e`, and the frozen vertices `16 + g`. The **checkpoint**
`ckM X π y : Mat 18` has
* within a panel: `ε η · π_P · E_{iσ, jτ}`, `E_{1σ,2τ} = H_{στ}`, `E_{2τ,1σ} = −H_{στ}`, `H = [[8,4],[4,8]]`;
* between panels: `σ τ · X_{ij}` (left to right);
* frozen rows `sg g · σ · y_j` on the left panel, `0` on the right panel.

**`letter_step`**: mutating the four vertices of block `(P, i)` gives the checkpoint with `X ↦ R_i X` (left) or
`X ↦ X R_iᵀ` (right), `π_P ↦ −π_P`, and `y ↦ R_i y` (left) or `y` (right).
-/

namespace SignCoherence

open QuiverMutation Tang Matrix

/-! ### Indices -/

/-- Mutable vertices `(P, i, s, e)`. -/
abbrev MI := Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- All vertices. -/
abbrev JI := MI ⊕ Fin 2

def enc16 (a : MI) : Fin 16 :=
  ⟨8 * a.1.val + 4 * a.2.1.val + 2 * a.2.2.1.val + a.2.2.2.val, by
    have := a.1.2; have := a.2.1.2; have := a.2.2.1.2; have := a.2.2.2.2; omega⟩

def dec16 (t : Fin 16) : MI :=
  (⟨t.val / 8, by omega⟩, ⟨t.val / 4 % 2, by omega⟩, ⟨t.val / 2 % 2, by omega⟩, ⟨t.val % 2, by omega⟩)

theorem dec16_enc16 (a : MI) : dec16 (enc16 a) = a := by revert a; decide

theorem enc16_dec16 (t : Fin 16) : enc16 (dec16 t) = t := by revert t; decide

/-- The numbering of all vertices. -/
def idx : JI → Fin 18
  | Sum.inl a => Fin.castLE (by norm_num) (enc16 a)
  | Sum.inr g => ⟨16 + g.val, by have := g.2; omega⟩

def dex (x : Fin 18) : JI :=
  if h : x.val < 16 then Sum.inl (dec16 ⟨x.val, h⟩) else Sum.inr ⟨x.val - 16, by omega⟩

theorem dex_idx (α : JI) : dex (idx α) = α := by revert α; decide

theorem idx_dex (x : Fin 18) : idx (dex x) = x := by revert x; decide

theorem idx_injective : Function.Injective idx := fun a b h => by
  rw [← dex_idx a, h, dex_idx]

/-! ### The checkpoint matrix -/

/-- `H = [[8,4],[4,8]]`. -/
def Hm (s t : Fin 2) : ℤ := if s = t then 8 else 4

/-- `E_{iσ, jτ}` for `j ≠ i`. -/
def Em (i s t : Fin 2) : ℤ := if i = 0 then Hm s t else -Hm s t

@[simp] theorem Em_zero (s t : Fin 2) : Em 0 s t = Hm s t := rfl
@[simp] theorem Em_one (s t : Fin 2) : Em 1 s t = -Hm s t := rfl

/-- Mutable–mutable entries. -/
def mm (X : Matrix (Fin 2) (Fin 2) ℤ) (π : Fin 2 → ℤ) : MI → MI → ℤ
  | (P, i, s, e), (Q, j, t, f) =>
    if P = Q then (if i = j then 0 else sg e * sg f * π P * Em i s t)
    else if P = 0 then sg s * sg t * X i j else -(sg s * sg t * X j i)

/-- All entries. -/
def ckE (X : Matrix (Fin 2) (Fin 2) ℤ) (π y : Fin 2 → ℤ) : JI → JI → ℤ
  | Sum.inl a, Sum.inl b => mm X π a b
  | Sum.inr g, Sum.inl (Q, j, t, _) => sg g * (if Q = 0 then sg t * y j else 0)
  | Sum.inl (P, i, s, _), Sum.inr g => -(sg g * (if P = 0 then sg s * y i else 0))
  | Sum.inr _, Sum.inr _ => 0

/-- **The checkpoint matrix.** -/
def ckM (X : Matrix (Fin 2) (Fin 2) ℤ) (π y : Fin 2 → ℤ) : Mat 18 := fun x z => ckE X π y (dex x) (dex z)

variable (X : Matrix (Fin 2) (Fin 2) ℤ) (π y : Fin 2 → ℤ)

@[simp] theorem ckM_idx (α β : JI) : ckM X π y (idx α) (idx β) = ckE X π y α β := by
  simp [ckM, dex_idx]

/-! ### Blocks -/

/-- The four vertices of block `(P, i)`, in the order `(+,+), (+,−), (−,+), (−,−)`. -/
def blkL (P i : Fin 2) : List (Fin 18) :=
  ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Fin 2 × Fin 2)).map fun se => idx (Sum.inl (P, i, se.1, se.2))

/-- Membership in block `(P, i)`. -/
def inBlk (P i : Fin 2) : JI → Prop
  | Sum.inl (Q, j, _, _) => Q = P ∧ j = i
  | Sum.inr _ => False

instance (P i : Fin 2) (α : JI) : Decidable (inBlk P i α) := by
  rcases α with ⟨Q, j, _, _⟩ | g <;> unfold inBlk <;> infer_instance

theorem mem_blkL (P i : Fin 2) (α : JI) : idx α ∈ blkL P i ↔ inBlk P i α := by
  constructor
  · intro h
    simp only [blkL, List.mem_map] at h
    obtain ⟨⟨s, e⟩, -, he⟩ := h
    rw [← idx_injective he]
    exact ⟨rfl, rfl⟩
  · intro h
    rcases α with ⟨Q, j, s, e⟩ | g
    · obtain ⟨rfl, rfl⟩ := h
      simp only [blkL, List.mem_map]
      exact ⟨(s, e), by fin_cases s <;> fin_cases e <;> simp, rfl⟩
    · exact h.elim

theorem blkL_nodup (P i : Fin 2) : (blkL P i).Nodup := by
  refine List.Nodup.map (fun a b h => ?_) (by decide)
  have := idx_injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at this
  exact Prod.ext this.2.2.1 this.2.2.2

theorem ckM_blk_zero (P i : Fin 2) : ∀ a ∈ blkL P i, ∀ b ∈ blkL P i, ckM X π y a b = 0 := by
  intro a ha b hb
  simp only [blkL, List.mem_map] at ha hb
  obtain ⟨⟨s, e⟩, -, rfl⟩ := ha
  obtain ⟨⟨t, f⟩, -, rfl⟩ := hb
  simp [ckE, mm]

theorem sum_blkL (P i : Fin 2) (f : Fin 18 → ℤ) :
    ((blkL P i).map f).sum = ∑ s, ∑ e, f (idx (Sum.inl (P, i, s, e))) := by
  simp [blkL, Fin.sum_univ_two, add_assoc]

/-- **The entries after a block letter.** -/
theorem mut_blk_entry (P i : Fin 2) (α β : JI) :
    mutateSeq (blkL P i) (ckM X π y) (idx α) (idx β) =
      if inBlk P i α ∨ inBlk P i β then -ckE X π y α β
      else ckE X π y α β + ∑ s, ∑ e, corr (ckE X π y α (Sum.inl (P, i, s, e))) (ckE X π y (Sum.inl (P, i, s, e)) β) := by
  rw [mutateSeq_indep _ _ (blkL_nodup P i) (ckM_blk_zero X π y P i), sum_blkL]
  simp only [mem_blkL, ckM_idx]

/-! ### The corrections -/

/-- Same panel, other block: the row/column depends on `ε` through its sign. -/
def isE (P i : Fin 2) : JI → Prop
  | Sum.inl (Q, j, _, _) => Q = P ∧ j ≠ i
  | Sum.inr _ => False

instance (P i : Fin 2) (α : JI) : Decidable (isE P i α) := by
  rcases α with ⟨Q, j, _, _⟩ | g <;> unfold isE <;> infer_instance

/-- The `σ`-sign of a vertex (`0` for frozen ones). -/
def tsg : JI → ℤ
  | Sum.inl (_, _, t, _) => sg t
  | Sum.inr _ => 0

theorem row_E {P i : Fin 2} {α : JI} (h : isE P i α) (s e : Fin 2) :
    ckE X π y α (Sum.inl (P, i, s, e)) = sg e * ckE X π y α (Sum.inl (P, i, s, 0)) := by
  rcases α with ⟨Q, j, t, f⟩ | g
  · obtain ⟨rfl, hj⟩ := h
    simp only [ckE, mm, if_true, if_neg hj, sg_zero]; ring
  · exact h.elim

theorem col_E {P i : Fin 2} {β : JI} (h : isE P i β) (s e : Fin 2) :
    ckE X π y (Sum.inl (P, i, s, e)) β = sg e * ckE X π y (Sum.inl (P, i, s, 0)) β := by
  rcases β with ⟨Q, j, t, f⟩ | g
  · obtain ⟨rfl, hj⟩ := h
    simp only [ckE, mm, if_true, if_neg (Ne.symm hj), sg_zero]; ring
  · exact h.elim

theorem row_S {P i : Fin 2} {α : JI} (h : ¬ isE P i α) (h' : ¬ inBlk P i α) (s e : Fin 2) :
    ckE X π y α (Sum.inl (P, i, s, e)) = sg s * ckE X π y α (Sum.inl (P, i, 0, 0)) := by
  rcases α with ⟨Q, j, t, f⟩ | g
  · by_cases hQ : Q = P
    · subst hQ
      by_cases hj : j = i
      · exact absurd ⟨rfl, hj⟩ h'
      · exact absurd ⟨rfl, hj⟩ h
    · simp only [ckE, mm, if_neg hQ, sg_zero]; split_ifs <;> ring
  · simp only [ckE, sg_zero]; split_ifs <;> ring

theorem col_S {P i : Fin 2} {β : JI} (h : ¬ isE P i β) (h' : ¬ inBlk P i β) (s e : Fin 2) :
    ckE X π y (Sum.inl (P, i, s, e)) β = sg s * ckE X π y (Sum.inl (P, i, 0, 0)) β := by
  rcases β with ⟨Q, j, t, f⟩ | g
  · by_cases hQ : Q = P
    · subst hQ
      by_cases hj : j = i
      · exact absurd ⟨rfl, hj⟩ h'
      · exact absurd ⟨rfl, hj⟩ h
    · simp only [ckE, mm, if_neg (Ne.symm hQ), sg_zero]; split_ifs <;> ring
  · simp only [ckE, sg_zero]; split_ifs <;> ring

theorem Hm_abs (s t : Fin 2) : |Hm s t| = Hm s t := by
  unfold Hm; split_ifs <;> norm_num

theorem abs_Em (i s t : Fin 2) : |Em i s t| = Hm s t := by
  unfold Em; split_ifs <;> simp [Hm_abs]

theorem row_diff (hπ : ∀ Q, |π Q| = 1) {P i : Fin 2} {α : JI} (h : isE P i α) :
    |ckE X π y α (Sum.inl (P, i, 0, 0))| - |ckE X π y α (Sum.inl (P, i, 1, 0))| = 4 * tsg α := by
  rcases α with ⟨Q, j, t, f⟩ | g
  · obtain ⟨rfl, hj⟩ := h
    simp only [ckE, mm, if_true, if_neg hj, abs_mul, abs_sg, hπ, abs_Em, one_mul, tsg]
    fin_cases t <;> simp [Hm]
  · exact h.elim

theorem col_diff (hπ : ∀ Q, |π Q| = 1) {P i : Fin 2} {β : JI} (h : isE P i β) :
    |ckE X π y (Sum.inl (P, i, 0, 0)) β| - |ckE X π y (Sum.inl (P, i, 1, 0)) β| = 4 * tsg β := by
  rcases β with ⟨Q, j, t, f⟩ | g
  · obtain ⟨rfl, hj⟩ := h
    simp only [ckE, mm, if_true, if_neg (Ne.symm hj), abs_mul, abs_sg, hπ, abs_Em, one_mul, tsg]
    fin_cases t <;> simp [Hm]
  · exact h.elim

/-- **The four corrections of a block letter**, by the type of the row and the column. -/
theorem corr_dispatch (hπ : ∀ Q, |π Q| = 1) {P i : Fin 2} {α β : JI} (hα : ¬ inBlk P i α)
    (hβ : ¬ inBlk P i β) :
    ∑ s, ∑ e, corr (ckE X π y α (Sum.inl (P, i, s, e))) (ckE X π y (Sum.inl (P, i, s, e)) β) =
      if isE P i α then (if isE P i β then 0 else ckE X π y (Sum.inl (P, i, 0, 0)) β * (4 * tsg α))
      else (if isE P i β then ckE X π y α (Sum.inl (P, i, 0, 0)) * (4 * tsg β) else 0) := by
  split_ifs with h1 h2 h2
  · exact prof_ee _ _ (row_E X π y h1) (col_E X π y h2)
  · rw [prof_es _ _ (row_E X π y h1) (col_S X π y h2 hβ), row_diff X π y hπ h1]
  · rw [prof_se _ _ (row_S X π y h1 hα) (col_E X π y h2), col_diff X π y hπ h2]
  · exact prof_ss _ _ (row_S X π y h1 hα) (col_S X π y h2 hβ)

/-! ### Block letters -/

/-- `R₁ = [[−1,0],[4,1]]`, `R₂ = [[1,4],[0,−1]]`. -/
def Rm (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ := if i = 0 then !![-1, 0; 4, 1] else !![1, 4; 0, -1]

/-- The coupling after block letter `(P, i)`. -/
def stepX (P i : Fin 2) (X : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if P = 0 then Rm i * X else X * (Rm i)ᵀ

/-- The panel signs after block letter `(P, i)`. -/
def stepπ (P : Fin 2) (π : Fin 2 → ℤ) : Fin 2 → ℤ := fun Q => if Q = P then -π Q else π Q

/-- The frozen data after block letter `(P, i)`. -/
def stepy (P i : Fin 2) (y : Fin 2 → ℤ) : Fin 2 → ℤ := if P = 0 then Rm i *ᵥ y else y

theorem stepπ_abs {π : Fin 2 → ℤ} (hπ : ∀ Q, |π Q| = 1) (P : Fin 2) : ∀ Q, |stepπ P π Q| = 1 := by
  intro Q; unfold stepπ; split_ifs <;> simp [hπ]

end SignCoherence
