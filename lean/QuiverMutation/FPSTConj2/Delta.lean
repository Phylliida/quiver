import QuiverMutation.FPSTConj2.BraidMonoid

/-!
# `K(b)`: the two bipartite words of the half twist are equal in the positive braid monoid

`alt b q n = P_q P_{q+1} ⋯ P_{q+n-1}` (`FPSTConj/Lissajous.lean`), where `P_q` is the product of the generators
`σ_l`, `l ∈ [1, b-1]`, `l ≡ q (mod 2)`. We prove `alt b q b = alt b q' b` in `B_b⁺` for all `q, q'`
(`alt_braidEq`; PROOF.md Lemma 3.3), by an explicit chain of commutations and braid moves, without Matsumoto's
theorem.

Picture the letters of `alt (n+1) p (n+1)` as the black cells `(t, l)` (`t ≤ n` the block, `l ∈ [1, n]` the level,
`l ≡ p + t`) of a checkerboard, read column by column (`grid`). All cells lie on antidiagonals `t + l ≡ p`; one
antidiagonal `t + l = k₀` (`k₀ ∈ {n, n+1}`) is full and reads `σ_n σ_{n-1} ⋯ σ_1` (`dseg 1 n`).
1. Commutations move the cells below this antidiagonal to the front and those above it to the back.
2. `dseg 1 n · σ_l = σ_{l-1} · dseg 1 n` for `2 ≤ l ≤ n` (two commutation blocks and one braid move), so the
   cells above move in front of the run, each one level and one column lower (`push`).
3. Commutations reassemble the cells into the checkerboard with `n - 1` levels and `n` columns.
Hence `alt (n+1) p (n+1) = alt n p n · σ_n ⋯ σ_1` (`grid_step`), and by induction both words equal
`stair n = (σ_1)(σ_2 σ_1) ⋯ (σ_n ⋯ σ_1)`, whatever the parity `p`.
-/

namespace QuiverMutation.FPSTConj

/-! ### Descending runs -/

/-- The descending run `[lo + len - 1, …, lo + 1, lo]`. -/
def dseg (lo len : ℕ) : List ℕ := ((List.range len).map (lo + ·)).reverse

lemma mem_dseg {lo len x : ℕ} : x ∈ dseg lo len ↔ lo ≤ x ∧ x < lo + len := by
  simp only [dseg, List.mem_reverse, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩; omega
  · intro h; exact ⟨x - lo, by omega, by omega⟩

lemma dseg_add (lo a b : ℕ) : dseg lo (a + b) = dseg (lo + a) b ++ dseg lo a := by
  simp only [dseg, List.range_add, List.map_append, List.map_map, List.reverse_append]
  congr 3
  funext x; simp only [Function.comp]; omega

lemma dseg_two (lo : ℕ) : dseg lo 2 = [lo + 1, lo] := by simp [dseg, List.range_succ]

/-- `σ_n ⋯ σ_1 · σ_x = σ_{x-1} · σ_n ⋯ σ_1` for `2 ≤ x ≤ n`. -/
lemma push_one {n x : ℕ} (h1 : 2 ≤ x) (h2 : x ≤ n) : BraidEq (dseg 1 n ++ [x]) ((x - 1) :: dseg 1 n) := by
  obtain ⟨j, rfl⟩ : ∃ j, x = j + 1 := ⟨x - 1, by omega⟩
  have hd : dseg 1 n = dseg (j + 2) (n - j - 1) ++ [j + 1, j] ++ dseg 1 (j - 1) := by
    have e1 := dseg_add 1 (j - 1 + 2) (n - j - 1)
    have e2 := dseg_add 1 (j - 1) 2
    rw [show j - 1 + 2 + (n - j - 1) = n by omega, show 1 + (j - 1 + 2) = j + 2 by omega] at e1
    rw [show 1 + (j - 1) = j by omega, dseg_two] at e2
    rw [e1, e2, List.append_assoc]
  rw [hd, show j + 1 - 1 = j by omega]
  generalize hA : dseg (j + 2) (n - j - 1) = A
  generalize hC : dseg 1 (j - 1) = C
  have hAm : ∀ a ∈ A, j + 2 ≤ a := fun a ha => by rw [← hA, mem_dseg] at ha; omega
  have hCm : ∀ c ∈ C, c + 2 ≤ j + 1 := fun c hc => by rw [← hC, mem_dseg] at hc; omega
  have s1 : BraidEq (C ++ [j + 1]) ([j + 1] ++ C) := BraidEq.comm_block _ _ (by
    intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; have := hCm a ha; unfold Far; omega)
  have s2 : BraidEq [j + 1, j, j + 1] [j, j + 1, j] :=
    (BraidEq.of_rel (by simpa using BRel.braid [] [] j)).symm
  have s3 : BraidEq (A ++ [j]) ([j] ++ A) := BraidEq.comm_block _ _ (by
    intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; have := hAm a ha; unfold Far; omega)
  have t1 := BraidEq.ctx s1 (A ++ [j + 1, j]) []
  have t2 := BraidEq.ctx s2 A C
  have t3 := BraidEq.ctx s3 [] ([j + 1, j] ++ C)
  simp only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append, List.singleton_append]
    at t1 t2 t3 ⊢
  exact t1.trans (t2.trans t3)

/-- Pushing a block of letters in `[2, n]` through `σ_n ⋯ σ_1` lowers each by one. -/
lemma push (n : ℕ) (L : List ℕ) (hL : ∀ x ∈ L, 2 ≤ x ∧ x ≤ n) :
    BraidEq (dseg 1 n ++ L) (L.map (· - 1) ++ dseg 1 n) := by
  induction L with
  | nil => simpa using BraidEq.refl _
  | cons x L ih =>
    have hx := hL x (by simp)
    have h1 := BraidEq.ctx (push_one hx.1 hx.2) [] L
    have h2 := BraidEq.cons (x - 1) (ih (fun y hy => hL y (by simp [hy])))
    simp only [List.nil_append, List.append_assoc, List.singleton_append, List.cons_append] at h1
    simpa using h1.trans h2

/-! ### The checkerboard -/

lemma mem_P_iff {q b l : ℕ} : l ∈ P q b ↔ 1 ≤ l ∧ l + 1 ≤ b ∧ l % 2 = q % 2 := by
  unfold P; simp only [List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h⟩; omega
  · intro h; exact ⟨⟨l - 1, by omega, by omega⟩, h.2.2⟩

/-- The black cells `(t, l)` (`t < m`, `l ∈ [1, n]`, `l ≡ p + t`) in column order. -/
def grid (n p m : ℕ) : List (ℕ × ℕ) := (List.range m).flatMap (fun t => (P (p + t) (n + 1)).map (fun l => (t, l)))

lemma mem_grid {n p m : ℕ} {c : ℕ × ℕ} :
    c ∈ grid n p m ↔ c.1 < m ∧ 1 ≤ c.2 ∧ c.2 ≤ n ∧ c.2 % 2 = (p + c.1) % 2 := by
  obtain ⟨t, l⟩ := c
  simp only [grid, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, mem_P_iff]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · intro h; exact ⟨t, h.1, l, by omega, rfl, rfl⟩

lemma grid_map (n p m : ℕ) : (grid n p m).map Prod.snd = alt (n + 1) p m := by
  simp only [grid, alt, List.map_flatMap, List.map_map]
  congr 1; funext t; simp [Function.comp]

/-- Column order. -/
def ColLt (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2)

lemma grid_pairwise (n p m : ℕ) : (grid n p m).Pairwise ColLt := by
  unfold grid
  rw [List.pairwise_flatMap]
  refine ⟨fun t _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (P_pairwise _ _).imp (fun h => Or.inr ⟨rfl, by simp only; omega⟩)
  · exact List.pairwise_lt_range.imp (fun {a b} h x hx y hy => by
      simp only [List.mem_map] at hx hy
      obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
      exact Or.inl h)

lemma nodup_of_colLt {l : List (ℕ × ℕ)} (h : l.Pairwise ColLt) : l.Nodup :=
  h.imp (fun {x y} h' hxy => by subst hxy; unfold ColLt at h'; omega)

lemma grid_nodup (n p m : ℕ) : (grid n p m).Nodup := nodup_of_colLt (grid_pairwise n p m)

/-! ### One induction step -/

section step

variable (n p k0 : ℕ)

/-- Cells strictly below the antidiagonal `t + l = k₀`. -/
def below : List (ℕ × ℕ) := (grid (n + 1) p (n + 2)).filter (fun c => c.1 + c.2 < k0)

/-- Cells strictly above the antidiagonal `t + l = k₀`. -/
def above : List (ℕ × ℕ) := (grid (n + 1) p (n + 2)).filter (fun c => k0 < c.1 + c.2)

/-- The full antidiagonal `t + l = k₀`, from level `n + 1` down to level `1`. -/
def diag : List (ℕ × ℕ) := (dseg 1 (n + 1)).map (fun l => (k0 - l, l))

/-- One column and one level lower. -/
def sh (c : ℕ × ℕ) : ℕ × ℕ := (c.1 - 1, c.2 - 1)

variable {n p k0}

lemma mem_below {c : ℕ × ℕ} : c ∈ below n p k0 ↔ c ∈ grid (n + 1) p (n + 2) ∧ c.1 + c.2 < k0 := by
  simp [below]

lemma mem_above {c : ℕ × ℕ} : c ∈ above n p k0 ↔ c ∈ grid (n + 1) p (n + 2) ∧ k0 < c.1 + c.2 := by
  simp [above]

lemma mem_diag {c : ℕ × ℕ} : c ∈ diag n k0 ↔ 1 ≤ c.2 ∧ c.2 ≤ n + 1 ∧ c.1 = k0 - c.2 := by
  obtain ⟨t, l⟩ := c
  simp only [diag, List.mem_map, mem_dseg, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl⟩; omega
  · intro h; exact ⟨l, by omega, h.2.2.symm, rfl⟩

/-- The region of a cell relative to the antidiagonal `t + l = k₀`. -/
def reg (k0 : ℕ) (c : ℕ × ℕ) : ℕ := if c.1 + c.2 < k0 then 0 else if c.1 + c.2 = k0 then 1 else 2

lemma reg_spec (k0 : ℕ) (c : ℕ × ℕ) :
    (c.1 + c.2 < k0 ∧ reg k0 c = 0) ∨ (c.1 + c.2 = k0 ∧ reg k0 c = 1) ∨ (k0 < c.1 + c.2 ∧ reg k0 c = 2) := by
  unfold reg; split_ifs <;> omega

/-- Region order, then column order. -/
def RegLt (k0 : ℕ) (x y : ℕ × ℕ) : Prop := reg k0 x < reg k0 y ∨ (reg k0 x = reg k0 y ∧ ColLt x y)

variable (hk1 : n + 1 ≤ k0) (hk2 : k0 ≤ n + 2) (hk3 : k0 % 2 = p % 2)
include hk1 hk2 hk3

lemma step1_perm : (grid (n + 1) p (n + 2)).Perm (below n p k0 ++ diag n k0 ++ above n p k0) := by
  have hd : (diag n k0).Nodup := by
    unfold diag
    refine List.Nodup.map_on (fun x _ y _ h => by simp only [Prod.mk.injEq] at h; exact h.2) ?_
    unfold dseg; rw [List.nodup_reverse]
    exact List.nodup_range.map (fun a b h => Nat.add_left_cancel h)
  rw [List.perm_ext_iff_of_nodup (grid_nodup _ _ _)]
  · intro c
    simp only [List.mem_append, mem_below, mem_above, mem_diag, mem_grid]
    omega
  · rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨(grid_nodup _ _ _).filter _, hd, ?_⟩, (grid_nodup _ _ _).filter _, ?_⟩
    · intro a ha b hb; rw [mem_below] at ha; rw [mem_diag] at hb; intro hab; subst hab; omega
    · intro a ha b hb hab; subst hab
      simp only [List.mem_append, mem_below, mem_diag] at ha; rw [mem_above] at hb; omega

lemma step1 : BraidEq ((grid (n + 1) p (n + 2)).map Prod.snd)
    ((below n p k0 ++ diag n k0 ++ above n p k0).map Prod.snd) := by
  refine braidEq_of_perm Prod.snd (RegLt k0) ?_ (step1_perm hk1 hk2 hk3) ?_ ?_
  · intro x y h1 h2; unfold RegLt ColLt at *; omega
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine ((grid_pairwise _ _ _).filter _).imp_of_mem (fun {x y} hx hy h => ?_)
      rw [mem_below] at hx hy
      rcases reg_spec k0 x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases reg_spec k0 y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first | (exfalso; omega) | (right; exact ⟨by omega, h⟩)
    · unfold diag
      rw [List.pairwise_map]
      unfold dseg
      rw [List.pairwise_reverse, List.pairwise_map]
      refine List.pairwise_lt_range.imp_of_mem (fun {a b} ha hb h => ?_)
      simp only [List.mem_range] at ha hb
      have r1 := reg_spec k0 (k0 - (1 + b), 1 + b)
      have r2 := reg_spec k0 (k0 - (1 + a), 1 + a)
      unfold RegLt ColLt; simp only at r1 r2 ⊢; omega
    · intro x hx y hy
      rw [mem_below] at hx; rw [mem_diag] at hy
      rcases reg_spec k0 x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases reg_spec k0 y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first | (exfalso; omega) | (left; omega)
    · refine ((grid_pairwise _ _ _).filter _).imp_of_mem (fun {x y} hx hy h => ?_)
      rw [mem_above] at hx hy
      rcases reg_spec k0 x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases reg_spec k0 y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first | (exfalso; omega) | (right; exact ⟨by omega, h⟩)
    · intro x hx y hy
      simp only [List.mem_append, mem_below, mem_diag] at hx; rw [mem_above] at hy
      rcases reg_spec k0 x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases reg_spec k0 y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first | (exfalso; omega) | (left; omega)
  · refine (grid_pairwise _ _ _).imp_of_mem (fun {x y} hx hy h hnf => ?_)
    rw [mem_grid] at hx hy
    unfold ColLt at h; unfold Far at hnf
    rcases reg_spec k0 x with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases reg_spec k0 y with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    unfold RegLt ColLt <;> omega

lemma step3_nodup : (below n p k0 ++ (above n p k0).map sh).Nodup := by
  rw [List.nodup_append]
  refine ⟨(grid_nodup _ _ _).filter _, ?_, ?_⟩
  · refine List.Nodup.map_on (fun x hx y hy h => ?_) ((grid_nodup _ _ _).filter _)
    rw [mem_above, mem_grid] at hx hy
    unfold sh at h; simp only [Prod.mk.injEq] at h
    obtain ⟨x1, x2⟩ := x; obtain ⟨y1, y2⟩ := y
    simp only at hx hy h ⊢; ext <;> simp only <;> omega
  · intro a ha b hb hab; subst hab
    rw [mem_below, mem_grid] at ha
    simp only [List.mem_map, mem_above, mem_grid] at hb
    obtain ⟨d, ⟨hd1, hd2⟩, hd3⟩ := hb
    unfold sh at hd3; rw [← hd3] at ha; simp only at ha; omega

lemma step3_perm : (below n p k0 ++ (above n p k0).map sh).Perm (grid n p (n + 1)) := by
  rw [List.perm_ext_iff_of_nodup (step3_nodup hk1 hk2 hk3) (grid_nodup _ _ _)]
  intro c
  simp only [List.mem_append, mem_below, List.mem_map, mem_above, mem_grid]
  constructor
  · rintro (h | ⟨d, h, rfl⟩)
    · omega
    · unfold sh; simp only; omega
  · intro h
    by_cases hs : c.1 + c.2 < k0
    · left; omega
    · right
      refine ⟨(c.1 + 1, c.2 + 1), ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega,
        by simp only; omega⟩, by simp only; omega⟩, ?_⟩
      unfold sh; simp

lemma step3 : BraidEq ((below n p k0 ++ (above n p k0).map sh).map Prod.snd) ((grid n p (n + 1)).map Prod.snd) := by
  refine braidEq_of_perm Prod.snd ColLt ?_ (step3_perm hk1 hk2 hk3) (grid_pairwise _ _ _) ?_
  · intro x y h1 h2; unfold ColLt at *; omega
  · rw [List.pairwise_append]
    refine ⟨by
      unfold below
      exact ((grid_pairwise _ _ _).filter _).imp (fun {a b} (h : ColLt a b) (_ : ¬Far a.2 b.2) => h), ?_, ?_⟩
    · rw [List.pairwise_map]
      refine ((grid_pairwise _ _ _).filter _).imp_of_mem (fun {x y} hx hy h _ => ?_)
      rw [mem_above, mem_grid] at hx hy
      unfold ColLt sh at *; simp only; omega
    · intro x hx y hy hnf
      rw [mem_below, mem_grid] at hx
      simp only [List.mem_map, mem_above, mem_grid] at hy
      obtain ⟨d, ⟨hd1, hd2⟩, rfl⟩ := hy
      unfold ColLt sh Far at *; simp only at hnf ⊢; omega

/-- **One step**: `alt (n+2) p (n+2) = alt (n+1) p (n+1) · σ_{n+1} ⋯ σ_1` in the positive braid monoid. -/
lemma grid_step : BraidEq ((grid (n + 1) p (n + 2)).map Prod.snd)
    ((grid n p (n + 1)).map Prod.snd ++ dseg 1 (n + 1)) := by
  have h1 := step1 hk1 hk2 hk3
  have hdiag : (diag n k0).map Prod.snd = dseg 1 (n + 1) := by
    unfold diag; rw [List.map_map]; exact List.map_id' _ ▸ (by congr 1)
  have hab : ∀ x ∈ (above n p k0).map Prod.snd, 2 ≤ x ∧ x ≤ n + 1 := by
    intro x hx
    simp only [List.mem_map, mem_above, mem_grid] at hx
    obtain ⟨d, ⟨hd1, hd2⟩, rfl⟩ := hx; omega
  have h2 := BraidEq.ctx (push (n + 1) _ hab) ((below n p k0).map Prod.snd) []
  have hsh : ((above n p k0).map Prod.snd).map (· - 1) = ((above n p k0).map sh).map Prod.snd := by
    simp only [List.map_map]; rfl
  have h3 := BraidEq.ctx (step3 hk1 hk2 hk3) [] (dseg 1 (n + 1))
  simp only [List.map_append, hdiag, List.append_nil, List.nil_append, hsh] at h1 h2 h3
  simp only [List.append_assoc] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

end step

/-- `(σ_1)(σ_2 σ_1) ⋯ (σ_n ⋯ σ_1)`. -/
def stair : ℕ → List ℕ
  | 0 => []
  | n + 1 => stair n ++ dseg 1 (n + 1)

/-- Both bipartite words (any parity `p`) equal the staircase word of the half twist. -/
theorem grid_stair (n p : ℕ) : BraidEq ((grid n p (n + 1)).map Prod.snd) (stair n) := by
  induction n with
  | zero => exact BraidEq.of_eq (by simp [grid, P, stair])
  | succ n ih =>
    obtain ⟨k0, hk1, hk2, hk3⟩ : ∃ k0, n + 1 ≤ k0 ∧ k0 ≤ n + 2 ∧ k0 % 2 = p % 2 :=
      ⟨if (n + 1) % 2 = p % 2 then n + 1 else n + 2, by split_ifs <;> omega, by split_ifs <;> omega,
        by split_ifs <;> omega⟩
    exact (grid_step hk1 hk2 hk3).trans (BraidEq.append ih (BraidEq.refl _))

/-- **`K(b)`** (PROOF.md Lemma 3.3): `P_q P_{q+1} ⋯ P_{q+b-1}` represents the same element of the positive braid
monoid `B_b⁺` for every `q` (the half twist `Δ`); in particular `A(0, b) = A(1, b)`. -/
theorem alt_braidEq (b q q' : ℕ) : BraidEq (alt b q b) (alt b q' b) := by
  rcases b with _ | n
  · exact BraidEq.of_eq (by simp [alt])
  · rw [← grid_map, ← grid_map]
    exact (grid_stair n q).trans (grid_stair n q').symm

end QuiverMutation.FPSTConj
