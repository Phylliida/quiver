import QuiverMutation.Tang.Q6Gen

/-!
# Mirrored components (mirror variant, milestone M1)

`docs/size-reduction/MIRROR.md`, §"Construction" and §"Cancellation theorem". For a matrix
`B : Matrix (α ⊕ β) (α ⊕ β) ℤ` (active indices `α`, frozen indices `β`) and a frozen–frozen block
`F : Matrix β β ℤ`, the **mirrored matrix** on `(α ⊕ α) ⊕ β` is

```
mirror B F = [  P    0   −Qᵀ ]        P = B|α×α,  Q = B|β×α
             [  0   −P    Qᵀ ]
             [  Q   −Q    F  ]
```

(the first copy `inl (inl a)` is the original, the second copy `inl (inr a)` the reversed mirror; the
frozen–frozen block of `B` is ignored). Generic in `α`, `β`:

* `mirror`, its blocks, `mirror_skew`, `mirror_even`;
* `ActAgree B B'`: agreement on every entry in an active row or an active column (so `mirror` only
  sees `ActAgree`-classes: `mirror_congr`), preserved by active mutations;
* **`gmutate_mirror`** (cancellation theorem): `μ_{k⁻} μ_{k⁺} (mirror B F) = mirror (μ_k B) F` for
  every `B`, `F` (no hypotheses); `dbl`, **`gmutateSeq_mirror_dbl`** (word lifting),
  `grelabel_mirror`, `mutEquivFixG_mirror` (the (⟸) lifting);
* `NoCross`: no edges between the copies, preserved by all active mutations;
* `projO` (the original copy with the frozen indices) and **`projO_gmutateSeq`**: along an active word,
  the original copy evolves (up to its frozen–frozen block) only under the original letters;
* **`copies_of_noCross`**: a relabelling `π` of the active indices with
  `grelabel (π ⊕ 1) D` free of cross edges, where both copies of `D` are connected, preserves or swaps the
  two copies.
-/

namespace Tang

open QuiverMutation Matrix

section Mirror

variable {α β : Type*}

/-- The mirrored matrix `D(B, F)`: the original copy, the reversed copy, and the frozen block `F`. -/
def mirror (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) :
    Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ := fun x y => match x, y with
  | Sum.inl (Sum.inl a), Sum.inl (Sum.inl b) => B (Sum.inl a) (Sum.inl b)
  | Sum.inl (Sum.inr a), Sum.inl (Sum.inr b) => -B (Sum.inl a) (Sum.inl b)
  | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 0
  | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inl a), Sum.inr f => B (Sum.inl a) (Sum.inr f)
  | Sum.inl (Sum.inr a), Sum.inr f => -B (Sum.inl a) (Sum.inr f)
  | Sum.inr f, Sum.inl (Sum.inl a) => B (Sum.inr f) (Sum.inl a)
  | Sum.inr f, Sum.inl (Sum.inr a) => -B (Sum.inr f) (Sum.inl a)
  | Sum.inr f, Sum.inr g => F f g

section Blocks

variable (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ)

@[simp] lemma mirror_ll (a b : α) :
    mirror B F (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) = B (Sum.inl a) (Sum.inl b) := rfl
@[simp] lemma mirror_rr (a b : α) :
    mirror B F (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) = -B (Sum.inl a) (Sum.inl b) := rfl
@[simp] lemma mirror_lr (a b : α) : mirror B F (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) = 0 := rfl
@[simp] lemma mirror_rl (a b : α) : mirror B F (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0 := rfl
@[simp] lemma mirror_lf (a : α) (f : β) :
    mirror B F (Sum.inl (Sum.inl a)) (Sum.inr f) = B (Sum.inl a) (Sum.inr f) := rfl
@[simp] lemma mirror_rf (a : α) (f : β) :
    mirror B F (Sum.inl (Sum.inr a)) (Sum.inr f) = -B (Sum.inl a) (Sum.inr f) := rfl
@[simp] lemma mirror_fl (a : α) (f : β) :
    mirror B F (Sum.inr f) (Sum.inl (Sum.inl a)) = B (Sum.inr f) (Sum.inl a) := rfl
@[simp] lemma mirror_fr (a : α) (f : β) :
    mirror B F (Sum.inr f) (Sum.inl (Sum.inr a)) = -B (Sum.inr f) (Sum.inl a) := rfl
@[simp] lemma mirror_ff (f g : β) : mirror B F (Sum.inr f) (Sum.inr g) = F f g := rfl

end Blocks

theorem mirror_skew {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {F : Matrix β β ℤ} (hB : GIsSkew B)
    (hF : ∀ f g, F g f = -F f g) : GIsSkew (mirror B F) := by
  intro x y
  rcases x with (a | a) | f <;> rcases y with (b | b) | g <;>
    simp only [mirror_ll, mirror_rr, mirror_lr, mirror_rl, mirror_lf, mirror_rf, mirror_fl,
      mirror_fr, mirror_ff] <;>
    first | exact hB _ _ | exact hF _ _ | (rw [hB]) | simp

theorem mirror_even {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {F : Matrix β β ℤ} (hB : ∀ x y, Even (B x y))
    (hF : ∀ f g, Even (F f g)) (x y : (α ⊕ α) ⊕ β) : Even (mirror B F x y) := by
  rcases x with (a | a) | f <;> rcases y with (b | b) | g <;>
    simp only [mirror_ll, mirror_rr, mirror_lr, mirror_rl, mirror_lf, mirror_rf, mirror_fl,
      mirror_fr, mirror_ff, even_neg] <;>
    first | exact ⟨0, rfl⟩ | exact hB _ _ | exact hF _ _

/-! ### Agreement on active rows and columns -/

/-- `B` and `B'` agree on every entry in an active row or in an active column (they may differ on the
frozen–frozen block). -/
structure ActAgree (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop where
  row : ∀ a z, B (Sum.inl a) z = B' (Sum.inl a) z
  col : ∀ a z, B z (Sum.inl a) = B' z (Sum.inl a)

lemma ActAgree.refl (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) : ActAgree B B := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma ActAgree.symm {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : ActAgree B B') : ActAgree B' B :=
  ⟨fun a z => (h.row a z).symm, fun a z => (h.col a z).symm⟩

lemma ActAgree.trans {B B' B'' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : ActAgree B B')
    (h' : ActAgree B' B'') : ActAgree B B'' :=
  ⟨fun a z => (h.row a z).trans (h'.row a z), fun a z => (h.col a z).trans (h'.col a z)⟩

/-- `mirror` ignores the frozen–frozen block of `B`. -/
theorem mirror_congr {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : ActAgree B B') (F : Matrix β β ℤ) :
    mirror B F = mirror B' F := by
  ext x y
  rcases x with (a | a) | f <;> rcases y with (b | b) | g <;> simp [h.row, h.col]

variable [DecidableEq α] [DecidableEq β]

lemma ActAgree.gmutate {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : ActAgree B B') (k : α) :
    ActAgree (gmutate (Sum.inl k) B) (gmutate (Sum.inl k) B') where
  row a z := by rw [gmutate_apply, gmutate_apply, h.row, h.row, h.row]
  col a z := by rw [gmutate_apply, gmutate_apply, h.col, h.col, h.row]

lemma ActAgree.gmutateSeq {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : ActAgree B B') :
    ∀ ks : List α, ActAgree (gmutateSeq (ks.map Sum.inl) B) (gmutateSeq (ks.map Sum.inl) B')
  | [] => h
  | k :: ks => by
    simp only [List.map_cons, gmutateSeq_cons]
    exact (h.gmutate k).gmutateSeq ks

/-! ### The cancellation theorem -/

/-- **Cancellation theorem.** Mutating the original copy and then the mirror copy at `k` mutates the
original data at `k`; in particular every frozen–frozen entry is unchanged. -/
theorem gmutate_mirror (k : α) (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) :
    gmutate (Sum.inl (Sum.inr k)) (gmutate (Sum.inl (Sum.inl k)) (mirror B F)) =
      mirror (gmutate (Sum.inl k) B) F := by
  ext x y
  rcases x with (a | a) | f <;> rcases y with (b | b) | g <;>
    simp only [gmutate_apply, mirror_ll, mirror_rr, mirror_lr, mirror_rl, mirror_lf, mirror_rf,
      mirror_fl, mirror_fr, mirror_ff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false,
      false_or, or_self, if_false, corr_zero_left, corr_zero_right, add_zero, neg_zero] <;>
    (try split_ifs) <;> (try simp [corr_neg_neg]) <;> (try ring)

/-- Each original letter followed by its mirror letter. -/
def dbl (ks : List α) : List (α ⊕ α) := ks.flatMap fun k => [Sum.inl k, Sum.inr k]

omit [DecidableEq α] in
@[simp] lemma dbl_nil : dbl ([] : List α) = [] := rfl

omit [DecidableEq α] in
@[simp] lemma dbl_cons (k : α) (ks : List α) : dbl (k :: ks) = Sum.inl k :: Sum.inr k :: dbl ks := rfl

/-- **Word lifting.** The doubled word moves `mirror B F` along the word on `B`. -/
theorem gmutateSeq_mirror_dbl (ks : List α) (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) :
    gmutateSeq ((dbl ks).map Sum.inl) (mirror B F) = mirror (gmutateSeq (ks.map Sum.inl) B) F := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [dbl_cons, List.map_cons, gmutateSeq_cons]
    rw [gmutate_mirror, ih]

omit [DecidableEq α] [DecidableEq β] in
theorem grelabel_mirror (σ : Equiv.Perm α) (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) :
    grelabel ((σ.sumCongr σ).sumCongr 1) (mirror B F) = mirror (grelabel (σ.sumCongr 1) B) F := by
  ext x y
  rcases x with (a | a) | f <;> rcases y with (b | b) | g <;> rfl

/-- **(⟸) lifting.** An active word and a relabelling fixing the frozen indices which carry `B` to
`B'` up to the frozen–frozen block give an equivalence of the mirrored matrices with the same `F`. -/
theorem mutEquivFixG_mirror {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (F : Matrix β β ℤ) (ks : List α)
    (σ : Equiv.Perm α) (h : ActAgree (gmutateSeq (ks.map Sum.inl) B) (grelabel (σ.sumCongr 1) B')) :
    MutEquivFixG (mirror B F) (mirror B' F) :=
  ⟨dbl ks, σ.sumCongr σ, by rw [gmutateSeq_mirror_dbl, mirror_congr h, grelabel_mirror]⟩

/-! ### No edges between the copies -/

omit [DecidableEq α] [DecidableEq β] in
/-- No edges between the original and the mirror copy. -/
structure NoCross (M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ) : Prop where
  lr : ∀ a b, M (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inr b)) = 0
  rl : ∀ a b, M (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inl b)) = 0

omit [DecidableEq α] [DecidableEq β] in
lemma noCross_mirror (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) : NoCross (mirror B F) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

lemma NoCross.gmutate {M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ} (hM : NoCross M) (x : α ⊕ α) :
    NoCross (gmutate (Sum.inl x) M) where
  lr a b := by
    rw [gmutate_apply, hM.lr]
    split_ifs
    · rfl
    · rcases x with c | c
      · rw [hM.lr c b, corr_zero_right, add_zero]
      · rw [hM.lr a c, corr_zero_left, add_zero]
  rl a b := by
    rw [gmutate_apply, hM.rl]
    split_ifs
    · rfl
    · rcases x with c | c
      · rw [hM.rl a c, corr_zero_left, add_zero]
      · rw [hM.rl c b, corr_zero_right, add_zero]

lemma NoCross.gmutateSeq {M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ} (hM : NoCross M) :
    ∀ ws : List (α ⊕ α), NoCross (gmutateSeq (ws.map Sum.inl) M)
  | [] => hM
  | x :: ws => by
    simp only [List.map_cons, gmutateSeq_cons]
    exact (hM.gmutate x).gmutateSeq ws

/-! ### Projection to the original copy -/

omit [DecidableEq α] [DecidableEq β] in
lemma eo_injective : Function.Injective (fun z : α ⊕ β => match z with
    | Sum.inl a => (Sum.inl (Sum.inl a) : (α ⊕ α) ⊕ β)
    | Sum.inr f => Sum.inr f) := by
  intro z z' h
  rcases z with a | f <;> rcases z' with a' | f' <;> simp_all

/-- The original copy together with the frozen indices. -/
def eo : α ⊕ β ↪ (α ⊕ α) ⊕ β := ⟨_, eo_injective⟩

omit [DecidableEq α] [DecidableEq β] in
@[simp] lemma eo_inl (a : α) : (eo (Sum.inl a) : (α ⊕ α) ⊕ β) = Sum.inl (Sum.inl a) := rfl
omit [DecidableEq α] [DecidableEq β] in
@[simp] lemma eo_inr (f : β) : (eo (Sum.inr f) : (α ⊕ α) ⊕ β) = Sum.inr f := rfl

/-- The original copy of `M` (with the frozen indices). -/
def projO (M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ) : Matrix (α ⊕ β) (α ⊕ β) ℤ :=
  M.submatrix eo eo

omit [DecidableEq α] [DecidableEq β] in
lemma projO_mirror (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (F : Matrix β β ℤ) :
    ActAgree (projO (mirror B F)) B where
  row a z := by rcases z with b | f <;> rfl
  col a z := by rcases z with b | f <;> rfl

lemma projO_gmutate_l (k : α) (M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ) :
    projO (gmutate (Sum.inl (Sum.inl k)) M) = gmutate (Sum.inl k) (projO M) :=
  gmutate_submatrix eo M (Sum.inl k)

lemma projO_gmutate_r {M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ} (hM : NoCross M) (k : α) :
    ActAgree (projO (gmutate (Sum.inl (Sum.inr k)) M)) (projO M) where
  row a z := by
    have hz : (eo z : (α ⊕ α) ⊕ β) ≠ Sum.inl (Sum.inr k) := by rcases z with b | f <;> simp
    simp only [projO, submatrix_apply, eo_inl]
    rw [gmutate_apply_of_ne (by simp) hz, hM.lr, corr_zero_left, add_zero]
  col a z := by
    have hz : (eo z : (α ⊕ α) ⊕ β) ≠ Sum.inl (Sum.inr k) := by rcases z with b | f <;> simp
    simp only [projO, submatrix_apply, eo_inl]
    rw [gmutate_apply_of_ne hz (by simp), hM.rl, corr_zero_right, add_zero]

/-- The original letters of a word on both copies. -/
def origPart (ws : List (α ⊕ α)) : List α := ws.filterMap Sum.getLeft?

/-- **Projection.** Along an active word, the original copy evolves (up to its frozen–frozen block) by
the original letters only. -/
theorem projO_gmutateSeq :
    ∀ (ws : List (α ⊕ α)) {M : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ}, NoCross M →
      ActAgree (projO (gmutateSeq (ws.map Sum.inl) M))
        (gmutateSeq ((origPart ws).map Sum.inl) (projO M))
  | [], _, _ => ActAgree.refl _
  | x :: ws, M, hM => by
    have ih := projO_gmutateSeq ws (hM.gmutate x)
    simp only [List.map_cons, gmutateSeq_cons]
    rcases x with k | k
    · simp only [origPart, List.filterMap_cons, Sum.getLeft?_inl, List.map_cons, gmutateSeq_cons]
      rw [← projO_gmutate_l]
      exact ih
    · simp only [origPart, List.filterMap_cons, Sum.getLeft?_inr]
      exact ih.trans ((projO_gmutate_r hM k).gmutateSeq _)

/-! ### Copies are preserved or swapped -/

omit [DecidableEq α] [DecidableEq β] in
/-- **Component argument.** If `grelabel (π ⊕ 1) D` has no cross edges and both copies of `D` are
connected, then `π` preserves or swaps the two copies. -/
theorem copies_of_noCross [Finite α] [Nonempty α] {D : Matrix ((α ⊕ α) ⊕ β) ((α ⊕ α) ⊕ β) ℤ}
    {π : Equiv.Perm (α ⊕ α)} (hM : NoCross (grelabel (π.sumCongr 1) D))
    (hl : ∀ a b, Relation.ReflTransGen
      (fun a b => D (Sum.inl (Sum.inl a)) (Sum.inl (Sum.inl b)) ≠ 0) a b)
    (hr : ∀ a b, Relation.ReflTransGen
      (fun a b => D (Sum.inl (Sum.inr a)) (Sum.inl (Sum.inr b)) ≠ 0) a b) :
    (∃ σ : Equiv.Perm α, ∀ a, π (Sum.inl a) = Sum.inl (σ a)) ∨
      (∃ σ : Equiv.Perm α, ∀ a, π (Sum.inl a) = Sum.inr (σ a)) := by
  -- the side of `π⁻¹ u` is constant along edges inside a copy
  have edge : ∀ u w : α ⊕ α, D (Sum.inl u) (Sum.inl w) ≠ 0 →
      (π.symm u).isLeft = (π.symm w).isLeft := by
    intro u w h
    have e : grelabel (π.sumCongr 1) D (Sum.inl (π.symm u)) (Sum.inl (π.symm w)) =
        D (Sum.inl u) (Sum.inl w) := by
      simp
    rcases hu : π.symm u with a | a <;> rcases hw : π.symm w with b | b
    · rfl
    · exfalso; rw [hu, hw, hM.lr] at e; exact h e.symm
    · exfalso; rw [hu, hw, hM.rl] at e; exact h e.symm
    · rfl
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hL : ∀ a, (π.symm (Sum.inl a)).isLeft = (π.symm (Sum.inl a₀)).isLeft := by
    intro a
    induction hl a₀ a with
    | refl => rfl
    | tail _ hbc ih => rw [← ih]; exact (edge _ _ hbc).symm
  have hR : ∀ a, (π.symm (Sum.inr a)).isLeft = (π.symm (Sum.inr a₀)).isLeft := by
    intro a
    induction hr a₀ a with
    | refl => rfl
    | tail _ hbc ih => rw [← ih]; exact (edge _ _ hbc).symm
  -- every vertex `z` has the side of the copy containing `π z`
  set sL := (π.symm (Sum.inl a₀)).isLeft with hsL
  set sR := (π.symm (Sum.inr a₀)).isLeft with hsR
  have side : ∀ z : α ⊕ α, z.isLeft = if (π z).isLeft then sL else sR := by
    intro z
    rcases hz : π z with a | a
    · have := hL a; rwa [← hz, Equiv.symm_apply_apply] at this
    · have := hR a; rwa [← hz, Equiv.symm_apply_apply] at this
  -- the two copies have different sides
  have hne : sL ≠ sR := by
    intro he
    have h1 := side (Sum.inl a₀)
    have h2 := side (Sum.inr a₀)
    rw [he, ite_self] at h1 h2
    rw [← h1] at h2
    exact absurd h2 (by simp)
  have key : ∀ a, (π (Sum.inl a)).isLeft = sL := by
    intro a
    have := side (Sum.inl a)
    simp only [Sum.isLeft_inl] at this
    revert this hne
    cases (π (Sum.inl a)).isLeft <;> cases sL <;> cases sR <;> simp
  cases hc : sL
  · -- swap
    right
    have hall : ∀ a, ∃ b, π (Sum.inl a) = Sum.inr b := by
      intro a
      have := key a; rw [hc] at this
      rcases h : π (Sum.inl a) with b | b
      · rw [h] at this; simp at this
      · exact ⟨b, rfl⟩
    choose g hg using hall
    have hinj : Function.Injective g := by
      intro a a' e
      have : π (Sum.inl a) = π (Sum.inl a') := by rw [hg, hg, e]
      simpa using π.injective this
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hg⟩
  · -- preserve
    left
    have hall : ∀ a, ∃ b, π (Sum.inl a) = Sum.inl b := by
      intro a
      have := key a; rw [hc] at this
      rcases h : π (Sum.inl a) with b | b
      · exact ⟨b, rfl⟩
      · rw [h] at this; simp at this
    choose g hg using hall
    have hinj : Function.Injective g := by
      intro a a' e
      have : π (Sum.inl a) = π (Sum.inl a') := by rw [hg, hg, e]
      simpa using π.injective this
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hinj), hg⟩

end Mirror

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsM3.lean`, 2026-11-30): `gmutate_mirror`, `gmutateSeq_mirror_dbl`,
`projO_gmutateSeq`, `copies_of_noCross` depend on [propext, Classical.choice, Quot.sound].
-/
