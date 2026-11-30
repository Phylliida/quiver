import QuiverMutation.Tang.PairMove
import QuiverMutation.Tang.Frame

/-!
# The self-cancelling matrix, its Shape, pair moves and full moves (self-cancelling stage 1, SC2)

`docs/size-reduction/SELF-CANCEL.md`, claims 1–2. No gadgets and no per-pair markers: the old matrix lives on
`ISC K μ R = Kp K ⊕ (μ ⊕ R)` (main component, global markers `μ`, data rows `R`):

```
MSC E M d F = [ B0 E   −frᵀ ]      fr (inl j) = M j        (markers, fixed rows, mate-antisymmetric)
              [ fr      F   ]      fr (inr c) a = 2 d c a.1 (data rows, mate-constant)
```

* `frSC`, `MSC`, `ShapeSC` (main component `B0 ∘ σ`, frozen rows `frSC ∘ σ`; nothing about `F`);
* `shape_pairMoveSC`: a pair move keeps the Shape (σ updated by the swap, markers invisible since they are
  mate-antisymmetric, data rows reflected);
* `gmutateSeq_indep`: mutations at pairwise non-adjacent indices add their corrections independently;
* `corr4`: the four corrections of a full move cancel for rows of marker type (`(a, −a, ±a, ∓a)`) and data type
  (`(c, c, −c, −c)`);
* **`fullMove_ff`**: a full four-vertex move at block `i` keeps the frozen–frozen block exactly, and
  `shape_fullMove`: it keeps the Shape with the data rows acted on by `pairOf i`.
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Mutations at pairwise non-adjacent indices -/

section Indep

variable {ι : Type*} [DecidableEq ι]

/-- Mutations at pairwise non-adjacent indices: every other entry receives the sum of the corrections. -/
theorem gmutateSeq_indep :
    ∀ (ks : List ι) {B : Matrix ι ι ℤ}, ks.Nodup → ks.Pairwise (fun k k' => B k k' = 0 ∧ B k' k = 0) →
      ∀ {x y : ι}, x ∉ ks → y ∉ ks →
        gmutateSeq ks B x y = B x y + (ks.map fun k => corr (B x k) (B k y)).sum
  | [], _, _, _, _, _, _, _ => by simp
  | k :: ks, B, hnd, hpw, x, y, hx, hy => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hpw
    have hxk : x ≠ k := fun e => hx (e ▸ List.mem_cons_self)
    have hyk : y ≠ k := fun e => hy (e ▸ List.mem_cons_self)
    have hx' : x ∉ ks := fun h => hx (List.mem_cons_of_mem _ h)
    have hy' : y ∉ ks := fun h => hy (List.mem_cons_of_mem _ h)
    have hkk : ∀ k' ∈ ks, k' ≠ k := fun k' h e => hnd.1 (e ▸ h)
    have hpw' : ks.Pairwise (fun k₁ k₂ => gmutate k B k₁ k₂ = 0 ∧ gmutate k B k₂ k₁ = 0) := by
      refine List.Pairwise.imp_of_mem (fun {a b} ha hb hab => ?_) hpw.2
      rw [gmutate_apply_of_ne (hkk a ha) (hkk b hb), gmutate_apply_of_ne (hkk b hb) (hkk a ha),
        hab.1, hab.2, (hpw.1 a ha).2, (hpw.1 b hb).2]
      simp
    rw [gmutateSeq_cons, gmutateSeq_indep ks hnd.2 hpw' hx' hy', gmutate_apply_of_ne hxk hyk,
      List.map_cons, List.sum_cons]
    have e : ∀ k' ∈ ks, corr (gmutate k B x k') (gmutate k B k' y) = corr (B x k') (B k' y) := by
      intro k' hk'
      rw [gmutate_apply_of_ne hxk (hkk k' hk'), gmutate_apply_of_ne (hkk k' hk') hyk,
        (hpw.1 k' hk').1, (hpw.1 k' hk').2]
      simp
    rw [List.map_congr_left e]
    ring

end Indep

/-! ### The four corrections of a full move cancel -/

/-- `pos (−x) = pos x − x`. -/
lemma pos_neg' (x : ℤ) : pos (-x) = pos x - x := by linarith [pos_sub_pos_neg x]

/-- Marker type on a block: `(a, −a, b, −b)` with `b = ± a`. -/
def TypA (x0 x1 x2 x3 : ℤ) : Prop := x1 = -x0 ∧ x3 = -x2 ∧ (x2 = x0 ∨ x2 = -x0)

/-- Data type on a block: `(c, c, −c, −c)`. -/
def TypD (x0 x1 x2 x3 : ℤ) : Prop := x1 = x0 ∧ x2 = -x0 ∧ x3 = -x0

/-- **The corrections of a full move cancel** for rows of marker or data type. -/
lemma corr4 {x0 x1 x2 x3 y0 y1 y2 y3 : ℤ} (hx : TypA x0 x1 x2 x3 ∨ TypD x0 x1 x2 x3)
    (hy : TypA y0 y1 y2 y3 ∨ TypD y0 y1 y2 y3) :
    corr x0 (-y0) + corr x1 (-y1) + corr x2 (-y2) + corr x3 (-y3) = 0 := by
  rcases hx with ⟨h1, h3, h2 | h2⟩ | ⟨h1, h2, h3⟩ <;>
  rcases hy with ⟨g1, g3, g2 | g2⟩ | ⟨g1, g2, g3⟩ <;>
  subst h1 h2 h3 g1 g2 g3 <;>
  simp only [corr_eq, neg_neg, pos_neg'] <;> ring

/-! ### The matrix and its Shape -/

variable {K μ R : Type*}

/-- The old index type: main component, global markers, data rows. -/
abbrev ISC (K μ R : Type*) := Kp K ⊕ (μ ⊕ R)

/-- The frozen rows on the main component: the markers `M j`, and the data rows `2 d c` (constant on
mates). -/
def frSC (M : μ → Kp K → ℤ) (d : R → K → ℤ) : μ ⊕ R → Kp K → ℤ := fun f a => match f with
  | Sum.inl j => M j a
  | Sum.inr c => 2 * d c a.1

@[simp] lemma frSC_inl (M : μ → Kp K → ℤ) (d : R → K → ℤ) (j : μ) (a : Kp K) :
    frSC M d (Sum.inl j) a = M j a := rfl
@[simp] lemma frSC_inr (M : μ → Kp K → ℤ) (d : R → K → ℤ) (c : R) (a : Kp K) :
    frSC M d (Sum.inr c) a = 2 * d c a.1 := rfl

/-- The self-cancelling old matrix (computable). -/
def MSC (E : Matrix K K ℤ) (M : μ → Kp K → ℤ) (d : R → K → ℤ) (F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ) :
    Matrix (ISC K μ R) (ISC K μ R) ℤ := fun x y => match x, y with
  | Sum.inl a, Sum.inl b => B0 E a b
  | Sum.inr f, Sum.inl a => frSC M d f a
  | Sum.inl a, Sum.inr f => -frSC M d f a
  | Sum.inr f, Sum.inr g => F f g

section Blocks

variable (E : Matrix K K ℤ) (M : μ → Kp K → ℤ) (d : R → K → ℤ) (F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ)

@[simp] lemma MSC_mm (a b : Kp K) : MSC E M d F (Sum.inl a) (Sum.inl b) = B0 E a b := rfl
@[simp] lemma MSC_fm (f : μ ⊕ R) (a : Kp K) : MSC E M d F (Sum.inr f) (Sum.inl a) = frSC M d f a := rfl
@[simp] lemma MSC_mf (f : μ ⊕ R) (a : Kp K) : MSC E M d F (Sum.inl a) (Sum.inr f) = -frSC M d f a := rfl
@[simp] lemma MSC_ff (f g : μ ⊕ R) : MSC E M d F (Sum.inr f) (Sum.inr g) = F f g := rfl

end Blocks

theorem MSC_skew {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) (M : μ → Kp K → ℤ) (d : R → K → ℤ)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) : GIsSkew (MSC E M d F) := by
  intro x y
  rcases x with a | f <;> rcases y with b | g
  · exact B0_skew hE a b
  · simp
  · simp
  · exact hF f g

/-- The Shape of §5 for the self-cancelling matrix. -/
structure ShapeSC (E : Matrix K K ℤ) (M : μ → Kp K → ℤ) (B : Matrix (ISC K μ R) (ISC K μ R) ℤ)
    (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ) : Prop where
  kk : ∀ a b, B (Sum.inl a) (Sum.inl b) = B0 E (σ a) (σ b)
  fr : ∀ f a, B (Sum.inr f) (Sum.inl a) = frSC M d f (σ a)

theorem shape_MSC (E : Matrix K K ℤ) (M : μ → Kp K → ℤ) (d : R → K → ℤ)
    (F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ) : ShapeSC E M (MSC E M d F) 1 d :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The markers are antisymmetric on mates. -/
def MateAnti (M : μ → Kp K → ℤ) : Prop := ∀ j s, M j (s, true) = -M j (s, false)

/-! ### The pair move -/

variable [DecidableEq K] [DecidableEq μ] [DecidableEq R]

/-- Mutating both mates of the pair at `s`. -/
def pairMv (σ : Equiv.Perm (Kp K)) (s : K) (B : Matrix (ISC K μ R) (ISC K μ R) ℤ) :
    Matrix (ISC K μ R) (ISC K μ R) ℤ :=
  gmutate (Sum.inl (σ.symm (s, true))) (gmutate (Sum.inl (σ.symm (s, false))) B)

/-- **Pair move.** The Shape is kept, with `σ` updated by the swap at `s`; markers are invisible and the data
rows are reflected at `s`. -/
theorem shape_pairMoveSC {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t) {M : μ → Kp K → ℤ}
    (hM : MateAnti M) {B : Matrix (ISC K μ R) (ISC K μ R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (h : ShapeSC E M B σ d) (s : K) :
    ShapeSC E M (pairMv σ s B) (σ.trans (Equiv.swap (s, false) (s, true)))
      (fun c => rowRefl (Dof E) s (d c)) := by
  unfold pairMv
  set k := σ.symm (s, false) with hk
  set j := σ.symm (s, true) with hj
  have hσk : σ k = (s, false) := by simp [hk]
  have hσj : σ j = (s, true) := by simp [hj]
  have hkj : k ≠ j := by
    intro e; have := congrArg σ e; rw [hσk, hσj] at this; simp at this
  have hEss : E s s = 0 := by have := hE s s; omega
  have hKJne : (Sum.inl k : ISC K μ R) ≠ Sum.inl j := by simpa using hkj
  have hKJ : B (Sum.inl k) (Sum.inl j) = 0 := by rw [h.kk, hσk, hσj, B0_diag hEss]
  have hJK : B (Sum.inl j) (Sum.inl k) = 0 := by rw [h.kk, hσk, hσj, B0_diag hEss]
  have hk' : (σ.trans (Equiv.swap (s, false) (s, true))) k = (s, true) := by
    simp [Equiv.trans_apply, hσk]
  have hj' : (σ.trans (Equiv.swap (s, false) (s, true))) j = (s, false) := by
    simp [Equiv.trans_apply, hσj]
  have hoth : ∀ a, (σ a).1 ≠ s → (σ.trans (Equiv.swap (s, false) (s, true))) a = σ a := by
    intro a ha
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne]
    · intro e; exact ha (by rw [e])
    · intro e; exact ha (by rw [e])
  have tri : ∀ a, a = k ∨ a = j ∨ (σ a).1 ≠ s := by
    intro a
    by_cases ha : (σ a).1 = s
    · have hsa : σ a = (s, (σ a).2) := Prod.ext ha rfl
      cases hb : (σ a).2
      · left; rw [hk, Equiv.eq_symm_apply, hsa, hb]
      · right; left; rw [hj, Equiv.eq_symm_apply, hsa, hb]
    · exact Or.inr (Or.inr ha)
  have hne_k : ∀ a, (σ a).1 ≠ s → (Sum.inl a : ISC K μ R) ≠ Sum.inl k := by
    intro a ha e
    have : a = k := by simpa using e
    rw [this, hσk] at ha; exact ha rfl
  have hne_j : ∀ a, (σ a).1 ≠ s → (Sum.inl a : ISC K μ R) ≠ Sum.inl j := by
    intro a ha e
    have : a = j := by simpa using e
    rw [this, hσj] at ha; exact ha rfl
  have hfr_k : ∀ f : μ ⊕ R, (Sum.inr f : ISC K μ R) ≠ Sum.inl k := by intro f e; cases e
  have hfr_j : ∀ f : μ ⊕ R, (Sum.inr f : ISC K μ R) ≠ Sum.inl j := by intro f e; cases e
  have hmk : ∀ j' a, B (Sum.inr (Sum.inl j')) (Sum.inl a) = M j' (σ a) := fun j' a => h.fr _ a
  have hdt : ∀ c a, B (Sum.inr (Sum.inr c)) (Sum.inl a) = 2 * d c (σ a).1 := fun c a => h.fr _ a
  constructor
  · -- the main component
    intro a b
    rcases tri a with rfl | rfl | ha
    · rw [gmutate_pair_first hKJne hKJ, hk']
      rcases tri b with rfl | rfl | hb
      · rw [if_neg hKJne, h.kk, hσk, hk', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [if_pos rfl, hKJ, hj', B0_diag hEss]
      · rw [if_neg (hne_j b hb), h.kk, hσk, hoth b hb, B0_true_left]
    · rw [gmutate_pair_second hKJne hJK, hj', h.kk, hσj]
      rcases tri b with rfl | rfl | hb
      · rw [hσk, hk', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [hσj, hj', B0_diag hEss, B0_diag hEss, neg_zero]
      · rw [hoth b hb, B0_true_left, neg_neg]
    · rw [gmutate_pair_off hKJne hKJ hJK (hne_k a ha) (hne_j a ha), hoth a ha]
      rcases tri b with rfl | rfl | hb
      · rw [if_pos (Or.inl rfl), h.kk, hσk, hk', B0_true_right]
      · rw [if_pos (Or.inr rfl), h.kk, hσj, hj', B0_true_right, neg_neg]
      · rw [if_neg (not_or.mpr ⟨hne_k b hb, hne_j b hb⟩), h.kk, h.kk, h.kk, h.kk, h.kk,
          hσk, hσj, hoth b hb, B0_true_left, B0_true_right, corr_neg_neg]
        ring
  · -- the frozen rows
    intro f a
    rw [gmutate_pair_off hKJne hKJ hJK (hfr_k _) (hfr_j _)]
    rcases f with j' | c
    · -- a marker: invisible
      show _ = M j' _
      rcases tri a with rfl | rfl | ha
      · rw [if_pos (Or.inl rfl), hmk, hσk, hk', hM]
      · rw [if_pos (Or.inr rfl), hmk, hσj, hj', hM, neg_neg]
      · rw [if_neg (not_or.mpr ⟨hne_k a ha, hne_j a ha⟩), hmk, hmk, hmk, h.kk, h.kk,
          hσk, hσj, hoth a ha, hM, B0_true_left, corr_neg_neg]
        ring
    · -- a data row: reflected
      show _ = 2 * rowRefl (Dof E) s (d c) _
      rcases tri a with rfl | rfl | ha
      · rw [if_pos (Or.inl rfl), hdt, hσk, hk']
        simp only [rowRefl_apply, Dof_self]; ring
      · rw [if_pos (Or.inr rfl), hdt, hσj, hj']
        simp only [rowRefl_apply, Dof_self]; ring
      · rw [if_neg (not_or.mpr ⟨hne_k a ha, hne_j a ha⟩), hdt, hdt, hdt, h.kk, h.kk,
          hσk, hσj, hoth a ha, B0_true_left]
        rw [add_assoc, corr_add_corr_neg, abs_B0]
        simp only [rowRefl_apply, Dof_of_ne E (Ne.symm ha)]
        ring

/-! ### The full four-vertex move -/

section Full

variable {m : ℕ}

/-- The full move at block `i`: the pair moves at `(i, +)` and `(i, −)`. -/
def fullMv (σ : Equiv.Perm (Kp (Fin m × Bool))) (i : Fin m)
    (B : Matrix (ISC (Fin m × Bool) μ R) (ISC (Fin m × Bool) μ R) ℤ) :
    Matrix (ISC (Fin m × Bool) μ R) (ISC (Fin m × Bool) μ R) ℤ :=
  pairMv (σ.trans (Equiv.swap ((i, false), false) ((i, false), true))) (i, true)
    (pairMv σ (i, false) B)

/-- The permutation after a full move. -/
def fullPerm (σ : Equiv.Perm (Kp (Fin m × Bool))) (i : Fin m) : Equiv.Perm (Kp (Fin m × Bool)) :=
  (σ.trans (Equiv.swap ((i, false), false) ((i, false), true))).trans
    (Equiv.swap ((i, true), false) ((i, true), true))

/-- The word of a full move. -/
def fullWord (σ : Equiv.Perm (Kp (Fin m × Bool))) (i : Fin m) : List (Kp (Fin m × Bool)) :=
  [σ.symm ((i, false), false), σ.symm ((i, false), true), σ.symm ((i, true), false),
    σ.symm ((i, true), true)]

lemma fullMv_eq (σ : Equiv.Perm (Kp (Fin m × Bool))) (i : Fin m)
    (B : Matrix (ISC (Fin m × Bool) μ R) (ISC (Fin m × Bool) μ R) ℤ) :
    fullMv σ i B = gmutateSeq ((fullWord σ i).map Sum.inl) B := by
  have e : ∀ e' : Bool, (σ.trans (Equiv.swap ((i, false), false) ((i, false), true))).symm
      ((i, true), e') = σ.symm ((i, true), e') := by
    intro e'
    rw [Equiv.symm_trans_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne] <;> simp
  simp only [fullMv, pairMv, e]
  rfl

/-- **Full moves keep the Shape**, with the data rows acted on by the pair word of block `i`. -/
theorem shape_fullMove {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ} (hE : ∀ s t, E t s = -E s t)
    {M : μ → Kp (Fin m × Bool) → ℤ} (hM : MateAnti M)
    {B : Matrix (ISC (Fin m × Bool) μ R) (ISC (Fin m × Bool) μ R) ℤ} {σ : Equiv.Perm (Kp (Fin m × Bool))}
    {d : R → Fin m × Bool → ℤ} (h : ShapeSC E M B σ d) (i : Fin m) :
    ShapeSC E M (fullMv σ i B) (fullPerm σ i) (fun c => rowAct (Dof E) (pairOf i) (d c)) :=
  shape_pairMoveSC hE hM (shape_pairMoveSC hE hM h (i, false)) (i, true)

/-- **Full moves keep the frozen–frozen block exactly**, when the markers are of marker type and the data
rows are antisymmetric on every block, and `E` vanishes inside blocks. -/
theorem fullMove_ff {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hblk : ∀ i b b', E (i, b) (i, b') = 0) {M : μ → Kp (Fin m × Bool) → ℤ} (hM : MateAnti M)
    (hMabs : ∀ j i e, M j ((i, true), e) = M j ((i, false), e) ∨
      M j ((i, true), e) = -M j ((i, false), e))
    {B : Matrix (ISC (Fin m × Bool) μ R) (ISC (Fin m × Bool) μ R) ℤ} (hB : GIsSkew B)
    {σ : Equiv.Perm (Kp (Fin m × Bool))} {d : R → Fin m × Bool → ℤ} (h : ShapeSC E M B σ d)
    (hd : ∀ c i, d c (i, true) = -d c (i, false)) (i : Fin m) (f g : μ ⊕ R) :
    fullMv σ i B (Sum.inr f) (Sum.inr g) = B (Sum.inr f) (Sum.inr g) := by
  rw [fullMv_eq]
  have hpos : ∀ p q : Kp (Fin m × Bool), p.1.1 = i → q.1.1 = i →
      B (Sum.inl (σ.symm p)) (Sum.inl (σ.symm q)) = 0 := by
    intro p q hp hq
    rw [h.kk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    obtain ⟨⟨i₁, b₁⟩, e₁⟩ := p
    obtain ⟨⟨i₂, b₂⟩, e₂⟩ := q
    simp only at hp hq
    subst hp hq
    simp [B0, hblk]
  have hnd : ((fullWord σ i).map (Sum.inl : Kp (Fin m × Bool) → ISC (Fin m × Bool) μ R)).Nodup := by
    rw [List.nodup_map_iff Sum.inl_injective]
    simp only [fullWord, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, not_or, σ.symm.injective.eq_iff]
    simp
  have hmem : ∀ k ∈ (fullWord σ i).map (Sum.inl : Kp (Fin m × Bool) → ISC (Fin m × Bool) μ R),
      ∃ q : Kp (Fin m × Bool), q.1.1 = i ∧ k = Sum.inl (σ.symm q) := by
    intro k hk
    simp only [fullWord, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  have hpw : ((fullWord σ i).map (Sum.inl : Kp (Fin m × Bool) → ISC (Fin m × Bool) μ R)).Pairwise
      (fun k k' => B k k' = 0 ∧ B k' k = 0) := by
    refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    obtain ⟨p, hp, rfl⟩ := hmem a ha
    obtain ⟨q, hq, rfl⟩ := hmem b hb
    exact ⟨hpos p q hp hq, hpos q p hq hp⟩
  have hx : (Sum.inr f : ISC (Fin m × Bool) μ R) ∉ (fullWord σ i).map Sum.inl := by simp
  have hy : (Sum.inr g : ISC (Fin m × Bool) μ R) ∉ (fullWord σ i).map Sum.inl := by simp
  rw [gmutateSeq_indep _ hnd hpw hx hy]
  suffices hs : (((fullWord σ i).map (Sum.inl : Kp (Fin m × Bool) → ISC (Fin m × Bool) μ R)).map
      (fun k => corr (B (Sum.inr f) k) (B k (Sum.inr g)))).sum = 0 by rw [hs, add_zero]
  have hentry : ∀ (f' : μ ⊕ R) (p : Kp (Fin m × Bool)),
      B (Sum.inr f') (Sum.inl (σ.symm p)) = frSC M d f' p := by
    intro f' p; rw [h.fr, Equiv.apply_symm_apply]
  have hentry' : ∀ (f' : μ ⊕ R) (p : Kp (Fin m × Bool)),
      B (Sum.inl (σ.symm p)) (Sum.inr f') = -frSC M d f' p := by
    intro f' p; rw [hB, hentry]
  simp only [fullWord, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    hentry, hentry']
  have htyp : ∀ f' : μ ⊕ R,
      TypA (frSC M d f' ((i, false), false)) (frSC M d f' ((i, false), true))
        (frSC M d f' ((i, true), false)) (frSC M d f' ((i, true), true)) ∨
      TypD (frSC M d f' ((i, false), false)) (frSC M d f' ((i, false), true))
        (frSC M d f' ((i, true), false)) (frSC M d f' ((i, true), true)) := by
    intro f'
    rcases f' with j | c
    · left
      simp only [frSC_inl]
      exact ⟨hM j _, hM j _, hMabs j i false⟩
    · right
      simp only [frSC_inr, hd c i]
      exact ⟨rfl, by ring, by ring⟩
  rw [← add_assoc, ← add_assoc]
  exact corr4 (htyp f) (htyp g)

end Full

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
