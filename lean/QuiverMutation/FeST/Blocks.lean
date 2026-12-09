import QuiverMutation.Tang.GMat

/-!
# Block decompositions of quivers (SURF3, FeST part (1))

[FST] S. Fomin, M. Shapiro, D. Thurston, *Cluster algebras and triangulated surfaces. Part I*, Acta Math. 201
(2008), Def 13.1 and Figure "Blocks of types I–V"; [FeST] A. Felikson, M. Shapiro, P. Tumarkin, *Skew-symmetric
cluster algebras of finite mutation type*, JEMS 14 (2012), arXiv 0811.1703, Def 4.1.

A quiver on a finite vertex type `V` is a skew-symmetric integer matrix `B : Matrix V V ℤ`.

* `BType`: the block types I, II, IIIa, IIIb, IV, V of [FST, Fig. blocks] and the single vertex `pt` of
  [FeST, Def 4.1].  The vertex orders (read off the LaTeX picture coordinates of [FST]) are
  I: `0→1`; II: `0→1→2→0`; IIIa: `1→0, 2→0`; IIIb: `0→1, 0→2` (outlet `0`, dead ends `1, 2`);
  IV: `0→1, 1→2, 2→0, 1→3, 3→0` (outlets `0, 1`, dead ends `2, 3`);
  V: `0→1, 0→2, 1→3, 1→4, 2→3, 2→4, 3→0, 4→0` (outlet `0`, dead ends `1..4`); `pt`: one outlet.
* `BlockEmb V`: a block together with an injective map of its vertices to `V` (vertices of one block are never
  identified).
* `PDecomp V`: a finite family of embedded blocks such that two distinct block vertices with the same image are
  both outlets (necessarily of different blocks) and no three distinct block vertices have the same image, i.e.
  outlets are identified along a partial matching.  Its matrix is the sum of the block matrices: two opposite
  arrows cancel, two equal arrows give weight 2 ([FeST, Def 4.1]).
* `IsDecomp B P`: `P` covers every vertex and `B = P.mat`.  `Decomposable B := ∃ P, IsDecomp B P`.
  For a connected quiver this is exactly [FeST, Def 4.1] (= [FST, Def 13.1]; FST's requirement that the glued
  graph be connected before cancellation follows from connectivity of `B`, since cancellation only removes
  arrows; FST have no `pt` blocks, which are irrelevant for connected quivers with at least two vertices).
-/

namespace QuiverMutation.FeST

open Matrix

/-- The block types of [FST, Fig. blocks] / [FeST, Fig. 4.1], plus the single vertex. -/
inductive BType | I | II | IIIa | IIIb | IV | V | pt
  deriving DecidableEq, Repr

instance : Fintype BType :=
  ⟨{.I, .II, .IIIa, .IIIb, .IV, .V, .pt}, fun t => by cases t <;> decide⟩

namespace BType

/-- Number of vertices of a block. -/
def size : BType → ℕ
  | .I => 2 | .II => 3 | .IIIa => 3 | .IIIb => 3 | .IV => 4 | .V => 5 | .pt => 1

/-- The arrows of a block. -/
def arrows : BType → List (ℕ × ℕ)
  | .I => [(0, 1)]
  | .II => [(0, 1), (1, 2), (2, 0)]
  | .IIIa => [(1, 0), (2, 0)]
  | .IIIb => [(0, 1), (0, 2)]
  | .IV => [(0, 1), (1, 2), (2, 0), (1, 3), (3, 0)]
  | .V => [(0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (4, 0)]
  | .pt => []

/-- The skew-symmetric matrix of a block. -/
def mat (t : BType) : Matrix (Fin t.size) (Fin t.size) ℤ := fun i j =>
  (if (i.1, j.1) ∈ t.arrows then 1 else 0) - (if (j.1, i.1) ∈ t.arrows then 1 else 0)

/-- Outlets (white vertices); the other vertices are dead ends. -/
def outlet : (t : BType) → Fin t.size → Bool
  | .IIIa, i => i.1 == 0
  | .IIIb, i => i.1 == 0
  | .IV, i => decide (i.1 < 2)
  | .V, i => i.1 == 0
  | _, _ => true

lemma mat_skew (t : BType) (i j : Fin t.size) : t.mat j i = - t.mat i j := by
  unfold mat; ring

end BType

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- Push-forward of a matrix along a map of index types (entries over the same pair are added). -/
def push {ι : Type*} [Fintype ι] (f : ι → V) (M : Matrix ι ι ℤ) : Matrix V V ℤ :=
  fun v w => ∑ i, ∑ j, if f i = v ∧ f j = w then M i j else 0

lemma push_apply_of_injective {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → V} (hf : Function.Injective f)
    (M : Matrix ι ι ℤ) (i j : ι) : push f M (f i) (f j) = M i j := by
  unfold push
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg]; rintro ⟨-, h⟩; exact hb (hf h)
    · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg]; rintro ⟨h, -⟩; exact hb (hf h)
  · simp

lemma push_apply_of_not_mem_left {ι : Type*} [Fintype ι] {f : ι → V} (M : Matrix ι ι ℤ) {v : V}
    (hv : ∀ i, f i ≠ v) (w : V) : push f M v w = 0 := by
  unfold push
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]; rintro ⟨h, -⟩; exact hv i h

lemma push_apply_of_not_mem_right {ι : Type*} [Fintype ι] {f : ι → V} (M : Matrix ι ι ℤ) {w : V}
    (hw : ∀ i, f i ≠ w) (v : V) : push f M v w = 0 := by
  unfold push
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]; rintro ⟨-, h⟩; exact hw j h

lemma sum4_comm {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (F : α → β → γ → δ → ℤ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
    Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h2 : ∑ a, ∑ c, ∑ b, ∑ d, F a b c d = ∑ c, ∑ a, ∑ b, ∑ d, F a b c d := Finset.sum_comm
  have h3 : ∑ c, ∑ a, ∑ b, ∑ d, F a b c d = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d :=
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
  have h4 : ∑ c, ∑ a, ∑ d, ∑ b, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
    Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [h1, h2, h3, h4]

lemma push_push {ι : Type*} [Fintype ι] [Fintype W] (g : W → V) (f : ι → W) (M : Matrix ι ι ℤ) :
    push g (push f M) = push (g ∘ f) M := by
  funext v v'
  unfold push
  have key : ∀ w w', (if g w = v ∧ g w' = v' then ∑ i, ∑ j, (if f i = w ∧ f j = w' then M i j else 0) else 0)
      = ∑ i, ∑ j, if f i = w ∧ f j = w' then (if g (f i) = v ∧ g (f j) = v' then M i j else 0) else 0 := by
    intro w w'
    split_ifs with h
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h' : f i = w ∧ f j = w'
      · obtain ⟨rfl, rfl⟩ := h'; simp [h]
      · simp [h']
    · symm; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases h' : f i = w ∧ f j = w'
      · obtain ⟨rfl, rfl⟩ := h'; simp [h]
      · simp [h']
  simp_rw [key]
  rw [sum4_comm (fun w w' i j => if f i = w ∧ f j = w' then (if g (f i) = v ∧ g (f j) = v' then M i j else 0)
    else 0)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_and]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Function.comp]
  split_ifs <;> rfl

lemma push_add {ι : Type*} [Fintype ι] (f : ι → V) (M N : Matrix ι ι ℤ) :
    push f (M + N) = push f M + push f N := by
  funext v w
  simp only [push, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma push_sub {ι : Type*} [Fintype ι] (f : ι → V) (M N : Matrix ι ι ℤ) :
    push f (M - N) = push f M - push f N := by
  funext v w
  simp only [push, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma push_zero {ι : Type*} [Fintype ι] (f : ι → V) : push f (0 : Matrix ι ι ℤ) = 0 := by
  funext v w; simp [push]

lemma push_sum {ι κ : Type*} [Fintype ι] (f : ι → V) (s : Finset κ) (M : κ → Matrix ι ι ℤ) :
    push f (∑ k ∈ s, M k) = ∑ k ∈ s, push f (M k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [push_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, push_add, ih]

lemma push_rank1 {ι : Type*} [Fintype ι] (f : ι → V) (p q : ι → ℤ) (v w : V) :
    push f (fun i j => p i * q j) v w = (∑ i, if f i = v then p i else 0) * (∑ j, if f j = w then q j else 0) := by
  unfold push
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h1 : f i = v <;> by_cases h2 : f j = w <;> simp [h1, h2]

/-! ### Embedded blocks and (partial) block decompositions -/

/-- A block with an injective map of its vertices into `V`. -/
structure BlockEmb (V : Type) where
  t : BType
  f : Fin t.size → V
  inj : Function.Injective f

namespace BlockEmb

/-- The matrix of an embedded block. -/
def mat (b : BlockEmb V) : Matrix V V ℤ := push b.f b.t.mat

/-- Transport of an embedded block along an injective map. -/
def map (g : V → W) (hg : Function.Injective g) (b : BlockEmb V) : BlockEmb W := ⟨b.t, g ∘ b.f, hg.comp b.inj⟩

lemma mat_skew (b : BlockEmb V) (v w : V) : b.mat w v = - b.mat v w := by
  unfold mat push
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b.t.mat_skew]
  by_cases h : b.f j = w ∧ b.f i = v
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]; simp

end BlockEmb

/-- A partial block decomposition: a finite family of embedded blocks in which distinct block vertices with the
same image are outlets, and at most two block vertices have the same image ([FeST, Def 4.1]: outlets of different
blocks are identified along a partial matching). -/
structure PDecomp (V : Type) where
  K : Type
  [fK : Fintype K]
  b : K → BlockEmb V
  outl : ∀ x y : Σ k, Fin (b k).t.size, (b x.1).f x.2 = (b y.1).f y.2 → x ≠ y →
    (b x.1).t.outlet x.2 = true ∧ (b y.1).t.outlet y.2 = true
  three : ∀ x y z : Σ k, Fin (b k).t.size, (b x.1).f x.2 = (b y.1).f y.2 → (b x.1).f x.2 = (b z.1).f z.2 →
    x = y ∨ x = z ∨ y = z

attribute [instance] PDecomp.fK

namespace PDecomp

variable (P : PDecomp V)

/-- Block vertices (occurrences). -/
abbrev Occ := Σ k, Fin (P.b k).t.size

/-- The vertex of `V` an occurrence is glued to. -/
def pos (x : P.Occ) : V := (P.b x.1).f x.2

/-- Whether an occurrence is an outlet of its block. -/
def out (x : P.Occ) : Bool := (P.b x.1).t.outlet x.2

/-- The matrix of a block decomposition: the sum of its blocks. -/
def mat : Matrix V V ℤ := ∑ k, (P.b k).mat

/-- Every vertex lies in some block. -/
def Covers : Prop := ∀ v, ∃ x : P.Occ, P.pos x = v

lemma mat_apply (v w : V) : P.mat v w = ∑ k, (P.b k).mat v w := by
  unfold mat; simp [Matrix.sum_apply]

end PDecomp

/-- `P` is a block decomposition of `B`. -/
def IsDecomp (B : Matrix V V ℤ) (P : PDecomp V) : Prop := P.Covers ∧ P.mat = B

/-- **Block-decomposable quivers** ([FeST, Def 4.1], [FST, Def 13.1]). -/
def Decomposable (B : Matrix V V ℤ) : Prop := ∃ P : PDecomp V, IsDecomp B P

lemma IsDecomp.apply {B : Matrix V V ℤ} {P : PDecomp V} (h : IsDecomp B P) (v w : V) :
    B v w = ∑ k, (P.b k).mat v w := by
  rw [← h.2, P.mat_apply]

namespace PDecomp

/-- Transport of a partial decomposition along a map which is injective on the vertices it uses. -/
def mapOn (P : PDecomp W) (g : W → V) (hg : ∀ x y : P.Occ, g (P.pos x) = g (P.pos y) → P.pos x = P.pos y) :
    PDecomp V where
  K := P.K
  b := fun k => ⟨(P.b k).t, g ∘ (P.b k).f, fun i j h => (P.b k).inj (hg ⟨k, i⟩ ⟨k, j⟩ h)⟩
  outl := fun x y h hne => P.outl x y (hg x y h) hne
  three := fun x y z h1 h2 => P.three x y z (hg x y h1) (hg x z h2)

lemma mapOn_pos (P : PDecomp W) (g : W → V) (hg) (x : (P.mapOn g hg).Occ) :
    (P.mapOn g hg).pos x = g (P.pos x) := rfl

lemma mapOn_out (P : PDecomp W) (g : W → V) (hg) (x : (P.mapOn g hg).Occ) :
    (P.mapOn g hg).out x = P.out x := rfl

lemma mapOn_mat [Fintype W] (P : PDecomp W) (g : W → V) (hg) : (P.mapOn g hg).mat = push g P.mat := by
  unfold mat mapOn BlockEmb.mat
  simp only
  rw [push_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [push_push]

/-- A partial decomposition from a list of embedded blocks. -/
def ofList (L : List (BlockEmb W))
    (h1 : ∀ x y : Σ k : Fin L.length, Fin (L.get k).t.size, (L.get x.1).f x.2 = (L.get y.1).f y.2 → x ≠ y →
      (L.get x.1).t.outlet x.2 = true ∧ (L.get y.1).t.outlet y.2 = true)
    (h2 : ∀ x y z : Σ k : Fin L.length, Fin (L.get k).t.size, (L.get x.1).f x.2 = (L.get y.1).f y.2 →
      (L.get x.1).f x.2 = (L.get z.1).f z.2 → x = y ∨ x = z ∨ y = z) : PDecomp W where
  K := Fin L.length
  b := L.get
  outl := h1
  three := h2

lemma ofList_mat (L : List (BlockEmb W)) (h1 h2) (v w : W) :
    (ofList L h1 h2).mat v w = (L.map (fun b => b.mat v w)).sum := by
  rw [mat_apply]
  simp only [ofList]
  exact Fin.sum_univ_fun_getElem L (fun b : BlockEmb W => b.mat v w)

end PDecomp

/-! ### Unions of compatible families -/

namespace PDecomp

section sigma

variable {J : Type} [Fintype J] [DecidableEq J] (P : J → PDecomp V)

/-- Compatibility of a family of partial decompositions: a vertex occurring in two members occurs exactly once
in each, as an outlet; no vertex occurs in three members. -/
structure Compat : Prop where
  out2 : ∀ j j' (x : (P j).Occ) (y : (P j').Occ), j ≠ j' → (P j).pos x = (P j').pos y →
    (P j).out x = true ∧ ∀ x' : (P j).Occ, (P j).pos x' = (P j).pos x → x' = x
  three : ∀ j1 j2 j3 (x1 : (P j1).Occ) (x2 : (P j2).Occ) (x3 : (P j3).Occ), j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
    (P j1).pos x1 = (P j2).pos x2 → (P j1).pos x1 = (P j3).pos x3 → False

variable {P}

lemma sigma_eq_of {j : J} {k k' : (P j).K} {i : Fin ((P j).b k).t.size} {i' : Fin ((P j).b k').t.size}
    (h : (⟨k, i⟩ : (P j).Occ) = ⟨k', i'⟩) :
    (⟨⟨j, k⟩, i⟩ : Σ k : (Σ j, (P j).K), Fin ((P k.1).b k.2).t.size) = ⟨⟨j, k'⟩, i'⟩ := by
  cases h; rfl

/-- The union of a compatible family. -/
def sigma (h : Compat P) : PDecomp V where
  K := Σ j, (P j).K
  b := fun k => (P k.1).b k.2
  outl := by
    rintro ⟨⟨j, k⟩, i⟩ ⟨⟨j', k'⟩, i'⟩ hxy hne
    by_cases hj : j = j'
    · subst hj
      exact (P j).outl ⟨k, i⟩ ⟨k', i'⟩ hxy (fun h' => hne (sigma_eq_of h'))
    · exact ⟨(h.out2 j j' ⟨k, i⟩ ⟨k', i'⟩ hj hxy).1, (h.out2 j' j ⟨k', i'⟩ ⟨k, i⟩ (Ne.symm hj) hxy.symm).1⟩
  three := by
    rintro ⟨⟨j1, k1⟩, i1⟩ ⟨⟨j2, k2⟩, i2⟩ ⟨⟨j3, k3⟩, i3⟩ h12 h13
    by_cases e12 : j1 = j2
    · subst e12
      by_cases e13 : j1 = j3
      · subst e13
        rcases (P j1).three ⟨k1, i1⟩ ⟨k2, i2⟩ ⟨k3, i3⟩ h12 h13 with e | e | e
        · exact Or.inl (sigma_eq_of e)
        · exact Or.inr (Or.inl (sigma_eq_of e))
        · exact Or.inr (Or.inr (sigma_eq_of e))
      · have := (h.out2 j1 j3 ⟨k1, i1⟩ ⟨k3, i3⟩ e13 h13).2 ⟨k2, i2⟩ h12.symm
        exact Or.inl (sigma_eq_of this.symm)
    · by_cases e13 : j1 = j3
      · subst e13
        have := (h.out2 j1 j2 ⟨k1, i1⟩ ⟨k2, i2⟩ e12 h12).2 ⟨k3, i3⟩ h13.symm
        exact Or.inr (Or.inl (sigma_eq_of this.symm))
      · by_cases e23 : j2 = j3
        · subst e23
          have := (h.out2 j2 j1 ⟨k2, i2⟩ ⟨k1, i1⟩ (Ne.symm e12) h12.symm).2 ⟨k3, i3⟩ (h13.symm.trans h12)
          exact Or.inr (Or.inr (sigma_eq_of this.symm))
        · exact (h.three j1 j2 j3 ⟨k1, i1⟩ ⟨k2, i2⟩ ⟨k3, i3⟩ e12 e13 e23 h12 h13).elim

lemma sigma_mat (h : Compat P) : (sigma h).mat = ∑ j, (P j).mat := by
  unfold mat sigma
  simp only
  rw [Fintype.sum_sigma]

lemma sigma_pos (h : Compat P) (v : V) : (∃ x : (sigma h).Occ, (sigma h).pos x = v) ↔
    ∃ j, ∃ x : (P j).Occ, (P j).pos x = v := by
  constructor
  · rintro ⟨⟨⟨j, k⟩, i⟩, hx⟩; exact ⟨j, ⟨k, i⟩, hx⟩
  · rintro ⟨j, ⟨k, i⟩, hx⟩; exact ⟨⟨⟨j, k⟩, i⟩, hx⟩

end sigma

/-! ### Completing a partial decomposition by single-vertex blocks -/

/-- The single-vertex block at `v`. -/
def ptEmb (v : V) : BlockEmb V := ⟨.pt, fun _ => v, fun i j _ => Subsingleton.elim (α := Fin 1) i j⟩

lemma ptEmb_mat (v : V) : (ptEmb v).mat = 0 := by
  funext a b
  unfold BlockEmb.mat push ptEmb
  simp [BType.mat, BType.arrows]

variable [Fintype V]

/-- Add a single-vertex block at every vertex not covered by `P`. -/
def complete (P : PDecomp V) : PDecomp V where
  K := P.K ⊕ {v : V // ∀ x : P.Occ, P.pos x ≠ v}
  b := fun k => match k with
    | .inl k => P.b k
    | .inr v => ptEmb v.1
  outl := by
    rintro ⟨k | ⟨v, hv⟩, i⟩ ⟨k' | ⟨v', hv'⟩, i'⟩ hxy hne
    · exact P.outl ⟨k, i⟩ ⟨k', i'⟩ hxy (fun h => hne (by cases h; rfl))
    · exact (hv' ⟨k, i⟩ hxy).elim
    · exact (hv ⟨k', i'⟩ hxy.symm).elim
    · exact ⟨rfl, rfl⟩
  three := by
    rintro ⟨k1 | ⟨v1, hv1⟩, i1⟩ ⟨k2 | ⟨v2, hv2⟩, i2⟩ ⟨k3 | ⟨v3, hv3⟩, i3⟩ h12 h13
    · rcases P.three ⟨k1, i1⟩ ⟨k2, i2⟩ ⟨k3, i3⟩ h12 h13 with e | e | e
      · exact Or.inl (by cases e; rfl)
      · exact Or.inr (Or.inl (by cases e; rfl))
      · exact Or.inr (Or.inr (by cases e; rfl))
    · exact (hv3 ⟨k1, i1⟩ h13).elim
    · exact (hv2 ⟨k1, i1⟩ h12).elim
    · exact (hv2 ⟨k1, i1⟩ h12).elim
    · exact (hv1 ⟨k2, i2⟩ h12.symm).elim
    · exact (hv1 ⟨k2, i2⟩ h12.symm).elim
    · exact (hv1 ⟨k3, i3⟩ h13.symm).elim
    · change v1 = v2 at h12
      subst h12
      left
      have : i1 = i2 := Subsingleton.elim (α := Fin 1) i1 i2
      subst this; rfl

lemma complete_covers (P : PDecomp V) : P.complete.Covers := by
  intro v
  by_cases h : ∃ x : P.Occ, P.pos x = v
  · obtain ⟨⟨k, i⟩, hx⟩ := h
    exact ⟨⟨.inl k, i⟩, hx⟩
  · push_neg at h
    exact ⟨⟨.inr ⟨v, h⟩, (⟨0, Nat.one_pos⟩ : Fin 1)⟩, rfl⟩

lemma complete_mat (P : PDecomp V) : P.complete.mat = P.mat := by
  unfold mat complete
  rw [Fintype.sum_sum_type]
  simp [ptEmb_mat]

/-- A partial decomposition with matrix `B` yields a block decomposition of `B`. -/
lemma decomposable_of_mat {B : Matrix V V ℤ} (P : PDecomp V) (h : P.mat = B) : Decomposable B :=
  ⟨P.complete, P.complete_covers, P.complete_mat.trans h⟩

end PDecomp


end QuiverMutation.FeST
