import QuiverMutation.Tang.GMat

/-!
# A'Campo–Gusein-Zade diagrams and their quivers

FPST = S. Fomin, P. Pylyavskyy, E. Shustin, D. Thurston, *Morsifications and mutations*, arXiv:1711.10598.

* FPST Def. 3.1: the A'Campo–Gusein-Zade diagram `AΓ(D)` of a divide `D` is a graph whose vertices are the nodes
  of `D` and its (bounded) regions; the regions are coloured `⊕`/`⊖` (checkerboard); an edge joins two adjacent
  regions (one per `1`-cell they share), and a node to a region for each corner of the region at the node.
* FPST Def. 4.2: the quiver `Q(D)` orients every edge of `AΓ(D)` as `● → ⊕ → ⊖ → ●`.

Here an `AGDiagram V` is the combinatorial datum (vertex colours and edge multiplicities) and `AGDiagram.quiver`
is the exchange matrix of `Q(D)` (`b_uv = #(u → v) − #(v → u)`).

We also introduce `QEquiv`: mutation equivalence of exchange matrices on (possibly different) finite index
types, up to a bijection of the index types, and `QEquivPM`: the same up to global reversal of all arrows (the
equivalence of FPST, whose quivers are defined up to simultaneous reversal, FPST Def. 4.1).
-/

namespace QuiverMutation.FPSTConj

open Tang

/-- Colours of the vertices of an A'Campo–Gusein-Zade diagram (FPST Def. 3.1). -/
inductive Col
  | node
  | plus
  | minus
  deriving DecidableEq

/-- The combinatorial data of an A'Campo–Gusein-Zade diagram (FPST Def. 3.1): vertex colours and the number of
edges between two vertices (symmetric in applications; only node–region and `⊕`–`⊖` pairs are used). -/
structure AGDiagram (V : Type*) where
  col : V → Col
  adj : V → V → ℕ

variable {V : Type*}

/-- The quiver of an A'Campo–Gusein-Zade diagram (FPST Def. 4.2): every edge is oriented
`node → ⊕ → ⊖ → node`; `quiver u v = #arrows u → v − #arrows v → u`. -/
def AGDiagram.quiver (G : AGDiagram V) : Matrix V V ℤ := fun u v =>
  match G.col u, G.col v with
  | .node, .plus => (G.adj u v : ℤ)
  | .plus, .node => -(G.adj u v : ℤ)
  | .plus, .minus => (G.adj u v : ℤ)
  | .minus, .plus => -(G.adj u v : ℤ)
  | .minus, .node => (G.adj u v : ℤ)
  | .node, .minus => -(G.adj u v : ℤ)
  | _, _ => 0

/-! ### Mutation equivalence across index types -/

set_option linter.unusedSectionVars false

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- `B` and `B'` (on index types `ι`, `κ`) are mutation equivalent up to a bijection `ι ≃ κ`. -/
def QEquiv (B : Matrix ι ι ℤ) (B' : Matrix κ κ ℤ) : Prop :=
  ∃ e : ι ≃ κ, GMutEquiv B (B'.submatrix e e)

/-- Mutation equivalence up to a bijection and up to global reversal of all arrows (FPST Def. 4.1). -/
def QEquivPM (B : Matrix ι ι ℤ) (B' : Matrix κ κ ℤ) : Prop := QEquiv B B' ∨ QEquiv B (-B')

lemma gmutate_submatrix (e : ι ≃ κ) (k : ι) (B : Matrix κ κ ℤ) :
    gmutate k (B.submatrix e e) = (gmutate (e k) B).submatrix e e := by
  ext i j
  simp only [gmutate, Matrix.submatrix_apply, EmbeddingLike.apply_eq_iff_eq]

lemma gmutateSeq_submatrix (e : ι ≃ κ) (ks : List ι) (B : Matrix κ κ ℤ) :
    gmutateSeq ks (B.submatrix e e) = (gmutateSeq (ks.map e) B).submatrix e e := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    simp only [gmutateSeq, List.foldl_cons, List.map_cons] at *
    rw [gmutate_submatrix, ih]

lemma gmutEquiv_submatrix {B B' : Matrix κ κ ℤ} (h : GMutEquiv B B') (e : ι ≃ κ) :
    GMutEquiv (B.submatrix e e) (B'.submatrix e e) := by
  obtain ⟨ks, π, h⟩ := h
  refine ⟨ks.map e.symm, e.trans (π.trans e.symm), ?_⟩
  rw [gmutateSeq_submatrix]
  have : (ks.map e.symm).map e = ks := by simp [List.map_map]
  rw [this, h]
  ext i j
  simp [grelabel, Matrix.submatrix_apply, Equiv.trans_apply]

theorem QEquiv.refl (B : Matrix ι ι ℤ) : QEquiv B B := ⟨Equiv.refl ι, by simpa using GMutEquiv.refl B⟩

theorem QEquiv.symm {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (h : QEquiv B B') : QEquiv B' B := by
  obtain ⟨e, h⟩ := h
  refine ⟨e.symm, ?_⟩
  have := (gmutEquiv_submatrix h e.symm).symm
  simpa [Matrix.submatrix_submatrix] using this

theorem QEquiv.trans {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} {B'' : Matrix μ μ ℤ}
    (h1 : QEquiv B B') (h2 : QEquiv B' B'') : QEquiv B B'' := by
  obtain ⟨e1, h1⟩ := h1
  obtain ⟨e2, h2⟩ := h2
  refine ⟨e1.trans e2, h1.trans ?_⟩
  have := gmutEquiv_submatrix h2 e1
  simpa [Matrix.submatrix_submatrix, Function.comp_def] using this

theorem QEquiv.of_eq_submatrix {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (e : ι ≃ κ) (h : B = B'.submatrix e e) :
    QEquiv B B' := ⟨e, h ▸ GMutEquiv.refl _⟩

theorem QEquiv.of_gmutate {B : Matrix ι ι ℤ} (k : ι) : QEquiv B (gmutate k B) :=
  ⟨Equiv.refl ι, ⟨[k], 1, by simp [gmutateSeq, grelabel]⟩⟩

theorem QEquiv.neg {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (h : QEquiv B B') : QEquiv (-B) (-B') := by
  obtain ⟨e, ks, π, h⟩ := h
  refine ⟨e, ks, π, ?_⟩
  have hneg : ∀ (k : ι) (M : Matrix ι ι ℤ), gmutate k (-M) = -gmutate k M := by
    intro k M; ext i j
    simp only [gmutate, Matrix.neg_apply]
    split_ifs <;> simp [pos] <;> ring_nf
  have hs : ∀ (ks : List ι) (M : Matrix ι ι ℤ), gmutateSeq ks (-M) = -gmutateSeq ks M := by
    intro ks; induction ks with
    | nil => intro M; rfl
    | cons k ks ih => intro M; simp only [gmutateSeq, List.foldl_cons] at *; rw [hneg, ih]
  rw [hs, h]; ext i j; simp [grelabel]

theorem QEquivPM.refl (B : Matrix ι ι ℤ) : QEquivPM B B := Or.inl (QEquiv.refl B)

theorem QEquivPM.symm {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} (h : QEquivPM B B') : QEquivPM B' B := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right; simpa using h.symm.neg

theorem QEquivPM.trans {B : Matrix ι ι ℤ} {B' : Matrix κ κ ℤ} {B'' : Matrix μ μ ℤ}
    (h1 : QEquivPM B B') (h2 : QEquivPM B' B'') : QEquivPM B B'' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · exact Or.inr (h1.trans h2.neg)
  · left; simpa using h1.trans h2.neg

end QuiverMutation.FPSTConj
