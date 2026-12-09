import QuiverMutation.FeST.Less3

/-!
# Mutation-finite quivers with three vertices (SURF3, FeST part (3e))

**[DO, Thm 4]** (Assem–Brüstle–Blanc-Centi–Schiffler; FeST §8): a connected 3-vertex quiver is mutation-finite
iff it is of type `A₃`, `Ã₂` or the Markov quiver `Z₃`; in labelled form: iff its triple
`(b₀₁, b₁₂, b₂₀)` is one of the 28 triples of `allowed3` (all orientations of the path and of the triangle
with single edges, the oriented triangles with weights `(1,1,2)`, and the oriented triangle `(2,2,2)`).

* "if": `allowed3` is closed under mutation (`allowed3_closed`, `decide`), so all entries stay `≤ 2`.
* "only if": by FeST Thm 2.6 (`fest_thm_2_6`) all weights are `≤ 2`; each of the 84 remaining connected
  triples reaches an entry `≥ 3` after at most 3 mutations (`bad3`, `decide`).

Consequence (`tri_allowed_of_mutFinite`): every connected 3-vertex full subquiver of a mutation-finite quiver
is in `allowed3` — the local filter for the enumerations of [FeST, §5–6].
-/

namespace QuiverMutation.FeST

open QuiverMutation.BBH

/-- The labelled triples `(b₀₁, b₁₂, b₂₀)` of connected mutation-finite 3-vertex quivers. -/
def allowed3 : List (ℤ × ℤ × ℤ) := [(-2, -2, -2), (-2, -1, -1), (-1, -2, -1), (-1, -1, -2), (-1, -1, -1), (-1, -1, 0), (-1, -1, 1), (-1, 0, -1), (-1, 0, 1), (-1, 1, -1), (-1, 1, 0), (-1, 1, 1), (0, -1, -1), (0, -1, 1), (0, 1, -1), (0, 1, 1), (1, -1, -1), (1, -1, 0), (1, -1, 1), (1, 0, -1), (1, 0, 1), (1, 1, -1), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 1), (2, 1, 1), (2, 2, 2)]

/-- Connectedness of a 3-vertex quiver. -/
def Conn3 (x y z : ℤ) : Prop := (x ≠ 0 ∧ y ≠ 0) ∨ (y ≠ 0 ∧ z ≠ 0) ∨ (x ≠ 0 ∧ z ≠ 0)

instance (x y z : ℤ) : Decidable (Conn3 x y z) := by unfold Conn3; infer_instance

/-- The triple of a 3-vertex quiver. -/
def tri (B : Mat 3) : ℤ × ℤ × ℤ := (B 0 1, B 1 2, B 2 0)

/-- Mutation sequences of length `1 … 3`. -/
def paths3 : List (List (Fin 3)) :=
  [[0], [1], [2]] ++ ((List.finRange 3).flatMap fun a => (List.finRange 3).map fun b => [a, b]) ++
    ((List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => [a, b, c])

theorem allowed3_closed : ∀ t ∈ allowed3, ∀ k : Fin 3, tri (mutate k (cycQ t.1 t.2.1 t.2.2)) ∈ allowed3 := by
  decide

theorem allowed3_le_two : ∀ t ∈ allowed3, |t.1| ≤ 2 ∧ |t.2.1| ≤ 2 ∧ |t.2.2| ≤ 2 := by decide

theorem bad3 : ∀ x ∈ Finset.Icc (-2 : ℤ) 2, ∀ y ∈ Finset.Icc (-2 : ℤ) 2, ∀ z ∈ Finset.Icc (-2 : ℤ) 2,
    Conn3 x y z → (x, y, z) ∉ allowed3 → ∃ ks ∈ paths3, ∃ i j : Fin 3, 3 ≤ |mutateSeq ks (cycQ x y z) i j| := by
  decide +kernel

lemma tri_cycQ (x y z : ℤ) : tri (cycQ x y z) = (x, y, z) := rfl

lemma qconn_of_mid {B : Mat 3} (hB : IsSkew B) (b : Fin 3) (h : ∀ v, v = b ∨ B v b ≠ 0) : QConn B := by
  have toB : ∀ v, Relation.ReflTransGen (fun a c => B a c ≠ 0) v b := by
    intro v
    rcases h v with rfl | hv
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hv
  have fromB : ∀ w, Relation.ReflTransGen (fun a c => B a c ≠ 0) b w := by
    intro w
    rcases h w with rfl | hw
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (by rw [hB]; exact neg_ne_zero.2 hw)
  exact fun v w => (toB v).trans (fromB w)

lemma qconn_of_conn3 {B : Mat 3} (hB : IsSkew B) (hc : Conn3 (B 0 1) (B 1 2) (B 2 0)) : QConn B := by
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine qconn_of_mid hB 1 fun v => ?_
    fin_cases v
    · exact Or.inr h1
    · exact Or.inl rfl
    · right; show B 2 1 ≠ 0; rw [hB]; exact neg_ne_zero.2 h2
  · refine qconn_of_mid hB 2 fun v => ?_
    fin_cases v
    · right; show B 0 2 ≠ 0; rw [hB]; exact neg_ne_zero.2 h2
    · exact Or.inr h1
    · exact Or.inl rfl
  · refine qconn_of_mid hB 0 fun v => ?_
    fin_cases v
    · exact Or.inl rfl
    · right; show B 1 0 ≠ 0; rw [hB]; exact neg_ne_zero.2 h1
    · exact Or.inr h2

/-- **[DO, Thm 4]** (labelled form): a connected 3-vertex quiver is mutation-finite iff its triple is one of
the 28 triples of `allowed3` (types `A₃`, `Ã₂`, `Z₃`). -/
theorem do_thm_4 (B : Mat 3) (hB : IsSkew B) (hc : Conn3 (B 0 1) (B 1 2) (B 2 0)) :
    MutFinite B ↔ tri B ∈ allowed3 := by
  have hBc : B = cycQ (B 0 1) (B 1 2) (B 2 0) := eq_cycQ_of_isSkew hB
  constructor
  · intro hfin
    have hb := (fest_thm_2_6 B hB (qconn_of_conn3 hB hc) le_rfl).1 hfin
    have h01 := hb [] 0 1; have h12 := hb [] 1 2; have h20 := hb [] 2 0
    simp only [mutateSeq, List.foldl_nil] at h01 h12 h20
    by_contra hnot
    obtain ⟨ks, -, i, j, hij⟩ := bad3 (B 0 1) (Finset.mem_Icc.2 (abs_le.1 h01)) (B 1 2)
      (Finset.mem_Icc.2 (abs_le.1 h12)) (B 2 0) (Finset.mem_Icc.2 (abs_le.1 h20)) hc hnot
    rw [← hBc] at hij
    have := hb ks i j
    omega
  · intro ht
    apply mutFinite_of_bounded
    have key : ∀ ks : List (Fin 3), IsSkew (mutateSeq ks B) ∧ tri (mutateSeq ks B) ∈ allowed3 := by
      intro ks
      induction ks using List.reverseRecOn with
      | nil => exact ⟨hB, ht⟩
      | append_singleton ks k ih =>
        obtain ⟨hs, hm⟩ := ih
        rw [mutateSeq_append]
        simp only [mutateSeq, List.foldl_cons, List.foldl_nil]
        refine ⟨mutate_isSkew hs, ?_⟩
        have := allowed3_closed _ hm k
        simp only [tri] at this ⊢
        rwa [← eq_cycQ_of_isSkew hs] at this
    intro ks i j
    obtain ⟨hs, hm⟩ := key ks
    obtain ⟨a1, a2, a3⟩ := allowed3_le_two _ hm
    have e := eq_cycQ_of_isSkew hs
    show |mutateSeq ks B i j| ≤ 2
    rw [e]
    simp only [tri] at a1 a2 a3
    fin_cases i <;> fin_cases j <;> simp [cycQ, abs_neg] <;> assumption

/-- **Local filter**: connected 3-vertex full subquivers of mutation-finite quivers are in `allowed3`. -/
theorem tri_allowed_of_mutFinite {n : ℕ} {B : Mat n} (hB : IsSkew B) (hfin : MutFinite B) (g : Fin 3 ↪ Fin n)
    (hc : Conn3 (B (g 0) (g 1)) (B (g 1) (g 2)) (B (g 2) (g 0))) :
    (B (g 0) (g 1), B (g 1) (g 2), B (g 2) (g 0)) ∈ allowed3 :=
  (do_thm_4 (B.submatrix g g) (fun i j => hB _ _) hc).1 (hfin.submatrix g)

end QuiverMutation.FeST
