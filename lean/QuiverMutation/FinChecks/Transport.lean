import QuiverMutation.Basic
import QuiverMutation.Tang.Normalize

/-!
# Kernel transport along a word as a matrix

`Tang.St.run ks ⟨B, v⟩` (mutate and transport the column, `Tang/Normalize.lean`) has matrix part
`mutateSeq ks B` and column part `TM ks B *ᵥ v`, where `TM` is the product of Tang's matrices
`Fmat k B` along the word (`Tang.Fmat_mulVec`).  For concrete `B` the matrix `TM ks B` is computed by
`decide`, which turns statements "for every kernel vector" into finite matrix identities.
-/

namespace FinChecks

open QuiverMutation Matrix

/-- The transport matrix of a word (letters applied left to right). -/
def TM {n : ℕ} : List (Fin n) → Mat n → Mat n
  | [], _ => 1
  | k :: ks, B => TM ks (mutate k B) * Tang.Fmat k B

lemma run_cons {n : ℕ} (k : Fin n) (ks : List (Fin n)) (s : Tang.St (Fin n)) :
    Tang.St.run (k :: ks) s = Tang.St.run ks (s.mut k) := rfl

/-- Running a word on a skew matrix: the matrix is mutated and the column is multiplied by `TM`. -/
theorem run_eq {n : ℕ} (ks : List (Fin n)) (B : Mat n) (hB : IsSkew B) (v : Vec n) :
    Tang.St.run ks ⟨B, v⟩ = ⟨mutateSeq ks B, TM ks B *ᵥ v⟩ := by
  induction ks generalizing B v with
  | nil => simp [Tang.St.run, mutateSeq, TM]
  | cons k ks ih =>
    rw [run_cons]
    have hkk : B k k = 0 := by have := hB k k; omega
    have hm : (⟨B, v⟩ : Tang.St (Fin n)).mut k = ⟨mutate k B, Tang.Fmat k B *ᵥ v⟩ := by
      simp only [Tang.St.mut, Tang.Fmat_mulVec hkk]; rfl
    rw [hm, ih _ (mutate_isSkew hB)]
    simp [TM, mutateSeq, mulVec_mulVec]

lemma run_append' {n : ℕ} (ks ls : List (Fin n)) (s : Tang.St (Fin n)) :
    Tang.St.run (ks ++ ls) s = Tang.St.run ls (Tang.St.run ks s) := by
  simp [Tang.St.run, List.foldl_append]

/-- Generic word lemma: if every letter word `lw a` restores `P` and transports the coordinates `E t` to
`E (f a t)`, then the concatenation over a list (last letter first) transports by the composite. -/
theorem run_letters_gen {n : ℕ} {α κ : Type*} (P : Mat n) (E : κ → Vec n) (lw : α → List (Fin n))
    (f : α → κ → κ) (h : ∀ a t, Tang.St.run (lw a) ⟨P, E t⟩ = ⟨P, E (f a t)⟩) (L : List α) (t : κ) :
    Tang.St.run ((L.reverse.map lw).flatten) ⟨P, E t⟩ = ⟨P, E (L.foldr (fun a g => f a ∘ g) id t)⟩ := by
  induction L with
  | nil => simp [Tang.St.run]
  | cons a L ih =>
    rw [List.reverse_cons, List.map_append, List.flatten_append, run_append', ih]
    simpa using h a _

end FinChecks
