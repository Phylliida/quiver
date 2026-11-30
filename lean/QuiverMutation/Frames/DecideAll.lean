import QuiverMutation.Frames.Decide

/-!
# Decidability via frames (v4): arbitrary quivers

A disconnected quiver is, after relabelling, a gluing of two nonempty blocks (`disconnected_split`,
`eq_glue_of_split`, `Glue.lean`), and a gluing is mutation-acyclic iff both blocks are
(`mutationAcyclic_glue` and its converse `mutationAcyclic_glue_of`). So the answer for an arbitrary quiver is
`FramesYesAll`: `FramesYes` on a connected quiver, or a split into two nonempty blocks answered recursively. Each split
lowers the size, so the recursion has depth `< n` and finitely many choices at each step.

`framesYesAll_iff`: for every skew-symmetric `B`, `FramesYesAll B ↔ MutationAcyclic B`.

The splitting uses `Glue.lean` (and not `DecideComp`/`DecideTop`), which keeps `SelectExists` out of the import
closure.
-/

namespace QuiverMutation.Frames

open Matrix

variable {n : ℕ}

/-- **The answer YES for an arbitrary quiver**: a connected quiver answered by `FramesYes`, or a relabelling into two
nonempty blocks, each answered recursively. -/
inductive FramesYesAll : {n : ℕ} → Mat n → Prop
  | conn {n : ℕ} {B : Mat n} : IsConnected B → FramesYes B → FramesYesAll B
  | split {k m : ℕ} {B : Mat (k + m)} {B1 : Mat k} {B2 : Mat m} (π : Equiv.Perm (Fin (k + m))) :
      0 < k → 0 < m → relabel π B = glue B1 B2 → FramesYesAll B1 → FramesYesAll B2 → FramesYesAll B

/-- A gluing of mutation-acyclic blocks is mutation-acyclic. -/
lemma mutationAcyclic_glue_of {k m : ℕ} {B1 : Mat k} {B2 : Mat m} (h1 : MutationAcyclic B1)
    (h2 : MutationAcyclic B2) : MutationAcyclic (glue B1 B2) := by
  obtain ⟨l1, σ1, hu1⟩ := h1
  obtain ⟨l2, σ2, hu2⟩ := h2
  refine ⟨l1.map (Fin.castAdd m) ++ l2.map (Fin.natAdd k), glueπ σ1 σ2, ?_⟩
  have e : mutateSeq (l1.map (Fin.castAdd m) ++ l2.map (Fin.natAdd k)) (glue B1 B2) =
      glue (mutateSeq l1 B1) (mutateSeq l2 B2) := by
    have := congrArg Seed.B (seedOf_glue B1 B2 l1 l2)
    simpa only [glueSeed, seedOf_B] using this
  rw [e, relabel_glue]
  exact upper_glue hu1 hu2

lemma mutationAcyclic_of_relabel {B : Mat n} (π : Equiv.Perm (Fin n)) (h : MutationAcyclic (relabel π B)) :
    MutationAcyclic B := by
  have := mutationAcyclic_relabel h π.symm
  rwa [relabel_symm] at this

/-- The blocks of a split skew quiver are skew. -/
lemma isSkew_blocks {k m : ℕ} {B : Mat (k + m)} {B1 : Mat k} {B2 : Mat m} (hB : IsSkew B)
    (π : Equiv.Perm (Fin (k + m))) (he : relabel π B = glue B1 B2) : IsSkew B1 ∧ IsSkew B2 := by
  have hR : IsSkew (relabel π B) := fun i j => hB (π i) (π j)
  rw [he] at hR
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have := hR (Fin.castAdd m a) (Fin.castAdd m b); simpa using this
  · have := hR (Fin.natAdd k a) (Fin.natAdd k b); simpa using this

/-- **(D) The frames procedure decides mutation-acyclicity of every skew-symmetric quiver.** -/
theorem framesYesAll_iff : ∀ (n : ℕ) (B : Mat n), IsSkew B → (FramesYesAll B ↔ MutationAcyclic B) := by
  have hsound : ∀ {n : ℕ} {B : Mat n}, FramesYesAll B → IsSkew B → MutationAcyclic B := by
    intro n B h
    induction h with
    | conn hc hy => intro hB; exact (framesYes_iff hB hc).1 hy
    | split π _ _ he _ _ ih1 ih2 =>
      intro hB
      obtain ⟨hB1, hB2⟩ := isSkew_blocks hB π he
      refine mutationAcyclic_of_relabel π ?_
      rw [he]
      exact mutationAcyclic_glue_of (ih1 hB1) (ih2 hB2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro B hB
  refine ⟨fun h => hsound h hB, fun h => ?_⟩
  by_cases hc : IsConnected B
  · exact .conn hc ((framesYes_iff hB hc).2 h)
  · obtain ⟨k, m, rfl, hk, hm, π, hsplit⟩ := disconnected_split hc
    have hR : IsSkew (relabel π B) := fun i j => hB (π i) (π j)
    have he := eq_glue_of_split hR hsplit
    obtain ⟨hB1, hB2⟩ := isSkew_blocks hB π he
    have hMA := mutationAcyclic_relabel h π
    rw [he] at hMA
    obtain ⟨h1, h2⟩ := mutationAcyclic_glue hB1 hB2 hMA
    exact .split π hk hm he ((ih k (by omega) _ hB1).2 h1) ((ih m (by omega) _ hB2).2 h2)

end QuiverMutation.Frames
