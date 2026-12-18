import QuiverMutation.Paper.Main.Complete
import QuiverMutation.Paper.Main.Components
import QuiverMutation.Paper.Leaf.Main

/-!
# Paper Theorem 8.2 and Theorem 1.1 (correctness)

* `thm_8_2`: Algorithm 8.1 (`alg81 C`, for every admissible choice `C`; `alg_8_1` for the canonical one)
  answers yes iff the connected quiver `B` is mutation-acyclic.
* `algMain`: Algorithm 8.1 applied to each connected component (§8.1; components with one vertex are
  acyclic), via the component recursion `Dyadic.decideCompD`.
* `thm_1_1`: correctness part of Theorem 1.1: `algMain` decides whether a quiver is mutation-acyclic.
  (The bit-operation bound of Theorem 1.1 is Theorem 8.3, not formalized here.)
-/

namespace QuiverMutation.Paper

open Matrix

variable {n m : ℕ}

/-- If `S` is not positive semidefinite, it is indefinite (it has `2` on the diagonal). -/
lemma indefinite_of_not_psd {B : Mat (m + 1)} (hB : IsSkew B) (h : ¬ (toReal (Smat B)).PosSemidef) :
    Indefinite (Smat B) := by
  obtain ⟨-, hsym, hdiag, -⟩ := text_4_S hB
  have hH : (toReal (Smat B)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← toReal_transpose, hsym]
  rw [posSemidef_iff_dotProduct_mulVec] at h
  push Not at h
  obtain ⟨x, hx⟩ := h hH
  refine ⟨⟨x, by simpa using hx⟩, ⟨Pi.single 0 1, ?_⟩⟩
  simp [toReal, hdiag]

/-- **Theorem 8.2 (thm:correct).** Algorithm 8.1 answers yes if and only if the quiver is
mutation-acyclic: for every skew-symmetric connected `B` and every admissible choice `C` of the steps the
paper leaves open (`Choices`). -/
theorem thm_8_2 (C : Choices) {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    alg81 C B = true ↔ MutationAcyclic B := by
  classical
  unfold alg81
  split_ifs with hpsd
  · rw [List.any_eq_true]
    constructor
    · rintro ⟨v, -, hv⟩
      exact lemma_7_1_a hB v (runCore_sound (Leaf.isSkew_leafExt hB _) hv)
    · intro hma
      obtain ⟨v, hv⟩ := (cor_7_3 hB hconn hpsd).1.1 hma
      obtain ⟨hind, hc⟩ := lemma_7_1_c hB v
      exact ⟨v, List.mem_finRange v, runCore_complete C (Leaf.isSkew_leafExt hB _) (hc hconn) hv hind⟩
  · exact ⟨runCore_sound hB, fun hma => runCore_complete C hB hconn hma (indefinite_of_not_psd hB hpsd)⟩

/-- **Theorem 8.2** for `alg_8_1` (the canonical choices). -/
theorem thm_8_2_canon {B : Mat (m + 1)} (hB : IsSkew B) (hconn : IsConnected B) :
    alg_8_1 B = true ↔ MutationAcyclic B :=
  thm_8_2 Choices.canon hB hconn

/-- Algorithm 8.1 on a connected quiver; quivers with at most one vertex are acyclic (yes). -/
noncomputable def algConn (C : Choices) : ∀ {k : ℕ}, Mat k → Bool
  | 0, _ => true
  | 1, _ => true
  | _ + 2, B => alg81 C B

/-- **The algorithm of Theorem 1.1**: Algorithm 8.1 applied to each connected component (§8.1): the
component of vertex `0`, then the remaining vertices recursively (`Dyadic.decideCompD`); the answer is yes
iff every component gets the answer yes. -/
noncomputable def algMain (C : Choices) (B : Mat n) : Bool := Dyadic.decideCompD (algConn C) n B

lemma algConn_iff (C : Choices) {k : ℕ} (B : Mat k) (hB : IsSkew B) (hconn : IsConnected B) :
    algConn C B = true ↔ MutationAcyclic B := by
  match k, B with
  | 0, B => exact iff_of_true rfl ⟨[], 1, fun i => i.elim0⟩
  | 1, B =>
    refine iff_of_true rfl ⟨[], 1, fun i j hij => ?_⟩
    exact absurd hij (by fin_cases i; fin_cases j; decide)
  | k + 2, B => exact thm_8_2 C hB hconn

/-- **Theorem 1.1 (thm:main), correctness.** The algorithm `algMain` (Algorithm 8.1 on each connected
component) decides whether a quiver is mutation-acyclic: for every skew-symmetric `B` and every admissible
choice `C`, it answers yes iff `B` is mutation-acyclic. (Deterministic: `algMain C` is a function of `B`.
The bound `O(n²⁷ log⁴(n(β+2)))` on bit operations is Theorem 8.3, not formalized here.) -/
theorem thm_1_1 (C : Choices) {B : Mat n} (hB : IsSkew B) : algMain C B = true ↔ MutationAcyclic B :=
  Dyadic.decideCompD_iff (algConn C) (fun B hB hc => algConn_iff C B hB hc) n B hB

/-- **Theorem 1.1, correctness**, with the canonical choices. -/
theorem thm_1_1_canon {B : Mat n} (hB : IsSkew B) : algMain Choices.canon B = true ↔ MutationAcyclic B :=
  thm_1_1 Choices.canon hB

end QuiverMutation.Paper
