import QuiverMutation.IceComp.Orbit
import QuiverMutation.IceComp.GroupSide
import QuiverMutation.Tang.IceSlice

/-!
# The lower-bound reduction (`ICEC-PROOF.md` §9, lower bound)

For a `G`-word `u` put `w_u = [x, ι(u)]`, `Z_u = φ(w_u) X`, and query the `2^m` targets
`Base(o⁰ ⊙ τ(π), ev Z_u)` (`tgt R π u`, reindexed to `Fin (8m+1)`). **`trivial_iff_reach`**: `u = 1` in `G` iff one
of them is ice-reachable from `B_P` (frozen index last).

(⟹) `u = 1 ⇒ w_u ∈ N` (`N_of_trivial`) `⇒` a block word reaches `ev Z_u` (`reach_of_N`), and its orientation is
some `o⁰ ⊙ τ(π)` (`bst_oπ`). (⟸) an ice-reachable base matrix is reached by a block word (`base_blockReach`,
Cor. 6.2), so its data is `ev(r_β X)`, whence `w_u ∈ N` (`N_of_reach`) and `u = 1` (`trivial_of_N`).
-/

namespace IceComp

open Matrix Tang QuiverMutation

/-- All functions `Fin m → Bool`, as a list. -/
def allBits : (m : ℕ) → List (Fin m → Bool)
  | 0 => [Fin.elim0]
  | m + 1 => (allBits m).flatMap fun f => [Fin.cons false f, Fin.cons true f]

lemma mem_allBits : ∀ (m : ℕ) (π : Fin m → Bool), π ∈ allBits m
  | 0, π => by simp only [allBits, List.mem_singleton]; funext i; exact i.elim0
  | m + 1, π => by
    refine List.mem_flatMap.2 ⟨Fin.tail π, mem_allBits m _, ?_⟩
    have : π = Fin.cons (π 0) (Fin.tail π) := (Fin.cons_self_tail π).symm
    cases h : π 0 <;> rw [h] at this <;> rw [this] <;> simp

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- `w_u = [x, ι(u)]`. -/
def wu (u : WordProblem.Word k) : LW k := commA (xw k) (subst u)

/-- `Z_u = φ(w_u) X`. -/
def Zu (u : WordProblem.Word k) : Matrix (Fin 2) (Fin 2) ℤ := (Rk k).wmat (wu u) * Xm

/-- The target `Base(o⁰ ⊙ τ(π), ev Z_u)` on `Idx m`. -/
def tgtI (π : Fin (mP R) → Bool) (u : WordProblem.Word k) : Matrix (Idx (mP R)) (Idx (mP R)) ℤ :=
  baseM (AP R) (LP R) (oπ (oP (mP R)) π) (evP R (vec2 (Zu u)))

/-- The target on `Fin (8m+1)`. -/
def tgt (π : Fin (mP R) → Bool) (u : WordProblem.Word k) : Mat (8 * mP R + 1) :=
  Matrix.reindex (eqv _) (eqv _) (tgtI R π u)

/-- The `2^m` oracle queries for `u`. -/
def queries (u : WordProblem.Word k) : List (Mat (8 * mP R + 1)) := (allBits (mP R)).map fun π => tgt R π u

lemma none_not_mem_bw {m : ℕ} (β : List (Fin m)) : none ∉ bw β := by
  intro h
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  simp [blk] at hi

lemma exists_map_some {α : Type*} : ∀ l : List (Option α), none ∉ l → ∃ l' : List α, l = l'.map some
  | [], _ => ⟨[], rfl⟩
  | none :: _, h => (h List.mem_cons_self).elim
  | some a :: l, h => by
    obtain ⟨l', hl'⟩ := exists_map_some l fun h' => h (List.mem_cons_of_mem _ h')
    exact ⟨a :: l', by rw [hl']; rfl⟩

lemma iceReach_reindex {m : ℕ} (B C : Matrix (Idx m) (Idx m) ℤ) :
    IceSlice.IceReach (Fin.last (8 * m)) (Matrix.reindex (eqv m) (eqv m) B) (Matrix.reindex (eqv m) (eqv m) C) ↔
      IceSlice.IceReach none B C := by
  constructor
  · rintro ⟨ks, hks, h⟩
    refine ⟨ks.map (eqv m).symm, ?_, ?_⟩
    · intro hn
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hn
      apply hks
      rw [← eqv_none m, ← e, Equiv.apply_symm_apply]; exact ha
    · apply (Matrix.reindex (eqv m) (eqv m)).injective
      rw [reindex_gmutateSeq, List.map_map, show (eqv m) ∘ (eqv m).symm = id from funext fun x => by simp,
        List.map_id, mutateSeq_eq_gmutateSeq, h]
  · rintro ⟨ks, hks, h⟩
    refine ⟨ks.map (eqv m), ?_, ?_⟩
    · intro hn
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hn
      rw [← eqv_none m] at e
      rw [(eqv m).injective e] at ha
      exact hks ha
    · rw [← mutateSeq_eq_gmutateSeq, ← reindex_gmutateSeq, h]

lemma data_of_baseM_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o o' : Fin m → Fin m → ℤ}
    {x x' : Fin m → ℤ} (h : baseM A L o x = baseM A L o' x') : x = x' := by
  funext j
  have := congrFun (congrFun h none) (some (j, 0))
  simpa [baseM, uu] using this

/-- **The lower-bound equivalence**: `u = 1` in `G` iff some query is ice-reachable from `B_P`. -/
theorem trivial_iff_reach (u : WordProblem.Word k) :
    WordProblem.IsTrivial R u ↔ ∃ C ∈ queries R u, IceSlice.IceReach (Fin.last (8 * mP R)) (BP R) C := by
  constructor
  · intro hu
    obtain ⟨β, hβ⟩ := reach_of_N R (wu u) (N_of_trivial R u hu) (oP (mP R))
    obtain ⟨π, hπ⟩ := bst_oπ (AP R) (oP_diag (mP R)) β (fun _ => false) (xP R)
    rw [oπ_false] at hπ
    refine ⟨tgt R π u, List.mem_map.2 ⟨π, mem_allBits _ π, rfl⟩, ?_⟩
    rw [BP, tgt, iceReach_reindex]
    refine ⟨bw β, none_not_mem_bw β, ?_⟩
    rw [BI, bw_base (pairHyp R) β (oP (mP R), xP R) (isOrient_oP _), hπ, hβ]
    rfl
  · rintro ⟨C, hC, hreach⟩
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hC
    rw [BP, tgt, iceReach_reindex] at hreach
    obtain ⟨ks, hks, hEq⟩ := hreach
    obtain ⟨ks', rfl⟩ := exists_map_some ks hks
    have hprin : prin (gmutateSeq (ks'.map some) (baseM (AP R) (LP R) (oP (mP R)) (xP R))) =
        P0 (AP R) (LP R) (oπ (oP (mP R)) π) := by
      rw [show baseM (AP R) (LP R) (oP (mP R)) (xP R) = BI R from rfl, hEq, tgtI, prin_baseM]
    obtain ⟨β, hβ⟩ := base_blockReach (pairHyp R) (isOrient_oP _) (big R) (one_lt_mP R) (xP R) ks' _ hprin
    rw [bw_base (pairHyp R) β (oP (mP R), xP R) (isOrient_oP _)] at hβ
    rw [show baseM (AP R) (LP R) (oP (mP R)) (xP R) = BI R from rfl, hEq, tgtI] at hβ
    have hdata := data_of_baseM_eq hβ
    exact trivial_of_N R u (N_of_reach R (wu u) (oP (mP R)) β hdata.symm)

end IceComp
