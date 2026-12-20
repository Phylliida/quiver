import QuiverMutation.TLP.Index
import QuiverMutation.TLP.Acyc

/-!
# Degree tracking for the TLP criteria of surface models (TLPSURF, general part)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "A difference-inequality description for general
mutation-acyclic matrices" (the one-move degree rules) and "All ranks of type A" (sufficiency by a
family of height functions).

* `HasCut B o D`: the order `o` has cut degrees `D` on the arrows of `B`.
* `dstep B k D s`: the degrees after a proper mutation at `k` with sign `s` (`0` for `μ_k^+`, `1` for
  `μ_k^-`): a reversed in-arrow `k → j` gets `1 - s - D j k`, a reversed out-arrow `i → k` gets
  `s - D k i`, surviving arrows keep their degree, a new arrow `i → k → j` gets `D i k + D k j`.
* `hasCut_lStep`: every linear proper mutation moves the degrees by `dstep` with some sign.
* `exists_step`: from a totally proper order with degrees `D`, a sign `s` is legal as soon as the
  degrees `dstep B k D s` lie in `{0,1}` on the arrows of `mutate k B`.
* `family_tlpOnline`, `family_run`: a family of matrices with prescribed `{0,1}` degree functions,
  closed under one step at every index, makes every totally proper order with those degrees online
  TLP, and gives runs along every word staying in the family.
-/

namespace QuiverMutation.TLP

open QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The order `o` has cut degrees `D` on the arrows of `B`. -/
def HasCut (B : Mat n) (o : Equiv.Perm (Fin n)) (D : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, 0 < B i j → cutDeg o i j = D i j

/-- Degrees after a proper mutation at `k` with sign `s` (`0` plus, `1` minus). -/
def dstep (B : Mat n) (k : Fin n) (D : Fin n → Fin n → ℤ) (s : ℤ) (i j : Fin n) : ℤ :=
  if i = k then 1 - s - D j k
  else if j = k then s - D k i
  else if 0 < B i j then D i j else D i k + D k j

lemma HasCut.of_lwEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    {D : Fin n → Fin n → ℤ} (h : HasCut B o D) (he : LWEquiv B o o') : HasCut B o' D :=
  fun i j hij => by rw [← (lwEquiv_iff_cutDeg hB).1 he i j hij]; exact h i j hij

lemma HasCut.mem {B : Mat n} {o : Equiv.Perm (Fin n)} {D : Fin n → Fin n → ℤ} (h : HasCut B o D)
    {i j : Fin n} (hij : 0 < B i j) : D i j = 0 ∨ D i j = 1 := by
  rw [← h i j hij]; exact cutDeg_mem o i j

lemma hasCut_mutPlus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    {D : Fin n → Fin n → ℤ} (h : PlusAt B o k) (hd : HasCut B o D) :
    HasCut (mutate k B) (mutPlus B o k) (dstep B k D 0) := by
  have := hasDeg_mutPlus hB h (g := D) (p := 0) (fun i j hij => by simp [hd i j hij])
  intro i j hij
  rw [this i j hij]
  unfold fstep dstep
  split_ifs <;> simp

lemma hasCut_mutMinus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    {D : Fin n → Fin n → ℤ} (h : MinusAt B o k) (hd : HasCut B o D) :
    HasCut (mutate k B) (mutMinus B o k) (dstep B k D 1) := by
  have := hasDeg_mutMinus hB h (g := D) (p := 0) (fun i j hij => by simp [hd i j hij])
  intro i j hij
  rw [this i j hij]
  unfold fstep dstep
  by_cases hi : i = k
  · subst hi
    have hj : j ≠ i := by
      intro e; subst e; rw [mutate_apply_k_left] at hij; have := hB j j; omega
    simp [Function.update_of_ne hj]
  · by_cases hj : j = k
    · subst hj; simp [hi]; ring
    · simp [hi, hj]

/-- **Every linear proper mutation moves the degrees by `dstep`** with sign `0` (plus) or `1`
(minus). -/
theorem hasCut_lStep {B : Mat n} (hB : IsSkew B) {o o₂ : Equiv.Perm (Fin n)} {k : Fin n}
    (h : LStep B o k o₂) {D : Fin n → Fin n → ℤ} (hd : HasCut B o D) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ HasCut (mutate k B) o₂ (dstep B k D s) := by
  cases h with
  | plus hp => exact ⟨0, Or.inl rfl, hasCut_mutPlus hB hp hd⟩
  | minus hm => exact ⟨1, Or.inr rfl, hasCut_mutMinus hB hm hd⟩

/-- **A legal sign from the degrees**: if the degrees `dstep B k D s` lie in `{0,1}` on the arrows
of `mutate k B`, the move with sign `s` can be performed from (a linear wiggle of) a totally proper
order with degrees `D`. -/
theorem exists_step {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (ho : TotallyProper B o)
    {D : Fin n → Fin n → ℤ} (hd : HasCut B o D) {k : Fin n} {s : ℤ} (hs : s = 0 ∨ s = 1)
    (hE : ∀ i j, 0 < mutate k B i j → 0 ≤ dstep B k D s i j) :
    ∃ o₁ o₂, LWEquiv B o o₁ ∧ LStep B o₁ k o₂ ∧ IsProperAt B o₁ k ∧
      TotallyProper (mutate k B) o₂ ∧ HasCut (mutate k B) o₂ (dstep B k D s) := by
  have hΛ := fn_cor_14_10 hB ho
  rcases hs with rfl | rfl
  · have hout : ∀ j, 0 < B k j → cutDeg o k j = 0 := by
      intro j hj
      have hjk : 0 < mutate k B j k := by rw [mutate_apply_k_right, hB k j]; omega
      have := hE j k hjk
      have hjne : j ≠ k := (ne_of_pos hB hj).symm
      simp only [dstep, if_neg hjne, if_true] at this
      have e := hd k j hj
      have := cutDeg_mem o k j
      omega
    obtain ⟨o₁, h1, hp⟩ := exists_plusAt hB hΛ hout
    refine ⟨o₁, mutPlus B o₁ k, h1, .plus hp, ?_, ?_, hasCut_mutPlus hB hp (hd.of_lwEquiv hB h1)⟩
    · exact (isProperAt_iff_plusAt_or_minusAt hB o₁ k).2 (Or.inl hp)
    · exact TotallyProper.of_pmClass (TotallyProper.of_lwEquiv ho h1) ((LStep.plus hp).pmClass hB)
  · have hin : ∀ i, 0 < B i k → cutDeg o i k = 0 := by
      intro i hi
      have hik : 0 < mutate k B k i := by rw [mutate_apply_k_left, hB i k]; omega
      have := hE k i hik
      simp only [dstep, if_true] at this
      have e := hd i k hi
      have := cutDeg_mem o i k
      omega
    obtain ⟨o₁, h1, hm⟩ := exists_minusAt hB hΛ hin
    refine ⟨o₁, mutMinus B o₁ k, h1, .minus hm, ?_, ?_, hasCut_mutMinus hB hm (hd.of_lwEquiv hB h1)⟩
    · exact (isProperAt_iff_plusAt_or_minusAt hB o₁ k).2 (Or.inr hm)
    · exact TotallyProper.of_pmClass (TotallyProper.of_lwEquiv ho h1) ((LStep.minus hm).pmClass hB)

/-! ### Families closed under one step -/

section Family

variable {X : Type*} (Bx : X → Mat n) (Dx : X → Fin n → Fin n → ℤ) (nxt : X → Fin n → X)

/-- The states reached along a word. -/
def nxtSeq (x : X) (ks : List (Fin n)) : X := ks.foldl nxt x

variable {Bx Dx nxt}

lemma Bx_nxtSeq (hmut : ∀ x k, Bx (nxt x k) = mutate k (Bx x)) :
    ∀ (ks : List (Fin n)) (x : X), Bx (nxtSeq nxt x ks) = mutateSeq ks (Bx x)
  | [], _ => rfl
  | k :: ks, x => by
    simp only [nxtSeq, List.foldl_cons, mutateSeq_cons] at *
    rw [← hmut x k]; exact Bx_nxtSeq hmut ks (nxt x k)

/-- One step inside a family: linear properness and a run of every single letter staying in the
family. -/
theorem family_step (hskew : ∀ x, IsSkew (Bx x)) (hmut : ∀ x k, Bx (nxt x k) = mutate k (Bx x))
    (hstep : ∀ x k, ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
      ∀ i j, 0 < Bx (nxt x k) i j → 0 ≤ Dx (nxt x k) i j ∧
        dstep (Bx x) k (Dx x) s i j = Dx (nxt x k) i j)
    {x : X} {o : Equiv.Perm (Fin n)} (ho : TotallyProper (Bx x) o) (hd : HasCut (Bx x) o (Dx x)) :
    LinProper (Bx x) o ∧ ∀ k, ∃ o', LRun (Bx x) o [k] o' ∧ TotallyProper (Bx (nxt x k)) o' ∧
      HasCut (Bx (nxt x k)) o' (Dx (nxt x k)) := by
  have key : ∀ k, ∃ o₁ o₂, LWEquiv (Bx x) o o₁ ∧ LStep (Bx x) o₁ k o₂ ∧ IsProperAt (Bx x) o₁ k ∧
      TotallyProper (Bx (nxt x k)) o₂ ∧ HasCut (Bx (nxt x k)) o₂ (Dx (nxt x k)) := by
    intro k
    obtain ⟨s, hs, hE⟩ := hstep x k
    obtain ⟨o₁, o₂, h1, h2, h3, h4, h5⟩ := exists_step (hskew x) ho hd hs (k := k)
      (fun i j hij => by
        rw [← hmut] at hij; rw [(hE i j hij).2]; exact (hE i j hij).1)
    refine ⟨o₁, o₂, h1, h2, h3, by rw [hmut]; exact h4, fun i j hij => ?_⟩
    rw [hmut] at hij
    rw [h5 i j hij, (hE i j (by rw [hmut]; exact hij)).2]
  refine ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨o₁, -, h1, -, h3, -⟩ := key k
    exact ⟨o₁, h1, h3⟩
  · obtain ⟨o₁, o₂, h1, h2, -, h4, h5⟩ := key k
    exact ⟨o₂, .cons h1 h2 (.nil (LWEquiv.refl _ _)), h4, h5⟩

/-- Runs along every word staying in the family. -/
theorem family_run (hskew : ∀ x, IsSkew (Bx x)) (hmut : ∀ x k, Bx (nxt x k) = mutate k (Bx x))
    (hstep : ∀ x k, ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
      ∀ i j, 0 < Bx (nxt x k) i j → 0 ≤ Dx (nxt x k) i j ∧
        dstep (Bx x) k (Dx x) s i j = Dx (nxt x k) i j) :
    ∀ (ks : List (Fin n)) (x : X) (o : Equiv.Perm (Fin n)), TotallyProper (Bx x) o →
      HasCut (Bx x) o (Dx x) → ∃ o', LRun (Bx x) o ks o' ∧
        TotallyProper (Bx (nxtSeq nxt x ks)) o' ∧ HasCut (Bx (nxtSeq nxt x ks)) o' (Dx (nxtSeq nxt x ks))
  | [], x, o, ho, hd => ⟨o, .nil (LWEquiv.refl _ _), ho, hd⟩
  | k :: ks, x, o, ho, hd => by
    obtain ⟨-, h⟩ := family_step hskew hmut hstep ho hd
    obtain ⟨o₁, h1, h2, h3⟩ := h k
    obtain ⟨o', h4, h5, h6⟩ := family_run hskew hmut hstep ks (nxt x k) o₁ h2 h3
    refine ⟨o', ?_, h5, h6⟩
    have e : mutateSeq [k] (Bx x) = Bx (nxt x k) := by rw [hmut]; rfl
    rw [← e] at h4
    exact LRun.append (ks := [k]) h1 h4

/-- **Online TLP from a family** [P10-PROOF, type A sufficiency]: every totally proper order with the
degrees of a member of a family closed under one step (with `{0,1}` degrees) is online TLP. -/
theorem family_tlpOnline (hskew : ∀ x, IsSkew (Bx x)) (hmut : ∀ x k, Bx (nxt x k) = mutate k (Bx x))
    (hstep : ∀ x k, ∃ s : ℤ, (s = 0 ∨ s = 1) ∧
      ∀ i j, 0 < Bx (nxt x k) i j → 0 ≤ Dx (nxt x k) i j ∧
        dstep (Bx x) k (Dx x) s i j = Dx (nxt x k) i j)
    {x : X} {o : Equiv.Perm (Fin n)} (ho : TotallyProper (Bx x) o) (hd : HasCut (Bx x) o (Dx x)) :
    TLPOnline (Bx x) o := by
  refine ⟨fun B o => ∃ x, Bx x = B ∧ TotallyProper B o ∧ HasCut B o (Dx x),
    fun B o ⟨x, hx, ho, hd⟩ => ?_, ⟨x, rfl, ho, hd⟩⟩
  subst hx
  obtain ⟨h1, h2⟩ := family_step hskew hmut hstep ho hd
  refine ⟨h1, fun k => ?_⟩
  obtain ⟨o', h3, h4, h5⟩ := h2 k
  refine ⟨o', h3, nxt x k, hmut x k, ?_, ?_⟩
  · rw [← hmut]; exact h4
  · rw [← hmut]; exact h5

end Family

end QuiverMutation.TLP
