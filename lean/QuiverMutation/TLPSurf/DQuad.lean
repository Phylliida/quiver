import QuiverMutation.TLPSurf.DGeom

/-!
# Quadrilaterals of spokes; the two-radius configurations (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips".

* `exists_sector`: a spoke (at its lift by `2n`) has a previous and a next spoke, and the sector
  bases to them are edges.
* `exists_config`: **every label is a diagonal of a quadrilateral** (`QuadD`, `x = ac` or `x = bd`)
  or a radius of a two-radius configuration (two spokes `r_a, r_b`, or a folded pair).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ} {T : Fin m → DArc} (hT : IsDTri n T)
include hT

/-- The sector of a spoke at `P = a + 2n`: the previous spoke `a'` and the next spoke `c'` (`c' ≤ a' + n`,
equality iff there are exactly two spoke classes), with the sector bases edges. -/
theorem exists_sector {k : Fin m} (hk : SpokeLab n T (T k)) :
    ∃ a' c', (T k).a + n < a' ∧ a' < (T k).a + 2 * n ∧ (T k).a + 2 * n < c' ∧ c' < (T k).a + 3 * n ∧
      c' ≤ a' + n ∧ EdgeL n T (a', none) ∧ EdgeL n T (c', none) ∧
      EdgeL n T (a', some ((T k).a + 2 * n)) ∧ EdgeL n T ((T k).a + 2 * n, some c') ∧
      (∀ p, a' < p → p < (T k).a + 2 * n → ¬ EdgeL n T (p, none)) ∧
      (∀ p, (T k).a + 2 * n < p → p < c' → ¬ EdgeL n T (p, none)) := by
  have ck := valid_coord hT k
  set P := (T k).a + 2 * n with hP
  have hPs : EdgeL n T (P, none) := Or.inr ⟨k, sits_of_spoke hk (by unfold Sh; omega)⟩
  -- another spoke class
  obtain ⟨j, hj, hja⟩ : ∃ j, IsRad n (T j) ∧ (T j).a ≠ (T k).a := by
    rcases rad_pair hT hk.1 with ⟨j, hj⟩ | h
    · exfalso; apply hk.2
      refine ⟨(T k).a, ?_⟩
      have hb : (T k).b = (T k).a + n := hk.1
      have ek : T k = ⟨(T k).a, (T k).a + n, (T k).t⟩ := by rw [← hb]
      rw [hb] at hj
      rcases Bool.eq_false_or_eq_true (T k).t with h1 | h1
      · rw [h1] at hj ek; exact ⟨⟨j, hj⟩, ⟨k, ek⟩⟩
      · rw [h1] at hj ek; exact ⟨⟨k, ek⟩, ⟨j, hj⟩⟩
    · exact h
  have hjs : SpokeLab n T (T j) := ⟨hj, hk.2⟩
  have cj := valid_coord hT j
  -- previous spoke
  set S := (Finset.Ico (P - n) P).filter (fun p => EdgeL n T (p, none)) with hS
  have hSne : S.Nonempty := ⟨P - n, by
    simp only [hS, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨le_refl _, by omega⟩, Or.inr ⟨k, by
      have := sits_of_spoke hk (s := n) (by unfold Sh; omega)
      rwa [show (T k).a + n = P - n by omega] at this⟩⟩⟩
  have ha := S.max'_mem hSne
  have hamax : ∀ p ∈ S, p ≤ S.max' hSne := fun p hp => S.le_max' p hp
  set a' := S.max' hSne
  simp only [hS, Finset.mem_filter, Finset.mem_Ico] at ha hamax
  -- next spoke
  set S2 := (Finset.Ioc P (P + n)).filter (fun p => EdgeL n T (p, none)) with hS2
  have hS2ne : S2.Nonempty := ⟨P + n, by
    simp only [hS2, Finset.mem_filter, Finset.mem_Ioc]
    exact ⟨⟨by omega, le_refl _⟩, Or.inr ⟨k, by
      have := sits_of_spoke hk (s := 3 * n) (by unfold Sh; omega)
      rwa [show (T k).a + 3 * n = P + n by omega] at this⟩⟩⟩
  have hc := S2.min'_mem hS2ne
  have hcmin : ∀ p ∈ S2, S2.min' hS2ne ≤ p := fun p hp => S2.min'_le p hp
  set c' := S2.min' hS2ne
  simp only [hS2, Finset.mem_filter, Finset.mem_Ioc] at hc hcmin
  -- the other class lies strictly between
  have hj1 : P - n < (T j).a + n ∧ (T j).a + n < P ∨ P - n < (T j).a + 2 * n ∧ (T j).a + 2 * n < P := by
    omega
  have hj2 : P < (T j).a + 2 * n ∧ (T j).a + 2 * n < P + n ∨ P < (T j).a + 3 * n ∧ (T j).a + 3 * n < P + n := by
    omega
  have ea1 : P - n < a' := by
    rcases hj1 with h | h
    · have := hamax _ ⟨⟨by omega, h.2⟩, Or.inr ⟨j, sits_of_spoke hjs (by unfold Sh; omega)⟩⟩; omega
    · have := hamax _ ⟨⟨by omega, h.2⟩, Or.inr ⟨j, sits_of_spoke hjs (by unfold Sh; omega)⟩⟩; omega
  have ec1 : c' < P + n := by
    rcases hj2 with h | h
    · have := hcmin _ ⟨⟨h.1, by omega⟩, Or.inr ⟨j, sits_of_spoke hjs (by unfold Sh; omega)⟩⟩; omega
    · have := hcmin _ ⟨⟨h.1, by omega⟩, Or.inr ⟨j, sits_of_spoke hjs (by unfold Sh; omega)⟩⟩; omega
  have hcn : c' ≤ a' + n := by
    have := hamax (c' - n) ⟨⟨by omega, by omega⟩, by
      have := edgeS_sub hT (p := c') (by omega) hc.2; exact this⟩
    omega
  -- sector bases
  have base : ∀ u v, (u = a' ∧ v = P) ∨ (u = P ∧ v = c') → EdgeL n T (u, some v) := by
    rintro u v huv
    have hu : EdgeL n T (u, none) := by rcases huv with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [ha.2, hPs]
    have hv : EdgeL n T (v, none) := by rcases huv with ⟨-, rfl⟩ | ⟨-, rfl⟩; exacts [hPs, hc.2]
    by_cases h1 : u + 1 = v
    · exact Or.inl (by simp [h1])
    refine edge_of_free hT (by omega) (by omega) (by omega) (by omega) (fun u' v' he => ?_)
      (fun p hp => ?_)
    · have := noncross_spoke hT hu he
      have := noncross_spoke hT hv he
      omega
    · intro hin
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := hamax p ⟨⟨by omega, hin.2⟩, hp⟩; omega
      · have := hcmin p ⟨⟨hin.1, by omega⟩, hp⟩; omega
  refine ⟨a', c', by omega, ha.1.2, hc.1.1, by omega, hcn, ha.2, hc.2, base _ _ (Or.inl ⟨rfl, rfl⟩),
    base _ _ (Or.inr ⟨rfl, rfl⟩), fun p h1 h2 hp => ?_, fun p h1 h2 hp => ?_⟩
  · have := hamax p ⟨⟨by omega, h2⟩, hp⟩; omega
  · have := hcmin p ⟨⟨h1, by omega⟩, hp⟩; omega

end QuiverMutation.TLP.Punctured
