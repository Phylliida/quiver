import QuiverMutation.Irrational.GenPositive
import Mathlib.NumberTheory.Pell

/-!
# Every real quadratic field occurs as the field of an irrational persistent ray

`docs/mutation-equivalence/orbit/IRRATIONAL.md` §7. For every nonsquare positive integer `D`,
Pell's theorem (`Pell.Solution₁.exists_pos_of_not_isSquare`) gives `m² - D k² = 1` with `m > 1`, `k > 0`.
The ten-vertex all-even matrix `Bg m p` (any even `p > 2m`) has no genuine labelled loops; its
persistent cone `Kinf` is a ray, nonzero, without nonzero rational points, and the projective
coordinates `v i / v 1` of every nonzero point of it generate exactly `ℚ(√D)`. Choosing
`p = 2(⟨m, D⟩ + 1)` (Cantor pairing) makes the family pairwise mutation-inequivalent.
The same holds for the strictly positive base point `Y = μ₉ μ₈ (Bg m p)` with a permanent
marker vertex.
-/
namespace Persistent.Gen
open Matrix Tang Restoring QuiverMutation QuiverMutation.PolyArea IntermediateField
noncomputable section

/-- The conclusion of IRRATIONAL.md §7 for a ten-vertex matrix `A` and a real number `x`:
`A` is skew-symmetric and all-even, has no genuine labelled loops, its persistent cone is
nonzero, the projective coordinates of each nonzero point of the cone are irrational in the
first ratio and generate `ℚ(x)`, and the cone has no nonzero rational point. -/
def QuadRay (A : Mat 10) (x : ℝ) : Prop :=
  GIsSkew A ∧ (∀ i j, Even (A i j)) ∧
  (∀ w, gmutateSeq w A = A → Moves A w []) ∧
  (∃ v, v ≠ 0 ∧ Kinf A v) ∧
  (∀ v, Kinf A v → v ≠ 0 →
    Irrational (v 0 / v 1) ∧ adjoin ℚ (Set.range fun i => v i / v 1) = ℚ⟮x⟯) ∧
  (∀ q : I → ℚ, Kinf A (fun i => (q i : ℝ)) → q = 0)

/-- Transport has integer coefficients, so it preserves any intermediate field. -/
lemma rtransportSeq_mem (K : IntermediateField ℚ ℝ) (w : List I) (A : Mat 10) (v : I → ℝ)
    (hv : ∀ i, v i ∈ K) : ∀ i, rtransportSeq w A v i ∈ K := by
  induction w generalizing A v with
  | nil => exact hv
  | cons k w ih =>
    apply ih
    intro i
    by_cases e : i = k
    · subst e; simp only [rtransport, Function.update_self]
      exact sub_mem (sum_mem fun j _ => mul_mem (intCast_mem _ _) (hv j)) (hv i)
    · simp only [rtransport, Function.update_of_ne e]; exact hv i

variable {m p : ℤ}

/-- §7 for the parameters `(m,p)`: `Bg m p` realizes `ℚ(√D)` whenever `m² - D k² = 1`. -/
theorem quadRay_Bg (hm : 2 ≤ m) (hp : 2*m < p) (hpe : Even p) {D k : ℤ}
    (hk : 0 < k) (hpell : m^2 - D*k^2 = 1) : QuadRay (Bg m p) (Real.sqrt D) := by
  refine ⟨skewB m p, evenB m hpe, unlooped hm hp hpe,
    ⟨(init m p).v, ?_, (ray hm hp hpe _).mpr ⟨1, zero_le_one, by simp⟩⟩, ?_, no_rat hm hp⟩
  · intro he; exact one_ne_zero (show (1:ℝ) = 0 from congrFun he 1)
  · intro v hv hv0
    obtain ⟨t,_,rfl⟩ := (ray hm hp hpe v).mp hv
    have ht : t ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
    refine ⟨?_, (adjoin_ray ht).trans (adjoin_ag hk hpell)⟩
    have : (t • (init m p).v) 0 / (t • (init m p).v) 1 = ag m := by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (init m p).v 1 = 1 from rfl, show (init m p).v 0 = ag m from rfl, mul_one,
        mul_div_cancel_left₀ _ ht]
    rw [this]; exact irr hm

/-- The positive variant: `Y = μ₉ μ₈ (Bg m p)` additionally has a strictly positive point in
its persistent cone and the permanent marker: every reachable matrix has
`p ≤ |b₈ᵢ|` for all `i ≠ 8`. -/
theorem quadRay_Y (hm : 2 ≤ m) (hp : 2*m < p) (hpe : Even p) {D k : ℤ}
    (hk : 0 < k) (hpell : m^2 - D*k^2 = 1) :
    QuadRay (Y m p).B (Real.sqrt D) ∧ (∃ v, (∀ i, 0 < v i) ∧ Kinf (Y m p).B v) ∧
    (∀ w i, i ≠ (8:I) → p ≤ |gmutateSeq w (Y m p).B 8 i|) := by
  have hy : OK (Y m p) := ok_walk (s:=init m p) (z_ok m hpe _ _) both
  refine ⟨⟨hy.sk, hy.ev, unloop_step (unloop_step (unlooped hm hp hpe) 8) 9,
    ⟨(Y m p).v, ?_, kinY hm hp hpe⟩, ?_, no_ratY hm hp hpe⟩,
    ⟨(Y m p).v, posY hm hp hpe, kinY hm hp hpe⟩, every_edge (by omega) hpe⟩
  · intro he; exact (posY hm hp hpe 0).ne' (congrFun he 0)
  · intro v hv hv0
    obtain ⟨t,_,rfl⟩ := rayY hm hp hpe hv
    have ht : t ≠ 0 := by rintro rfl; exact hv0 (zero_smul _ _)
    have hq : ∀ i, (t • (Y m p).v) i / (t • (Y m p).v) 1 = (Y m p).v i := by
      intro i; simp only [Pi.smul_apply, smul_eq_mul]; rw [Y1, mul_one, mul_div_cancel_left₀ _ ht]
    simp only [hq]
    refine ⟨by rw [Y0]; exact irr hm, ?_⟩
    rw [← adjoin_ag hk hpell]
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i,rfl⟩
      have hz : ∀ i, (init m p).v i ∈ ℚ⟮ag m⟯ := by
        rw [← adjoin_ray (m:=m) (p:=p) (one_ne_zero)]
        intro i
        apply subset_adjoin
        exact ⟨i, by simp [show (init m p).v 1 = 1 from rfl]⟩
      exact rtransportSeq_mem _ both (Bg m p) _ hz i
    · rw [adjoin_simple_le_iff, ← Y0 (p:=p)]
      exact subset_adjoin ℚ _ ⟨0, rfl⟩

lemma pell_pos {D : ℕ} (hD : ¬ IsSquare D) : ∃ m k : ℤ, 2 ≤ m ∧ 0 < k ∧ m^2 - D*k^2 = 1 := by
  have h0 : (0:ℤ) < D := by
    rcases Nat.eq_zero_or_pos D with h|h
    · exact (hD ⟨0, by simp [h]⟩).elim
    · exact_mod_cast h
  have hd : ¬ IsSquare (D:ℤ) := by rwa [Int.isSquare_natCast_iff]
  obtain ⟨a, ha, hb⟩ := Pell.Solution₁.exists_pos_of_not_isSquare h0 hd
  exact ⟨a.x, a.y, by omega, hb, by have := a.prop; linear_combination this⟩

/-- **Every real quadratic field occurs** (IRRATIONAL.md §7): a family `D ↦ Bq D` of ten-vertex
all-even skew-symmetric matrices such that, for every nonsquare natural `D`, `Bq D` has no
genuine labelled loops and its persistent cone is a nonzero ray without nonzero rational points
whose projective coordinates generate `ℚ(√D)`; distinct `D` give mutation-inequivalent
matrices. -/
theorem every_real_quadratic_field :
    ∃ Bq : ℕ → Mat 10, (∀ D : ℕ, ¬ IsSquare D → QuadRay (Bq D) (Real.sqrt D)) ∧
      ∀ D D' : ℕ, ¬ IsSquare D → ¬ IsSquare D' → MutEquiv (Bq D) (Bq D') → D = D' := by
  have hP : ∀ D : ℕ, ∃ m k : ℤ, ¬ IsSquare D → 2 ≤ m ∧ 0 < k ∧ m^2 - D*k^2 = 1 := by
    intro D
    by_cases hD : IsSquare D
    · exact ⟨0, 0, fun h => (h hD).elim⟩
    · obtain ⟨m,k,h⟩ := pell_pos hD; exact ⟨m, k, fun _ => h⟩
  choose M K hMK using hP
  let P : ℕ → ℤ := fun D => 2 * ((Nat.pair (M D).toNat D : ℤ) + 1)
  have hPg : ∀ D, ¬ IsSquare D → 2 * M D < P D := by
    intro D hD
    have h1 := Nat.left_le_pair (M D).toNat D
    have h2 : ((M D).toNat : ℤ) = M D := Int.toNat_of_nonneg (by linarith [(hMK D hD).1])
    have h3 : ((M D).toNat : ℤ) ≤ (Nat.pair (M D).toNat D : ℤ) := by exact_mod_cast h1
    simp only [P]; omega
  have hPe : ∀ D, Even (P D) := fun D => ⟨_, (two_mul _)⟩
  refine ⟨fun D => Bg (M D) (P D), fun D hD => ?_, fun D D' hD hD' he => ?_⟩
  · obtain ⟨hm,hk,hpell⟩ := hMK D hD
    exact quadRay_Bg hm (hPg D hD) (hPe D) hk hpell
  · have hpp := inequivalent (hMK D hD).1 (hPg D hD) (hMK D' hD').1 (hPg D' hD') he
    simp only [P] at hpp
    have : Nat.pair (M D).toNat D = Nat.pair (M D').toNat D' := by
      have : ((Nat.pair (M D).toNat D : ℕ) : ℤ) = (Nat.pair (M D').toNat D' : ℕ) := by omega
      exact_mod_cast this
    exact (Nat.pair_eq_pair.mp this).2

end
end Persistent.Gen
