import QuiverMutation.UnitBlock
import QuiverMutation.UnitCompSys

/-! V7, radical-support guard. No affine excluded-diagram theorem is needed.
`RadAt S r` is the repository's corank-at-most-one witness: a nonzero null
vector cannot vanish at `r`. In particular it works in definite type too. -/
namespace QuiverMutation.Plane.V7
open Matrix
variable {n : ℕ} {B S : Mat n} {u v r : Fin n}

/-- A double arrow has a two-point null vector, with no sign convention
required for the companion. -/
lemma double_null (sk : IsSkew B) (adm : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (d : |B u v| = 2) :
    ∃ e : ℤ, |e| = 1 ∧ bil S (simple u + e • simple v) (simple u + e • simple v) = 0 ∧
      ∀ i, (simple u + e • simple v) i ≠ 0 ↔ i = u ∨ i = v := by
  have ne : u ≠ v := by
    rintro rfl
    have h := sk u u
    rw [show B u u = 0 by omega] at d
    norm_num at d
  have ha := (adm.2.1 u v ne).trans d
  obtain ⟨e,he,hs⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ S u v = -2*e := by
    rcases le_total 0 (S u v) with hp|hp
    · rw [abs_of_nonneg hp] at ha; exact ⟨-1, Or.inr rfl, by omega⟩
    · rw [abs_of_nonpos hp] at ha; exact ⟨1, Or.inl rfl, by omega⟩
  refine ⟨e,by rcases he with rfl|rfl <;> norm_num,?_,?_⟩
  · simp only [bil_add_left', bil_add_right', bil_smul_left', bil_smul_right',
      bil_simple_simple', adm.1, sy v u, hs]
    rcases he with rfl|rfl <;> norm_num
  · intro i
    by_cases a : i = u
    · subst i; simp [simple, ne]
    by_cases b : i = v
    · subst i; rcases he with rfl|rfl <;> simp [simple, ne.symm]
    simp [simple,a,b]

/-- In the underlying simple graph the two ends have identical external
neighborhoods, even with multiplicities. No corank restriction needed. -/
theorem double_twins (sk : IsSkew B) (adm : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (psd : ∀ x, 0 ≤ bil S x x) (d : |B u v| = 2)
    (j : Fin n) (ju : j ≠ u) (jv : j ≠ v) : |B u j| = |B v j| := by
  obtain ⟨e,he,h,-⟩ := double_null sk adm sy d
  have hz := isotropic_bil_zero sy psd h (simple j)
  simp only [bil_add_left',bil_smul_left',bil_simple_simple'] at hz
  rw [← adm.2.1 u j ju.symm, ← adm.2.1 v j jv.symm, eq_neg_of_add_eq_zero_left hz,
    abs_neg, abs_mul, he, one_mul]

/-- Necessary conditions checked by the normalization. -/
structure Guard (B : Mat n) : Prop where
  bound : ∀ i j, |B i j| ≤ 2
  uniquePair : ∀ u v a b, |B u v| = 2 → |B a b| = 2 →
    ∀ j, (j = u ∨ j = v) ↔ (j = a ∨ j = b)
  oriented : ∀ u v, |B u v| = 2 → ∀ ℓ (w : Fin ℓ → Fin n),
    IsChordlessCycle B w → IsFwd B w ∨ IsBwd B w
  twins : ∀ u v, |B u v| = 2 → ∀ j, j ≠ u → j ≠ v → |B u j| = |B v j|

/-- The v7 radical lemma (`rad7`), and the twin-neighbor part of `root7`. -/
theorem guard_of_admissible (sk : IsSkew B) (adm : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (psd : ∀ x, 0 ≤ bil S x x) (rad : RadAt S r) :
    Guard B := by
  refine ⟨?_,?_,?_,fun _ _ d => double_twins sk adm sy psd d⟩
  · intro i j
    by_cases ij : i = j
    · subst j; have := sk i i; rw [show B i i = 0 by omega];norm_num
    rw [← adm.2.1 i j ij]
    exact abs_le_two_of_psd sy adm.1 psd i j ij
  · intro u v a b d d' j
    obtain ⟨e,-,h,l⟩ := double_null sk adm sy d
    obtain ⟨f,-,k,t⟩ := double_null sk adm sy d'
    rw [←l,←t]
    exact ⟨fun hj => rad.supp sy psd (fun z => ((t a).2 (.inl rfl)) (congrFun z a)) k h hj,
      fun hj => rad.supp sy psd (fun z => ((l u).2 (.inl rfl)) (congrFun z u)) h k hj⟩
  · intro u v d ℓ w hw
    by_contra mixed
    obtain ⟨e,-,h,l⟩ := double_null sk adm sy d
    obtain ⟨y,-,k,t⟩ := blocking_radical adm sy sk psd hw mixed
    have sub : Finset.univ.image w ⊆ ({u,v} : Finset (Fin n)) := by
      intro j hj
      obtain ⟨i,-,hi⟩ := Finset.mem_image.mp hj
      have rj := rad.supp sy psd (fun z => ((l u).2 (.inl rfl)) (congrFun z u)) h k
        ((t j).2 ⟨i,hi⟩)
      simpa using (l j).1 rj
    have big := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ hw.inj,Finset.card_univ,Fintype.card_fin] at big
    have small := Finset.card_insert_le u ({v} : Finset (Fin n))
    rw [Finset.card_singleton] at small
    have := hw.three
    omega

/-- No assumption of an admissible companion or of its behavior under mutation:
start with a connected acyclic PSD seed and take any mutation word. -/
theorem guard_after_mutations {Q : Mat n} (sk : IsSkew Q) (up : UpperLabelled Q)
    (co : IsConnected Q) (psd : ∀ x, 0 ≤ bil (cartan Q) x x)
    (hn : 0 < n) (ks : List (Fin n)) : Guard (mutateSeq ks Q) := by
  obtain ⟨C⟩ := compSys_of (B := mutateSeq ks Q) sk up co psd hn (ks := ks)
    (π := Equiv.refl _) (by rfl)
  obtain ⟨i,hi⟩ := C.base
  exact guard_of_admissible (mutateSeq_isSkew ks sk) (C.adm []) (C.sym []) (C.psd []) hi
end QuiverMutation.Plane.V7
