import QuiverMutation.FeST.Twin

/-!
# The crossing lemma for fibre systems (SURF4, towards FeST Thm 5.2)

Let `S` be a fibre system and `Q = S.mat`.  If a triangle of `S` contains a vertex `u` of a set `A` and a
vertex `w` of a set `D`, and `Q` has no arrows between `A` and `D`, then `u` and `w` have the same neighbours
outside `{u, w}` (`crossing_nbrs`): either they lie in one fibre (twins, equal rows) or the arrow `u — w`
of the triangle is cancelled by a second triangle, `u` and `w` lie in exactly these two triangles, and
their rows are opposite (`anti` below).  Consequently all neighbours of `u` and of `w` lie outside `A ∪ D`
(`crossing`).  This is the uniform replacement of the block-type case tables in the proofs of
[FeST, Props 4.4, 4.5] ("no block meets both parts").
-/

namespace QuiverMutation.FeST

variable {V : Type} [DecidableEq V]

namespace FibSys

variable (S : FibSys V)

/-- Contribution of triangle `s` to the entry `(a, b)`. -/
def contrib (s : S.J) (a b : V) : ℤ := ∑ i : Fin 3,
  (ind01 (a ∈ S.F s i) * ind01 (b ∈ S.F s (i + 1)) - ind01 (b ∈ S.F s i) * ind01 (a ∈ S.F s (i + 1)))

lemma mat_eq_sum (a b : V) : S.mat a b = ∑ s, S.contrib s a b := rfl

lemma contrib_of_not_mem {s : S.J} {a : V} (h : ∀ i, a ∉ S.F s i) (b : V) : S.contrib s a b = 0 := by
  unfold contrib ind01
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [h]

lemma contrib_of_not_mem' {s : S.J} {b : V} (h : ∀ i, b ∉ S.F s i) (a : V) : S.contrib s a b = 0 := by
  unfold contrib ind01
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [h]

/-- Two vertices in distinct singleton fibres of a triangle have opposite contributions to every other
vertex. -/
lemma contrib_anti {s : S.J} {u w : V} {i i' : Fin 3} (hii : i ≠ i') (hu : S.F s i = {u}) (hw : S.F s i' = {w})
    {z : V} (hzu : z ≠ u) (hzw : z ≠ w) : S.contrib s w z = -S.contrib s u z := by
  have hd := S.disj s
  have mem : ∀ (x : V) (k : Fin 3), x ∈ S.F s k → x ≠ u → x ≠ w → k ≠ i ∧ k ≠ i' := by
    intro x k hx hxu hxw
    constructor
    · rintro rfl; rw [hu, Finset.mem_singleton] at hx; exact hxu hx
    · rintro rfl; rw [hw, Finset.mem_singleton] at hx; exact hxw hx
  have uk : ∀ k, u ∈ S.F s k ↔ k = i := by
    intro k; constructor
    · intro h; exact S.mem_unique h (by rw [hu]; exact Finset.mem_singleton_self u)
    · rintro rfl; rw [hu]; exact Finset.mem_singleton_self u
  have wk : ∀ k, w ∈ S.F s k ↔ k = i' := by
    intro k; constructor
    · intro h; exact S.mem_unique h (by rw [hw]; exact Finset.mem_singleton_self w)
    · rintro rfl; rw [hw]; exact Finset.mem_singleton_self w
  have zk : ∀ k, z ∈ S.F s k → k ≠ i ∧ k ≠ i' := fun k h => mem z k h hzu hzw
  unfold contrib
  simp only [Fin.sum_univ_three]
  unfold ind01
  simp only [uk, wk]
  fin_cases i <;> fin_cases i' <;> simp at hii ⊢ <;>
    first
    | (by_cases h0 : z ∈ S.F s 0 <;> by_cases h1 : z ∈ S.F s 1 <;> by_cases h2 : z ∈ S.F s 2 <;>
        simp_all <;> (try (have := zk _ h0; simp_all)) <;> (try (have := zk _ h1; simp_all)) <;>
        (try (have := zk _ h2; simp_all)))

lemma mat_skew' (a b : V) : S.mat b a = -S.mat a b := by
  unfold mat
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma mem_iff_of_singleton {s : S.J} {i : Fin 3} {u : V} (hu : u ∈ S.F s i) (k : Fin 3) :
    u ∈ S.F s k ↔ k = i := by
  constructor
  · intro h; exact S.mem_unique h hu
  · rintro rfl; exact hu

lemma contrib_ne_zero {s : S.J} {i i' : Fin 3} {u w : V} (hu : u ∈ S.F s i) (hw : w ∈ S.F s i')
    (hii : i ≠ i') : S.contrib s u w ≠ 0 := by
  unfold contrib
  simp only [Fin.sum_univ_three]
  unfold ind01
  simp only [S.mem_iff_of_singleton hu, S.mem_iff_of_singleton hw]
  fin_cases i <;> fin_cases i' <;> simp at hii ⊢

/-- **Crossing lemma (neighbourhoods).** Two vertices of one triangle that are not joined have the same
neighbours outside themselves. -/
theorem crossing_nbrs {s : S.J} {i i' : Fin 3} {u w : V} (hu : u ∈ S.F s i) (hw : w ∈ S.F s i') (huw : u ≠ w)
    (h0 : S.mat u w = 0) : ∀ z, z ≠ u → z ≠ w → (S.mat u z ≠ 0 ↔ S.mat w z ≠ 0) := by
  by_cases hii : i = i'
  · subst hii
    have := S.same_of_pair hu hw huw
    intro z _ _
    rw [S.mat_eq_of_same this z]
  · -- a second triangle cancels the arrow
    have hs := S.contrib_ne_zero hu hw hii
    obtain ⟨t, hts, ht⟩ : ∃ t, t ≠ s ∧ S.contrib t u w ≠ 0 := by
      by_contra hno
      push_neg at hno
      apply hs
      have : S.mat u w = S.contrib s u w := by
        rw [mat_eq_sum, Finset.sum_eq_single s (fun t _ hts => hno t hts) (fun h => absurd (Finset.mem_univ s) h)]
      rw [← this, h0]
    have hut : ∃ k, u ∈ S.F t k := by
      by_contra hno; push_neg at hno; exact ht (S.contrib_of_not_mem hno w)
    have hwt : ∃ k, w ∈ S.F t k := by
      by_contra hno; push_neg at hno; exact ht (S.contrib_of_not_mem' hno u)
    obtain ⟨k, hk⟩ := hut
    obtain ⟨k', hk'⟩ := hwt
    have sing : ∀ {x : V} {r r' : S.J} {l l' : Fin 3}, r ≠ r' → x ∈ S.F r l → x ∈ S.F r' l' → S.F r l = {x} := by
      intro x r r' l l' hrr hx hx'
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (S.single r r' l l' x hrr hx hx')
      rw [hy] at hx ⊢; rw [Finset.mem_singleton] at hx; rw [hx]
    have hsu : S.F s i = {u} := sing (Ne.symm hts) hu hk
    have hsw : S.F s i' = {w} := sing (Ne.symm hts) hw hk'
    have htu : S.F t k = {u} := sing hts hk hu
    have htw : S.F t k' = {w} := sing hts hk' hw
    have hkk : k ≠ k' := by
      rintro rfl; rw [htu] at htw; exact huw (Finset.singleton_injective htw)
    have only_u : ∀ r, r ≠ s → r ≠ t → ∀ l, u ∉ S.F r l := by
      intro r hrs hrt l hr
      exact S.three s t r i k l u (Ne.symm hts) (Ne.symm hrs) (Ne.symm hrt) hu hk hr
    have only_w : ∀ r, r ≠ s → r ≠ t → ∀ l, w ∉ S.F r l := by
      intro r hrs hrt l hr
      exact S.three s t r i' k' l w (Ne.symm hts) (Ne.symm hrs) (Ne.symm hrt) hw hk' hr
    intro z hzu hzw
    have eu : S.mat u z = S.contrib s u z + S.contrib t u z := by
      rw [mat_eq_sum]
      exact Fintype.sum_eq_add s t (Ne.symm hts) (fun r hr => S.contrib_of_not_mem (only_u r hr.1 hr.2) z)
    have ew : S.mat w z = S.contrib s w z + S.contrib t w z := by
      rw [mat_eq_sum]
      exact Fintype.sum_eq_add s t (Ne.symm hts) (fun r hr => S.contrib_of_not_mem (only_w r hr.1 hr.2) z)
    rw [eu, ew, S.contrib_anti hii hsu hsw hzu hzw, S.contrib_anti hkk htu htw hzu hzw]
    constructor <;> intro h <;> intro h' <;> apply h <;> linarith

/-- **Crossing lemma.** If a triangle meets `A` at `u` and `D` at `w`, and there are no arrows between `A` and
`D`, then all neighbours of `u` and of `w` lie outside `A ∪ D`. -/
theorem crossing (A D : V → Prop) (hAD : ∀ a d, A a → D d → S.mat a d = 0) (hdisj : ∀ x, A x → ¬ D x)
    {s : S.J} {i i' : Fin 3} {u w : V} (hu : u ∈ S.F s i) (hw : w ∈ S.F s i') (hA : A u) (hD : D w) :
    (∀ z, S.mat u z ≠ 0 → ¬ A z ∧ ¬ D z) ∧ (∀ z, S.mat w z ≠ 0 → ¬ A z ∧ ¬ D z) := by
  have huw : u ≠ w := fun h => hdisj u hA (h ▸ hD)
  have h0 := hAD u w hA hD
  have hn := S.crossing_nbrs hu hw huw h0
  have diag : ∀ x, S.mat x x = 0 := fun x => by have := S.mat_skew' x x; omega
  constructor
  · intro z hz
    have hzu : z ≠ u := fun h => hz (h ▸ diag u)
    have hzw : z ≠ w := fun h => hz (h ▸ h0)
    have hwz := (hn z hzu hzw).1 hz
    refine ⟨fun hAz => hwz ?_, fun hDz => hz (hAD u z hA hDz)⟩
    rw [S.mat_skew' z w, hAD z w hAz hD, neg_zero]
  · intro z hz
    have hzw : z ≠ w := fun h => hz (h ▸ diag w)
    have hzu : z ≠ u := fun h => hz (by rw [h, S.mat_skew' u w, h0, neg_zero])
    have huz := (hn z hzu hzw).2 hz
    refine ⟨fun hAz => hz ?_, fun hDz => huz (hAD u z hA hDz)⟩
    rw [S.mat_skew' z w, hAD z w hAz hD, neg_zero]

end FibSys

end QuiverMutation.FeST
