import QuiverMutation.FiniteType.BGZ
import QuiverMutation.UnitCompSys

/-! # Admissible companions and finite-type restrictions

We use `restrictM` (pad isolated vertices by zero) and `restrictC` (pad
orthogonal simple vectors by their norm 2). This avoids any hypothesis
that a deletion is connected. Signings before and after mutation can be
chosen independently. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n : ℕ} {A B S : Mat n}

/-- A positive quasi-Cartan companion of a cyclically oriented quiver is admissible. -/
theorem admissible_of_positive (sk : IsSkew B) (co : CyclesOriented B)
    (h : PosComp A B) : Admissible A B :=
  ⟨h.1.2.1,h.1.2.2,fun l w hw => iff_of_true (h.odd_pos sk hw) (co l w hw)⟩

/-- Transfer strict positivity through vertex switches. -/
lemma positive_switch {e : Fin n → ℤ} (he : ∀ i, e i = 1 ∨ e i = -1)
    (hs : ∀ i j, S i j = e i * e j * A i j) (hp : PosDef A) : PosDef S := by
  intro x hx
  let y : Vec n := fun i => e i * x i
  have ne : y ≠ 0 := by
    intro h; apply hx; funext i
    have z := congrFun h i
    rcases he i with h|h <;> simpa [y,h] using z
  have eq : bil S x x = bil A y y := by
    rw [bil_eq_sum,bil_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]; dsimp [y]; ring
  exact eq.symm ▸ hp y ne

/-- BGZ with a *specified* admissible companion instead of an existential one. -/
theorem positive_iff_twoFinite (sk : IsSkew B) (h : Admissible S B)
    (sy : ∀ i j, S i j = S j i) : PosDef S ↔ TwoFinite B := by
  rw [bgz_criterion_twoFinite sk]
  constructor
  · intro hp
    have pos : PosComp S B := ⟨⟨sy,h.1,h.2.1⟩,hp⟩
    exact ⟨fun l w hw => (h.2.2 l w hw).mp (pos.odd_pos sk hw),S,pos⟩
  · rintro ⟨co,A,comp,hp⟩
    obtain ⟨e,he,H⟩ := admissible_unique sk (admissible_of_positive sk co ⟨comp,hp⟩) h comp.1 sy
    exact positive_switch he H hp

/-- A coordinate subspace, represented without changing the vertex type. -/
def Supported (I : Finset (Fin n)) (x : Vec n) : Prop := ∀ i, i ∉ I → x i = 0

def cut (I : Finset (Fin n)) (x : Vec n) : Vec n := fun i => if i ∈ I then x i else 0

theorem restrict_eval (S : Mat n) (I : Finset (Fin n)) (x : Vec n) :
    bil (restrictC S I) x x = bil S (cut I x) (cut I x) +
      ∑ i, (if i ∈ I then 0 else 2 * (x i * x i)) := by
  rw [bil_eq_sum,bil_eq_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ I
  · rw [if_pos hi, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I <;> simp [restrictC,cut,hi,hj]
    exact fun e => (hj (e ▸ hi)).elim
  · simp only [hi,cut,ite_false,restrictC,false_and,zero_mul,Finset.sum_const_zero,zero_add]
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [if_neg hji.symm];ring)
      (fun h => absurd (Finset.mem_univ i) h)]
    rw [if_pos rfl];ring

lemma restrict_pos (S : Mat n) (I : Finset (Fin n)) :
    PosDef (restrictC S I) ↔ ∀ x : Vec n, x ≠ 0 → Supported I x → 0 < bil S x x := by
  constructor
  · intro h x hx supp
    have e : cut I x = x := by
      funext i; by_cases hi : i ∈ I <;> simp [cut,hi,supp i]
    have ez : ∑ i, (if i ∈ I then 0 else 2 * (x i * x i)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i ∈ I <;> simp [hi,supp i]
    simpa only [restrict_eval,e,ez,add_zero] using h x hx
  · intro h x hx
    rw [restrict_eval]
    have hn : ∀ i ∈ Finset.univ, 0 ≤ (if i ∈ I then 0 else 2 * (x i * x i) : ℤ) := by
      intro i _; split <;> nlinarith [mul_self_nonneg (x i)]
    by_cases z : cut I x = 0
    · obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by by_contra! e; exact hx (funext e)
      have out : i ∉ I := by
        intro hm; apply hi; simpa [cut,hm] using congrFun z i
      rw [z,show bil S 0 0 = 0 by simp [bil],zero_add]
      apply Finset.sum_pos' hn
      exact ⟨i,Finset.mem_univ _,by rw [if_neg out]; linarith [mul_self_pos.mpr hi]⟩
    · exact add_pos_of_pos_of_nonneg (h _ z (fun i hi => by simp [cut,hi])) (Finset.sum_nonneg hn)

/-- Read finite type of any induced subquiver from the quadratic form of any
admissible companion, not necessarily PSD on the full graph. -/
theorem finite_restriction_iff (sk : IsSkew B) (h : Admissible S B)
    (sy : ∀ i j, S i j = S j i) (I : Finset (Fin n)) :
    TwoFinite (restrictM B I) ↔ ∀ x : Vec n, x ≠ 0 → Supported I x → 0 < bil S x x := by
  rw [← positive_iff_twoFinite (restrictM_skew sk I) (admissible_restrict h I)
    (restrictC_symm sy I),restrict_pos]

/-- Finite type after deleting `v` characterizes the support of the radical
in corank one. In general `RadAt` means every nonzero null vector uses `v`. -/
theorem radAt_iff (sk : IsSkew B) (h : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ps : IsPSD S) (v : Fin n) : RadAt S v ↔ TwoFinite (restrictM B (Finset.univ.erase v)) := by
  rw [finite_restriction_iff sk h sy]
  constructor
  · intro r x hx supp
    exact r.pos ps hx (supp v (Finset.notMem_erase _ _))
  · intro r x hx h0 hv
    have p := r x hx (by
      intro i hi; by_cases h : i = v
      · exact h.symm ▸ hv
      · exact absurd (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩) hi)
    exact (ne_of_gt p) h0

/-- Transport across *any* word avoiding `v`. No assumption about companions
at intermediate matrices, or about compatibility of the endpoint signings. -/
theorem radAt_iff_of_word (sk : IsSkew B) (h : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (ps : IsPSD S) {v : Fin n} {ks : List (Fin n)} (avoid : ∀ k ∈ ks, k ≠ v)
    (h' : Admissible A (mutateSeq ks B)) (sy' : ∀ i j, A i j = A j i) (ps' : IsPSD A) :
    RadAt S v ↔ RadAt A v := by
  rw [radAt_iff sk h sy ps,radAt_iff (mutateSeq_isSkew ks sk) h' sy' ps',
    restrictM_mutateSeq ks (fun k hk => Finset.mem_erase.mpr ⟨avoid k hk,Finset.mem_univ _⟩)]
  exact ⟨fun f => f.mutateSeq ks,fun f => by simpa only [mutateSeq_reverse] using f.mutateSeq ks.reverse⟩

end QuiverMutation.Seven
