import QuiverMutation.Seven.Arc

/-! A cycle test for the pivot companion. No seed, acyclicity or
positive-definiteness assumptions are used here. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n d : ℕ} {B S : Mat n} {p : Fin n} {f : ℕ → Fin n}

def Forced (B : Mat n) (p : Fin n) : Prop :=
  ∀ {f d}, Arc B p f d → B p (f 0) < 0 → 0 < B p (f d) →
    ∀ i, i < d → B (f i) (f (i+1)) < 0

def Off (B : Mat n) (p : Fin n) : Prop :=
  ∀ {l} {w : Fin l → Fin n}, IsChordlessCycle B w → (∀ i, w i ≠ p) →
    ¬ (IsFwd B w ∨ IsBwd B w)

def count (S : Mat n) {l : ℕ} (w : Fin l → Fin n) :=
  (Finset.univ.filter fun i => 0 < S (w i) (w (finRotate _ i))).card

lemma count_rotate {l : ℕ} (s : Fin (l+1)) (w : Fin (l+1) → Fin n) :
    count S (shiftW s w) = count S w := by
  unfold count
  rw [card_filter_pos,card_filter_pos]
  simp only [shiftW,finRotate_apply]
  simp_rw [add_right_comm _ (1 : Fin (l+1)) s]
  exact Equiv.sum_comp (Equiv.addRight s) (fun i => ind (S (w i) (w (i+1))))

lemma Arc.count_eq (a : Arc B p f d) :
    count (Dmat B p) (rim p f d) = ind (B p (f 0)) + ind (B p (f d)) := by
  unfold count
  rw [card_filter_pos,sum_rot d (fun i j => ind (Dmat B p (rim p f d i) (rim p f d j)))]
  simp only [rim_succ,rim_zero]
  have e : ∑ i : Fin d, ind (Dmat B p (f i) (f (i.val+1))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Dmat_off (a.inj _ _ (Nat.lt_succ_self _) i.isLt) (a.off _ i.isLt.le) (a.off _ i.isLt)]
    exact if_neg (not_lt.mpr (neg_nonpos.mpr (abs_nonneg _)))
  rw [e,add_zero,Dmat_left (a.off 0 (by omega)).symm,Dmat_right (a.off d le_rfl)]

lemma Arc.odd_iff (a : Arc B p f d) :
    Odd (count (Dmat B p) (rim p f d)) ↔
      B p (f 0) < 0 ∧ 0 < B p (f d) ∨ 0 < B p (f 0) ∧ B p (f d) < 0 := by
  rw [a.count_eq]
  have h0 := a.left; have hd := a.right
  unfold ind; split_ifs <;> norm_num [Nat.odd_iff] <;> omega

lemma count_off {l} {w : Fin l → Fin n} (sk : IsSkew B) (h : IsChordlessCycle B w)
    (ho : ∀ i, w i ≠ p) : count (Dmat B p) w = 0 := by
  unfold count; rw [card_filter_pos]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Dmat_off (cyc_ne sk h i) (ho _) (ho _)]
  exact if_neg (not_lt.mpr (neg_nonpos.mpr (abs_nonneg _)))

lemma forced_of_admissible (sk : IsSkew B) (h : Admissible (Dmat B p) B) : Forced B p := by
  intro f d a neg pos
  have hor := (h.2.2 _ _ (a.cycle sk)).mp (a.odd_iff.mpr (.inl ⟨neg,pos⟩))
  rcases hor with hf|hb
  · have := ((rim_edges (0 < ·)).mp hf).1;omega
  · exact ((rim_edges (· < 0)).mp hb).2.1

lemma off_of_admissible (sk : IsSkew B) (h : Admissible (Dmat B p) B) : Off B p := by
  intro l w hw ho or
  have g : Odd (count (Dmat B p) w) := (h.2.2 _ _ hw).mpr or
  rw [count_off sk hw ho] at g; exact Nat.not_odd_zero g

lemma Arc.oriented (a : Arc B p f d) (sk : IsSkew B) (force : Forced B p) :
    Odd (count (Dmat B p) (rim p f d)) ↔ IsFwd B (rim p f d) ∨ IsBwd B (rim p f d) := by
  rw [a.odd_iff]
  unfold IsFwd IsBwd
  rw [rim_edges (0 < ·),rim_edges (· < 0), sk p (f d)]
  constructor
  · rintro (⟨hn,hp⟩|⟨hp,hn⟩)
    · exact .inr ⟨hn,force a hn hp,by omega⟩
    · refine .inl ⟨hp,?_,by omega⟩
      intro i hi
      have t := force (a.rev sk) (by simpa using hn) (by simpa using hp) (d-(i+1)) (by omega)
      rw [show d-(d-(i+1))=i+1 by omega,show d-(d-(i+1)+1)=i by omega,sk (f i) (f (i+1))] at t
      omega
  · rintro (⟨a,_,b⟩|⟨a,_,b⟩) <;> omega

/-- Signed pivot admissibility is entirely a directed-path condition. -/
theorem pivot_iff (sk : IsSkew B) : Admissible (Dmat B p) B ↔ Off B p ∧ Forced B p := by
  refine ⟨fun a => ⟨off_of_admissible sk a,forced_of_admissible sk a⟩,?_⟩
  rintro ⟨off,force⟩
  refine ⟨Dmat_diag _ _,fun i j ne => ?_,fun l w h => ?_⟩
  · by_cases e : i = p
    · subst i;rw [Dmat_left ne]
    by_cases g : j = p
    · subst j;rw [Dmat_right ne,sk i p,abs_neg]
    rw [Dmat_off ne e g,abs_neg,abs_abs]
  · change Odd (count (Dmat B p) w) ↔ _
    by_cases hp : ∃ i, w i = p
    · obtain ⟨d,rfl⟩ : ∃ d, l = d+2 := ⟨l-2,by have := h.three;omega⟩
      obtain ⟨i,hi⟩ := hp
      obtain ⟨f,a,hf⟩ := arc_of_cycle sk (shiftW_chordless i h) (p := p) (by simpa [shiftW] using hi)
      have e := a.oriented sk force
      rwa [hf,count_rotate,shiftW_fwd,shiftW_bwd] at e
    · push Not at hp
      exact iff_of_false (by rw [count_off sk h hp];exact Nat.not_odd_zero) (off h hp)
end QuiverMutation.Seven
