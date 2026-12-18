import QuiverMutation.Plane.Free.Geometry

/-! Central roots, including the lower boundary, occupy a single section.
Evaluate on a dual simple to separate the two summands of a putative third line. -/
namespace QuiverMutation.Plane.Free
open Matrix ST
variable {n : ℕ} {Q : Mat n} {sd : SpectralData Q} {u : ℝ} {v : Vec n}

theorem transjective (hq : Base Q) (hv : IsRealRoot (cartan Q) v)
    (hp : 0 < ev (pF sd) v * ev (qF sd) v) :
    ∃ z : ℤ × Fin n, v = tclass Q z.1 z.2 ∨ v = -tclass Q z.1 z.2 := by
  have aux (x : Vec n) (pos : x ∈ WPos Q 1) (p : 0 < ev (pF sd) x * ev (qF sd) x) :
      ∃ z : ℤ × Fin n, x = tclass Q z.1 z.2 ∨ x = -tclass Q z.1 z.2 := by
    rw [slice_pset' hq.sk hq.up hq.co hq.wi (isSection_zero Q) (secFrame_zero hq.sk hq.up)] at pos
    rcases pos with ⟨z,_,h⟩ | ⟨a,b,c⟩ | ⟨z,_,h⟩
    · exact ⟨z,.inl h⟩
    · obtain ⟨lt,gt⟩ := perron_regular' hq.sk hq.up hq.co hq.wi sd a b c
      exact absurd p (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg lt.le gt.le))
    · exact ⟨z,.inr h⟩
  rcases wPos_or_neg hq.sk IsW.one hv with h|h
  · exact aux _ h hp
  obtain ⟨z,eq⟩ := aux _ h (by rwa [ev_neg,ev_neg,neg_mul_neg])
  refine ⟨z,?_⟩
  rcases eq with e|e
  · right;simpa using congrArg Neg.neg e
  · exact Or.inl (neg_injective e)

lemma central_slot (hq : Base Q) {k : Fin n → ℤ} (cut : Cut sd (sd.ρ*u) (fun _ => False) k)
    (hv : IsRealRoot (cartan Q) v) (p : Period sd u v) :
    ∃ i, v = tclass Q (k i) i ∨ v = -tclass Q (k i) i := by
  obtain ⟨⟨m,i⟩,he⟩ := transjective hq hv p.1
  have hqv := qF_tclass_pos hq.sk hq.up sd m i
  have hpv := pF_tclass_pos hq.sk hq.up sd m i
  have bd := p.2
  rcases he with e|e <;> rw [e] at bd ⊢ <;>
    simp only [ev_neg,abs_neg,abs_of_pos hqv,abs_of_pos hpv] at bd <;>
    suffices idx : k i = m by exact ⟨i,by simp [idx]⟩
  all_goals
    have lo : u ≤ sd.ρ * tu sd (m,i) := by
      simp only [tu,uval];rw [←mul_div_assoc,le_div_iff₀ hqv];exact bd.1
    have hi : tu sd (m,i) < sd.ρ*u := by
      simp only [tu,uval];rw [div_lt_iff₀ hqv,mul_assoc];exact bd.2
    have low : m ≤ k i := (cut (m,i)).mpr (.inl hi)
    have high : ¬ m+1 ≤ k i := by
      intro h
      have lt : tu sd (m+1,i) < sd.ρ*u := ((cut _).mp h).resolve_right fun z => z.2
      rw [tu_succ hq.sk hq.up,sq,mul_assoc] at lt
      exact (not_lt.mpr (mul_le_mul_of_nonneg_left lo (by linarith [sd.one_lt]))) lt
    omega

/-- No third line in the plane, for every half-open period. -/
theorem periods (hq : Base Q) (sd : SpectralData Q) : Periods sd := by
  intro u hu v w hv hw ind cv cw a d an dn hx cx
  obtain ⟨k,cut⟩ := cut0 hq sd (mul_pos (show 0 < sd.ρ by linarith [sd.one_lt]) hu)
  obtain ⟨M,fr⟩ := secFrame_exists hq.sk hq.up (cut_section hq cut)
  obtain ⟨i,hi⟩ := central_slot hq cut hv cv
  obtain ⟨j,hj⟩ := central_slot hq cut hw cw
  obtain ⟨l,hl⟩ := central_slot hq cut hx cx
  have ne : i ≠ j := by
    rintro rfl
    have h : v = w ∨ v = -w := by rcases hi with h|h <;> rcases hj with g|g <;> simp [h,g]
    rcases h with rfl|h
    · exact one_ne_zero (ind (-1) 1 (by simp))
    · exact one_ne_zero (ind 1 1 (by simp [h]))
  have test (t : Fin n) := congrArg (fun y => bil (companion Q) y (M *ᵥ simple t))
    (show a • v + d • w = if a • v + d • w = tclass Q (k l) l then tclass Q (k l) l else -tclass Q (k l) l by split <;> tauto)
  have hit : i = l := by
    by_contra h
    have z := test i
    simp only [bil_add_l,bil_smul_l] at z
    rcases hi with e|e <;> rcases hj with f|f <;> rw [e,f] at z <;> split at z <;>
      simp only [bil_neg_l,fr.2.1,if_neg ne.symm,if_true,if_neg (Ne.symm h)] at z <;> omega
  have z := test j
  simp only [bil_add_l,bil_smul_l] at z
  rcases hi with e|e <;> rcases hj with f|f <;> rw [e,f] at z <;> split at z <;>
    simp only [bil_neg_l,fr.2.1,if_neg ne,if_true,if_neg (hit ▸ ne : l ≠ j)] at z <;> omega
end QuiverMutation.Plane.Free
