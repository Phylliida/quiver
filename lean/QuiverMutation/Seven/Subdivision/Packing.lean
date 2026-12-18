import QuiverMutation.Seven.Subdivision.Star
namespace QuiverMutation.Seven.Subdivision
variable {n m : ℕ} {M : Mat n} {k : Fin n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}
namespace Stage
variable (s : Stage M k Q H L) (out : k ∉ L.used H)
include s out

lemma hit {w : Fin m} (hw : w ∈ H) (a) (l : 0 < a) (u : a+2 < L.len w) :
    ∃ i, a ≤ i ∧ i ≤ a+2 ∧ M k (L.path w i) ≠ 0 := by
  by_contra! miss
  have q (i) (h : a ≤ i) (t : i ≤ a+2) : Quiet M k (L.path w i) :=
    ⟨fun e => out (e ▸ s.fit.used_path hw i (by omega)),miss _ h t⟩
  exact s.no_three hw l u (q a le_rfl (by omega)) (q (a+1) (by omega) (by omega)) (q (a+2) (by omega) le_rfl)

/-- In each group of four *edges*, at least one of the three interior
vertices meets k. Representatives of different groups are independent. -/
lemma packing : (∑ w ∈ H, L.len w / 4) ≤ 3 := by
  let I := H.sigma (fun w => Finset.range (L.len w / 4))
  have rule (b : Σ _ : Fin m, ℕ) (h : b ∈ I) : b.1 ∈ H ∧ 4*b.2+3 < L.len b.1 := by
    obtain ⟨a,l⟩ := Finset.mem_sigma.mp h
    exact ⟨a,by have t := Finset.mem_range.mp l;omega⟩
  choose j prop using (show ∀ b : Σ _ : Fin m, ℕ, ∃ j, b ∈ I →
      4*b.2+1 ≤ j ∧ j ≤ 4*b.2+3 ∧ M k (L.path b.1 j) ≠ 0 from by
    intro b;by_cases h : b ∈ I
    · obtain ⟨w,hi⟩ := rule b h
      obtain ⟨j,q⟩ := s.hit out w (4*b.2+1) (by omega) hi
      exact ⟨j,fun _ => q⟩
    exact ⟨0,fun t => (h t).elim⟩)
  let f (b : Σ _ : Fin m, ℕ) := L.path b.1 (j b)
  have info (b) (u : b ∈ I) : 0 < j b ∧ j b < L.len b.1 := by
    have := rule b u;have := prop b u;omega
  have inc (b) (u : b ∈ I) : f b ∈ L.used H := s.fit.used_path (rule b u).1 _ (info b u).2.le
  have eq : I.card = ∑ w ∈ H, L.len w / 4 := by simp [I,Finset.card_sigma]
  rw [←eq]
  refine s.outer out (f:=f) (fun b t => ⟨fun e => out (e ▸ inc b t),(prop b t).2.2⟩) ?_
  intro a u b v ne
  obtain ⟨l,h⟩ := info a u;obtain ⟨t,w⟩ := info b v
  have g := s.fit.wire a.1 (rule a u).1
  have far (i) (q : 0 < i) (r : i < L.len a.1) (li : i ≤ j a + 1) (ui : j a ≤ i + 1) : f b ≠ L.path a.1 i := by
    intro p
    by_cases d : b.1 = a.1
    · have ji : j b = i := by
        unfold f at p;rw [d] at p;rw [d] at w
        by_contra no;exact g.apart w.le r.le no p
      have de : b.2 ≠ a.2 := by intro z;apply ne;exact (Sigma.ext d (heq_of_eq z)).symm
      have := prop a u;have := prop b v;omega
    exact g.fresh _ q r (.inr ⟨b.1,(rule b v).1,d,j b,t,w,p⟩)
  have diff (i) (q : i ≤ L.len a.1) (li : i ≤ j a+1) (ui : j a ≤ i+1) : f b ≠ L.path a.1 i := by
    by_cases y : 0 < i ∧ i < L.len a.1
    · exact far _ y.1 y.2 li ui
    obtain ⟨x,z,hx,hz,left,right,_⟩ := s.fit.ends a.1 (rule a u).1
    have used : Inside (L.path b.1) (L.len b.1) (f b) := ⟨_,t,w,rfl⟩
    intro eq;rw [eq] at used
    rcases (show i = 0 ∨ i = L.len a.1 by omega) with e|e
    · rw [e,left] at used;exact s.fit.build.new _ (rule b v).1 x hx used
    rw [e,right] at used;exact s.fit.build.new _ (rule b v).1 z hz used
  exact ⟨(far _ l h (by omega) (by omega)).symm,
    g.only _ l h _ (s.fit.active_used (rule a u).1 (inc b v))
      (diff _ (by omega) (by omega) (by omega)) (diff _ (by omega) (by omega) (by omega))⟩
end Stage
end QuiverMutation.Seven.Subdivision
