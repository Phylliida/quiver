import QuiverMutation.TLPSurf.AnnNec2

/-!
# Necessity: peripheral arcs against the cut (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Necessary bounds between families":
`h_A ≤ h_z ≤ h_A + 1` for a bridge `z` (here the cut) and a peripheral arc `A`, through the base
`D` of a merged sector sharing an end with `A` and the face of `D` at a copy of the cut.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

/-- List obligations of explicit chords. -/
macro "lst_tac" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, Cross] <;> omega))

namespace ASt

lemma hK_of (x : ASt p q m) {f : Fin (m + 1)} {A : ℕ × ℕ} (hTf : x.T f = A) {L : List (ℕ × ℕ)}
    (hA : ∀ z ∈ L, ¬ Cross z A) :
    ∀ i, (i = x.c ∨ i = f) → i ≠ x.c → ∀ z ∈ L, ¬ Cross z (x.T i) := by
  intro i hi hic z hz
  rcases hi with h | h
  · exact absurd h hic
  · rw [h, hTf]; exact hA z hz

lemma hK_of' (x : ASt p q m) {f : Fin (m + 1)} {A : ℕ × ℕ} (hTf : x.T f = A) {L : List (ℕ × ℕ)}
    (hA : ∀ z ∈ L, ¬ Cross z A) :
    ∀ i, (i = f ∨ i = x.c) → i ≠ x.c → ∀ z ∈ L, ¬ Cross z (x.T i) :=
  fun i hi => x.hK_of hTf hA i hi.symm

/-- **An outer peripheral arc against the cut**: `H f ≤ H c ≤ H f + 1`. -/
theorem nec_cut_out (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {f : Fin (m + 1)} (hf : f ≠ x.c)
    (ho : IsOut p (x.T f)) : H f - H x.c ≤ 0 ∧ H x.c - H f ≤ 1 := by
  have hp := x.h.hp; have hq := x.h.hq
  have hl := x.h.lt hf
  rcases hTf : x.T f with ⟨a, b⟩
  rw [hTf] at hl ho; unfold IsOut at ho; simp only at hl ho
  constructor
  · by_cases hb : b = p
    · subst b
      refine x.nec_ins htlp hd (e := f) (f := x.c) [(a, p + 1)] (by lst_tac) (by lst_tac)
        (x.hK_of' hTf (by lst_tac)) (fun y hc hyf _ hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, p) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (p, p + 1) := sits_s2
      have ar := y.h.face_be_ab (a := a) (b := p) (e := p + 1) (hE _ (by simp)) hcy hfy
      have := y.deg_face hdeg hcy hfy ar
      rw [hc] at this; unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    · refine x.nec_ins htlp hd (e := f) (f := x.c) [(b, p), (a, p), (a, p + 1)] (by lst_tac)
        (by lst_tac) (x.hK_of' hTf (by lst_tac)) (fun y hc hyf _ hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (p, p + 1) := sits_s2
      obtain ⟨g, hg⟩ := y.h.sits_of_edge (hE (a, p) (by simp)) (Or.inl (by simp only; omega))
      have a1 := y.h.face_ab_ae (a := a) (b := b) (e := p) (by omega) (hE _ (by simp)) hfy hg
      have a2 := y.h.face_be_ab (a := a) (b := p) (e := p + 1) (hE _ (by simp)) hcy hg
      have d1 := y.deg_face hdeg hfy hg a1
      have d2 := y.deg_face hdeg hcy hg a2
      rw [hc] at d2
      unfold gC IsBr at d1 d2; simp only at d1 d2; split_ifs at d1 d2 <;> omega
  · by_cases ha : a = 0
    · subst ha
      refine x.nec_ins htlp hd (e := x.c) (f := f) [(b, p + q + 1)] (by lst_tac) (by lst_tac)
        (x.hK_of hTf (by lst_tac)) (fun y hc _ hyf hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (0, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      have ar := y.h.face_ab_ae (a := 0) (b := b) (e := p + q + 1) (by omega) (hE _ (by simp))
        hfy hcy
      have := y.deg_face hdeg hfy hcy ar
      rw [hc] at this; unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    · refine x.nec_ins htlp hd (e := x.c) (f := f) [(0, a), (0, b), (b, p + q + 1)] (by lst_tac)
        (by lst_tac) (x.hK_of hTf (by lst_tac)) (fun y hc _ hyf hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      obtain ⟨g, hg⟩ := y.h.sits_of_edge (hE (0, b) (by simp)) (Or.inl (by simp only; omega))
      have a1 := y.h.face_ae_be (a := 0) (b := a) (e := b) (by omega) (hE _ (by simp)) hg hfy
      have a2 := y.h.face_ab_ae (a := 0) (b := b) (e := p + q + 1) (by omega) (hE _ (by simp))
        hg hcy
      have d1 := y.deg_face hdeg hg hfy a1
      have d2 := y.deg_face hdeg hg hcy a2
      rw [hc] at d2
      unfold gC IsBr at d1 d2; simp only at d1 d2; split_ifs at d1 d2 <;> omega

/-- **An inner peripheral arc against the cut**: `H f ≤ H c ≤ H f + 1`. -/
theorem nec_cut_in (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} (htlp : TLP x.B o)
    {H : Fin (m + 1) → ℤ} (hd : HasCut x.B o (x.D H)) {f : Fin (m + 1)} (hf : f ≠ x.c)
    (hi : IsIn p (x.T f)) : H f - H x.c ≤ 0 ∧ H x.c - H f ≤ 1 := by
  have hp := x.h.hp; have hq := x.h.hq
  have hl := x.h.lt hf
  rcases hTf : x.T f with ⟨a, b⟩
  rw [hTf] at hl hi; unfold IsIn at hi; simp only at hl hi
  constructor
  · by_cases hb : b = p + q + 1
    · subst hb
      refine x.nec_ins htlp hd (e := f) (f := x.c) [(0, a)] (by lst_tac) (by lst_tac)
        (x.hK_of' hTf (by lst_tac)) (fun y hc hyf _ hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, p + q + 1) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      have ar := y.h.face_ae_be (a := 0) (b := a) (e := p + q + 1) (by omega) (hE _ (by simp))
        hcy hfy
      have := y.deg_face hdeg hcy hfy ar
      rw [hc] at this; unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    · refine x.nec_ins htlp hd (e := f) (f := x.c) [(b, p + q + 1), (a, p + q + 1), (0, a)]
        (by lst_tac) (by lst_tac) (x.hK_of' hTf (by lst_tac)) (fun y hc hyf _ hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (0, p + q + 1) := y.h.sits_cut
      obtain ⟨g, hg⟩ := y.h.sits_of_edge (hE (a, p + q + 1) (by simp))
        (Or.inl (by simp only; omega))
      have a1 := y.h.face_ab_ae (a := a) (b := b) (e := p + q + 1) (by omega) (hE _ (by simp))
        hfy hg
      have a2 := y.h.face_ae_be (a := 0) (b := a) (e := p + q + 1) (by omega) (hE _ (by simp))
        hcy hg
      have d1 := y.deg_face hdeg hfy hg a1
      have d2 := y.deg_face hdeg hcy hg a2
      rw [hc] at d2
      unfold gC IsBr at d1 d2; simp only at d1 d2; split_ifs at d1 d2 <;> omega
  · by_cases ha : a = p + 1
    · subst ha
      refine x.nec_ins htlp hd (e := x.c) (f := f) [(p, b)] (by lst_tac) (by lst_tac)
        (x.hK_of hTf (by lst_tac)) (fun y hc _ hyf hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (p + 1, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (p, p + 1) := sits_s2
      have ar := y.h.face_be_ab (a := p) (b := p + 1) (e := b) (hE _ (by simp)) hfy hcy
      have := y.deg_face hdeg hfy hcy ar
      rw [hc] at this; unfold gC IsBr at this; simp only at this; split_ifs at this <;> omega
    · refine x.nec_ins htlp hd (e := x.c) (f := f) [(p + 1, a), (p + 1, b), (p, b)] (by lst_tac)
        (by lst_tac) (x.hK_of hTf (by lst_tac)) (fun y hc _ hyf hE H' hdeg _ => ?_)
      have hfy : Sits p y.c y.T f (a, b) := Or.inl (by rw [hyf, hTf])
      have hcy : Sits p y.c y.T y.c (p, p + 1) := sits_s2
      obtain ⟨g, hg⟩ := y.h.sits_of_edge (hE (p + 1, b) (by simp)) (Or.inl (by simp only; omega))
      have a1 := y.h.face_ae_be (a := p + 1) (b := a) (e := b) (by omega) (hE _ (by simp)) hg hfy
      have a2 := y.h.face_be_ab (a := p) (b := p + 1) (e := b) (hE _ (by simp)) hg hcy
      have d1 := y.deg_face hdeg hg hfy a1
      have d2 := y.deg_face hdeg hg hcy a2
      rw [hc] at d2
      unfold gC IsBr at d1 d2; simp only at d1 d2; split_ifs at d1 d2 <;> omega

end ASt

end QuiverMutation.TLP.Annulus
