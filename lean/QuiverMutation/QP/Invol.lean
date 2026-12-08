import QuiverMutation.QP.MutWellDef

/-!
# Mutation is an involution (DWZ I, Thm 5.7; graded: AO §6.3) — generic tools

* `killData A`: the substitution killing the arrows of `A`;
* `rhoA A`: rotate a cyclic path so that its first `A`-letter comes first; `decomp_first`: a potential all of whose
  paths contain an `A`-letter is cyclically equivalent to `Σ_i (o i) f_i`;
* `addData g` (`c ↦ c + g c`) and `negData A` (`c ↦ -c` on `A`): elementary changes of arrows with explicit inverses.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section Kill

variable {Q : Quiv V} (A : Q.Arr → Prop) [DecidablePred A]

/-- The substitution killing the arrows of `A`. -/
noncomputable def killData : SubstData Q Q k where
  x c := if A c then 0 else arr c
  mem c := by
    by_cases h : A c
    · rw [if_pos h]; exact Submodule.zero_mem _
    · rw [if_neg h]; exact arr_mem_M_one c
  left c := by
    by_cases h : A c
    · rw [if_pos h, mul_zero]
    · rw [if_neg h]; exact ev_mul_arr c
  right c := by
    by_cases h : A c
    · rw [if_pos h, zero_mul]
    · rw [if_neg h]; exact arr_mul_ev c

lemma killData_pathImg (p : Path Q) :
    (killData (k := k) A).pathImg p = if ∀ c ∈ p.w, ¬ A c then single p else 0 := by
  unfold pathImg
  split_ifs with h
  · rw [← ev_mul_prod_arr p]
    congr 2
    exact List.map_congr_left fun c hc => if_neg (h c hc)
  · push Not at h
    obtain ⟨c, hc, hA⟩ := h
    have h0 : (0 : CPA Q k) ∈ p.w.map (killData (k := k) A).x :=
      (List.mem_map (f := (killData (k := k) A).x)).mpr ⟨c, hc, if_pos hA⟩
    rw [List.prod_eq_zero h0, mul_zero]

lemma coeff_killData (F : CPA Q k) (q : Path Q) :
    ((killData A).hom F).coeff q = if ∀ c ∈ q.w, ¬ A c then F.coeff q else 0 := by
  rw [hom_apply, lin'_apply_coeff]
  simp only [killData_pathImg]
  split_ifs with hq
  · rw [Finset.sum_eq_single q]
    · rw [if_pos hq, coeff_single, if_pos rfl, mul_one]
    · intro p _ hpq
      split_ifs
      · rw [coeff_single, if_neg (Ne.symm hpq), mul_zero]
      · rw [coeff_zero, mul_zero]
    · intro h; exact absurd (by simp) h
  · refine Finset.sum_eq_zero fun p _ => ?_
    split_ifs with hp
    · rw [coeff_single]; split_ifs with he
      · subst he; exact absurd hp hq
      · rw [mul_zero]
    · rw [coeff_zero, mul_zero]

/-- `F - kill_A(F)` is supported on paths containing an `A`-letter. -/
lemma sub_killData_support (F : CPA Q k) {q : Path Q} (hq : (F - (killData A).hom F).coeff q ≠ 0) :
    ∃ c ∈ q.w, A c := by
  rw [coeff_sub, coeff_killData] at hq
  by_contra h
  push Not at h
  rw [if_pos h, sub_self] at hq
  exact hq rfl

end Kill

section Rho

variable {Q : Quiv V} (A : Q.Arr → Prop) [DecidablePred A]

/-- Rotate a path so that its first `A`-letter comes first. -/
noncomputable def rhoA (p : Path Q) : Path Q :=
  if ∃ c ∈ p.w, A c then rot^[p.w.findIdx (fun c => decide (A c))] p else p

lemma rhoA_mem_orbit (p : Path Q) : rhoA A p ∈ p.orbit := by
  unfold rhoA
  split_ifs
  · exact mem_orbit.mpr ⟨_, rfl⟩
  · exact self_mem_orbit p

lemma deg_of_mem_orbit (d : Q.Arr → G) {p q : Path Q} (h : q ∈ p.orbit) : q.deg d = p.deg d := by
  obtain ⟨n, rfl⟩ := mem_orbit.mp h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', deg_rot, ih (mem_orbit.mpr ⟨n, rfl⟩)]

lemma mem_w_rot {p : Path Q} {c : Q.Arr} : c ∈ p.rot.w ↔ c ∈ p.w := by
  unfold Path.rot
  split_ifs
  · exact List.mem_rotate
  · exact Iff.rfl

lemma mem_w_of_mem_orbit {p q : Path Q} (h : q ∈ p.orbit) {c : Q.Arr} : c ∈ q.w ↔ c ∈ p.w := by
  obtain ⟨n, rfl⟩ := mem_orbit.mp h
  induction n with
  | zero => exact Iff.rfl
  | succ n ih => rw [Function.iterate_succ_apply', mem_w_rot, ih (mem_orbit.mpr ⟨n, rfl⟩)]

lemma rhoA_head {p : Path Q} (hp : p.IsCyc) (h : ∃ c ∈ p.w, A c) : ∃ c w, (rhoA A p).w = c :: w ∧ A c := by
  simp only [rhoA, if_pos h]
  rw [iterate_w hp]
  have hi : p.w.findIdx (fun c => decide (A c)) < p.w.length :=
    List.findIdx_lt_length_of_exists (by obtain ⟨c, hc, hA⟩ := h; exact ⟨c, hc, by simpa using hA⟩)
  rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi]
  refine ⟨_, _, rfl, ?_⟩
  have := List.findIdx_getElem (p := fun c => decide (A c)) (w := hi)
  simpa using this

variable {F : CPA Q k}

lemma pushF_rhoA_support (hF : F.IsPot) (hFA : ∀ p, F.coeff p ≠ 0 → ∃ c ∈ p.w, A c) {q : Path Q}
    (hq : (pushF (rhoA A) F).coeff q ≠ 0) : ∃ c w, q.w = c :: w ∧ A c := by
  obtain ⟨p, hp, hpF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_filter] at hp
  rw [← hp.2]
  exact rhoA_head A (hF p hpF) (hFA p hpF)

/-- The `i`-th coefficient of the decomposition. -/
noncomputable def fDec (F : CPA Q k) (c : Q.Arr) : CPA Q k := stripL (Path.ofArr c) (pushF (rhoA A) F)

lemma fDec_corner (hF : F.IsPot) (c : Q.Arr) :
    ev (Q.tl c) * fDec A F c = fDec A F c ∧ fDec A F c * ev (Q.hd c) = fDec A F c := by
  refine ⟨ev_mul_stripL _ _, ?_⟩
  ext q
  rw [coeff_mul_ev]
  split_ifs with h
  · rfl
  · unfold fDec
    rw [coeff_stripL_ofArr]
    split_ifs with h'
    · by_contra hne
      have hc := (hF.pushF (rhoA_mem_orbit A)) _ (Ne.symm hne)
      exact h (by simpa [Path.cons] using hc.1.symm)
    · rfl

lemma fDec_mem (hQ : Q.NoLoops) (hF : F.IsPot) (c : Q.Arr) : fDec A F c ∈ (M 1 : Submodule k (CPA Q k)) := by
  rw [mem_M_one_iff]
  intro i
  unfold fDec
  rw [coeff_stripL_ofArr]
  split_ifs with h
  · by_contra hne
    have hc := (hF.pushF (rhoA_mem_orbit A)) _ hne
    have h1 : Q.hd c = i := by simpa [Path.cons, Path.vtx] using hc.1
    exact hQ c (h1.trans h.symm)
  · rfl

lemma fDec_homog {d : Q.Arr → G} {g : G} (hF : IsHomog d g F) (c : Q.Arr) : IsHomog d (g - d c) (fDec A F c) :=
  isHomog_stripL c (hF.pushF (fun p => deg_of_mem_orbit d (rhoA_mem_orbit A p)))

lemma fDec_avoids {B : Q.Arr → Prop} (hF : Avoids B F) (c : Q.Arr) : Avoids B (fDec A F c) := by
  intro q hq x hx
  unfold fDec at hq
  rw [coeff_stripL_ofArr] at hq
  split_ifs at hq with h
  · obtain ⟨p, hp, hpF⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    rw [Finset.mem_filter] at hp
    have hx' : x ∈ p.w := (mem_w_of_mem_orbit (hp.2 ▸ rhoA_mem_orbit A p)).mp (List.mem_cons_of_mem _ hx)
    exact hF p hpF x hx'
  · exact absurd rfl hq

/-- **Decomposition**: a potential all of whose paths contain a letter `o i` is cyclically equivalent to
`Σ_i (o i) f_i`. -/
theorem decomp_first {I : Type*} [Fintype I] (o : I → Q.Arr) (ho : Function.Injective o)
    (hA : ∀ c, A c → c ∈ Set.range o) (hF : F.IsPot) (hFA : ∀ p, F.coeff p ≠ 0 → ∃ c ∈ p.w, A c) :
    CycEquiv F (∑ i, arr (o i) * fDec A F (o i)) := by
  have hF' : (pushF (rhoA A) F).IsPot := hF.pushF (rhoA_mem_orbit A)
  have hM : pushF (rhoA A) F ∈ (M 1 : Submodule k (CPA Q k)) := by
    intro p hp
    by_contra hne
    have := (hF' p hne).2
    omega
  refine (cycEquiv_pushF (rhoA_mem_orbit A) hF).symm.trans ?_
  rw [eq_sum_arr_mul_stripL hM]
  have hz : ∀ c, c ∉ Set.range o → stripL (Path.ofArr c) (pushF (rhoA A) F) = 0 := by
    intro c hc
    ext q
    rw [coeff_stripL_ofArr, coeff_zero]
    split_ifs with h
    · by_contra hne
      obtain ⟨c', w, hw, hA'⟩ := pushF_rhoA_support A hF hFA hne
      simp only [Path.cons, List.cons.injEq] at hw
      exact hc (hw.1 ▸ hA c' hA')
    · rfl
  rw [← Finset.sum_subset (Finset.subset_univ (univ.image o)) (fun c _ hc => by
      rw [hz c (fun ⟨i, hi⟩ => hc (by rw [← hi]; exact Finset.mem_image_of_mem o (Finset.mem_univ i))), mul_zero]),
    Finset.sum_image (fun i _ j _ h => ho h)]
  exact CycEquiv.refl _

end Rho

section Elem

variable {Q : Quiv V}

/-- The elementary change of arrows `c ↦ c + g c`. -/
noncomputable def addData (g : Q.Arr → CPA Q k) (hgM : ∀ c, g c ∈ (M 1 : Submodule k (CPA Q k)))
    (hgc : ∀ c, ev (Q.hd c) * g c = g c ∧ g c * ev (Q.tl c) = g c) : SubstData Q Q k where
  x c := arr c + g c
  mem c := Submodule.add_mem _ (arr_mem_M_one c) (hgM c)
  left c := by rw [mul_add, ev_mul_arr, (hgc c).1]
  right c := by rw [add_mul, arr_mul_ev, (hgc c).2]

lemma addData_comp_neg (A : Q.Arr → Prop) (g : Q.Arr → CPA Q k) (hgM : ∀ c, g c ∈ (M 1 : Submodule k (CPA Q k)))
    (hgc : ∀ c, ev (Q.hd c) * g c = g c ∧ g c * ev (Q.tl c) = g c) (hg0 : ∀ c, ¬ A c → g c = 0)
    (hgA : ∀ c, Avoids A (g c)) :
    SubstData.comp (addData g hgM hgc) (addData (fun c => -g c) (fun c => Submodule.neg_mem _ (hgM c))
      (fun c => ⟨by rw [mul_neg, (hgc c).1], by rw [neg_mul, (hgc c).2]⟩)) = SubstData.id Q k := by
  ext c : 2
  show (addData g hgM hgc).hom (arr c + -g c) = arr c
  have hfix : (addData g hgM hgc).hom (g c) = g c :=
    hom_eq_self_of_avoids _ (fun c' hc' => by show arr c' + g c' = arr c'; rw [hg0 c' hc', add_zero]) (hgA c)
  rw [map_add, map_neg, hom_arr, hfix]
  show arr c + g c + -g c = arr c
  abel

lemma isGraded_addData {d : Q.Arr → G} (g : Q.Arr → CPA Q k) (hgM : ∀ c, g c ∈ (M 1 : Submodule k (CPA Q k)))
    (hgc : ∀ c, ev (Q.hd c) * g c = g c ∧ g c * ev (Q.tl c) = g c) (hgd : ∀ c, IsHomog d (d c) (g c)) :
    (addData g hgM hgc).IsGraded d d := fun c => (isHomog_arr c).add (hgd c)

/-- Negation of the arrows in `A`. -/
noncomputable def negData (A : Q.Arr → Prop) [DecidablePred A] : SubstData Q Q k where
  x c := if A c then -arr c else arr c
  mem c := by
    by_cases h : A c
    · rw [if_pos h]; exact Submodule.neg_mem _ (arr_mem_M_one c)
    · rw [if_neg h]; exact arr_mem_M_one c
  left c := by
    by_cases h : A c
    · rw [if_pos h, mul_neg, ev_mul_arr]
    · rw [if_neg h]; exact ev_mul_arr c
  right c := by
    by_cases h : A c
    · rw [if_pos h, neg_mul, arr_mul_ev]
    · rw [if_neg h]; exact arr_mul_ev c

lemma negData_comp (A : Q.Arr → Prop) [DecidablePred A] :
    SubstData.comp (negData (k := k) A) (negData A) = SubstData.id Q k := by
  ext c : 2
  show (negData A).hom (if A c then -arr c else arr c) = arr c
  by_cases h : A c
  · rw [if_pos h, map_neg, hom_arr]; show -(if A c then -arr c else arr c) = arr c; rw [if_pos h, neg_neg]
  · rw [if_neg h, hom_arr]; show (if A c then -arr c else arr c) = arr c; rw [if_neg h]

lemma isGraded_negData {d : Q.Arr → G} (A : Q.Arr → Prop) [DecidablePred A] : (negData (k := k) A).IsGraded d d := by
  intro c
  show IsHomog d (d c) (if A c then -arr c else arr c)
  split_ifs
  · exact (isHomog_arr c).neg
  · exact isHomog_arr c

end Elem

end QuiverMutation.QP
