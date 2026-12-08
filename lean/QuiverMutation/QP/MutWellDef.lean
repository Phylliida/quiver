import QuiverMutation.QP.Strip
import QuiverMutation.QP.SplitUnique

/-!
# Pre-mutation respects right-equivalence (DWZ I, Thm 5.2, Lemma 5.3; AO §6.3)

Given a (graded) right-equivalence `x : R⟨⟨A⟩⟩ → R⟨⟨A'⟩⟩` with inverse `y`, we construct directly (without the
auxiliary algebra `R⟨⟨Â⟩⟩` of DWZ) the substitution `ψ : R⟨⟨Ã⟩⟩ → R⟨⟨Ã'⟩⟩`
`c ↦ [x(c)]`, `[ba] ↦ [x(b) x(a)]`, `a* ↦ Σ_{a'} [N_{a a'}] a'*`, `b* ↦ Σ_{b'} b'* [M_{b' b}]`
(`N = C⁻¹`, `M = D⁻¹` for the first/last-letter matrices `C`, `D` of `x`, as in DWZ's proof of Lemma 5.3), prove
`ψ([f]) = [x(f)]` for nice `f`, `ψ' ψ = id`, and `ψ(μ̃S) ~ μ̃S'`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section Helpers

variable {Q : Quiv V} {v : V}

lemma brk_ev_mul (i : V) (f : CPA Q k) : brk v (ev i * f) = ev i * brk v f := by
  ext p
  rw [coeff_brk, coeff_ev_mul, coeff_brk]
  by_cases h1 : SF p
  · rw [dif_pos h1, dif_pos h1, coeff_ev_mul]; rfl
  · rw [dif_neg h1, dif_neg h1]; simp

lemma brk_mul_ev (i : V) (f : CPA Q k) : brk v (f * ev i) = brk v f * ev i := by
  ext p
  rw [coeff_brk, coeff_mul_ev, coeff_brk]
  by_cases h1 : SF p
  · rw [dif_pos h1, dif_pos h1, coeff_mul_ev]; rfl
  · rw [dif_neg h1, dif_neg h1]; simp

lemma brk_mem_M_one {f : CPA Q k} (hf : f ∈ (M 1 : Submodule k (CPA Q k))) :
    brk v f ∈ (M 1 : Submodule k (CPA (preMutQuiv Q v) k)) := by
  intro p hp
  rw [coeff_brk]
  split_ifs with h
  · exact hf _ (by have := len_expandPath_ge p h; show (p.w.flatMap expandArr).length < 1
                   rcases hw : p.w with _ | ⟨x, t⟩
                   · simp
                   · simp [Path.len, hw] at hp)
  · rfl

lemma ev_mul_arr_of_ne {Q : Quiv V} {i : V} (a : Q.Arr) (h : Q.hd a ≠ i) : (ev i * arr a : CPA Q k) = 0 := by
  rw [← ev_mul_arr a, ← mul_assoc, ev_mul_ev, if_neg (Ne.symm h), zero_mul]

lemma arr_mul_ev_of_ne {Q : Quiv V} {i : V} (a : Q.Arr) (h : Q.tl a ≠ i) : (arr a * ev i : CPA Q k) = 0 := by
  rw [← arr_mul_ev a, mul_assoc, ev_mul_ev, if_neg h, mul_zero]

lemma isNice_arr_mul_arr (b a : Q.Arr) (hb : Q.hd b ≠ v) (ha : Q.tl a ≠ v) : IsNice v (arr b * arr a : CPA Q k) := by
  rw [isNice_iff]
  exact ⟨by rw [← mul_assoc, ev_mul_arr_of_ne b hb, zero_mul], by rw [mul_assoc, arr_mul_ev_of_ne a ha, mul_zero]⟩

lemma isNice_arr (c : Q.Arr) (h1 : Q.hd c ≠ v) (h2 : Q.tl c ≠ v) : IsNice v (arr c : CPA Q k) := by
  rw [isNice_iff]; exact ⟨ev_mul_arr_of_ne c h1, arr_mul_ev_of_ne c h2⟩

lemma isNice_of_corner {i j : V} {f : CPA Q k} (hi : i ≠ v) (hj : j ≠ v) (h1 : ev i * f = f) (h2 : f * ev j = f) :
    IsNice v f := by
  rw [isNice_iff]
  constructor
  · rw [← h1, ← mul_assoc, ev_mul_ev, if_neg (Ne.symm hi), zero_mul]
  · rw [← h2, mul_assoc, ev_mul_ev, if_neg hj, mul_zero]

lemma CycEquiv.sum' {Q : Quiv V} {ι : Type*} (s : Finset ι) {f g : ι → CPA Q k} (h : ∀ i ∈ s, CycEquiv (f i) (g i)) :
    CycEquiv (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact CycEquiv.refl 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma isHomog_stripL {d : Q.Arr → G} {g : G} (a : Q.Arr) {f : CPA Q k} (hf : IsHomog d g f) :
    IsHomog d (g - d a) (stripL (Path.ofArr a) f) := by
  intro q hq
  rw [coeff_stripL_ofArr] at hq
  split_ifs at hq with h
  · have := hf _ hq
    simp only [Path.deg, Path.cons, List.map_cons, List.sum_cons] at this
    rw [← this]; simp [Path.deg]
  · exact absurd rfl hq

lemma isHomog_stripR {d : Q.Arr → G} {g : G} (a : Q.Arr) {f : CPA Q k} (hf : IsHomog d g f) :
    IsHomog d (g - d a) (stripR (Path.ofArr a) f) := by
  intro q hq
  rw [coeff_stripR] at hq
  split_ifs at hq with h
  · have := hf _ hq
    simp only [Path.deg, Path.comp_w, List.map_append, List.sum_append, Path.ofArr, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] at this
    rw [← this]; simp [Path.deg]
  · exact absurd rfl hq

/-- Sums over a subtype equal full sums when the terms outside vanish. -/
lemma sum_subtype_of_zero {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop) [DecidablePred P]
    (F : α → M) (hF : ∀ a, ¬ P a → F a = 0) : ∑ a : {a // P a}, F a.1 = ∑ a, F a := by
  rw [← Finset.sum_subtype (univ.filter P) (fun a => by simp) F]
  exact Finset.sum_filter_of_ne fun a _ h => by by_contra hP; exact h (hF a hP)

end Helpers

section Psi

variable {Q Q' : Quiv V} {v : V} (x : SubstData Q Q' k) (y : SubstData Q' Q k)

/-- `N_{a a'} = x(C^y_{a a'})` (the inverse of the first-letter matrix of `x`). -/
noncomputable def Nmat (a : Q.Arr) (a' : Q'.Arr) : CPA Q' k := x.hom (stripL (Path.ofArr a) (y.x a'))

/-- `M_{b' b} = x(D^y_{b' b})` (the inverse of the last-letter matrix of `x`). -/
noncomputable def Mmat (b' : Q'.Arr) (b : Q.Arr) : CPA Q' k := x.hom (stripR (Path.ofArr b) (y.x b'))

/-- The arrow images of `ψ`. -/
noncomputable def psiX : (preMutQuiv Q v).Arr → CPA (preMutQuiv Q' v) k
  | Sum.inl c => brk v (x.x c.1)
  | Sum.inr (Sum.inl z) => brk v (x.x z.1.1 * x.x z.1.2)
  | Sum.inr (Sum.inr (Sum.inl a)) => ∑ a' : {a' : Q'.Arr // Q'.hd a' = v},
      brk v (Nmat x y a.1 a'.1) * arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inl a')))
  | Sum.inr (Sum.inr (Sum.inr b)) => ∑ b' : {b' : Q'.Arr // Q'.tl b' = v},
      arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inr b'))) * brk v (Mmat x y b'.1 b.1)

lemma ev_mul_Nmat (a : Q.Arr) (a' : Q'.Arr) : ev (Q.tl a) * Nmat x y a a' = Nmat x y a a' := by
  rw [Nmat, ← x.hom_ev, ← map_mul, ev_mul_stripL]

lemma Mmat_mul_ev (b' : Q'.Arr) (b : Q.Arr) : Mmat x y b' b * ev (Q.hd b) = Mmat x y b' b := by
  rw [Mmat, ← x.hom_ev, ← map_mul, stripR_mul_ev]

variable (v) in
/-- The substitution `ψ : R⟨⟨Ã⟩⟩ → R⟨⟨Ã'⟩⟩` (DWZ Lemma 5.3, restricted to `R⟨⟨Ã⟩⟩`). -/
noncomputable def psi : SubstData (preMutQuiv Q v) (preMutQuiv Q' v) k where
  x := psiX x y
  mem z := by
    rcases z with (c | z | a | b)
    · exact brk_mem_M_one (x.mem _)
    · exact brk_mem_M_one (mul_mem_M_right _ (x.mem _))
    · exact Submodule.sum_mem _ fun a' _ => mul_mem_M_left _ (arr_mem_M_one _)
    · exact Submodule.sum_mem _ fun b' _ => mul_mem_M_right _ (arr_mem_M_one _)
  left z := by
    rcases z with (c | z | a | b)
    · show ev (Q.hd c.1) * brk v (x.x c.1) = brk v (x.x c.1)
      rw [← brk_ev_mul, x.left]
    · show ev (Q.hd z.1.1) * brk v (x.x z.1.1 * x.x z.1.2) = brk v (x.x z.1.1 * x.x z.1.2)
      rw [← brk_ev_mul, ← mul_assoc, x.left]
    · show ev (Q.tl a.1) * psiX x y (Sum.inr (Sum.inr (Sum.inl a))) = psiX x y (Sum.inr (Sum.inr (Sum.inl a)))
      simp only [psiX, Finset.mul_sum, ← mul_assoc, ← brk_ev_mul, ev_mul_Nmat]
    · show ev v * psiX x y (Sum.inr (Sum.inr (Sum.inr b))) = psiX x y (Sum.inr (Sum.inr (Sum.inr b)))
      simp only [psiX, Finset.mul_sum, ← mul_assoc]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [show (ev v : CPA (preMutQuiv Q' v) k) * arr (Sum.inr (Sum.inr (Sum.inr b'))) =
        arr (Sum.inr (Sum.inr (Sum.inr b'))) from
          ev_mul_arr (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inr b')))]
  right z := by
    rcases z with (c | z | a | b)
    · show brk v (x.x c.1) * ev (Q.tl c.1) = brk v (x.x c.1)
      rw [← brk_mul_ev, x.right]
    · show brk v (x.x z.1.1 * x.x z.1.2) * ev (Q.tl z.1.2) = brk v (x.x z.1.1 * x.x z.1.2)
      rw [← brk_mul_ev, mul_assoc, x.right]
    · show psiX x y (Sum.inr (Sum.inr (Sum.inl a))) * ev v = psiX x y (Sum.inr (Sum.inr (Sum.inl a)))
      simp only [psiX, Finset.sum_mul, mul_assoc]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [show arr (Sum.inr (Sum.inr (Sum.inl a'))) * (ev v : CPA (preMutQuiv Q' v) k) =
        arr (Sum.inr (Sum.inr (Sum.inl a'))) from
          arr_mul_ev (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inl a')))]
    · show psiX x y (Sum.inr (Sum.inr (Sum.inr b))) * ev (Q.hd b.1) = psiX x y (Sum.inr (Sum.inr (Sum.inr b)))
      simp only [psiX, Finset.sum_mul, mul_assoc, ← brk_mul_ev, Mmat_mul_ev]

lemma psi_x (z : (preMutQuiv Q v).Arr) : (psi v x y).x z = psiX x y z := rfl

lemma isSF_psiX (z : (preMutQuiv Q v).Arr) (hz : ¬ IsStar z) : IsSF (psiX x y z) := by
  rcases z with (c | z | a | b)
  · exact isSF_brk _
  · exact isSF_brk _
  · exact absurd trivial hz
  · exact absurd trivial hz

variable (hQ : Q.NoLoops) (hQ' : Q'.NoLoops)
include hQ hQ'

/-- `expD' ∘ ψ = x ∘ expD`. -/
lemma expD_comp_psi : SubstData.comp (expD k Q' v) (psi v x y) = SubstData.comp x (expD k Q v) := by
  ext z : 2
  show (expD k Q' v).hom (psiX x y z) = x.hom (expX z)
  rcases z with (c | z | a | b)
  · show (expD k Q' v).hom (brk v (x.x c.1)) = x.hom (arr c.1)
    have hn : IsNice v (x.x c.1) := by
      have := IsNice.map _ x.hom_ev (isNice_arr (k := k) (v := v) c.1 c.2.1 c.2.2)
      rwa [hom_arr] at this
    rw [expD_brk hQ' hn, hom_arr]
  · show (expD k Q' v).hom (brk v (x.x z.1.1 * x.x z.1.2)) = x.hom (arr z.1.1 * arr z.1.2)
    have hn : IsNice v (x.x z.1.1 * x.x z.1.2) := by
      have := IsNice.map _ x.hom_ev (isNice_arr_mul_arr (k := k) (v := v) z.1.1 z.1.2
        (fun h => hQ z.1.1 (h.trans z.2.1.symm)) (fun h => hQ z.1.2 (z.2.2.trans h.symm)))
      rwa [map_mul, hom_arr, hom_arr] at this
    rw [expD_brk hQ' hn, map_mul, hom_arr, hom_arr]
  · show (expD k Q' v).hom (∑ a' : {a' : Q'.Arr // Q'.hd a' = v}, _) = x.hom 0
    rw [map_zero, map_sum]
    refine Finset.sum_eq_zero fun a' _ => ?_
    rw [map_mul, hom_arr]; show _ * (0 : CPA Q' k) = 0; rw [mul_zero]
  · show (expD k Q' v).hom (∑ b' : {b' : Q'.Arr // Q'.tl b' = v}, _) = x.hom 0
    rw [map_zero, map_sum]
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [map_mul, hom_arr]; show (0 : CPA Q' k) * _ = 0; rw [zero_mul]

/-- **`ψ([f]) = [x(f)]`** for nice `f`. -/
theorem psi_brk {f : CPA Q k} (hf : IsNice v f) : (psi v x y).hom (brk v f) = brk v (x.hom f) := by
  have hsf : IsSF ((psi v x y).hom (brk v f)) := IsSF.hom _ (isSF_psiX x y) (isSF_brk f)
  rw [← brk_expD hsf, ← AlgHom.comp_apply, ← comp_hom, expD_comp_psi x y hQ hQ', comp_hom, AlgHom.comp_apply,
    expD_brk hQ hf]

end Psi

section Inverse

variable {Q Q' : Quiv V} {v : V} (x : SubstData Q Q' k) (y : SubstData Q' Q k)
variable (hQ : Q.NoLoops) (hQ' : Q'.NoLoops)
  (hxy : SubstData.comp x y = SubstData.id Q' k) (hyx : SubstData.comp y x = SubstData.id Q k)
include hQ hQ' hxy hyx

omit hxy in
lemma hom_hom_of_comp (f : CPA Q k) : y.hom (x.hom f) = f := by
  rw [← AlgHom.comp_apply, ← comp_hom, hyx, id_hom]; rfl

/-- **`ψ_y ∘ ψ_x = id`.** -/
theorem psi_comp : SubstData.comp (psi v y x) (psi v x y) = SubstData.id (preMutQuiv Q v) k := by
  have hyxa : ∀ a, y.hom (x.x a) = arr a := fun a => by rw [← hom_arr x a, hom_hom_of_comp x y hQ hQ' hyx]
  ext z : 2
  show (psi v y x).hom (psiX x y z) = arr z
  rcases z with (c | z | a | b)
  · show (psi v y x).hom (brk v (x.x c.1)) = arr (Sum.inl c)
    have hn : IsNice v (x.x c.1) := by
      have := IsNice.map _ x.hom_ev (isNice_arr (k := k) (v := v) c.1 c.2.1 c.2.2)
      rwa [hom_arr] at this
    rw [psi_brk y x hQ' hQ hn, hyxa, brk_arr_old c.1 c.2.1 c.2.2]
  · show (psi v y x).hom (brk v (x.x z.1.1 * x.x z.1.2)) = arr (Sum.inr (Sum.inl z))
    have hn : IsNice v (x.x z.1.1 * x.x z.1.2) := by
      have := IsNice.map _ x.hom_ev (isNice_arr_mul_arr (k := k) (v := v) z.1.1 z.1.2
        (fun h => hQ z.1.1 (h.trans z.2.1.symm)) (fun h => hQ z.1.2 (z.2.2.trans h.symm)))
      rwa [map_mul, hom_arr, hom_arr] at this
    rw [psi_brk y x hQ' hQ hn, map_mul, hyxa, hyxa, brk_arr_mul_arr z.1.1 z.1.2 z.2.1 z.2.2]
  · -- `a*`
    obtain ⟨a, ha⟩ := a
    have htla : Q.tl a ≠ v := fun h => hQ a (ha.trans h.symm)
    show (psi v y x).hom (∑ a' : {a' : Q'.Arr // Q'.hd a' = v}, brk v (Nmat x y a a'.1) *
      arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inl a')))) = arr (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))
    have hCn : ∀ a' : {a' : Q'.Arr // Q'.hd a' = v}, IsNice v (stripL (Path.ofArr a) (y.x a'.1)) := fun a' =>
      isNice_of_corner htla (fun h => hQ' a'.1 (a'.2.trans h.symm)) (ev_mul_stripL _ _) (stripL_mul_ev _ (y.right _))
    have hNn : ∀ (a' : {a' : Q'.Arr // Q'.hd a' = v}) (a'' : {a'' : Q.Arr // Q.hd a'' = v}),
        IsNice v (Nmat y x a'.1 a''.1) := fun a' a'' =>
      isNice_of_corner (fun h => hQ' a'.1 (a'.2.trans h.symm)) (fun h => hQ a''.1 (a''.2.trans h.symm))
        (ev_mul_Nmat y x _ _) (by rw [Nmat, ← y.hom_ev, ← map_mul, stripL_mul_ev _ (x.right _)])
    have hNx : ∀ a' : {a' : Q'.Arr // Q'.hd a' = v}, IsNice v (Nmat x y a a'.1) := fun a' => by
      have := IsNice.map _ x.hom_ev (hCn a'); exact this
    rw [map_sum]
    simp only [map_mul, hom_arr]
    simp only [show ∀ a' : {a' : Q'.Arr // Q'.hd a' = v}, (psi v y x).hom (brk v (Nmat x y a a'.1)) =
        brk v (stripL (Path.ofArr a) (y.x a'.1)) from fun a' => by
      rw [psi_brk y x hQ' hQ (hNx a'), Nmat, hom_hom_of_comp x y hQ hQ' hyx]]
    show ∑ a' : {a' : Q'.Arr // Q'.hd a' = v}, brk v (stripL (Path.ofArr a) (y.x a'.1)) *
      (∑ a'' : {a'' : Q.Arr // Q.hd a'' = v}, brk v (Nmat y x a'.1 a''.1) *
        arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inl a'')))) = _
    simp only [Finset.mul_sum, ← mul_assoc, ← brk_mul hQ (hCn _) (hNn _ _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← brk_sum]
    have hid : ∀ a'' : {a'' : Q.Arr // Q.hd a'' = v}, ∑ a' : {a' : Q'.Arr // Q'.hd a' = v},
        stripL (Path.ofArr a) (y.x a'.1) * Nmat y x a'.1 a''.1 = if a = a''.1 then ev (Q.tl a''.1) else 0 := by
      intro a''
      rw [sum_subtype_of_zero (fun a' => Q'.hd a' = v)
        (fun a' => stripL (Path.ofArr a) (y.x a') * Nmat y x a' a''.1)
        (fun a' h => by
          show stripL (Path.ofArr a) (y.x a') * Nmat y x a' a''.1 = 0
          rw [stripL_eq_zero_of_hd a (y.left a') (fun h' => h (h'.symm.trans ha)), zero_mul])]
      exact stripL_identity y x hyx a a''.1
    simp only [hid]
    rw [Finset.sum_eq_single ⟨a, ha⟩]
    · rw [if_pos rfl, brk_ev]
      exact ev_mul_arr (Q := preMutQuiv Q v) (k := k) (Sum.inr (Sum.inr (Sum.inl ⟨a, ha⟩)))
    · intro a'' _ h
      rw [if_neg (fun h' => h (Subtype.ext h'.symm)), brk_zero, zero_mul]
    · simp
  · -- `b*`
    obtain ⟨b, hb⟩ := b
    have hhdb : Q.hd b ≠ v := fun h => hQ b (h.trans hb.symm)
    show (psi v y x).hom (∑ b' : {b' : Q'.Arr // Q'.tl b' = v},
      arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inr b'))) * brk v (Mmat x y b'.1 b)) =
        arr (Sum.inr (Sum.inr (Sum.inr ⟨b, hb⟩)))
    have hDn : ∀ b' : {b' : Q'.Arr // Q'.tl b' = v}, IsNice v (stripR (Path.ofArr b) (y.x b'.1)) := fun b' =>
      isNice_of_corner (fun h => hQ' b'.1 (h.trans b'.2.symm)) hhdb (ev_mul_stripR _ (y.left _)) (stripR_mul_ev _ _)
    have hMn : ∀ (b'' : {b'' : Q.Arr // Q.tl b'' = v}) (b' : {b' : Q'.Arr // Q'.tl b' = v}),
        IsNice v (Mmat y x b''.1 b'.1) := fun b'' b' =>
      isNice_of_corner (fun h => hQ b''.1 (h.trans b''.2.symm)) (fun h => hQ' b'.1 (h.trans b'.2.symm))
        (by rw [Mmat, ← y.hom_ev, ← map_mul, ev_mul_stripR _ (x.left _)]) (Mmat_mul_ev y x _ _)
    have hMx : ∀ b' : {b' : Q'.Arr // Q'.tl b' = v}, IsNice v (Mmat x y b'.1 b) := fun b' =>
      IsNice.map _ x.hom_ev (hDn b')
    rw [map_sum]
    simp only [map_mul, hom_arr]
    simp only [show ∀ b' : {b' : Q'.Arr // Q'.tl b' = v}, (psi v y x).hom (brk v (Mmat x y b'.1 b)) =
        brk v (stripR (Path.ofArr b) (y.x b'.1)) from fun b' => by
      rw [psi_brk y x hQ' hQ (hMx b'), Mmat, hom_hom_of_comp x y hQ hQ' hyx]]
    show ∑ b' : {b' : Q'.Arr // Q'.tl b' = v},
      (∑ b'' : {b'' : Q.Arr // Q.tl b'' = v}, arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inr b''))) *
        brk v (Mmat y x b''.1 b'.1)) * brk v (stripR (Path.ofArr b) (y.x b'.1)) = _
    simp only [Finset.sum_mul, mul_assoc, ← brk_mul hQ (hMn _ _) (hDn _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← brk_sum]
    have hid : ∀ b'' : {b'' : Q.Arr // Q.tl b'' = v}, ∑ b' : {b' : Q'.Arr // Q'.tl b' = v},
        Mmat y x b''.1 b'.1 * stripR (Path.ofArr b) (y.x b'.1) = if b''.1 = b then ev (Q.hd b''.1) else 0 := by
      intro b''
      rw [sum_subtype_of_zero (fun b' => Q'.tl b' = v)
        (fun b' => Mmat y x b''.1 b' * stripR (Path.ofArr b) (y.x b'))
        (fun b' h => by
          show Mmat y x b''.1 b' * stripR (Path.ofArr b) (y.x b') = 0
          rw [Mmat, stripR_eq_zero_of_tl b' (x.right b''.1) (fun h' => h (h'.trans b''.2)), map_zero, zero_mul])]
      exact stripR_identity y x hyx b''.1 b
    simp only [hid]
    rw [Finset.sum_eq_single ⟨b, hb⟩]
    · rw [if_pos rfl, brk_ev]
      exact arr_mul_ev (Q := preMutQuiv Q v) (k := k) (Sum.inr (Sum.inr (Sum.inr ⟨b, hb⟩)))
    · intro b'' _ h
      rw [if_neg (fun h' => h (Subtype.ext h')), brk_zero, mul_zero]
    · simp

end Inverse

section Graded

variable {Q Q' : Quiv V} {v : V} (x : SubstData Q Q' k) (y : SubstData Q' Q k)

/-- `ψ` is graded for the pre-mutation gradings. -/
theorem psi_isGraded {d : Q.Arr → G} {d' : Q'.Arr → G} (hxg : x.IsGraded d d') (hyg : y.IsGraded d' d) (ra rb : G) :
    (psi v x y).IsGraded (pmDeg Q v d ra rb) (pmDeg Q' v d' ra rb) := by
  intro z
  rcases z with (c | z | a | b)
  · exact brk_homog d' ra rb (hxg c.1)
  · exact brk_homog d' ra rb ((hxg z.1.1).mul (hxg z.1.2))
  · refine isHomog_sum _ _ fun a' _ => ?_
    have h1 := brk_homog (v := v) d' ra rb (hxg.hom _ _ (isHomog_stripL a.1 (hyg a'.1)))
    have h2 := isHomog_arr (Q := preMutQuiv Q' v) (k := k) (d := pmDeg Q' v d' ra rb)
      (Sum.inr (Sum.inr (Sum.inl a')))
    have := h1.mul h2
    convert this using 1
    show ra - d a.1 = d' a'.1 - d a.1 + (ra - d' a'.1)
    abel
  · refine isHomog_sum _ _ fun b' _ => ?_
    have h1 := brk_homog (v := v) d' ra rb (hxg.hom _ _ (isHomog_stripR b.1 (hyg b'.1)))
    have h2 := isHomog_arr (Q := preMutQuiv Q' v) (k := k) (d := pmDeg Q' v d' ra rb)
      (Sum.inr (Sum.inr (Sum.inr b')))
    have := h2.mul h1
    convert this using 1
    show rb - d b.1 = rb - d' b'.1 + (d' b'.1 - d b.1)
    abel

end Graded

section Potential

variable {Q Q' : Quiv V} {v : V}

lemma rot_hd_of_cons {p : Path Q} (hc : p.IsCyc) {a : Q.Arr} {t : List Q.Arr} (hw : p.w = a :: t) :
    p.rot.hd = Q.tl a := by
  unfold Path.rot
  rw [dif_pos hc]
  show Q.midV p.hd p.w p.tl 1 = Q.tl a
  rw [hw, midV_cons_succ, midV_zero]

lemma isNice_pushF_rotOff (hQ : Q.NoLoops) {S : CPA Q k} (hS : S.IsPot) : IsNice v (pushF (rotOff v) S) := by
  intro q hq
  obtain ⟨p, hp, hpS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  rw [Finset.mem_filter] at hp
  have hpc := hS p hpS
  have hqc : q.IsCyc := by rw [← hp.2]; unfold rotOff; split_ifs; exacts [hpc.rot_cyc, hpc]
  have hhd : q.hd ≠ v := by
    rw [← hp.2]; unfold rotOff
    split_ifs with h
    · obtain ⟨a, t, hw⟩ := List.exists_cons_of_length_pos hpc.2
      rw [rot_hd_of_cons hpc hw]
      have hv := p.valid; rw [hw] at hv
      intro h'; exact hQ a (hv.1.trans (h.trans h'.symm))
    · exact h
  exact ⟨hhd, hqc.1 ▸ hhd⟩

lemma single_deltaPath (z : {ba : Q.Arr × Q.Arr // Q.tl ba.1 = v ∧ Q.hd ba.2 = v}) :
    (single (deltaPath z) : CPA (preMutQuiv Q v) k) = arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inl z)) *
      (arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inl ⟨z.1.2, z.2.2⟩))) *
        arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inr ⟨z.1.1, z.2.1⟩)))) := by
  rw [← ev_mul_prod_arr (deltaPath z)]
  simp only [deltaPath, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]
  rw [show (ev (Q.hd z.1.1) : CPA (preMutQuiv Q v) k) * arr (Sum.inr (Sum.inl z)) = arr (Sum.inr (Sum.inl z)) from
    ev_mul_arr (Q := preMutQuiv Q v) (k := k) (Sum.inr (Sum.inl z))]

/-- The index set of `Δ` is the product of the arrows into and out of `v`. -/
def pairEquiv (Q : Quiv V) (v : V) :
    {b : Q.Arr // Q.tl b = v} × {a : Q.Arr // Q.hd a = v} ≃ {ba : Q.Arr × Q.Arr // Q.tl ba.1 = v ∧ Q.hd ba.2 = v} where
  toFun p := ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩
  invFun z := (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

lemma delta_eq (Q : Quiv V) (v : V) : (delta Q v : CPA (preMutQuiv Q v) k) =
    ∑ b : {b : Q.Arr // Q.tl b = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
      arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inl ⟨(b.1, a.1), b.2, a.2⟩)) *
        (arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inl a))) *
          arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inr (Sum.inr b)))) := by
  rw [delta, ← Fintype.sum_prod_type', ← (pairEquiv Q v).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [single_deltaPath]; rfl

variable (x : SubstData Q Q' k) (y : SubstData Q' Q k) (hQ : Q.NoLoops) (hQ' : Q'.NoLoops)
  (hxy : SubstData.comp x y = SubstData.id Q' k)

include hQ hQ' hxy in
/-- **`ψ(Δ_v(A)) ~ Δ_v(A')`** (the heart of DWZ Lemma 5.3). -/
theorem psi_delta : CycEquiv ((psi v x y).hom (delta Q v)) (delta Q' v) := by
  -- notation
  let D : {b : Q.Arr // Q.tl b = v} → {b'' : Q'.Arr // Q'.tl b'' = v} → CPA (preMutQuiv Q' v) k :=
    fun b b'' => brk v (stripR (Path.ofArr b''.1) (x.x b.1))
  let C : {a'' : Q'.Arr // Q'.hd a'' = v} → {a : Q.Arr // Q.hd a = v} → CPA (preMutQuiv Q' v) k :=
    fun a'' a => brk v (stripL (Path.ofArr a''.1) (x.x a.1))
  let PA : {a : Q.Arr // Q.hd a = v} → CPA (preMutQuiv Q' v) k :=
    fun a => (psi v x y).x (Sum.inr (Sum.inr (Sum.inl a)))
  let PB : {b : Q.Arr // Q.tl b = v} → CPA (preMutQuiv Q' v) k :=
    fun b => (psi v x y).x (Sum.inr (Sum.inr (Sum.inr b)))
  let AR : {b'' : Q'.Arr // Q'.tl b'' = v} → {a'' : Q'.Arr // Q'.hd a'' = v} → CPA (preMutQuiv Q' v) k :=
    fun b'' a'' => arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inl ⟨(b''.1, a''.1), b''.2, a''.2⟩))
  let AS : {a'' : Q'.Arr // Q'.hd a'' = v} → CPA (preMutQuiv Q' v) k :=
    fun a'' => arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inl a'')))
  let BS : {b'' : Q'.Arr // Q'.tl b'' = v} → CPA (preMutQuiv Q' v) k :=
    fun b'' => arr (Q := preMutQuiv Q' v) (Sum.inr (Sum.inr (Sum.inr b'')))
  -- niceness facts
  have hDn : ∀ (b : {b : Q.Arr // Q.tl b = v}) (b'' : {b'' : Q'.Arr // Q'.tl b'' = v}),
      IsNice v (stripR (Path.ofArr b''.1) (x.x b.1)) := fun b b'' =>
    isNice_of_corner (fun h => hQ b.1 (h.trans b.2.symm)) (fun h => hQ' b''.1 (h.trans b''.2.symm))
      (ev_mul_stripR _ (x.left _)) (stripR_mul_ev _ _)
  have hCn : ∀ (a'' : {a'' : Q'.Arr // Q'.hd a'' = v}) (a : {a : Q.Arr // Q.hd a = v}),
      IsNice v (stripL (Path.ofArr a''.1) (x.x a.1)) := fun a'' a =>
    isNice_of_corner (fun h => hQ' a''.1 (a''.2.trans h.symm)) (fun h => hQ a.1 (a.2.trans h.symm))
      (ev_mul_stripL _ _) (stripL_mul_ev _ (x.right _))
  -- F1: `[x(b) x(a)] = Σ D [b''a''] C`
  have F1 : ∀ (b : {b : Q.Arr // Q.tl b = v}) (a : {a : Q.Arr // Q.hd a = v}),
      brk v (x.x b.1 * x.x a.1) = ∑ b'', ∑ a'', D b b'' * (AR b'' a'' * C a'' a) := by
    intro b a
    have hb : x.x b.1 = ∑ b'' : {b'' : Q'.Arr // Q'.tl b'' = v}, stripR (Path.ofArr b''.1) (x.x b.1) * arr b''.1 := by
      rw [sum_subtype_of_zero (fun b'' => Q'.tl b'' = v) (fun b'' => stripR (Path.ofArr b'') (x.x b.1) * arr b'')
        (fun b'' h => by
          show stripR (Path.ofArr b'') (x.x b.1) * arr b'' = 0
          rw [stripR_eq_zero_of_tl b'' (x.right b.1) (fun h' => h (h'.trans b.2)), zero_mul])]
      exact eq_sum_stripR_mul_arr (x.mem _)
    have ha : x.x a.1 = ∑ a'' : {a'' : Q'.Arr // Q'.hd a'' = v}, arr a''.1 * stripL (Path.ofArr a''.1) (x.x a.1) := by
      rw [sum_subtype_of_zero (fun a'' => Q'.hd a'' = v) (fun a'' => arr a'' * stripL (Path.ofArr a'') (x.x a.1))
        (fun a'' h => by
          show arr a'' * stripL (Path.ofArr a'') (x.x a.1) = 0
          rw [stripL_eq_zero_of_hd a'' (x.left a.1) (fun h' => h (h'.trans a.2)), mul_zero])]
      exact eq_sum_arr_mul_stripL (x.mem _)
    rw [hb, ha, Finset.sum_mul, brk_sum]
    refine Finset.sum_congr rfl fun b'' _ => ?_
    rw [Finset.mul_sum, brk_sum]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    have hAn : IsNice v (arr b''.1 * arr a''.1 : CPA Q' k) :=
      isNice_arr_mul_arr _ _ (fun h => hQ' b''.1 (h.trans b''.2.symm)) (fun h => hQ' a''.1 (a''.2.trans h.symm))
    rw [show stripR (Path.ofArr b''.1) (x.x b.1) * arr b''.1 * (arr a''.1 * stripL (Path.ofArr a''.1) (x.x a.1)) =
      stripR (Path.ofArr b''.1) (x.x b.1) * ((arr b''.1 * arr a''.1) * stripL (Path.ofArr a''.1) (x.x a.1)) by
        simp only [mul_assoc],
      brk_mul hQ' (hDn b b'') (hAn.mul (hCn a'' a)), brk_mul hQ' hAn (hCn a'' a),
      brk_arr_mul_arr b''.1 a''.1 b''.2 a''.2]
  -- F2: `Σ_a C a'' a ψ(a*) = a''*`
  have F2 : ∀ a'' : {a'' : Q'.Arr // Q'.hd a'' = v}, ∑ a, C a'' a * PA a = AS a'' := by
    intro a''
    have hNn : ∀ (a : {a : Q.Arr // Q.hd a = v}) (a' : {a' : Q'.Arr // Q'.hd a' = v}), IsNice v (Nmat x y a.1 a'.1) :=
      fun a a' => isNice_of_corner (fun h => hQ a.1 (a.2.trans h.symm)) (fun h => hQ' a'.1 (a'.2.trans h.symm))
        (ev_mul_Nmat x y _ _) (by rw [Nmat, ← x.hom_ev, ← map_mul, stripL_mul_ev _ (y.right _)])
    show ∑ a, C a'' a * (∑ a' : {a' : Q'.Arr // Q'.hd a' = v}, brk v (Nmat x y a.1 a'.1) * AS a') = AS a''
    simp only [Finset.mul_sum, ← mul_assoc, C, ← brk_mul hQ' (hCn _ _) (hNn _ _)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← brk_sum]
    have hid : ∀ a' : {a' : Q'.Arr // Q'.hd a' = v}, ∑ a : {a : Q.Arr // Q.hd a = v},
        stripL (Path.ofArr a''.1) (x.x a.1) * Nmat x y a.1 a'.1 = if a''.1 = a'.1 then ev (Q'.tl a'.1) else 0 := by
      intro a'
      rw [sum_subtype_of_zero (fun a => Q.hd a = v) (fun a => stripL (Path.ofArr a''.1) (x.x a) * Nmat x y a a'.1)
        (fun a h => by
          show stripL (Path.ofArr a''.1) (x.x a) * Nmat x y a a'.1 = 0
          rw [stripL_eq_zero_of_hd a''.1 (x.left a) (fun h' => h (h'.symm.trans a''.2)), zero_mul])]
      exact stripL_identity x y hxy a''.1 a'.1
    simp only [hid]
    rw [Finset.sum_eq_single a'']
    · rw [if_pos rfl, brk_ev]
      exact ev_mul_arr (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inl a'')))
    · intro a' _ h; rw [if_neg (fun h' => h (Subtype.ext h'.symm)), brk_zero, zero_mul]
    · simp
  -- F3: `Σ_b ψ(b*) D b b'' = b''*`
  have F3 : ∀ b'' : {b'' : Q'.Arr // Q'.tl b'' = v}, ∑ b, PB b * D b b'' = BS b'' := by
    intro b''
    have hMn : ∀ (b' : {b' : Q'.Arr // Q'.tl b' = v}) (b : {b : Q.Arr // Q.tl b = v}), IsNice v (Mmat x y b'.1 b.1) :=
      fun b' b => isNice_of_corner (fun h => hQ' b'.1 (h.trans b'.2.symm)) (fun h => hQ b.1 (h.trans b.2.symm))
        (by rw [Mmat, ← x.hom_ev, ← map_mul, ev_mul_stripR _ (y.left _)]) (Mmat_mul_ev x y _ _)
    show ∑ b, (∑ b' : {b' : Q'.Arr // Q'.tl b' = v}, BS b' * brk v (Mmat x y b'.1 b.1)) * D b b'' = BS b''
    simp only [Finset.sum_mul, mul_assoc, D, ← brk_mul hQ' (hMn _ _) (hDn _ _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← brk_sum]
    have hid : ∀ b' : {b' : Q'.Arr // Q'.tl b' = v}, ∑ b : {b : Q.Arr // Q.tl b = v},
        Mmat x y b'.1 b.1 * stripR (Path.ofArr b''.1) (x.x b.1) = if b'.1 = b''.1 then ev (Q'.hd b'.1) else 0 := by
      intro b'
      rw [sum_subtype_of_zero (fun b => Q.tl b = v) (fun b => Mmat x y b'.1 b * stripR (Path.ofArr b''.1) (x.x b))
        (fun b h => by
          show Mmat x y b'.1 b * stripR (Path.ofArr b''.1) (x.x b) = 0
          rw [Mmat, stripR_eq_zero_of_tl b (y.right b'.1) (fun h' => h (h'.trans b'.2)), map_zero, zero_mul])]
      exact stripR_identity x y hxy b'.1 b''.1
    simp only [hid]
    rw [Finset.sum_eq_single b'']
    · rw [if_pos rfl, brk_ev]
      exact arr_mul_ev (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inr b'')))
    · intro b' _ h; rw [if_neg (fun h' => h (Subtype.ext h')), brk_zero, mul_zero]
    · simp
  -- assemble
  have e1 : (psi v x y).hom (delta Q v) =
      ∑ b, ∑ b'', ∑ a'', (D b b'' * (AR b'' a'' * AS a'')) * PB b := by
    rw [delta_eq, map_sum]
    simp only [map_sum, map_mul, hom_arr]
    show ∑ b, ∑ a, brk v (x.x b.1 * x.x a.1) * (PA a * PB b) = _
    simp only [F1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b'' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [← F2 a'', Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_assoc]
  have hcorD : ∀ b b'', IsCorner (Q.hd b.1) (Q'.hd b''.1) (D b b'') := fun b b'' => by
    rw [CPA.isCorner_iff]
    show ev (Q.hd b.1) * brk v (stripR (Path.ofArr b''.1) (x.x b.1)) * ev (Q'.hd b''.1) = _
    rw [← brk_ev_mul, ← brk_mul_ev, ev_mul_stripR _ (x.left _), stripR_mul_ev]
  have hcorPB : ∀ b, IsCorner v (Q.hd b.1) (PB b) := fun b => by
    rw [CPA.isCorner_iff]
    rw [show ev v * PB b = PB b from (psi v x y).left (Sum.inr (Sum.inr (Sum.inr b)))]
    exact (psi v x y).right (Sum.inr (Sum.inr (Sum.inr b)))
  have e2 : CycEquiv (∑ b, ∑ b'', ∑ a'', (D b b'' * (AR b'' a'' * AS a'')) * PB b)
      (∑ b, ∑ b'', ∑ a'', PB b * (D b b'' * (AR b'' a'' * AS a''))) := by
    refine CycEquiv.sum' _ fun b _ => CycEquiv.sum' _ fun b'' _ => CycEquiv.sum' _ fun a'' _ => ?_
    refine cycEquiv_mul_comm ((hcorD b b'').mul ((isCorner_arr (Q := preMutQuiv Q' v) _).mul
      (isCorner_arr (Q := preMutQuiv Q' v) _))) (hcorPB b) ?_
    exact mul_mem_M_left _ (mul_mem_M_right _ (arr_mem_M_one _))
  have e3 : ∑ b, ∑ b'', ∑ a'', PB b * (D b b'' * (AR b'' a'' * AS a'')) =
      ∑ b'', ∑ a'', BS b'' * (AR b'' a'' * AS a'') := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b'' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a'' _ => ?_
    rw [← F3 b'', Finset.sum_mul]
    simp only [mul_assoc]
  have e4 : CycEquiv (∑ b'', ∑ a'', BS b'' * (AR b'' a'' * AS a'')) (delta Q' v) := by
    rw [delta_eq]
    refine CycEquiv.sum' _ fun b'' _ => CycEquiv.sum' _ fun a'' _ => ?_
    have := cycEquiv_mul_comm (isCorner_arr (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inr b''))))
      ((isCorner_arr (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inl ⟨(b''.1, a''.1), b''.2, a''.2⟩))).mul
        (isCorner_arr (Q := preMutQuiv Q' v) (k := k) (Sum.inr (Sum.inr (Sum.inl a''))))) (arr_mem_M_one _)
    rw [mul_assoc] at this
    exact this
  rw [e1]
  exact e2.trans (e3 ▸ e4)

include hQ hQ' in
/-- **`ψ([S]) ~ [S']`.** -/
theorem psi_bracket {S : CPA Q k} {S' : CPA Q' k} (hS : S.IsPot) (hS' : S'.IsPot) (hc : CycEquiv (x.hom S) S') :
    CycEquiv ((psi v x y).hom (bracket v S)) (bracket v S') := by
  rw [bracket_eq_brk, bracket_eq_brk, psi_brk x y hQ hQ' (isNice_pushF_rotOff hQ hS)]
  refine brk_cycEquiv hQ' ((hS.pushF rotOff_mem_orbit).map x) (hS'.pushF rotOff_mem_orbit)
    (IsNice.map _ x.hom_ev (isNice_pushF_rotOff hQ hS)) (isNice_pushF_rotOff hQ' hS') ?_
  exact (((cycEquiv_pushF rotOff_mem_orbit hS).map x).trans hc).trans (cycEquiv_pushF rotOff_mem_orbit hS').symm

end Potential

section Thm52

variable {r : G}

/-- **DWZ Theorem 5.2** (graded: AO §6.3): the (graded) right-equivalence class of the pre-mutation
`μ̃_v(A, S)` is determined by the (graded) right-equivalence class of `(A, S)`. Stated for the generalized graded
QPs of `GQP` with arbitrary constants `ra + rb = r` for the degrees of the starred arrows (left/right graded
pre-mutation: `(ra, rb) = (r, 0)`, `(0, r)`). -/
theorem GRightEquiv.preMut {P P' : GQP V k G r} (h : GRightEquiv P P') (v : V) (h2 : P.Q.NoTwoCycleAt v)
    (h2' : P'.Q.NoTwoCycleAt v) (ra rb : G) (hr : ra + rb = r) :
    GRightEquiv (P.preMut v h2 ra rb hr) (P'.preMut v h2' ra rb hr) := by
  obtain ⟨x, y, hxy, hyx, hxg, hyg, hc⟩ := h.data
  refine GRightEquiv.of_data (P := P.preMut v h2 ra rb hr) (P' := P'.preMut v h2' ra rb hr) (psi v x y) (psi v y x)
    (psi_comp y x P'.noLoops P.noLoops hyx hxy) (psi_comp x y P.noLoops P'.noLoops hxy hyx)
    (psi_isGraded x y hxg hyg ra rb) ?_
  show CycEquiv ((psi v x y).hom (bracket v P.S + delta P.Q v)) (bracket v P'.S + delta P'.Q v)
  rw [map_add]
  exact (psi_bracket x y P.noLoops P'.noLoops P.isPot P'.isPot hc).add (psi_delta x y P.noLoops P'.noLoops hxy)

end Thm52

end QuiverMutation.QP

namespace QuiverMutation.QP

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]
  {r : G}

/-- **DWZ Corollary 5.4 / Definition 5.5** (graded: AO Def. 6.8): left graded QP-mutation is well defined on
graded right-equivalence classes: if `P ≅ P'`, `P₁` is a left graded mutation of `P` and `P₁'` one of `P'` (at the
same vertex), then `P₁ ≅ P₁'`. -/
theorem GQP.IsGradedMutL.rightEquiv {P P' P₁ P₁' : GQP V k G r} {v : V} {h2 : P.Q.NoTwoCycleAt v}
    {h2' : P'.Q.NoTwoCycleAt v} (h : GRightEquiv P P') (h₁ : P.IsGradedMutL v h2 P₁)
    (h₁' : P'.IsGradedMutL v h2' P₁') : GRightEquiv P₁ P₁' := by
  obtain ⟨hr₁, T, hT, e⟩ := h₁
  obtain ⟨hr₁', T', hT', e'⟩ := h₁'
  have e2 : GRightEquiv (T.sum P₁) (T'.sum P₁') :=
    (GRightEquiv.sum_comm _ _).trans (e.symm.trans ((h.preMut v h2 h2' r 0 (add_zero r)).trans
      (e'.trans (GRightEquiv.sum_comm _ _))))
  exact (GQP.split_unique hT hr₁ hT' hr₁' e2).2

/-- **DWZ Corollary 5.4** for right graded QP-mutation ([C, Rem. 2.14]). -/
theorem GQP.IsGradedMutR.rightEquiv {P P' P₁ P₁' : GQP V k G r} {v : V} {h2 : P.Q.NoTwoCycleAt v}
    {h2' : P'.Q.NoTwoCycleAt v} (h : GRightEquiv P P') (h₁ : P.IsGradedMutR v h2 P₁)
    (h₁' : P'.IsGradedMutR v h2' P₁') : GRightEquiv P₁ P₁' := by
  obtain ⟨hr₁, T, hT, e⟩ := h₁
  obtain ⟨hr₁', T', hT', e'⟩ := h₁'
  have e2 : GRightEquiv (T.sum P₁) (T'.sum P₁') :=
    (GRightEquiv.sum_comm _ _).trans (e.symm.trans ((h.preMut v h2 h2' 0 r (zero_add r)).trans
      (e'.trans (GRightEquiv.sum_comm _ _))))
  exact (GQP.split_unique hT hr₁ hT' hr₁' e2).2

end QuiverMutation.QP
