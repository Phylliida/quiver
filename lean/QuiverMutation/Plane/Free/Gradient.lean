import QuiverMutation.Plane.Free.Cofactors
/-! # Quantitative gradient at a simple root

Normalize the two orientations of each original edge by the positive
nullvector. A small excess propagates by g ↦ r g / (1+g). Counting vertices
by their *strictly increasing excess* avoids a graph path construction. -/
namespace QuiverMutation.Plane.Free
open Finset
variable {n : ℕ} {r g : ℝ} {c : Fin n → Fin n → ℝ} {i j : Fin n}
noncomputable def eps (r : ℝ) := (r-1)/(1+r)
lemma eps_pos (hr : 1 < r) : 0 < eps r := div_pos (by linarith) (by linarith)
lemma eps_lt (hr : 1 < r) : eps r < 1 := (div_lt_iff₀ (by linarith : 0 < 1+r)).mpr (by linarith)
lemma eps_mul (hr : 1 < r) : (1+eps r)*(1+r) = 2*r := by
  rw [add_mul,eps,div_mul_cancel₀ _ (by linarith : 1+r ≠ 0)];ring

structure Current (r : ℝ) (c : Fin n → Fin n → ℝ) : Prop where
  gt : 1 < r
  nn : ∀ i j, 0 ≤ c i j
  total : ∀ i, ∑ j, c i j = 1+r
  back : ∀ i j, 0 < c i j → c i j * c j i = r ∨ 4*r ≤ c i j * c j i

namespace Current
variable (h : Current r c)
include h
lemma le (i j) : c i j ≤ 1+r := by rw [←h.total i]; exact single_le_sum (fun a _ => h.nn i a) (mem_univ _)
lemma low (p : 0 < c i j) : r ≤ c i j * (1+r) := by
  have := mul_le_mul_of_nonneg_left (h.le j i) p.le
  have gt := h.gt;rcases h.back i j p with a|a <;> linarith
lemma single {s : Finset (Fin n)} (pos : 0 < ∑ j ∈ s, c i j) (sm : ∑ j ∈ s, c i j < 1+eps r) :
    ∃ j, c i j = ∑ l ∈ s, c i l := by
  have hr := h.gt
  obtain ⟨j,mem,p⟩ : ∃ j ∈ s, 0 < c i j := by
    by_contra! bad;exact not_le.mpr pos (sum_nonpos bad)
  refine ⟨j, (Finset.sum_eq_single_of_mem j mem ?_).symm⟩
  intro l ml ne
  by_contra nz
  have ha := h.low p
  have hb := h.low (lt_of_le_of_ne (h.nn i l) (Ne.symm nz))
  have sum := single_le_sum (s:=s.erase j) (f:=c i) (fun a _ => h.nn i a) (mem_erase.mpr ⟨ne,ml⟩)
  rw [sum_erase_eq_sub mem] at sum
  have z := mul_lt_mul_of_pos_right (show c i j + c i l < 1+eps r by linarith) (show 0 < 1+r by linarith)
  rw [eps_mul hr,add_mul] at z;linarith


lemma pass (p : 0 < g) (sm : g < eps r) (edge : c i j = 1+g) :
    (1+r) < 2*c j i ∧ (∑ k ∈ univ.erase i, c j k) = 1+r*g/(1+g) := by
  have hr := h.gt
  have b : c i j * (1+r) < 2*r := by
    rw [←eps_mul hr,edge];gcongr
  have a : c i j * c j i = r := (h.back i j (by linarith)).resolve_right (fun bad => by
    have := mul_le_mul_of_nonneg_left (h.le j i) (h.nn i j);linarith)
  rw [edge] at a
  constructor
  · apply (mul_lt_mul_iff_right₀ (show 0 < 1+g by linarith)).mp
    rw [edge] at b;linarith
  · rw [sum_erase_eq_sub (mem_univ _),h.total]
    field_simp;linarith

lemma step_bound (s : Finset (Fin n)) (used : ∀ j, j ∉ s → ∃ i, 1+r < 2*c j i ∧ c i j < 1+g)
    (p : 0 < g) (row : ∃ (i : Fin n) (T : Finset (Fin n)), ∑ a ∈ T, c i a = 1+g) :
    eps r ≤ r^s.card * g := by
  induction s using Finset.strongInductionOn generalizing g with
  | _ s ih =>
    have hr := h.gt
    have rp : 0 < r := by linarith
    by_cases sm : g < eps r
    · obtain ⟨i,T,e⟩ := row
      obtain ⟨j,f⟩ := h.single (s:=T) (i:=i) (by linarith) (by linarith)
      rw [e] at f
      obtain ⟨b,new⟩ := h.pass p sm f
      have mem : j ∈ s := by
        by_contra out
        obtain ⟨l,a,gap⟩ := used j out
        have ne : l ≠ i := by rintro rfl;linarith
        have t := single_le_sum (s:=univ.erase i) (f:=c j) (fun a _ => h.nn j a) (mem_erase.mpr ⟨ne,mem_univ _⟩)
        rw [sum_erase_eq_sub (mem_univ _),h.total] at t;linarith
      let g' := r*g/(1+g)
      have inc : g < g' := by
        rw [show g' = _ from rfl,lt_div_iff₀ (by positivity)]
        have key : eps r < r-1 := by
          rw [eps,div_lt_iff₀ (by linarith : 0 < 1+r)];nlinarith
        nlinarith
      have low := ih (s.erase j) (erase_ssubset mem) (g:=g') (by
        intro k nk
        by_cases eq : k = j
        · subst k;exact ⟨i,b,by linarith⟩
        · obtain ⟨l,bl,fl⟩ := used k (fun mk => nk (mem_erase.mpr ⟨eq,mk⟩))
          exact ⟨l,bl,by linarith⟩) (p.trans inc) ⟨j,_,new⟩
      refine low.trans ?_
      conv_rhs => rw [←card_erase_add_one mem,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_self (mul_pos rp p).le (by linarith)) (by positivity)
    · exact (le_of_not_gt sm).trans (le_mul_of_one_le_left p.le (one_le_pow₀ hr.le))

lemma gradient (T : Finset (Fin n)) (pos : 1 < ∑ j ∈ T, c i j) :
    eps r ≤ r^n * ((∑ j ∈ T, c i j)-1) := by
  simpa using h.step_bound univ (by simp) (sub_pos.mpr pos) ⟨i,T,by ring⟩
end Current
end QuiverMutation.Plane.Free
