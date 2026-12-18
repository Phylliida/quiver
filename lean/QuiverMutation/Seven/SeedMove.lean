import QuiverMutation.Seven.AtPivot

/-! # Why failure of the transported signing actually obstructs realization

It is not enough that a *particular* signing fails, unless alternative
signings are accounted for. At a genuine acyclic seed the signed c-vector
update is exactly the companion mutation, possibly switching the pivot.
Changes of input vertex signs commute with that operation. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n : ℕ} {Q B S T : Mat n} {k : Fin n}

lemma move_switch (sk : IsSkew B) (a : Admissible S B) (b : Admissible T B)
    (sy : ∀ i j, S i j = S j i) (ty : ∀ i j, T i j = T j i)
    {e : Fin n → ℤ} (sg : ∀ i, e i = 1 ∨ e i = -1)
    (h : ∀ i j, T i j = e i * e j * S i j) (k i j : Fin n) :
    compMut T B k i j = e i * e j * compMut S B k i j := by
  by_cases ij : i = j
  · subst j; have z : B k k = 0 := by have := sk k k;omega
    rw [compMut_diag ty b.1 z,compMut_diag sy a.1 z,sign_sq sg,one_mul]
  by_cases ik : i = k
  · subst i;rw [comp_spoke sk b (Ne.symm ij),comp_spoke sk a (Ne.symm ij),h];split <;> ring
  by_cases jk : j = k
  · subst j;rw [compMut_symm sy,compMut_symm ty,comp_spoke sk b ij,comp_spoke sk a ij,h]
    split <;> ring
  rw [compMut_ij sk ty b.1 ik jk,compMut_ij sk sy a.1 ik jk,h,h,h]
  rcases sg k with u|u <;> rw [u] <;> ring

lemma move_unique (sk : IsSkew B) (a : Admissible S B) (b : Admissible T B)
    (sy : ∀ i j, S i j = S j i) (ty : ∀ i j, T i j = T j i)
    (good : Admissible (compMut T B k) (mutate k B)) : Admissible (compMut S B k) (mutate k B) := by
  obtain ⟨e,sg,h⟩ := admissible_unique sk a b sy ty
  exact admissible_conj sg (move_switch sk a b sy ty sg h k) (mutate_isSkew sk) good

lemma coef_in (sk : IsSkew Q) (up : UpperLabelled Q) (ks : List (Fin n)) (k i : Fin n)
    (ne : i ≠ k) :
    mcoef (seedOf Q ks) k i = (if Nonneg ((seedOf Q ks).cvec k) then
      (if (seedOf Q ks).B k i < 0 then cGram Q ks k i else 0) - cGram Q ks k i
      else -(if (seedOf Q ks).B k i < 0 then cGram Q ks k i else 0)) := by
  have abs : |cGram Q ks k i| = |(seedOf Q ks).B k i| := aT_abs sk up ks ne.symm
  have s := seedB_skew sk up ks k i
  unfold mcoef pos
  by_cases g : Nonneg ((seedOf Q ks).cvec k)
  · rw [if_pos g,if_pos g]
    rcases lt_trichotomy ((seedOf Q ks).B k i) 0 with l|l|l
    · rw [if_pos l];omega
    · rw [l,abs_zero,abs_eq_zero] at abs;simp [l,abs]
    have neg : cGram Q ks k i < 0 := green_out sk up ks g l
    rw [abs_of_neg neg,abs_of_pos l] at abs;rw [if_neg l.not_gt];omega
  rw [if_neg g,if_neg g]
  by_cases l : (seedOf Q ks).B k i < 0
  · have neg : cGram Q ks k i < 0 := by
      change aT Q ks k i < 0; rw [aT_symm sk up]; exact red_in sk up ks g (by omega)
    rw [abs_of_neg neg,abs_of_neg l] at abs; rw [if_pos l];omega
  rw [if_neg l];omega

lemma gram_step (sk : IsSkew Q) (up : UpperLabelled Q) (ks : List (Fin n)) (k) :
    Admissible (compMut (cGram Q ks) (seedOf Q ks).B k) (mutate k (seedOf Q ks).B) := by
  let T := cGram Q ks
  let B := (seedOf Q ks).B
  let e (i : Fin n) : ℤ := if i = k ∧ Nonneg ((seedOf Q ks).cvec k) then -1 else 1
  have sg (i) : e i = 1 ∨ e i = -1 := by unfold e;split <;> simp
  have old := cGram_admissible sk up ks
  have sy : ∀ i j, T i j = T j i := aT_symm sk up ks
  have new := cGram_admissible sk up (ks++[k]);rw [seedB_mutate sk up] at new
  have bs : IsSkew B := seedB_skew sk up ks
  have pivot (j) (ne : j ≠ k) : cGram Q (ks++[k]) k j = e k * e j * compMut T B k k j := by
    change aT Q (ks++[k]) k j = _
    rw [aT_mutate_k sk up ks k ne,coef_in sk up ks k j ne,comp_spoke bs old ne]
    change -(cGram Q ks k j + _ * 2) = _
    unfold e B; simp only [ne, false_and, if_false, true_and]
    split_ifs <;> ring
  apply admissible_conj sg _ (mutate_isSkew bs) new
  intro i j
  by_cases ik : i = k
  · subst i;by_cases jk : j = k
    · subst j; rw [sign_sq sg,one_mul,new.1,(compMut_quasi bs old sy k).2.1]
    exact pivot j jk
  by_cases jk : j = k
  · subst j;rw [show cGram Q (ks++[k]) i k = cGram Q (ks++[k]) k i from aT_symm sk up _ _ _,
      mul_comm (e i),compMut_symm sy k i];exact pivot i ik
  change aT Q (ks++[k]) i j = e i * e j * compMut T B k i j
  rw [aT_mutate sk up ks k ik jk,coef_in sk up ks k i ik,coef_in sk up ks k j jk,compMut_apply]
  simp only [e,ik,jk,false_and,if_false,T,B,old.1, aT, cGram]
  have h : bil (cartan Q) ((seedOf Q ks).cvec i) ((seedOf Q ks).cvec k) =
      bil (cartan Q) ((seedOf Q ks).cvec k) ((seedOf Q ks).cvec i) := sy i k
  rw [h];split_ifs <;> ring
end QuiverMutation.Seven
