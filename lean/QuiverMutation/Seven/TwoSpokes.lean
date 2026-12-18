import QuiverMutation.Seven.NoClique

/-! A rim meeting a straddling pair of spokes, and whose third vertex
is not joined to the pivot. -/
namespace QuiverMutation.Seven
open FiniteType
variable {n : ℕ} {B S : Mat n} {k x y z : Fin n}

lemma one_of_different_neighbors (sk : IsSkew B) (t : Thin B S) (xk : x ≠ k) (zk : z ≠ k)
    (zx : z ≠ x) (absent : B k z = 0) (edge : B x z ≠ 0) (h : B k x ≠ 0) : |B k x| = 1 := by
  have bound := abs_le_two_of_psd t.sym t.adm.1 t.psd x k xk
  suffices u : |S x k| = 1 by rwa [t.adm.2.1 _ _ xk,sk k x,abs_neg] at u
  have ne := spoke_ne t.adm xk.symm (by rw [sk k x];exact neg_ne_zero.mpr h)
  by_contra bad
  obtain ⟨e,s⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ S x k = -2*e := by
    rw [abs_le] at bound
    by_cases le : 0 ≤ S x k
    · rw [abs_of_nonneg le] at bad;exact ⟨-1,.inr rfl,by omega⟩
    rw [abs_of_nonpos (by omega)] at bad;exact ⟨1,.inl rfl,by omega⟩
  have q : bil S (simple x + e • simple k) (simple x + e • simple k) = 0 := by
    simp only [bil_add_left',bil_add_right',bil_smul_left',bil_smul_right',bil_simple_simple',
      t.adm.1,t.sym k x,s.2]
    rcases s.1 with h|h <;> rw [h] <;> norm_num
  have v := isotropic_bil_zero t.sym t.psd q (simple z)
  have zero : S k z = 0 := by rw [←abs_eq_zero,t.adm.2.1 _ _ zk.symm,absent,abs_zero]
  simp only [bil_add_left',bil_smul_left',bil_simple_simple',zero,mul_zero,add_zero] at v
  exact spoke_ne t.adm zx edge v

def EastWest (B : Mat n) (k x y : Fin n) :=
  B k x < 0 ∧ 0 < B k y ∨ 0 < B k x ∧ B k y < 0

lemma small_delta (sk : IsSkew B) (t : Thin B S) (xk : x ≠ k) (yk : y ≠ k)
    (wx : |B k x| = 1) (wy : |B k y| = 1) (opp : EastWest B k x y) :
    |mutate k B x y - B x y| = 1 ∧ |compMut S B k x y - S x y| = 1 := by
  obtain ⟨u,_⟩ := comp_through sk t.adm t.sym xk yk opp
  constructor
  · rw [mutate,if_neg (not_or_intro xk yk),sk k x]
    unfold EastWest at opp
    rw [abs_eq (by decide)] at wx wy
    rcases opp with h|h
    · rw [show B k x = -1 by omega,show B k y = 1 by omega];norm_num [pos]
    · rw [show B k x = 1 by omega,show B k y = -1 by omega];norm_num [pos]
  rw [u,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,t.adm.2.1 _ _ xk.symm,
      t.adm.2.1 _ _ yk.symm,wx,wy,one_mul]

def triFace (B : Mat n) (k x y : Fin n) :=
  (0 < B k x ∧ 0 < B x y ∧ 0 < B y k) ∨ (B k x < 0 ∧ B x y < 0 ∧ B y k < 0)

lemma tri_rule : Rule S B ![z,x,y] ↔
    (Odd (ind (S z x) + ind (S x y) + ind (S y z)) ↔ triFace B z x y) := by
  have o : (IsFwd B ![z,x,y] ∨ IsBwd B ![z,x,y]) ↔ triFace B z x y := by
    refine ⟨tri_signs,?_⟩
    rintro (⟨h,l,u⟩|⟨h,l,u⟩)
    · left; intro i;fin_cases i <;> assumption
    · right;intro i;fin_cases i <;> assumption
  unfold Rule count
  rw [o,card_filter_pos,Fin.sum_univ_three];rfl

lemma sign_small {a b : ℤ} (e : |a-b| = 1) (x : a ≠ 0) (y : b ≠ 0) :
    (a < 0 ↔ b < 0) ∧ (0 < a ↔ 0 < b) ∧ ind a = ind b := by
  rw [abs_eq (by decide)] at e;unfold ind;split_ifs <;> omega

/-- When the old edge survives it keeps both signs. -/
lemma triangle_survives (sk : IsSkew B) (t : Thin B S) (xk : x ≠ k) (yk : y ≠ k) (zk : z ≠ k)
    (xy : x ≠ y) (zx : z ≠ x) (zy : z ≠ y) (no : B k z = 0) (e : B z x ≠ 0) (f : B y z ≠ 0)
    (non : mutate k B x y ≠ 0) (old : B x y ≠ 0) (opp : EastWest B k x y) :
    Rule (compMut S B k) (mutate k B) ![z,x,y] := by
  have o := opp;unfold EastWest at o
  have wx := one_of_different_neighbors sk t xk zk zx no (by rw [sk z x];exact neg_ne_zero.mpr e) (by omega)
  have wy := one_of_different_neighbors sk t yk zk zy no f (by omega)
  obtain ⟨p,q⟩ := small_delta sk t xk yk wx wy opp
  obtain ⟨l,r,_⟩ := sign_small p non old
  have cp := compMut_quasi sk t.adm t.sym k
  have sig := (sign_small q (by rw [←abs_ne_zero,cp.2.2 _ _ xy];exact abs_ne_zero.mpr non)
    (spoke_ne t.adm xy.symm old)).2.2
  have ex := flat sk t.adm t.sym zk xk (by omega)
  have ey := flat sk t.adm t.sym yk zk (by omega)
  have ori : Rule S B ![z,x,y] := t.adm.2.2 _ _ (tri_chordless zx xy zy e old f)
  rw [tri_rule] at ori ⊢
  unfold triFace at *
  rw [sig,ex.1,ex.2,ey.1,ey.2,l,r];exact ori
end QuiverMutation.Seven
