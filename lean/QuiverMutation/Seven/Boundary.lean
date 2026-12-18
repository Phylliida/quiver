import QuiverMutation.Seven.Orbit

/-! # Boundary of positive definiteness for symmetric Cartan forms

If every proper principal submatrix is positive definite, testing on the
all-ones vector with each coordinate removed gives a degree bound. This
handles all graphs with at least as many edges as vertices at once. -/
namespace QuiverMutation.Seven
open AffClass FiniteType
open scoped Matrix
variable {n : ℕ} {B : Mat n}

def Boundary (B : Mat n) : Prop := ∀ {m}, m < n → ∀ f : Fin m → Fin n,
  Function.Injective f → PosDef (cartan (B.submatrix f f))

lemma Boundary.perm (b : Boundary B) (σ : Equiv.Perm (Fin n)) : Boundary (relabel σ B) := by
  intro m lt f inj; exact b lt (σ ∘ f) (σ.injective.comp inj)

lemma gcm (sk : IsSkew B) : UGFinite.GCM (cartan B) :=
  ⟨fun i => by simp [cartan],fun i j h => by simp [cartan,h],cartan_symm sk⟩

lemma psd_of_rows (sk : IsSkew B) (rows : ∀ i, 0 ≤ (cartan B *ᵥ (1 : Vec n)) i) :
    IsPSD (cartan B) := by
  have z := UGPattern.psd_of_u (K := Finset.univ) (gcm sk) (1 : Vec n) (fun i _ => by simp)
    (fun i _ => rows i)
  intro x;rw [bil_eq_sum];exact z x (by simp)

lemma Boundary.puncture {B : Mat (n+1)} (b : Boundary B) (sk : IsSkew B) (hn : 0 < n)
    (i : Fin (n+1)) : 2 * (cartan B *ᵥ (1 : Vec (n+1))) i ≤ bil (cartan B) 1 1 := by
  let f := i.succAbove
  have inj : Function.Injective f := Fin.succAbove_right_injective
  have hp := b (Nat.lt_succ_self n) f inj
  have pd : UGFinite.PosDefZ (cartan (B.submatrix f f)) := by
    intro x hx;have := hp x hx;rw [bil_eq_sum] at this;exact this
  have one : (1 : Vec n) ≠ 0 := fun z => by simpa using congrFun z ⟨0,hn⟩
  have l : 2 ≤ bil (cartan (B.submatrix f f)) 1 1 := by
    rw [bil_eq_sum];exact UGFinite.two_le_Q (gcm (isSkew_submatrix sk f)) pd one
  have pu : push f 1 = (1 : Vec (n+1)) - simple i := by
    funext j; by_cases h : j = i
    · subst j;rw [push_apply_of_notMem _ (Fin.succAbove_ne i)]; simp [simple]
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
    rw [push_apply_of_inj inj]
    simp [simple,Fin.succAbove_ne]
  rw [←cartan_submatrix inj,←bil_push,pu,sub_eq_add_neg,bil_add_left',bil_add_right',
      bil_add_right',bil_neg_left',bil_neg_left',bil_neg_right',bil_neg_right',
      bil_comm (isCartanLike_cartan sk) 1 (simple i),bil_simple_simple',(gcm sk).diag] at l
  have h : bil (cartan B) (simple i) 1 = (cartan B *ᵥ (1 : Vec (n+1))) i := by simp [bil,simple]
  rw [h] at l;linarith

theorem Boundary.dense (b : Boundary B) (sk : IsSkew B) (hn : 3 ≤ n)
    (dense : 2 * (n:ℤ) ≤ ∑ i, ∑ j, |B i j|) : IsPSD (cartan B) := by
  obtain ⟨r,rfl⟩ : ∃ r, n = r+1 := ⟨n-1,by omega⟩
  let x : Vec (r+1) := cartan B *ᵥ (1 : Vec (r+1))
  let t := bil (cartan B) 1 1
  have nonpos : t ≤ 0 := by unfold t;rw [←push_id 1,bil_one sk];omega
  have ub (i) : 2 * x i ≤ t := b.puncture sk (by omega) i
  have sum : ∑ i, x i = t := by simp [t,x,bil,dotProduct]
  have ine := Finset.sum_le_card_nsmul Finset.univ (fun i => 2*x i) t (fun i _ => ub i)
  rw [←Finset.mul_sum,sum,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ine
  have z : t = 0 := by
    have h : (2:ℤ) < ↑(r+1 : ℕ) := by omega
    nlinarith
  have all := (Finset.sum_eq_zero_iff_of_nonpos (s := Finset.univ)
    (f := x) (fun i _ => by linarith [ub i])).mp (sum.trans z)
  exact psd_of_rows sk fun i => le_of_eq (all i (Finset.mem_univ _)).symm

lemma psd_two (B : Mat 2) (sk : IsSkew B) (bound : ∀ i j, |B i j| ≤ 2) : IsPSD (cartan B) := by
  apply psd_of_rows sk
  intro i;fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,cartan] <;>
    linarith [bound 0 1,bound 1 0]
end QuiverMutation.Seven
