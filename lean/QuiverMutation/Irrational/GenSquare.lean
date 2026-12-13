import QuiverMutation.Irrational.Main

/-! # The weight-`2m` cycle (IRRATIONAL.md §7)

Generalization of `Irrational/Square.lean` from weight 4 to weight `2m`, `m ≥ 2`.
With `r = √(m²-1)`, `α = m+r`, `β = m-r` (so `αβ = 1`, `0 < β < 1 < α`), the restoring
word `T = (0,2,1,3)` acts on `sq a b` by `T = [-1 2m; -2m 4m²-1]` with eigenvectors
`(α,1)`, `(β,1)` and eigenvalues `β²`, `α²`. The contracting vector `sq α 1` stays
strictly positive under every word. -/
namespace Persistent.Gen
open Matrix Tang QuiverMutation QuiverMutation.PolyArea
noncomputable section

/-- The cycle `0→1→2→3→0` with weight `2m` on every edge. -/
def Cg (m : ℤ) : Mat 4 := !![0,2*m,0,-(2*m); -(2*m),0,2*m,0; 0,-(2*m),0,2*m; 2*m,0,-(2*m),0]

lemma mut02 (m : ℤ) : gmutateSeq [0,2] (Cg m) = -Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmutateSeq, gmutate, Cg, pos]
lemma mut13 (m : ℤ) : gmutateSeq [1,3] (-Cg m) = Cg m := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gmutateSeq, gmutate, Cg, pos]
lemma mutT (m : ℤ) : gmutateSeq T (Cg m) = Cg m := by
  rw [show T = [0,2] ++ [1,3] from rfl, gmutateSeq_append, mut02, mut13]

lemma rot {m : ℤ} (hm : 0 < m) (a b : ℝ) :
    walk ⟨Cg m, sq a b⟩ T = ⟨Cg m, sq (2*m*b-a) ((4*m^2-1)*b-2*m*a)⟩ := by
  unfold walk; rw [mutT]; congr 1
  have p1 : pos (2*m) = 2*m := max_eq_left (by omega)
  have p2 : pos (-(2*m)) = 0 := max_eq_right (by omega)
  have e2 : gmutate 2 (gmutate 0 (Cg m)) = -Cg m := mut02 m
  have r2 : ∀ j, gmutate 0 (Cg m) 2 j = Cg m 2 j := gmutate_row_of_zero (by decide) (by simp [Cg])
  have r3 : ∀ j, gmutate 1 (-Cg m) 3 j = (-Cg m) 3 j :=
    gmutate_row_of_zero (by decide) (by simp [Cg])
  simp only [T, rtransportSeq, e2]
  simp only [rtransport, Fin.sum_univ_four, r2, r3]
  funext i; fin_cases i <;> simp [Cg, sq, Function.update, p1, p2] <;> ring

lemma skewC (m : ℤ) : GIsSkew (Cg m) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Cg]
lemma evenC (m : ℤ) : ∀ i j, Even (Cg m i j) := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Cg]

lemma good_sq (m : ℤ) (a b : ℝ) : OK ⟨Cg m, sq a b⟩ := by
  refine ⟨skewC m, evenC m, ?_⟩
  intro i; fin_cases i <;> simp [Cg, sq, Fin.sum_univ_four]

section irr
variable (m : ℤ)
/-- `r = √(m²-1)`. -/
def rg : ℝ := Real.sqrt ((m:ℝ)^2 - 1)
/-- `α = m + r`. -/
def ag : ℝ := m + rg m
/-- `β = m - r`. -/
def bg : ℝ := m - rg m
variable {m} (hm : 2 ≤ m)
include hm
lemma hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
lemma r2 : rg m * rg m = (m:ℝ)^2 - 1 := by
  unfold rg; rw [← pow_two, Real.sq_sqrt (by nlinarith [hmR hm])]
lemma rpos : 0 < rg m := by
  unfold rg; apply Real.sqrt_pos.mpr; nlinarith [hmR hm]
lemma rlt : rg m < m := by nlinarith [r2 hm, rpos hm, hmR hm]
lemma abe : ag m * bg m = 1 := by unfold ag bg; nlinarith [r2 hm]
lemma bpos : 0 < bg m := by unfold bg; linarith [rlt hm]
lemma blt : bg m < 1 := by
  have := abe hm; have := bpos hm
  have : 1 < ag m := by unfold ag; linarith [rpos hm, hmR hm]
  nlinarith
lemma agt : 1 < ag m := by unfold ag; linarith [rpos hm, hmR hm]
end irr

/-- `eig a b = a·(α,1) + b·(β,1)` on both opposite pairs. -/
def eig (m : ℤ) (a b : ℝ) : Fin 4 → ℝ := a • sq (ag m) 1 + b • sq (bg m) 1
lemma eig_pair (m : ℤ) (a b : ℝ) : eig m a b = sq (a*ag m+b*bg m) (a+b) := by
  funext i; fin_cases i <;> simp [eig,sq]

variable {m : ℤ} (hm : 2 ≤ m)
include hm

lemma rot_eig (a b : ℝ) :
    walk ⟨Cg m,eig m a b⟩ T = ⟨Cg m,eig m (bg m^2*a) (ag m^2*b)⟩ := by
  have h1 := abe hm
  have e1 : 2*m-ag m = bg m^2*ag m := by unfold ag bg at *; linear_combination (-(m:ℝ) + rg m) * h1
  have e2 : 2*m-bg m = ag m^2*bg m := by unfold ag bg at *; linear_combination (-(m:ℝ) - rg m) * h1
  have e3 : 4*m^2-1-2*m*ag m = bg m^2 := by unfold ag bg at *; linear_combination h1
  have e4 : 4*m^2-1-2*m*bg m = ag m^2 := by unfold ag bg at *; linear_combination h1
  rw [eig_pair,eig_pair,rot (by omega)]; congr 2
  · linear_combination a * e1 + b * e2
  · linear_combination a * e3 + b * e4

lemma inv_eig (a b : ℝ) :
    walk ⟨Cg m,eig m a b⟩ T.reverse = ⟨Cg m,eig m (ag m^2*a) (bg m^2*b)⟩ := by
  have h := rev_step ⟨Cg m,eig m (ag m^2*a) (bg m^2*b)⟩ (by rw [eig_pair]; exact good_sq _ _ _) T
  have hab : bg m^2 * ag m^2 = 1 := by rw [← mul_pow, mul_comm, abe hm, one_pow]
  rwa [rot_eig hm,← mul_assoc,← mul_assoc,mul_comm (ag m^2) (bg m^2),hab,one_mul,one_mul] at h

omit hm in
lemma sq_pos_int (hm : 1 ≤ m) (w : List (Fin 4)) (i : Fin 4) :
    1 ≤ rtransportSeq w (Cg m) (fun _ => (1:ℝ)) i := by
  let s : St (Fin 4) := ⟨Cg m,fun _ => 1⟩
  have p1 : pos (2*m) = 2*m := max_eq_left (by omega)
  have p2 : pos (-(2*m)) = 0 := max_eq_right (by omega)
  have hs : Good (fun _ => True) s := by
    refine ⟨skewC m, fun i j _ _ => evenC m i j, fun i h => (h trivial).elim,?_⟩
    intro i _; fin_cases i <;> simp [s,Cg,mulVec,dotProduct,Fin.sum_univ_four]
  have hi : ∀ k, Inc s k := by
    intro k; fin_cases k <;> simp [Inc,s,budget,Cg,Fin.sum_univ_four,p1,p2] <;> omega
  obtain ⟨u,hu,he⟩ := normalize hs (fun _ => by change (0:ℤ) ≤ 1; decide) (fun k _ => hi k) w
    (fun _ _ => trivial)
  have h := hu.v_le_run i
  rw [he] at h
  have ht := congrFun (rt_int w (Cg m) (fun _ => 1)) i
  simp only [Int.cast_one] at ht
  rw [ht]; exact_mod_cast (show (1:ℤ) ≤ (s.run w).v i from h)

/-- Strict positivity of the contracting vector `(α,1,α,1)` under every word. -/
lemma sq_pos (w : List (Fin 4)) (i : Fin 4) : 0 < rtransportSeq w (Cg m) (sq (ag m) 1) i := by
  have hr := rpos hm
  have h0 : eig m (1-bg m) (ag m-1) = (2*rg m) • (fun _ => (1:ℝ)) := by
    rw [eig_pair]; funext j; fin_cases j <;> simp [sq,ag,bg] <;> ring
  have hlower (n : ℕ) : 2*rg m ≤
      rtransportSeq w (Cg m) (eig m ((ag m^2)^n*(1-bg m)) ((bg m^2)^n*(ag m-1))) i := by
    have he : ∃ u, walk ⟨Cg m,eig m (1-bg m) (ag m-1)⟩ u =
        ⟨Cg m,eig m ((ag m^2)^n*(1-bg m)) ((bg m^2)^n*(ag m-1))⟩ := by
      induction n with
      | zero => exact ⟨[], by simp⟩
      | succ n ih =>
        obtain ⟨u,hu⟩ := ih
        exact ⟨u++T.reverse, by rw [app,hu,inv_eig hm]; congr 2 <;> ring⟩
    obtain ⟨u,hu⟩ := he
    change 2*rg m ≤ (walk (⟨Cg m,eig m _ _⟩ : RS _) w).v i
    rw [← hu, ← app, h0]
    have hy := lin (u++w) (Cg m) (fun _ => 1) (fun _ => 1) (2*rg m) 0
    simp only [zero_smul,add_zero] at hy
    exact (show 2*rg m ≤ rtransportSeq (u++w) (Cg m) ((2*rg m) • (fun _ : Fin 4 => (1:ℝ))) i by
      rw [hy, Pi.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_right (by linarith) (sq_pos_int (by omega) _ _))
  by_contra! hn
  let D := (ag m-1)*rtransportSeq w (Cg m) (sq (bg m) 1) i
  have hb := bpos hm
  have hb1 := blt hm
  have hl : Filter.Tendsto (fun n : ℕ => (bg m^2)^n*D) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (show bg m^2 < 1 by nlinarith)).mul_const D
  obtain ⟨n,hn'⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ)<2*rg m by linarith))).exists
  have hbad := hlower n
  rw [eig,lin,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hbad
  have e : 0 ≤ (ag m^2)^n*(1-bg m) := mul_nonneg (by positivity) (by linarith)
  change (bg m^2)^n * ((ag m-1)*rtransportSeq w (Cg m) (sq (bg m) 1) i) < 2*rg m at hn'
  nlinarith [mul_nonpos_of_nonneg_of_nonpos e hn]

end
end Persistent.Gen
