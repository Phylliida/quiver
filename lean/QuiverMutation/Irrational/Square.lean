import QuiverMutation.Irrational.Lift

/-! The weight-four cycle. Its contracting irrational vector survives strictly under
all words, by applying integral normalization to backwards periods. -/
namespace Persistent
open Matrix Tang QuiverMutation QuiverMutation.PolyArea
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma lin (w : List ι) (B : Matrix ι ι ℤ) (x y : ι → ℝ) (a b : ℝ) :
    rtransportSeq w B (a • x + b • y) = a • rtransportSeq w B x + b • rtransportSeq w B y := by
  induction w generalizing B x y with
  | nil => rfl
  | cons k w ih =>
    simp only [rtransportSeq]
    rw [← ih]
    congr 1
    funext i; by_cases e : i=k
    · subst i; simp only [rtransport,Function.update_self,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Finset.mul_sum,mul_sub,mul_add,Finset.sum_add_distrib]
      simp only [mul_left_comm (↑(pos _):ℝ) a, mul_left_comm (↑(pos _):ℝ) b,← Finset.mul_sum]; ring
    · simp [rtransport,e]

lemma rt_int (w : List ι) (B : Matrix ι ι ℤ) (x : ι → ℤ) :
    rtransportSeq w B (fun i => (x i : ℝ)) = fun i => (((⟨B,x⟩ : St ι).run w).v i : ℝ) := by
  induction w generalizing B x with
  | nil => rfl
  | cons k w ih => rw [rtransportSeq,rtransport_intCast,ih]; rfl

def C : Mat 4 := !![0,4,0,-4; -4,0,4,0; 0,-4,0,4; 4,0,-4,0]
def sq (a b : ℝ) : Fin 4 → ℝ := ![a,b,a,b]
def T : List (Fin 4) := [0,2,1,3]
def R : List (Fin 4) := [1,3,0,2]

def r : ℝ := Real.sqrt 3
def α : ℝ := 2+r
def β : ℝ := 2-r
def δ : ℝ := 7+4*r
def ε : ℝ := 7-4*r
lemma r2 : r*r = 3 := by unfold r; rw [← pow_two, Real.sq_sqrt (by norm_num)]
lemma rlo : 1 < r := by nlinarith [r2,show 0 ≤ r from Real.sqrt_nonneg _]
lemma rhi : r < 2 := by nlinarith [r2]
lemma dgt : 2 < δ := by unfold δ; linarith [rlo]
lemma dei : δ * ε = 1 := by unfold δ ε; nlinarith [r2]
lemma epos : 0 < ε := by nlinarith [dei,dgt]

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
lemma rot (a b : ℝ) : walk ⟨C,sq a b⟩ T = ⟨C,sq (4*b-a) (15*b-4*a)⟩ := by
  have hB : gmutateSeq T C = C := by decide +kernel
  let v : Vec 4 := ![1,0,1,0]
  let w : Vec 4 := ![0,1,0,1]
  have hv : ((⟨C,v⟩ : St _).run T).v = ![-1,-4,-1,-4] := by unfold v; decide +kernel
  have hw : ((⟨C,w⟩ : St _).run T).v = ![4,15,4,15] := by unfold w; decide +kernel
  have he : sq a b = a • (fun i => (v i : ℝ)) + b • (fun i => (w i : ℝ)) := by
    funext i; fin_cases i <;> simp [sq, v,w]
  unfold walk; rw [hB,he,lin,rt_int,rt_int,hv,hw]; congr 1
  funext i; fin_cases i <;> norm_num [sq] <;> ring

lemma rev_step (s : RS ι) (hs : OK s) (w : List ι) : walk (walk s w) w.reverse = s := by
  induction w generalizing s with
  | nil => rfl
  | cons k w ih => rw [List.reverse_cons, cons, app, ih _ (ok_step hs k),cons,nil,twice hs]

lemma good_sq (a b : ℝ) : OK ⟨C,sq a b⟩ := by
  refine ⟨show GIsSkew C from by unfold GIsSkew; decide,show ∀ i j, Even (C i j) from by simp only [even_iff_two_dvd]; decide,?_⟩
  intro i; fin_cases i <;> norm_num [C,sq,Fin.sum_univ_succ]

def eig (a b : ℝ) : Fin 4 → ℝ := a • sq α 1 + b • sq β 1
lemma eig_pair (a b : ℝ) : eig a b = sq (a*α+b*β) (a+b) := by
  funext i; fin_cases i <;> simp [eig,sq]

lemma rot_eig (a b : ℝ) : walk ⟨C,eig a b⟩ T = ⟨C,eig (ε*a) (δ*b)⟩ := by
  have e1 : 4-α = ε*α := by unfold α ε; nlinarith [r2]
  have e2 : 4-β = δ*β := by unfold β δ; nlinarith [r2]
  have e3 : 15-4*α = ε := by unfold α ε; ring
  have e4 : 15-4*β = δ := by unfold β δ; ring
  rw [eig_pair,eig_pair,rot]; congr 2
  · linear_combination a * e1 + b * e2
  · linear_combination a * e3 + b * e4

lemma inv_eig (a b : ℝ) : walk ⟨C,eig a b⟩ T.reverse = ⟨C,eig (δ*a) (ε*b)⟩ := by
  have h := rev_step ⟨C,eig (δ*a) (ε*b)⟩ (by rw [eig_pair]; exact good_sq _ _) T
  rwa [rot_eig,← mul_assoc,← mul_assoc,mul_comm ε δ,dei,one_mul,one_mul] at h

lemma sq_pos_int (w : List (Fin 4)) (i : Fin 4) :
    1 ≤ rtransportSeq w C (fun _ => (1:ℝ)) i := by
  let s : St (Fin 4) := ⟨C,fun _ => 1⟩
  have hs : Good (fun _ => True) s := by
    refine ⟨(good_sq 1 1).sk, fun i j _ _ => (good_sq 1 1).ev i j, fun i h => (h trivial).elim,?_⟩
    intro i _; fin_cases i <;> norm_num [s,C,mulVec,dotProduct,Fin.sum_univ_succ]
  have hi : ∀ k, Inc s k := by intro k; fin_cases k <;> norm_num [Inc,s,budget,C,pos,Fin.sum_univ_succ]
  obtain ⟨u,hu,he⟩ := normalize hs (fun _ => by change (0:ℤ) ≤ 1; decide) (fun k _ => hi k) w (fun _ _ => trivial)
  have h := hu.v_le_run i
  rw [he] at h
  have ht := congrFun (rt_int w C (fun _ => 1)) i
  simp only [Int.cast_one] at ht
  rw [ht]; exact_mod_cast (show (1:ℤ) ≤ (s.run w).v i from h)

lemma sq_pos (w : List (Fin 4)) (i : Fin 4) : 0 < rtransportSeq w C (sq α 1) i := by
  have h0 : eig (1-β) (α-1) = (2*r) • (fun _ => (1:ℝ)) := by
    rw [eig_pair]; funext j; fin_cases j <;> simp [sq,α,β] <;> ring
  have hlower (n : ℕ) : 2*r ≤ rtransportSeq w C (eig (δ^n*(1-β)) (ε^n*(α-1))) i := by
    have he : ∃ u, walk ⟨C,eig (1-β) (α-1)⟩ u = ⟨C,eig (δ^n*(1-β)) (ε^n*(α-1))⟩ := by
      induction n with
      | zero => exact ⟨[], by simp⟩
      | succ n ih =>
        obtain ⟨u,hu⟩ := ih
        exact ⟨u++T.reverse, by rw [app,hu,inv_eig,pow_succ',pow_succ',mul_assoc,mul_assoc]⟩
    obtain ⟨u,hu⟩ := he
    change 2*r ≤ (walk (⟨C,eig _ _⟩ : RS _) w).v i
    rw [← hu, ← app, h0]
    have hy := lin (u++w) C (fun _ => 1) (fun _ => 1) (2*r) 0
    simp only [zero_smul,add_zero] at hy
    exact (show 2*r ≤ rtransportSeq (u++w) C ((2*r) • (fun _ : Fin 4 => (1:ℝ))) i by
      rw [hy, Pi.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_right (by linarith [rlo]) (sq_pos_int _ _))
  by_contra! hn
  let D := (α-1)*rtransportSeq w C (sq β 1) i
  have hl : Filter.Tendsto (fun n : ℕ => ε^n*D) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one epos.le (show ε < 1 by nlinarith [dei,dgt,epos])).mul_const D
  obtain ⟨n,hn'⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ)<2*r by linarith [rlo]))).exists
  have hbad := hlower n
  rw [eig,lin,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at hbad
  have e : 0 ≤ δ^n*(1-β) := mul_nonneg (pow_nonneg (by linarith [dgt]) _) (by unfold β; linarith [rlo])
  change ε^n * ((α-1)*rtransportSeq w C (sq β 1) i) < 2*r at hn'
  linarith [mul_nonpos_of_nonneg_of_nonpos e hn]

end
end Persistent
#print axioms Persistent.sq_pos
