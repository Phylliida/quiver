import QuiverMutation.Plane.Free.LedgerStep
namespace QuiverMutation.Plane.Free.Ledger
open Bit Costed
variable {n k t : ℕ} {δ : ℝ} {φ : Fin n → ℝ} {b ref d : Basis n}
    {e : Device n} {i j : Fin n} {U : Mat n} {reset : Bool}

def clock (n k : ℕ) := spanPoly n k * n + 1
def logTime (n k : ℕ) := 4*(n+1)+(k+1)+1
def logUnit (n k : ℕ) := logTime n k + (k+2)
def logWeight (n k : ℕ) := logUnit n k + k
def logBank (n k : ℕ) := logWeight n k * n * 5
def width (n k : ℕ) := logBank n k + logTime n k + logWeight n k
noncomputable def factor (n k : ℕ) (δ : ℝ) := 2^logUnit n k / δ

lemma time_le (n k : ℕ) : clock n k ≤ 2^logTime n k := by
  calc _ ≤ ((n+1)^4*(k+1))*2 := by
         refine le_iff_exists_add.mpr ⟨k*n^4+n^4+8*k*n^3+7*n^3+11*k*n^2+11*n^2+8*k*n+7*n+2*k+1 ,?_⟩
         unfold clock spanPoly;ring
       _ ≤ ((2^(n+1))^4*2^(k+1))*2 := by
         have a := Nat.lt_two_pow_self (n:=n+1);have b := Nat.lt_two_pow_self (n:=k+1)
         gcongr
       _ = _ := by rw [logTime,pow_succ _ (4*_+_),pow_add _ (4*_),Nat.mul_comm 4,pow_mul]

lemma unit_eq (h : 0 < δ) : factor n k δ * δ = 2^logUnit n k := div_mul_cancel₀ _ h.ne'
lemma scl (n k : ℕ) (h : 0 < δ) : Scale (factor n k δ) δ := by
  constructor
  · unfold factor;positivity
  rw [unit_eq h];exact le_self_pow₀ (by norm_num) (by unfold logUnit;omega)

lemma weight_le (h : 0 < δ) {x : ℝ} (hi : x ≤ 2^k*δ) :
    wt (factor n k δ) δ x ≤ 2^logWeight n k := by
  rw [wt];split
  · apply (mul_le_mul_of_nonneg_left hi (scl n k h).pos.le).trans
    rw [mul_left_comm,unit_eq h,logWeight,pow_add,mul_comm]
  exact one_le_pow₀ (by norm_num)

structure Account (φ : Fin n → ℝ) (δ : ℝ) (k t : ℕ) (b : Basis n) : Prop where
  hi : ∀ i, heights φ b i ≤ 2^k * δ
  pos : 1 ≤ t
  holds : ∃ M : ℝ, 0 ≤ M ∧ M * mass (factor n k δ) δ φ b ^ 5 ≤ 2^logBank n k ∧
    Entries (factor n k δ) δ φ b (M*t)

lemma init (lim : Limit e φ δ k) : Account φ δ k 1 (start e.sg) := by
  let a := factor n k δ
  have sc := scl n k lim.pos
  refine ⟨lim.start,le_rfl,1,zero_le_one,?_,?_⟩
  · have bound : mass a δ φ (start e.sg) ≤ (2^logWeight n k:ℝ)^n := by
      have q := Finset.prod_le_prod (s:=Finset.univ) (f:=fun i => wt a δ (heights φ (start e.sg) i))
        (g:=fun _ => (2:ℝ)^logWeight n k) (fun i _ => (sc.wp _).le) (fun i _ => weight_le lim.pos (lim.start i))
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using q
    rw [one_mul,logBank,pow_mul,pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans (mass_one sc φ _)) bound 5
  intro i j;rw [Nat.cast_one,mul_one,one_mul]
  apply le_trans _ (sc.one _)
  simp only [start,orient,Pi.smul_apply,smul_eq_mul,Int.cast_mul,abs_mul,simple,Pi.single_apply]
  split_ifs <;> norm_num

lemma Account.wide (h : Account φ δ k t b) (hd : 0 < δ) (time : t ≤ clock n k) : Wide (width n k) b := by
  obtain ⟨M,mp,pay,old⟩ := h.holds
  have mb := (le_mul_of_one_le_right mp (one_le_pow₀ (n:=5) (mass_one (scl n k hd) φ b))).trans pay
  have tb : (t:ℝ) ≤ 2^logTime n k := by exact_mod_cast time.trans (time_le n k)
  intro i j
  have raw : |(b.X i j:ℝ)| ≤ (2:ℝ)^width n k := by
    apply (old i j).trans
    rw [width,pow_add,pow_add]
    exact mul_le_mul (mul_le_mul mb tb (by positivity) (by positivity)) (weight_le hd (h.hi i))
      ((scl n k hd).wp _).le (by positivity)
  unfold near;exact_mod_cast raw

lemma Account.next (h : Account φ δ k t b) (lim : Limit e φ δ k) (kept : Kept U e φ b)
    (time : t ≤ clock n k) (ok : (e.cross U ref b i j).val = some (reset,d)) :
    Account φ δ k (t+1) d := by
  rw [Device.cross,val_bind] at ok
  cases pr : (e.propose b i j (b.contact U i j)).val with
  | none => rw [pr] at ok;cases ok
  | some mv =>
    obtain ⟨x,y,m⟩ := mv
    by_cases legal : adjacent b x y ∧ m.Legal (b.contact U x y)
    · simp only [pr,step,if_pos legal,store_eq] at ok
      obtain ⟨rfl,ac⟩ := accepted lim.ex ok
      obtain ⟨M,mp,pay,old⟩ := h.holds
      have s := scl n k lim.pos
      obtain ⟨f,u,eq,z⟩ := loss s ac.dec
      refine ⟨fun i => (ac.dec.le i).trans (h.hi i),by omega,M*f^5,
        mul_nonneg mp (pow_nonneg (zero_le_one.trans u) _),?_,?_⟩
      · rw [eq,mul_pow,←mul_assoc] at pay;exact pay
      have tiny : (t:ℝ) * 2^(k+2) ≤ factor n k δ * δ := by
        rw [unit_eq lim.pos,logUnit,pow_add _ (logTime _ _)]
        exact mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ 2^logTime n k by exact_mod_cast time.trans (time_le n k)) (by positivity)
      rw [Nat.cast_add,Nat.cast_one]
      exact step_entry lim s kept h.hi (adj_ne (adjacent_spec legal.1)) pr ac u z
        (by exact_mod_cast h.pos) mp tiny old
    · simp only [pr,step,if_neg legal,val_pure,reduceCtorEq] at ok
end QuiverMutation.Plane.Free.Ledger
