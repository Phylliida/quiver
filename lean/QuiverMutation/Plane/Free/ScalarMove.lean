import QuiverMutation.Plane.Free.Debit
/-! Cached scalar model. A height sign is one probe, a projection
verdict is charged nine probes. This is not the bit meter. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed DyadicDescent
variable {n k : ℕ} {φ : Fin n → ℝ} {δ : ℝ} {b c ref : Basis n} {U : Mat n} {e : Device n}

structure UnitRate (e : Device n) : Prop where
  q : ∀ v, (e.q v).cost = 1
  m : ∀ v, (e.mark v).cost = 9

variable (u : UnitRate e) (md : Model e φ δ)
include u
lemma small (i j : Fin n) (x : ℤ) (b : Basis n) : (smallC e.q b x i j).cost = 2 := by
  simp only [smallC,cost_bind,u.q,cost_pure]

lemma accept_pay (ref b c : Basis n) (x y : Fin n) (m : Act) (a : ℤ) :
    (e.accept ref b c x y m a).cost ≤ 37+5*n := by
  have h (v : Fin n → Vec n) : (batch fun i => e.q (v i)).cost ≤ n :=
    by simpa only [Nat.mul_one] using (batch_le (f:=fun i => e.q (v i)) (fun _ => (u.q _).le))
  have a1 := h c.X
  have a2 := h (fun i => b.X i-c.X i)
  have a3 := h b.X
  have a4 := h ref.X
  have a5 := h (fun i => ref.X i-(2:ℤ) • c.X i)
  simp only [Device.accept,Device.guard,cost_bind,u.q,u.m,cost_pure,tests];omega

include md

def Rated (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (x y : Vec n) (p : Costed (Option Act)) (d : ℕ) : Prop :=
  p.cost ≤ d+2*(k+1) ∧ ∀ m, p.val = some m → p.cost ≤ d+2*bits m ∧ ValidBits φ δ x y m

lemma jump_pay {v w : Vec n} (h : ev φ v ≤ 2^k*δ) :
    Rated φ δ k v w (e.jump v (w-v)) 12 := by
  rw [Device.jump];dsimp only;split
  · rename_i ok
    have pos := sign_eq_one_iff.mp ((md.ex _).symm.trans ok.1)
    have low := md.gap _ ok.2.2 pos
    let m := ⌊ev φ v / ev φ (w-v)⌋.toNat
    have ratio : (1:ℝ) ≤ ev φ v / ev φ (w-v) := (one_le_div pos).mpr ((md.ex.sub _ _).mp ok.2.1)
    have lt : (m:ℝ) * ev φ (w-v) ≤ ev φ v := by
      rw [←le_div_iff₀ pos]
      have t : 0 ≤ ⌊ev φ v / ev φ (w-v)⌋ := Int.floor_nonneg.mpr (by linarith)
      unfold m;rw [←Int.cast_natCast,Int.toNat_of_nonneg t];exact Int.floor_le _
    have bound : m ≤ 2^k := by
      have le := (mul_le_mul_iff_left₀ md.pos).mp ((mul_le_mul_of_nonneg_left low (Nat.cast_nonneg m)).trans (lt.trans h))
      exact_mod_cast le
    have sb := SelC.size_le_of_le_two_pow bound
    obtain ⟨eq,le⟩ := divideC_spec (q:=e.q) md.ex pos ((md.ex.sub _ _).mp ok.2.1)
      (e.ends v (w-v) ok.1 ok.2.1) (C:=1) (fun _ _ _ => (u.q _).le)
    change _ ≤ (2*m.size+1)*1 at le
    simp only [Rated,u.q,u.m,eq]
    constructor
    · unfold m at le sb;omega
    intro act val;cases val
    refine ⟨by unfold m at le;simp only [bits];omega,?_⟩
    intro a ha;cases ha;exact ⟨low,lt⟩
  · simp [Rated,u.q,u.m];omega

lemma action_pay {v w : Vec n} (a : ℤ) (h : ev φ v ≤ 2^k*δ) :
    Rated φ δ k v w (e.action v w a) 13 := by
  obtain ⟨pay,succ⟩ := jump_pay (w:=w) u md h
  simp only [Device.action,Rated,cost_bind,val_bind,u.q]
  split_ifs
  · exact ⟨by omega,fun m eq => ⟨by have := (succ m eq).1;omega,(succ m eq).2⟩⟩
  all_goals simp [ValidBits,bits];try omega

lemma propose_pay (le : ∀ i, heights φ b i ≤ 2^k*δ) (i j : Fin n) (a : ℤ) :
    let p := e.propose b i j a
    p.cost ≤ 15+2*(k+1) ∧ ∀ x y m, p.val = some ⟨x,y,m⟩ →
      p.cost ≤ 15+2*bits m ∧ ValidBits φ δ (b.X x) (b.X y) m := by
  dsimp only;rw [Device.propose];split
  · simp
  split
  · simp [ValidBits,bits]
  rw [cost_bind,val_bind,small u]
  cases (smallC e.q b a i j).val with
  | none => simp;omega
  | some pair =>
    obtain ⟨x,y⟩ := pair
    obtain ⟨h,t⟩ := action_pay (w:=b.X y) u md a (le x)
    simp only [val_bind,cost_bind,cost_pure,add_zero,val_pure,Option.map_eq_some_iff]
    refine ⟨by omega,?_⟩
    rintro i j m ⟨p,hp,eq⟩;cases eq
    obtain ⟨a1,a2⟩ := t m hp
    exact ⟨by omega,a2⟩

noncomputable def balance (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (b : Basis n) :=
  2 * energy δ k (heights φ b) + 2*(k+1)
noncomputable def reserve (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) : Option (Bool × Basis n) → ℕ
  | none => 0
  | some (_,b) => balance φ δ k b

lemma cross_pay (le : ∀ i, heights φ b i ≤ 2^k*δ) (ref : Basis n) (i j : Fin n) :
    let p := e.cross U ref b i j
    p.cost + reserve φ δ k p.val ≤ (54+5*n) + balance φ δ k b := by
  obtain ⟨h,am⟩ := propose_pay u md le i j (b.contact U i j)
  dsimp only;rw [Device.cross,cost_bind,val_bind]
  cases z : (e.propose b i j (b.contact U i j)).val with
  | none => simp [reserve,balance];omega
  | some mv =>
    obtain ⟨x,y,m⟩ := mv
    obtain ⟨pay,v⟩ := am x y m z
    by_cases ok : adjacent b x y ∧ m.Legal (b.contact U x y)
    · simp only [step,if_pos ok,store_eq]
      have ac := accept_pay u ref b (b.perform U x y m) x y m (b.contact U i j)
      cases r : (e.accept ref b (b.perform U x y m) x y m (b.contact U i j)).val with
      | none => simp only [reserve,balance];omega
      | some out =>
        obtain ⟨flag,y'⟩ := out
        obtain ⟨rfl,acc⟩ := accepted md.ex r
        have debit := spend md.pos (adj_ne (adjacent_spec ok.1)) le v acc.dec
        simp only [reserve,balance];omega
    · simp only [step,if_neg ok,cost_pure,val_pure,reserve,balance];omega
end QuiverMutation.Plane.Free.Scalar
