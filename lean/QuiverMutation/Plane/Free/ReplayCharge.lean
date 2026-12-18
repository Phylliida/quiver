import QuiverMutation.Plane.Free.RationalPair
/-! Three simultaneous runs: a discrepancy checker, its ordinary scalar rate,
and the actual rational computation. A zero alarm suffices; off the execution
path no assumption about rational vs algebraic signs is necessary. -/
namespace QuiverMutation.Plane.Free.Fast
open Costed Accel Bit Sample Scalar
variable {α β γ δ : Type} {n : ℕ}

structure Sim (f : α → β) (a b : Costed α) (c : Costed β) : Prop where
  run : a.cost = 0 → b.val = a.val ∧ c.val = f a.val ∧ c.cost = b.cost

variable {a b : Costed α} {c : Costed β} {f : α → β} {g : γ → δ}
lemma Sim.bind {u v : α → Costed γ} {w : β → Costed δ}
    (h : Sim f a b c) (t : ∀ x, Sim g (u x) (v x) (w (f x))) :
    Sim g (a >>= u) (b >>= v) (c >>= w) := by
  constructor;intro zero
  simp only [cost_bind,Nat.add_eq_zero_iff] at zero
  obtain ⟨e,r,s⟩ := h.run zero.1
  obtain ⟨ee,rr,ss⟩ := (t a.val).run zero.2
  simp only [val_bind,cost_bind,e,r,s,ee,rr,ss,and_self]
lemma ret (f : α → β) (x : α) : Sim f (pure x) (pure x) (pure (f x)) := ⟨fun _ => ⟨rfl,rfl,rfl⟩⟩
lemma fee (n : ℕ) : Sim id (tick 0) (tick n) (tick n) := ⟨fun _ => ⟨rfl,rfl,rfl⟩⟩
lemma all {a b c : Fin n → Costed α} (h : ∀ i, Sim id (a i) (b i) (c i)) :
    Sim id (batch a) (batch b) (batch c) := by
  constructor;intro z
  simp only [batch,List.map_ofFn,List.sum_ofFn] at z
  have q (i : Fin n) := (h i).run ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp z i (Finset.mem_univ _))
  refine ⟨?_,?_,?_⟩
  · rw [batch_val,batch_val];exact funext fun i => (q i).1
  · rw [batch_val,batch_val];exact funext fun i => (q i).2.1
  · simp only [batch,List.map_ofFn,List.sum_ofFn];exact Finset.sum_congr rfl fun i _ => (q i).2.2

variable {P Q R : Probe}
lemma bis (h : ∀ i, Sim id (P i) (Q i) (R i)) (lo hi : ℤ) (k : ℕ) :
    Sim id (floorSearchC P lo hi k) (floorSearchC Q lo hi k) (floorSearchC R lo hi k) := by
  induction k generalizing lo hi with
  | zero => exact ret id lo
  | succ k ih =>
    rw [floorSearchC,floorSearchC,floorSearchC];split
    · exact ret id lo
    apply Sim.bind (h _);intro b;cases b <;> exact ih ..

lemma dup (h : ∀ i, Sim id (P i) (Q i) (R i)) (p : Ends P) (q : Ends Q) (r : Ends R)
    (k : ℕ) (a : k ≤ Nat.find p) (b : k ≤ Nat.find q) (c : k ≤ Nat.find r) :
    Sim id (double P p k a) (double Q q k b) (double R r k c) := by
  rw [double,double,double];constructor;intro z
  dsimp only at z ⊢
  have first : (P (2^k)).cost = 0 := by split at z <;> exact (Nat.add_eq_zero_iff.mp z).1
  obtain ⟨e,u,t⟩ := (h _).run first
  simp only [id_eq] at u
  by_cases hit : (P (2^k)).val = true
  · rw [dif_pos hit] at z
    rw [dif_pos hit,dif_pos (e.trans hit),dif_pos (u.trans hit)]
    have step {A : Probe} (s : Ends A) (le : k ≤ Nat.find s) (hit : (A (2^k)).val = true) :
        k+1 ≤ Nat.find s := by
      refine lt_of_le_of_ne le ?_;rintro rfl;rw [Nat.find_spec s] at hit;contradiction
    obtain ⟨eb,er,ec⟩ := (dup h p q r (k+1) (step p a hit) (step q b (e.trans hit))
      (step r c (u.trans hit))).run (Nat.add_eq_zero_iff.mp z).2
    exact ⟨eb,er,congrArg₂ Nat.add t ec⟩
  · rw [dif_neg hit] at z
    rw [dif_neg hit,dif_neg (by rw [e];exact hit),dif_neg (by rw [u];exact hit)]
    obtain ⟨eb,er,ec⟩ := (bis h 1 (2^k) k).run (Nat.add_eq_zero_iff.mp z).2
    exact ⟨eb,er,congrArg₂ Nat.add t ec⟩
termination_by Nat.find p - k
decreasing_by have := step p a hit;omega

variable {U : Mat n} {j : Fin n} {m : Meter} (z : Start U j m) (p : Sample.Point)
lemma observe (v : Vec n) : Sim id ((audit z p).q v) ((flat (audit z p)).q v) (read p (atQ z.d p v)) :=
  ⟨fun h => ⟨rfl,read_ok z _ h,rfl⟩⟩
lemma inspect (v : Vec n) : Sim id ((audit z p).mark v) ((flat (audit z p)).mark v) (mark (env z.d p) (atQ z.d p v)) :=
  ⟨fun h => ⟨rfl,mark_ok z _ h,rfl⟩⟩

def probe (p : Sample.Point) (x d : Pair) (k : ℤ) : Costed Bool := do
  let v ← read p (x-k • d)
  pure (decide (v ≠ -1))
lemma finite (x d : Pair) (h : (read p d).val = 1) : Ends (probe p x d) := by
  change (if |ht d| < p.cut then (0:SignType) else if 0 < ht d then 1 else -1) = 1 at h
  have pos : 0 < ht d := by split_ifs at h;assumption
  obtain ⟨k,large⟩ := pow_unbounded_of_one_lt ((ht x+|p.cut|)/ht d) (by norm_num : (1:ℚ)<2)
  rw [div_lt_iff₀ pos] at large
  refine ⟨k,?_⟩
  have l : ht (x-(2:ℤ)^k • d) = ht x - 2^k * ht d := by simp [ht,zsmul_eq_mul];ring
  have lt : ht (x-(2:ℤ)^k • d) < 0 := by linarith [abs_nonneg p.cut]
  have ge : ¬ |ht (x-(2:ℤ)^k • d)| < p.cut := by rw [abs_of_neg lt];linarith [le_abs_self p.cut]
  simp only [probe,val_bind,read,Sample.Point.read,if_neg ge,if_neg (not_lt.mpr lt.le),ne_eq,not_true_eq_false,decide_false,val_pure]

def divide (p : Sample.Point) (x d : Pair) (h : (read p d).val = 1) : Costed ℕ :=
  let y := search (probe p x d) (finite p x d h)
  ⟨y.val.toNat,y.cost⟩
lemma div_sim (x d : Vec n) (a b h) :
    Sim id (divideC (audit z p).q x d a) (divideC (flat (audit z p)).q x d b)
      (divide p (atQ z.d p x) (atQ z.d p d) h) := by
  have step (i) : Sim id (test (audit z p).q x d i) (test (flat (audit z p)).q x d i)
      (probe p (atQ z.d p x) (atQ z.d p d) i) := by
    have e := observe z p (x-i • d);rw [at_sub,at_mul] at e
    exact e.bind fun v => ret id (decide (v ≠ -1))
  have run := dup step a b (finite _ _ _ h) 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  constructor;intro l
  obtain ⟨e,u,v⟩ := run.run l
  exact ⟨congrArg Int.toNat e,congrArg Int.toNat u,v⟩
end QuiverMutation.Plane.Free.Fast
