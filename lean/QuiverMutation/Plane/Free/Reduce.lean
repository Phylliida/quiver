import QuiverMutation.Plane.Free.March

/-! # Uncapped projected reduction

The positive threshold, real row and dyadic level are witnesses in Prop.
None is supplied numerically. Accepting outputs give a root certificate;
this direction works for every device with the stated probe semantics. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n D k : ℕ} {U : Mat n} {φ : Fin n → ℝ} {δ : ℝ} {e : Device n}
  {s t : Stage n} {b : Basis n}

structure Valid (U : Mat n) (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (s : Stage n) : Prop where
  cur : Kept U e φ s.cur
  ref : Kept U e φ s.ref
  active : Active φ s.ref s.cur
  small : ∀ i, heights φ s.ref i ≤ 2^k * δ

lemma transition (md : Model e φ δ) (ht : IsUnitri U) (D k : ℕ) :
    Descent (e.go D U) (Valid U e φ δ k) (weight U φ δ k) := by
  constructor
  intro s t hs h
  simp only [Follows, Device.go,val_bind,pick_val] at h
  rcases select_spec md.ex s.ref s.cur U with ⟨stop,_⟩|⟨x,y,sel,pick⟩
  · rw [stop] at h;cases h
  rw [sel] at h
  simp only [val_bind] at h
  cases sw : (e.sweep D U s.ref s.cur x y).val with
  | none => rw [sw] at h;cases h
  | some pair =>
    obtain ⟨reset,c⟩ := pair
    obtain ⟨kept,le,pay,cont⟩ := completed md hs.cur hs.active pick sw
    rw [sw] at h
    cases reset
    · cases h
      exact ⟨⟨kept,hs.ref,(cont rfl).1,hs.small⟩,
        weight_progress pick (cont rfl).2 ((hs.cur.reach.inv ht).diag x)⟩
    · cases h
      exact ⟨⟨kept,kept,⟨fun i => le_rfl,fun i p => by simp only [if_true] at p ⊢;linarith⟩,fun i => (le i).trans (hs.small i)⟩,
        weight_reset U md.pos hs.small le (pay rfl)⟩

lemma finished (md : Model e φ δ) (fin : (e.go D U s).val = .finish) : Obtuse U s.cur := by
  simp only [Device.go,val_bind,pick_val] at fin
  rcases select_spec md.ex s.ref s.cur U with ⟨_,ob⟩|⟨x,y,sel,_⟩
  · exact ob
  rw [sel] at fin
  simp only [val_bind] at fin
  split at fin <;> cases fin

lemma high_exists (φ : Fin n → ℝ) (b : Basis n) (hd : 0 < δ) :
    ∃ k : ℕ, ∀ i, heights φ b i ≤ 2^k*δ := by
  obtain ⟨M,hM⟩ := (Set.finite_range (heights φ b)).bddAbove
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (M/δ) (by norm_num : (1:ℝ) < 2)
  exact ⟨k,fun i => (hM (Set.mem_range_self i)).trans ((div_lt_iff₀ hd).mp hk).le⟩

def initial (e : Device n) : Costed (Basis n × Bool) := do
  let b ← startC e.q
  let v ← batch fun i => e.mark (b.X i)
  pure (b, (List.finRange n).all fun i => (v i).column)

@[simp] lemma initial_basis (e : Device n) : (initial e).val.1 = start e.sg := by
  simp only [initial,val_bind,start_val,val_pure]

lemma initial_ok (e : Device n) : (initial e).val.2 = true ↔
    ∀ i, (e.verdict ((start e.sg).X i)).column = true := by
  simp only [initial,val_bind,start_val,batch_val,val_pure,List.all_eq_true,List.mem_finRange,true_implies]

def first (e : Device n) : Stage n := ⟨(initial e).val.1,(initial e).val.1⟩

lemma initial_valid (h : (initial e).val.2 = true) (hi : ∀ i, heights φ (start e.sg) i ≤ 2^k*δ) :
    Valid U e φ δ k (first e) := by
  have hk : Kept U e φ (start e.sg) := ⟨.init,(initial_ok e).mp h⟩
  simp only [first,initial_basis]
  exact ⟨hk,hk,⟨fun i => le_rfl,fun i p => by linarith⟩,hi⟩

/-- No positive-input assumption. In particular the level count is not supplied. -/
theorem terminates (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ) (D : ℕ) (h : (initial e).val.2) :
    Acc (Follows (e.go D U)) (first e) := by
  obtain ⟨φ,δ,md⟩ := ok
  obtain ⟨k,hk⟩ := high_exists φ (start e.sg) md.pos
  exact (transition md ht D k).terminates (initial_valid h hk)

def reduceC (e : Device n) (D : ℕ) (U : Mat n) (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ) :
    Costed (Option (Mat n)) :=
  let init := initial e
  if h : init.val.2 = true then
    let out := loop (e.go D U) ⟨init.val.1,init.val.1⟩ (terminates ht ok D h)
    ⟨out.val.map (fun b => gramM U b.slots), D + init.cost + out.cost + D⟩
  else ⟨none,D + init.cost⟩

theorem reduce_sound (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ) {V : Mat n}
    (acc : (reduceC e D U ht ok).val = some V) : Cert U V := by
  rw [reduceC] at acc
  dsimp only at acc
  split at acc
  · rename_i h
    obtain ⟨φ,δ,md⟩ := ok
    obtain ⟨k,hi⟩ := high_exists φ (start e.sg) md.pos
    obtain ⟨out,run,rfl⟩ := Option.map_eq_some_iff.mp acc
    obtain ⟨s,v,f,rfl⟩ := (transition md ht D k).sound (initial_valid h hi) _ run
    exact (v.cur.reach.inv ht).finish (finished md f)
  · cases acc

theorem reduce_cost (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ)
    (md : Model e φ δ) (hi : ∀ i, heights φ (start e.sg) i ≤ 2^k*δ)
    {C : ℕ} (step : ∀ s, Valid U e φ δ k s → (e.go D U s).cost ≤ C) :
    (reduceC e D U ht ok).cost ≤ D + (initial e).cost + spanCount n k * C + D := by
  rw [reduceC];dsimp only;split
  · rename_i h
    have p := (transition md ht D k).cost step (initial_valid h hi) (terminates ht ok D h)
    have le := p.trans (Nat.mul_le_mul_right C (weight_lt U φ δ k (first e)))
    exact Nat.add_le_add_right (Nat.add_le_add_left le _) _
  · dsimp only;omega

end QuiverMutation.Plane.Free
