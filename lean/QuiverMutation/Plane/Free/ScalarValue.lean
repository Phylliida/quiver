import QuiverMutation.Plane.Free.ScalarLoop
/-! Reprice only; the branch results, order of sweeps and returned
certificate are identical, including at a failed trial. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed DyadicDescent
variable {n : ℕ} {φ : Fin n → ℝ} {δ : ℝ} {b ref : Basis n} {U : Mat n} {e : Device n}

def flat (e : Device n) : Device n :=
  ⟨fun v => ⟨(e.q v).val,1⟩,fun v => ⟨(e.mark v).val,9⟩,e.linear⟩
lemma unit (e : Device n) : UnitRate (flat e) := ⟨fun _ => rfl,fun _ => rfl⟩
lemma model (md : Model e φ δ) : Model (flat e) φ δ :=
  ⟨md.ex,md.pos,md.small,md.gap⟩
lemma init_val (e : Device n) : (initial (flat e)).val = (initial e).val := by
  simp only [initial,val_bind,start_val,batch_val,val_pure];rfl

lemma jump_eq (e : Device n) (x y : Vec n) : ((flat e).jump x y).val = (e.jump x y).val := by
  obtain ⟨φ,h⟩ := e.linear
  have eq : ExactHeight (flat e).sg φ := h
  simp only [Device.jump]
  split
  · rename_i ok
    have pos := sign_eq_one_iff.mp ((h _).symm.trans ok.1)
    have le := (h.sub _ _).mp ok.2.1
    rw [dif_pos (show (e.q y).val = 1 ∧ (e.q (x-y)).val ≠ -1 ∧ (e.mark y).val.gap = true from ok)]
    dsimp only
    rw [divide_value eq pos le,divide_value h pos le]
  · rename_i bad
    rw [dif_neg (show ¬((e.q y).val = 1 ∧ (e.q (x-y)).val ≠ -1 ∧ (e.mark y).val.gap = true) from bad)]

lemma cross_eq (e : Device n) (ref b : Basis n) (i j : Fin n) :
    ((flat e).cross U ref b i j).val = (e.cross U ref b i j).val := by
  have a (x y : Vec n) (c) : ((flat e).action x y c).val = (e.action x y c).val := by
    have h (v) : ((flat e).q v).val = (e.q v).val := rfl
    simp only [Device.action,val_bind,h];split_ifs <;> first | rfl | exact jump_eq ..
  have p (c) : ((flat e).propose b i j c).val = (e.propose b i j c).val := by
    have h : (smallC (flat e).q b c i j).val = (smallC e.q b c i j).val := rfl
    simp only [Device.propose];split_ifs <;> try rfl
    rw [val_bind,val_bind,h];split <;> simp only [val_bind,a]
  have acc (c : Basis n) (x y : Fin n) (m t) :
      ((flat e).accept ref b c x y m t).val = (e.accept ref b c x y m t).val := by
    simp only [Device.accept,val_bind,tests_val,Device.guard,val_pure];rfl
  rw [Device.cross,Device.cross,val_bind,val_bind,p]
  split
  · rfl
  · split <;> first | rfl | exact acc ..

lemma go_eq (e : Device n) (d d' : ℕ) (s : Stage n) :
    ((flat e).go d U s).val = (e.go d' U s).val := by
  have w (t dir j b) : ((flat e).walk d U s.ref t dir j b).val = (e.walk d' U s.ref t dir j b).val := by
    induction j generalizing b with
    | zero => rfl
    | succ j ih =>
      rw [Device.walk,Device.walk,val_bind,val_bind];split
      · rfl
      rw [val_bind,val_bind,cross_eq];split <;> first | rfl | exact ih _
  have sw (x y) : ((flat e).sweep d U s.ref s.cur x y).val = (e.sweep d' U s.ref s.cur x y).val := by
    have h (c) : (smallC (flat e).q s.cur c x y).val = (smallC e.q s.cur c x y).val := rfl
    rw [Device.sweep,Device.sweep,val_bind,val_bind,h];split <;> first | rfl | exact w ..
  have h : (pickC U (flat e).q s.ref s.cur).val = (pickC U e.q s.ref s.cur).val := by rw [pick_val,pick_val];rfl
  rw [Device.go,Device.go,val_bind,val_bind,val_bind,val_bind,h];split
  · rfl
  rw [val_bind,val_bind,sw]

lemma loop_eq {go go' : Iter n} (eq : ∀ s, (go s).val = (go' s).val) (s : Stage n)
    (a : Acc (Follows go) s) (b : Acc (Follows go') s) : (loop go s a).val = (loop go' s b).val := by
  induction a with
  | intro s h ih =>
    conv_lhs => rw [loop]
    conv_rhs => rw [loop];dsimp only
    split <;> split <;> try first | rfl | (exfalso;have := eq s;grind)
    rename_i t ht t' ht'
    have he : t = t' := by have := eq s;grind
    subst t';exact ih t ht _

theorem same (e : Device n) (d d' : ℕ) (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ)
    (ok' : ∃ φ δ, Model (flat e) φ δ) :
    (Free.reduceC (flat e) d U ht ok').val = (Free.reduceC e d' U ht ok).val := by
  rw [Free.reduceC,Free.reduceC];dsimp only
  split <;> split
  · dsimp only;apply congrArg (Option.map _)
    have a : ∀ s, ((flat e).go d U s).val = (e.go d' U s).val := go_eq e d d'
    have h : (initial (flat e)).val.1 = (initial e).val.1 := by rw [init_val]
    generalize_proofs p q
    revert p;rw [h];intro p;exact loop_eq a _ p q
  · exfalso;have := init_val e;grind
  · exfalso;have := init_val e;grind
  · rfl
end QuiverMutation.Plane.Free.Scalar
