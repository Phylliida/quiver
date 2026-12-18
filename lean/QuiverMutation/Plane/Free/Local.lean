import QuiverMutation.Plane.Free.Engine

/-! ## Successful exchanges on arbitrary data

The proofs here do not use a hidden frame. `Model` only records the
meaning of the three tests; in particular there is no lower bound on
nonzero heights. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent Projected
variable {n : ℕ} {b b' ref : Basis n} {x y i j : Fin n} {c : ℤ} {m : Act}
  {U : Mat n} {φ : Fin n → ℝ} {δ : ℝ} {e : Device n} {reset : Bool}

structure Model (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) : Prop where
  ex : ExactHeight e.sg φ
  pos : 0 < δ
  small : ∀ v, (e.verdict v).column → 0 ≤ ev φ v → ev φ v < δ → (e.verdict v).central
  gap : ∀ v, (e.verdict v).gap → 0 < ev φ v → δ ≤ ev φ v

lemma projection_model {r q : ℝ} (hr : 1 < r) (hq : 0 < q) (d : Forms n)
    (ex : ExactHeight e.sg (d.row r)) (checks : ∀ v, Correct (e.verdict v) n r q (d.pt r v)) :
    Model e (d.row r) (scale r (mu n r q)) := by
  have hm := mu_pos hr hq n
  refine ⟨ex,scale_pos hr hm,?_,?_⟩
  · intro v good nn lt
    rw [← d.pt_h] at nn lt
    exact (checks v).central.mpr (central_of_small hr hm ((checks v).column.mp good).1 nn lt)
  · intro v good pos
    rw [← d.pt_h] at pos ⊢
    exact (Charge.division (d.pt r v) ((checks v).gap.mp good) pos le_rfl).lower hr hm

structure Kept (U : Mat n) (e : Device n) (φ : Fin n → ℝ) (b : Basis n) : Prop where
  reach : Reach U φ e.sg b
  ok : ∀ i, (e.verdict (b.X i)).column

lemma dec_of_good (ex : ExactHeight e.sg φ) (g : good e.sg b b') : Decreases φ b b' := by
  have h := good_spec ex g
  refine ⟨fun i => (h i).1,fun i => (h i).2,?_⟩
  intro i hi
  have a := (List.all_eq_true.mp g) i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at a
  exact a.2.2 (by rw [ex _,show ev φ (b.X i) = 0 from hi,sign_zero])

lemma short_ok (ex : ExactHeight e.sg φ) (sh : shorter e.sg b c i j = some (x,y)) :
    ((x = i ∧ y = j) ∨ (x = j ∧ y = i)) ∧ heights φ b x ≤ heights φ b y ∧
    (heights φ b x = heights φ b y → c = 1 ∧ 0 < heights φ b y) := by
  simp only [shorter,ex _,ev_sub',sign_eq_neg_one_iff,sign_eq_one_iff,sub_neg,
    show ∀ a : ℝ, SignType.sign a = 0 ↔ a = 0 from fun _ => not_iff_not.mp sign_ne_zero,sub_eq_zero] at sh
  unfold heights
  split_ifs at sh
  · rename_i h d
    rcases le_total i j with le|le
    · rw [min_eq_left le,max_eq_right le] at sh;cases sh
      exact ⟨Or.inl ⟨rfl,rfl⟩,h.le,fun _ => ⟨d.1,h ▸ d.2⟩⟩
    · rw [min_eq_right le,max_eq_left le] at sh;cases sh
      exact ⟨Or.inr ⟨rfl,rfl⟩,h.ge,fun _ => d⟩
  · rename_i h;cases sh;exact ⟨Or.inl ⟨rfl,rfl⟩,h.le,fun e => absurd e h.ne⟩
  · rename_i d h;cases sh;exact ⟨Or.inr ⟨rfl,rfl⟩,not_lt.mp h,fun e => absurd e.symm d⟩

/-- A jump can be proposed only if its denominator cleared the lower bound. -/
lemma action_gap {v w : Vec n} (md : Model e φ δ) (a : (e.action v w c).val = some m)
    (hm : Device.division m = true) : δ ≤ ev φ (w-v) ∧ ev φ (w-v) ≤ ev φ v := by
  rw [Device.action,val_bind] at a
  split at a
  · split at a
    · rw [Device.jump] at a;dsimp only at a;split at a
      · rename_i z
        exact ⟨md.gap _ z.2.2 (sign_eq_one_iff.mp ((md.ex _).symm.trans z.1)),(md.ex.sub _ _).mp z.2.1⟩
      · cases a
    · change some Act.flip = some m at a;cases a;cases hm
  · change some Act.sub = some m at a;cases a;cases hm

structure Proposal (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (b : Basis n) (i j x y : Fin n)
    (c : ℤ) (m : Act) : Prop where
  dir : (x = i ∧ y = j) ∨ (x = j ∧ y = i)
  nn : 0 ≤ c
  zero : c = 0 → x = i ∧ y = j ∧ m = .sub
  tall : 0 < c → heights φ b x ≤ heights φ b y ∧ 0 < heights φ b y
  gap : Device.division m → δ ≤ heights φ b x

lemma proposal (md : Model e φ δ) (nn : ∀ l, 0 ≤ heights φ b l)
    (p : (e.propose b i j c).val = some ⟨x,y,m⟩) : Proposal e φ δ b i j x y c m := by
  rw [Device.propose] at p
  split at p
  · cases p
  rename_i hn
  split at p
  · rename_i h;change some (Move.mk i j .sub) = _ at p;cases p
    exact ⟨Or.inl ⟨rfl,rfl⟩,by omega,fun _ => ⟨rfl,rfl,rfl⟩,fun l => by omega,fun l => by cases l⟩
  rename_i h
  rw [val_bind,small_val] at p
  cases sh : shorter e.sg b c i j with
  | none => rw [show shorter (raw e.q) b c i j = none from sh] at p;cases p
  | some xy =>
    obtain ⟨x',y'⟩ := xy
    rw [show shorter (raw e.q) b c i j = some (x',y') from sh] at p
    simp only [val_bind,val_pure,Option.map_eq_some_iff] at p
    obtain ⟨a,ha,eq⟩ := p
    cases eq
    obtain ⟨dir,le,tie⟩ := short_ok md.ex sh
    refine ⟨dir,by omega,fun z => absurd z h,fun _ => ⟨le,?_⟩,fun k => ?_⟩
    · rcases le.eq_or_lt with t|t
      · exact (tie t).2
      · exact (nn _).trans_lt t
    · obtain ⟨l,u⟩ := action_gap md ha k;exact l.trans u

structure Accepted (e : Device n) (φ : Fin n → ℝ) (ref b b' : Basis n) (x y : Fin n) (c : ℤ)
    (m : Act) (reset : Bool) : Prop where
  dec : Decreases φ b b'
  lost : Plane.lost e.sg ref b' = reset
  xok : (e.verdict (b'.X x)).column
  yok : (e.verdict (b'.X y)).column
  half : m = .sub ∨ 2 * heights φ b' y ≤ heights φ b y
  rule : 0 < c → (e.verdict (b.X x)).central → (e.verdict (b.X y)).central →
    (e.verdict (b'.X y)).central → False

lemma accepted (ex : ExactHeight e.sg φ) {s : Basis n}
    (p : (e.accept ref b s x y m c).val = some (reset,b')) :
    b' = s ∧ Accepted e φ ref b s x y c m reset := by
  simp only [Device.accept,val_bind,val_pure,tests_val,Device.guard] at p
  split at p
  · rename_i ok
    split at p
    · rename_i g
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at p
      obtain ⟨rfl,rfl⟩ := p
      simp only [Device.pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨⟨xx,yy⟩,hh⟩,ban⟩ := ok
      refine ⟨rfl,dec_of_good ex g,rfl,xx,yy,?_,?_⟩
      · rcases hh with sub|half
        · left;cases m <;> simp_all [Device.ordinary]
        · right;have h := (ex.sub _ _).mp half
          rw [ev_smul,Int.cast_ofNat] at h;exact h
      · intro h x1 y1 y2
        simp [h,show (e.mark (b.X x)).val.central = true from x1,
          show (e.mark (b.X y)).val.central = true from y1,
          show (e.mark (s.X y)).val.central = true from y2] at ban
    · cases p
  · cases p

end QuiverMutation.Plane.Free
