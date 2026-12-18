import QuiverMutation.Plane.Free.Reduce

/-! # Positive reductions: reducing completeness to geometric assertions

`Admissible` is a proposition, not an axiom. It isolates the two tests on
vectors and the three-line obstruction. We reuse lemmas on the existence of
valid moves; their width bound is a proof hypothesis on YES instances only.
The executable solver does not call any bounded implementation. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n J : ℕ} {b ref : Basis n} {x y i j : Fin n} {m : Act}
    {U : Mat n} {φ : Fin n → ℝ} {δ : ℝ} {e : Device n}

structure Admissible (U : Mat n) (e : Device n) (φ : Fin n → ℝ) : Prop where
  cols : ∀ {b}, Reach U φ e.sg b → ∀ i, (e.verdict (b.X i)).column
  gaps : ∀ {b}, Reach U φ e.sg b → ∀ x y, x ≠ y → b.contact U x y = 2 → (e.verdict (b.X y - b.X x)).gap
  lines : ∀ {b}, Reach U φ e.sg b → ∀ x y, x ≠ y →
    (e.verdict (b.X x)).central → (e.verdict (b.X y)).central →
    ∀ {b'}, Reach U φ e.sg b' → ∀ z (a d : ℤ), a ≠ 0 → d ≠ 0 →
      b'.X z = a • b.X x + d • b.X y → ¬(e.verdict (b'.X z)).central

lemma divide_value {v d : Vec n} (ex : ExactHeight e.sg φ) (hd : 0 < ev φ d) (ha : ev φ d ≤ ev φ v)
    (stop : Ends (test e.q v d)) : (divideC e.q v d stop).val = ⌊ev φ v / ev φ d⌋.toNat := by
  let S := Finset.Icc (1:ℤ) (2^⌊ev φ v / ev φ d⌋.toNat.size)
  let C := S.sup fun k => (e.q (v-k • d)).cost
  exact (divideC_spec ex hd ha stop (C:=C) (fun k hk hl => Finset.le_sup
    (f:=fun k => (e.q (v-k • d)).cost) (Finset.mem_Icc.mpr ⟨hk,hl⟩))).1

lemma jump_value {v d : Vec n} {k : ℕ} (ex : ExactHeight e.sg φ) (hd : 0 < ev φ d)
    (ha : ev φ d ≤ ev φ v) (gap : (e.verdict d).gap) (old : divide e.sg v d J = some k) :
    (e.jump v d).val = some (.jump k) := by
  have hp : (e.q d).val = 1 := (ex d).trans (sign_eq_one_iff.mpr hd)
  have ne : (e.q (v-d)).val ≠ -1 := (ex.sub _ _).mpr ha
  rw [Device.jump];dsimp only
  rw [dif_pos (show (e.q d).val = 1 ∧ (e.q (v-d)).val ≠ -1 ∧ (e.mark d).val.gap from ⟨hp,ne,gap⟩)]
  dsimp only;rw [divide_value ex hd ha,←(divide_sound ex hd old).2.2,Int.toNat_natCast]

lemma propose_eq (law : Laws U φ e.sg J) (ad : Admissible U e φ) (r : Reach U φ e.sg b)
    (ne : x ≠ y) (hc : 0 < b.contact U i j) (sh : shorter e.sg b (b.contact U i j) i j = some (x,y))
    (ce : b.contact U x y = b.contact U i j) (ch : Change U φ e.sg J b x y m) :
    (e.propose b i j (b.contact U i j)).val = some ⟨x,y,m⟩ := by
  have dis := ch.2.2.2
  simp only [Device.propose,if_neg (not_lt.mpr hc.le),if_neg hc.ne',val_bind,small_val,
    show shorter (raw e.q) b (b.contact U i j) i j = some (x,y) from sh,Device.action,val_pure]
  rw [←ce]
  rcases dis with ⟨h,rfl⟩|⟨h,⟨eq,k,div,rfl⟩|⟨eq,rfl⟩⟩
  · rw [if_neg h];rfl
  · rw [if_pos h,if_pos eq]
    obtain ⟨_,le,tie⟩ := short_ok law.ex sh
    have lt := lt_of_le_of_ne le (by intro zz;have := (tie zz).1;omega)
    rw [eq,law.ex _,sign_eq_neg_one_iff,ev_sub',ev_smul,Int.cast_ofNat,sub_neg] at h
    have hd : 0 < ev φ (b.X y-b.X x) := by rw [ev_sub',sub_pos];exact lt
    have ha : ev φ (b.X y-b.X x) ≤ ev φ (b.X x) := by rw [ev_sub'];linarith
    rw [jump_value law.ex hd ha (ad.gaps r x y ne eq) div];rfl
  · rw [if_pos h,if_neg eq];rfl

lemma ban_ok (ad : Admissible U e φ) (r : Reach U φ e.sg b) (ne : x ≠ y)
    (pos : 0 < b.contact U x y) (leg : m.Legal (b.contact U x y))
    (rnew : Reach U φ e.sg (b.perform U x y m))
    (a : (e.verdict (b.X x)).central) (d : (e.verdict (b.X y)).central) :
    ¬((e.verdict ((b.perform U x y m).X y)).central ∨
      (Device.division m ∧ (e.verdict ((b.perform U x y m).X x)).central)) := by
  have ban := ad.lines r x y ne a d rnew
  cases m with
  | sub =>
    simp only [Device.division,Bool.false_eq_true,false_and,or_false]
    exact ban y (-(b.contact U x y)) 1 (neg_ne_zero.mpr pos.ne') one_ne_zero
      (by simp only [Basis.perform,crossT_y,Act.coeffs])
  | flip =>
    simp only [Device.division,Bool.false_eq_true,false_and,or_false]
    exact ban y (b.contact U x y) (-1) pos.ne' (by decide) (by simp only [Basis.perform,crossT_y,Act.coeffs])
  | jump k =>
    obtain ⟨_,hk⟩ := leg
    simp only [Device.division,true_and]
    exact not_or.mpr ⟨ban y (-k-2) (k+1) (by omega) (by omega) (by simp only [Basis.perform,crossT_y,Act.coeffs]),
      ban x (k+1) (-k) (by omega) (by omega) (by simp only [Basis.perform,crossT_x ne,Act.coeffs])⟩

lemma guard_true (law : Laws U φ e.sg J) (ad : Admissible U e φ) (r : Reach U φ e.sg b)
    (ne : x ≠ y) (leg : m.Legal (b.contact U x y))
    (r' : Reach U φ e.sg (b.perform U x y m))
    (fall : m = .sub ∨ 2 * heights φ (b.perform U x y m) y < heights φ b y) :
    (e.guard b (b.perform U x y m) x y m (b.contact U x y)).val = true := by
  have h : Device.ordinary m = true ∨
      e.sg (b.X y - (2:ℤ) • (b.perform U x y m).X y) ≠ -1 := by
    rcases fall with rfl|d
    · exact Or.inl rfl
    · right;rw [law.ex.sub,ev_smul,Int.cast_ofNat];exact d.le
  simp only [Device.guard,val_bind,val_pure,Device.pass,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨ad.cols r' x,ad.cols r' y⟩,h⟩,?_⟩
  rw [Bool.not_eq_true',←Bool.not_eq_true]
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  rintro ⟨⟨⟨hc,hx⟩,hy⟩,bad⟩
  exact ban_ok ad r ne hc leg r' hx hy bad

end QuiverMutation.Plane.Free
