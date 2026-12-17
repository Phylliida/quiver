import QuiverMutation.Plane.Moves
/-! A contact-two run can be evaluated without appealing to an a priori bound
on the algebraic quotient. Take its hypothetical endpoint first, bound it,
then use a nonzero integer coordinate of the difference. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y : Fin n} {J : ℕ}

lemma quotient_bound {k : ℕ} (old : inBox J b = true) (new : inBox J (b.perform U x y (.jump k)) = true)
    (ne : x ≠ y) (dif : b.X x ≠ b.X y) : (k:ℤ) ≤ 2*(J:ℤ) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp dif
  simp only [inBox, decide_eq_true_eq] at old new
  have h := new x i
  rw [jump_x ne,Pi.sub_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,abs_le] at h
  have h' := abs_le.mp (old x i)
  rcases lt_or_gt_of_ne hi with l|l
  · have h1 : 1 ≤ b.X y i - b.X x i := by omega
    nlinarith
  · have h1 : b.X y i - b.X x i ≤ -1 := by omega
    nlinarith

lemma gap_drop {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : 3 ≤ c)
    (flip : b < c*a) (g : c*a*b ≤ a^2 + b^2) : 2*(c*a-b) < b := by
  have ha' : 0 < a := lt_of_le_of_ne ha (by intro e; rw [←e,mul_zero] at flip; linarith)
  have hp : 2*a < b := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg ha (ha.trans hb)),
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ b by linarith)
  nlinarith [mul_lt_mul_of_pos_right hp ha',mul_lt_mul_of_pos_left hp (show 0 < b by linarith)]

/-- Exact tests for both orientations, without a prior fuel hypothesis. -/
lemma close_move (law : Laws U φ sg J) (r : Reach U φ sg b) (adj : Adj b x y)
    (hc : b.contact U x y = 2) (hl : heights φ b x < heights φ b y)
    (hc' : heights φ b y < 2*heights φ b x) :
    ∃ k, divide sg (b.X x) (b.X y - b.X x) J = some k ∧ 1 ≤ k ∧
    Decreases φ b (b.perform U x y (.jump k)) ∧
    2 * heights φ (b.perform U x y (.jump k)) y < heights φ b y := by
  have ne := adj_ne adj
  let a := heights φ b x
  let d := b.X y - b.X x
  let δ := ev φ d
  have eq : δ = heights φ b y - a := ev_sub' _ _ _
  have ad : a < heights φ b y := hl
  have hd : 0 < δ := by linarith
  have da : δ ≤ a := by change heights φ b y < 2*a at hc'; linarith
  let k := ⌊a/δ⌋.toNat
  have one : (1:ℤ) ≤ ⌊a/δ⌋ := Int.le_floor.mpr (by push_cast;exact (one_le_div hd).mpr da)
  have hk : 1 ≤ k := by unfold k; omega
  have kf : (k:ℤ) = ⌊a/δ⌋ := Int.toNat_of_nonneg (by omega)
  have lo := (le_div_iff₀ hd).mp (Int.floor_le (a/δ))
  have hi := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one (a/δ))
  rw [←kf,Int.cast_natCast] at lo hi
  let b' := b.perform U x y (.jump k)
  have xx : heights φ b' x = a - (k:ℝ)*δ := by
    unfold heights b'; rw [jump_x ne,ev_sub',ev_smul, Int.cast_natCast]; rfl
  have yy : heights φ b' y = δ - heights φ b' x := by
    unfold heights b'; rw [jump_y ne,ev_sub']
  have hi' : heights φ b' x < δ := by linarith
  have lo' : 0 ≤ heights φ b' x := by linarith
  have dec : Decreases φ b b' := by
    apply decreases_pair (r.nn law.ex)
    · change 0 ≤ heights φ b' x ∧ heights φ b' x ≤ a ∧ (a = 0 → _)
      exact ⟨lo', by linarith, by intro; exfalso; linarith⟩
    · change 0 ≤ heights φ b' y ∧ heights φ b' y ≤ heights φ b y ∧ (heights φ b y = 0 → _)
      exact ⟨by linarith, by linarith, by intro; exfalso; linarith⟩
  have new := Reach.next r adj (by omega) (Or.inr hl.le) (show (Act.jump k).Legal _ from ⟨hc,hk⟩) dec
  have diff : b.X x ≠ b.X y := by intro h; unfold heights at hl; rw [h] at hl; exact lt_irrefl _ hl
  have cap := quotient_bound (law.box r) (law.box new) ne diff
  rw [kf] at cap
  refine ⟨k,divide_complete law.ex hd da cap,hk,dec,?_⟩
  change 2*heights φ b' y < heights φ b y
  change heights φ b y < 2*a at hc'; linarith

lemma ordinary_dec (nn : ∀ i, 0 ≤ heights φ b i) (ne : x ≠ y)
    (hc : 0 ≤ b.contact U x y) (hy : b.contact U x y = 0 ∨ 0 < heights φ b y)
    (hle : (b.contact U x y : ℝ) * heights φ b x ≤ heights φ b y) :
    Decreases φ b (b.perform U x y .sub) := by
  apply decreases_pair nn
  · simp only [heights,sub_x ne]; exact ⟨nn _, le_rfl, fun _ => trivial⟩
  · simp only [heights,sub_y,ev_sub',ev_smul]
    refine ⟨sub_nonneg.mpr hle,sub_le_self _ (mul_nonneg (by exact_mod_cast hc) (nn _)),?_⟩
    intro e
    rw [hy.resolve_right (by exact not_lt.mpr e.le),zero_smul,sub_zero]

lemma flip_dec (nn : ∀ i, 0 ≤ heights φ b i) (ne : x ≠ y)
    (hm : heights φ b y < (b.contact U x y : ℝ) * heights φ b x)
    (hd : 2*((b.contact U x y : ℝ)*heights φ b x-heights φ b y) < heights φ b y) :
    Decreases φ b (b.perform U x y .flip) := by
  apply decreases_pair nn
  · simp only [heights,flip_x ne]; exact ⟨nn _, le_rfl, fun _ => trivial⟩
  · simp only [heights,flip_y,ev_sub',ev_smul]
    unfold heights at hd hm
    exact ⟨by linarith,by linarith,by intro;exfalso;linarith⟩


def Change (U : Mat n) (φ : Fin n → ℝ) (sg : Query n) (J : ℕ) (b : Basis n) (x y : Fin n)
    (m : Act) : Prop :=
  m.Legal (b.contact U x y) ∧ Decreases φ b (b.perform U x y m) ∧
  (m = .sub ∨ 2 * heights φ (b.perform U x y m) y < heights φ b y) ∧
  ((sg (b.X y - b.contact U x y • b.X x) ≠ -1 ∧ m = .sub) ∨
   (sg (b.X y - b.contact U x y • b.X x) = -1 ∧
      ((b.contact U x y = 2 ∧ ∃ k, divide sg (b.X x) (b.X y - b.X x) J = some k ∧ m = .jump k) ∨
       (b.contact U x y ≠ 2 ∧ m = .flip))))

lemma change_exists (law : Laws U φ sg J) (r : Reach U φ sg b) (adj : Adj b x y)
    (hc : 0 < b.contact U x y) (hl : heights φ b x ≤ heights φ b y) :
    ∃ m, Change U φ sg J b x y m := by
  have ne := adj_ne adj
  have nn := r.nn law.ex
  have hy : 0 < heights φ b y := by
    rcases hl.eq_or_lt with e|lt
    · rw [←e]; exact (law.tie r ne hc e).2
    · exact (nn x).trans_lt lt
  by_cases neg : sg (b.X y - b.contact U x y • b.X x) = -1
  · have hf := neg
    rw [law.ex _,sign_eq_neg_one_iff,ev_sub',ev_smul,sub_neg] at hf
    change heights φ b y < (b.contact U x y:ℝ)*heights φ b x at hf
    have hne : b.contact U x y ≠ 1 := by
      intro e; rw [e,Int.cast_one,one_mul] at hf; exact not_lt.mpr hl hf
    by_cases h2 : b.contact U x y = 2
    · have hlt := lt_of_le_of_ne hl (fun e => hne (law.tie r ne hc e).1)
      rw [h2,Int.cast_ofNat] at hf
      obtain ⟨k,div,hk,d,l⟩ := close_move law r adj h2 hlt hf
      exact ⟨.jump k,⟨h2,hk⟩,d,Or.inr l,Or.inr ⟨neg,Or.inl ⟨h2,k,div,rfl⟩⟩⟩
    · have h3 : 3 ≤ b.contact U x y := by omega
      have l := gap_drop (nn x) hl (by exact_mod_cast h3 : (3:ℝ) ≤ b.contact U x y) hf (law.gap r ne hc)
      refine ⟨.flip,h3,flip_dec nn ne hf l, Or.inr ?_, Or.inr ⟨neg,Or.inr ⟨h2,rfl⟩⟩⟩
      simp only [heights,flip_y,ev_sub',ev_smul]; exact l
  · have le := (law.ex.sub _ _).mp neg
    rw [ev_smul] at le
    exact ⟨.sub,trivial,ordinary_dec nn ne hc.le (Or.inr hy) le,Or.inl rfl,Or.inl ⟨neg,rfl⟩⟩

lemma Change.priority {m : Act} (act : Change U φ sg J b x y m) (ex : ExactHeight sg φ)
    (hc : 0 < b.contact U x y) (nn : ∀ i, 0 ≤ heights φ b i) (hy : 0 < heights φ b y)
    (a : Active φ ref b) (l : lost sg ref (b.perform U x y m) = false) :
    m = .sub ∧ rank φ ref x < rank φ ref y := by
  have ly := notlost ex l y (hy.trans_le (a.le y))
  have e := act.2.2.1.resolve_right (by have := a.le y; linarith)
  subst m
  refine ⟨rfl, rank_iff.mpr (Or.inl ?_)⟩
  have eq : heights φ (b.perform U x y .sub) y = heights φ b y -
      (b.contact U x y:ℝ)*heights φ b x := by simp only [heights,sub_y,ev_sub',ev_smul]
  have le : heights φ ref x ≤ 2 * heights φ b x := by
    by_cases h : 0 < heights φ ref x
    · exact (a.dbl x h).le
    · linarith [nn x]
  have h1 : (1:ℝ) ≤ b.contact U x y := by exact_mod_cast (show (1:ℤ) ≤ b.contact U x y by omega)
  linarith [a.le y, mul_le_mul_of_nonneg_right h1 (nn x)]

end QuiverMutation.Plane
