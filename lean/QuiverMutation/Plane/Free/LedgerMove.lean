import QuiverMutation.Plane.Free.MassLedger
namespace QuiverMutation.Plane.Free.Ledger
open Matrix Bit Costed DyadicDescent Scalar
variable {n k : ℕ} {a δ f t : ℝ} {φ : Fin n → ℝ} {b ref d : Basis n}
    {e : Device n} {i j x y : Fin n} {U : Mat n} {reset : Bool}

/-- Uniform bound on a column at one instant. -/
def Entries (a δ : ℝ) (φ : Fin n → ℝ) (b : Basis n) (M : ℝ) :=
  ∀ i j, |(b.X i j : ℝ)| ≤ M * wt a δ (heights φ b i)

lemma div_weights (s : Scale a δ) {X Y Z V c : ℝ} (cp : 0 ≤ c) (hd : δ ≤ Y-X)
    (hx : δ ≤ X) (xy : Y-X ≤ X) (v : c*(Y-X) ≤ X) (hy : V ≤ Y-X)
    (fy : wt a δ Y ≤ f * wt a δ V) (fz : wt a δ X ≤ f * wt a δ Z) :
    wt a δ X + (c+1)*(wt a δ Y+wt a δ X) ≤ f^5 * wt a δ Z := by
  have dp : 0 < δ := by nlinarith [s.pos,s.large]
  have p : δ ≤ Y := by linarith
  have q := s.bigdrop p (by linarith : 2*V ≤ Y) fy
  have fp : 0 ≤ f := by linarith
  have ay := Scale.upper (a:=a) p
  have ax := Scale.upper (a:=a) hx
  have ca : c ≤ f := by
    have conv := fy.trans (mul_le_mul_of_nonneg_left (s.mono hy) fp)
    rw [Scale.upper hd,ay] at conv
    apply (mul_le_mul_iff_left₀ (show 0 < a*(Y-X) from by have := s.pos;have := dp.trans_le hd;positivity)).mp
    linarith [mul_le_mul_of_nonneg_left (show c*(Y-X) ≤ Y by linarith) s.pos.le]
  apply division_est (s.wp _) q cp ca (s.mono (by linarith))
  rw [ax] at fz;rw [ay];linarith [mul_le_mul_of_nonneg_left xy s.pos.le]

lemma div_entry {l : ℕ} (s : Scale a δ) (ne : x ≠ y)
    (ddef : d = b.perform U x y (.jump l)) (de : Decreases φ b d)
    (v : ValidBits φ δ (b.X x) (b.X y) (.jump l))
    (hx : δ ≤ heights φ b x) (xy : heights φ b y - heights φ b x ≤ heights φ b x)
    (losses : ∀ i, wt a δ (heights φ b i) ≤ f * wt a δ (heights φ d i))
    (pos : 0 ≤ t) (old : Entries a δ φ b t) (i j) (ij : i = x ∨ i = y) :
    |(d.X i j : ℝ)| ≤ t * f^5 * wt a δ (heights φ d i) := by
  subst d
  let d := b.perform U x y (.jump l)
  obtain ⟨hd,cv⟩ := v l rfl
  rw [ev_sub'] at hd cv
  have hsum : heights φ d y = heights φ b y - heights φ b x - heights φ d x := by
    simp only [d,heights,jump_y ne,ev_sub']
  have hy : heights φ d y ≤ heights φ b y - heights φ b x := by linarith [de.nn x]
  have hi' : wt a δ (heights φ b x) ≤ f * wt a δ (heights φ d i) := by
    rcases ij with e|e
    · exact e.symm ▸ losses x
    · rw [e];exact (s.mono (show heights φ b x ≤ heights φ b y by
        change δ ≤ heights φ b y - heights φ b x at hd
        have dp : 0 < δ := by nlinarith [s.pos,s.large]
        linarith)).trans (losses y)
  have pay := div_weights s (Nat.cast_nonneg l) hd hx xy cv hy (losses y) hi'
  let X : ℝ := b.X x j
  let Y : ℝ := b.X y j
  have dx : (d.X x j:ℝ) = X - l*(Y-X) := by
    unfold d X Y;rw [jump_x ne];simp
  have dy : (d.X y j:ℝ) = (Y-X)-(X - l*(Y-X)) := by
    rw [← dx];unfold d X Y;rw [jump_y ne];simp
  have dis := abs_sub Y X
  have lx : |X-l*(Y-X)| ≤ |X| + (l:ℝ)*(|Y|+|X|) := (abs_sub X (l*(Y-X))).trans (by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left dis (Nat.cast_nonneg l)))
  have raw : |(d.X i j:ℝ)| ≤ |X| + (l+1:ℝ)*(|Y|+|X|) := by
    rcases ij with e|e
    · rw [e,dx];linarith [abs_nonneg X,abs_nonneg Y]
    · rw [e,dy];linarith [abs_sub (Y-X) (X-l*(Y-X))]
  apply raw.trans
  apply le_trans (add_le_add (old x j) (mul_le_mul_of_nonneg_left (add_le_add (old y j) (old x j)) (by positivity : 0 ≤ (l:ℝ)+1)))
  change _ ≤ _ * wt _ _ (heights φ d i)
  unfold heights at pay ⊢;linarith only [mul_le_mul_of_nonneg_left pay pos]

lemma ordinary_est {X Y Z c : ℝ} (s : Scale a δ) (hy : δ ≤ Y) (unit : 1 ≤ f)
    (drop : wt a δ Y ≤ f * wt a δ Z) (zn : 0 ≤ Z)
    (law : Z = Y - c*X ∨ (Z = c*X-Y ∧ 2*Z ≤ Y))
    (p : 1 ≤ t) (tiny : X < δ → t*c ≤ a*δ) :
    t * (wt a δ Y + c * wt a δ X) ≤ (t+1)*f^5*wt a δ Z := by
  have h : wt a δ Y ≤ f^5 * wt a δ Z := by
    apply drop.trans
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ unit (by decide : 5 ≠ 0)) (s.wp _).le
  rcases lt_or_ge X δ with lo|big
  · rw [show wt a δ X = 1 from if_neg (not_le.mpr lo), mul_one]
    have hp : t*c ≤ wt a δ Y := (tiny lo).trans (by rw [Scale.upper hy];exact mul_le_mul_of_nonneg_left hy s.pos.le)
    linarith only [hp,h,mul_le_mul_of_nonneg_left h (show 0 ≤ t by linarith)]
  · have high := s.restore zn hy unit drop big law
    linarith only [h,s.wp Y,mul_le_mul_of_nonneg_left high (show 0 ≤ t by linarith)]
end QuiverMutation.Plane.Free.Ledger
