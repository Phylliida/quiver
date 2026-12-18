import QuiverMutation.Plane.Free.Scale
/-! Large ordinary multipliers can be proposed. They cannot be *accepted*,
even at a frozen pivot, unless they satisfy this uniform bound. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Projected DyadicDescent
variable {n k : ℕ} {δ : ℝ} {e : Device n} {φ : Fin n → ℝ}

structure Limit (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) : Prop extends Model e φ δ where
  start : ∀ i, heights φ (Plane.start e.sg) i ≤ 2^k * δ
  sub : ∀ x y (c : ℤ), (e.verdict x).column → (e.verdict y).column → (e.verdict (y-c • x)).column ∨
      (e.verdict (c • x-y)).column →
    |ev φ x| ≤ 2^k*δ → |ev φ y| ≤ 2^k*δ → |ev φ (y-c • x)| ≤ 2^k*δ → near (k+2) c

lemma coord_bound {x y H : ℝ} (hp : 0 < H) (lo : -(H^2) ≤ x*y) (hi : |x+y| ≤ H) : |x| ≤ 2*H := by
  obtain ⟨a,b⟩ := abs_le.mp hi
  rw [abs_le];constructor
  · by_contra! h;nlinarith [mul_le_mul_of_nonpos_left a (show x ≤ 0 by linarith)]
  · by_contra! h;nlinarith [mul_le_mul_of_nonneg_left b (show 0 ≤ x by linarith)]

lemma constrain {x y H : ℝ} {c : ℤ} (pos : 0 < δ) (e : H = 2^k*δ)
    (strong : δ ≤ |x|) (u : |y| ≤ 2*H) (v : |y-(c:ℝ)*x| ≤ 2*H) : near (k+2) c := by
  have h : |(c:ℝ)| * δ ≤ 2^(k+2)*δ := by
    apply (mul_le_mul_of_nonneg_left strong (abs_nonneg _)).trans
    rw [←abs_mul,show (c:ℝ)*x = y-(y-c*x) by ring]
    apply (abs_sub _ _).trans;rw [pow_add];linarith [e]
  exact_mod_cast (mul_le_mul_iff_left₀ pos).mp h

lemma projection_limit {r q : ℝ} (hr : 1 < r) (hq : 0 < q) (d : Forms n)
    (md : Model e (d.row r) (scale r (mu n r q)))
    (checks : ∀ v, Correct (e.verdict v) n r q (d.pt r v))
    (hi : ∀ i, heights (d.row r) (start e.sg) i ≤ 2^k * scale r (mu n r q))
    (ceil : q*(1+r)^(n-1) ≤ (2^k * scale r (mu n r q))^2) :
    Limit e (d.row r) (scale r (mu n r q)) k := by
  let δ := scale r (mu n r q)
  let H := 2^k * δ
  have dp : 0 < δ := md.pos
  have hh : 0 < H := by unfold H;positivity
  let A := fun i => LP.eval r (d.A i)
  let F := fun i => LP.eval r (d.F i)
  have evals (v) : (d.pt r v).a = ev A v ∧ (d.pt r v).f = ev F v :=
    ⟨eval_atVec ..,eval_atVec ..⟩
  have hi' (v) (ok : (e.verdict v).column) (h : |ev (d.row r) v| ≤ H) :
      |ev A v| ≤ 2*H ∧ |ev F v| ≤ 2*H := by
    have b := ((checks v).column.mp ok).2
    rw [←d.pt_h,Point.h,(evals v).1,(evals v).2] at h
    rw [(evals v).1,(evals v).2] at b
    have low : -(H^2) ≤ ev A v * ev F v := by change _ ≤ H^2 at ceil;linarith
    exact ⟨coord_bound hh low h,coord_bound hh (by rwa [mul_comm]) (by rwa [add_comm])⟩
  refine ⟨md,hi,?_⟩
  intro x y c cx cy cz _ hy hz
  have b := ((checks x).column.mp cx).1
  rw [Point.checked,(evals x).1,(evals x).2,abs_mul] at b
  have z : |ev A (y-c • x)| ≤ 2*H ∧ |ev F (y-c • x)| ≤ 2*H := by
    rcases cz with h|h
    · exact hi' _ h hz
    have u := hi' _ h (by rw [←neg_sub,ev_neg,abs_neg];exact hz)
    rwa [←neg_sub,ev_neg,ev_neg,abs_neg,abs_neg] at u
  rw [ev_sub',ev_sub',ev_smul,ev_smul] at z
  have m := mu_pos hr hq n
  have small : δ ≤ mu n r q := by
    unfold δ scale;rw [div_le_iff₀ (by linarith : 0 < r)];linarith
  rcases le_total δ |ev A x| with a|a
  · exact constrain dp rfl a (hi' y cy hy).1 z.1
  · have f : δ ≤ |ev F x| := by
      by_contra! bad
      nlinarith only [b,pow_le_pow_left₀ dp.le small 2,mul_lt_mul_of_pos_left bad dp,
        mul_le_mul_of_nonneg_right a (abs_nonneg (ev F x))]
    exact constrain dp rfl f (hi' y cy hy).2 z.2

lemma limit {m : Meter} (B : Mat n) (o : Equiv.Perm (Fin n)) {j : Fin n}
    (z : Start (companionAt B o) j m) : ∃ φ δ, Limit z.device φ δ (sky n (entryExp n (maxAbs B).size)) := by
  obtain ⟨r,hr⟩ := root_exists z.pass
  obtain ⟨hi,ceil⟩ := initial_scale B o z hr
  exact ⟨_,_,projection_limit hr.one_lt (z.nz hr) z.d (z.model hr)
    (z.d.correct (s:=plain z.s) (by rw [z.eq];exact hr.exact) hr.one_lt (z.nz hr)) hi ceil⟩
end QuiverMutation.Plane.Free
