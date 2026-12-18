import QuiverMutation.Plane.Free.SharpScale
import QuiverMutation.Plane.Free.Allow
/-! Charge the *actual binary length* of a division to lost levels.
Use current (not reference) heights, even within a sweep. -/
namespace QuiverMutation.Plane.Free.Scalar
open Matrix Bit Costed DyadicDescent
variable {n k a : ℕ} {φ : Fin n → ℝ} {δ : ℝ} {b c : Basis n}

lemma below {x y : ℝ} (le : x ≤ y) :
    (thresholds δ k x).card ≤ (thresholds δ k y).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨h,p⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨h,p.trans le⟩

lemma levels {x y : ℝ} (pos : 0 < δ) (large : δ ≤ x) (hi : y ≤ 2^k*δ)
    (le : 2^a*x ≤ y) :
    (thresholds δ k x).card + a ≤ (thresholds δ k y).card := by
  induction a generalizing x with
  | zero => rw [pow_zero,one_mul] at le;exact below le
  | succ a ih =>
    rw [pow_succ,mul_assoc] at le
    have x2 : 2*x ≤ 2^k*δ := (le_mul_of_one_le_left (by linarith : (0:ℝ) ≤ 2*x)
      (one_le_pow₀ (n:=a) (by norm_num : (1:ℝ) ≤ 2))).trans (le.trans hi)
    have step := Finset.card_lt_card (thresholds_lt (by linarith : 0 < 2*x)
      (Or.inr ⟨by linarith,x2⟩ : Window δ k (2*x)) le_rfl)
    have z := ih (by linarith : δ ≤ 2*x) le
    omega

lemma paid {x y z : ℝ} (pos : 0 < δ) (large : δ ≤ x) (hi : y ≤ 2^k*δ)
    (le : (a:ℝ)*x ≤ y) (after : z ≤ x) (dec : z ≤ y) :
    (thresholds δ k z).card + a.size ≤ (thresholds δ k y).card + 1 := by
  by_cases zero : a = 0
  · subst a;simpa using (below (δ:=δ) (k:=k) dec).trans (Nat.le_succ _)
  have lower : (2:ℝ)^(a.size-1) ≤ a := by
    have t : 2^(a.size-1) ≤ a := by
      by_contra! no
      have h := Nat.size_le.mpr no
      have j : a.size ≠ 0 := by intro z;have u := Nat.lt_size_self a;rw [z,pow_zero] at u;omega
      omega
    exact_mod_cast t
  have p := levels pos large hi ((mul_le_mul_of_nonneg_right lower (pos.le.trans large)).trans le)
  have b := below (δ:=δ) (k:=k) after
  omega

lemma combine (h : Decreases φ b c) (i : Fin n)
    (bonus : (thresholds δ k (heights φ c i)).card + a ≤ (thresholds δ k (heights φ b i)).card + 1) :
    energy δ k (heights φ c) + a ≤ energy δ k (heights φ b) + 1 := by
  unfold energy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase Finset.univ
    (fun j => (thresholds δ k (heights φ b j)).card) (Finset.mem_univ i)]
  have u : (∑ j ∈ Finset.univ.erase i, (thresholds δ k (heights φ c j)).card) ≤
      ∑ j ∈ Finset.univ.erase i, (thresholds δ k (heights φ b j)).card :=
    Finset.sum_le_sum fun j _ => below (h.le j)
  omega

def bits : Act → ℕ
  | .jump a => a.size
  | _ => 0

/-- The input of a long division has many more levels than either output. -/
def ValidBits (φ : Fin n → ℝ) (δ : ℝ) (x y : Vec n) (m : Act) :=
  ∀ a, m = .jump a → δ ≤ ev φ (y-x) ∧ (a:ℝ)*ev φ (y-x) ≤ ev φ x

lemma spend {U : Mat n} {x y : Fin n} {m : Act} (pos : 0 < δ) (ne : x ≠ y)
    (le : ∀ i, heights φ b i ≤ 2^k*δ) (v : ValidBits φ δ (b.X x) (b.X y) m)
    (h : Decreases φ b (b.perform U x y m)) :
    energy δ k (heights φ (b.perform U x y m)) + bits m ≤ energy δ k (heights φ b) + 1 := by
  apply combine h y
  cases m with
  | sub | flip => exact (below (h.le y)).trans (Nat.le_succ _)
  | jump a =>
    obtain ⟨d,p⟩ := v a rfl
    refine paid pos d (le y) (p.trans ?_) ?_ (h.le y)
    · rw [ev_sub'] at d;unfold heights;linarith
    · unfold heights;rw [jump_y ne,ev_sub'];exact sub_le_self _ (h.nn x)
end QuiverMutation.Plane.Free.Scalar
