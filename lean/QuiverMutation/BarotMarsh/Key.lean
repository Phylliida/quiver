import QuiverMutation.BarotMarsh.Words
import QuiverMutation.FiniteType.BGZWheel

/-!
# Barot–Marsh: a vertex off a chordless cycle ([BM, Lemma 2.4])

For a 2-finite quiver `M`, a chordless cycle `g` (weights one, `PCyc`) and a vertex `k` off it:
* `arc`: if `k` is joined to `g 0` and `g q` (`0 < q ≤ d - 2`) and to nothing strictly between, the sector
  `k, g 0, …, g q` is a chordless cycle (library `sec_chordless`), hence cyclically oriented
  ([FZ II, Prop. 9.7], `TwoFinite.chordless_oriented`), so `k → g 0` and `g q → k`;
* `key` ([BM, Lemma 2.4]): two neighbours of `k` on the cycle are adjacent on it, with `k → g a → g (a+1) → k`;
* `two_nbrs`: if `k` has two neighbours on the cycle, there is `s` with `k → g s`, `g (s+1) → k` and no other
  neighbour.
-/

namespace QuiverMutation

namespace BarotMarsh

open FiniteType

variable {n : ℕ} {M : Mat n} {d : ℕ} {g : ℕ → Fin n} {k : Fin n}

lemma abs_le_one_cases {x : ℤ} (h : |x| ≤ 1) : x = -1 ∨ x = 0 ∨ x = 1 := by
  rw [abs_le] at h; omega

/-- A least witness. -/
lemma exists_min {P : ℕ → Prop} (h : ∃ t, P t) : ∃ q, P q ∧ ∀ t < q, ¬ P t := by
  classical
  exact ⟨Nat.find h, Nat.find_spec h, fun t ht => Nat.find_min h ht⟩

/-- **Sectors are oriented.** -/
lemma arc (hM : IsSkew M) (h2 : TwoFinite M) (hc : PCyc M d g) (hk : ∀ t, g t ≠ k) {q : ℕ} (hq0 : 0 < q)
    (hqd : q + 2 ≤ d) (h0 : M k (g 0) ≠ 0) (hq : M k (g q) ≠ 0) (hmid : ∀ t, 0 < t → t < q → M k (g t) = 0) :
    M k (g 0) = 1 ∧ M (g q) k = 1 := by
  have h3 := hc.three
  have hℓ : 0 < d := by omega
  set w : Fin d → Fin n := fun i => g i with hwdef
  have hw : IsChordlessCycle M w := (isCycle1_of_pcyc hM hc).1
  have hkw : ∀ i, w i ≠ k := fun i => hk i
  have hzz : ∀ t, t ≤ d → zz w hℓ t = g t := by
    intro t ht
    rcases Nat.lt_or_ge t d with h | h
    · rw [zz_lt hℓ h]
    · rw [show t = d by omega, zz_end]
      show g 0 = g d
      rw [← hc.per 0, zero_add]
  have hS := sec_chordless hℓ hM hw hkw (p := 0) (q := q) hq0 (by omega) (by omega)
    (by rw [hzz 0 (by omega)]; exact h0) (by rw [hzz q (by omega)]; exact hq)
    (fun t h1 h2 => by rw [hzz t (by omega)]; exact hmid t h1 h2)
  have hor := h2.chordless_oriented hM hS
  have hrot : ∀ i : Fin (q - 0 + 2), (finRotate (q - 0 + 2) i : ℕ) =
      if (i : ℕ) + 1 = q - 0 + 2 then 0 else (i : ℕ) + 1 := fun i => finRotate_val i
  have hS0 : secC w hℓ k 0 q 0 = k := secC_zero hℓ
  have hSj : ∀ (j : ℕ) (hj : j + 1 < q - 0 + 2), j ≤ q → secC w hℓ k 0 q ⟨j + 1, hj⟩ = g j := by
    intro j hj hjq
    rw [secC_pos' hℓ _ (by simp), hzz _ (by simp; omega)]
    simp
  have hb := h2.abs_le
  -- the arrow `g 0 → g 1` is an arrow of the sector, so it is forward oriented
  have hfwd : IsFwd M (secC w hℓ k 0 q) := by
    rcases hor with hf | hb'
    · exact hf
    · exfalso
      have hA := hb' ⟨0 + 1, by omega⟩
      have e : finRotate (q - 0 + 2) ⟨0 + 1, by omega⟩ = ⟨1 + 1, by omega⟩ :=
        Fin.ext (by rw [hrot]; simp; omega)
      rw [e, hSj 0 _ (by omega), hSj 1 _ (by omega), hc.fwd 0] at hA
      omega
  constructor
  · have hA := hfwd 0
    have e : finRotate (q - 0 + 2) 0 = ⟨0 + 1, by omega⟩ := Fin.ext (by rw [hrot]; simp)
    rw [e, hS0, hSj 0 _ (by omega)] at hA
    have hB := hb k (g 0)
    rw [abs_le] at hB; omega
  · have hA := hfwd ⟨q + 1, by omega⟩
    have e : finRotate (q - 0 + 2) ⟨q + 1, by omega⟩ = 0 := Fin.ext (by rw [hrot]; simp)
    rw [e, hS0, hSj q _ le_rfl] at hA
    have hB := hb (g q) k
    rw [abs_le] at hB; omega

/-- **[BM, Lemma 2.4]** Two neighbours `g a`, `g b` (`a < b < d`) of `k ∉ g` on the chordless cycle `g` of a
2-finite quiver are adjacent on the cycle, and the triangle is cyclically oriented. -/
lemma key (hM : IsSkew M) (h2 : TwoFinite M) (hc : PCyc M d g) (hk : ∀ t, g t ≠ k) {a b : ℕ} (hab : a < b)
    (hbd : b < d) (ha : M k (g a) ≠ 0) (hb : M k (g b) ≠ 0) :
    (b = a + 1 ∧ M k (g a) = 1 ∧ M (g b) k = 1) ∨ (a = 0 ∧ b = d - 1 ∧ M k (g b) = 1 ∧ M (g a) k = 1) := by
  have h3 := hc.three
  -- rotate so that `a` is at position `0`
  set g' : ℕ → Fin n := fun t => g (t + a) with hg'
  have hc' : PCyc M d g' := hc.shift a
  have hk' : ∀ t, g' t ≠ k := fun t => hk _
  have hgb : M k (g' (b - a)) ≠ 0 := by simp only [hg']; rwa [Nat.sub_add_cancel hab.le]
  obtain ⟨q, hqspec, hqmin'⟩ := exists_min (P := fun t => 0 < t ∧ M k (g' t) ≠ 0) ⟨b - a, by omega, hgb⟩
  have hqmin : ∀ t, 0 < t → t < q → M k (g' t) = 0 := fun t h1 h2 => by
    by_contra h; exact hqmin' t h2 ⟨h1, h⟩
  have hqb : q ≤ b - a := by
    by_contra h; exact hqmin' (b - a) (by omega) ⟨by omega, hgb⟩
  have h0 : M k (g' 0) ≠ 0 := by simpa [hg'] using ha
  have hskew : ∀ x y, M x y = 1 → M y x = 1 → False := fun x y h h' => by rw [hM] at h'; omega
  rcases Nat.lt_or_ge (q + 1) d with hq | hq
  · -- the first sector `0 … q` is oriented
    obtain ⟨hk0, hkq⟩ := arc hM h2 hc' hk' hqspec.1 (by omega) h0 hqspec.2 hqmin
    -- the last neighbour before `d`, measured backwards
    have hgb' : M k (g' (d - (d - (b - a)))) ≠ 0 := by rwa [show d - (d - (b - a)) = b - a by omega]
    obtain ⟨u, huspec, humin'⟩ :=
      exists_min (P := fun t => 0 < t ∧ M k (g' (d - t)) ≠ 0) ⟨d - (b - a), by omega, hgb'⟩
    have humin : ∀ t, 0 < t → t < u → M k (g' (d - t)) = 0 := fun t h1 h2 => by
      by_contra h; exact humin' t h2 ⟨h1, h⟩
    have hub : u ≤ d - (b - a) := by
      by_contra h; exact humin' (d - (b - a)) (by omega) ⟨by omega, hgb'⟩
    rcases Nat.lt_or_ge (u + 1) d with hu | hu
    · exfalso
      -- the sector `d - u … d` is oriented: `g' d = g' 0 → k`, contradiction
      have hc'' : PCyc M d (fun t => g' (t + (d - u))) := hc'.shift _
      have hd0 : g' (u + (d - u)) = g' 0 := by rw [show u + (d - u) = 0 + d by omega, hc'.per]
      have := arc hM h2 hc'' (fun t => hk' _) (q := u) huspec.1 (by omega) (by simpa using huspec.2)
        (by rw [hd0]; exact h0)
        (fun t h1 h2 => by
          have := humin (u - t) (by omega) (by omega)
          rwa [show d - (u - t) = t + (d - u) by omega] at this)
      rw [hd0] at this
      exact hskew _ _ hk0 this.2
    · left
      have hba : b = a + 1 := by omega
      have hq1 : q = 1 := by omega
      subst hq1
      refine ⟨hba, by simpa [hg'] using hk0, ?_⟩
      simp only [hg'] at hkq; rwa [hba, add_comm]
  · -- `q = d - 1`, so `a = 0`, `b = d - 1`
    right
    have ha0 : a = 0 := by omega
    have hbd' : b = d - 1 := by omega
    subst ha0
    refine ⟨rfl, hbd', ?_⟩
    have hc'' : PCyc M d (fun t => g (t + (d - 1))) := hc.shift _
    have hd0 : g (1 + (d - 1)) = g 0 := by rw [show 1 + (d - 1) = 0 + d by omega, hc.per]
    have := arc hM h2 hc'' (fun t => hk _) (q := 1) (by omega) (by omega)
      (by simpa [hbd'] using hb) (by rw [hd0]; exact ha) (fun t h1 h2 => by omega)
    rw [hd0] at this
    simp only [zero_add] at this
    rw [hbd']; exact this

/-- **Two neighbours on a cycle.** If `k ∉ g` has two neighbours on the chordless cycle `g` of a 2-finite
quiver, then for some `s`: `k → g s`, `g (s+1) → k`, and `k` has no other neighbour on the cycle. -/
lemma two_nbrs (hM : IsSkew M) (h2 : TwoFinite M) (hc : PCyc M d g) (hk : ∀ t, g t ≠ k) {a b : ℕ}
    (ha' : a < d) (hb' : b < d) (hab : a ≠ b) (ha : M k (g a) ≠ 0) (hb : M k (g b) ≠ 0) :
    ∃ s, M k (g s) = 1 ∧ M (g (s + 1)) k = 1 ∧ ∀ t, 0 < t → t < d - 1 → M k (g (t + (s + 1))) = 0 := by
  have h3 := hc.three
  have hskew : ∀ x y, M x y = 1 → M y x = 1 → False := fun x y h h' => by rw [hM] at h'; omega
  -- an oriented triangle at consecutive positions excludes further neighbours
  have hno : ∀ s, M k (g s) = 1 → M (g (s + 1)) k = 1 →
      ∀ t, 0 < t → t < d - 1 → M k (g (t + (s + 1))) = 0 := by
    intro s hs1 hs2 t ht1 ht2
    by_contra hne
    have hc' : PCyc M d (fun u => g (u + (s + 1))) := hc.shift _
    rcases key hM h2 hc' (fun u => hk _) (a := 0) (b := t) ht1 (by omega)
      (by simp only [zero_add]; intro e; rw [hM, e] at hs2; simp at hs2) hne with
      ⟨-, h, -⟩ | ⟨-, h, -⟩
    · simp only [zero_add] at h; exact hskew _ _ h hs2
    · omega
  -- find the triangle
  rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
  · rcases key hM h2 hc hk hlt hb' ha hb with ⟨rfl, h1, h2'⟩ | ⟨rfl, rfl, h1, h2'⟩
    · exact ⟨a, h1, h2', hno a h1 h2'⟩
    · refine ⟨d - 1, h1, ?_, hno _ h1 ?_⟩ <;>
        rwa [show d - 1 + 1 = 0 + d by omega, hc.per]
  · rcases key hM h2 hc hk hlt ha' hb ha with ⟨rfl, h1, h2'⟩ | ⟨rfl, rfl, h1, h2'⟩
    · exact ⟨b, h1, h2', hno b h1 h2'⟩
    · refine ⟨d - 1, h1, ?_, hno _ h1 ?_⟩ <;>
        rwa [show d - 1 + 1 = 0 + d by omega, hc.per]

end BarotMarsh

end QuiverMutation
