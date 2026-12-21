import QuiverMutation.TLPRank4.DecideFast

/-!
# The walks stop within their fuel (TLP4, milestone M4)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank": "There are only `O(n)`
exceptional steps … The same recurrence from an arbitrary starting pair with a nonpositive entry
enters this increasing region within four steps", and "For `r ≥ 3`, as long as positive descent
persists, `x_{t+1} ≤ x_t` implies `x_t ≤ x_{t-1}/(r-1)`"].

A potential `phiR r p q` of a row pair: `0` when stable, at most `4` when an entry is nonpositive,
`5 + min(s, 2)` for a positive descending pair of weight two (`s` further positive steps), and
`log₂ p + 5` for a positive descending pair of weight `r ≥ 3`. Every walk step lowers the sum over
the two rows (`phiS_next`): a jump brings the row of the smaller safe length to `s ≤ 1`; a single
step lowers every unstable row of weight `≥ 3`, and for weight two the row that forbade the jump.
Hence the walks of `lineOKFast` stop within `walkFuel` states (`walks_some`), for every
skew-symmetric matrix.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

lemma jumpM_isSkew {M : Mat n} (hM : IsSkew M) {c c' : Fin n} (hcc : c ≠ c') (k : ℤ) :
    IsSkew (jumpM M c c' k) := by
  intro i j
  by_cases hi : i = c ∨ i = c' <;> by_cases hj : j = c ∨ j = c'
  · rw [jumpM_cen _ _ hj hi, jumpM_cen _ _ hi hj, hM]
  · push Not at hj
    rcases hi with h | h <;> rw [h]
    · rw [jumpM_ext_c _ _ hj.1 hj.2, jumpM_c_ext _ _ hj.1 hj.2]; ring
    · rw [jumpM_ext_c' _ _ hcc hj.1 hj.2, jumpM_c'_ext _ _ hcc hj.1 hj.2]
  · push Not at hi
    rcases hj with h | h <;> rw [h]
    · rw [jumpM_c_ext _ _ hi.1 hi.2, jumpM_ext_c _ _ hi.1 hi.2]
    · rw [jumpM_c'_ext _ _ hcc hi.1 hi.2, jumpM_ext_c' _ _ hcc hi.1 hi.2]; ring
  · push Not at hi hj
    rw [jumpM_ext_ext _ _ hj.1 hj.2 hi.1 hi.2, jumpM_ext_ext _ _ hi.1 hi.2 hj.1 hj.2, hM]

/-! ### The potential of a row pair -/

/-- **The potential of a row pair** `(previous, current)` for central weight `r`. -/
def phiR (r p q : ℤ) : ℕ :=
  if stabP p q then 0
  else if 0 < q ∧ p ≤ 0 then 1
  else if q ≤ 0 ∧ p < 0 then 2
  else if q < 0 then 3
  else if q = 0 then 4
  else if r = 2 then 5 + min ((q - 1) / (p - q)).toNat 2
  else Nat.log 2 p.toNat + 5

lemma sfe_eq_none {p q : ℤ} : sfe p q = none ↔ stabP p q := by
  unfold sfe; split_ifs with h1 h2 <;> simp [h1]

lemma stabP_step {r p q : ℤ} (hr : 2 ≤ r) (h : stabP p q) : stabP q (r * pos q - p) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, by simp [h1, h2, pos]⟩
  · right
    have := (rpos_facts (show 1 ≤ r by omega) q).2.1 (by omega)
    have := rpos_two hr (show 0 < q by omega)
    constructor <;> omega

lemma stabP_jump {p q : ℤ} (h : stabP p q) {k : ℤ} (hk : 0 ≤ k) :
    stabP (p + 2 * k * (q - p)) (q + 2 * k * (q - p)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by simp [h1, h2], by simp [h1, h2]⟩
  · right
    have : 0 ≤ 2 * k * (q - p) := mul_nonneg (by omega) (by omega)
    constructor <;> omega

/-- **One step does not raise the potential**, and lowers it for an unstable pair of weight
`≥ 3`, or of weight two with at most one further positive step. -/
lemma phiR_step {r p q : ℤ} (hr : 2 ≤ r) :
    phiR r q (r * pos q - p) ≤ phiR r p q ∧ (¬ stabP p q →
      (r ≠ 2 ∨ ∀ s, sfe p q = some s → s ≤ 1) → phiR r q (r * pos q - p) < phiR r p q) := by
  by_cases hs : stabP p q
  · have := stabP_step hr hs
    simp only [phiR, if_pos hs, if_pos this]
    exact ⟨le_rfl, fun h => absurd hs h⟩
  suffices h : phiR r q (r * pos q - p) < phiR r p q ∨
      (r = 2 ∧ 0 < q ∧ q < p ∧ 2 ≤ ((q - 1) / (p - q)).toNat ∧
        phiR r q (r * pos q - p) ≤ phiR r p q) by
    rcases h with h | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨h.le, fun _ _ => h⟩
    · refine ⟨h5, fun _ hc => ?_⟩
      rcases hc with hc | hc
      · exact absurd h1 hc
      · have := hc _ (by unfold sfe; rw [if_neg hs, if_pos ⟨h2, h3⟩])
        omega
  rcases le_or_gt q 0 with hq | hq
  · -- a nonpositive current entry
    left
    rw [pos_of_nonpos hq, mul_zero, zero_sub]
    unfold phiR stabP at *
    split_ifs <;> omega
  rw [pos_of_nonneg hq.le]
  rcases le_or_gt p 0 with hp | hp
  · left
    have hs' : stabP q (r * q - p) := Or.inr ⟨hq, by nlinarith⟩
    have : ¬ stabP p q := hs
    simp only [phiR, if_pos hs', if_neg this, if_pos (show 0 < q ∧ p ≤ 0 from ⟨hq, hp⟩)]
    norm_num
  have hpq : q < p := by
    by_contra h; exact hs (Or.inr ⟨hp, by omega⟩)
  have phi0 : phiR r p q = if r = 2 then 5 + min ((q - 1) / (p - q)).toNat 2
      else Nat.log 2 p.toNat + 5 := by
    simp only [phiR, if_neg hs]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  by_cases h2 : r = 2
  · subst h2
    rw [phi0, if_pos rfl]
    set d := p - q with hd
    have dpos : 0 < d := by omega
    rcases le_or_gt (2 * q - p) 0 with hn | hn
    · -- the next value is nonpositive
      left
      have : phiR 2 q (2 * q - p) ≤ 4 := by
        unfold phiR; split_ifs <;> omega
      omega
    · -- still descending, one safe step fewer
      have hns : ¬ stabP q (2 * q - p) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      have e : (2 * q - p - 1) / (q - (2 * q - p)) = (q - 1) / d - 1 := by
        rw [show q - (2 * q - p) = d by omega, show 2 * q - p - 1 = (q - 1) + (-1) * d by omega,
          Int.add_mul_ediv_right _ _ dpos.ne']
        ring
      have phi1 : phiR 2 q (2 * q - p) = 5 + min ((q - 1) / d - 1).toNat 2 := by
        simp only [phiR, if_neg hns]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_pos trivial, e]
      rw [phi1]
      have s1 : 1 ≤ (q - 1) / d := by
        rw [Int.le_ediv_iff_mul_le dpos]; omega
      by_cases h3 : 2 ≤ ((q - 1) / d).toNat
      · right; exact ⟨rfl, hq, hpq, h3, by omega⟩
      · left; omega
  · rw [phi0, if_neg h2]
    left
    have hr3 : 3 ≤ r := by omega
    rcases le_or_gt q (r * q - p) with hs1 | hs1
    · have : stabP q (r * q - p) := Or.inr ⟨hq, hs1⟩
      simp only [phiR, if_pos this]; omega
    rcases le_or_gt (r * q - p) 0 with hn | hn
    · have : phiR r q (r * q - p) ≤ 4 := by
        unfold phiR; split_ifs <;> omega
      omega
    · -- descending again: the previous entry at least halves
      have hns : ¬ stabP q (r * q - p) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
      have phi1 : phiR r q (r * q - p) = Nat.log 2 q.toNat + 5 := by
        simp only [phiR, if_neg hns]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h2]
      rw [phi1]
      have h2q : 2 * q ≤ p := by nlinarith
      have hl : Nat.log 2 q.toNat + 1 ≤ Nat.log 2 p.toNat := by
        rw [← Nat.log_mul_base (by norm_num) (by omega)]
        exact Nat.log_mono_right (by omega)
      omega

/-- **A fitting jump does not raise the potential**, and lowers it when at most one safe step is
left (weight two). -/
lemma phiR_jump {p q : ℤ} {k : ℕ} (hk : 1 ≤ k) (hfit : Fits (sfe p q) k) :
    phiR 2 (p + 2 * k * (q - p)) (q + 2 * k * (q - p)) ≤ phiR 2 p q ∧
      (∀ s, sfe p q = some s → s ≤ 2 * k + 1 →
        phiR 2 (p + 2 * k * (q - p)) (q + 2 * k * (q - p)) < phiR 2 p q) := by
  by_cases hs : stabP p q
  · have := stabP_jump hs (k := k) (by omega)
    simp only [phiR, if_pos hs, if_pos this]
    refine ⟨le_rfl, fun s h => ?_⟩
    rw [(sfe_eq_none.2 hs)] at h; cases h
  have hsf := hfit
  unfold sfe at hsf
  rw [if_neg hs] at hsf
  by_cases hd : 0 < q ∧ q < p
  · rw [if_pos hd] at hsf
    have h2k := hsf _ rfl
    set d := p - q with hdd
    have dpos : 0 < d := by omega
    set s := (q - 1) / d with hs'
    have sd : s * d ≤ q - 1 := Int.ediv_mul_le _ dpos.ne'
    have s0 : 0 ≤ s := Int.ediv_nonneg (by omega) dpos.le
    have ks : (2 * k : ℤ) ≤ s := by
      have : ((2 * k : ℕ) : ℤ) ≤ (s.toNat : ℤ) := by exact_mod_cast h2k
      rw [Int.toNat_of_nonneg s0] at this; push_cast at this; exact this
    have kd : 2 * (k : ℤ) * d ≤ s * d := mul_le_mul_of_nonneg_right ks dpos.le
    have e1 : p + 2 * k * (q - p) = p - 2 * k * d := by rw [hdd]; ring
    have e2 : q + 2 * k * (q - p) = q - 2 * k * d := by rw [hdd]; ring
    rw [e1, e2]
    have hns : ¬ stabP (p - 2 * k * d) (q - 2 * k * d) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega
    have e : (q - 2 * k * d - 1) / (p - 2 * k * d - (q - 2 * k * d)) = s - 2 * k := by
      rw [show p - 2 * k * d - (q - 2 * k * d) = d by ring,
        show q - 2 * k * d - 1 = (q - 1) + (-(2 * k)) * d by ring,
        Int.add_mul_ediv_right _ _ dpos.ne']
      ring
    have phi1 : phiR 2 (p - 2 * k * d) (q - 2 * k * d) = 5 + min (s - 2 * k).toNat 2 := by
      simp only [phiR, if_neg hns]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos trivial, e]
    have phi0 : phiR 2 p q = 5 + min s.toNat 2 := by
      simp only [phiR, if_neg hs]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos trivial]
    rw [phi1, phi0]
    refine ⟨by omega, fun s' hs'' hle => ?_⟩
    unfold sfe at hs''
    rw [if_neg hs, if_pos hd] at hs''
    have : s.toNat = s' := Option.some.inj hs''
    omega
  · rw [if_neg hd] at hsf
    have := hsf 0 rfl; omega

/-! ### One walk step -/

/-- The invariant of the walk states. -/
def WInv (r : ℤ) (x y : Fin n) (S : WSt n) : Prop :=
  IsSkew S.M ∧ S.M S.c S.c' = r ∧ S.c ≠ S.c' ∧ x ≠ S.c ∧ x ≠ S.c' ∧ y ≠ S.c ∧ y ≠ S.c'

section Steps

variable {r : ℤ} {x y : Fin n} {S : WSt n}

lemma WInv.fwd1 (h : WInv r x y S) : WInv r x y S.fwd1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨mutate_isSkew h1, ?_, h3.symm, h5, h4, h7, h6⟩
  show mutate S.c S.M S.c' S.c = r
  rw [mutate_apply_k_right, h1 S.c S.c', h2]; ring

lemma WInv.bwd1 (h : WInv r x y S) : WInv r x y S.bwd1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨mutate_isSkew h1, ?_, h3.symm, h5, h4, h7, h6⟩
  show mutate S.c' S.M S.c' S.c = r
  rw [mutate_apply_k_left, h1 S.c S.c', h2]; ring

lemma WInv.jmp (h : WInv r x y S) (k : ℤ) : WInv r x y (S.jmp k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨jumpM_isSkew h1 h3 k, ?_, h3, h4, h5, h6, h7⟩
  show jumpM S.M S.c S.c' k S.c S.c' = r
  rw [jumpM_cen _ _ (Or.inl rfl) (Or.inr rfl), h2]

lemma WInv.next (h : WInv r x y S) (two fwd : Bool) : WInv r x y (nextS two fwd x y S) := by
  unfold nextS
  split_ifs <;> first | exact h.jmp _ | exact h.fwd1 | exact h.bwd1

lemma pair_fwd1 (h : WInv r x y S) (hr : 0 ≤ r) {u : Fin n} (hu1 : u ≠ S.c) (hu2 : u ≠ S.c') :
    pairOf true S.fwd1 u =
      ((pairOf true S u).2, r * pos (pairOf true S u).2 - (pairOf true S u).1) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [pairOf, if_true, WSt.fwd1]
  rw [mutate_apply_k_left, mutate_other (by rw [h2]; exact hr) hu1 (Ne.symm h3), h2,
    h1 u S.c, h1 S.c' u]
  ext <;> simp; ring

lemma pair_bwd1 (h : WInv r x y S) (hr : 0 ≤ r) {u : Fin n} (hu1 : u ≠ S.c) (hu2 : u ≠ S.c') :
    pairOf false S.bwd1 u =
      ((pairOf false S u).2, r * pos (pairOf false S u).2 - (pairOf false S u).1) := by
  obtain ⟨h1, h2, h3, -⟩ := h
  simp only [pairOf, Bool.false_eq_true, if_false, WSt.bwd1]
  rw [mutate_apply_k_right]
  have e : mutate S.c' S.M S.c u = S.M S.c u + r * pos (S.M S.c' u) := by
    have e0 : pos (-r) = 0 := pos_of_nonpos (by omega)
    simp only [mutate, h3, hu2, or_self, if_false, h2, e0, pos_of_nonneg hr]; ring
  rw [e, h1 S.c' u, h1 u S.c]
  ext <;> simp; ring

lemma pair_jmp (h : WInv r x y S) (k : ℤ) {u : Fin n} (hu1 : u ≠ S.c) (hu2 : u ≠ S.c') :
    pairOf true (S.jmp k) u =
      ((pairOf true S u).1 + 2 * k * ((pairOf true S u).2 - (pairOf true S u).1),
       (pairOf true S u).2 + 2 * k * ((pairOf true S u).2 - (pairOf true S u).1)) := by
  obtain ⟨-, -, h3, -⟩ := h
  simp only [pairOf, if_true, WSt.jmp]
  rw [jumpM_c'_ext _ _ h3 hu1 hu2, jumpM_ext_c _ _ hu1 hu2]

lemma pair_jmp_back (h : WInv r x y S) (k : ℤ) {u : Fin n} (hu1 : u ≠ S.c) (hu2 : u ≠ S.c') :
    pairOf false (S.jmp (-k)) u =
      ((pairOf false S u).1 + 2 * k * ((pairOf false S u).2 - (pairOf false S u).1),
       (pairOf false S u).2 + 2 * k * ((pairOf false S u).2 - (pairOf false S u).1)) := by
  obtain ⟨-, -, h3, -⟩ := h
  simp only [pairOf, Bool.false_eq_true, if_false, WSt.jmp]
  rw [jumpM_c'_ext _ _ h3 hu1 hu2, jumpM_ext_c _ _ hu1 hu2]
  ext <;> simp <;> ring

end Steps

/-- The potential of a walk state: the sum over the two rows. -/
def phiS (r : ℤ) (fwd : Bool) (x y : Fin n) (S : WSt n) : ℕ :=
  phiR r (pairOf fwd S x).1 (pairOf fwd S x).2 + phiR r (pairOf fwd S y).1 (pairOf fwd S y).2

lemma jumpK_min (a b : ℤ × ℤ) (h : ¬ (stabP a.1 a.2 ∧ stabP b.1 b.2)) :
    (∃ s, sfe a.1 a.2 = some s ∧ s ≤ 2 * jumpK a b + 1) ∨
      (∃ s, sfe b.1 b.2 = some s ∧ s ≤ 2 * jumpK a b + 1) := by
  unfold jumpK
  rcases ha : sfe a.1 a.2 with _ | s <;> rcases hb : sfe b.1 b.2 with _ | s'
  · exact absurd ⟨sfe_eq_none.1 ha, sfe_eq_none.1 hb⟩ h
  · right; exact ⟨s', rfl, by simp; omega⟩
  · left; exact ⟨s, rfl, by simp; omega⟩
  · simp only
    rcases le_total s s' with h' | h'
    · left; exact ⟨s, rfl, by rw [min_eq_left h']; omega⟩
    · right; exact ⟨s', rfl, by rw [min_eq_right h']; omega⟩

/-- **Every walk step lowers the potential.** -/
theorem phiS_next {r : ℤ} (hr : 2 ≤ r) {x y : Fin n} {S : WSt n} (h : WInv r x y S) (fwd : Bool)
    (hst : ¬ stabS fwd x y S) :
    phiS r fwd x y (nextS (decide (r = 2)) fwd x y S) < phiS r fwd x y S := by
  obtain ⟨-, -, -, hx1, hx2, hy1, hy2⟩ := id h
  have hst' : ¬ (stabP (pairOf fwd S x).1 (pairOf fwd S x).2 ∧
      stabP (pairOf fwd S y).1 (pairOf fwd S y).2) := hst
  unfold phiS
  by_cases hj : decide (r = 2) = true ∧ 1 ≤ jumpK (pairOf fwd S x) (pairOf fwd S y)
  · obtain ⟨h2, hk⟩ := hj
    have h2 : r = 2 := of_decide_eq_true h2
    set k := jumpK (pairOf fwd S x) (pairOf fwd S y) with hkdef
    have e : ∀ u, u ≠ S.c → u ≠ S.c' → pairOf fwd (nextS (decide (r = 2)) fwd x y S) u =
        ((pairOf fwd S u).1 + 2 * k * ((pairOf fwd S u).2 - (pairOf fwd S u).1),
         (pairOf fwd S u).2 + 2 * k * ((pairOf fwd S u).2 - (pairOf fwd S u).1)) := by
      intro u hu1 hu2
      unfold nextS
      rw [if_pos ⟨by simp [h2], hk⟩, ← hkdef]
      cases fwd
      · exact pair_jmp_back h _ hu1 hu2
      · exact pair_jmp h _ hu1 hu2
    rw [e x hx1 hx2, e y hy1 hy2, h2]
    dsimp only
    obtain ⟨fx, fy⟩ := jumpK_fits (pairOf fwd S x) (pairOf fwd S y)
    rw [← hkdef] at fx fy
    have jx := phiR_jump hk fx
    have jy := phiR_jump hk fy
    rcases jumpK_min _ _ hst' with ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
    · have := jx.2 s hs hle; have := jy.1; omega
    · have := jy.2 s hs hle; have := jx.1; omega
  · have e : ∀ u, u ≠ S.c → u ≠ S.c' → pairOf fwd (nextS (decide (r = 2)) fwd x y S) u =
        ((pairOf fwd S u).2, r * pos (pairOf fwd S u).2 - (pairOf fwd S u).1) := by
      intro u hu1 hu2
      unfold nextS
      rw [if_neg hj]
      cases fwd
      · exact pair_bwd1 h (by omega) hu1 hu2
      · exact pair_fwd1 h (by omega) hu1 hu2
    rw [e x hx1 hx2, e y hy1 hy2]
    dsimp only
    have sx := phiR_step (p := (pairOf fwd S x).1) (q := (pairOf fwd S x).2) hr
    have sy := phiR_step (p := (pairOf fwd S y).1) (q := (pairOf fwd S y).2) hr
    by_cases h2 : r = 2
    · have hk : jumpK (pairOf fwd S x) (pairOf fwd S y) = 0 := by
        by_contra h0; exact hj ⟨by simp [h2], by omega⟩
      rcases jumpK_min _ _ hst' with ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
      · rw [hk] at hle
        have := sx.2 (fun h' => by rw [sfe_eq_none.2 h'] at hs; cases hs)
          (Or.inr fun s' hs' => by rw [hs] at hs'; cases hs'; omega)
        have := sy.1; omega
      · rw [hk] at hle
        have := sy.2 (fun h' => by rw [sfe_eq_none.2 h'] at hs; cases hs)
          (Or.inr fun s' hs' => by rw [hs] at hs'; cases hs'; omega)
        have := sx.1; omega
    · by_cases hsx : stabP (pairOf fwd S x).1 (pairOf fwd S x).2
      · have := sy.2 (fun h' => hst' ⟨hsx, h'⟩) (Or.inl h2); have := sx.1; omega
      · have := sx.2 hsx (Or.inl h2); have := sy.1; omega

/-- **A walk stops within `F` states when its potential is below `F`.** -/
theorem lwalk_isSome {r : ℤ} (hr : 2 ≤ r) {x y : Fin n} (fwd : Bool) :
    ∀ (F : ℕ) (S : WSt n), WInv r x y S → phiS r fwd x y S < F →
      ∃ l, lwalk (decide (r = 2)) fwd x y F S = some l ∧ l.length ≤ F := by
  intro F
  induction F with
  | zero => intro S _ h; omega
  | succ F ih =>
    intro S hS hF
    simp only [lwalk]
    split_ifs with hst
    · exact ⟨[S], rfl, by simp⟩
    · have hlt := phiS_next hr hS fwd hst
      obtain ⟨l, hl, hlen⟩ := ih _ (hS.next (decide (r = 2)) fwd) (by omega)
      exact ⟨S :: l, by rw [hl]; rfl, by simp; omega⟩

lemma phiR_le_log (r p q : ℤ) : phiR r p q ≤ Nat.log 2 p.toNat + 7 := by
  unfold phiR; split_ifs <;> omega

/-- **The walks of `lineOKFast` stop within their fuel**, for every skew-symmetric matrix. -/
theorem walks_some {B : Mat n} (hB : IsSkew B) (g : Fin n → Fin n → ℤ) {x y a b : Fin n}
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (h2 : 2 ≤ B a b)
    (fwd : Bool) : ∃ l, lwalk (decide (B a b = 2)) fwd x y (walkFuel B x y a b) (startS B g a b) =
      some l ∧ l.length ≤ walkFuel B x y a b := by
  have hS : WInv (B a b) x y (startS B g a b) := ⟨hB, rfl, hab, hxa, hxb, hya, hyb⟩
  refine lwalk_isSome h2 fwd _ _ hS ?_
  have L : ∀ v : ℤ, v.toNat ≤ rowSize B x y a b → Nat.log 2 v.toNat ≤ Nat.log 2 (rowSize B x y a b + 1) :=
    fun v hv => Nat.log_mono_right (by omega)
  have bx := phiR_le_log (B a b) (pairOf fwd (startS B g a b) x).1 (pairOf fwd (startS B g a b) x).2
  have by' := phiR_le_log (B a b) (pairOf fwd (startS B g a b) y).1 (pairOf fwd (startS B g a b) y).2
  have sx : (pairOf fwd (startS B g a b) x).1.toNat ≤ rowSize B x y a b := by
    cases fwd
    · show (B x a).toNat ≤ rowSize B x y a b; unfold rowSize; omega
    · show (B b x).toNat ≤ rowSize B x y a b; unfold rowSize; omega
  have sy : (pairOf fwd (startS B g a b) y).1.toNat ≤ rowSize B x y a b := by
    cases fwd
    · show (B y a).toNat ≤ rowSize B x y a b; unfold rowSize; omega
    · show (B b y).toNat ≤ rowSize B x y a b; unfold rowSize; omega
  have := L _ sx; have := L _ sy
  unfold phiS walkFuel
  omega

end QuiverMutation.TLP
