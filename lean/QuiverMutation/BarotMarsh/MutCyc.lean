import QuiverMutation.BarotMarsh.MutRel

/-!
# Barot–Marsh: the elements `t_i` satisfy the cycle relations of `W(μ_k B)` ([BM, Prop. 5.2])

Let `B` be skew-symmetric and 2-finite, `B' = μ_k B`, `x` satisfying the relations of `W(B)` and
`t = tGen B k x`. For a chordless cycle `C'` of `B'` (weights one) we show `r'(C')² = e` (`tGen_r3`), following
[BM, Lemma 2.5, Prop. 5.2]:
* `k` on `C'` (`r3_on`, cases (b)(i) and (j)): rotated so that `k` is last; for a triangle `r'` is conjugate to
  `x_q x_p` with `b_qp = 0`; for longer cycles `C'` minus `k` is a chordless cycle `C` of `B` and
  `r'(C') = x_k r(C) x_k`;
* `k` off `C'` with at most one neighbour on it (`r3_few`, cases (k), (l)): `C'` is a chordless cycle of `B`, and
  `r'(C') = r(C')` or `x_k r(C') x_k`;
* `k` off `C'` with two neighbours (`r3_two`, case (i)): by [BM, Lemma 2.4] (`two_nbrs`) they are adjacent;
  inserting `k` between them gives a chordless cycle `C` of `B` with `r'(C') = r(C)`.
The relation for every rotation follows from one rotation by [BM, Lemma 4.1] (`rot_all`).
-/

namespace QuiverMutation

namespace BarotMarsh

open FiniteType

variable {n : ℕ}

/-! ### Building periodic cycles from their first period -/

lemma add_mod_eq {a e N : ℕ} (he : e < N) :
    (a + e) % N = if a % N + e < N then a % N + e else a % N + e - N := by
  have hN : 0 < N := by omega
  have hr := Nat.mod_lt a hN
  rw [Nat.add_mod, Nat.mod_eq_of_lt he]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have e1 : (a % N + e) % N = (a % N + e - N) % N := by
      rw [← Nat.add_mod_right (a % N + e - N) N]; congr 1; omega
    rw [e1, Nat.mod_eq_of_lt (by omega)]

/-- A chordless cycle given by its first period `h 0, …, h (N-1)`. -/
lemma pcyc_mk {M : Mat n} (hM : IsSkew M) {N : ℕ} (h : ℕ → Fin n) (h3 : 3 ≤ N)
    (hinj : ∀ a b, a < b → b < N → h a ≠ h b)
    (hfwd : ∀ a, a + 1 < N → M (h a) (h (a + 1)) = 1) (hlast : M (h (N - 1)) (h 0) = 1)
    (hchord : ∀ a b, a + 2 ≤ b → b < N → ¬ (a = 0 ∧ b = N - 1) → M (h a) (h b) = 0) :
    PCyc M N (fun s => h (s % N)) := by
  have hN : 0 < N := by omega
  refine ⟨fun t => by simp [Nat.add_mod_right], h3, fun a e he1 he2 => ?_, fun t => ?_, fun a e he1 he2 => ?_⟩
  · show h ((a + e) % N) ≠ h (a % N)
    have hr := Nat.mod_lt a hN
    rw [add_mod_eq he2]
    split_ifs with hh
    · exact (hinj _ _ (by omega) hh).symm
    · exact hinj _ _ (by omega) hr
  · show M (h (t % N)) (h ((t + 1) % N)) = 1
    have hr := Nat.mod_lt t hN
    rw [add_mod_eq (show 1 < N by omega)]
    split_ifs with hh
    · exact hfwd _ hh
    · rw [show t % N + 1 - N = 0 by omega, show t % N = N - 1 by omega]; exact hlast
  · show M (h (a % N)) (h ((a + e) % N)) = 0
    have hr := Nat.mod_lt a hN
    rw [add_mod_eq (show e < N by omega)]
    split_ifs with hh
    · exact hchord _ _ (by omega) hh (by omega)
    · rw [hM, hchord _ _ (by omega) hr (by omega), neg_zero]

variable {G : Type*} [Group G] {B : Mat n} {k : Fin n} {x : Fin n → G}

/-! ### `k` off the cycle, at most one neighbour (cases (k), (l)) -/

lemma pcyc_of_few (hB : IsSkew B) {d : ℕ} {g : ℕ → Fin n} (hc : PCyc (mutate k B) d g) (hk : ∀ t, g t ≠ k)
    (hfew : ∀ a b, g a ≠ g b → B k (g a) = 0 ∨ B k (g b) = 0) : PCyc B d g := by
  have h3 := hc.three
  refine ⟨hc.per, h3, hc.inj, fun t => ?_, fun a e he1 he2 => ?_⟩
  · rw [← mutate_apply_of_nonadj hB (hk t) (hk (t + 1)) (hfew _ _ (hc.inj t 1 (by omega) (by omega)).symm)]
    exact hc.fwd t
  · rw [← mutate_apply_of_nonadj hB (hk a) (hk (a + e)) (hfew _ _ (hc.inj a e (by omega) (by omega)).symm)]
    exact hc.chord a e he1 he2

lemma r3_few (hB : IsSkew B) (hx : IsRep B x) {d : ℕ} {g : ℕ → Fin n} (hc : PCyc (mutate k B) d g)
    (hk : ∀ t, g t ≠ k) (hfew : ∀ a b, g a ≠ g b → B k (g a) = 0 ∨ B k (g b) = 0) :
    cycleWord (tGen B k x) (fun i : Fin d => g i) ^ 2 = 1 := by
  have hcB := pcyc_of_few hB hc hk hfew
  have hr := hx.r3 d _ (isCycle1_of_pcyc hB hcB)
  by_cases hex : ∃ s, 0 < B (g s) k
  · obtain ⟨s0, hs0⟩ := hex
    have hk0 : B k (g s0) ≠ 0 := by rw [hB]; omega
    have hall : ∀ i : Fin d, tGen B k x (g i) = x k * x (g i) * (x k)⁻¹ := by
      intro i
      rw [inv_of_sq (hx.r1 k)]
      by_cases hgi : g i = g s0
      · rw [hgi, tGen_pos hs0]
      · have h0 : B k (g i) = 0 := (hfew i s0 hgi).resolve_right hk0
        exact tGen_eq_conj_of_nonadj hB hx (by rw [hB, h0, neg_zero])
    rw [cycleWord_congr (y := fun j => x k * x j * (x k)⁻¹) (fun i => hall i), cycleWord_conj, conj_pow, hr]
    group
  · push Not at hex
    rwa [cycleWord_congr (y := x) (fun i => tGen_nonpos (not_lt.2 (hex i)))]

/-! ### `k` on the cycle (cases (b)(i), (j)) -/

/-- The cycle `g 0, …, g (m+1)` of `μ_k B` with `g (m+1) = k`. -/
lemma r3_on (hB : IsSkew B) (h2 : TwoFinite B) (hx : IsRep B x) {m : ℕ} {g : ℕ → Fin n}
    (hc : PCyc (mutate k B) (m + 2) g) (hgk : g (m + 1) = k) :
    cycleWord (tGen B k x) (fun i : Fin (m + 2) => g i) ^ 2 = 1 := by
  have h3 := hc.three
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  have hb := h2.abs_le
  have hne : ∀ r, r < m + 1 → g r ≠ k := fun r hr => by
    rw [← hgk]; exact hc.ne (by omega) (by omega) (by omega)
  -- the arrows at `k` in `μ_k B` and in `B`
  have hq' : mutate k B k (g 0) = 1 := by
    have := hc.fwd (m + 1); rwa [hgk, show m + 1 + 1 = 0 + (m + 2) by omega, hc.per] at this
  have hp' : mutate k B (g m) k = 1 := by have := hc.fwd m; rwa [hgk] at this
  have hmid' : ∀ r, 1 ≤ r → r + 2 ≤ m + 1 → mutate k B k (g r) = 0 := fun r h1 h2' => by
    have := hc.chord' hB' (a := m + 1) (b := r) (by omega) (by omega) (by omega) (by omega) (by omega)
    rwa [hgk] at this
  have hq : B (g 0) k = 1 := by
    have := mut_col B (g 0) k; rw [hB', hq'] at this; omega
  have hkq : B k (g 0) = -1 := by rw [hB, hq]
  have hp : B (g m) k = -1 := by have := mut_col B (g m) k; rw [hp'] at this; omega
  have hkp : B k (g m) = 1 := by rw [hB, hp]; norm_num
  have hmid : ∀ r, 1 ≤ r → r + 2 ≤ m + 1 → B k (g r) = 0 := fun r h1 h2' => by
    have := mut_row B k (g r); rw [hmid' r h1 h2'] at this; omega
  have htk : tGen B k x k = x k := tGen_k hB
  have htq : tGen B k x (g 0) = x k * x (g 0) * x k := tGen_pos (by rw [hq]; norm_num)
  have htp : tGen B k x (g m) = x (g m) := tGen_nonpos (by rw [hp]; norm_num)
  have htmid : ∀ r, 1 ≤ r → r + 2 ≤ m + 1 → tGen B k x (g r) = x (g r) := fun r h1 h2' =>
    tGen_nonpos (by rw [hB, hmid r h1 h2']; norm_num)
  have hbr : x (g m) * x k * x (g m) = x k * x (g m) * x k :=
    hx.braid (hne m (by omega)) (by rw [hp]; norm_num)
  have hxk := hx.r1 k
  have hxp := hx.r1 (g m)
  -- `q → k → p` in `B`, so `b'_qp = b_qp + 1`
  have hcorner : mutate k B (g 0) (g m) = B (g 0) (g m) + 1 := by
    rw [mutate_corner (hne 0 (by omega)) (hne m (by omega)) (by rw [hq]; norm_num) (by rw [hkp]; norm_num),
      hq, hkp]; norm_num
  rw [cycleWord_eq _ (tGen_sq hx), hgk, htk, show (0 : ℕ) = ((0 : ℕ) : ℕ) from rfl]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- the triangle `q → p → k → q` of `μ_k B`: `b_qp = 0`
    obtain rfl : m = 1 := by omega
    have hqp : B (g 0) (g 1) = 0 := by have := hc.fwd 0; rw [hcorner] at this; omega
    have hc2 := hx.comm hqp
    have hr2 : (x (g 0) * x (g 1)) ^ 2 = 1 := sq_of_comm (hx.r1 _) (hx.r1 _) hc2
    simp only [prodUp_succ, prodUp_zero, one_mul, show 1 + 0 = 1 from rfl]
    rw [htq, htp]
    have e : x k * x (g 0) * x k * x (g 1) * x k * (x (g 1))⁻¹ = x k * (x (g 0) * x (g 1)) * (x k)⁻¹ := by
      rw [inv_of_sq hxp, inv_of_sq hxk]
      calc x k * x (g 0) * x k * x (g 1) * x k * x (g 1)
          = x k * x (g 0) * (x k * (x (g 1) * x k * x (g 1))) := by group
        _ = x k * x (g 0) * (x k * (x k * x (g 1) * x k)) := by rw [hbr]
        _ = x k * x (g 0) * ((x k * x k) * x (g 1) * x k) := by group
        _ = x k * (x (g 0) * x (g 1)) * x k := by rw [hxk]; group
    rw [e, conj_pow, hr2]; group
  · -- `C'` minus `k` is a chordless cycle of `B`
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hu : PCyc B (j + 3) (fun s => g (s % (j + 3))) := by
      refine pcyc_mk hB g (by omega) (fun a b hab hb => hc.ne (by omega) (by omega) (by omega))
        (fun a ha => ?_) ?_ (fun a b hab hb hn => ?_)
      · rw [← mutate_apply_of_nonadj hB (hne a (by omega)) (hne (a + 1) (by omega)) ?_]
        · exact hc.fwd a
        · rcases Nat.eq_zero_or_pos a with h0 | h0
          · right; exact hmid _ (by omega) (by omega)
          · left; exact hmid _ (by omega) (by omega)
      · rw [show j + 3 - 1 = j + 2 by omega, hB]
        have := hc.chord' hB' (a := 0) (b := j + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [hcorner] at this; omega
      · rw [← mutate_apply_of_nonadj hB (hne a (by omega)) (hne b (by omega)) ?_]
        · exact hc.chord' hB' (by omega) (by omega) (by omega) (by omega) (by omega)
        · rcases Nat.eq_zero_or_pos a with h0 | h0
          · right; exact hmid _ (by omega) (by omega)
          · left; exact hmid _ (by omega) (by omega)
    have hr := hx.r3 _ _ (isCycle1_of_pcyc hB hu)
    rw [show j + 3 = (j + 1) + 2 by omega,
      cycleWord_eq _ hx.r1 (j + 1) (fun s => g (s % (j + 1 + 2)))] at hr
    simp only [Nat.zero_mod] at hr
    set V := prodUp (fun t => x (g t)) 1 (j + 1)
    have hV : prodUp (fun t => x (g (t % (j + 1 + 2)))) 1 (j + 1) = V :=
      prodUp_congr fun t ht => by rw [Nat.mod_eq_of_lt (by omega)]
    rw [hV, Nat.mod_eq_of_lt (show j + 1 + 1 < j + 1 + 2 by omega)] at hr
    have hT : prodUp (fun t => tGen B k x (g t)) 1 (j + 2) = V * x (g (j + 2)) := by
      rw [prodUp_succ, show 1 + (j + 1) = j + 2 by omega, htp]
      congr 1
      exact prodUp_congr fun t ht => htmid _ (by omega) (by omega)
    have hcomm : Commute (x k) V := commute_prodUp fun t ht => hx.comm (hmid _ (by omega) (by omega))
    rw [hT, htq]
    have e : x k * x (g 0) * x k * (V * x (g (j + 2))) * x k * (V * x (g (j + 2)))⁻¹ =
        x k * (x (g 0) * V * x (g (j + 1 + 1)) * V⁻¹) * (x k)⁻¹ := by
      rw [inv_of_sq hxk, _root_.mul_inv_rev, inv_of_sq hxp]
      have e1 : x k * x (g 0) * x k * (V * x (g (j + 2))) * x k * (x (g (j + 2)) * V⁻¹) =
          x k * x (g 0) * (x k * V) * (x (g (j + 2)) * x k * x (g (j + 2))) * V⁻¹ := by group
      rw [e1, hbr, hcomm.eq]
      have e2 : x k * x (g 0) * (V * x k) * (x k * x (g (j + 2)) * x k) * V⁻¹ =
          x k * x (g 0) * V * (x k * x k) * x (g (j + 2)) * (x k * V⁻¹) := by group
      rw [e2, hxk, (hcomm.inv_right).eq]
      group
    rw [e, conj_pow, hr]; group

/-! ### `k` off the cycle with two neighbours (case (i)) -/

/-- The cycle `g 0, …, g (m+1)` of `μ_k B` avoiding `k`, with `g 0 → k → g (m+1)` in `μ_k B` and no other
neighbour of `k`. -/
lemma r3_two (hB : IsSkew B) (hx : IsRep B x) {m : ℕ} {g : ℕ → Fin n}
    (hc : PCyc (mutate k B) (m + 2) g) (hk : ∀ t, g t ≠ k) (h0 : mutate k B (g 0) k = 1)
    (hl : mutate k B k (g (m + 1)) = 1) (hmid' : ∀ r, 0 < r → r < m + 1 → mutate k B k (g r) = 0) :
    cycleWord (tGen B k x) (fun i : Fin (m + 2) => g i) ^ 2 = 1 := by
  have h3 := hc.three
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  -- the arrows at `k` in `B`
  have hg0 : B (g 0) k = -1 := by have := mut_col B (g 0) k; rw [h0] at this; omega
  have hk0 : B k (g 0) = 1 := by rw [hB, hg0]; norm_num
  have hgl : B (g (m + 1)) k = 1 := by
    have := mut_col B (g (m + 1)) k; rw [hB', hl] at this; omega
  have hmid : ∀ r, 0 < r → r < m + 1 → B k (g r) = 0 := fun r h1 h2' => by
    have := mut_row B k (g r); rw [hmid' r h1 h2'] at this; omega
  have hmid2 : ∀ r, 0 < r → r < m + 1 → B (g r) k = 0 := fun r h1 h2' => by
    rw [hB, hmid r h1 h2', neg_zero]
  -- `c → k → g 0` in `B` with `c = g (m+1)`, so `b'_{c, g 0} = b_{c, g 0} + 1`
  have hcorner : mutate k B (g (m + 1)) (g 0) = B (g (m + 1)) (g 0) + 1 := by
    rw [mutate_corner (hk _) (hk _) (by rw [hgl]; norm_num) (by rw [hk0]; norm_num), hgl, hk0]; norm_num
  have hcl : B (g (m + 1)) (g 0) = 0 := by
    have := hc.fwd_last; rw [show m + 2 - 1 = m + 1 by omega, hcorner] at this; omega
  -- the cycle `g 0, …, g (m+1), k` of `B`
  set h : ℕ → Fin n := fun r => if r = m + 2 then k else g r with hh
  have hhg : ∀ r, r < m + 2 → h r = g r := fun r hr => by simp [hh]; omega
  have hhk : h (m + 2) = k := by simp [hh]
  have hu : PCyc B (m + 3) (fun s => h (s % (m + 3))) := by
    refine pcyc_mk hB h (by omega) (fun a b hab hb => ?_) (fun a ha => ?_) ?_ (fun a b hab hb hn => ?_)
    · rw [hhg a (by omega)]
      rcases Nat.lt_or_ge b (m + 2) with hb2 | hb2
      · rw [hhg b hb2]; exact hc.ne (by omega) hb2 (by omega)
      · rw [show b = m + 2 by omega, hhk]; exact hk a
    · rcases Nat.lt_or_ge (a + 1) (m + 2) with ha2 | ha2
      · rw [hhg a (by omega), hhg (a + 1) ha2,
          ← mutate_apply_of_nonadj hB (hk a) (hk (a + 1)) ?_]
        · exact hc.fwd a
        · rcases Nat.eq_zero_or_pos a with h0 | h0
          · right; exact hmid _ (by omega) (by omega)
          · left; exact hmid _ (by omega) (by omega)
      · rw [show a + 1 = m + 2 by omega, hhk, hhg a (by omega), show a = m + 1 by omega]; exact hgl
    · rw [show m + 3 - 1 = m + 2 by omega, hhk, hhg 0 (by omega)]; exact hk0
    · rcases Nat.lt_or_ge b (m + 2) with hb2 | hb2
      · rw [hhg a (by omega), hhg b hb2]
        by_cases hab' : a = 0 ∧ b = m + 1
        · obtain ⟨rfl, rfl⟩ := hab'; rw [hB, hcl, neg_zero]
        · rw [← mutate_apply_of_nonadj hB (hk a) (hk b) ?_]
          · exact hc.chord' hB' (by omega) (by omega) (by omega) (by omega) (by omega)
          · rcases Nat.eq_zero_or_pos a with h0 | h0
            · right; exact hmid _ (by omega) (by omega)
            · left; exact hmid _ (by omega) (by omega)
      · rw [show b = m + 2 by omega, hhk, hhg a (by omega)]
        exact hmid2 a (by omega) (by omega)
  have hr := hx.r3 _ _ (isCycle1_of_pcyc hB hu)
  rw [show m + 3 = (m + 1) + 2 by omega,
    cycleWord_eq _ hx.r1 (m + 1) (fun s => h (s % (m + 1 + 2)))] at hr
  simp only [Nat.zero_mod, hhg 0 (by omega : 0 < m + 2)] at hr
  rw [Nat.mod_eq_of_lt (show m + 1 + 1 < m + 1 + 2 by omega), show m + 1 + 1 = m + 2 by omega, hhk] at hr
  set V := prodUp (fun t => x (g t)) 1 m
  have hU : prodUp (fun t => x (h (t % (m + 1 + 2)))) 1 (m + 1) = V * x (g (m + 1)) := by
    rw [prodUp_succ, show 1 + m = m + 1 by omega, Nat.mod_eq_of_lt (by omega), hhg _ (by omega)]
    congr 1
    exact prodUp_congr fun t ht => by rw [Nat.mod_eq_of_lt (by omega), hhg _ (by omega)]
  rw [hU] at hr
  -- the `t`-word
  have ht0 : tGen B k x (g 0) = x (g 0) := tGen_nonpos (by rw [hg0]; norm_num)
  have htl : tGen B k x (g (m + 1)) = x k * x (g (m + 1)) * x k := tGen_pos (by rw [hgl]; norm_num)
  have hT : prodUp (fun t => tGen B k x (g t)) 1 m = V :=
    prodUp_congr fun t ht => tGen_nonpos (by rw [hmid2 _ (by omega) (by omega)]; norm_num)
  rw [cycleWord_eq _ (tGen_sq hx), hT, ht0, htl]
  have hbr : x (g (m + 1)) * x k * x (g (m + 1)) = x k * x (g (m + 1)) * x k :=
    hx.braid (hk _) (by rw [hgl]; norm_num)
  have e : x (g 0) * V * (x k * x (g (m + 1)) * x k) * V⁻¹ =
      x (g 0) * (V * x (g (m + 1))) * x k * (V * x (g (m + 1)))⁻¹ := by
    rw [_root_.mul_inv_rev, inv_of_sq (hx.r1 _), ← hbr]; group
  rw [e]; exact hr

/-! ### All cycles -/

/-- **(R3) for the `t_i`** ([BM, Prop. 5.2]): the `t_i` satisfy the cycle relations of `W(μ_k B)`. -/
lemma tGen_r3 (hB : IsSkew B) (h2 : TwoFinite B) (hx : IsRep B x) (ℓ : ℕ) (w : Fin ℓ → Fin n)
    (hw : IsCycle1 (mutate k B) w) : cycleWord (tGen B k x) w ^ 2 = 1 := by
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  have h2' : TwoFinite (mutate k B) := h2.mutate k
  have h3 := hw.1.three
  have hℓ : 0 < ℓ := by omega
  set g := ext w hℓ with hgdef
  have hc : PCyc (mutate k B) ℓ g := pcyc_of_isCycle1 hw
  have hwg : w = fun i : Fin ℓ => g i := funext fun i => (ext_fin w hℓ i).symm
  rw [hwg]
  have r1' := tGen_sq hx (k := k)
  have r2' : ∀ i j, i ≠ j → (tGen B k x i * tGen B k x j) ^ mB (mutate k B) i j = 1 :=
    fun i j hij => tGen_r2 hB h2 hx hij
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  by_cases hon : ∃ p, p < m + 2 ∧ g p = k
  · obtain ⟨p, hp, hgp⟩ := hon
    apply rot_all hB' r1' r2' hc (p + 1)
    apply r3_on hB h2 hx (hc.shift (p + 1))
    show g (m + 1 + (p + 1)) = k
    rw [show m + 1 + (p + 1) = p + (m + 2) by omega, hc.per, hgp]
  push Not at hon
  have hk : ∀ t, g t ≠ k := fun t => by rw [← hc.mod]; exact hon _ (Nat.mod_lt _ (by omega))
  by_cases htwo : ∃ a b, a < m + 2 ∧ b < m + 2 ∧ a ≠ b ∧ mutate k B k (g a) ≠ 0 ∧ mutate k B k (g b) ≠ 0
  · obtain ⟨a, b, ha, hb, hab, hna, hnb⟩ := htwo
    obtain ⟨s, hs1, hs2, hs3⟩ := two_nbrs hB' h2' hc hk ha hb hab hna hnb
    apply rot_all hB' r1' r2' hc (s + 1)
    refine r3_two hB hx (hc.shift (s + 1)) (fun t => hk _) (by simpa using hs2) ?_ ?_
    · show mutate k B k (g (m + 1 + (s + 1))) = 1
      rw [show m + 1 + (s + 1) = s + (m + 2) by omega, hc.per]; exact hs1
    · intro r h1 h2''
      exact hs3 r h1 (by omega)
  · push Not at htwo
    refine r3_few hB hx hc hk fun a b hab => ?_
    have hmod : a % (m + 2) ≠ b % (m + 2) := fun e => hab (by rw [← hc.mod a, ← hc.mod b, e])
    by_cases hz : mutate k B k (g (a % (m + 2))) = 0
    · left; rw [← hc.mod a]; have := mut_row B k (g (a % (m + 2))); rw [hz] at this; omega
    · right
      have := htwo _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hmod hz
      rw [hc.mod] at this
      have e := mut_row B k (g b); rw [this] at e; omega

end BarotMarsh

end QuiverMutation
