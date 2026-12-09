import QuiverMutation.SkewUG.NullCompS

/-!
# Shears on an affine component (SKEWAFF)

On `AffDataS R e δ0` (`δ0` primitive, Bézout vector `c0`):
* `descW_isSome_iff`, `descW_sound`: the recorded descent agrees with `descG` and its letters reduce the
  vector to a simple root;
* **`shearOf_spec`**: the shear word found for node `a` acts on roots as `z ↦ z - k ⟨e_a^∨, z⟩ δ0`, `1 ≤ k ≤ K`;
* `shearOf_isSome`: the search succeeds (root strings have period `≤ K`, `period_le`; descents in the box
  `(k+1) δ0` are shorter than `Fk m k`, `descent_length_box`);
* `play_shear`, `play_shear_rev`, `play_spowW`: shear words shift functionals by multiples of the row `r_a`;
* `powTot_eq`, `spowTot_eq`, `prefixTot_eq`: the closed forms are accepted on shear words.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

variable {m : ℕ} {R : Matrix (Fin m) (Fin m) ℤ} {e δ0 c0 : Fin m → ℤ}

/-! ### The recorded descent -/

lemma find_simple_iff (x : Fin m → ℤ) :
    ((List.finRange m).find? fun i => decide (x = UGFinite.e i)).isSome ↔ isSimp x = true := by
  rw [isSimp_iff, List.find?_isSome]
  simp

lemma descW_isSome_iff : ∀ (f : ℕ) (x : Fin m → ℤ), (descW R f x).isSome ↔ (descG R f x).1 = some true := by
  intro f
  induction f with
  | zero =>
    intro x
    simp only [descW, descG, Option.isSome_map]
    rw [find_simple_iff]
    split_ifs <;> simp_all
  | succ f ih =>
    intro x
    simp only [descW, descG]
    by_cases hs : isSimp x = true
    · rw [if_pos hs]
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 ((find_simple_iff x).2 hs)
      rw [hi]; simp
    · rw [if_neg hs]
      have hn : (List.finRange m).find? (fun i => decide (x = UGFinite.e i)) = none := by
        rcases h' : (List.finRange m).find? (fun i => decide (x = UGFinite.e i)) with _ | i
        · rfl
        · exfalso; exact hs ((find_simple_iff x).1 (by rw [h']; rfl))
      rw [hn]
      simp only
      rcases hfp : firstPos R x with _ | j
      · simp
      · simp only [Option.isSome_map]; exact ih _

lemma descW_sound (h : SGCM R e) : ∀ (f : ℕ) (x : Fin m → ℤ) (l : List (Fin m)) (i : Fin m),
    descW R f x = some (l, i) → rrW R l.reverse x = UGFinite.e i := by
  intro f
  induction f with
  | zero =>
    intro x l i hx
    simp only [descW] at hx
    obtain ⟨j, hj, hji⟩ := Option.map_eq_some_iff.1 hx
    simp only [Prod.mk.injEq] at hji
    obtain ⟨rfl, rfl⟩ := hji
    have := List.find?_some hj
    simpa using this
  | succ f ih =>
    intro x l i hx
    simp only [descW] at hx
    split at hx
    · rename_i j hj
      simp only [Option.some.injEq, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have := List.find?_some hj
      simpa using this
    · split at hx
      · simp at hx
      · rename_i j _
        obtain ⟨r, hr, hrl⟩ := Option.map_eq_some_iff.1 hx
        simp only [Prod.mk.injEq] at hrl
        obtain ⟨rfl, rfl⟩ := hrl
        have := ih _ r.1 r.2 hr
        rw [List.reverse_cons, rrW_append]
        exact this

/-! ### The shear word -/

lemma sv_e (h : SGCM R e) (a : Fin m) (z : Fin m → ℤ) : sv R e (UGFinite.e a) z = rr R a z := by
  have := sv_word h [] a z
  simpa using this

lemma cop_e (h : SGCM R e) (a : Fin m) (z : Fin m → ℤ) : cop R e (UGFinite.e a) z = pairC R z a := by
  have := cop_word h [] a z
  simpa [pairC] using this

/-- **The shear word.** -/
theorem shearOf_spec (hA : AffDataS R e δ0) {a : Fin m} {k : ℕ} {W : List (Fin m)}
    (hs : shearOf R δ0 a = some (k, W)) :
    1 ≤ k ∧ k ≤ Kper m ∧ ∀ z, rrW R W z = z - ((k : ℤ) * pairC R z a) • δ0 := by
  have h := hA.sgcm
  unfold shearOf at hs
  obtain ⟨k0, hk0, hk⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨r, hr, hrk⟩ := Option.map_eq_some_iff.1 hk
  simp only [Prod.mk.injEq] at hrk
  obtain ⟨rfl, rfl⟩ := hrk
  rw [List.mem_range] at hk0
  refine ⟨by omega, by omega, fun z => ?_⟩
  have hd := descW_sound h _ _ r.1 r.2 hr
  set u := UGFinite.e a + ((k0 + 1 : ℕ) : ℤ) • δ0
  have hu : u = rrW R r.1 (UGFinite.e r.2) := by
    rw [← hd, rrW_reverse' h]
  have e1 : rrW R (a :: (r.1 ++ [r.2] ++ r.1.reverse)) z = sv R e (UGFinite.e a) (sv R e u z) := by
    rw [hu, sv_word h, sv_e h, rrW_cons, rrW_append, rrW_append]
    rfl
  rw [e1, shearS hA (IsRR.simple a), cop_e h]

lemma descW_box (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) {u : Fin m → ℤ} (hu : IsRR R u)
    (hu0 : ∀ k, 0 ≤ u k) {k : ℕ} (hbox : ∀ i, u i ≤ (k : ℤ) * δ0 i) :
    (descW R ((k + 1) * (m + 1) ^ 10) u).isSome := by
  rw [descW_isSome_iff]
  rcases descG_greedy hA.sgcm ((k + 1) * (m + 1) ^ 10) u hu hu0 with h1 | ⟨-, xs, js, h0, hg, -⟩
  · exact h1
  · exfalso
    have := descent_length_box hA hc k hg (h0 ▸ hu) (h0 ▸ hu0) (fun i => by rw [h0]; exact hbox i)
    simp only [Fintype.card_fin] at this
    exact absurd this (Nat.not_succ_le_self _)

/-- **The shear search succeeds.** -/
theorem shearOf_isSome (hA : AffDataS R e δ0) (hc : ∑ a, c0 a * δ0 a = 1) (a : Fin m) :
    (shearOf R δ0 a).isSome := by
  obtain ⟨p, hp0, hp⟩ := root_string_periodS hA hc (IsRR.simple (C := R) a)
  have hple := period_le hA hc (IsRR.simple (C := R) a) hp0 hp
  simp only [Fintype.card_fin] at hple
  unfold shearOf
  rw [List.findSome?_isSome_iff]
  have hK : ((Kper m : ℕ) : ℤ) = 4 * ((m : ℤ) + 1) ^ 10 := by unfold Kper; push_cast; ring
  refine ⟨(p - 1).toNat, List.mem_range.2 (by omega), ?_⟩
  rw [Option.isSome_map]
  have hpk : (((p - 1).toNat + 1 : ℕ) : ℤ) = p := by omega
  rw [hpk]
  have hur : IsRR R (UGFinite.e a + p • δ0) := (hp p).2 dvd_rfl
  have hu0 : ∀ k, 0 ≤ (UGFinite.e a + p • δ0) k := fun k => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := e_nonneg a k; have := hA.pos k; nlinarith
  have hbox : ∀ i, (UGFinite.e a + p • δ0) i ≤ (((p - 1).toNat + 2 : ℕ) : ℤ) * δ0 i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have : UGFinite.e a i ≤ δ0 i := by
      rw [e_apply]; split_ifs
      · exact hA.pos i
      · exact (hA.pos i).le
    push_cast
    rw [show ((p - 1).toNat : ℤ) = p - 1 by omega]
    nlinarith
  have := descW_box hA hc hur hu0 hbox
  unfold Fk
  convert this using 2

/-! ### Shifts of functionals -/

lemma pairC_e (a j : Fin m) : pairC R (UGFinite.e j) a = R a j := by
  simp only [pairC]; exact sum_C_e a j

/-- A shear word shifts a functional by a multiple of the row `r_a`. -/
lemma play_shear {W : List (Fin m)} {a : Fin m} {k : ℤ}
    (hW : ∀ z, rrW R W z = z - (k * pairC R z a) • δ0) (q : Fin m → ℤ) :
    playG R.transpose q W = fun j => q j - k * R a j * evG q δ0 := by
  funext j
  rw [← evG_e (playG R.transpose q W) j, evG_playGS, hW, evG_sub, evG_smul, evG_e, pairC_e]
  simp only [smul_eq_mul]

lemma rrW_shear_rev (hA : AffDataS R e δ0) {W : List (Fin m)} {a : Fin m} {k : ℤ}
    (hW : ∀ z, rrW R W z = z - (k * pairC R z a) • δ0) (z : Fin m → ℤ) :
    rrW R W.reverse z = z + (k * pairC R z a) • δ0 := by
  have h := hA.sgcm
  have hnull : pairC R δ0 a = 0 := hA.null a
  have e1 : rrW R W (z + (k * pairC R z a) • δ0) = z := by
    rw [hW]
    have : pairC R (z + (k * pairC R z a) • δ0) a = pairC R z a := by
      simp only [pairC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [show (∑ j, R a j * (k * (∑ l, R a l * z l) * δ0 j)) = k * (∑ l, R a l * z l) * pairC R δ0 a by
        simp only [pairC, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hnull]
      ring
    rw [this]; abel
  conv_lhs => rw [← e1]
  exact rrW_reverse h W _

lemma play_shear_rev (hA : AffDataS R e δ0) {W : List (Fin m)} {a : Fin m} {k : ℤ}
    (hW : ∀ z, rrW R W z = z - (k * pairC R z a) • δ0) (q : Fin m → ℤ) :
    playG R.transpose q W.reverse = fun j => q j + k * R a j * evG q δ0 := by
  funext j
  rw [← evG_e (playG R.transpose q W.reverse) j, evG_playGS, rrW_shear_rev hA hW, evG_add, evG_smul, evG_e,
    pairC_e]
  simp only [smul_eq_mul]

lemma evG_fadd (q q' : Fin m → ℤ) (z : Fin m → ℤ) : evG (q + q') z = evG q z + evG q' z := by
  simp only [evG, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma evG_fsmul (c : ℤ) (q : Fin m → ℤ) (z : Fin m → ℤ) : evG (c • q) z = c * evG q z := by
  simp only [evG, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma evG_row (hA : AffDataS R e δ0) (a : Fin m) : evG (fun j => R a j) δ0 = 0 := by
  have := hA.null a
  simp only [evG, smul_eq_mul]
  rw [← this]; exact Finset.sum_congr rfl fun j _ => by ring

/-- `powTot` is accepted on shear words and computes the power. -/
lemma powTot_eq (hA : AffDataS R e δ0) {W : List (Fin m)} {a : Fin m} {k : ℤ} {sg : ℤ}
    (hW : ∀ q : Fin m → ℤ, playG R.transpose q W = fun j => q j + sg * k * R a j * evG q δ0)
    (n : ℕ) (q : Fin m → ℤ) :
    powTot R W n q = some (regG R.transpose q (repW W n), playG R.transpose q (repW W n)) := by
  have hS : playG R.transpose (playG R.transpose q W - q) W = playG R.transpose q W - q := by
    rw [hW (playG R.transpose q W - q)]
    funext j
    have hl : evG (playG R.transpose q W - q) δ0 = 0 := by
      rw [hW q]
      have : (fun j => q j + sg * k * R a j * evG q δ0) - q = (sg * k * evG q δ0) • fun j => R a j := by
        funext j; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [this, evG_fsmul, evG_row hA, mul_zero]
    rw [hl]; ring
  unfold powTot
  dsimp only
  rw [if_pos hS]
  have hq : playG R.transpose q W = q + (playG R.transpose q W - q) := by abel
  obtain ⟨h1, h2⟩ := repW_closed R.transpose W hS n q hq
  rw [h1, h2]

/-- Shear words: the signed power is accepted and computed. -/
lemma spowTot_eq (hA : AffDataS R e δ0) {W : List (Fin m)} {a : Fin m} {k : ℤ}
    (hW : ∀ z, rrW R W z = z - (k * pairC R z a) • δ0) (s : ℤ) (q : Fin m → ℤ) :
    spowTot R W s q = some (regG R.transpose q (spowW W s), playG R.transpose q (spowW W s)) := by
  unfold spowTot spowW
  split_ifs
  · exact powTot_eq hA (sg := -1) (fun q => by rw [play_shear hW]; funext j; ring) _ q
  · exact powTot_eq hA (sg := 1) (fun q => by rw [play_shear_rev hA hW]; funext j; ring) _ q

/-- The play of a signed power of a shear word. -/
lemma play_spowW (hA : AffDataS R e δ0) {W : List (Fin m)} {a : Fin m} {k : ℤ}
    (hW : ∀ z, rrW R W z = z - (k * pairC R z a) • δ0) (s : ℤ) (q : Fin m → ℤ) :
    playG R.transpose q (spowW W s) = fun j => q j - s * k * R a j * evG q δ0 := by
  have hpow : ∀ (W' : List (Fin m)) (sg : ℤ), (∀ q : Fin m → ℤ,
      playG R.transpose q W' = fun j => q j + sg * k * R a j * evG q δ0) →
      ∀ (n : ℕ) (q : Fin m → ℤ), playG R.transpose q (repW W' n) = fun j => q j + n * sg * k * R a j * evG q δ0 := by
    intro W' sg hW' n
    induction n with
    | zero => intro q; funext j; simp [repW]
    | succ n ih =>
      intro q
      simp only [repW]
      rw [playG_append, hW' q, ih]
      funext j
      have hl : evG (fun j => q j + sg * k * R a j * evG q δ0) δ0 = evG q δ0 := by
        have : (fun j => q j + sg * k * R a j * evG q δ0) = q + (sg * k * evG q δ0) • fun j => R a j := by
          funext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this, evG_fadd, evG_fsmul, evG_row hA, mul_zero, add_zero]
      rw [hl]; push_cast; ring
  unfold spowW
  split_ifs with hs
  · rw [hpow W (-1) (fun q => by rw [play_shear hW]; funext j; ring)]
    funext j; rw [show ((s.toNat : ℕ) : ℤ) = s by omega]; ring
  · rw [hpow W.reverse 1 (fun q => by rw [play_shear_rev hA hW]; funext j; ring)]
    funext j; rw [show (((-s).toNat : ℕ) : ℤ) = -s by omega]; ring

end SkewUG

end QuiverMutation
