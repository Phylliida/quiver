import QuiverMutation.SkewUG.FastDefS

/-!
# Soundness of the fold (SKEWAFF)

Every vector produced by `foldC` / `foldT` is obtained from the input by simple reflections, so it is a real root
iff the input is (`foldC_isRR`, `foldT_isRR`). The closed forms of `powTot` are verified at run time (constant
shift), so no hypothesis on the component is needed.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite Affine

/-! ### Linearity of plays and totals -/

section Lin

variable {m : ℕ} (N : Matrix (Fin m) (Fin m) ℤ)

lemma fireG_add (q q' : Fin m → ℤ) (i : Fin m) : fireG N (q + q') i = fireG N q i + fireG N q' i := by
  funext j; simp only [fireG, Pi.add_apply, smul_eq_mul]; ring

lemma fireG_smul (c : ℤ) (q : Fin m → ℤ) (i : Fin m) : fireG N (c • q) i = c • fireG N q i := by
  funext j; simp only [fireG, Pi.smul_apply, smul_eq_mul]; ring

lemma playG_add (w : List (Fin m)) : ∀ q q' : Fin m → ℤ, playG N (q + q') w = playG N q w + playG N q' w := by
  induction w with
  | nil => intros; rfl
  | cons i w ih => intro q q'; simp only [playG_cons]; rw [fireG_add, ih]

lemma playG_smul (w : List (Fin m)) : ∀ (c : ℤ) (q : Fin m → ℤ), playG N (c • q) w = c • playG N q w := by
  induction w with
  | nil => intros; rfl
  | cons i w ih => intro c q; simp only [playG_cons]; rw [fireG_smul, ih]

lemma regG_cons (q : Fin m → ℤ) (i : Fin m) (w : List (Fin m)) :
    regG N q (i :: w) = Pi.single i (q i) + regG N (fireG N q i) w := rfl

lemma regG_add (w : List (Fin m)) : ∀ q q' : Fin m → ℤ, regG N (q + q') w = regG N q w + regG N q' w := by
  induction w with
  | nil => intros; simp [regG]
  | cons i w ih =>
    intro q q'
    rw [regG_cons, regG_cons, regG_cons, fireG_add, ih, Pi.add_apply, Pi.single_add]; abel

lemma regG_append (w w' : List (Fin m)) : ∀ q : Fin m → ℤ,
    regG N q (w ++ w') = regG N q w + regG N (playG N q w) w' := by
  induction w with
  | nil => intro q; simp [regG]
  | cons i w ih => intro q; rw [List.cons_append, regG_cons, regG_cons, ih, playG_cons]; abel

lemma tri_succ (k : ℕ) : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  rcases k with _ | j
  · simp
  · rw [show (j + 1 + 1) * (j + 1 + 1 - 1) = (j + 1) * (j + 1 - 1) + (j + 1) * 2 by
      simp only [Nat.add_sub_cancel]; ring]
    rw [Nat.add_mul_div_right _ _ (by norm_num)]

/-- **Powers with a fixed shift.** -/
lemma repW_closed (w : List (Fin m)) {S : Fin m → ℤ} (hS : playG N S w = S) :
    ∀ (k : ℕ) (q : Fin m → ℤ), playG N q w = q + S →
      playG N q (repW w k) = q + (k : ℤ) • S ∧
      regG N q (repW w k) = (k : ℤ) • regG N q w + ((k * (k - 1) / 2 : ℕ) : ℤ) • regG N S w := by
  intro k
  induction k with
  | zero => intro q _; simp [repW, regG]
  | succ k ih =>
    intro q hq
    have hq' : playG N (q + S) w = q + S + S := by rw [playG_add, hq, hS]
    obtain ⟨h1, h2⟩ := ih (q + S) hq'
    refine ⟨?_, ?_⟩
    · simp only [repW]; rw [playG_append, hq, h1]; push_cast; module
    · simp only [repW]
      rw [regG_append, hq, h2, regG_add, tri_succ]
      push_cast; module

end Lin

/-! ### Words on a component of a vector -/

section Apply

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : Finset (Fin n))

/-- Fire the letters of `w` in order. -/
def applyC (w : List (Fin (csOf c).length)) (x : Fin n → ℤ) : Fin n → ℤ :=
  w.foldl (fun x a => rr A (gtOf c a) x) x

lemma pairC_rr (x : Fin n → ℤ) (i j : Fin n) : pairC A (rr A i x) j = pairC A x j - A j i * pairC A x i := by
  have e1 : rr A i x = x - (pairC A x i) • UGFinite.e i := rfl
  rw [e1]
  simp only [pairC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [show (∑ k, A j k * ((∑ l, A i l * x l) * UGFinite.e i k)) =
      (∑ l, A i l * x l) * ∑ k, A j k * UGFinite.e i k by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, sum_C_e]
  ring

lemma posC_rr (x : Fin n → ℤ) (a : Fin (csOf c).length) :
    posC A c (rr A (gtOf c a) x) = fireG (compR A c).transpose (posC A c x) a := by
  funext b
  simp only [posC, fireG, Matrix.transpose_apply, compR, smul_eq_mul]
  rw [pairC_rr]

lemma subTot_add (x : Fin n → ℤ) (R1 R2 : Fin (csOf c).length → ℤ) :
    subTot c (subTot c x R1) R2 = subTot c x (R1 + R2) := by
  simp only [subTot, Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

lemma rr_eq_subTot (x : Fin n → ℤ) (a : Fin (csOf c).length) :
    rr A (gtOf c a) x = subTot c x (Pi.single a (posC A c x a)) := by
  simp only [subTot, rr, posC]
  congr 1
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
  rfl

/-- **The dictionary**: firing a word on the component subtracts its fired totals and plays the positions. -/
lemma applyC_spec (w : List (Fin (csOf c).length)) : ∀ x : Fin n → ℤ,
    applyC A c w x = subTot c x (regG (compR A c).transpose (posC A c x) w) ∧
      posC A c (applyC A c w x) = playG (compR A c).transpose (posC A c x) w := by
  induction w with
  | nil => intro x; simp [applyC, subTot, regG]
  | cons a w ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (rr A (gtOf c a) x)
    have e : applyC A c (a :: w) x = applyC A c w (rr A (gtOf c a) x) := rfl
    rw [e]
    refine ⟨?_, ?_⟩
    · rw [h1, posC_rr, rr_eq_subTot A c x a, subTot_add, regG_cons]
    · rw [h2, posC_rr, playG_cons]

lemma applyC_append (w w' : List (Fin (csOf c).length)) (x : Fin n → ℤ) :
    applyC A c (w ++ w') x = applyC A c w' (applyC A c w x) := List.foldl_append

lemma isRR_applyC {d : Fin n → ℤ} (h : SGCM A d) (w : List (Fin (csOf c).length)) :
    ∀ x : Fin n → ℤ, IsRR A (applyC A c w x) ↔ IsRR A x := by
  induction w with
  | nil => intro x; rfl
  | cons a w ih =>
    intro x
    rw [show applyC A c (a :: w) x = applyC A c w (rr A (gtOf c a) x) from rfl, ih]
    exact ⟨fun hx => by have := IsRR.refl (gtOf c a) hx; rwa [rr_rr h] at this, fun hx => IsRR.refl _ hx⟩

/-- Totals of a word give a reflected vector. -/
lemma subTot_regG {d : Fin n → ℤ} (h : SGCM A d) (x : Fin n → ℤ) (w : List (Fin (csOf c).length)) :
    IsRR A (subTot c x (regG (compR A c).transpose (posC A c x) w)) ↔ IsRR A x := by
  rw [← (applyC_spec A c w x).1]; exact isRR_applyC A c h w x

end Apply

/-! ### Soundness of the pieces -/

section Pieces

variable {m : ℕ} (R : Matrix (Fin m) (Fin m) ℤ)

lemma tailT_sound : ∀ (f : ℕ) (p β : Fin m → ℤ) (T : Fin m → ℤ), tailT R f p β = some T →
    ∃ w, T = regG R.transpose p w := by
  intro f
  induction f with
  | zero =>
    intro p β T h
    simp only [tailT] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    exact ⟨[], by rw [← h]; rfl⟩
  | succ f ih =>
    intro p β T h
    simp only [tailT] at h
    split at h
    · simp only [Option.some.injEq] at h
      exact ⟨[], by rw [← h]; rfl⟩
    · rename_i j _
      obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨w, hw⟩ := ih _ _ _ hT'
      exact ⟨j :: w, by rw [regG_cons, hw]⟩

lemma powTot_sound {w : List (Fin m)} {k : ℕ} {q t q' : Fin m → ℤ} (h : powTot R w k q = some (t, q')) :
    t = regG R.transpose q (repW w k) ∧ q' = playG R.transpose q (repW w k) := by
  unfold powTot at h
  dsimp only at h
  split_ifs at h with hS
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hq : playG R.transpose q w = q + (playG R.transpose q w - q) := by abel
  obtain ⟨h1, h2⟩ := repW_closed R.transpose w hS k q hq
  exact ⟨h2.symm, h1.symm⟩

lemma spowTot_sound {w : List (Fin m)} {s : ℤ} {q t q' : Fin m → ℤ} (h : spowTot R w s q = some (t, q')) :
    t = regG R.transpose q (spowW w s) ∧ q' = playG R.transpose q (spowW w s) := by
  unfold spowTot at h; unfold spowW
  split_ifs at h ⊢ <;> exact powTot_sound R h

lemma prefixTot_sound (W : Fin (m - 1) → List (Fin m)) (s : Fin (m - 1) → ℤ) :
    ∀ (L : List (Fin (m - 1))) (E : List (Fin m)) (p β t0 p0 β0 : Fin m → ℤ),
      t0 = regG R.transpose p E → p0 = playG R.transpose p E → β0 = playG R.transpose β E →
      ∀ t p' β', L.foldl (fun acc a => acc.bind fun t =>
        (spowTot R (W a) (s a) t.2.1).bind fun r =>
          (spowTot R (W a) (s a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2)) (some (t0, p0, β0)) =
          some (t, p', β') →
        let E' := E ++ (L.map fun a => spowW (W a) (s a)).flatten
        t = regG R.transpose p E' ∧ p' = playG R.transpose p E' ∧ β' = playG R.transpose β E' := by
  intro L
  induction L with
  | nil =>
    intro E p β t0 p0 β0 h1 h2 h3 t p' β' h
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simpa using ⟨h1, h2, h3⟩
  | cons a L ih =>
    intro E p β t0 p0 β0 h1 h2 h3 t p' β' h
    simp only [List.foldl_cons] at h
    -- the first step must succeed
    rcases hr : spowTot R (W a) (s a) p0 with _ | ⟨r1, r2⟩
    · exfalso
      simp only [hr, Option.bind_some, Option.bind_none] at h
      have : ∀ L' : List (Fin (m - 1)), L'.foldl (fun acc a => acc.bind fun t =>
          (spowTot R (W a) (s a) t.2.1).bind fun r =>
            (spowTot R (W a) (s a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2)) none = none := by
        intro L'; induction L' with
        | nil => rfl
        | cons b L' ih' => exact ih'
      rw [this] at h; simp at h
    rcases hr' : spowTot R (W a) (s a) β0 with _ | ⟨r1', r2'⟩
    · exfalso
      simp only [hr, hr', Option.bind_some, Option.map_none, Option.bind_none] at h
      have : ∀ L' : List (Fin (m - 1)), L'.foldl (fun acc a => acc.bind fun t =>
          (spowTot R (W a) (s a) t.2.1).bind fun r =>
            (spowTot R (W a) (s a) t.2.2).map fun r' => (t.1 + r.1, r.2, r'.2)) none = none := by
        intro L'; induction L' with
        | nil => rfl
        | cons b L' ih' => exact ih'
      rw [this] at h; simp at h
    simp only [hr, hr', Option.bind_some, Option.map_some] at h
    obtain ⟨g1, g2⟩ := spowTot_sound R hr
    obtain ⟨g1', g2'⟩ := spowTot_sound R hr'
    have := ih (E ++ spowW (W a) (s a)) p β (t0 + r1) r2 r2'
      (by rw [regG_append, h1, g1, h2]) (by rw [playG_append, g2, h2])
      (by rw [playG_append, g2', h3]) t p' β' h
    simpa [List.append_assoc] using this

lemma prefixTot_sound' {W : Fin (m - 1) → List (Fin m)} {s : Fin (m - 1) → ℤ} {p β t p' β' : Fin m → ℤ}
    (h : prefixTot R W s p β = some (t, p', β')) :
    ∃ E, t = regG R.transpose p E ∧ p' = playG R.transpose p E ∧ β' = playG R.transpose β E := by
  have := prefixTot_sound R W s (List.finRange (m - 1)) [] p β 0 p β (by simp [regG]) rfl rfl t p' β' h
  simp only [List.nil_append] at this
  exact ⟨_, this⟩

lemma fastS_sound {P T : Fin m → ℤ} (h : fastS R P = some T) : ∃ w, T = regG R.transpose P w := by
  unfold fastS at h
  simp only at h
  split_ifs at h with h1 h2 hsh
  obtain ⟨⟨t, p', β'⟩, hpre, hT⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T', hT', rfl⟩ := Option.map_eq_some_iff.1 hT
  obtain ⟨wt, hwt⟩ := tailT_sound R _ _ _ _ hT'
  obtain ⟨E, e1, e2, -⟩ := prefixTot_sound' R hpre
  refine ⟨E ++ wt, ?_⟩
  rw [regG_append, ← e1, ← e2, hwt]

end Pieces

/-! ### Soundness of the folds -/

section Folds

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) {d : Fin n → ℤ}

lemma simC_sound (c : Finset (Fin n)) : ∀ (f : ℕ) (x : Fin n → ℤ), ∃ w, (simC A c f x).1 = applyC A c w x := by
  intro f
  induction f with
  | zero => intro x; exact ⟨[], rfl⟩
  | succ f ih =>
    intro x
    simp only [simC]
    split
    · exact ⟨[], rfl⟩
    · rename_i a _
      obtain ⟨w, hw⟩ := ih (rr A (gtOf c a) x)
      exact ⟨a :: w, hw⟩

lemma foldC_isRR (h : SGCM A d) (c : Finset (Fin n)) {x x' : Fin n → ℤ} (hf : foldC A c x = some x') :
    IsRR A x' ↔ IsRR A x := by
  unfold foldC at hf
  simp only at hf
  obtain ⟨w, hw⟩ := simC_sound A c ((n + 1) ^ 8 + 1) x
  split_ifs at hf
  · simp only [Option.some.injEq] at hf
    rw [← hf, hw, isRR_applyC A c h]
  · obtain ⟨Rt, hRt, rfl⟩ := Option.map_eq_some_iff.1 hf
    obtain ⟨w', hw'⟩ := fastS_sound _ hRt
    rw [hw', subTot_regG A c h, hw, isRR_applyC A c h]

lemma foldT_isRR (h : SGCM A d) (T : Finset (Fin n)) {x x' : Fin n → ℤ} (hf : foldT A T x = some x') :
    IsRR A x' ↔ IsRR A x := by
  unfold foldT at hf
  suffices H : ∀ (L : List (Fin n)) (y y' : Fin n → ℤ), (IsRR A y ↔ IsRR A x) →
      L.foldl (fun ox σ => ox.bind fun x => if σ ∈ T then foldC A (compS A T σ) x else some x) (some y) =
        some y' → (IsRR A y' ↔ IsRR A x) from H _ x x' Iff.rfl hf
  intro L
  induction L with
  | nil => intro y y' hy hL; simp only [List.foldl_nil, Option.some.injEq] at hL; rw [← hL]; exact hy
  | cons σ L ih =>
    intro y y' hy hL
    simp only [List.foldl_cons, Option.bind_some] at hL
    split_ifs at hL with hσ
    · rcases hc : foldC A (compS A T σ) y with _ | z
      · rw [hc] at hL
        have : ∀ L' : List (Fin n), L'.foldl (fun ox σ => ox.bind fun x =>
            if σ ∈ T then foldC A (compS A T σ) x else some x) none = none := by
          intro L'; induction L' with
          | nil => rfl
          | cons b L' ih' => exact ih'
        rw [this] at hL; simp at hL
      · rw [hc] at hL
        exact ih z y' ((foldC_isRR A h _ hc).trans hy) hL
    · exact ih y y' hy hL

end Folds

end SkewUG

end QuiverMutation
