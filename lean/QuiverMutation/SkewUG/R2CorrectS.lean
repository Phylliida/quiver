import QuiverMutation.SkewUG.R2CompS

/-!
# The fast rank-2 macro is correct: the generic loop (SKEWAFF4)

At valid states and with `G = symz d B`, the value step `stepV` of the loop is identity on obtuse pairs and a
lowering move (a `PairStep`) on positive pairs (`stepV_spec`, by `nostuckS`). Along its iterates `g t`:

* `iter_R2`: `g t` is reached by a rank-2 descent;
* `pos_succ`: a positive `g (t+1)` comes from a positive `g t` by a continuation (`Cont`);
* `wild_trace`: if `κ = c(x,y)c(y,x) ≥ 5`, positive `g t` have height product `≤ (2/3)^t` times the start;
* `finite_trace`: if `κ ≤ 3`, `g 3` is obtuse;
* **`trace_obtuse`**: if `κ ≠ 4` and the heights are `≤ h_min·Bn`, then `g F` is obtuse for `F ≥ fuelR2 Bn`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

lemma copG_symz (h : IsSymz d B) {u : Vec n} (hu : IsRealRoot (cartan B) u) (x : Vec n) :
    copG (symz d B) u x = cpS d B u x := by
  unfold copG cpS
  rw [realRoot_bil_self h hu, Int.mul_ediv_mul_of_pos _ _ (by norm_num : (0 : ℤ) < 2)]

/-- A continuation is a lowering move. -/
lemma cont_low {φ : Fin n → ℝ} {Γ Γ' : Fin n → Vec n} {a b : Fin n} (hc : Cont d B φ a b Γ Γ') :
    Low d B φ Γ a b := by
  have h1 := hc.2.1; have h2 := hc.2.2
  rw [ev_sub_smul2] at h1 h2
  unfold Low; rw [abs_lt]; constructor <;> linarith

/-- The loop fuel: enough for wild pairs (`(3/2)^F > Bn²`) and finite pairs (`F ≥ 3`). -/
def fuelR2 (Bn : ℕ) : ℕ := 4 * (Nat.log 2 Bn + 1) + 3

/-- `κ = c(Γ i, Γ j) c(Γ j, Γ i)`. -/
def kap (d : Fin n → ℤ) (B : Mat n) (Γ : Fin n → Vec n) (i j : Fin n) : ℤ :=
  cpS d B (Γ i) (Γ j) * cpS d B (Γ j) (Γ i)

section Loop

variable (h : IsSymz d B) {φ : Fin n → ℝ} (hgen : Generic B φ) {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0) {i j : Fin n} (hij : i ≠ j)
include h hij

/-- `nostuckS` in the language of `Low`. -/
lemma low_of_pos (hw0 : IsW (cartan B) w0) (hP : PosSys B φ = WPos B w0) {Γ : Fin n → Vec n}
    (hinv : DInvS d B φ Γ) (hpos : 0 < bil (symz d B) (Γ i) (Γ j)) : Low d B φ Γ i j ∨ Low d B φ Γ j i := by
  have hli : ∀ α β : ℤ, α • Γ i + β • Γ j = 0 → β = 0 := fun α β h0 =>
    (li_of_unimod hinv.unimod hij α β h0).2
  rcases nostuckS h hw0 hP (hinv.pos i) (hinv.pos j) hli hpos with hd | hd
  · exact Or.inr hd
  · exact Or.inl hd

omit hij in
open Classical in
lemma stepV_eq {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) :
    stepV (symz d B) φ i j Γ = if bil (symz d B) (Γ i) (Γ j) ≤ 0 then Γ
      else if Low d B φ Γ i j then mv d B φ Γ i j else if Low d B φ Γ j i then mv d B φ Γ j i else Γ := by
  unfold stepV mv
  simp only [copG_symz h (hinv.pos i).1, copG_symz h (hinv.pos j).1, low_iff]

open Classical in
include hw0 hP in
/-- The value step: identity on obtuse pairs, a lowering move on positive ones. -/
lemma stepV_spec {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) :
    (bil (symz d B) (Γ i) (Γ j) ≤ 0 ∧ stepV (symz d B) φ i j Γ = Γ) ∨
      (0 < bil (symz d B) (Γ i) (Γ j) ∧ ((Low d B φ Γ i j ∧ stepV (symz d B) φ i j Γ = mv d B φ Γ i j) ∨
        (Low d B φ Γ j i ∧ stepV (symz d B) φ i j Γ = mv d B φ Γ j i))) := by
  rw [stepV_eq h hinv]
  by_cases hb : bil (symz d B) (Γ i) (Γ j) ≤ 0
  · exact Or.inl ⟨hb, by rw [if_pos hb]⟩
  · right
    have hpos := lt_of_not_ge hb
    refine ⟨hpos, ?_⟩
    rw [if_neg hb]
    by_cases h1 : Low d B φ Γ i j
    · exact Or.inl ⟨h1, by rw [if_pos h1]⟩
    · have h2 := (low_of_pos h hij hw0 hP hinv hpos).resolve_left h1
      exact Or.inr ⟨h2, by rw [if_neg h1, if_pos h2]⟩

include hw0 hP in
lemma stepV_R2 {Γ : Fin n → Vec n} (hinv : DInvS d B φ Γ) : R2 d B φ i j Γ (stepV (symz d B) φ i j Γ) := by
  rcases stepV_spec h hw0 hP hij hinv with ⟨-, he⟩ | ⟨hpos, ⟨hl, he⟩ | ⟨hl, he⟩⟩
  · rw [he]; exact .refl
  · rw [he]; exact .single ((pairStep_mv h hinv hpos).1 hl)
  · rw [he]; exact .single ((pairStep_mv h hinv hpos).2 hl)

include hgen hw0 hP in
/-- The iterates are reached by a rank-2 descent. -/
lemma iter_R2 {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) :
    ∀ t, R2 d B φ i j Γ0 ((stepV (symz d B) φ i j)^[t] Γ0) := by
  intro t
  induction t with
  | zero => exact .refl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (stepV_R2 h hw0 hP hij (R2.props h hgen hij ih hinv).1)

include hgen hw0 hP in
lemma iter_inv {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) (t : ℕ) :
    DInvS d B φ ((stepV (symz d B) φ i j)^[t] Γ0) :=
  (R2.props h hgen hij (iter_R2 h hgen hw0 hP hij hinv t) hinv).1

include hgen hw0 hP in
/-- A positive iterate comes from a positive one by a continuation. -/
lemma pos_succ {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) (t : ℕ)
    (hpos : 0 < bil (symz d B) ((stepV (symz d B) φ i j)^[t + 1] Γ0 i)
      ((stepV (symz d B) φ i j)^[t + 1] Γ0 j)) :
    0 < bil (symz d B) ((stepV (symz d B) φ i j)^[t] Γ0 i) ((stepV (symz d B) φ i j)^[t] Γ0 j) ∧
      (Cont d B φ i j ((stepV (symz d B) φ i j)^[t] Γ0) ((stepV (symz d B) φ i j)^[t + 1] Γ0) ∨
        Cont d B φ j i ((stepV (symz d B) φ i j)^[t] Γ0) ((stepV (symz d B) φ i j)^[t + 1] Γ0)) := by
  set Γ := (stepV (symz d B) φ i j)^[t] Γ0 with hΓ
  have hinvt := iter_inv h hgen hw0 hP hij hinv t
  rw [Function.iterate_succ_apply', ← hΓ] at hpos ⊢
  rcases stepV_spec h hw0 hP hij hinvt with ⟨hb, he⟩ | ⟨hp, ⟨hl, he⟩ | ⟨hl, he⟩⟩
  · rw [he] at hpos; exact absurd hpos (not_lt.2 hb)
  · refine ⟨hp, Or.inl ?_⟩
    rw [he] at hpos ⊢
    by_cases hz : ev φ (Γ j - cpS d B (Γ i) (Γ j) • Γ i) < 0
    · exact mv_cont h hl hz
    · rw [mv_flip h hij (hinvt.pos i).1 (not_lt.1 hz)] at hpos; linarith
  · refine ⟨hp, Or.inr ?_⟩
    rw [he] at hpos ⊢
    by_cases hz : ev φ (Γ i - cpS d B (Γ j) (Γ i) • Γ j) < 0
    · exact mv_cont h hl hz
    · rw [bil_symz_comm h, mv_flip h (Ne.symm hij) (hinvt.pos j).1 (not_lt.1 hz), bil_symz_comm h] at hpos
      linarith

include hgen hw0 hP in
/-- Positivity propagates backwards along the iterates, and `κ` is constant on positive iterates. -/
lemma pos_le {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) :
    ∀ t, 0 < bil (symz d B) ((stepV (symz d B) φ i j)^[t] Γ0 i) ((stepV (symz d B) φ i j)^[t] Γ0 j) →
      (∀ s ≤ t, 0 < bil (symz d B) ((stepV (symz d B) φ i j)^[s] Γ0 i)
        ((stepV (symz d B) φ i j)^[s] Γ0 j)) ∧ kap d B ((stepV (symz d B) φ i j)^[t] Γ0) i j = kap d B Γ0 i j := by
  intro t
  induction t with
  | zero => intro hp; exact ⟨fun s hs => by rw [Nat.le_zero.1 hs]; exact hp, rfl⟩
  | succ t ih =>
    intro hp
    obtain ⟨hpt, hc⟩ := pos_succ h hgen hw0 hP hij hinv t hp
    obtain ⟨hall, hk⟩ := ih hpt
    refine ⟨fun s hs => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hs with hs | rfl
      · exact hall s (by omega)
      · exact hp
    · have hinvt := iter_inv h hgen hw0 hP hij hinv t
      rw [← hk]; unfold kap
      rcases hc with hc | hc
      · obtain ⟨e1, e2⟩ := cont_cp h hij (hinvt.pos i).1 hc; rw [e1, e2]
      · obtain ⟨e1, e2⟩ := cont_cp h (Ne.symm hij) (hinvt.pos j).1 hc; rw [e1, e2]

include hgen hw0 hP in
/-- **Wild pairs**: the height product of positive iterates decays geometrically. -/
lemma wild_trace {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) (hk : 5 ≤ kap d B Γ0 i j) :
    ∀ t, 0 < bil (symz d B) ((stepV (symz d B) φ i j)^[t] Γ0 i) ((stepV (symz d B) φ i j)^[t] Γ0 j) →
      ev φ ((stepV (symz d B) φ i j)^[t] Γ0 i) * ev φ ((stepV (symz d B) φ i j)^[t] Γ0 j) ≤
        (2 / 3) ^ t * (ev φ (Γ0 i) * ev φ (Γ0 j)) := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro hp
    obtain ⟨hpt, hc⟩ := pos_succ h hgen hw0 hP hij hinv t hp
    have IH := ih hpt
    have hkt := (pos_le h hgen hw0 hP hij hinv t hpt).2
    have hinvt := iter_inv h hgen hw0 hP hij hinv t
    have hinv1 := iter_inv h hgen hw0 hP hij hinv (t + 1)
    have hlow := low_of_pos h hij hw0 hP hinv1 hp
    set Γ := (stepV (symz d B) φ i j)^[t] Γ0
    set Γ' := (stepV (symz d B) φ i j)^[t + 1] Γ0
    have hdec : ev φ (Γ' i) * ev φ (Γ' j) < 2 / 3 * (ev φ (Γ i) * ev φ (Γ j)) := by
      rcases hc with hc | hc
      · have hl : Low d B φ Γ' j i := hlow.resolve_left (cont_not_low h hij (hinvt.pos i).1 hc)
        exact wild_decay h hij (hinvt.pos i).1 hc (by rw [← kap, hkt]; exact hk) (hinvt.pos i).2 hl
      · have hl : Low d B φ Γ' i j := hlow.resolve_right (cont_not_low h (Ne.symm hij) (hinvt.pos j).1 hc)
        have := wild_decay h (Ne.symm hij) (hinvt.pos j).1 hc
          (by rw [mul_comm, ← kap, hkt]; exact hk) (hinvt.pos j).2 hl
        linarith [mul_comm (ev φ (Γ' i)) (ev φ (Γ' j)), mul_comm (ev φ (Γ i)) (ev φ (Γ j))]
    rw [pow_succ]
    nlinarith

include hgen hw0 hP in
/-- **Finite pairs**: the third iterate is obtuse. -/
lemma finite_trace {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0) (hk : kap d B Γ0 i j ≤ 3) :
    bil (symz d B) ((stepV (symz d B) φ i j)^[3] Γ0 i) ((stepV (symz d B) φ i j)^[3] Γ0 j) ≤ 0 := by
  by_contra hp3; push Not at hp3
  obtain ⟨hp2, hc3⟩ := pos_succ h hgen hw0 hP hij hinv 2 hp3
  obtain ⟨hp1, hc2⟩ := pos_succ h hgen hw0 hP hij hinv 1 hp2
  obtain ⟨-, hc1⟩ := pos_succ h hgen hw0 hP hij hinv 0 hp1
  have I0 := iter_inv h hgen hw0 hP hij hinv 0
  have I1 := iter_inv h hgen hw0 hP hij hinv 1
  set g := fun t => (stepV (symz d B) φ i j)^[t] Γ0
  change Cont d B φ i j (g 0) (g 1) ∨ Cont d B φ j i (g 0) (g 1) at hc1
  change Cont d B φ i j (g 1) (g 2) ∨ Cont d B φ j i (g 1) (g 2) at hc2
  change Cont d B φ i j (g 2) (g 3) ∨ Cont d B φ j i (g 2) (g 3) at hc3
  have hk0 : kap d B (g 0) i j ≤ 3 := hk
  -- alternation forces the orientations
  rcases hc1 with c1 | c1
  · have c2 : Cont d B φ j i (g 1) (g 2) :=
      hc2.resolve_left fun c => cont_not_low h hij (I0.pos i).1 c1 (cont_low c)
    have I2 := iter_inv h hgen hw0 hP hij hinv 2
    have c3 : Cont d B φ i j (g 2) (g 3) :=
      hc3.resolve_right fun c => cont_not_low h (Ne.symm hij) (I1.pos j).1 c2 (cont_low c)
    exact finite_three h hij (I0.pos i).1 c1 c2 c3 (I1.pos j).1 hk0
  · have c2 : Cont d B φ i j (g 1) (g 2) :=
      hc2.resolve_right fun c => cont_not_low h (Ne.symm hij) (I0.pos j).1 c1 (cont_low c)
    have c3 : Cont d B φ j i (g 2) (g 3) :=
      hc3.resolve_left fun c => cont_not_low h hij (I1.pos i).1 c2 (cont_low c)
    exact finite_three h (Ne.symm hij) (I0.pos j).1 c1 c2 c3 (I1.pos i).1 (by rw [mul_comm]; exact hk0)

include hgen hw0 hP in
/-- **The loop ends obtuse within `fuelR2 Bn` steps** on non-affine pairs. -/
theorem trace_obtuse {Γ0 : Fin n → Vec n} (hinv : DInvS d B φ Γ0)
    (hpos : 0 < bil (symz d B) (Γ0 i) (Γ0 j)) (h4 : kap d B Γ0 i j ≠ 4) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {Bn : ℕ} (hH : ∀ k, ev φ (Γ0 k) ≤ hmin * Bn) {F : ℕ}
    (hF : fuelR2 Bn ≤ F) :
    bil (symz d B) ((stepV (symz d B) φ i j)^[F] Γ0 i) ((stepV (symz d B) φ i j)^[F] Γ0 j) ≤ 0 := by
  by_contra hpF; push Not at hpF
  have hall := (pos_le h hgen hw0 hP hij hinv F hpF).1
  have hk1 : 1 ≤ kap d B Γ0 i j := by
    have hp1 : 0 < cpS d B (Γ0 i) (Γ0 j) := (cpS_pos_iff h (hinv.pos i).1 _).2 hpos
    have hp2 : 0 < cpS d B (Γ0 j) (Γ0 i) := (cpS_pos_iff h (hinv.pos j).1 _).2 (by rw [bil_symz_comm h]; exact hpos)
    unfold kap; nlinarith
  rcases lt_or_gt_of_ne h4 with hlt | hgt
  · have := finite_trace h hgen hw0 hP hij hinv (by omega)
    have := hall 3 (by unfold fuelR2 at hF; omega)
    linarith
  · have hdec := wild_trace h hgen hw0 hP hij hinv (by omega) F hpF
    have hinvF := iter_inv h hgen hw0 hP hij hinv F
    have l1 := hmle _ (hinvF.pos i)
    have l2 := hmle _ (hinvF.pos j)
    have u1 := hH i
    have u2 := hH j
    have p1 := (hinv.pos i).2
    have p2 := (hinv.pos j).2
    -- `h_min² ≤ (2/3)^F (h_min Bn)²`
    have key : hmin * hmin ≤ (2 / 3) ^ F * ((hmin * Bn) * (hmin * Bn)) := by
      have hp0 : (0 : ℝ) ≤ (2 / 3) ^ F := by positivity
      calc hmin * hmin ≤ _ := mul_le_mul l1 l2 hm.le (by linarith)
        _ ≤ _ := hdec
        _ ≤ _ := by gcongr
    -- `(3/2)^F > Bn²`
    set L := Nat.log 2 Bn
    have hB : (Bn : ℝ) < 2 ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) Bn
    have hB0 : (0 : ℝ) ≤ Bn := Nat.cast_nonneg _
    have h32 : (4 : ℝ) ^ (L + 1) ≤ (3 / 2) ^ F := by
      calc (4 : ℝ) ^ (L + 1) ≤ ((3 / 2) ^ 4) ^ (L + 1) := by gcongr; norm_num
        _ = (3 / 2) ^ (4 * (L + 1)) := by rw [← pow_mul]
        _ ≤ (3 / 2) ^ F := pow_le_pow_right₀ (by norm_num) (by unfold fuelR2 at hF; omega)
    have h4' : (Bn : ℝ) * Bn < 4 ^ (L + 1) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; exact mul_self_lt_mul_self hB0 hB
    have hprod : (2 / 3 : ℝ) ^ F * (3 / 2) ^ F = 1 := by rw [← mul_pow]; norm_num
    have hm2 : 0 < hmin * hmin := mul_pos hm hm
    have : hmin * hmin * ((3 / 2) ^ F) ≤ hmin * hmin * (Bn * Bn) := by
      have e : (2 / 3 : ℝ) ^ F * ((hmin * Bn) * (hmin * Bn)) * (3 / 2) ^ F = hmin * hmin * (Bn * Bn) := by
        rw [show (2 / 3 : ℝ) ^ F * ((hmin * Bn) * (hmin * Bn)) * (3 / 2) ^ F =
          ((2 / 3) ^ F * (3 / 2) ^ F) * (hmin * hmin * (Bn * Bn)) by ring, hprod, one_mul]
      rw [← e]; exact mul_le_mul_of_nonneg_right key (by positivity)
    have := le_of_mul_le_mul_left this hm2
    linarith

end Loop

end QuiverMutation.SkewUG.AccS
