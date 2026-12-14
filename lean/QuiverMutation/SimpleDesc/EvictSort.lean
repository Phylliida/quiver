import QuiverMutation.SimpleDesc.PhaseEnd
import QuiverMutation.SimpleDesc.PhaseDom
import QuiverMutation.LinN.RootCount

/-!
# LEVICT: finite sorts (`LEVICT-PROOF.md` §2, Lemmas 2.1–2.2)

For a connected positive definite symmetric GCM `G` (a PD block `J`) and a functional `q`:

* `pd_posPlay_length`, `pd_sort_exists` (**Lemma 2.1**, first part): every positive play has at most `N(q) ≤ 4m²`
  firings (`UGFinite.N_fire`, `LinN.N_le_sq`), so sorts exist.
* `pd_sort_unique` (**Lemma 2.1**): any two sorts have the same fired total and the same final functional. Proof:
  the one-node extension `Ĝ = extG G θ` by a dominant positive root `θ` (PHASE-PROOF Lemma 2.4, `affB_extG`) is
  an affine block with null vector `(θ, 1)`; a sort `w` of `q` is a sort of `q̂ = (q, c)` on `Ĝ` for `c` small
  enough, at negative level, and `Affine.sorted_unique` applies.
* `pd_pre_word` (**Lemma 2.2**, PD case; the affine case is `Phase.pre_word`): for every word `E` of firings of
  any signs, `R*(q) = R(E, q) + R*(q − G R(E, q))`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset UGFinite Affine Phase

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℤ}

/-- An affine block on the whole index type is affine data. -/
lemma affData_of_affB_univ (hG : GCM G) {d : ι → ℤ} (h : AffB G univ d) : AffData G d := by
  refine ⟨hG, fun x => h.psd x (by simp), fun i => h.pos i (mem_univ i), fun i => h.null i (mem_univ i),
    fun x hx ⟨i, hi⟩ => ?_⟩
  rcases (h.psd x (by simp)).lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hnull := rowsum_zero_of_psd hG h.psd (by simp) heq.symm
    obtain ⟨m, hm⟩ := h.gen x (by simp) hnull
    have h1 := congrFun hm i
    rw [hi] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have hdi := h.pos i (mem_univ i)
    have hm0 : m = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · omega
    exact hx (by rw [hm, hm0, zero_smul])

lemma fireG_eq_fire (q : ι → ℤ) (i : ι) : fireG G q i = UGCharge.fire G q i := by
  funext j; simp [fireG, UGCharge.fire]

/-! ### Positive plays on a PD block -/

section PD

variable (hG : GCM G) (hpd : PosDefZ G)
include hG hpd

/-- A positive play has at most `N(q)` firings. -/
lemma pd_posPlay_length : ∀ (w : List ι) (q : ι → ℤ), PosPlay G q w → w.length ≤ UGFinite.N hG hpd q
  | [], _, _ => by simp
  | i :: w, q, ⟨hi, hw⟩ => by
    have := pd_posPlay_length w _ hw
    have hN := UGFinite.N_fire hG hpd q hi
    rw [← fireG_eq_fire] at hN
    simp only [List.length_cons]; omega

/-- **Lemma 2.1 (length).** A positive play on a PD block has at most `4m²` firings. -/
lemma pd_posPlay_length_sq {w : List ι} {q : ι → ℤ} (hw : PosPlay G q w) :
    w.length ≤ 4 * Fintype.card ι ^ 2 :=
  (pd_posPlay_length hG hpd w q hw).trans (LinN.N_le_sq hG hpd q)

/-- **Lemma 2.1 (existence).** Every functional on a PD block has a sort. -/
lemma pd_sort_exists : ∀ (k : ℕ) (q : ι → ℤ), UGFinite.N hG hpd q = k → ∃ w, Sorted G q w := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q hk
  by_cases hall : ∀ j, q j ≤ 0
  · exact ⟨[], trivial, hall⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hN := UGFinite.N_fire hG hpd q hi
    rw [← fireG_eq_fire] at hN
    obtain ⟨w, hw⟩ := ih _ (by omega) (fireG G q i) rfl
    exact ⟨i :: w, ⟨hi, hw.1⟩, hw.2⟩

end PD

/-! ### The one-node extension -/

/-- The lift `(q, c)` of a functional to the extension. -/
def lift (q : ι → ℤ) (c : ℤ) : Option ι → ℤ := fun a => a.elim c q

variable (θ : ι → ℤ)

lemma fireG_lift (q : ι → ℤ) (c : ℤ) (i : ι) :
    fireG (extG G θ) (lift q c) (some i) = lift (fireG G q i) (c + gv G θ i * q i) := by
  funext a
  rcases a with _ | a
  · simp [fireG, lift, extG]
  · simp [fireG, lift, extG]

lemma regG_lift : ∀ (w : List ι) (q : ι → ℤ) (c : ℤ),
    regG (extG G θ) (lift q c) (w.map some) = lift (regG G q w) 0
  | [], q, c => by funext a; rcases a with _ | a <;> simp [regG, lift]
  | i :: w, q, c => by
    simp only [List.map_cons, regG, fireG_lift, regG_lift w]
    funext a
    rcases a with _ | a
    · simp [lift]
    · simp [lift, Pi.single_apply]

lemma playG_lift : ∀ (w : List ι) (q : ι → ℤ) (c : ℤ),
    playG (extG G θ) (lift q c) (w.map some) = lift (playG G q w) (c + ∑ l, gv G θ l * regG G q w l)
  | [], q, c => by simp [regG]
  | i :: w, q, c => by
    simp only [List.map_cons, playG_cons, fireG_lift, playG_lift w, regG]
    congr 1
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    have : ∑ l, gv G θ l * (Pi.single i (q i) : ι → ℤ) l = gv G θ i * q i := by
      simp [Pi.single_apply]
    rw [this]; ring

lemma posPlay_lift : ∀ (w : List ι) (q : ι → ℤ) (c : ℤ),
    PosPlay (extG G θ) (lift q c) (w.map some) ↔ PosPlay G q w
  | [], q, c => by simp [PosPlay]
  | i :: w, q, c => by
    simp only [List.map_cons, PosPlay, fireG_lift, posPlay_lift w]
    rfl

lemma evG_lift (q : ι → ℤ) (c : ℤ) : evG (lift q c) (extθ θ) = c + ∑ l, θ l * q l := by
  simp [evG, Fintype.sum_option, lift, extθ]

/-- **Lemma 2.1 (uniqueness of finite endpoints).** On a connected PD block, any two sorts of `q` have the same
fired total and the same final functional (`LEVICT-PROOF.md` Lemma 2.1, by the one-node affine extension and
`Affine.sorted_unique`). -/
theorem pd_sort_unique (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) {q : ι → ℤ} {w w' : List ι}
    (hw : Sorted G q w) (hw' : Sorted G q w') :
    regG G q w = regG G q w' ∧ playG G q w = playG G q w' := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have e1 : w = [] := List.eq_nil_of_length_eq_zero (by
      cases w with
      | nil => rfl
      | cons a _ => exact (hι.false a).elim)
    have e2 : w' = [] := List.eq_nil_of_length_eq_zero (by
      cases w' with
      | nil => rfl
      | cons a _ => exact (hι.false a).elim)
    subst e1 e2; exact ⟨rfl, rfl⟩
  obtain ⟨θ, hθ, hdom⟩ := exists_top hG hpd i₀
  have hA : AffData (extG G θ) (extθ θ) :=
    affData_of_affB_univ (gcm_extG hG hdom) (affB_extG hG hpd hconn hθ hdom)
  set s := ∑ l, gv G θ l * regG G q w l
  set s' := ∑ l, gv G θ l * regG G q w' l
  set t := ∑ l, θ l * q l
  set c := -|t| - |s| - |s'| - 1 with hc
  have hsrt : ∀ v : List ι, Sorted G q v → c + ∑ l, gv G θ l * regG G q v l ≤ 0 →
      Sorted (extG G θ) (lift q c) (v.map some) := by
    intro v hv hcv
    refine ⟨(posPlay_lift θ v q c).2 hv.1, fun a => ?_⟩
    rw [playG_lift]
    rcases a with _ | a
    · exact hcv
    · exact hv.2 a
  have h1 := hsrt w hw (by have := le_abs_self s; have := abs_nonneg t; have := abs_nonneg s'; linarith)
  have h2 := hsrt w' hw' (by have := le_abs_self s'; have := abs_nonneg t; have := abs_nonneg s; linarith)
  have hlev : evG (lift q c) (extθ θ) < 0 := by
    rw [evG_lift]; have := le_abs_self t; have := abs_nonneg s; have := abs_nonneg s'; linarith
  obtain ⟨hf, -⟩ := h1.ncard hA
  have hm := sorted_unique hA _ (lift q c) hlev hf rfl _ _ h1 h2
  have hR := congrArg (fun X => actR X (lift q c)) hm
  have hS := congrArg (fun X => actS X (lift q c)) hm
  simp only [actR_mats, actS_mats, regG_lift, playG_lift] at hR hS
  refine ⟨funext fun l => ?_, funext fun l => ?_⟩
  · have := congrFun hR (some l); simpa [lift] using this
  · have := congrFun hS (some l); simpa [lift] using this

/-! ### Endpoint invariance (Lemma 2.2, PD case) -/

section PD2

variable (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ)
include hG hpd hconn

/-- A preliminary letter of any sign does not change the sorted total. -/
lemma pd_pre_letter {q : ι → ℤ} (i : ι) {R : ι → ℤ} (h : EndTot G (fireG G q i) R) :
    EndTot G q (Pi.single i (q i) + R) := by
  rcases lt_trichotomy (q i) 0 with hneg | hzero | hpos
  · obtain ⟨w₁, hw₁, rfl⟩ := h
    have hq'i : 0 < fireG G q i i := by rw [fireG_apply_self hG]; omega
    obtain ⟨w₀, hw₀⟩ := pd_sort_exists hG hpd _ q rfl
    refine ⟨w₀, hw₀, ?_⟩
    have hs : Sorted G (fireG G q i) (i :: w₀) := by
      refine ⟨⟨hq'i, ?_⟩, ?_⟩
      · rw [fireG_fireG hG]; exact hw₀.1
      · intro j; rw [playG_cons, fireG_fireG hG]; exact hw₀.2 j
    have := (pd_sort_unique hG hpd hconn hs hw₁).1
    funext a
    have ha := congrFun this a
    simp only [regG, fireG_fireG hG, fireG_apply_self hG, Pi.add_apply] at ha
    simp only [Pi.add_apply]
    rw [← ha]
    by_cases hai : a = i
    · subst hai; simp
    · simp [Pi.single_apply, hai]
  · have hq : fireG G q i = q := by funext j; simp [fireG, hzero]
    rw [hq] at h
    simpa [hzero] using h
  · obtain ⟨w, hw, rfl⟩ := h
    exact ⟨i :: w, ⟨⟨hpos, hw.1⟩, hw.2⟩, rfl⟩

/-- **Lemma 2.2 (endpoint invariance, PD case).** For every word `E` of firings of any signs,
`R*(q) = R(E, q) + R*(q − G R(E, q))`. -/
lemma pd_pre_word : ∀ (E : List ι) (q R : ι → ℤ), EndTot G (playG G q E) R → EndTot G q (regG G q E + R)
  | [], q, R, h => by simpa [regG] using h
  | i :: E, q, R, h => by
    have h1 := pd_pre_word E (fireG G q i) R h
    have h2 := pd_pre_letter hG hpd hconn i h1
    simpa [regG, add_assoc] using h2

/-- **Lemma 2.2, second sentence.** A word taking `q` to a nonpositive functional fires the sorted total, and
ends at the final functional of every sort. -/
theorem pd_word_endpoint {q : ι → ℤ} {E w : List ι} (hE : ∀ j, playG G q E j ≤ 0) (hw : Sorted G q w) :
    regG G q E = regG G q w ∧ playG G q E = playG G q w := by
  have h := pd_pre_word hG hpd hconn E q 0 ⟨[], ⟨trivial, hE⟩, rfl⟩
  rw [add_zero] at h
  obtain ⟨v, hv, hvR⟩ := h
  obtain ⟨h1, h2⟩ := pd_sort_unique hG hpd hconn hv hw
  refine ⟨hvR ▸ h1, ?_⟩
  -- the final functional is determined by the fired total
  have key : ∀ (u : List ι) (p : ι → ℤ), playG G p u = fun j => p j - ∑ l, G j l * regG G p u l := by
    intro u
    induction u with
    | nil => intro p; funext j; simp [regG]
    | cons i u ih =>
      intro p; funext j
      rw [playG_cons, ih]
      simp only [regG, Pi.add_apply, mul_add, sum_add_distrib, fireG, smul_eq_mul]
      simp [Pi.single_apply, mul_comm]
      ring
  rw [key E q, key w q, ← h1, ← hvR]

end PD2

end QuiverMutation.SimpleDesc.Evict
