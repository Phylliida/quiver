import QuiverMutation.E2E.A_Prims

/-!
# E2E (A), the computable step, part 1: combinatorial tests of the view

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2, item 2 of the remaining (A) work. Exact computable versions of the
combinatorial (pairing-level) decisions of `A_Jump.jumpN`:

* **Components**: `compOfC M I σ` (the closure `R ↦ R ∪ {τ ∈ I | ∃ ρ ∈ R, M ρ τ ≠ 0}` iterated `n` times from
  `{σ} ∩ I`); `compOfC_eq : compOfC M I σ = LinN.compOf M I σ` (no hypothesis).
* **Positive definiteness of a connected semidefinite set**: `pdTest M C` plays the chip-firing game on `C` from
  the indicator of `C` (firing the least positive node) for `4n²` firings and accepts iff it stops.
  `pdTest_iff` (`M` a symmetric GCM, `C` connected and positive semidefinite): `pdTest M C = true ↔ PDon M C`.
  Positive definite: plays have `≤ 4r²` firings (`LinN.play_length_sq` on the submatrix). Not positive definite:
  a null vector `z` positive on `C` (`LinN.pd_of_proper`) makes `Σ z_i p_i > 0` invariant, so a positive node
  always remains.
* **The invariant of the view**: `goodNB` decides `LinN.GoodN` (`goodNB_iff`, for a symmetric GCM), with
  `UGTest.psdTest`, `compOfC`, `pdTest`.
* Deterministic choices: `firstOf_eq`, `firstPair_eq` (the classical `firstOf`/`firstPair` of `A_Jump` are
  `List.find?` with any decidability instance), `val_findC`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Finset LinN UGStrategy UGFinite

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Deterministic choices -/

lemma firstOf_eq (p : Fin n → Prop) [DecidablePred p] :
    firstOf p = (List.finRange n).find? fun i => decide (p i) := by
  classical
  unfold firstOf
  congr 1
  funext i
  exact decide_eq_decide.2 Iff.rfl

lemma firstPair_eq (p : Fin n → Fin n → Prop) [∀ i j, Decidable (p i j)] :
    firstPair p = ((List.finRange n).product (List.finRange n)).find? fun ij => decide (p ij.1 ij.2) := by
  classical
  unfold firstPair
  congr 1
  funext ij
  exact decide_eq_decide.2 Iff.rfl

lemma val_findC {α : Type} (l : List α) (p : α → Costed Bool) :
    (findC l p).val = l.find? fun a => (p a).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [findC, Costed.val_bind, List.find?_cons]
    cases (p a).val <;> simp [ih]

/-! ### Components -/

section Comp

variable (M : Matrix (Fin n) (Fin n) ℤ) (I : Finset (Fin n))

/-- One closure step of the component inside `I`. -/
def compStep (R : Finset (Fin n)) : Finset (Fin n) := R ∪ I.filter fun τ => ∃ ρ ∈ R, M ρ τ ≠ 0

/-- **The component of `σ` in `I`**, computably: `n` closure steps from `{σ} ∩ I`. -/
def compOfC (σ : Fin n) : Finset (Fin n) := (compStep M I)^[n] (I.filter (· = σ))

variable {M I}

lemma compStep_sub_compOf {σ : Fin n} {R : Finset (Fin n)} (hR : R ⊆ compOf M I σ) :
    compStep M I R ⊆ compOf M I σ := by
  intro τ hτ
  rcases mem_union.1 hτ with h | h
  · exact hR h
  · obtain ⟨hτI, ρ, hρ, hM⟩ := mem_filter.1 h
    obtain ⟨hρI, hp⟩ := mem_compOf.1 (hR hρ)
    exact mem_compOf.2 ⟨hτI, hp.tail ⟨hρI, hτI, hM⟩⟩

lemma iter_sub_compOf (σ : Fin n) : ∀ k, (compStep M I)^[k] (I.filter (· = σ)) ⊆ compOf M I σ := by
  intro k
  induction k with
  | zero =>
    intro τ hτ
    obtain ⟨hτI, rfl⟩ := mem_filter.1 hτ
    exact self_mem_compOf hτI
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact compStep_sub_compOf ih

lemma compOf_sub_of_fixed {σ : Fin n} {R : Finset (Fin n)} (h0 : I.filter (· = σ) ⊆ R)
    (hfix : compStep M I R = R) : compOf M I σ ⊆ R := by
  intro τ hτ
  obtain ⟨hτI, hp⟩ := mem_compOf.1 hτ
  have key : ∀ x, Relation.ReflTransGen (Rel M I) σ x → x ∈ I → x ∈ R := by
    intro x hx
    induction hx with
    | refl => intro hσ; exact h0 (mem_filter.2 ⟨hσ, rfl⟩)
    | @tail b c _ hbc ih =>
      intro _
      have hb := ih hbc.1
      rw [← hfix]
      exact mem_union.2 (Or.inr (mem_filter.2 ⟨hbc.2.1, b, hb, hbc.2.2⟩))
  exact key τ hp hτI

lemma iter_fixed (σ : Fin n) : compStep M I ((compStep M I)^[n] (I.filter (· = σ))) =
    (compStep M I)^[n] (I.filter (· = σ)) := by
  set f := compStep M I
  set R0 := I.filter (· = σ)
  have hmono : ∀ k, f^[k] R0 ⊆ f^[k + 1] R0 := fun k => by
    rw [Function.iterate_succ_apply']; exact subset_union_left
  have hex : ∃ k ≤ n, f^[k + 1] R0 = f^[k] R0 := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ n + 1, k ≤ (f^[k] R0).card := by
      intro k hk
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h1 := ih (by omega)
        have hss : f^[k] R0 ⊂ f^[k + 1] R0 := ssubset_of_subset_of_ne (hmono k) (hno k (by omega)).symm
        have := card_lt_card hss
        omega
    have h1 := hcard (n + 1) le_rfl
    have h2 : (f^[n + 1] R0).card ≤ n := (card_le_univ _).trans (by simp)
    omega
  obtain ⟨k, hk, hfix⟩ := hex
  have hstab : ∀ m, f^[k + m] R0 = f^[k] R0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f k, hfix]
  have e : f^[n] R0 = f^[k] R0 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by omega⟩
    exact hstab m
  rw [e, ← Function.iterate_succ_apply' f k, hfix]

/-- **The computed component is the component.** -/
theorem compOfC_eq (σ : Fin n) : compOfC M I σ = compOf M I σ := by
  refine Subset.antisymm (iter_sub_compOf σ n) (compOf_sub_of_fixed ?_ (iter_fixed σ))
  have : ∀ k, I.filter (· = σ) ⊆ (compStep M I)^[k] (I.filter (· = σ)) := by
    intro k
    induction k with
    | zero => exact Subset.refl _
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans subset_union_left
  exact this n

end Comp

/-! ### The positive definiteness test of a connected semidefinite set -/

section PD

variable (M : Matrix (Fin n) (Fin n) ℤ) (C : Finset (Fin n))

/-- The least positive node of `C`. -/
def pdNext (p : Fin n → ℤ) : Option (Fin n) := (List.finRange n).find? fun i => decide (i ∈ C ∧ 0 < p i)

/-- The play on `C` with fuel `f`: `true` iff it reaches a configuration with no positive node of `C`. -/
def pdPlay : ℕ → (Fin n → ℤ) → Bool
  | 0, p => (pdNext C p).isNone
  | f + 1, p =>
    match pdNext C p with
    | none => true
    | some σ => pdPlay f (UGCharge.fire M p σ)

/-- The indicator of `C`. -/
def indC : Fin n → ℤ := fun i => if i ∈ C then 1 else 0

/-- **The positive definiteness test**: the play from the indicator of `C` stops within `4n²` firings. -/
def pdTest : Bool := pdPlay M C (4 * n ^ 2) (indC C)

variable {M C}

lemma pdNext_some {p : Fin n → ℤ} {σ : Fin n} (h : pdNext C p = some σ) : σ ∈ C ∧ 0 < p σ := by
  have := List.find?_some h
  simpa using this

lemma pdNext_none {p : Fin n → ℤ} (h : pdNext C p = none) : ∀ i ∈ C, p i ≤ 0 := by
  intro i hi
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simp only [decide_eq_true_eq, not_and, not_lt] at this
  exact this hi

lemma pdNext_isSome {p : Fin n → ℤ} {i : Fin n} (hi : i ∈ C) (hp : 0 < p i) : (pdNext C p).isSome := by
  cases h : pdNext C p with
  | some _ => rfl
  | none => exact absurd (pdNext_none h i hi) (not_le.2 hp)

/-- The invariant of a non-positive-definite set never lets the play stop. -/
lemma pdPlay_false {z : Fin n → ℤ} (hz0 : ∀ i, 0 ≤ z i) (hzC : ∀ i, i ∉ C → z i = 0)
    (hinv : ∀ σ ∈ C, ∑ i, z i * M i σ = 0) :
    ∀ f p, 0 < ∑ i, z i * p i → pdPlay M C f p = false := by
  have hpos : ∀ p : Fin n → ℤ, 0 < ∑ i, z i * p i → ∃ i ∈ C, 0 < p i := by
    intro p hp
    by_contra hno
    push Not at hno
    have : ∑ i, z i * p i ≤ 0 := Finset.sum_nonpos fun i _ => by
      by_cases hi : i ∈ C
      · exact mul_nonpos_of_nonneg_of_nonpos (hz0 i) (hno i hi)
      · rw [hzC i hi, zero_mul]
    omega
  intro f
  induction f with
  | zero =>
    intro p hp
    obtain ⟨i, hi, hpi⟩ := hpos p hp
    simp only [pdPlay]
    have := pdNext_isSome hi hpi
    simpa [Option.isSome_iff_ne_none] using this
  | succ f ih =>
    intro p hp
    obtain ⟨i, hi, hpi⟩ := hpos p hp
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (pdNext_isSome hi hpi)
    simp only [pdPlay, hσ]
    apply ih
    have hσC := (pdNext_some hσ).1
    have e : ∑ i, z i * UGCharge.fire M p σ i = ∑ i, z i * p i - p σ * ∑ i, z i * M i σ := by
      simp only [UGCharge.fire, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, hinv σ hσC]
    simpa using hp

variable (M C) in
/-- The trajectory of the play. -/
def pdTraj (p : Fin n → ℤ) : ℕ → Fin n → ℤ
  | 0 => p
  | t + 1 => match pdNext C (pdTraj p t) with
    | some σ => UGCharge.fire M (pdTraj p t) σ
    | none => pdTraj p t

lemma pdPlay_false_traj : ∀ f p, pdPlay M C f p = false → ∀ t ≤ f, (pdNext C (pdTraj M C p t)).isSome := by
  intro f
  induction f with
  | zero =>
    intro p h t ht
    obtain rfl : t = 0 := by omega
    simp only [pdPlay] at h
    simpa [pdTraj, Option.isSome_iff_ne_none] using h
  | succ f ih =>
    intro p h t ht
    cases hσ : pdNext C p with
    | none => simp [pdPlay, hσ] at h
    | some σ =>
      simp only [pdPlay, hσ] at h
      have shift : ∀ s, pdTraj M C p (s + 1) = pdTraj M C (UGCharge.fire M p σ) s := by
        intro s
        induction s with
        | zero => simp [pdTraj, hσ]
        | succ s ihs => rw [pdTraj, ihs]; rfl
      rcases Nat.eq_zero_or_pos t with rfl | htp
      · simp [pdTraj, hσ]
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rw [shift]
        exact ih _ h s (by omega)

/-- **Positive definite sets**: the play stops within `4n²` firings. -/
lemma pdTest_of_pd (hM : GCM M) (hpd : PDon M C) : pdTest M C = true := by
  classical
  by_contra hne
  rw [Bool.not_eq_true] at hne
  have hall := pdPlay_false_traj (4 * n ^ 2) (indC C) hne
  set q := pdTraj M C (indC C) with hq
  -- the chosen nodes, as elements of `C`
  have hCne : C.Nonempty := by
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (hall 0 (Nat.zero_le _))
    exact ⟨σ, (pdNext_some hσ).1⟩
  obtain ⟨σ0, hσ0⟩ := hCne
  let j : ℕ → C := fun t =>
    match h : pdNext C (q t) with
    | some σ => ⟨σ, (pdNext_some h).1⟩
    | none => ⟨σ0, hσ0⟩
  let P : ℕ → C → ℤ := fun t a => q t a
  have hstep : ∀ t < 4 * n ^ 2 + 1, P (t + 1) = UGCharge.fire (subM M C) (P t) (j t) := by
    intro t ht
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (hall t (by omega))
    funext a
    have hj : j t = ⟨σ, (pdNext_some hσ).1⟩ := by
      simp only [j]
      split
      · rename_i σ' h'; rw [hσ] at h'; cases h'; rfl
      · rename_i h'; rw [hσ] at h'; cases h'
    have hqt : q (t + 1) = UGCharge.fire M (q t) σ := by
      have h' := hσ; rw [hq] at h' ⊢; simp only [pdTraj, h']
    simp only [P, hqt, hj, UGCharge.fire, subM]
  have hleg : ∀ t < 4 * n ^ 2 + 1, 0 < P t (j t) := by
    intro t ht
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 (hall t (by omega))
    have hj : j t = ⟨σ, (pdNext_some hσ).1⟩ := by
      simp only [j]
      split
      · rename_i σ' h'; rw [hσ] at h'; cases h'; rfl
      · rename_i h'; rw [hσ] at h'; cases h'
    simp only [P, hj]
    exact (pdNext_some hσ).2
  have hlen := play_length_sq (gcm_subM hM C) hpd.posDefZ hstep hleg
  have hc : Fintype.card C ≤ n := by
    rw [Fintype.card_coe]; exact (card_le_univ _).trans (by simp)
  have : Fintype.card C ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hc 2
  omega

/-- **Not positive definite** (connected, positive semidefinite): the play never stops. -/
lemma pdTest_of_not_pd (hM : GCM M) (hc : Conn M C) (hpsd : PSDon M C) (hnpd : ¬ PDon M C) :
    pdTest M C = false := by
  classical
  unfold PDon at hnpd
  push Not at hnpd
  obtain ⟨x, hxC, hx0, hQ⟩ := hnpd
  have hQ0 : Q M x x = 0 := le_antisymm hQ (hpsd x hxC)
  set z : Fin n → ℤ := fun i => |x i| with hzdef
  have hzC : ∀ i, i ∉ C → z i = 0 := fun i hi => by simp [hzdef, hxC i hi]
  have hz0 : Q M z z = 0 := le_antisymm (hQ0 ▸ Q_abs_le' hM x) (hpsd z hzC)
  have hzne : z ≠ 0 := fun h => hx0 (funext fun i => abs_eq_zero.1 (congr_fun h i))
  -- `z` is positive on `C`
  have hzpos : ∀ d ∈ C, 0 < z d := by
    intro d hd
    rcases (abs_nonneg (x d)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := pd_of_proper hM hc hpsd hzC ⟨d, hd, h.symm⟩ hzne
      omega
  have hinv : ∀ σ ∈ C, ∑ i, z i * M i σ = 0 := by
    intro σ hσ
    have h := Q_zero_of_psdOn hM hpsd hzC hz0 (y := e σ) (fun i hi => by
      simp only [e, Pi.single_apply]; split_ifs with h'; · exact absurd (h' ▸ hσ) hi
      · rfl)
    rw [Q_symm hM, Q_e_left] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hM.symm]; ring
  obtain ⟨d, hd⟩ : C.Nonempty := by
    by_contra hCe
    rw [Finset.not_nonempty_iff_eq_empty] at hCe
    exact hzne (funext fun i => hzC i (by simp [hCe]))
  have hL : 0 < ∑ i, z i * indC C i := by
    have hle : ∀ i, 0 ≤ z i * indC C i := fun i => by
      unfold indC; split_ifs <;> simp [hzdef]
    have : z d * indC C d ≤ ∑ i, z i * indC C i :=
      Finset.single_le_sum (fun i _ => hle i) (Finset.mem_univ d)
    have h1 : z d * indC C d = z d := by simp [indC, hd]
    have := hzpos d hd
    omega
  exact pdPlay_false (fun i => abs_nonneg _) hzC hinv _ _ hL

/-- **The positive definiteness test is exact** on connected positive semidefinite sets. -/
theorem pdTest_iff (hM : GCM M) (hc : Conn M C) (hpsd : PSDon M C) : pdTest M C = true ↔ PDon M C := by
  constructor
  · intro h
    by_contra hnpd
    rw [pdTest_of_not_pd hM hc hpsd hnpd] at h
    exact Bool.false_ne_true h
  · exact pdTest_of_pd hM

end PD

/-! ### The invariant of the view -/

section Good

variable (M : Matrix (Fin n) (Fin n) ℤ) (p : Fin n → ℤ) (I B : Finset (Fin n)) (rst : Bool)
  (aff : Option (Finset (Fin n)))

/-- The affine-block clause of `Good`. -/
def affB : Bool :=
  match aff with
  | none => true
  | some C => decide (B = ∅) && decide (∃ σ ∈ I, C = compOfC M I σ) && !pdTest M C

/-- The positive-node clause of `GoodN`. -/
def affPosB : Bool :=
  match aff with
  | none => true
  | some C => decide (∃ τ ∈ C, 0 < p τ)

/-- **The decision of `GoodN`.** -/
def goodNB : Bool :=
  decide (∀ τ ∈ B, 0 < p τ) && decide (rst = false → B ⊆ I) && UGTest.psdTest M I && affB M I B aff &&
    decide (rst = true → B.Nonempty) && affPosB p aff

variable {M p I B rst aff}

/-- **`goodNB` decides `GoodN`** for a symmetric GCM. -/
theorem goodNB_iff (hM : GCM M) (h : ℝ) : goodNB M p I B rst aff = true ↔ GoodN M ⟨p, h, I, B, rst, aff⟩ := by
  classical
  have hpsdI : UGTest.psdTest M I = true ↔ PSDon M I := UGTest.psdTest_iff hM I
  have haff : PSDon M I → (affB M I B aff = true ↔
      ∀ C, aff = some C → B = ∅ ∧ ∃ σ ∈ I, C = compOf M I σ ∧ ¬ PDon M C) := by
    intro hpsd
    cases aff with
    | none => simp [affB]
    | some C =>
      simp only [affB, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Option.some.injEq,
        forall_eq', compOfC_eq]
      constructor
      · rintro ⟨⟨hB, σ, hσ, hC⟩, hpd⟩
        refine ⟨hB, σ, hσ, hC, fun h' => ?_⟩
        have hpsdC : PSDon M C := UGTest.psdOn_mono (hC ▸ compOf_sub I σ) hpsd
        have hcC : Conn M C := hC ▸ compOf_conn hM
        rw [(pdTest_iff hM hcC hpsdC).2 h'] at hpd
        exact absurd hpd (by decide)
      · rintro ⟨hB, σ, hσ, hC, hnpd⟩
        refine ⟨⟨hB, σ, hσ, hC⟩, ?_⟩
        have hpsdC : PSDon M C := UGTest.psdOn_mono (hC ▸ compOf_sub I σ) hpsd
        have hcC : Conn M C := hC ▸ compOf_conn hM
        exact pdTest_of_not_pd hM hcC hpsdC hnpd
  have hpos : affPosB p aff = true ↔ ∀ C, aff = some C → ∃ τ ∈ C, 0 < p τ := by
    cases aff with
    | none => simp [affPosB]
    | some C => simp [affPosB]
  constructor
  · intro hg
    simp only [goodNB, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hg
    have hpsd := hpsdI.1 h3
    exact ⟨⟨h1, h2, hpsd, (haff hpsd).1 h4, h5⟩, hpos.1 h6⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6⟩
    simp only [goodNB, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨h1, h2⟩, hpsdI.2 h3⟩, (haff h3).2 h4⟩, h5⟩, hpos.2 h6⟩

end Good

end QuiverMutation.E2E.A
