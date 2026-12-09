import QuiverMutation.SkewUG.Pattern

/-!
# Conjecture UG for symmetrizable GCMs, relational form (SKEWUG, M4)

Copy of `UGRel.lean` with two matrices: the numbers game fires with `A` (`p_i ↦ p_i - a_ij p_j`), and the
strategy's PSD test uses `S` (for a symmetrizable GCM, `S = D·A`, the Gram matrix of the root system).

* `Step A S c i c'`: a legal step from `c` firing `i`, outside T-positions. A selection when `isSel c` (then
  `P := insert i P` if `S_P` is PSD, else the phase ends), a macro step inside `P` otherwise.
* `ug_rel_gen`: the UG selection count, given a pattern lemma for the pair `(A, S)`.
* **`ug_relS`**: for a symmetrizable GCM `A` with symmetrizer `d` and `S = D·A`, every run of length `T` from
  `P = ∅` with height `h₀ ≤ μ·B` makes at most `n + (n+1)·(n+1)^{10}·(2m+2)` selections,
  `m = 2310·(⌊log₂(2310·B)⌋+1)` (pattern lemma `pattern_lemmaS`).
-/

namespace QuiverMutation

namespace SkewUG

namespace RelS

set_option linter.unusedSectionVars false

open UGStrategy UGCharge

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A S : Matrix ι ι ℤ) (hα : ι → ℝ)

/-- A legal step of the strategy firing `i`. -/
structure Step (c : Cfg ι) (i : ι) (c' : Cfg ι) : Prop where
  nt : ¬ TPos hα c.p c.h
  pos : 0 < c.p i
  p' : c'.p = UGCharge.fire A c.p i
  h' : c'.h = c.h - (c.p i : ℝ) * hα i
  sel : isSel c → (PSDon S (insert i c.P) → c'.P = insert i c.P ∧ c'.mac = true) ∧
    (¬ PSDon S (insert i c.P) → c'.P = ∅ ∧ c'.mac = false)
  mac : ¬ isSel c → i ∈ c.P ∧ c'.P = c.P ∧ c'.mac = true

/-- A run of length `T`. -/
def Run (g : ℕ → Cfg ι) (j : ℕ → ι) (T : ℕ) : Prop := ∀ t < T, Step A S hα (g t) (j t) (g (t + 1))

/-- A reset: a selection whose new set is not PSD. -/
def IsReset (c : Cfg ι) (i : ι) : Prop := isSel c ∧ ¬ PSDon S (insert i c.P)

variable {A S hα}

lemma Step.allowed {c c' : Cfg ι} {i : ι} (h : Step A S hα c i c') : (c.p i : ℝ) * hα i < c.h := by
  by_contra hc; push Not at hc
  exact h.nt (Or.inr ⟨i, h.pos, hc⟩)

lemma Step.good {c c' : Cfg ι} {i : ι} (h : Step A S hα c i c') (hc : Good S c) : Good S c' := by
  by_cases hs : isSel c
  · by_cases hp : PSDon S (insert i c.P)
    · obtain ⟨h1, h2⟩ := (h.sel hs).1 hp
      exact ⟨fun hm => absurd (h2.symm.trans hm) (by decide), fun _ => h1 ▸ hp⟩
    · obtain ⟨h1, h2⟩ := (h.sel hs).2 hp
      exact ⟨fun _ => h1, fun hm => absurd (h2.symm.trans hm) (by decide)⟩
  · obtain ⟨-, h1, h2⟩ := h.mac hs
    have hmac : c.mac = true := by unfold isSel at hs; push Not at hs; exact hs.1
    exact ⟨fun hm => absurd (h2.symm.trans hm) (by decide), fun _ => h1 ▸ hc.2 hmac⟩

lemma Step.not_mem {c c' : Cfg ι} {i : ι} (h : Step A S hα c i c') (hc : Good S c) (hs : isSel c) :
    i ∉ c.P := by
  intro hmem
  cases hm : c.mac
  · rw [hc.1 hm] at hmem; simp at hmem
  · unfold isSel at hs; exact hs ⟨hm, i, hmem, h.pos⟩

section Run

variable {g : ℕ → Cfg ι} {j : ℕ → ι} {T : ℕ} (hr : Run A S hα g j T)
include hr

lemma good_run (h0 : Good S (g 0)) : ∀ t ≤ T, Good S (g t) := by
  intro t
  induction t with
  | zero => intro _; exact h0
  | succ t ih => intro ht; exact (hr t (by omega)).good (ih (by omega))

lemma h_pos (hc0 : 0 < (g 0).h) : ∀ t ≤ T, 0 < (g t).h := by
  intro t
  induction t with
  | zero => intro _; exact hc0
  | succ t ih =>
    intro ht
    have hs := hr t (by omega)
    rw [hs.h']; linarith [hs.allowed, ih (by omega)]

/-- Every node of `P` at time `t` was fired at some `s < t` with no reset in `[s, t)`. -/
lemma fired_of_mem (h0 : (g 0).P = ∅) :
    ∀ t ≤ T, ∀ i ∈ (g t).P, ∃ s < t, j s = i ∧ ∀ u, s ≤ u → u < t → ¬ IsReset S (g u) (j u) := by
  intro t
  induction t with
  | zero => intro _ i hi; simp [h0] at hi
  | succ t ih =>
    intro ht i hi
    have hs := hr t (by omega)
    have ext : ∀ s < t, j s = i → (∀ u, s ≤ u → u < t → ¬ IsReset S (g u) (j u)) →
        ¬ IsReset S (g t) (j t) → ∃ s < t + 1, j s = i ∧
          ∀ u, s ≤ u → u < t + 1 → ¬ IsReset S (g u) (j u) := by
      intro s hst hjs hno hnr
      refine ⟨s, by omega, hjs, fun u h1 h2 => ?_⟩
      rcases Nat.lt_or_ge u t with h | h
      · exact hno u h1 h
      · have : u = t := by omega
        subst this; exact hnr
    by_cases hsel : isSel (g t)
    · by_cases hp : PSDon S (insert (j t) (g t).P)
      · rw [((hs.sel hsel).1 hp).1, Finset.mem_insert] at hi
        have hnr : ¬ IsReset S (g t) (j t) := fun h => h.2 hp
        rcases hi with rfl | hi
        · exact ⟨t, Nat.lt_succ_self t, rfl, fun u h1 h2 => by
            have : u = t := by omega
            subst this; exact hnr⟩
        · obtain ⟨s, hst, hjs, hno⟩ := ih (by omega) i hi
          exact ext s hst hjs hno hnr
      · rw [((hs.sel hsel).2 hp).1] at hi; simp at hi
    · rw [(hs.mac hsel).2.1] at hi
      obtain ⟨s, hst, hjs, hno⟩ := ih (by omega) i hi
      exact ext s hst hjs hno (fun h => hsel h.1)

lemma play : UGCharge.Play A (fun t => (g t).p) j 0 T :=
  ⟨fun t _ ht => (hr t ht).p', fun t _ ht => (hr t ht).pos⟩

/-- The fired values sum to at most `h₀/μ`. -/
lemma sum_val_le {μ : ℝ} (hmin : ∀ i, μ ≤ hα i) (hc0 : 0 < (g 0).h) :
    μ * ((∑ t ∈ Finset.range T, (g t).p (j t) : ℤ) : ℝ) ≤ (g 0).h := by
  have key : ∀ t ≤ T, (g t).h ≤ (g 0).h - μ * ((∑ u ∈ Finset.range t, (g u).p (j u) : ℤ) : ℝ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have hs := hr t (by omega)
      have hv : (0 : ℝ) < (g t).p (j t) := by exact_mod_cast hs.pos
      have hh := hmin (j t)
      rw [Finset.sum_range_succ]
      push_cast at ih ⊢
      rw [hs.h']; nlinarith
  have := key T le_rfl
  have := h_pos hr hc0 T le_rfl
  linarith

open Classical in
/-- Selections versus resets, via the size of `P`. -/
lemma sel_le (hg : Good S (g 0)) :
    ((Finset.range T).filter fun t => isSel (g t) ∧ ¬ IsReset S (g t) (j t)).card ≤
      (g T).P.card + Fintype.card ι * ((Finset.range T).filter fun t => IsReset S (g t) (j t)).card := by
  have hgood := good_run hr hg
  suffices H : ∀ t ≤ T, ((Finset.range t).filter fun u => isSel (g u) ∧ ¬ IsReset S (g u) (j u)).card ≤
      (g t).P.card + Fintype.card ι * ((Finset.range t).filter fun u => IsReset S (g u) (j u)).card from
    H T le_rfl
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have ih := ih (by omega)
    have hs := hr t (by omega)
    have hgt := hgood t (by omega)
    rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
    by_cases hsel : isSel (g t)
    · by_cases hp : PSDon S (insert (j t) (g t).P)
      · have hnr : ¬ IsReset S (g t) (j t) := fun h => h.2 hp
        rw [if_pos ⟨hsel, hnr⟩, if_neg hnr, ((hs.sel hsel).1 hp).1,
          Finset.card_insert_of_notMem (hs.not_mem hgt hsel),
          Finset.card_insert_of_notMem (by simp)]
        omega
      · have hrs : IsReset S (g t) (j t) := ⟨hsel, hp⟩
        rw [if_neg (fun h => h.2 hrs), if_pos hrs, ((hs.sel hsel).2 hp).1,
          Finset.card_insert_of_notMem (by simp)]
        have := Finset.card_le_univ (g t).P
        simp only [Finset.card_empty]
        nlinarith
    · rw [if_neg (fun h => hsel h.1), if_neg (fun h => hsel h.1), (hs.mac hsel).2.1]
      exact ih

end Run

/-! ### Resets and phases -/

section Count

open Classical

variable {g : ℕ → Cfg ι} {j : ℕ → ι} {T : ℕ}

variable (S g j) in
/-- Reset times before `T`. -/
noncomputable def resets (T : ℕ) : Finset ℕ := (Finset.range T).filter fun t => IsReset S (g t) (j t)

variable (S g j) in
/-- Start of the phase containing `t`. -/
noncomputable def gs (T t : ℕ) : ℕ := ((resets S g j T).filter (· < t)).sup (· + 1)

lemma gs_mono (T : ℕ) : Monotone (gs S g j T) := by
  intro t t' h
  refine Finset.sup_mono fun u hu => ?_
  simp only [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, lt_of_lt_of_le hu.2 h⟩

lemma gs_le_of {t s : ℕ} (h : ∀ u ∈ resets S g j T, u < t → u < s) : gs S g j T t ≤ s := by
  unfold gs
  refine Finset.sup_le fun u hu => ?_
  simp only [Finset.mem_filter] at hu
  exact h u hu.1 hu.2

lemma gs_le (t : ℕ) : gs S g j T t ≤ t := gs_le_of fun _ _ h => h

lemma gs_succ {t : ℕ} (ht : t ∈ resets S g j T) : gs S g j T (t + 1) = t + 1 := by
  refine le_antisymm (gs_le _) ?_
  unfold gs
  exact Finset.le_sup (f := (· + 1)) (by simp only [Finset.mem_filter]; exact ⟨ht, by omega⟩)

lemma gs_end : gs S g j T (T + 1) ≤ T :=
  gs_le_of fun u hu _ => by simp only [resets, Finset.mem_filter, Finset.mem_range] at hu; exact hu.1

/-- **Reset count** for every run. -/
theorem reset_count (hr : Run A S hα g j T) (hA : UGCharge.OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {M : ℤ} (hM : 1 ≤ M) {W : Finset (Finset ι)} (vW : Finset ι → ι → ℤ)
    (hWit : ∀ K ∈ W, K.Nonempty ∧ UGCharge.Witness A K (vW K) M)
    (hPat : ∀ P, ¬ PSDon S P → ∃ K ∈ W, K ⊆ P) (h0 : (g 0).P = ∅)
    {Bn : ℤ} (hB : ∑ t ∈ Finset.range T, (g t).p (j t) ≤ Bn)
    {m : ℕ} (hm : M ^ (m + 1) * Bn < (M + 1) ^ m) :
    (resets S g j T).card ≤ W.card * (2 * m + 2) := by
  have hplay := play hr
  let w : ℕ → Finset ι := fun t =>
    if h : IsReset S (g t) (j t) then Classical.choose (hPat _ h.2) else ∅
  have hw : ∀ t ∈ resets S g j T, w t ∈ W ∧ w t ⊆ insert (j t) (g t).P := by
    intro t ht
    simp only [resets, Finset.mem_filter] at ht
    simp only [w, dif_pos ht.2]
    exact Classical.choose_spec (hPat _ ht.2.2)
  have hcard : (resets S g j T).card =
      ∑ K ∈ W, ((resets S g j T).filter (fun t => w t = K)).card :=
    Finset.card_eq_sum_card_fiberwise fun t ht => (hw t ht).1
  have hle : ∀ K ∈ W, ((resets S g j T).filter (fun t => w t = K)).card ≤ 2 * m + 2 := by
    intro K hK
    obtain ⟨hne, hWK⟩ := hWit K hK
    refine UGCharge.card_charged hA hdiag hne hM hWK hplay (R := T + 1) (gs_mono (S := S) (g := g) (j := j) T)
      (gs_end (S := S) (g := g) (j := j)) ?_ ?_ ?_ hm
    · intro t ht
      simp only [Finset.mem_filter, resets, Finset.mem_range] at ht
      have := ht.1.1
      omega
    · intro t ht i hi
      simp only [Finset.mem_filter] at ht
      obtain ⟨htr, rfl⟩ := ht
      rw [gs_succ htr]
      have htT : t < T := by simp only [resets, Finset.mem_filter, Finset.mem_range] at htr; exact htr.1
      have hsub := (hw t htr).2 hi
      rw [Finset.mem_insert] at hsub
      rcases hsub with rfl | hiP
      · exact ⟨t, gs_le t, Nat.lt_succ_self t, rfl⟩
      · obtain ⟨s, hst, hjs, hno⟩ := fired_of_mem hr h0 t htT.le i hiP
        refine ⟨s, gs_le_of fun u hu hut => ?_, by omega, hjs⟩
        by_contra hus; push Not at hus
        simp only [resets, Finset.mem_filter] at hu
        exact hno u hus hut hu.2
    · intro t ht
      have htT : t < T := by
        simp only [Finset.mem_filter, resets, Finset.mem_range] at ht; exact ht.1.1
      have h2 : gs S g j T (t + 1) ≤ T :=
        (gs_mono T (show t + 1 ≤ T + 1 by omega)).trans gs_end
      refine (UGCharge.DK_le_sum (hplay.mono (Nat.zero_le _) h2) K).trans (le_trans ?_ hB)
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro u hu
        simp only [Finset.mem_Ico, Finset.mem_range] at hu ⊢
        omega
      · intro u hu _
        simp only [Finset.mem_range] at hu
        exact (hr u hu).pos.le
  have hsum := Finset.sum_le_sum hle
  rw [← hcard, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

/-- **UG count for runs with separate firing and PSD-test matrices.** Every legal run (`Step A S`) of length
`T` from `P = ∅`, with height `h₀ ≤ μ·B` and node heights `≥ μ > 0`, makes at most
`n + (n+1)·((n+1)^{dd}·(2m+2))` selections, `m = M·(⌊log₂(M·B)⌋+1)`, provided every non-`S`-PSD set
contains a witness set for `A` of size `≤ dd` with entries `≤ M`. -/
theorem ug_rel_gen (hr : Run A S hα g j T) (hoff : UGCharge.OffNonpos A) (hdiag : ∀ i, A i i = 2)
    {dd M : ℕ} (hM : 1 ≤ M)
    (hPat0 : ∀ P, ¬ PSDon S P → ∃ K ⊆ P, K.Nonempty ∧ K.card ≤ dd ∧ ∃ v, UGCharge.Witness A K v M)
    {μ : ℝ} (hμ : 0 < μ) (hmin : ∀ i, μ ≤ hα i) (h0 : (g 0).P = ∅) (hc0 : 0 < (g 0).h) {B : ℕ}
    (hB : (g 0).h ≤ μ * B) :
    ((Finset.range T).filter fun t => isSel (g t)).card ≤
      Fintype.card ι + (Fintype.card ι + 1) * ((Fintype.card ι + 1) ^ dd * (2 * mexp M B + 2)) := by
  set W := Wd A dd (M : ℤ)
  have hWit : ∀ K ∈ W, K.Nonempty ∧ UGCharge.Witness A K (vWd A (M : ℤ) K) (M : ℤ) := by
    intro K hK
    simp only [W, Wd, Finset.mem_filter, Finset.mem_univ, true_and] at hK
    refine ⟨hK.1, ?_⟩
    simp only [vWd, dif_pos hK.2.2]
    exact Classical.choose_spec hK.2.2
  have hPat : ∀ P, ¬ PSDon S P → ∃ K ∈ W, K ⊆ P := by
    intro P hP
    obtain ⟨K, hKP, h1, h2, v, hv⟩ := hPat0 P hP
    refine ⟨K, ?_, hKP⟩
    simp only [W, Wd, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h1, h2, v, hv⟩
  have hsum : ∑ t ∈ Finset.range T, (g t).p (j t) ≤ (B : ℤ) := by
    have h := sum_val_le hr hmin hc0
    have : ((∑ t ∈ Finset.range T, (g t).p (j t) : ℤ) : ℝ) ≤ (B : ℝ) := by
      by_contra hc; push Not at hc; nlinarith
    exact_mod_cast this
  have hm : (M : ℤ) ^ (mexp M B + 1) * (B : ℤ) < ((M : ℤ) + 1) ^ mexp M B := by
    exact_mod_cast mexp_spec M B hM
  have hR := reset_count hr hoff hdiag (by exact_mod_cast hM) (vWd A (M : ℤ)) hWit hPat h0 hsum hm
  have hg : Good S (g 0) := ⟨fun _ => h0, fun _ x hx => by
    have : x = 0 := funext fun i => hx i (by simp [h0])
    subst this; simp [UGFinite.Q]⟩
  have hS := sel_le hr hg
  have hP := Finset.card_le_univ (g T).P
  have hsub : ((Finset.range T).filter fun t => isSel (g t)) ⊆
      ((Finset.range T).filter fun t => isSel (g t) ∧ ¬ IsReset S (g t) (j t)) ∪ resets S g j T := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union, resets] at ht ⊢
    by_cases hrs : IsReset S (g t) (j t)
    · exact Or.inr ⟨ht.1, hrs⟩
    · exact Or.inl ⟨ht.1, ht.2, hrs⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.range T).filter fun t => IsReset S (g t) (j t)).card = (resets S g j T).card := rfl
  rw [h2] at hS
  have hW : W.card ≤ (Fintype.card ι + 1) ^ dd := by
    refine le_trans (Finset.card_le_card fun K hK => ?_) (card_small dd)
    simp only [W, Wd, Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
    exact hK.2.1
  have hR' : (resets S g j T).card ≤ (Fintype.card ι + 1) ^ dd * (2 * mexp M B + 2) :=
    hR.trans (Nat.mul_le_mul_right _ hW)
  have e1 : (Fintype.card ι + 1) * (resets S g j T).card =
      Fintype.card ι * (resets S g j T).card + (resets S g j T).card := by ring
  have e2 := Nat.mul_le_mul_left (Fintype.card ι + 1) hR'
  linarith

/-- **Conjecture UG for symmetrizable generalized Cartan matrices (relational form).** Let `A` be a
symmetrizable GCM with symmetrizer `d`. In the height-bounded numbers game of `A` (firing
`p_i ↦ p_i - a_ij p_j`), with the phase strategy whose PSD test is on `D·A`, every legal run of length `T`
from `P = ∅`, with height `h₀ ≤ μ·B` and node heights `≥ μ > 0`, makes at most
`n + (n+1)·((n+1)^{10}·(2m+2))` selections, `m = 2310·(⌊log₂(2310·B)⌋+1)`. The constants do not depend
on `d`. -/
theorem ug_relS {d : ι → ℤ} (hA : SGCM A d) (hr : Run A (DA A d) hα g j T) {μ : ℝ} (hμ : 0 < μ)
    (hmin : ∀ i, μ ≤ hα i) (h0 : (g 0).P = ∅) (hc0 : 0 < (g 0).h) {B : ℕ} (hB : (g 0).h ≤ μ * B) :
    ((Finset.range T).filter fun t => isSel (g t)).card ≤
      Fintype.card ι + (Fintype.card ι + 1) * ((Fintype.card ι + 1) ^ 10 * (2 * mexp 2310 B + 2)) :=
  ug_rel_gen hr hA.off hA.diag (dd := 10) (M := 2310) (by norm_num)
    (fun P hP => by
      obtain ⟨K, hKP, h1, h2, v, hv⟩ := pattern_lemmaS hA P hP
      exact ⟨K, hKP, h1, h2, v, by exact_mod_cast hv⟩)
    hμ hmin h0 hc0 hB

end Count

end RelS

end SkewUG

end QuiverMutation
