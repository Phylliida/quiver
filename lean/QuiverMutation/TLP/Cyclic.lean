import QuiverMutation.TLP.Defs
import QuiverMutation.COQ.Neville

/-!
# The cyclic class of a TLP order (milestone M2)

[NT, Prop 1.27] states that a totally linearly proper matrix is totally proper, without proof.
[P10-PROOF, "The cyclic class"] proves the stronger statement formalized here:

**`tlp_cyclic_totallyProper`**: the cyclic closure of a TLP order is totally proper [FN, Def 14.1].

Proof.
* A linear proper mutation `μ_k^±` closes to FN's proper mutation (`LStep.closes`): rotating the
  initial block of positions `≤ plusPos` (resp. `< minusPos`) to the end gives a cyclic
  representative `o₁` in which `k` has `In(k)` before and `Out(k)` after it, and `moveLast o₁ k`
  is a rotation of `μ_k^± o`. Rotations of an initial segment are recorded by potentials
  (`isPot_of_rotate`).
* Two cyclic representatives proper at `k` give the same cyclic class after mutation
  ([FN, Prop 6.4], `fn_prop_6_4`). Hence every member `q` of the proper mutation class of `(B, o)`,
  reached along a word `ks`, is cyclically wiggle equivalent to every linear realization of `ks`
  (`pmClass_wEquiv_lRun`). TLP supplies a linearly proper realization, so `q` is proper.

Corollaries: `tlp_inLambda` (prescribed windings on chordless cycles, [FN, Cor 14.10]),
`nt_prop_1_27` (a TLP matrix is totally proper), `tlp_wEquiv_of_totallyProper` (the TLP orders lie in
the unique totally proper cyclic class, [FN, Thm 14.3]).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Rotating an initial segment -/

/-- Moving an initial segment `S` of `o` to the end (keeping the order inside `S` and inside its
complement) adds the coboundary of the indicator of `S` to the wrap cochain. -/
lemma isPot_of_rotate {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (S : Fin n → Prop)
    [DecidablePred S] (hS : ∀ v w, S v → ¬ S w → opos o v < opos o w)
    (hsame : ∀ v w, (S v ↔ S w) → opos o v < opos o w → opos o' v < opos o' w)
    (hcross : ∀ v w, S v → ¬ S w → opos o' w < opos o' v) :
    IsPot B o o' (fun v => if S v then 1 else 0) := by
  intro v w hvw
  have hne := ne_of_joined hB hvw
  have e1 := opos_injective' o hne
  show eta B o' v w - eta B o v w = (if S v then 1 else 0) - (if S w then 1 else 0)
  by_cases hv : S v <;> by_cases hw : S w
  · rw [if_pos hv, if_pos hw]
    have hs : S v ↔ S w := iff_of_true hv hw
    rcases lt_or_gt_of_ne e1 with c | c
    · have := hsame v w hs c; unfold eta; split_ifs <;> omega
    · have := hsame w v hs.symm c; unfold eta; split_ifs <;> omega
  · rw [if_pos hv, if_neg hw]
    have := hS v w hv hw; have := hcross v w hv hw
    unfold eta; split_ifs <;> omega
  · rw [if_neg hv, if_pos hw]
    have := hS w v hw hv; have := hcross w v hw hv
    unfold eta; split_ifs <;> omega
  · rw [if_neg hv, if_neg hw]
    have hs : S v ↔ S w := iff_of_false hv hw
    rcases lt_or_gt_of_ne e1 with c | c
    · have := hsame v w hs c; unfold eta; split_ifs <;> omega
    · have := hsame w v hs.symm c; unfold eta; split_ifs <;> omega

/-- The key of the rotation moving the positions satisfying `p` (an initial segment) to the end. -/
def rotKey (o : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] (v : Fin n) : ℕ :=
  if p (opos o v) then opos o v + n else opos o v

lemma rotKey_injective (o : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] :
    Function.Injective (rotKey o p) := by
  intro v w h
  have hv := opos_lt o v; have hw := opos_lt o w
  unfold rotKey at h
  split_ifs at h <;> exact opos_injective o (by omega)

/-- The rotation moving the positions satisfying `p` to the end. -/
noncomputable def rotBy (o : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] :
    Equiv.Perm (Fin n) :=
  ofKey (rotKey o p) (rotKey_injective o p)

lemma rotBy_lt_iff (o : Equiv.Perm (Fin n)) (p : ℕ → Prop) [DecidablePred p] (v w : Fin n) :
    opos (rotBy o p) v < opos (rotBy o p) w ↔ rotKey o p v < rotKey o p w :=
  opos_ofKey_lt_iff _ _ v w

/-- A rotation of an initial segment is a cyclic wiggle equivalence. -/
lemma wEquiv_rotBy {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (p : ℕ → Prop)
    [DecidablePred p] (hp : ∀ a b, a ≤ b → p b → p a) : WEquiv B o (rotBy o p) := by
  refine wEquiv_of_pot hB (isPot_of_rotate hB (fun v => p (opos o v)) ?_ ?_ ?_)
  · intro v w hv hw
    by_contra hc
    exact hw (hp _ _ (not_lt.1 hc) hv)
  · intro v w hs hlt
    rw [rotBy_lt_iff]; unfold rotKey
    by_cases hv : p (opos o v)
    · rw [if_pos hv, if_pos (hs.1 hv)]; omega
    · rw [if_neg hv, if_neg (fun h => hv (hs.2 h))]; exact hlt
  · intro v w hv hw
    rw [rotBy_lt_iff]; unfold rotKey
    rw [if_pos hv, if_neg hw]
    have := opos_lt o w; omega

/-! ### A linear proper mutation closes to a cyclic proper mutation -/

/-- **`μ_k^+` closes to FN's proper mutation**: some cyclic representative `o₁` of `o` has `In(k)`
before `k` before `Out(k)`, and `moveLast o₁ k` is cyclically wiggle equivalent to `μ_k^+ o` (for the
matrix `μ_k B`). -/
theorem PlusAt.closes {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (h : PlusAt B o k) :
    ∃ o₁, WEquiv B o o₁ ∧ IsLinProperAt B o₁ k ∧
      WEquiv (mutate k B) (mutPlus B o k) (moveLast o₁ k) := by
  set P := plusPos B o k with hP
  set o₁ := rotBy o (fun a => a ≤ P) with ho₁
  have hkP : opos o k ≤ P := opos_le_plusPos o (Or.inr rfl)
  have hkey : ∀ v w, opos o₁ v < opos o₁ w ↔
      (if opos o v ≤ P then opos o v + n else opos o v) <
        (if opos o w ≤ P then opos o w + n else opos o w) := fun v w => rotBy_lt_iff o _ v w
  refine ⟨o₁, wEquiv_rotBy hB o _ (fun a b hab hb => le_trans hab hb), ⟨fun u hu => ?_, fun v hv => ?_⟩,
    wEquiv_of_pot (mutate_isSkew hB) (isPot_of_rotate (mutate_isSkew hB)
      (fun v => opos o v ≤ P) ?_ ?_ ?_)⟩
  · -- in-neighbours
    rw [hkey, if_pos hkP]
    have hne := opos_injective' o (ne_of_pos hB hu)
    by_cases hu' : opos o u ≤ P
    · rw [if_pos hu']
      rcases lt_or_gt_of_ne hne with c | c
      · omega
      · have := h.plusPos_lt hu c; omega
    · rw [if_neg hu']; have := opos_lt o u; omega
  · -- out-neighbours
    have h1 := (h v hv).1
    have h2 : opos o v ≤ P := opos_le_plusPos o (Or.inl hv)
    rw [hkey, if_pos hkP, if_pos h2]; omega
  · -- the segment is initial in `μ_k^+ o`
    intro v w hv hw
    have hwk : w ≠ k := fun e => hw (e ▸ hkP)
    by_cases hvk : v = k
    · subst hvk; rw [mutPlus_k_lt o hwk]; omega
    · rw [mutPlus_lt_iff_of_ne o hvk hwk]; omega
  · intro v w hs hlt
    by_cases hwk : w = k
    · subst hwk
      have hvk : v ≠ w := fun e => by subst e; exact lt_irrefl _ hlt
      exact moveLast_lt_k o₁ hvk
    by_cases hvk : v = k
    · subst hvk
      rw [mutPlus_k_lt o hwk] at hlt
      have := hs.1 hkP; omega
    rw [moveLast_lt_iff_of_ne o₁ hvk hwk, hkey]
    rw [mutPlus_lt_iff_of_ne o hvk hwk] at hlt
    by_cases hv : opos o v ≤ P
    · rw [if_pos hv, if_pos (hs.1 hv)]; omega
    · rw [if_neg hv, if_neg (fun h' => hv (hs.2 h'))]; exact hlt
  · intro v w hv hw
    have hwk : w ≠ k := fun e => hw (e ▸ hkP)
    by_cases hvk : v = k
    · subst hvk; exact moveLast_lt_k o₁ hwk
    rw [moveLast_lt_iff_of_ne o₁ hwk hvk, hkey, if_pos hv, if_neg hw]
    have := opos_lt o w; omega

/-- **`μ_k^-` closes to FN's proper mutation.** -/
theorem MinusAt.closes {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (h : MinusAt B o k) :
    ∃ o₁, WEquiv B o o₁ ∧ IsLinProperAt B o₁ k ∧
      WEquiv (mutate k B) (mutMinus B o k) (moveLast o₁ k) := by
  set M := minusPos B o k with hM
  set o₁ := rotBy o (fun a => a < M) with ho₁
  have hkM : M ≤ opos o k := minusPos_le_opos o (Or.inr rfl)
  have hkey : ∀ v w, opos o₁ v < opos o₁ w ↔
      (if opos o v < M then opos o v + n else opos o v) <
        (if opos o w < M then opos o w + n else opos o w) := fun v w => rotBy_lt_iff o _ v w
  refine ⟨o₁, wEquiv_rotBy hB o _ (fun a b hab hb => lt_of_le_of_lt hab hb),
    ⟨fun u hu => ?_, fun v hv => ?_⟩,
    wEquiv_of_pot (mutate_isSkew hB) (isPot_of_rotate (mutate_isSkew hB)
      (fun v => opos o v < M ∨ v = k) ?_ ?_ ?_)⟩
  · -- in-neighbours
    have h1 := (h u hu).1
    have h2 : M ≤ opos o u := minusPos_le_opos o (Or.inl hu)
    rw [hkey, if_neg (by omega), if_neg (by omega)]; exact h1
  · -- out-neighbours
    rw [hkey, if_neg (show ¬ opos o k < M by omega)]
    have hne := opos_injective' o (ne_of_pos hB hv)
    by_cases hv' : opos o v < M
    · rw [if_pos hv']; have := opos_lt o k; omega
    · rw [if_neg hv']
      rcases lt_or_gt_of_ne hne with c | c
      · exact c
      · have := h.lt_minusPos hv c; omega
  · -- the segment is initial in `μ_k^- o`
    intro v w hv hw
    push Not at hw
    obtain ⟨hw1, hwk⟩ := hw
    rcases hv with hv | rfl
    · by_cases hvk : v = k
      · subst hvk; rw [mutMinus_k_lt o hwk]; exact hw1
      · rw [mutMinus_lt_iff_of_ne o hvk hwk]; omega
    · rw [mutMinus_k_lt o hwk]; exact hw1
  · intro v w hs hlt
    by_cases hwk : w = k
    · subst hwk
      have hvk : v ≠ w := fun e => by subst e; exact lt_irrefl _ hlt
      exact moveLast_lt_k o₁ hvk
    by_cases hvk : v = k
    · subst hvk
      rw [mutMinus_k_lt o hwk] at hlt
      rcases hs.1 (Or.inr rfl) with h' | h'
      · omega
      · exact absurd h' hwk
    rw [moveLast_lt_iff_of_ne o₁ hvk hwk, hkey]
    rw [mutMinus_lt_iff_of_ne o hvk hwk] at hlt
    have hs' : opos o v < M ↔ opos o w < M := by
      constructor
      · intro h'; rcases hs.1 (Or.inl h') with h'' | h''
        · exact h''
        · exact absurd h'' hwk
      · intro h'; rcases hs.2 (Or.inl h') with h'' | h''
        · exact h''
        · exact absurd h'' hvk
    by_cases hv : opos o v < M
    · rw [if_pos hv, if_pos (hs'.1 hv)]; omega
    · rw [if_neg hv, if_neg (fun h' => hv (hs'.2 h'))]; exact hlt
  · intro v w hv hw
    push Not at hw
    obtain ⟨hw1, hwk⟩ := hw
    rcases hv with hv | rfl
    · by_cases hvk : v = k
      · subst hvk; exact moveLast_lt_k o₁ hwk
      rw [moveLast_lt_iff_of_ne o₁ hwk hvk, hkey, if_pos hv, if_neg (by omega)]
      have := opos_lt o w; omega
    · exact moveLast_lt_k o₁ hwk

/-- **A linear proper mutation closes to a cyclic proper mutation.** -/
theorem LStep.closes {B : Mat n} (hB : IsSkew B) {o o₂ : Equiv.Perm (Fin n)} {k : Fin n}
    (h : LStep B o k o₂) :
    ∃ o₁, WEquiv B o o₁ ∧ IsLinProperAt B o₁ k ∧ WEquiv (mutate k B) o₂ (moveLast o₁ k) := by
  cases h with
  | plus h => exact h.closes hB
  | minus h => exact h.closes hB

/-- A linear proper mutation is a step of FN's proper mutation class. -/
theorem LStep.pmClass {B : Mat n} (hB : IsSkew B) {o o₂ : Equiv.Perm (Fin n)} {k : Fin n}
    (h : LStep B o k o₂) : PMClass (B, o) (mutate k B, o₂) := by
  obtain ⟨o₁, h1, h2, h3⟩ := h.closes hB
  exact ((PMClass.of_wEquiv h1).tail (PMStep.mutation B o₁ k h2)).trans
    (PMClass.of_wEquiv (h3.symm (mutate_isSkew hB)))

/-- A linear run is a path in FN's proper mutation class. -/
theorem LRun.pmClass {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} {ks : List (Fin n)}
    (h : LRun B o ks o') : PMClass (B, o) (mutateSeq ks B, o') := by
  induction h with
  | nil h => exact PMClass.of_wEquiv h.wEquiv
  | cons hw hs hr ih =>
    exact (PMClass.of_wEquiv hw.wEquiv).trans ((hs.pmClass hB).trans (ih (mutate_isSkew hB)))

/-! ### Uniqueness of the cyclic class along a word -/

/-- **Every member of the proper mutation class of `(B, o)` is cyclically wiggle equivalent to every
linear realization of its word.** -/
theorem pmClass_wEquiv_lRun {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {q : Mat n × Equiv.Perm (Fin n)} (hq : PMClass (B, o) q) :
    ∃ ks : List (Fin n), q.1 = mutateSeq ks B ∧
      ∀ o', LRun B o ks o' → WEquiv q.1 o' q.2 := by
  induction hq with
  | refl =>
    refine ⟨[], rfl, fun o' h => ?_⟩
    cases h with
    | nil h => exact h.wEquiv.symm hB
  | tail _ hstep ih =>
    obtain ⟨ks, hks, hall⟩ := ih
    cases hstep with
    | wig B' o1 o2 hm =>
      exact ⟨ks, hks, fun o' h => (hall o' h).tail hm⟩
    | mutation B' o1 k hk =>
      simp only at hks hall
      subst hks
      refine ⟨ks ++ [k], by rw [mutateSeq_append]; rfl, fun o' h => ?_⟩
      have hB1 := mutateSeq_isSkew ks hB
      obtain ⟨o3, h3, h4⟩ := LRun.split ks h
      cases h4 with
      | cons hw hs hr =>
        cases hr with
        | nil hw' =>
          rename_i o5 o6
          have hB2 := mutate_isSkew (k := k) hB1
          have e1 : WEquiv (mutateSeq ks B) o5 o1 :=
            (hw.wEquiv.symm hB1).trans (hall o3 h3)
          obtain ⟨o7, h7, h7', h7''⟩ := hs.closes hB1
          have e2 := fn_prop_6_4 hB1 ((h7.symm hB1).trans e1) h7' hk
          show WEquiv (mutate k (mutateSeq ks B)) o' (moveLast o1 k)
          exact ((hw'.wEquiv.symm hB2).trans h7'').trans e2

/-! ### The theorem -/

/-- **[P10-PROOF, "The cyclic class", Lemma]** (the missing proof of [NT, Prop 1.27]): the cyclic
closure of a totally linearly proper order is totally proper [FN, Def 14.1]. -/
theorem tlp_cyclic_totallyProper {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (h : TLP B o) : TotallyProper B o := by
  intro q hq
  obtain ⟨ks, hq1, hall⟩ := pmClass_wEquiv_lRun hB hq
  obtain ⟨o', hr, hlp⟩ := h.2 ks
  have hw := hall o' hr
  have hsk : IsSkew q.1 := hq1 ▸ mutateSeq_isSkew ks hB
  intro j
  obtain ⟨o'', h1, h2⟩ := hlp j
  rw [← hq1] at h1 h2
  exact ⟨o'', (hw.symm hsk).trans h1.wEquiv, h2⟩

/-- A TLP order has the prescribed winding numbers on chordless cycles ([FN, Cor 14.10]). -/
theorem tlp_inLambda {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TLP B o) :
    InLambda B o :=
  fn_cor_14_10 hB (tlp_cyclic_totallyProper hB h)

/-- **[NT, Prop 1.27]** A totally linearly proper matrix is totally proper. -/
theorem nt_prop_1_27 {B : Mat n} (hB : IsSkew B) (h : ∃ o, TLP B o) : IsTotallyProperQuiver B := by
  obtain ⟨o, ho⟩ := h
  exact ⟨o, tlp_cyclic_totallyProper hB ho⟩

/-- All TLP orders lie in the totally proper cyclic class ([FN, Thm 14.3]). -/
theorem tlp_wEquiv_of_totallyProper {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : TLP B o) (h' : TotallyProper B o') : WEquiv B o o' :=
  fn_thm_14_3 hB (tlp_cyclic_totallyProper hB h) h'

/-- For a mutation-acyclic matrix the TLP orders lie in the cyclic class of `Λ(B)`
([Ne, Thm 1.1] with [FN, Cor 14.10]). -/
theorem tlp_wEquiv_of_inLambda {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o o' : Equiv.Perm (Fin n)} (h : TLP B o) (h' : InLambda B o') : WEquiv B o o' :=
  tlp_wEquiv_of_totallyProper hB h (totallyProper_of_inLambda hB hMA h')

end QuiverMutation.TLP
