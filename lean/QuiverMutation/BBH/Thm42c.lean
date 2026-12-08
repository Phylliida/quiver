import QuiverMutation.BBH.CompEq4

/-!
# Beineke–Brüstle–Hille, Theorem 4.2 c): the connected components of `V(C)`

A. Beineke, T. Brüstle, L. Hille, *Cluster-cyclic quivers with three vertices and the Markov
equation*, Algebr. Represent. Theory 14 (2011) (arXiv:math/0612213), Thm 4.2 c):

|           | conn. comp. of `V(C)` | conn. comp. of `V(C)_smooth` | compact conn. comp. |
|-----------|----|----|----|
| `C < 0`     | 4  | 4  | 0  |
| `C = 0`     | 5  | 5  | 1  |
| `0 < C < 4` | 5  | 5  | 1  |
| `C = 4`     | 1  | 5  | 0  |
| `C > 4`     | 1  | 1  | 0  |

`nComp S` is the number of connected components of the subspace `S ⊆ ℝ³`; `compactComps S` is the set
of compact connected components of `S`. **`bbh_thm_4_2c`** proves the table (compact components of
`V(C)` and of `V(C)_smooth`).
-/

namespace QuiverMutation.BBH

open Set

/-- The number of connected components of a subspace of `ℝ³`. -/
noncomputable def nComp (S : Set R3) : ℕ := Nat.card (ConnectedComponents S)

/-- The compact connected components of `S`. -/
def compactComps (S : Set R3) : Set (Set R3) :=
  {K | ∃ p ∈ S, connectedComponentIn S p = K ∧ IsCompact K}

lemma VCs_eq_of_ne {C : ℝ} (hC : C ≠ 4) : VCs C = VC C := by
  ext p
  refine ⟨fun h => h.1, fun h => ⟨h, fun hs => hC ?_⟩⟩
  have := fM_of_mem_singSet hs
  simp only [VC, mem_setOf_eq] at h; rw [← h, this]

lemma nComp_of_preconnected {S : Set R3} (hS : IsPreconnected S) (hne : S.Nonempty) :
    nComp S = 1 := by
  obtain ⟨p, hp⟩ := hne
  unfold nComp
  rw [card_components_of_label (fun _ : S => (0 : Fin 1)) continuous_const
    (fun i => ⟨⟨p, hp⟩, Subsingleton.elim _ _⟩) (fun i => ?_), Fintype.card_fin]
  have : (fun _ : S => (0 : Fin 1)) ⁻¹' {i} = {x : S | (x : R3) ∈ S} := by
    ext x; simp [Subsingleton.elim i 0]
  rw [this]; exact isPreconnected_subtype_of subset_rfl hS

/-! ### `V(4)_smooth` has five components -/

/-- The five pieces of `V(4)_smooth`. -/
def Q4 : Fin 5 → Set R3
  | 0 => B4o
  | 1 => U4pp
  | 2 => {p | p ∈ VCs 4 ∧ 2 ≤ p.1 ∧ p.2.1 ≤ -2 ∧ p.2.2 ≤ -2}
  | 3 => {p | p ∈ VCs 4 ∧ p.1 ≤ -2 ∧ 2 ≤ p.2.1 ∧ p.2.2 ≤ -2}
  | 4 => {p | p ∈ VCs 4 ∧ p.1 ≤ -2 ∧ p.2.1 ≤ -2 ∧ 2 ≤ p.2.2}

lemma Q4_sg {g : R3 → R3} (hinv : ∀ p, g (g p) = p) (hg : ∀ p, p ∈ VCs 4 → g p ∈ VCs 4)
    {Q : Set R3} (hQ : ∀ p, p ∈ Q ↔ p ∈ VCs 4 ∧ g p ∈ U4pp) : Q = g '' U4pp := by
  ext p
  rw [hQ]
  constructor
  · rintro ⟨-, h⟩; exact ⟨g p, h, hinv p⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨hg q hq.1, by rw [hinv]; exact hq⟩

lemma Q4_2 : Q4 2 = sgA '' U4pp := by
  apply Q4_sg sgA_sgA (fun p hp => sg_VCs fM_sgA (fun _ h => sgA_singSet h) sgA_sgA hp)
  intro p
  simp only [Q4, mem_setOf_eq, U4pp, sgA]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, sg_VCs fM_sgA (fun _ h => sgA_singSet h) sgA_sgA hp, h1, by linarith, by linarith⟩
  · rintro ⟨hp, -, h1, h2, h3⟩; exact ⟨hp, h1, by linarith, by linarith⟩

lemma Q4_3 : Q4 3 = sgB '' U4pp := by
  apply Q4_sg sgB_sgB (fun p hp => sg_VCs fM_sgB (fun _ h => sgB_singSet h) sgB_sgB hp)
  intro p
  simp only [Q4, mem_setOf_eq, U4pp, sgB]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, sg_VCs fM_sgB (fun _ h => sgB_singSet h) sgB_sgB hp, by linarith, h2, by linarith⟩
  · rintro ⟨hp, -, h1, h2, h3⟩; exact ⟨hp, by linarith, h2, by linarith⟩

lemma Q4_4 : Q4 4 = sgC '' U4pp := by
  apply Q4_sg sgC_sgC (fun p hp => sg_VCs fM_sgC (fun _ h => sgC_singSet h) sgC_sgC hp)
  intro p
  simp only [Q4, mem_setOf_eq, U4pp, sgC]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, sg_VCs fM_sgC (fun _ h => sgC_singSet h) sgC_sgC hp, by linarith, by linarith, h3⟩
  · rintro ⟨hp, -, h1, h2, h3⟩; exact ⟨hp, by linarith, by linarith, h3⟩

lemma Q4_sub (i : Fin 5) : Q4 i ⊆ VCs 4 := by
  fin_cases i
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1
  · exact fun p hp => hp.1

lemma Q4_preconnected (i : Fin 5) : IsPreconnected (Q4 i) := by
  fin_cases i
  · exact B4o_preconnected
  · exact U4pp_preconnected
  · show IsPreconnected (Q4 2); rw [Q4_2]; exact U4pp_preconnected.image _ continuous_sgA.continuousOn
  · show IsPreconnected (Q4 3); rw [Q4_3]; exact U4pp_preconnected.image _ continuous_sgB.continuousOn
  · show IsPreconnected (Q4 4); rw [Q4_4]; exact U4pp_preconnected.image _ continuous_sgC.continuousOn

lemma two00_mem_B4o : ((2, 0, 0) : R3) ∈ B4o :=
  small_mem_B4o (by simp [VC, fM]; norm_num) (Or.inr (Or.inl (by norm_num)))

lemma Q4_nonempty (i : Fin 5) : (Q4 i).Nonempty := by
  have hU : U4pp.Nonempty := ⟨_, D4_mem_U (by norm_num : (2 : ℝ) < 3)⟩
  fin_cases i
  · exact ⟨_, two00_mem_B4o⟩
  · exact hU
  · show (Q4 2).Nonempty; rw [Q4_2]; exact hU.image _
  · show (Q4 3).Nonempty; rw [Q4_3]; exact hU.image _
  · show (Q4 4).Nonempty; rw [Q4_4]; exact hU.image _

lemma Q4_exists {p : R3} (hp : p ∈ VCs 4) : ∃ i, p ∈ Q4 i := by
  rcases dichotomy_eq4 hp.1 with h | h
  · exact ⟨0, hp, h⟩
  · rcases unbounded_cases hp h with h' | h' | h' | h'
    · exact ⟨1, h'⟩
    · refine ⟨2, ?_⟩; rw [Q4_2]; exact ⟨sgA p, h', sgA_sgA p⟩
    · refine ⟨3, ?_⟩; rw [Q4_3]; exact ⟨sgB p, h', sgB_sgB p⟩
    · refine ⟨4, ?_⟩; rw [Q4_4]; exact ⟨sgC p, h', sgC_sgC p⟩

lemma Q4_unique {p : R3} {i j : Fin 5} (hi : p ∈ Q4 i) (hj : p ∈ Q4 j) : i = j := by
  -- points of `B°` have a coordinate of absolute value `< 2`, the others have all `≥ 2`
  have hB : ∀ {q : R3}, q ∈ B4o → ¬ (2 ≤ |q.1| ∧ 2 ≤ |q.2.1| ∧ 2 ≤ |q.2.2|) := fun hq h => by
    rcases B4o_small hq with h' | h' | h' <;> linarith [h.1, h.2.1, h.2.2]
  fin_cases i <;> fin_cases j <;> simp only [Q4, mem_setOf_eq, U4pp, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue] at hi hj ⊢ <;>
    first
    | rfl
    | (exfalso
       first
       | (apply hB hi; refine ⟨?_, ?_, ?_⟩ <;>
            first | (rw [abs_of_pos (by linarith)]; linarith) | (rw [abs_of_neg (by linarith)]; linarith))
       | (apply hB hj; refine ⟨?_, ?_, ?_⟩ <;>
            first | (rw [abs_of_pos (by linarith)]; linarith) | (rw [abs_of_neg (by linarith)]; linarith))
       | linarith [hi.2.1, hi.2.2.1, hi.2.2.2, hj.2.1, hj.2.2.1, hj.2.2.2])

/-- The open set for `U°₊₊₊`. -/
def O1set : Set R3 :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ (2 < |p.1| ∨ 2 < |p.2.1| ∨ 2 < |p.2.2|)}

/-- The open sets cutting out the pieces. -/
def O4 : Fin 5 → Set R3
  | 0 => {p | |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2}
  | 1 => O1set
  | 2 => sgA ⁻¹' O1set
  | 3 => sgB ⁻¹' O1set
  | 4 => sgC ⁻¹' O1set

lemma isOpen_O1 : IsOpen O1set := by
  simp only [O1set, setOf_and, setOf_or]
  refine (isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const (by fun_prop)).inter ((isOpen_lt continuous_const (by fun_prop)).union
    ((isOpen_lt continuous_const (by fun_prop)).union (isOpen_lt continuous_const (by fun_prop))))))

lemma isOpen_O4 (i : Fin 5) : IsOpen (O4 i) := by
  fin_cases i
  · show IsOpen {p : R3 | |p.1| < 2 ∨ |p.2.1| < 2 ∨ |p.2.2| < 2}
    simp only [setOf_or]
    exact (isOpen_lt (by fun_prop) continuous_const).union ((isOpen_lt (by fun_prop) continuous_const).union
      (isOpen_lt (by fun_prop) continuous_const))
  · exact isOpen_O1
  · exact isOpen_O1.preimage continuous_sgA
  · exact isOpen_O1.preimage continuous_sgB
  · exact isOpen_O1.preimage continuous_sgC

lemma U4pp_iff {q : R3} (hq : q ∈ VCs 4) :
    q ∈ U4pp ↔ (0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧ (2 < |q.1| ∨ 2 < |q.2.1| ∨ 2 < |q.2.2|)) := by
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    by_contra h; push Not at h
    exact hq.2 (all_two_sing hq.1 ⟨le_antisymm h.1 (by rw [abs_of_pos (by linarith)]; exact h1),
      le_antisymm h.2.1 (by rw [abs_of_pos (by linarith)]; exact h2),
      le_antisymm h.2.2 (by rw [abs_of_pos (by linarith)]; exact h3)⟩)
  · rintro ⟨h1, h2, h3, h4⟩
    rcases dichotomy_eq4 hq.1 with h | h
    · exfalso; rcases h4 with h4 | h4 | h4 <;> linarith [h.1, h.2.1, h.2.2]
    · refine ⟨hq, ?_, ?_, ?_⟩
      · rw [abs_of_pos h1] at h; exact h.1
      · rw [abs_of_pos h2] at h; exact h.2.1
      · rw [abs_of_pos h3] at h; exact h.2.2

lemma Q4_iff_O4 {p : R3} (hp : p ∈ VCs 4) (i : Fin 5) : p ∈ Q4 i ↔ p ∈ O4 i := by
  have sgVA := sg_VCs fM_sgA (fun _ h => sgA_singSet h) sgA_sgA hp
  have sgVB := sg_VCs fM_sgB (fun _ h => sgB_singSet h) sgB_sgB hp
  have sgVC := sg_VCs fM_sgC (fun _ h => sgC_singSet h) sgC_sgC hp
  fin_cases i
  · exact ⟨fun h => B4o_small h, fun h => small_mem_B4o hp.1 h⟩
  · exact U4pp_iff hp
  · show p ∈ Q4 2 ↔ p ∈ sgA ⁻¹' O1set
    rw [Q4_2, mem_preimage]
    show _ ↔ sgA p ∈ {p : R3 | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ _}
    rw [mem_setOf_eq, ← U4pp_iff sgVA]
    exact ⟨fun ⟨q, hq, e⟩ => by rw [← e, sgA_sgA]; exact hq, fun h => ⟨sgA p, h, sgA_sgA p⟩⟩
  · show p ∈ Q4 3 ↔ p ∈ sgB ⁻¹' O1set
    rw [Q4_3, mem_preimage]
    show _ ↔ sgB p ∈ {p : R3 | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ _}
    rw [mem_setOf_eq, ← U4pp_iff sgVB]
    exact ⟨fun ⟨q, hq, e⟩ => by rw [← e, sgB_sgB]; exact hq, fun h => ⟨sgB p, h, sgB_sgB p⟩⟩
  · show p ∈ Q4 4 ↔ p ∈ sgC ⁻¹' O1set
    rw [Q4_4, mem_preimage]
    show _ ↔ sgC p ∈ {p : R3 | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ _}
    rw [mem_setOf_eq, ← U4pp_iff sgVC]
    exact ⟨fun ⟨q, hq, e⟩ => by rw [← e, sgC_sgC]; exact hq, fun h => ⟨sgC p, h, sgC_sgC p⟩⟩

/-- The label of a point of `V(4)_smooth`. -/
noncomputable def labS (p : VCs 4) : Fin 5 := Classical.choose (Q4_exists p.2)

lemma labS_iff (p : VCs 4) (i : Fin 5) : labS p = i ↔ (p : R3) ∈ Q4 i := by
  have hs := Classical.choose_spec (Q4_exists p.2)
  exact ⟨by rintro rfl; exact hs, fun h => Q4_unique hs h⟩

/-- **`V(4)_smooth` has five connected components.** -/
theorem card_components_VCs4 : nComp (VCs 4) = 5 := by
  unfold nComp
  have hc : Continuous labS := by
    apply continuous_discrete_rng.2
    intro i
    have : labS ⁻¹' {i} = Subtype.val ⁻¹' O4 i := by
      ext p; simp only [mem_preimage, mem_singleton_iff, labS_iff, Q4_iff_O4 p.2]
    rw [this]; exact (isOpen_O4 i).preimage continuous_subtype_val
  rw [card_components_of_label labS hc ?_ ?_, Fintype.card_fin]
  · intro i
    obtain ⟨p, hp⟩ := Q4_nonempty i
    exact ⟨⟨p, Q4_sub i hp⟩, (labS_iff _ i).2 hp⟩
  · intro i
    have : labS ⁻¹' {i} = {p : VCs 4 | (p : R3) ∈ Q4 i} := by ext p; simp [labS_iff]
    rw [this]; exact isPreconnected_subtype_of (Q4_sub i) (Q4_preconnected i)

/-! ### Compact components for `C ≥ 4` -/

lemma connectedComponentIn_B4o {p : R3} (hp : p ∈ B4o) : connectedComponentIn (VCs 4) p = B4o := by
  apply subset_antisymm _ (B4o_preconnected.subset_connectedComponentIn hp (fun q hq => hq.1))
  intro q hq
  have hK := isPreconnected_connectedComponentIn (F := VCs 4) (x := p)
  have hKV : connectedComponentIn (VCs 4) p ⊆ VCs 4 := connectedComponentIn_subset _ _
  have hU := isOpen_O4 0
  have hW : IsOpen {r : R3 | 2 < |r.1| ∨ 2 < |r.2.1| ∨ 2 < |r.2.2|} := by
    simp only [setOf_or]
    exact (isOpen_lt continuous_const (by fun_prop)).union ((isOpen_lt continuous_const
      (by fun_prop)).union (isOpen_lt continuous_const (by fun_prop)))
  have hcov : connectedComponentIn (VCs 4) p ⊆ O4 0 ∪ {r | 2 < |r.1| ∨ 2 < |r.2.1| ∨ 2 < |r.2.2|} := by
    intro r hr
    have hrV := hKV hr
    by_cases h : |r.1| < 2 ∨ |r.2.1| < 2 ∨ |r.2.2| < 2
    · exact Or.inl h
    · right; push Not at h
      by_contra h'; simp only [mem_setOf_eq, not_or, not_lt] at h'
      exact hrV.2 (all_two_sing hrV.1 ⟨le_antisymm h'.1 h.1, le_antisymm h'.2.1 h.2.1,
        le_antisymm h'.2.2 h.2.2⟩)
  have hqV := hKV hq
  by_cases hq0 : q ∈ O4 0
  · exact small_mem_B4o hqV.1 hq0
  · exfalso
    have hqW : q ∈ {r : R3 | 2 < |r.1| ∨ 2 < |r.2.1| ∨ 2 < |r.2.2|} := by
      rcases hcov hq with h | h
      · exact absurd h hq0
      · exact h
    obtain ⟨r, hrK, hr1, hr2⟩ := hK _ _ hU hW hcov ⟨p, mem_connectedComponentIn hp.1, B4o_small hp⟩
      ⟨q, hq, hqW⟩
    have hrB := small_mem_B4o (hKV hrK).1 hr1
    simp only [mem_setOf_eq] at hr2
    rcases hr2 with h | h | h <;> linarith [hrB.2.1, hrB.2.2.1, hrB.2.2.2]

lemma not_isCompact_B4o : ¬ IsCompact B4o := by
  intro hK
  have := hK.isClosed.closure_eq ▸ two_mem_closure_B4o
  exact this.1.2 (by simp [singSet])

lemma compactComps_VCs4 : compactComps (VCs 4) = ∅ := by
  ext K
  simp only [compactComps, mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro p hp rfl hK
  by_cases hB : p ∈ B4o
  · rw [connectedComponentIn_B4o hB] at hK; exact not_isCompact_B4o hK
  · have hcube := (bbh_thm_4_2d_compact 4).2 p hp hK p (mem_connectedComponentIn hp)
    exact hB ⟨hp, hcube⟩

lemma compactComps_of_unbounded {S : Set R3} {C : ℝ} (hS : S = VC C) (hpre : IsPreconnected S)
    {q : R3} (hq : q ∈ S) (hq2 : 2 < |q.1|) : compactComps S = ∅ := by
  ext K
  simp only [compactComps, mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  rintro p hp rfl hK
  have hcomp : connectedComponentIn S p = S :=
    subset_antisymm (connectedComponentIn_subset _ _) (hpre.subset_connectedComponentIn hp subset_rfl)
  subst hS
  have := (bbh_thm_4_2d_compact C).1 p hp hK q (by rw [hcomp]; exact hq)
  linarith [this.1]

/-! ### The table -/

lemma compactComps_lt4 {C : ℝ} (hC : C < 4) :
    compactComps (VC C) = if 0 ≤ C then {Bpart C} else ∅ := by
  obtain ⟨h1, h2, h3⟩ := compact_components_lt4 hC
  ext K
  simp only [compactComps, mem_setOf_eq]
  split_ifs with h0
  · simp only [mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, rfl, hK⟩; exact h2 p ((h1 p hp).1 hK)
    · rintro rfl
      obtain ⟨p, hp⟩ := (h3).2 h0
      exact ⟨p, hp.1, h2 p hp, by rw [← h2 p hp]; exact (h1 p hp.1).2 hp⟩
  · simp only [mem_empty_iff_false, iff_false, not_exists, not_and]
    rintro p hp rfl hK
    have := (h1 p hp).1 hK
    exact h0 ((h3).1 ⟨p, this⟩)

/-- **BBH Theorem 4.2 c).** The numbers of connected components of `V(C)` and of `V(C)_smooth`, and the
compact connected components (of `V(C)` and of `V(C)_smooth`), as in the table of the paper. -/
theorem bbh_thm_4_2c (C : ℝ) :
    (C < 0 → nComp (VC C) = 4 ∧ nComp (VCs C) = 4 ∧
      compactComps (VC C) = ∅ ∧ compactComps (VCs C) = ∅) ∧
    (C = 0 → nComp (VC C) = 5 ∧ nComp (VCs C) = 5 ∧
      (compactComps (VC C)).ncard = 1 ∧ (compactComps (VCs C)).ncard = 1) ∧
    (0 < C → C < 4 → nComp (VC C) = 5 ∧ nComp (VCs C) = 5 ∧
      (compactComps (VC C)).ncard = 1 ∧ (compactComps (VCs C)).ncard = 1) ∧
    (C = 4 → nComp (VC C) = 1 ∧ nComp (VCs C) = 5 ∧
      compactComps (VC C) = ∅ ∧ compactComps (VCs C) = ∅) ∧
    (4 < C → nComp (VC C) = 1 ∧ nComp (VCs C) = 1 ∧
      compactComps (VC C) = ∅ ∧ compactComps (VCs C) = ∅) := by
  have mid : 0 ≤ C → C < 4 → nComp (VC C) = 5 ∧ nComp (VCs C) = 5 ∧
      (compactComps (VC C)).ncard = 1 ∧ (compactComps (VCs C)).ncard = 1 := by
    intro h0 h4
    have hne : C ≠ 4 := by linarith
    have hcc : compactComps (VC C) = {Bpart C} := by rw [compactComps_lt4 h4, if_pos h0]
    refine ⟨card_components_0_4 h0 h4, ?_, ?_, ?_⟩
    · rw [VCs_eq_of_ne hne]; exact card_components_0_4 h0 h4
    · rw [hcc, ncard_singleton]
    · rw [VCs_eq_of_ne hne, hcc, ncard_singleton]
  refine ⟨fun h => ?_, fun h => mid h.ge (by rw [h]; norm_num), fun h0 h4 => mid h0.le h4,
    fun h => ?_, fun h => ?_⟩
  · have hne : C ≠ 4 := by linarith
    have hcc : compactComps (VC C) = ∅ := by rw [compactComps_lt4 (by linarith), if_neg (by linarith)]
    refine ⟨card_components_lt0 h, ?_, hcc, ?_⟩
    · rw [VCs_eq_of_ne hne]; exact card_components_lt0 h
    · rw [VCs_eq_of_ne hne]; exact hcc
  · subst h
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hq : ((3, Real.sqrt 5, Real.sqrt 5) : R3) ∈ VC 4 := by
      simp only [VC, mem_setOf_eq, fM_mk]; nlinarith
    refine ⟨nComp_of_preconnected VC4_preconnected ⟨_, hq⟩, card_components_VCs4,
      compactComps_of_unbounded rfl VC4_preconnected hq (by norm_num), compactComps_VCs4⟩
  · have hne : C ≠ 4 := by linarith
    have hb : bpt C ∈ VC C := by simp [bpt, VC, fM, Real.sq_sqrt (show 0 ≤ C by linarith)]
    have hb2 : 2 < |(bpt C).1| := by
      simp only [bpt]
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      calc (2 : ℝ) = Real.sqrt 4 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        _ < Real.sqrt C := Real.sqrt_lt_sqrt (by norm_num) h
    have hpre := VC_preconnected_gt4 h
    refine ⟨nComp_of_preconnected hpre ⟨_, hb⟩, ?_, compactComps_of_unbounded rfl hpre hb hb2, ?_⟩
    · rw [VCs_eq_of_ne hne]; exact nComp_of_preconnected hpre ⟨_, hb⟩
    · rw [VCs_eq_of_ne hne]; exact compactComps_of_unbounded rfl hpre hb hb2

end QuiverMutation.BBH
