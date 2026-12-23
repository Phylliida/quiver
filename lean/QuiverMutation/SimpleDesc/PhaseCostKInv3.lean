import QuiverMutation.SimpleDesc.PhaseCostKInv2

/-!
# Validity of the per-phase budgets: the ghost invariant and its steps

`Ctx.KI W₀ A W s hist Fd FdF` (phase start `W₀`, occupied set `A`, total `W`, counters `s`): `hist` lists the
counted firings of the phase in order; `Fd` is the set of labels touched by affine operations (each lies in an
affine connected piece of its component); `FdF ⊆ Fd` the labels of the folded components. For every closed set
`C` of `A` avoiding `Fd`, the firings at `C` form a positive replay reaching `W` on `C` (`play`); every closed set
has at most `4|C|²` counted firings (`cnt`); folded components stay nonpositive and affine (`neg`, `faff`); the
counters are `|hist|` and `|FdF|`.

Steps: `KI_init`; `KI_insertFire` (a firing at a new label, which is then occupied: the sweep and the enlargement);
`KI_pdFire` (a firing in a positive definite component); `KI_affOp`, `KI_fold` (affine operations). Each firing
step also shows that the firing budget is not exhausted (`s.fc < 4n²`).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset

variable {n : ℕ}

namespace Ctx

variable (c : Ctx n)

/-- The firings at `C` in the history. -/
abbrev hf (L : List (Fin n)) (C : Finset (Fin n)) : List (Fin n) := L.filter (fun x => decide (x ∈ C))

/-- **The ghost invariant of a phase.** -/
structure KI (W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) (s : KS) (hist : List (Fin n))
    (Fd FdF : Finset (Fin n)) : Prop where
  hA : ∀ x ∈ hist, x ∈ A
  fc : s.fc = hist.length
  play : ∀ C, c.Closed A C → Disjoint C Fd →
    c.PosL W₀ (hf hist C) ∧ ∀ m ∈ C, c.rpW W₀ (hf hist C) m = W m
  cnt : ∀ C, c.Closed A C → (hf hist C).length ≤ 4 * C.card ^ 2
  fd : Fd ⊆ A
  aff : ∀ l ∈ Fd, ∃ J, l ∈ J ∧ J ⊆ comp c.G A l ∧ AffNull c.G J
  fs : s.fs = FdF.card
  fdf : FdF ⊆ Fd
  neg : ∀ l ∈ FdF, ∀ m ∈ comp c.G A l, c.p W m ≤ 0
  faff : ∀ l ∈ FdF, AffNull c.G (comp c.G A l)

/-- The ghost invariant, with the ghost data hidden. -/
def KIx (W₀ : Vec n) (A : Finset (Fin n)) (W : Vec n) (s : KS) : Prop :=
  ∃ hist Fd FdF, c.KI W₀ A W s hist Fd FdF

variable {c}

lemma KI_init (W₀ : Vec n) : c.KI W₀ ∅ W₀ ⟨0, 0⟩ [] ∅ ∅ := by
  refine ⟨by simp, rfl, fun C hC _ => ?_, fun C _ => by simp, empty_subset _, by simp, rfl, empty_subset _,
    by simp, by simp⟩
  have : C = ∅ := subset_empty.1 hC.1
  subst this
  exact ⟨trivial, by simp⟩

/-- The pairing at `j` of a replay agreeing with `W` on `C`. -/
lemma p_rp_agree {A C : Finset (Fin n)} {W₀ W R : Vec n} {j : Fin n} (hagr : ∀ m ∈ C, R m = W m)
    (hoffR : ∀ m, m ∉ C → R m = W₀ m) (hoffW : ∀ m, m ∉ A → W m = W₀ m)
    (hadj : ∀ m ∈ A, m ∉ C → c.G m j = 0) : c.p R j = c.p W j := by
  refine p_agree fun m hm => ?_
  by_cases hmC : m ∈ C
  · exact absurd (hagr m hmC) hm
  · by_cases hmA : m ∈ A
    · exact hadj m hmA hmC
    · exact absurd ((hoffR m hmC).trans (hoffW m hmA).symm) hm

lemma fire_apply_ne (W : Vec n) {j m : Fin n} (h : m ≠ j) : c.fire W j m = W m := by
  simp [fire, ev, Pi.single_apply, h]

lemma fire_apply_self (W : Vec n) (j : Fin n) : c.fire W j j = W j + c.p W j := by
  simp [fire, ev]

lemma closed_sdiff_of {A C C₀ : Finset (Fin n)} (hC : c.Closed A C) (hC₀ : c.Closed A C₀) :
    c.Closed A (C \ C₀) := by
  refine ⟨sdiff_subset.trans hC.1, fun x hx m hm hxm => mem_sdiff.2 ⟨hC.2 x hx m (mem_sdiff.1 hm).1 hxm, ?_⟩⟩
  intro hxC₀
  exact (mem_sdiff.1 hm).2 (hC₀.2 m (hC.1 (mem_sdiff.1 hm).1) x hxC₀ (by rw [c.gsym]; exact hxm))

lemma card_lt_of_not_mem {A : Finset (Fin n)} {j : Fin n} (hjA : j ∉ A) : A.card < n := by
  have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ A, fun h => hjA (h ▸ mem_univ j)⟩)
  simpa using this

lemma KI.fc_eq {W₀ W : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)} {Fd FdF : Finset (Fin n)}
    (hK : c.KI W₀ A W s hist Fd FdF) : s.fc = (hf hist A).length := by
  rw [hK.fc, hf, filter_eq_self_of_mem hist hK.hA]

/-- **Firing at a new label, which is then occupied.** -/
lemma KI_insertFire {W₀ W : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)} {Fd FdF : Finset (Fin n)}
    (hK : c.KI W₀ A W s hist Fd FdF) {j : Fin n} (hjA : j ∉ A) (hp : 0 < c.p W j)
    (hoff : ∀ l, l ∉ A → W l = W₀ l) (hna : ∀ l ∈ FdF, ∀ m ∈ comp c.G A l, c.G j m = 0) :
    s.fc < fireBud n ∧ c.KI W₀ (insert j A) (c.fire W j) ⟨s.fc + 1, s.fs⟩ (hist ++ [j]) Fd FdF := by
  have hjh : j ∉ hist := fun h => hjA (hK.hA j h)
  refine ⟨?_, ⟨fun x hx => ?_, by simp [hK.fc], fun C hC hd => ?_, fun C hC => ?_, hK.fd.trans (subset_insert _ _),
    fun l hl => ?_, hK.fs, hK.fdf, fun l hl m hm => ?_, fun l hl => ?_⟩⟩
  · -- the budget
    have h1 := hK.cnt A (closed_self A)
    rw [← hK.fc_eq] at h1
    have h2 := card_lt_of_not_mem hjA
    have : A.card ^ 2 < n ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    unfold fireBud; omega
  · rcases List.mem_append.1 hx with h | h
    · exact mem_insert_of_mem (hK.hA x h)
    · simp at h; rw [h]; exact mem_insert_self _ _
  · -- the replays
    by_cases hjC : j ∈ C
    · have hC' := closed_erase_of_insert hC hjA
      have hd' : Disjoint (C.erase j) Fd := disjoint_of_subset_left (erase_subset _ _) hd
      obtain ⟨hP, hagr⟩ := hK.play _ hC' hd'
      have heq : hf hist C = hf hist (C.erase j) :=
        filter_congr_mem hist fun x hx => by
          have hxj : x ≠ j := fun e => hjh (e ▸ hx)
          simp [hxj]
      have hL : hf (hist ++ [j]) C = hf hist (C.erase j) ++ [j] := by
        rw [hf, filter_append_single, ← hf, heq]; simp [hjC]
      have hlab : ∀ x ∈ hf hist (C.erase j), x ∈ C.erase j := fun x hx => by
        simpa using (List.mem_filter.1 hx).2
      have hoffR : ∀ m, m ∉ C.erase j → c.rpW W₀ (hf hist (C.erase j)) m = W₀ m :=
        fun m hm => c.rpW_off W₀ _ hlab m hm
      have hpj : c.p (c.rpW W₀ (hf hist (C.erase j))) j = c.p W j := by
        refine p_rp_agree hagr hoffR hoff fun m hmA hmC => ?_
        by_contra hne
        have : m ∈ C := hC.2 m (mem_insert_of_mem hmA) j hjC hne
        exact hmC (mem_erase.2 ⟨fun e => hjA (e ▸ hmA), this⟩)
      rw [hL, c.posL_append, c.rpW_append]
      refine ⟨⟨hP, hpj ▸ hp⟩, fun m hm => ?_⟩
      by_cases hmj : m = j
      · subst hmj
        rw [fire_apply_self, fire_apply_self, hpj, hoffR m (by simp), hoff m hjA]
      · rw [fire_apply_ne _ hmj, fire_apply_ne _ hmj]
        exact hagr m (mem_erase.2 ⟨hmj, hm⟩)
    · have hC' := closed_of_insert_not hC hjC
      obtain ⟨hP, hagr⟩ := hK.play C hC' hd
      have hL : hf (hist ++ [j]) C = hf hist C := by
        rw [hf, filter_append_single]; simp [hjC]
      rw [hL]
      refine ⟨hP, fun m hm => ?_⟩
      have hmj : m ≠ j := fun e => hjC (e ▸ hm)
      rw [fire_apply_ne _ hmj]; exact hagr m hm
  · -- the counts
    by_cases hjC : j ∈ C
    · have hC' := closed_erase_of_insert hC hjA
      have heq : hf hist C = hf hist (C.erase j) :=
        filter_congr_mem hist fun x hx => by
          have hxj : x ≠ j := fun e => hjh (e ▸ hx)
          simp [hxj]
      have hL : hf (hist ++ [j]) C = hf hist (C.erase j) ++ [j] := by
        rw [hf, filter_append_single, ← hf, heq]; simp [hjC]
      rw [hL, List.length_append]
      have h1 := hK.cnt _ hC'
      have h2 := card_erase_add_one hjC
      simp only [List.length_singleton]
      rw [← h2]
      nlinarith
    · have hL : hf (hist ++ [j]) C = hf hist C := by
        rw [hf, filter_append_single]; simp [hjC]
      rw [hL]; exact hK.cnt C (closed_of_insert_not hC hjC)
  · obtain ⟨J, hlJ, hJ, hA⟩ := hK.aff l hl
    exact ⟨J, hlJ, hJ.trans (comp_mono' (subset_insert _ _) l), hA⟩
  · have hlA : l ∈ A := hK.fd (hK.fdf hl)
    rw [comp_insert_eq hlA (hna l hl)] at hm
    rw [p_agree (R := c.fire W j) (W := W) fun m' hm' => ?_]
    · exact hK.neg l hl m hm
    · by_cases hm'j : m' = j
      · subst hm'j; exact hna l hl m hm
      · exact absurd (fire_apply_ne W hm'j) hm'
  · have hlA : l ∈ A := hK.fd (hK.fdf hl)
    rw [comp_insert_eq hlA (hna l hl)]; exact hK.faff l hl

/-- **A firing in a positive definite component.** -/
lemma KI_pdFire {W₀ W : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)} {Fd FdF : Finset (Fin n)}
    (hK : c.KI W₀ A W s hist Fd FdF) {j₀ l : Fin n} (hj₀ : j₀ ∈ A) (hl : l ∈ comp c.G A j₀)
    (hp : 0 < c.p W l) (hoff : ∀ m, m ∉ A → W m = W₀ m)
    (hG : UGFinite.GCM (GJ c (comp c.G A j₀))) (hpd : UGFinite.PosDefZ (GJ c (comp c.G A j₀))) :
    s.fc < fireBud n ∧ c.KI W₀ A (c.fire W l) ⟨s.fc + 1, s.fs⟩ (hist ++ [l]) Fd FdF := by
  set C₀ := comp c.G A j₀ with hC₀def
  have hC₀ : c.Closed A C₀ := closed_comp hj₀
  have hlA : l ∈ A := comp_subset _ _ hj₀ hl
  have hcl : comp c.G A l = C₀ := comp_eq_of_mem hj₀ hl
  -- the component avoids the affine pieces
  have hd₀ : Disjoint C₀ Fd := by
    rw [Finset.disjoint_left]
    intro x hx hxF
    obtain ⟨J, hxJ, hJ, hAN⟩ := hK.aff x hxF
    rw [comp_eq_of_mem hj₀ hx] at hJ
    exact c.not_affNull_of_pd hJ ⟨x, hxJ⟩ hpd hAN
  -- replays and their pairings at `l`
  have hlab : ∀ C : Finset (Fin n), ∀ x ∈ hf hist C, x ∈ C := fun C x hx => by
    simpa using (List.mem_filter.1 hx).2
  have hpl : ∀ C, c.Closed A C → Disjoint C Fd → l ∈ C →
      c.p (c.rpW W₀ (hf hist C)) l = c.p W l := by
    intro C hC hd hlC
    refine p_rp_agree (hK.play C hC hd).2 (fun m hm => c.rpW_off W₀ _ (hlab C) m hm) hoff fun m hmA hmC => ?_
    by_contra hne
    exact hmC (hC.2 m hmA l hlC hne)
  have hL : ∀ C : Finset (Fin n), l ∈ C → hf (hist ++ [l]) C = hf hist C ++ [l] := fun C hlC => by
    rw [hf, filter_append_single]; simp [hlC]
  have hL' : ∀ C : Finset (Fin n), l ∉ C → hf (hist ++ [l]) C = hf hist C := fun C hlC => by
    rw [hf, filter_append_single]; simp [hlC]
  -- the play bound on `C₀`
  have hlen : (hf hist C₀).length + 1 ≤ 4 * C₀.card ^ 2 := by
    have hP := (hK.play C₀ hC₀ hd₀).1
    have hP' : c.PosL W₀ (hf hist C₀ ++ [l]) :=
      (c.posL_append _ _ _).2 ⟨hP, (hpl C₀ hC₀ hd₀ hl).symm ▸ hp⟩
    have := c.posL_length_le hG hpd (hf hist C₀ ++ [l]) W₀ (fun x hx => by
      rcases List.mem_append.1 hx with h | h
      · exact hlab C₀ x h
      · simp at h; rw [h]; exact hl) hP'
    simpa using this
  have hsplit : ∀ C, c.Closed A C → C₀ ⊆ C →
      (hf hist C).length + 1 ≤ 4 * C₀.card ^ 2 + 4 * (C \ C₀).card ^ 2 := by
    intro C hC hsub
    rw [hf, length_filter_split C₀ C hsub]
    have := hK.cnt _ (closed_sdiff_of hC hC₀)
    simp only [hf] at hlen this
    omega
  have hsq : ∀ C : Finset (Fin n), C₀ ⊆ C → 4 * C₀.card ^ 2 + 4 * (C \ C₀).card ^ 2 ≤ 4 * C.card ^ 2 := by
    intro C hsub
    have := card_sdiff_add_card_eq_card hsub
    nlinarith
  refine ⟨?_, ⟨fun x hx => ?_, by simp [hK.fc], fun C hC hd => ?_, fun C hC => ?_, hK.fd, hK.aff, hK.fs,
    hK.fdf, fun l' hl' m hm => ?_, hK.faff⟩⟩
  · have h1 := hsplit A (closed_self A) (comp_subset _ _ hj₀)
    have h2 := hsq A (comp_subset _ _ hj₀)
    have h3 : A.card ≤ n := (card_le_univ A).trans (by simp)
    have h4 : A.card ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h3 2
    rw [hK.fc_eq]; unfold fireBud; omega
  · rcases List.mem_append.1 hx with h | h
    · exact hK.hA x h
    · simp at h; rw [h]; exact hlA
  · obtain ⟨hP, hagr⟩ := hK.play C hC hd
    by_cases hlC : l ∈ C
    · rw [hL C hlC, c.posL_append, c.rpW_append]
      have h1 := hpl C hC hd hlC
      refine ⟨⟨hP, h1 ▸ hp⟩, fun m hm => ?_⟩
      by_cases hml : m = l
      · subst hml
        rw [fire_apply_self, fire_apply_self, h1, hagr m hm]
      · rw [fire_apply_ne _ hml, fire_apply_ne _ hml]; exact hagr m hm
    · rw [hL' C hlC]
      refine ⟨hP, fun m hm => ?_⟩
      have hml : m ≠ l := fun e => hlC (e ▸ hm)
      rw [fire_apply_ne _ hml]; exact hagr m hm
  · by_cases hlC : l ∈ C
    · have hsub : C₀ ⊆ C := hcl ▸ comp_subset_closed hC hlC
      rw [hL C hlC, List.length_append]
      simp only [List.length_singleton]
      have := hsplit C hC hsub
      have := hsq C hsub
      omega
    · rw [hL' C hlC]; exact hK.cnt C hC
  · have hneg := hK.neg l' hl' m hm
    rw [p_agree (R := c.fire W l) (W := W) fun m' hm' => ?_]
    · exact hneg
    · by_cases hm'l : m' = l
      · subst hm'l
        by_contra hne
        have hl'A : l' ∈ A := hK.fd (hK.fdf hl')
        have hlin : m' ∈ comp c.G A l' := comp_closed _ _ hm hlA hne
        have : comp c.G A m' = comp c.G A l' := comp_eq_of_mem hl'A hlin
        have := hK.neg l' hl' m' hlin
        omega
      · exact absurd (fire_apply_ne W hm'l) hm'

/-- **An affine operation on a component** (no fold): the component joins the affine pieces. -/
lemma KI_affOp {W₀ W W' : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)} {Fd FdF : Finset (Fin n)}
    (hK : c.KI W₀ A W s hist Fd FdF) {j : Fin n} (hj : j ∈ A) (hAN : AffNull c.G (comp c.G A j))
    (hloc : ∀ l, l ∉ comp c.G A j → W' l = W l) (hneg' : ∀ l ∈ comp c.G A j, c.p W' l ≤ 0) :
    c.KI W₀ A W' s hist (Fd ∪ comp c.G A j) FdF := by
  set J := comp c.G A j with hJdef
  refine ⟨hK.hA, hK.fc, fun C hC hd => ?_, hK.cnt, union_subset hK.fd (comp_subset _ _ hj), fun l hl => ?_,
    hK.fs, hK.fdf.trans subset_union_left, fun l hl m hm => ?_, hK.faff⟩
  · obtain ⟨hP, hagr⟩ := hK.play C hC (disjoint_of_subset_right subset_union_left hd)
    refine ⟨hP, fun m hm => ?_⟩
    have hmJ : m ∉ J := fun h => Finset.disjoint_left.1 hd hm (mem_union_right _ h)
    rw [hloc m hmJ]; exact hagr m hm
  · rcases mem_union.1 hl with hl | hl
    · exact hK.aff l hl
    · exact ⟨J, hl, (comp_eq_of_mem hj hl).symm ▸ subset_rfl, hAN⟩
  · by_cases hmJ : m ∈ J
    · exact hneg' m hmJ
    · have hl'A : l ∈ A := hK.fd (hK.fdf hl)
      rw [p_local hloc (comp_subset _ _ hl'A hm) hmJ]; exact hK.neg l hl m hm

/-- **A fold on a component**: it is disjoint from the earlier folds, and joins them. -/
lemma KI_fold {W₀ W W' : Vec n} {A : Finset (Fin n)} {s : KS} {hist : List (Fin n)} {Fd FdF : Finset (Fin n)}
    (hK : c.KI W₀ A W s hist Fd FdF) {j : Fin n} (hj : j ∈ A) (hAN : AffNull c.G (comp c.G A j))
    (hpos : ¬ ∀ l ∈ comp c.G A j, c.p W l ≤ 0)
    (hloc : ∀ l, l ∉ comp c.G A j → W' l = W l) (hneg' : ∀ l ∈ comp c.G A j, c.p W' l ≤ 0) :
    Disjoint FdF (comp c.G A j) ∧
      c.KI W₀ A W' ⟨s.fc, s.fs + (comp c.G A j).card⟩ hist (Fd ∪ comp c.G A j) (FdF ∪ comp c.G A j) := by
  set J := comp c.G A j with hJdef
  have hdisj : Disjoint FdF J := by
    rw [Finset.disjoint_left]
    intro x hxF hxJ
    apply hpos
    intro m hm
    have := comp_eq_of_mem hj hxJ
    exact hK.neg x hxF m (this ▸ hm)
  have hK' := KI_affOp hK hj hAN hloc hneg'
  refine ⟨hdisj, ⟨hK.hA, hK.fc, hK'.play, hK.cnt, hK'.fd, hK'.aff, ?_, union_subset_union hK.fdf subset_rfl,
    fun l hl m hm => ?_, fun l hl => ?_⟩⟩
  · simp only [hK.fs, card_union_of_disjoint hdisj]
  · rcases mem_union.1 hl with hl | hl
    · exact hK'.neg l hl m hm
    · rw [comp_eq_of_mem hj hl] at hm; exact hneg' m hm
  · rcases mem_union.1 hl with hl | hl
    · exact hK.faff l hl
    · rw [comp_eq_of_mem hj hl]; exact hAN

end Ctx

end QuiverMutation.SimpleDesc.Phase
