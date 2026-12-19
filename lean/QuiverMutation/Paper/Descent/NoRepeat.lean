import QuiverMutation.Paper.Descent.Run

/-!
# Paper §5.2: Lemma 5.7 (no repeated pair), on every input

Consecutive completed unmarked sweeps (`CompRun`, i.e. no marked sweep in between: a marked sweep is a
successful sweep in which some crossing decreases a bit length) have pairwise distinct pairs.
Proof as in the paper (appendix): after an unmarked sweep for `(x, y)` the labels of lower priority than `y`
keep their vectors and still have no partner, so the second labels never decrease in priority; for a fixed
second label `y` the set `C` of first labels that completed a sweep with `y` satisfies (J1), (J2), which
prevent a repetition. Only Lemma 5.6 and the crossing table are used.
-/

namespace QuiverMutation.Paper

open Matrix DState
open QuiverMutation.DyadicDescent (bitLen)

variable {n : ℕ} {U : Mat n} {w : Vec n}

/-! ### The slot order after a completed sweep -/

lemma rot_facts {st st' : DState n} {x y : Fin n} {d : ℤ} (hd : d = 1 ∨ d = -1)
    (hdir : d * (posZ st y - posZ st x) > 0) (hpx : posZ st' x = posZ st y)
    (hpb : ∀ ℓ, ℓ ≠ x → (Between st x y ℓ ∨ ℓ = y) → posZ st' ℓ = posZ st ℓ - d)
    (hpo : ∀ ℓ, ℓ ≠ x → ¬ (Between st x y ℓ ∨ ℓ = y) → posZ st' ℓ = posZ st ℓ) :
    (∀ a b, a ≠ x → b ≠ x → (posZ st' a < posZ st' b ↔ posZ st a < posZ st b)) ∧
    (∀ ℓ, ¬ Between st' x y ℓ) ∧
    (∀ ℓ, ℓ ≠ x → Between st ℓ x y → Between st' ℓ y x) := by
  have hxy : x ≠ y := by rintro rfl; simp at hdir
  have hpy : posZ st' y = posZ st y - d := hpb y hxy.symm (Or.inr rfl)
  have hblock : ∀ ℓ, ℓ ≠ x →
      ((Between st x y ℓ ∨ posZ st ℓ = posZ st y) ∧ posZ st' ℓ = posZ st ℓ - d) ∨
      (¬ (Between st x y ℓ ∨ posZ st ℓ = posZ st y) ∧ posZ st' ℓ = posZ st ℓ) := by
    intro ℓ hℓ
    have hiff : (ℓ = y) ↔ posZ st ℓ = posZ st y := ⟨fun e => e ▸ rfl, posZ_inj⟩
    by_cases hb : Between st x y ℓ ∨ ℓ = y
    · left; exact ⟨by rw [← hiff]; exact hb, hpb ℓ hℓ hb⟩
    · right; exact ⟨by rw [← hiff]; exact hb, hpo ℓ hℓ hb⟩
  have hxne : ∀ ℓ, ℓ ≠ x → posZ st ℓ ≠ posZ st x := fun ℓ h e => h (posZ_inj e)
  refine ⟨fun a b ha hb => ?_, fun ℓ hℓ => ?_, fun ℓ hℓ hb => ?_⟩
  · have h1 := hblock a ha
    have h2 := hblock b hb
    have h3 := hxne a ha
    have h4 := hxne b hb
    unfold Between at h1 h2
    rcases hd with rfl | rfl <;> omega
  · unfold Between at hℓ
    rw [hpx, hpy] at hℓ
    rcases hd with rfl | rfl <;> omega
  · have hℓy : ℓ ≠ y := by
      rintro rfl; unfold Between at hb; omega
    have h1 := hblock ℓ hℓ
    have h3 := hxne ℓ hℓ
    unfold Between at hb h1 ⊢
    rw [hpx, hpy]
    rcases hd with rfl | rfl <;> omega

lemma dirZ_pm (st : DState n) (t g : Fin n) : dirZ st t g = 1 ∨ dirZ st t g = -1 := by
  unfold dirZ; split_ifs <;> simp

/-! ### Facts about one completed sweep -/

/-- What Lemma 5.7 uses about a completed sweep for `(x, y)` from `st` to `st'`. -/
structure CompFacts (U : Mat n) (w : Vec n) (st : DState n) (x y : Fin n) (st' : DState n) : Prop where
  chosen : Chosen U w st x y
  low : ∀ ℓ, LowerPrio w st ℓ y → st'.v ℓ = st.v ℓ
  vy : st'.v y = st.v y - st.con U x y • st.v x
  zero : ∀ ℓ, LowerPrio w st ℓ y → Between st x y ℓ → st.con U x ℓ = 0
  neg : st'.con U x y < 0
  order : ∀ a b, a ≠ x → b ≠ x → (posZ st' a < posZ st' b ↔ posZ st a < posZ st b)
  adj : ∀ ℓ, ¬ Between st' x y ℓ
  far : ∀ ℓ, ℓ ≠ x → Between st ℓ x y → Between st' ℓ y x
  prio : ∀ a b, LowerPrio w st' a b ↔ LowerPrio w st a b

lemma compFacts_of {st st' : DState n} {x y : Fin n} (hpos : ∀ ℓ, 0 < st.ht w ℓ)
    (hnorm : ∀ ℓ, pair U (st.v ℓ) (st.v ℓ) = 2) (h : CompSweep U w st (x, y) st') :
    CompFacts U w st x y st' := by
  obtain ⟨hch, hne, j, hp, harr⟩ := h
  dsimp only at hch hne hp harr
  obtain ⟨-, -, hlow, -, hvy, hzero, hpx, hpb, hpo, hdir, hbl⟩ :=
    sweep_complete hch hne hpos hp harr
  obtain ⟨hord, hadj, hfar⟩ := rot_facts (dirZ_pm st x (st.pos y)) hdir hpx hpb hpo
  have hvx : st'.v x = st.v x := hlow x hch.x_lt
  have hneg := con_after_complete hvx hvy (hnorm x)
  exact ⟨hch, hlow, hvy, hzero, by rw [hneg]; have := hch.1.2; omega, hord, hadj, hfar,
    lowerPrio_congr hbl⟩

/-- `Between` is preserved for labels other than `x`. -/
lemma CompFacts.between_iff {st st' : DState n} {x y : Fin n} (h : CompFacts U w st x y st')
    {a b c : Fin n} (ha : a ≠ x) (hb : b ≠ x) (hc : c ≠ x) :
    Between st' a b c ↔ Between st a b c := by
  unfold Between
  rw [h.order a c ha hc, h.order c b hc hb, h.order b c hb hc, h.order c a hc ha]

lemma CompFacts.con_low {st st' : DState n} {x y : Fin n} (h : CompFacts U w st x y st')
    {a b : Fin n} (ha : LowerPrio w st a y) (hb : LowerPrio w st b y) : st'.con U a b = st.con U a b := by
  simp only [con, h.low a ha, h.low b hb]

/-- Claim A: after a completed sweep for `(x, y)`, every label of lower priority than `y` has no partner. -/
lemma CompFacts.low_noPartner {st st' : DState n} {x y : Fin n} (h : CompFacts U w st x y st')
    {ℓ : Fin n} (hℓ : LowerPrio w st' ℓ y) : ¬ HasPartner U w st' ℓ := by
  rintro ⟨x'', hp, hc⟩
  rw [h.prio] at hℓ hp
  have hx'' : LowerPrio w st x'' y := lowerPrio_trans hp hℓ
  rw [h.con_low hx'' hℓ] at hc
  exact h.chosen.low_noPartner hℓ ⟨x'', hp, hc⟩

/-! ### The invariant (J1), (J2) -/

/-- The invariant of the proof of Lemma 5.7 for the current state `st`, the second label `y` of the last
completed sweep, and the list `H` of pairs completed so far (most recent first). -/
structure NRInv (U : Mat n) (w : Vec n) (st : DState n) (y : Fin n) (H : List (Fin n × Fin n)) :
    Prop where
  nodup : H.Nodup
  hist : ∀ p ∈ H, p.2 = y ∨ LowerPrio w st p.2 y
  lowC : ∀ x0, (x0, y) ∈ H → LowerPrio w st x0 y
  low : H ≠ [] → ∀ ℓ, LowerPrio w st ℓ y → ¬ HasPartner U w st ℓ
  J1 : ∀ x0, (x0, y) ∈ H → st.con U x0 y < 0 ∨
    ∃ x', LowerPrio w st x' y ∧ Between st x0 y x' ∧ st.con U x0 x' < 0
  J2 : ∀ x0, (x0, y) ∈ H → ∀ x', LowerPrio w st x' y → Between st x0 y x' → st.con U x0 x' < 0 →
    (x', y) ∈ H

lemma nrInv_nil (st : DState n) (y : Fin n) : NRInv U w st y [] :=
  ⟨List.nodup_nil, by simp, by simp, fun h => absurd rfl h, by simp, by simp⟩

lemma between_three {st : DState n} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : ¬ Between st a c b) (h2 : ¬ Between st b c a) : Between st a b c := by
  have e1 : posZ st a ≠ posZ st b := fun e => hab (posZ_inj e)
  have e2 : posZ st b ≠ posZ st c := fun e => hbc (posZ_inj e)
  have e3 : posZ st a ≠ posZ st c := fun e => hac (posZ_inj e)
  unfold Between at *
  omega

/-- **One completed sweep keeps the invariant** and adds a new pair. -/
theorem nrInv_step {st st' : DState n} {y x' y' : Fin n} {H : List (Fin n × Fin n)}
    (hI : NRInv U w st y H) (hF : CompFacts U w st x' y' st') :
    NRInv U w st' y' ((x', y') :: H) := by
  have hch := hF.chosen
  have hx'low : LowerPrio w st x' y' := hch.x_lt
  have hxy' : x' ≠ y' := hch.x_ne
  have hcpos : 0 < st.con U x' y' := hch.1.2
  -- J-facts for the new first label `x'`
  have hJx : st'.con U x' y' < 0 := hF.neg
  -- Claim A
  have hlow' : ∀ ℓ, LowerPrio w st' ℓ y' → ¬ HasPartner U w st' ℓ := fun ℓ hℓ => hF.low_noPartner hℓ
  by_cases hsame : H ≠ [] ∧ y' = y
  · -- the same block
    obtain ⟨hHne, rfl⟩ := hsame
    have hx'C : (x', y') ∉ H := by
      intro hmem
      rcases hI.J1 x' hmem with h1 | ⟨x'', hx''l, hb, hc⟩
      · omega
      · have := hF.zero x'' hx''l hb; omega
    refine ⟨List.nodup_cons.2 ⟨hx'C, hI.nodup⟩, fun p hp => ?_, fun x0 hx0 => ?_,
      fun _ => hlow', fun x0 hx0 => ?_, fun x0 hx0 => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl rfl
      · rcases hI.hist p hp with h | h
        · exact Or.inl h
        · exact Or.inr ((hF.prio _ _).2 h)
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; exact (hF.prio _ _).2 hx'low
      · exact (hF.prio _ _).2 (hI.lowC x0 h)
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; exact Or.inl hJx
      · -- an old first label `x0 ≠ x'`
        have hx0x : x0 ≠ x' := by rintro rfl; exact hx'C h
        have hx0l := hI.lowC x0 h
        have hcon0 : st.con U x0 x' ≤ 0 := anat_a hch hx0l hx'low hx0x
        have hcy : st'.con U x0 y' = st.con U x0 y' - st.con U x' y' * st.con U x0 x' := by
          simp only [con, hF.low x0 hx0l, hF.vy, pair_sub_right, pair_smul_right]
        rcases lt_or_eq_of_le hcon0 with hneg0 | hzero0
        · -- `y` lay between `x0` and `x'`; now `x'` lies between `x0` and `y`
          have hn1 : ¬ Between st x0 y' x' := fun hb => hx'C (hI.J2 x0 h x' hx'low hb hneg0)
          have hn2 : ¬ Between st x' y' x0 := fun hb => by
            have := hF.zero x0 hx0l hb; rw [con_comm] at this; omega
          have hy0 : x0 ≠ y' := fun e => by rw [e] at hx0l; exact lowerPrio_irrefl w st y' hx0l
          have hb3 : Between st x0 x' y' := between_three hx0x hxy' hy0 hn1 hn2
          refine Or.inr ⟨x', (hF.prio _ _).2 hx'low, hF.far x0 hx0x hb3, ?_⟩
          rw [hF.con_low hx0l hx'low]; exact hneg0
        · rcases hI.J1 x0 h with h1 | ⟨x'', hx''l, hb, hc⟩
          · left; rw [hcy, hzero0, mul_zero, sub_zero]; exact h1
          · have hx''x : x'' ≠ x' := by rintro rfl; omega
            have hy0 : y' ≠ x' := hxy'.symm
            refine Or.inr ⟨x'', (hF.prio _ _).2 hx''l, (hF.between_iff hx0x hy0 hx''x).2 hb, ?_⟩
            rw [hF.con_low hx0l hx''l]; exact hc
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; intro x'' _ hb; exact absurd hb (hF.adj x'')
      · intro x'' hx''l hb hc
        rw [hF.prio] at hx''l
        have hx0x : x0 ≠ x' := by rintro rfl; exact hx'C h
        have hx0l := hI.lowC x0 h
        rw [hF.con_low hx0l hx''l] at hc
        by_cases hx''x : x'' = x'
        · rw [hx''x]; exact List.mem_cons_self
        · have hb' := (hF.between_iff hx0x hxy'.symm hx''x).1 hb
          exact List.mem_cons_of_mem _ (hI.J2 x0 h x'' hx''l hb' hc)
  · -- a new block: no earlier pair has second label `y'`
    have hold : ∀ p ∈ H, p.2 ≠ y' ∧ LowerPrio w st p.2 y' := by
      intro p hp
      have hHne : H ≠ [] := List.ne_nil_of_mem hp
      have hyy : y' ≠ y := fun e => hsame ⟨hHne, e⟩
      have hy'y : LowerPrio w st y y' := by
        rcases lowerPrio_total w st hyy with h1 | h1
        · exact absurd ⟨x', hch.1⟩ (hI.low hHne y' h1)
        · exact h1
      rcases hI.hist p hp with h1 | h1
      · rw [h1]; exact ⟨hyy.symm, hy'y⟩
      · have := lowerPrio_trans h1 hy'y
        exact ⟨fun e => by rw [e] at this; exact lowerPrio_irrefl w st y' this, this⟩
    have hnot : ∀ x0, (x0, y') ∈ H → False := fun x0 h => (hold _ h).1 rfl
    refine ⟨List.nodup_cons.2 ⟨fun h => hnot x' h, hI.nodup⟩, fun p hp => ?_, fun x0 hx0 => ?_,
      fun _ => hlow', fun x0 hx0 => ?_, fun x0 hx0 => ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact Or.inl rfl
      · exact Or.inr ((hF.prio _ _).2 (hold p hp).2)
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; exact (hF.prio _ _).2 hx'low
      · exact (hnot x0 h).elim
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; exact Or.inl hJx
      · exact (hnot x0 h).elim
    · rcases List.mem_cons.1 hx0 with h | h
      · cases h; intro x'' _ hb; exact absurd hb (hF.adj x'')
      · exact (hnot x0 h).elim

/-! ### Lemma 5.7 -/

theorem nrInv_run (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {st st'' : DState n}
    {ps : List (Fin n × Fin n)} (hrun : CompRun U w st ps st'') :
    ∀ {y : Fin n} {H : List (Fin n × Fin n)}, Reach U w (.choose st) → NRInv U w st y H →
      (ps.reverse ++ H).Nodup := by
  induction hrun with
  | nil => intro y H _ hI; simpa using hI.nodup
  | @cons st st' st'' p ps hs _ ih =>
    intro y H hr hI
    obtain ⟨hpos, hnorm⟩ := reach_inv hU hw hr rfl
    have hF := compFacts_of hpos hnorm (show CompSweep U w st (p.1, p.2) st' from hs)
    have := ih (compSweep_reach hs hr) (nrInv_step hI hF)
    simpa [List.reverse_cons, List.append_assoc] using this

/-- **Lemma 5.7** (`lem:tworounds`, no repeated pair). On every input (`U` upper unitriangular, `w` without
zero entries), between two marked sweeps (successful sweeps in which some crossing decreases a bit length)
no pair `(x, y)` is chosen for two unmarked sweeps: the pairs of any run of consecutive completed unmarked
sweeps are pairwise distinct. -/
theorem lemma_5_7 (hU : IsUnitri U) (hw : ∀ ℓ, w ℓ ≠ 0) {st0 st : DState n}
    {ps : List (Fin n × Fin n)} (h0 : Reach U w (.choose st0)) (hrun : CompRun U w st0 ps st) :
    ps.Nodup := by
  rcases ps with _ | ⟨p, ps'⟩
  · exact List.nodup_nil
  · have := nrInv_run hU hw hrun (y := p.1) h0 (nrInv_nil st0 _)
    rwa [List.append_nil, List.nodup_reverse] at this

end QuiverMutation.Paper
