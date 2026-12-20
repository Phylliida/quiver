import QuiverMutation.TLP.Seed

/-!
# TLP orders of acyclic quivers — milestone TLP2/M2

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Acyclic quivers, stars and the count (L1)",
Proposition, Necessity, Sufficiency.

**Tearings.** `IsTear B o h`: `h` takes values in `{0, 1}` and every arrow `i → j` has cut degree
`d(i → j) = h_j - h_i` in `o` (arrows inside a level go forward, arrows from level `0` to level `1`
are cut, no arrow goes down).

**Sufficiency** (`seedGram_of_tear`, `tlpOnline_of_tear`): such an order is a seed order (hence online
TLP). Induction on the number of vertices of height `0`: the first of them in `o` is a source `p`;
`μ_p B` with `h_p := 1` has one vertex of height `0` fewer, and in its seed order `p` is a sink with
`c_p ≥ 0`, so the plus move at `p` keeps the order and gives back `B` [P10, Sufficiency, last
paragraph, read backwards]. No acyclicity hypothesis is needed (it follows).

**Necessity** (`height_range`, `exists_height_of_tlp`, `exists_tear_of_height`): a TLP order of an
acyclic `B` lies in the cyclic class of a topological order, so it has integer heights `p` with
`d(i → j) = p_j - p_i`. A shortest walk along which `p` rises by two is an induced path whose first
and last arrows are cut and whose interior edges are uncut (`Obs`); such a path excludes TLP
(`not_tlp_of_obs`): for length two by linear properness, otherwise the move at the second vertex is
forced to be `μ^+` (`TLP.forced_plus`; the result is again TLP) and produces a shorter obstruction
path in the whole quiver (no restriction to subquivers is needed). Hence `p` rises by at most one
along walks and normalizes to `{0,1}` on each component.

**The characterization** (`tlp_acyclic_iff`): for acyclic `B`, `o` is TLP iff
`d(i → j) = h_j - h_i` for some `h : Fin n → {0,1}`; equivalently (`tlp_acyclic_iff_tearing`) iff `o`
is linearly wiggle equivalent to a tearing `rotBy o₀ (· < m)` of a topological order `o₀`. TLP and
online TLP agree for acyclic `B` (`tlpOnline_iff_tlp_of_acyclic`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- `h` is a `{0,1}`-height for the cut degrees of `o`: `d(i → j) = h_j - h_i` on every arrow
[P10, Proposition]. -/
def IsTear (B : Mat n) (o : Equiv.Perm (Fin n)) (h : Fin n → ℤ) : Prop :=
  (∀ i, h i = 0 ∨ h i = 1) ∧ ∀ i j, 0 < B i j → cutDeg o i j = h j - h i

lemma cutDeg_add_cutDeg (o : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    cutDeg o i j + cutDeg o j i = 1 := by
  have := opos_injective' o hij
  unfold cutDeg; split_ifs <;> omega

/-- At a vertex without out-neighbours `μ_k^+` keeps the order. -/
lemma mutPlus_lt_iff_of_sink {B : Mat n} {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : ∀ v, ¬ 0 < B k v) (v w : Fin n) :
    opos (mutPlus B o k) v < opos (mutPlus B o k) w ↔ opos o v < opos o w := by
  have hp : plusPos B o k = opos o k := by
    obtain ⟨u, hu, he⟩ := exists_plusPos B o k
    rcases hu with hu | rfl
    · exact absurd hu (hk u)
    · exact he.symm
  by_cases hv : v = k <;> by_cases hw : w = k
  · subst hv hw; simp
  · subst hv; rw [mutPlus_k_lt o hw, hp]
  · subst hw; rw [mutPlus_lt_k o hv, hp]; have := opos_injective' o hv; omega
  · exact mutPlus_lt_iff_of_ne o hv hw

lemma bil_one_col (S : Mat n) (a b : Fin n) :
    bil S (fun r => (1 : Mat n) r a) (fun r => (1 : Mat n) r b) = S a b := by
  simp [bil, mulVec, dotProduct, Matrix.one_apply]

/-- **[P10, Sufficiency]** A tearing (a `{0,1}`-height for the cut degrees) is a seed order; the
vertices of height `1` have nonnegative `c`-vectors. -/
theorem seedGram_of_tear : ∀ (m : ℕ) {B : Mat n} {h : Fin n → ℤ} {o : Equiv.Perm (Fin n)},
    IsSkew B → IsTear B o h → (Finset.univ.filter fun i => h i = 0).card = m →
    ∃ Q0 ks π, SeedGram Q0 ks π B o ∧ ∀ i, h i = 1 → Nonneg (cv Q0 ks π i)
  | 0, B, h, o, hB, ⟨h01, hd⟩, hm => by
    -- all heights are `1`: `o` is topological, the initial seed of `relabel o B`
    have h1 : ∀ i, h i = 1 := fun i => by
      rcases h01 i with e | e
      · exfalso
        have : i ∈ Finset.univ.filter fun i => h i = 0 := by simp [e]
        rw [Finset.card_eq_zero.1 hm] at this
        simp at this
      · exact e
    have htop : ∀ v w, 0 < B v w → opos o v < opos o w := fun v w hvw => by
      have := hd v w hvw
      rwa [h1, h1, sub_self, cutDeg_eq_zero_iff (ne_of_pos hB hvw)] at this
    refine ⟨relabel o B, [], o, ⟨isSkew_relabel hB o, fun a b hab => ?_, rfl, fun i j => ?_⟩,
      fun i _ r => ?_⟩
    · simp only [relabel_apply]
      by_contra hneg
      have := htop (o b) (o a) (by rw [hB]; linarith)
      simp only [opos, Equiv.symm_apply_apply] at this
      exact absurd hab (not_lt.2 (Fin.le_def.2 this.le))
    · change bil (companion (relabel o B)) (fun r => (1 : Mat n) r (o.symm i))
        (fun r => (1 : Mat n) r (o.symm j)) = vgram B o i j
      rw [bil_one_col, ← vgram_perm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · simp only [cv, seedOf_nil, Seed.cvec, Matrix.one_apply]
      split_ifs <;> norm_num
  | m + 1, B, h, o, hB, ⟨h01, hd⟩, hm => by
    set s := Finset.univ.filter fun i => h i = 0 with hs
    have hne : s.Nonempty := Finset.card_pos.1 (by rw [hm]; omega)
    obtain ⟨p, hp, hpmin⟩ := Finset.exists_min_image s (opos o) hne
    have hp0 : h p = 0 := by simpa [hs] using hp
    -- `p` is a source
    have hsrc : ∀ i, ¬ 0 < B i p := by
      intro i hip
      have hdi := hd i p hip
      rw [hp0] at hdi
      rcases h01 i with e | e
      · rw [e, sub_zero, cutDeg_eq_zero_iff (ne_of_pos hB hip)] at hdi
        have := hpmin i (by simp [hs, e])
        omega
      · rw [e] at hdi
        rcases cutDeg_mem o i p with c | c <;> omega
    set B'' := mutate p B
    set h'' := Function.update h p 1
    have hB'' : IsSkew B'' := mutate_isSkew hB
    have hsink : ∀ v, ¬ 0 < B'' p v := by
      intro v hv
      rw [show B'' p v = -B p v from mutate_apply_k_left p v B] at hv
      exact hsrc v (by rw [hB p v]; omega)
    have ht'' : IsTear B'' o h'' := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · by_cases hi : i = p
        · subst hi; simp [h'']
        · simp only [h'', Function.update_of_ne hi]; exact h01 i
      by_cases hi : i = p
      · subst hi; exact absurd hij (hsink j)
      by_cases hj : j = p
      · subst hj
        rw [show B'' i j = -B i j from mutate_apply_k_right j i B] at hij
        have hpi : 0 < B j i := by rw [hB i j]; omega
        have := hd j i hpi
        have hc := cutDeg_add_cutDeg o hi
        simp only [h'', Function.update_self, Function.update_of_ne hi]
        rw [hp0] at this
        omega
      have hmut : B'' i j = B i j := by
        simp only [B'', mutate, if_neg (show ¬ (i = p ∨ j = p) by tauto)]
        have e1 : pos (B i p) = 0 := pos_zero' (not_lt.1 (hsrc i))
        have e2 : pos (-B p j) = 0 := pos_zero' (by rw [← hB p j]; exact not_lt.1 (hsrc j))
        rw [e1, e2]; ring
      rw [hmut] at hij
      simp only [h'', Function.update_of_ne hi, Function.update_of_ne hj]
      exact hd i j hij
    have hm'' : (Finset.univ.filter fun i => h'' i = 0).card = m := by
      have : (Finset.univ.filter fun i => h'' i = 0) = s.erase p := by
        ext i
        by_cases hi : i = p
        · subst hi; simp [h'']
        · simp [h'', hs, hi]
      rw [this, Finset.card_erase_of_mem hp, hm]; rfl
    obtain ⟨Q0, ks, π, hS, hnn⟩ := seedGram_of_tear m hB'' ht'' hm''
    have hc : Nonneg (cv Q0 ks π p) := hnn p (by simp [h''])
    have hplus : PlusAt B'' o p := fun v hv => absurd hv (hsink v)
    have hS2 := hS.plus hc hplus
    rw [show mutate p B'' = B from mutate_mutate p B] at hS2
    have hlw : LWEquiv B (mutPlus B'' o p) o :=
      (lwEquiv_iff_sameOr hB).2 fun v w _ => mutPlus_lt_iff_of_sink hsink v w
    refine ⟨Q0, ks ++ [π.symm p], π, hS2.lw hlw, fun i hi => ?_⟩
    have hip : i ≠ p := by rintro rfl; rw [hp0] at hi; exact absurd hi (by norm_num)
    rw [hS.cv_plus hc, cplus_ne B'' _ hip, pos_zero' (not_lt.1 (hsink i)), zero_smul, add_zero]
    exact hnn i (by simp only [h'', Function.update_of_ne hip]; exact hi)

/-- **[P10, Sufficiency]** A tearing is a seed order. -/
theorem seedOrd_of_tear {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {h : Fin n → ℤ}
    (ht : IsTear B o h) : SeedOrd B o := by
  obtain ⟨Q0, ks, π, hS, -⟩ := seedGram_of_tear _ hB ht rfl
  exact ⟨Q0, ks, π, hS⟩

/-- **[P10, Sufficiency]** A tearing is online TLP. -/
theorem tlpOnline_of_tear {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {h : Fin n → ℤ}
    (ht : IsTear B o h) : TLPOnline B o :=
  (seedOrd_of_tear hB ht).tlpOnline

/-! ### Necessity: forced moves and induced paths -/

set_option linter.dupNamespace false in
/-- **Forced plus move**: if the minus move at `k` is impossible in the linear wiggle class of a TLP
order, then the plus move is available and its result is TLP [P10, Necessity]. -/
theorem TLP.forced_plus {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (h : TLP B o) (hm : ∀ o', LWEquiv B o o' → ¬ MinusAt B o' k) :
    ∃ o1, LWEquiv B o o1 ∧ PlusAt B o1 k ∧ TLP (mutate k B) (mutPlus B o1 k) := by
  obtain ⟨o2, hr, hlp⟩ := h.2 [k]
  cases hr with
  | cons hw hs hr' =>
    cases hs with
    | minus hm' => exact absurd hm' (hm _ hw)
    | plus hp =>
      refine ⟨_, hw, hp, ?_, fun ks => ?_⟩
      · cases hr' with
        | nil he => exact hlp.of_lwEquiv (mutate_isSkew hB) (he.symm (mutate_isSkew hB))
      · obtain ⟨o3, hr3, hlp3⟩ := h.2 (k :: ks)
        cases hr3 with
        | cons hw3 hs3 hr3' =>
          cases hs3 with
          | minus hm3 => exact absurd hm3 (hm _ hw3)
          | plus hp3 =>
            have he := mutPlus_lwEquiv hB ((hw.symm hB).trans hw3) hp hp3
            exact ⟨o3, LRun.of_lwEquiv he hr3', hlp3⟩

lemma mutate_eq_of_zero {B : Mat n} (hB : IsSkew B) {k v w : Fin n} (hv : v ≠ k) (hw : w ≠ k)
    (h : B k v = 0 ∨ B k w = 0) : mutate k B v w = B v w := by
  have hvk : B v k = -B k v := hB k v
  apply mutate_eq_of_no_path B hv hw
  · rintro ⟨h1, h2⟩; rcases h with h | h
    · rw [hvk, h] at h1; simp at h1
    · rw [h] at h2; exact lt_irrefl _ h2
  · rintro ⟨h1, h2⟩; rcases h with h | h
    · rw [hvk, h] at h1; simp at h1
    · rw [h] at h2; exact lt_irrefl _ h2

lemma cutDeg_mutPlus_ne {B : Mat n} (o : Equiv.Perm (Fin n)) {k v w : Fin n} (hv : v ≠ k)
    (hw : w ≠ k) : cutDeg (mutPlus B o k) v w = cutDeg o v w := by
  unfold cutDeg; simp only [mutPlus_lt_iff_of_ne o hw hv]

/-- An **obstruction path** of length `m ≥ 2` [P10, Necessity]: distinct vertices `x 0, …, x m`
without chords, whose first and last arrows `x 0 → x 1`, `x (m-1) → x m` are cut and whose interior
edges are uncut (with either orientation). -/
structure Obs (B : Mat n) (o : Equiv.Perm (Fin n)) (x : ℕ → Fin n) (m : ℕ) : Prop where
  two : 2 ≤ m
  inj : ∀ s t, s ≤ m → t ≤ m → x s = x t → s = t
  chordless : ∀ s t, t ≤ m → s + 2 ≤ t → B (x s) (x t) = 0
  first : 0 < B (x 0) (x 1) ∧ cutDeg o (x 0) (x 1) = 1
  last : 0 < B (x (m - 1)) (x m) ∧ cutDeg o (x (m - 1)) (x m) = 1
  mid : ∀ s, 1 ≤ s → s + 2 ≤ m →
    (0 < B (x s) (x (s + 1)) ∧ cutDeg o (x s) (x (s + 1)) = 0) ∨
      (0 < B (x (s + 1)) (x s) ∧ cutDeg o (x (s + 1)) (x s) = 0)

/-- **[P10, Necessity]** An order with an obstruction path is not TLP: for length two the middle
vertex has two successive cut arrows; for longer paths the move at `x 1` is forced (its incoming
arrow is cut), and the result has a shorter obstruction path. -/
theorem not_tlp_of_obs : ∀ (m : ℕ) {B : Mat n} {o : Equiv.Perm (Fin n)} {x : ℕ → Fin n},
    IsSkew B → Obs B o x m → ¬ TLP B o
  | 0, _, _, _, _, hO, _ => absurd hO.two (by norm_num)
  | 1, _, _, _, _, hO, _ => absurd hO.two (by norm_num)
  | 2, _, _, x, hB, hO, hT =>
    hT.1.not_cut_cut hB (x 1) hO.first.1 hO.last.1 ⟨hO.first.2, hO.last.2⟩
  | m + 3, B, o, x, hB, hO, hT => by
    have hne : ∀ a b, a ≤ m + 3 → b ≤ m + 3 → a ≠ b → x a ≠ x b :=
      fun a b ha hb hab e => hab (hO.inj a b ha hb e)
    have hnm : ∀ o', LWEquiv B o o' → ¬ MinusAt B o' (x 1) := by
      intro o' he hm
      have h1 := (hm (x 0) hO.first.1).1
      have h2 := (lwEquiv_iff_cutDeg hB).1 he (x 0) (x 1) hO.first.1
      rw [hO.first.2, eq_comm, cutDeg_eq_one_iff] at h2
      omega
    obtain ⟨o1, he, hp, hT'⟩ := hT.forced_plus hB hnm
    have hB' : IsSkew (mutate (x 1) B) := mutate_isSkew hB
    have hd1 : ∀ v w, 0 < B v w → cutDeg o1 v w = cutDeg o v w := fun v w h =>
      ((lwEquiv_iff_cutDeg hB).1 he v w h).symm
    -- entries and degrees away from `x 1` and its neighbours on the path are unchanged
    have hk0 : ∀ a, 3 ≤ a → a ≤ m + 3 → B (x 1) (x a) = 0 := fun a h3 ha =>
      hO.chordless 1 a ha (by omega)
    have hkeep : ∀ a b, a ≤ m + 3 → b ≤ m + 3 → a ≠ 1 → b ≠ 1 → (3 ≤ a ∨ 3 ≤ b) →
        mutate (x 1) B (x a) (x b) = B (x a) (x b) := by
      intro a b ha hb ha1 hb1 h3
      refine mutate_eq_of_zero hB (hne a 1 ha (by omega) ha1) (hne b 1 hb (by omega) hb1) ?_
      rcases h3 with h3 | h3
      · exact Or.inl (hk0 a h3 ha)
      · exact Or.inr (hk0 b h3 hb)
    have hdeg : ∀ a b, a ≤ m + 3 → b ≤ m + 3 → a ≠ 1 → b ≠ 1 → 0 < B (x a) (x b) →
        cutDeg (mutPlus B o1 (x 1)) (x a) (x b) = cutDeg o (x a) (x b) := by
      intro a b ha hb ha1 hb1 hab
      rw [cutDeg_mutPlus_ne o1 (hne a 1 ha (by omega) ha1) (hne b 1 hb (by omega) hb1),
        hd1 _ _ hab]
    -- the last arrow and the interior edges `s ≥ 2` survive
    have hlast : 0 < mutate (x 1) B (x (m + 2)) (x (m + 3)) ∧
        cutDeg (mutPlus B o1 (x 1)) (x (m + 2)) (x (m + 3)) = 1 := by
      have hl := hO.last
      rw [show m + 3 - 1 = m + 2 by omega] at hl
      rw [hkeep _ _ (by omega) le_rfl (by omega) (by omega) (Or.inr (by omega)),
        hdeg _ _ (by omega) le_rfl (by omega) (by omega) hl.1]
      exact hl
    have hmid : ∀ s, 2 ≤ s → s + 2 ≤ m + 3 →
        (0 < mutate (x 1) B (x s) (x (s + 1)) ∧
            cutDeg (mutPlus B o1 (x 1)) (x s) (x (s + 1)) = 0) ∨
          (0 < mutate (x 1) B (x (s + 1)) (x s) ∧
            cutDeg (mutPlus B o1 (x 1)) (x (s + 1)) (x s) = 0) := by
      intro s hs1 hs2
      rw [hkeep s (s + 1) (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega)),
        hkeep (s + 1) s (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))]
      rcases hO.mid s (by omega) hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h1, by rw [hdeg _ _ (by omega) (by omega) (by omega) (by omega) h1]; exact h2⟩
      · right; exact ⟨h1, by rw [hdeg _ _ (by omega) (by omega) (by omega) (by omega) h1]; exact h2⟩
    rcases hO.mid 1 le_rfl (by omega) with ⟨h12, c12⟩ | ⟨h21, c21⟩
    · -- `x 1 → x 2`: drop `x 1`; the new arrow `x 0 → x 2` is cut
      set y : ℕ → Fin n := fun r => if r = 0 then x 0 else x (r + 1) with hy
      have y0 : y 0 = x 0 := by simp [hy]
      have ys : ∀ r, r ≠ 0 → y r = x (r + 1) := fun r hr => by simp [hy, hr]
      refine not_tlp_of_obs (m + 2) (x := y) hB' ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ hT'
      · intro s t hs ht e
        by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
        · omega
        · rw [hs0, y0, ys t ht0] at e; have := hO.inj _ _ (by omega) (by omega) e; omega
        · rw [ht0, y0, ys s hs0] at e; have := hO.inj _ _ (by omega) (by omega) e; omega
        · rw [ys s hs0, ys t ht0] at e; have := hO.inj _ _ (by omega) (by omega) e; omega
      · intro s t ht hst
        rw [ys t (by omega)]
        by_cases hs0 : s = 0
        · rw [hs0, y0, hkeep 0 (t + 1) (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega))]
          exact hO.chordless 0 (t + 1) (by omega) (by omega)
        · rw [ys s hs0, hkeep (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega))]
          exact hO.chordless (s + 1) (t + 1) (by omega) (by omega)
      · rw [y0, ys 1 one_ne_zero]
        have h0k := hO.first.1
        have hx02 : B (x 0) (x 2) = 0 := hO.chordless 0 2 (by omega) le_rfl
        have hx0 := hne 0 1 (by omega) (by omega) (by omega)
        have hx2 := hne 2 1 (by omega) (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · simp only [mutate, if_neg (show ¬ (x 0 = x 1 ∨ x 2 = x 1) by tauto)]
          rw [hx02, pos_self' h0k.le, pos_self' h12.le, pos_zero' (by omega : -B (x 0) (x 1) ≤ 0)]
          have := mul_pos h0k h12
          linarith
        · rw [cutDeg_mutPlus_ne o1 hx0 hx2, cutDeg_eq_one_iff]
          have hpath := hp.lt_iff_of_path hB h0k h12
          have hc := hd1 _ _ h0k
          rw [hO.first.2, cutDeg_eq_one_iff] at hc
          have h02 := opos_injective' o1 (hne 0 2 (by omega) (by omega) (by omega))
          by_contra hcon
          have hlt : opos o1 (x 0) < opos o1 (x 2) := lt_of_le_of_ne (not_lt.1 hcon) h02
          have := hpath.1 hlt
          omega
      · rw [show m + 2 - 1 = m + 1 by omega, ys (m + 1) (by omega), ys (m + 2) (by omega)]
        exact hlast
      · intro s hs1 hs2
        rw [ys s (by omega), ys (s + 1) (by omega)]
        exact hmid (s + 1) (by omega) (by omega)
    · -- `x 2 → x 1`: drop `x 0`; the reversed arrow `x 1 → x 2` is cut
      set y : ℕ → Fin n := fun r => x (r + 1) with hy
      refine not_tlp_of_obs (m + 2) (x := y) hB' ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩ hT'
      · intro s t hs ht e
        have := hO.inj _ _ (by omega) (by omega) e; omega
      · intro s t ht hst
        simp only [hy]
        by_cases hs0 : s = 0
        · rw [hs0, mutate_apply_k_left, hk0 (t + 1) (by omega) (by omega), neg_zero]
        · rw [hkeep (s + 1) (t + 1) (by omega) (by omega) (by omega) (by omega)
            (Or.inr (by omega))]
          exact hO.chordless (s + 1) (t + 1) (by omega) (by omega)
      · simp only [hy]
        have hx2 := hne 2 1 (by omega) (by omega) (by omega)
        refine ⟨?_, ?_⟩
        · rw [mutate_apply_k_left, hB (x 2) (x 1)] at *
          linarith
        · rw [cutDeg_eq_one_iff, mutPlus_lt_k o1 hx2]
          have hc := hd1 _ _ h21
          rw [c21, cutDeg_eq_zero_iff hx2] at hc
          have := opos_le_plusPos (B := B) o1 (k := x 1) (Or.inr rfl)
          omega
      · simp only [hy]
        rw [show m + 2 - 1 = m + 1 by omega]
        exact hlast
      · intro s hs1 hs2
        simp only [hy]
        exact hmid (s + 1) (by omega) (by omega)

/-! ### Necessity: heights and minimal bad walks -/

/-- A walk of length `m` in the underlying graph of `B`. -/
def IsWalk (B : Mat n) (x : ℕ → Fin n) (m : ℕ) : Prop := ∀ s < m, B (x s) (x (s + 1)) ≠ 0

lemma IsWalk.sub {B : Mat n} {x : ℕ → Fin n} {m : ℕ} (hx : IsWalk B x m) {s t : ℕ} (hst : s ≤ t)
    (ht : t ≤ m) : IsWalk B (fun r => x (s + r)) (t - s) := fun r hr => by
  have := hx (s + r) (by omega)
  simpa only [show s + (r + 1) = s + r + 1 by omega] using this

lemma IsWalk.rev {B : Mat n} (hB : IsSkew B) {x : ℕ → Fin n} {m : ℕ} (hx : IsWalk B x m)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) : IsWalk B (fun r => x (t - r)) (t - s) := fun r hr => by
  have := hx (t - (r + 1)) (by omega)
  rw [show t - (r + 1) + 1 = t - r by omega] at this
  intro h0
  apply this
  rw [hB (x (t - r)) (x (t - (r + 1))), h0, neg_zero]

lemma IsWalk.shortcut {B : Mat n} {x : ℕ → Fin n} {m : ℕ} (hx : IsWalk B x m) {s g : ℕ}
    (hsg : s + g ≤ m) (hj : s + g < m → B (x s) (x (s + g + 1)) ≠ 0) :
    IsWalk B (fun r => if r ≤ s then x r else x (r + g)) (m - g) := fun r hr => by
  by_cases h1 : r + 1 ≤ s
  · simp only [if_pos (show r ≤ s by omega), if_pos h1]; exact hx r (by omega)
  · by_cases h2 : r = s
    · subst h2
      simp only [le_refl, if_true, if_neg h1, show r + 1 + g = r + g + 1 by omega]
      exact hj (by omega)
    · simp only [if_neg (show ¬ r ≤ s by omega), if_neg h1, show r + 1 + g = r + g + 1 by omega]
      exact hx (r + g) (by omega)

/-- Along an edge the height changes by at most one; it goes up exactly along cut arrows and stays
put exactly along uncut arrows. -/
lemma height_step {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {p : Fin n → ℤ}
    (hp : ∀ i j, 0 < B i j → cutDeg o i j = p j - p i) {u v : Fin n} (h : B u v ≠ 0) :
    (p v = p u + 1 ∧ 0 < B u v ∧ cutDeg o u v = 1) ∨
      (p v = p u ∧ ((0 < B u v ∧ cutDeg o u v = 0) ∨ (0 < B v u ∧ cutDeg o v u = 0))) ∨
      p v = p u - 1 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hvu : 0 < B v u := by rw [hB u v]; omega
    have := hp v u hvu
    rcases cutDeg_mem o v u with c | c
    · right; left; exact ⟨by omega, Or.inr ⟨hvu, c⟩⟩
    · right; right; omega
  · have := hp u v hlt
    rcases cutDeg_mem o u v with c | c
    · right; left; exact ⟨by omega, Or.inl ⟨hlt, c⟩⟩
    · left; exact ⟨by omega, hlt, c⟩

/-- **[P10, Necessity]** For a TLP order with heights `p` (`d(i → j) = p_j - p_i`), heights along
any walk rise by at most one: a minimal walk rising by two is an obstruction path. -/
theorem height_range {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hT : TLP B o)
    {p : Fin n → ℤ} (hp : ∀ i j, 0 < B i j → cutDeg o i j = p j - p i) :
    ∀ (m : ℕ) (x : ℕ → Fin n), IsWalk B x m → p (x m) - p (x 0) ≤ 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ m, ∃ x : ℕ → Fin n, IsWalk B x m ∧ 1 < p (x m) - p (x 0) := hcon
  obtain ⟨x, hx, hbad⟩ := Nat.find_spec hex
  have hmin : ∀ m' < Nat.find hex, ∀ y : ℕ → Fin n, IsWalk B y m' → p (y m') - p (y 0) ≤ 1 := by
    intro m' hm' y hy
    by_contra hc
    push Not at hc
    exact Nat.find_min hex hm' ⟨y, hy, hc⟩
  generalize Nat.find hex = m at hx hbad hmin
  have hsub : ∀ s t, s ≤ t → t ≤ m → t - s < m →
      p (x t) - p (x s) ≤ 1 ∧ p (x s) - p (x t) ≤ 1 := by
    intro s t hst ht hlt
    constructor
    · have := hmin _ hlt _ (hx.sub hst ht)
      simpa only [show s + (t - s) = t by omega, add_zero] using this
    · have := hmin _ hlt _ (hx.rev hB hst ht)
      simpa only [show t - (t - s) = s by omega, Nat.sub_zero] using this
  have hm0 : m ≠ 0 := by rintro rfl; simp at hbad
  have hm1 : m ≠ 1 := by
    rintro rfl
    have h01 : B (x 0) (x 1) ≠ 0 := hx 0 (by omega)
    rcases height_step hB hp h01 with h | h | h <;> omega
  have hlev : ∀ s, 0 < s → s < m → p (x s) = p (x 0) + 1 := by
    intro s h0 hm
    have h1 := (hsub 0 s (by omega) (by omega) (by omega)).1
    have h2 := (hsub s m (by omega) le_rfl (by omega)).1
    omega
  have htop : p (x m) = p (x 0) + 2 := by
    have h1 := (hsub (m - 1) m (by omega) le_rfl (by omega)).1
    have h2 := hlev (m - 1) (by omega) (by omega)
    omega
  -- shortcuts are impossible
  have hshort : ∀ s g, s + g ≤ m → 1 ≤ g → (s + g < m → B (x s) (x (s + g + 1)) ≠ 0) →
      (s + g = m → x s = x m) → False := by
    intro s g hsg hg hj he
    have hz := hx.shortcut hsg hj
    have := hmin (m - g) (by omega) _ hz
    simp only [Nat.zero_le, if_true] at this
    by_cases hend : m - g ≤ s
    · rw [if_pos hend, show m - g = s by omega, he (by omega)] at this
      omega
    · rw [if_neg hend, show m - g + g = m by omega] at this
      omega
  have hinj : ∀ s t, s ≤ m → t ≤ m → x s = x t → s = t := by
    intro s t hs ht e
    by_contra hst
    rcases lt_or_gt_of_ne hst with h | h
    · exact hshort s (t - s) (by omega) (by omega)
        (fun h' => by rw [show s + (t - s) + 1 = t + 1 by omega, e]; exact hx t (by omega))
        (fun h' => by rw [e, show t = m by omega])
    · exact hshort t (s - t) (by omega) (by omega)
        (fun h' => by rw [show t + (s - t) + 1 = s + 1 by omega, ← e]; exact hx s (by omega))
        (fun h' => by rw [← e, show s = m by omega])
  have hchord : ∀ s t, t ≤ m → s + 2 ≤ t → B (x s) (x t) = 0 := by
    intro s t ht hst
    by_contra hc
    exact hshort s (t - s - 1) (by omega) (by omega)
      (fun _ => by rw [show s + (t - s - 1) + 1 = t by omega]; exact hc) (fun h' => by omega)
  have hobs : Obs B o x m := by
    refine ⟨by omega, hinj, hchord, ?_, ?_, ?_⟩
    · have h1 := hlev 1 (by omega) (by omega)
      have h01 : B (x 0) (x 1) ≠ 0 := hx 0 (by omega)
      rcases height_step hB hp h01 with h | h | h
      · exact h.2
      · omega
      · omega
    · have h1 := hlev (m - 1) (by omega) (by omega)
      have e : m - 1 + 1 = m := by omega
      have hw := hx (m - 1) (by omega)
      rw [e] at hw
      rcases height_step hB hp hw with h | h | h
      · exact h.2
      · omega
      · omega
    · intro s hs1 hs2
      have h1 := hlev s (by omega) (by omega)
      have h2 := hlev (s + 1) (by omega) (by omega)
      rcases height_step hB hp (hx s (by omega)) with h | h | h
      · omega
      · exact h.2
      · omega
  exact not_tlp_of_obs m hB hobs hT

/-- A TLP order of an acyclic matrix has integer heights: `d(i → j) = p_j - p_i` on every arrow
(it lies in the cyclic class of a topological order, [FN, Thm 14.3], [Ne, Rem 1.2]). -/
theorem exists_height_of_tlp {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B)
    {o : Equiv.Perm (Fin n)} (hT : TLP B o) :
    ∃ p : Fin n → ℤ, ∀ i j, 0 < B i j → cutDeg o i j = p j - p i := by
  obtain ⟨σ, hσ⟩ := hA
  have htop : ∀ v w, 0 < B v w → opos σ v < opos σ w := by
    intro v w hvw
    by_contra hc
    have hne : σ.symm w ≠ σ.symm v := fun e => by
      have := σ.symm.injective e; subst this; have := hB w w; omega
    have hlt : σ.symm w < σ.symm v :=
      lt_of_le_of_ne (Fin.le_def.2 (not_lt.1 hc)) hne
    have := hσ _ _ hlt
    simp only [relabel_apply, Equiv.apply_symm_apply] at this
    rw [hB v w] at this
    omega
  obtain ⟨g, hg⟩ := (tlp_wEquiv_of_totallyProper hB hT (neville_rem_1_2 hB htop)).exists_pot hB
  refine ⟨g, fun i j hij => ?_⟩
  have := hg i j hij.ne'
  rw [eta_eq_cutDeg hij, eta_eq_cutDeg hij,
    (cutDeg_eq_zero_iff (ne_of_pos hB hij)).2 (htop i j hij)] at this
  omega

/-- `u` and `w` are joined by a walk. -/
def Conn (B : Mat n) (u w : Fin n) : Prop := ∃ m, ∃ x : ℕ → Fin n, IsWalk B x m ∧ x 0 = u ∧ x m = w

lemma Conn.refl (B : Mat n) (u : Fin n) : Conn B u u :=
  ⟨0, fun _ => u, fun s hs => absurd hs (by omega), rfl, rfl⟩

lemma Conn.snoc {B : Mat n} {u v w : Fin n} (h : Conn B u v) (hvw : B v w ≠ 0) : Conn B u w := by
  obtain ⟨m, x, hx, h0, hm⟩ := h
  refine ⟨m + 1, fun r => if r ≤ m then x r else w, fun s hs => ?_, by simp [h0], by simp⟩
  by_cases hsm : s + 1 ≤ m
  · simp only [if_pos (show s ≤ m by omega), if_pos hsm]; exact hx s (by omega)
  · have : s = m := by omega
    subst this
    simp only [le_refl, if_true, if_neg hsm, hm]
    exact hvw

/-- Heights whose rise along every walk is at most one can be normalized to `{0,1}` on each
component. -/
theorem exists_tear_of_height {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {p : Fin n → ℤ} (hp : ∀ i j, 0 < B i j → cutDeg o i j = p j - p i)
    (hr : ∀ (m : ℕ) (x : ℕ → Fin n), IsWalk B x m → p (x m) - p (x 0) ≤ 1) :
    ∃ h, IsTear B o h := by
  classical
  let S : Fin n → Finset (Fin n) := fun i => Finset.univ.filter fun j => Conn B j i
  have hmem : ∀ i j, j ∈ S i ↔ Conn B j i := fun i j => by simp [S]
  have hS : ∀ i, (S i).Nonempty := fun i => ⟨i, (hmem i i).2 (Conn.refl B i)⟩
  let mn : Fin n → ℤ := fun i => (S i).inf' (hS i) p
  have hle : ∀ i j, Conn B j i → mn i ≤ p j := fun i j h => Finset.inf'_le _ ((hmem i j).2 h)
  refine ⟨fun i => p i - mn i, fun i => ?_, fun i j hij => ?_⟩
  · have h1 := hle i i (Conn.refl B i)
    obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' (hS i) p
    obtain ⟨m, x, hx, h0, hm⟩ := (hmem i j).1 hj
    have := hr m x hx
    rw [h0, hm] at this
    have e : mn i = p j := he
    simp only
    omega
  · have hji : B j i ≠ 0 := by rw [hB i j]; omega
    have h1 : mn i ≤ mn j := Finset.le_inf' _ _ fun a ha =>
      hle i a (((hmem j a).1 ha).snoc hji)
    have h2 : mn j ≤ mn i := Finset.le_inf' _ _ fun a ha =>
      hle j a (((hmem i a).1 ha).snoc hij.ne')
    rw [hp i j hij]
    simp only
    omega

/-! ### The characterization -/

/-- **[P10, Proposition (L1)]** For an acyclic matrix `B`, an order `o` is TLP iff its cut degrees
have the form `d(i → j) = h_j - h_i` with `h ∈ {0, 1}` (on each component). Such orders are even
online TLP (seed orders). -/
theorem tlp_acyclic_iff {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) (o : Equiv.Perm (Fin n)) :
    TLP B o ↔ ∃ h : Fin n → ℤ, (∀ i, h i = 0 ∨ h i = 1) ∧
      ∀ i j, 0 < B i j → cutDeg o i j = h j - h i := by
  constructor
  · intro hT
    obtain ⟨p, hp⟩ := exists_height_of_tlp hB hA hT
    exact exists_tear_of_height hB hp (height_range hB hT hp)
  · rintro ⟨h, ht⟩
    exact (tlpOnline_of_tear hB ht).tlp

/-- For an acyclic matrix, TLP and online TLP agree. -/
theorem tlpOnline_iff_tlp_of_acyclic {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B)
    (o : Equiv.Perm (Fin n)) : TLPOnline B o ↔ TLP B o := by
  refine ⟨TLPOnline.tlp, fun hT => ?_⟩
  obtain ⟨h, ht⟩ := (tlp_acyclic_iff hB hA o).1 hT
  exact tlpOnline_of_tear hB ht

/-! ### Tearings of topological orders -/

/-- Moving the first `m` positions of a topological order `o₀` to the end gives a `{0,1}`-height
(`0` on the moved prefix, `1` on the rest). -/
lemma isTear_rotBy {B : Mat n} {o₀ : Equiv.Perm (Fin n)}
    (htop : ∀ v w, 0 < B v w → opos o₀ v < opos o₀ w) (m : ℕ) :
    IsTear B (rotBy o₀ (· < m)) (fun v => if opos o₀ v < m then 0 else 1) := by
  refine ⟨fun i => by dsimp only; split_ifs <;> simp, fun i j hij => ?_⟩
  have h1 := htop i j hij
  have hi := opos_lt o₀ i
  have hj := opos_lt o₀ j
  unfold cutDeg
  simp only [rotBy_lt_iff, rotKey]
  split_ifs <;> omega

/-- The key of the topological order listing the height-`0` vertices, then the height-`1` ones,
each in the order `o`. -/
def tearKey (h : Fin n → ℤ) (o : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := (h v).toNat * n + opos o v

lemma tearKey_injective {h : Fin n → ℤ} (h01 : ∀ i, h i = 0 ∨ h i = 1) (o : Equiv.Perm (Fin n)) :
    Function.Injective (tearKey h o) := by
  intro v w e
  unfold tearKey at e
  have hv := opos_lt o v
  have hw := opos_lt o w
  rcases h01 v with a | a <;> rcases h01 w with b | b <;> simp only [a, b] at e <;>
    simp at e <;> exact opos_injective o (by omega)

/-- **[P10, Proposition (L1)], tearing form**: for an acyclic matrix `B`, an order is TLP iff it is
linearly wiggle equivalent to a tearing of a topological order `o₀` (the first `m` positions of `o₀`
moved to the end). -/
theorem tlp_acyclic_iff_tearing {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B)
    (o : Equiv.Perm (Fin n)) :
    TLP B o ↔ ∃ o₀ : Equiv.Perm (Fin n), (∀ v w, 0 < B v w → opos o₀ v < opos o₀ w) ∧
      ∃ m : ℕ, LWEquiv B o (rotBy o₀ (· < m)) := by
  constructor
  · intro hT
    obtain ⟨h, h01, hd⟩ := (tlp_acyclic_iff hB hA o).1 hT
    set f := tearKey h o
    have hf := tearKey_injective h01 o
    set o₀ := ofKey f hf
    have hz : ∀ v, h v = 0 → (h v).toNat = 0 := fun v e => by rw [e]; rfl
    have ho : ∀ v, h v = 1 → (h v).toNat = 1 := fun v e => by rw [e]; rfl
    have htop : ∀ v w, 0 < B v w → opos o₀ v < opos o₀ w := by
      intro v w hvw
      rw [opos_ofKey_lt_iff]
      have := hd v w hvw
      have hv := opos_lt o v
      have hw := opos_lt o w
      simp only [f, tearKey]
      rcases h01 v with a | a <;> rcases h01 w with b | b
      · rw [hz v a, hz w b]; rw [a, b, sub_self, cutDeg_eq_zero_iff (ne_of_pos hB hvw)] at this
        omega
      · rw [hz v a, ho w b]; omega
      · rw [a, b] at this; rcases cutDeg_mem o v w with c | c <;> omega
      · rw [ho v a, ho w b]; rw [a, b, sub_self, cutDeg_eq_zero_iff (ne_of_pos hB hvw)] at this
        omega
    set m := (Finset.univ.filter fun u => h u = 0).card
    have hpos : ∀ v, opos o₀ v < m ↔ h v = 0 := by
      intro v
      have hk : opos o₀ v = (Finset.univ.filter fun u => f u < f v).card := by
        rw [opos_ofKey]; rfl
      rw [hk]
      rcases h01 v with a | a
      · simp only [a, iff_true]
        have hsub : (Finset.univ.filter fun u => f u < f v) ⊆
            (Finset.univ.filter fun u => h u = 0).erase v := by
          intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, tearKey] at hu
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun e => by subst e; omega, ?_⟩
          rcases h01 u with b | b
          · exact b
          · rw [ho u b, hz v a] at hu; have := opos_lt o v; omega
        have hmem : v ∈ Finset.univ.filter fun u => h u = 0 := by simp [a]
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem] at this
        have : 0 < m := Finset.card_pos.2 ⟨v, hmem⟩
        omega
      · simp only [a, show ¬ ((1 : ℤ) = 0) by norm_num, iff_false, not_lt]
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        simp only [f, tearKey]
        rw [hz u hu, ho v a]
        have := opos_lt o u
        omega
    refine ⟨o₀, htop, m, (lwEquiv_iff_cutDeg hB).2 fun i j hij => ?_⟩
    rw [(isTear_rotBy htop m).2 i j hij, hd i j hij]
    simp only
    have hi := hpos i
    have hj := hpos j
    rcases h01 i with a | a <;> rcases h01 j with b | b <;>
      simp only [a, b, iff_true, show ¬ ((1 : ℤ) = 0) by norm_num, iff_false] at hi hj <;>
      simp [hi, hj, a, b]
  · rintro ⟨o₀, htop, m, hlw⟩
    exact (tlp_congr hB hlw).2 (tlpOnline_of_tear hB (isTear_rotBy htop m)).tlp

end QuiverMutation.TLP
