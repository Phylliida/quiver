import QuiverMutation.CounterSim.Copies
import QuiverMutation.CounterSim.PairMore

/-!
# Backward pairing in one copy (P6 proof, §4.4, Lemma 8)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.4.

For a copy word `u` (letters in copy `c`) whose copy-`c` rows end at the `π`-pullback of `B(C')`:
strict normalization (Lemma 6) with the column one on copy `c`; the mates `m = π⁻¹ ∘ swap ∘ π`
(`PairInv` at the end from the opposite rows of `B(C')` and the zero marker charges); backward
pairing (`pairing`); marker supports carried back to the start (`pair_back`) identify `m` with the
physical mates; hence `copy_pairs`: `u` is replaced by `≤ |u| / 2` site moves of copy `c`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-- Exchange the two members of an active vertex. -/
def swapM : Vtx m s → Vtx m s
  | .inl ((e, b), ν) => .inl ((e, b), !ν)
  | .inr o => .inr o

lemma swapM_swapM (v : Vtx m s) : swapM (swapM v) = v := by
  rcases v with ⟨⟨e, b⟩, ν⟩ | o <;> simp [swapM]

/-- Vertices of copy `c`. -/
def actC (c : Bool) (v : Vtx m s) : Prop := cpy v = some c

lemma actC_iff {c : Bool} {v : Vtx m s} : actC c v ↔ ∃ a γ, v = .inl ((c, a), γ) := by
  constructor
  · intro h
    rcases v with ⟨⟨e, b⟩, ν⟩ | o
    · simp only [actC, cpy, Option.some.injEq] at h
      exact ⟨b, ν, by rw [h]⟩
    · simp [actC, cpy] at h
  · rintro ⟨a, γ, rfl⟩; rfl

lemma actC_inl (c : Bool) (a : Site m s) (γ : Bool) : actC c (.inl ((c, a), γ) : Vtx m s) := rfl

lemma not_actC_inr (c : Bool) (o : Option (Row m s)) : ¬ actC c (.inr o : Vtx m s) := by
  simp [actC, cpy]

/-- The column one on copy `c`. -/
def vC (c : Bool) (v : Vtx m s) : ℤ := if cpy v = some c then 1 else 0

/-- The marker vertex of a site. -/
def mkV (b : Site m s) : Vtx m s := .inr (some (.inr b))

variable (M : Machine m s)

lemma Bst_mk (z : Coord m s → ℤ) (b a : Site m s) (e γ : Bool) :
    Bst M z 0 ∅ (mkV b) (.inl ((e, a), γ)) = sg γ * (sg e * (gsc (.inr b) * if a = b then 1 else 0)) := by
  unfold mkV
  rw [Bst_oa]
  simp only [Xs, Ys, xrow_mk, yrow_mk, mul_zero, zero_add]

lemma good_copy (c : Bool) (z : Coord m s → ℤ) :
    Good (actC c) (⟨Bst M z 0 ∅, vC c⟩ : St (Vtx m s)) where
  skew := Bst_skew M _ _ _
  even := fun i j _ _ => Bst_even M z i j
  frz := by
    intro i hi
    show (if cpy i = some c then 1 else 0) = 0
    exact if_neg hi
  ker := by
    intro i hi
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hi
    simp only [mulVec, dotProduct]
    rw [sum_vtx]
    have h0 : ∀ o : Option (Row m s), vC c (.inr o : Vtx m s) = 0 := fun o => by simp [vC, cpy]
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_eq_zero (fun c' _ => Finset.sum_eq_zero (fun b _ => ?_))
    have e1 : vC c (.inl ((c', b), false) : Vtx m s) = vC c (.inl ((c', b), true)) := by simp [vC, cpy]
    rw [e1, ← add_mul, Bst_aa, Bst_aa]
    simp only [sg_false, sg_true]; ring

lemma charge_mk (c : Bool) (z : Coord m s → ℤ) (b : Site m s) :
    (Bst M z 0 ∅ *ᵥ vC c) (mkV b) = 0 := by
  simp only [mulVec, dotProduct]
  rw [sum_vtx]
  have h0 : ∀ o : Option (Row m s), vC c (.inr o : Vtx m s) = 0 := fun o => by simp [vC, cpy]
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_eq_zero (fun c' _ => Finset.sum_eq_zero (fun a _ => ?_))
  have e1 : vC c (.inl ((c', a), false) : Vtx m s) = vC c (.inl ((c', a), true)) := by simp [vC, cpy]
  rw [e1, ← add_mul, Bst_mk, Bst_mk]
  simp only [sg_false, sg_true]; ring

/-! ### The copy structure of `π` -/

section perm
variable {π : Equiv.Perm (Vtx m s)} {d : Bool}

lemma symm_copy (hπ : ∀ o, π (.inr o) = .inr o)
    (hcopy : ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν))
    (c : Bool) (b : Site m s) (ν : Bool) : ∃ a γ, π.symm (.inl ((xor c d, b), ν)) = .inl ((c, a), γ) := by
  rcases hy : π.symm (.inl ((xor c d, b), ν)) with ⟨⟨c'', a⟩, γ⟩ | o
  · obtain ⟨b', ν', hb'⟩ := hcopy c'' a γ
    have h1 : π (.inl ((c'', a), γ)) = .inl ((xor c d, b), ν) := by
      rw [← hy, Equiv.apply_symm_apply]
    rw [hb'] at h1
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h1
    have : c'' = c := by
      have h2 := h1.1.1
      revert h2; cases c <;> cases c'' <;> cases d <;> decide
    exact ⟨a, γ, by rw [this]⟩
  · exfalso
    have := congrArg π hy
    rw [Equiv.apply_symm_apply, hπ] at this
    exact Sum.inl_ne_inr this

/-- The mates `π⁻¹ ∘ swap ∘ π`. -/
def mateOf (π : Equiv.Perm (Vtx m s)) (x : Vtx m s) : Vtx m s := π.symm (swapM (π x))

lemma isMate_mateOf (hπ : ∀ o, π (.inr o) = .inr o)
    (hcopy : ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν)) (c : Bool) :
    IsMate (actC c) (mateOf π) where
  act_m := by
    intro x hx
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hx
    obtain ⟨b, ν, hb⟩ := hcopy c a γ
    obtain ⟨a', γ', ha'⟩ := symm_copy hπ hcopy c b (!ν)
    unfold mateOf
    rw [hb]
    show actC c (π.symm (.inl ((xor c d, b), !ν)))
    rw [ha']; rfl
  invol := by
    intro x _
    unfold mateOf
    rw [Equiv.apply_symm_apply, swapM_swapM, Equiv.symm_apply_apply]
  ne := by
    intro x hx h
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hx
    obtain ⟨b, ν, hb⟩ := hcopy c a γ
    unfold mateOf at h
    have := congrArg π h
    rw [Equiv.apply_symm_apply, hb] at this
    simp [swapM] at this

end perm

/-! ### Pair words with physical mates are site words -/

theorem pairword_sites (C : Config m s) (c : Bool) (mt : Vtx m s → Vtx m s)
    (hphys : ∀ a γ, mt (.inl ((c, a), γ)) = .inl ((c, a), !γ)) {w : List (Vtx m s)}
    (hw : PairWord (actC c) mt w) :
    ∃ L : List (Bool × Site m s), (∀ p ∈ L, p.1 = c) ∧ w.length = 2 * L.length ∧
      gmutateSeq w (Bmat M C) = L.foldl (fun B a => smove a B) (Bmat M C) := by
  induction hw with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | @snoc w j hj _ ih =>
    obtain ⟨L, hL1, hL2, hL3⟩ := ih
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hj
    refine ⟨L ++ [(c, a)], ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · exact hL1 p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]
    · simp [hL2]; ring
    · rw [gmutateSeq_append, hL3, List.foldl_append, hphys]
      have hB0 : Bmat M C = Msite (dblE (Esite M)) (fun x => flipS ∅ x.2) (dbl (Xs ∅))
          (dbl (Ys M (enc (liftC C)) 0)) Wg := rfl
      obtain ⟨W', _, hB'⟩ := foldl_smove_Msite (dblE_skew (Esite_skew M)) L
        ((fun x => flipS ∅ x.2), dbl (Xs ∅), dbl (Ys M (enc (liftC C)) 0)) Wg Wg_skew
      rw [← hB0] at hB'
      rw [hB']
      set B' := Msite (dblE (Esite M)) _ _ _ W'
      have hz : ∀ γ ν, B' (.inl ((c, a), γ)) (.inl ((c, a), ν)) = 0 := by
        intro γ ν
        show sg _ * sg _ * dblE (Esite M) (c, a) (c, a) = 0
        unfold dblE
        rw [if_pos rfl, Esite_diag, mul_zero, mul_zero]
      show gmutate (.inl ((c, a), !γ)) (gmutate (.inl ((c, a), γ)) B') = smove (c, a) B'
      cases γ
      · rfl
      · show gmutate (.inl ((c, a), false)) (gmutate (.inl ((c, a), true)) B') =
          gmutate (.inl ((c, a), true)) (gmutate (.inl ((c, a), false)) B')
        exact gmutate_comm (by simp) (hz _ _) (hz _ _)

/-! ### Lemma 8 in one copy -/

/-- **Lemma 8 (one copy).** A copy word whose copy rows end at the `π`-pullback of `B(C')` is
replaced by at most half as many site moves of that copy, with the same matrix. -/
theorem copy_pairs {C C' : Config m s} {π : Equiv.Perm (Vtx m s)} {d c : Bool} {u : List (Vtx m s)}
    (hπ : ∀ o, π (.inr o) = .inr o)
    (hcopy : ∀ c a γ, ∃ b ν, π (.inl ((c, a), γ)) = .inl ((xor c d, b), ν))
    (hlet : ∀ k ∈ u, ∃ a γ, k = .inl ((c, a), γ))
    (hrows : ∀ a γ j, gmutateSeq u (Bmat M C) (.inl ((c, a), γ)) j =
      Bmat M C' (π (.inl ((c, a), γ))) (π j)) :
    ∃ L : List (Bool × Site m s), (∀ p ∈ L, p.1 = c) ∧ 2 * L.length ≤ u.length ∧
      gmutateSeq u (Bmat M C) = L.foldl (fun B a => smove a B) (Bmat M C) := by
  set s0 : St (Vtx m s) := ⟨Bmat M C, vC c⟩ with hs0
  have hg : Good (actC c) s0 := good_copy M c _
  have hnn : ∀ j, 0 ≤ s0.v j := fun j => by
    show 0 ≤ vC c j; unfold vC; split_ifs <;> norm_num
  have hpos : ∀ i, actC c i → 0 < s0.v i := fun i hi => by
    show 0 < vC c i; unfold vC; rw [if_pos (show cpy i = some c from hi)]; norm_num
  have hsinc : ∀ k, actC c k → SInc s0 k := by
    intro k hk
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hk
    unfold SInc
    have := budget_act_ge M (enc (liftC C)) (vC c) hnn c γ a (fun ν => by simp [vC, cpy])
    have e : s0.v (.inl ((c, a), γ)) = 1 := by simp [hs0, vC, cpy]
    rw [e]
    exact lt_of_lt_of_le (by norm_num) this
  have hletA : ∀ k ∈ u, actC c k := fun k hk => by
    obtain ⟨a, γ, rfl⟩ := hlet k hk; rfl
  obtain ⟨u', hstrict, hrun, hlen⟩ := normalize_strict_len hg hnn hpos hsinc u hletA
  set σE := s0.run u with hσE
  have hgE : Good (actC c) σE := hg.run hletA
  have hBE : σE.B = gmutateSeq u (Bmat M C) := St.run_B u s0
  set mt := mateOf π with hmt
  have hm : IsMate (actC c) mt := isMate_mateOf hπ hcopy c
  -- rows and columns of copy `c` at the end
  have hR : ∀ x, actC c x → ∀ j, σE.B x j = Bmat M C' (π x) (π j) := by
    intro x hx j
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hx
    rw [hBE, hrows]
  have hRo : ∀ x, actC c x → ∀ o, σE.B (.inr o) x = Bmat M C' (.inr o) (π x) := by
    intro x hx o
    have hsk : GIsSkew (Bmat M C') := Bst_skew M _ _ _
    rw [hgE.skew, hR x hx, hπ, hsk (.inr o) (π x), neg_neg]
  have hπmt : ∀ x, π (mt x) = swapM (π x) := fun x => by simp [hmt, mateOf]
  -- the end invariant
  have hI : PairInv (actC c) mt σE := by
    constructor
    · intro i k hi hk
      rw [hR _ (hm.act_m i hi), hR i hi, hπmt]
      obtain ⟨a, γ, rfl⟩ := actC_iff.1 hi
      obtain ⟨a', γ', rfl⟩ := actC_iff.1 hk
      obtain ⟨b, ν, hb⟩ := hcopy c a γ
      obtain ⟨b', ν', hb'⟩ := hcopy c a' γ'
      rw [hb, hb']
      simp only [swapM]
      show Bst M _ 0 ∅ _ _ = -Bst M _ 0 ∅ _ _
      rw [Bst_aa, Bst_aa, sg_not]; ring
    · intro x hx
      obtain ⟨a, γ, rfl⟩ := actC_iff.1 hx
      obtain ⟨b, ν, hb⟩ := hcopy c a γ
      have hker : (σE.B *ᵥ σE.v) (mkV b) = 0 := by
        rw [run_mulVec hg hletA]; exact charge_mk M c _ b
      simp only [mulVec, dotProduct] at hker
      have hxm : (Sum.inl ((c, a), γ) : Vtx m s) ≠ mt (.inl ((c, a), γ)) :=
        (hm.ne _ hx).symm
      rw [Fintype.sum_eq_add _ _ hxm] at hker
      · have e1 : σE.B (mkV b) (.inl ((c, a), γ)) = sg ν * (sg (xor c d) * gsc (.inr b)) := by
          rw [mkV, hRo _ hx, hb]
          show Bst M _ 0 ∅ (mkV b) _ = _
          rw [Bst_mk, if_pos rfl, mul_one]
        have e2 : σE.B (mkV b) (mt (.inl ((c, a), γ))) = -(sg ν * (sg (xor c d) * gsc (.inr b))) := by
          rw [mkV, hRo _ (hm.act_m _ hx), hπmt, hb]
          show Bst M _ 0 ∅ (mkV b) (swapM _) = _
          simp only [swapM]
          rw [Bst_mk, if_pos rfl, mul_one, sg_not, neg_mul]
        rw [e1, e2] at hker
        have hne : sg ν * (sg (xor c d) * gsc (.inr b)) ≠ 0 := by
          have := gsc_pos (m := m) (s := s) (.inr b)
          rcases ν <;> rcases (xor c d) <;> simp <;> omega
        have : sg ν * (sg (xor c d) * gsc (.inr b)) *
            (σE.v (.inl ((c, a), γ)) - σE.v (mt (.inl ((c, a), γ)))) = 0 := by linarith
        rcases mul_eq_zero.1 this with h0 | h0
        · exact absurd h0 hne
        · linarith
      · intro j ⟨hj1, hj2⟩
        by_cases hjc : actC c j
        · obtain ⟨a', γ', rfl⟩ := actC_iff.1 hjc
          obtain ⟨b', ν', hb'⟩ := hcopy c a' γ'
          rw [mkV, hRo _ hjc, hb']
          show Bst M _ 0 ∅ (mkV b) _ * _ = 0
          rw [Bst_mk]
          by_cases hbb : b' = b
          · exfalso
            subst hbb
            rcases Bool.eq_false_or_eq_true (xor ν ν') with hνν | hνν
            · -- ν' = !ν: j is the mate
              apply hj2
              have : ν' = !ν := by revert hνν; cases ν <;> cases ν' <;> decide
              rw [hmt, mateOf, hb]
              apply π.injective
              rw [Equiv.apply_symm_apply, hb', this]; rfl
            · have : ν' = ν := by revert hνν; cases ν <;> cases ν' <;> decide
              apply hj1
              apply π.injective
              rw [hb', hb, this]
          · rw [if_neg hbb]; ring
        · rw [hgE.frz j hjc, mul_zero]
  -- backward pairing
  have hinc : ∀ k, actC c k → Inc s0 k := fun k hk => le_of_lt (hsinc k hk)
  have hI' : PairInv (actC c) mt (s0.run u') := by rw [hrun]; exact hI
  obtain ⟨w, hw, hrunw, hlenw⟩ := pairing hg hnn hinc hm u' hstrict hI'
  -- the markers at the end and back at the start
  have hQ : MarkQ (actC c) mt mkV (s0.run w) := by
    rw [hrunw, hrun]
    intro b x hx
    rw [mkV, hRo _ (hm.act_m _ hx), hRo _ hx, hπmt]
    obtain ⟨a, γ, rfl⟩ := actC_iff.1 hx
    obtain ⟨b', ν, hb⟩ := hcopy c a γ
    rw [hb]
    show Bst M _ 0 ∅ (mkV b) (swapM _) = -Bst M _ 0 ∅ (mkV b) _
    simp only [swapM]
    rw [Bst_mk, Bst_mk, sg_not]; ring
  have hmk : ∀ b : Site m s, ¬ actC c (mkV b : Vtx m s) := fun b => not_actC_inr c _
  have hI0 := pair_back hm hmk hw s0 hg (by rw [hrunw]; exact hI') hQ
  -- the mates are the physical mates
  have hphys : ∀ a γ, mt (.inl ((c, a), γ)) = .inl ((c, a), !γ) := by
    intro a γ
    have hq := hI0.2 a (.inl ((c, a), γ)) (actC_inl c a γ)
    obtain ⟨a', γ', ha'⟩ := actC_iff.1 (hm.act_m _ (actC_inl c a γ))
    rw [ha'] at hq ⊢
    have hq' : Bst M (enc (liftC C)) 0 ∅ (mkV a) (.inl ((c, a'), γ')) =
        -Bst M (enc (liftC C)) 0 ∅ (mkV a) (.inl ((c, a), γ)) := by
      rw [hs0] at hq; exact hq
    clear hq
    have hq := hq'
    rw [Bst_mk, Bst_mk, if_pos rfl] at hq
    have hg0 := gsc_pos (m := m) (s := s) (.inr a)
    by_cases haa : a' = a
    · subst haa
      rw [if_pos rfl] at hq
      have : γ' = !γ := by
        revert hq; cases γ <;> cases γ' <;> rcases c with _ | _ <;> simp <;> omega
      rw [this]
    · rw [if_neg haa] at hq
      exfalso
      revert hq; rcases γ with _ | _ <;> rcases c with _ | _ <;> simp <;> omega
  -- the pair word is a list of site moves
  obtain ⟨L, hL1, hL2, hL3⟩ := pairword_sites M C c mt hphys hw
  refine ⟨L, hL1, by omega, ?_⟩
  have e1 : gmutateSeq u (Bmat M C) = (s0.run u).B := (St.run_B u s0).symm
  have e2 : gmutateSeq w (Bmat M C) = (s0.run w).B := (St.run_B w s0).symm
  rw [← hL3, e1, e2, hrunw, hrun]

end CounterSim
