import QuiverMutation.TLPRank4.DecideLine

/-!
# TLP is decidable on at most four vertices (TLP3, milestone M3)

[P10-PROOF, "Full recognition on at most four vertices": "`tlp_rank4(B, order)` is a … recognition
algorithm"]. `tlpRank4Test B o : Bool` is a computable test, and `tlpRank4Test_iff`: for skew-symmetric
mutation-acyclic `B` with `n ≤ 4`, `tlpRank4Test B o = true ↔ TLP B o`; `decidable_tlp_rank4`.

The test checks the prescribed windings (`InLambda`, cycles of length at most `n`) and, for every
pair, finitely many positions of the line of the two other vertices (`FinCond`): only the start if
they are not joined, five consecutive positions if they are joined by a single arrow, and the
positions `|t| ≤ N` otherwise, where `N` bounds the transient of the recurrence (`stab_bound`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

instance (B : Mat n) (g : Fin n → Fin n → ℤ) (i j : Fin n) (δ : ℤ) : Decidable (PTest B g i j δ) := by
  unfold PTest
  haveI : ∀ v : Fin n, Decidable (v ≠ i → v ≠ j →
      (0 < B i v → 0 < B v j → 0 ≤ g i v + g v j - δ ∧ g i v + g v j - δ ≤ 1) ∧
      (0 < B j v → 0 < B v i → 0 ≤ g j v + g v i + δ ∧ g j v + g v i + δ ≤ 1) ∧
      (B i v ≠ 0 → B j v ≠ 0 →
        -1 ≤ δ - (cost B g i v - cost B g j v) ∧ δ - (cost B g i v - cost B g j v) ≤ 1)) :=
    fun v => by
      haveI : Decidable (0 < B i v → 0 < B v j → 0 ≤ g i v + g v j - δ ∧
        g i v + g v j - δ ≤ 1) := inferInstance
      haveI : Decidable (0 < B j v → 0 < B v i → 0 ≤ g j v + g v i + δ ∧
        g j v + g v i + δ ≤ 1) := inferInstance
      haveI : Decidable (B i v ≠ 0 → B j v ≠ 0 → -1 ≤ δ - (cost B g i v - cost B g j v) ∧
        δ - (cost B g i v - cost B g j v) ≤ 1) := inferInstance
      infer_instance
  infer_instance

/-! ### The windings -/

lemma isChordlessCycle_iff {B : Mat n} {ℓ : ℕ} (w : Fin ℓ → Fin n) :
    IsChordlessCycle B w ↔ 3 ≤ ℓ ∧ Function.Injective w ∧
      (∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0) ∧
      (∀ i j, i ≠ j → j ≠ finRotate ℓ i → i ≠ finRotate ℓ j → B (w i) (w j) = 0) :=
  ⟨fun h => ⟨h.three, h.inj, h.adj, h.chordless⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

instance (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Decidable (IsChordlessCycle B w) :=
  decidable_of_iff' _ (isChordlessCycle_iff w)

/-- Chordless cycles have at most `n` vertices. -/
lemma inLambda_iff_bounded (B : Mat n) (o : Equiv.Perm (Fin n)) :
    InLambda B o ↔ ∀ ℓ : Fin (n + 1), ∀ w : Fin ℓ → Fin n, IsChordlessCycle B w →
      wind B o w = if IsFwd B w then 1 else if IsBwd B w then -1 else 0 := by
  constructor
  · intro h ℓ w hw; exact h ℓ w hw
  · intro h ℓ w hw
    have hl : ℓ < n + 1 := by
      have := Fintype.card_le_of_injective w hw.inj
      simp only [Fintype.card_fin] at this; omega
    exact h ⟨ℓ, hl⟩ w hw

instance (B : Mat n) (o : Equiv.Perm (Fin n)) : Decidable (InLambda B o) :=
  decidable_of_iff' _ (inLambda_iff_bounded B o)

/-! ### A bound for the transient (`r ≥ 2`) -/

lemma RecSeq.stab_bound {r : ℤ} {f : ℤ → ℤ} (h : RecSeq r f) (hr : 2 ≤ r) :
    StabF f (max (f 0) 0 + 4) := by
  suffices hs : ∃ T : ℤ, T ≤ max (f 0) 0 + 4 ∧ StabF f T by
    obtain ⟨T, hT, hs⟩ := hs
    exact h.stab_ge hr hs _ hT
  by_cases hz : f (-1) = 0 ∧ f 0 = 0
  · exact ⟨0, by omega, Or.inl (by simpa using hz)⟩
  have nz : ∀ t, ¬ (f (t - 1) = 0 ∧ f t = 0) := fun t ht => by
    have := h.eq_zero ht.1 ht.2; exact hz ⟨this _, this _⟩
  have rp := rpos_facts (show 1 ≤ r by omega)
  have at' : ∀ t, f (t + 1) = r * pos (f t) - f (t - 1) := h
  -- after a nonpositive value, stable within four steps
  have key : ∀ t : ℤ, f t ≤ 0 → ∃ k : ℤ, 0 ≤ k ∧ k ≤ 4 ∧ StabF f (t + k) := by
    intro t ht0
    have e1 := at' t; have e2 := at' (t + 1); have e3 := at' (t + 1 + 1)
    have e4 := at' (t + 1 + 1 + 1)
    rw [add_sub_cancel_right] at e2 e3 e4
    have p0 := (rp (f t)).1 ht0
    by_cases c : 0 < f (t - 1)
    · have q1 : f (t + 1) < 0 := by omega
      have p1 := (rp (f (t + 1))).1 q1.le
      by_cases c' : f t < 0
      · have q2 : 0 < f (t + 1 + 1) := by omega
        have p2 := (rp (f (t + 1 + 1))).2.1 q2
        refine ⟨3, by norm_num, by norm_num, Or.inr ?_⟩
        rw [show t + 3 - 1 = t + 1 + 1 by ring, show t + 3 = t + 1 + 1 + 1 by ring]
        constructor <;> omega
      · have q2 : f (t + 1 + 1) = 0 := by omega
        have p2 := (rp (f (t + 1 + 1))).1 q2.le
        have q3 : 0 < f (t + 1 + 1 + 1) := by omega
        have p3 := (rp (f (t + 1 + 1 + 1))).2.1 q3
        refine ⟨4, by norm_num, le_rfl, Or.inr ?_⟩
        rw [show t + 4 - 1 = t + 1 + 1 + 1 by ring, show t + 4 = t + 1 + 1 + 1 + 1 by ring]
        constructor <;> omega
    · by_cases c' : f (t - 1) < 0
      · have q1 : 0 < f (t + 1) := by omega
        have p1 := (rp (f (t + 1))).2.1 q1
        refine ⟨2, by norm_num, by norm_num, Or.inr ?_⟩
        rw [show t + 2 - 1 = t + 1 by ring, show t + 2 = t + 1 + 1 by ring]
        constructor <;> omega
      · have z1 : f (t - 1) = 0 := by omega
        have q0 : f t < 0 := by
          rcases lt_or_eq_of_le ht0 with c'' | c''
          · exact c''
          · exact absurd ⟨z1, c''⟩ (nz t)
        have q1 : f (t + 1) = 0 := by omega
        have p1 := (rp (f (t + 1))).1 q1.le
        have q2 : 0 < f (t + 1 + 1) := by omega
        have p2 := (rp (f (t + 1 + 1))).2.1 q2
        refine ⟨3, by norm_num, by norm_num, Or.inr ?_⟩
        rw [show t + 3 - 1 = t + 1 + 1 by ring, show t + 3 = t + 1 + 1 + 1 by ring]
        constructor <;> omega
  by_cases h0 : f 0 ≤ 0
  · obtain ⟨k, hk0, hk4, hk⟩ := key 0 h0
    exact ⟨0 + k, by omega, hk⟩
  push Not at h0
  by_contra hno
  push Not at hno
  -- otherwise the sequence decreases from `f 0` and stays positive
  have dec : ∀ m : ℕ, (m : ℤ) ≤ f 0 → 0 < f m ∧ f m ≤ f 0 - m := by
    intro m
    induction m with
    | zero => intro _; simp; exact h0
    | succ m ih =>
      intro hm
      push_cast at hm ⊢
      obtain ⟨a1, a2⟩ := ih (by omega)
      have ns : ¬ StabF f (m + 1) := fun hs => hno (m + 1) (by omega) hs
      unfold StabF at ns
      rw [add_sub_cancel_right] at ns
      have lt : f (m + 1) < f m := by
        by_contra hh; exact ns (Or.inr ⟨a1, by omega⟩)
      have ps : 0 < f (m + 1) := by
        by_contra hh
        obtain ⟨k, hk0, hk4, hk⟩ := key (m + 1) (by omega)
        exact hno _ (by omega) hk
      exact ⟨ps, by omega⟩
  have := dec (f 0).toNat (by omega)
  omega

/-! ### The positions of the line are words -/

/-- The forward word `a, b, a, …`. -/
def fwdW (a b : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => fwdW a b k ++ [altc a b k]

/-- The backward word `b, a, b, …`. -/
def bwdW (a b : Fin n) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 => bwdW a b k ++ [altc a b (-((k : ℤ) + 1))]

/-- The gauge of the backward ray. -/
def bwdQ (a b : Fin n) : ℕ → Fin n → ℤ
  | 0 => 0
  | k + 1 => bwdQ a b k + ind (altc a b (-((k : ℤ) + 1))) 1

lemma fwdL_eq (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) :
    ∀ k, fwdL B g a b k = (mutateSeq (fwdW a b k) B, ftrans B g (fwdW a b k))
  | 0 => rfl
  | k + 1 => by
    simp only [fwdL, fwdW, fwdL_eq B g a b k, mutateSeq_append, ftrans_append, mutateSeq_cons,
      mutateSeq_nil, ftrans_cons, ftrans_nil]

lemma bwdL_eq (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) :
    ∀ k, bwdL B g a b k = (mutateSeq (bwdW a b k) B, cob (ftrans B g (bwdW a b k)) (bwdQ a b k))
  | 0 => by simp [bwdL, bwdW, bwdQ, cob_zero]
  | k + 1 => by
    simp only [bwdL, bwdW, bwdQ, bwdL_eq B g a b k, mutateSeq_append, ftrans_append,
      mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil, fstep_cob, cob_cob]

lemma fwdW_mem (a b : Fin n) : ∀ k, ∀ l ∈ fwdW a b k, l = a ∨ l = b
  | 0 => by simp [fwdW]
  | k + 1 => fun l hl => by
    simp only [fwdW, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact fwdW_mem a b k l hl
    · exact altc_mem a b k

lemma bwdW_mem (a b : Fin n) : ∀ k, ∀ l ∈ bwdW a b k, l = a ∨ l = b
  | 0 => by simp [bwdW]
  | k + 1 => fun l hl => by
    simp only [bwdW, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact bwdW_mem a b k l hl
    · exact altc_mem a b _

lemma bwdQ_off {a b x : Fin n} (hxa : x ≠ a) (hxb : x ≠ b) : ∀ k, bwdQ a b k x = 0
  | 0 => rfl
  | k + 1 => by
    simp only [bwdQ, Pi.add_apply, bwdQ_off hxa hxb k, zero_add]
    rcases altc_mem a b (-((k : ℤ) + 1)) with h | h <;> rw [h]
    · exact ind_ne hxa 1
    · exact ind_ne hxb 1

/-- **Every position of the line is reached by a word on `{a, b}`.** -/
theorem line_of_allowed {B : Mat n} {g : Fin n → Fin n → ℤ} {x y a b : Fin n} (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) {δ : ℤ} (hA : Allowed B g x y δ) (t : ℤ) :
    PTest (lineP B g a b t).1 (lineP B g a b t).2 x y δ := by
  have av : ∀ w : List (Fin n), (∀ l ∈ w, l = a ∨ l = b) → Avoid x y w := fun w hw l hl => by
    rcases hw l hl with rfl | rfl <;> exact ⟨Ne.symm ‹_›, Ne.symm ‹_›⟩
  rcases le_or_gt 0 t with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [lineP_nat, fwdL_eq]
    exact hA _ (av _ (fwdW_mem a b k))
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -t by omega)
    rw [show t = -(k : ℤ) by omega, lineP_neg, bwdL_eq]
    simp only
    rw [PTest_cob, bwdQ_off hxa hxb, bwdQ_off hya hyb, sub_zero, add_zero]
    exact hA _ (av _ (bwdW_mem a b k))

/-! ### The finite check for one pair -/

/-- The window size for central weight `≥ 2`. -/
def winN (B : Mat n) (x y a : Fin n) : ℕ := (B x a).toNat + (B y a).toNat + 4

/-- **The finite check for a pair with complement `{a, b}`** (`0 ≤ B a b`). -/
def LineOK (B : Mat n) (g : Fin n → Fin n → ℤ) (x y a b : Fin n) : Prop :=
  if B a b = 0 then PTest B g x y 0
  else if B a b = 1 then ∀ k : ℕ, k < 5 →
    PTest (lineP B (cob g (ind b (-g a b))) a b k).1 (lineP B (cob g (ind b (-g a b))) a b k).2 x y 0
  else ∀ k : ℕ, k < 2 * winN B x y a + 1 →
    PTest (lineP B (cob g (ind b (-g a b))) a b ((k : ℤ) - winN B x y a)).1
      (lineP B (cob g (ind b (-g a b))) a b ((k : ℤ) - winN B x y a)).2 x y 0

instance (B : Mat n) (g : Fin n → Fin n → ℤ) (x y a b : Fin n) : Decidable (LineOK B g x y a b) := by
  unfold LineOK; infer_instance

lemma allowed_iff_all_line {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {x y a b : Fin n} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hall : ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b)
    (δ : ℤ) : Allowed B g x y δ ↔ ∀ t, PTest (lineP B g a b t).1 (lineP B g a b t).2 x y δ :=
  ⟨fun h => line_of_allowed hxa hxb hya hyb h,
    allowed_of_line hB hMA hg hab hxa hxb hya hyb hall⟩

/-- **The finite check is exact** (four vertices). -/
theorem allowed_iff_lineOK {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {x y a b : Fin n} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hall : ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b)
    (hr : 0 ≤ B a b) : Allowed B g x y 0 ↔ LineOK B g x y a b := by
  have ha0 : altc a b 0 = a := by simp [altc]
  have hb1 : altc a b 1 = b := by simp [altc]
  have hxc : ∀ t, x ≠ altc a b t := fun t => by
    rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
  have hyc : ∀ t, y ≠ altc a b t := fun t => by
    rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
  have hallL : ∀ t v, v ≠ x → v ≠ y → v = altc a b t ∨ v = altc a b (t + 1) := by
    intro t v h1 h2
    rcases hall v with e | e | e | e
    · exact absurd e h1
    · exact absurd e h2
    · exact altc_cover hab t (Or.inl e)
    · exact altc_cover hab t (Or.inr e)
  have cen : ∀ {G : Fin n → Fin n → ℤ}, IsRef B G →
      ∀ t, (lineP B G a b t).1 (altc a b t) (altc a b (t + 1)) = B a b := by
    intro G hG t
    have := (isLine_lineP hB hMA hG hab).central_const t
    simp only at this; rw [this]; simp [lineP, fwdL, ha0, hb1]
  unfold LineOK
  by_cases h0 : B a b = 0
  · -- nonadjacent centres
    rw [if_pos h0]
    have L := isLine_lineP hB hMA hg hab
    rw [allowed_iff_all_line hB hMA hg hab hxa hxb hya hyb hall,
      L.window_zero (fun t => by rw [cen hg t, h0]) hxc hyc hallL]
    simp [lineP, fwdL]
  rw [if_neg h0]
  -- normalize the central degree
  set g' := cob g (ind b (-g a b)) with hg'def
  have hg' : IsRef B g' := hg.cob _
  have hA : ∀ δ, Allowed B g' x y δ ↔ Allowed B g x y δ := fun δ => by
    rw [hg'def, Allowed_cob, ind_ne hxb, ind_ne hyb, sub_self, add_zero]
  have L := isLine_lineP hB hMA hg' hab
  have hr' : 0 < B a b := lt_of_le_of_ne hr (Ne.symm h0)
  have hR := cen hg'
  have h00 : (lineP B g' a b 0).2 (altc a b 0) (altc a b (0 + 1)) = 0 := by
    rw [show lineP B g' a b 0 = (B, g') by simp [lineP, fwdL], ha0, zero_add, hb1]
    show g a b + ind b (-g a b) b - ind b (-g a b) a = 0
    rw [ind_self, ind_ne hab]; ring
  have hG0 := L.central_deg hR hxc hr' h00
  rw [← hA, allowed_iff_all_line hB hMA hg' hab hxa hxb hya hyb hall]
  by_cases h1 : B a b = 1
  · rw [if_pos h1, L.window_one hR hr' hG0 hxc hyc h1 hallL 0]
    constructor
    · intro h k hk; exact h k (by simp; omega)
    · intro h t ht
      simp only [Finset.mem_Icc] at ht
      obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le ht.1
      exact h k (by omega)
  · rw [if_neg h1]
    -- central weight at least two: a stable window
    have hr2 : 2 ≤ B a b := by omega
    have pos : ∀ u, (∀ t, u ≠ altc a b t) → max (B u a) 0 + 4 ≤ (winN B x y a : ℤ) →
        (∀ t, (winN B x y a : ℤ) ≤ t →
          PosAt (xs (fun t => (lineP B g' a b t).1) (altc a b) u) t) ∧
        (∀ t, t ≤ -(winN B x y a : ℤ) →
          PosAt (xs (fun t => (lineP B g' a b t).1) (altc a b) u) t) := by
      intro u hu hbd
      have rs := L.recSeq hR hu hr'.le
      have x0 : xs (fun t => (lineP B g' a b t).1) (altc a b) u 0 = B u a := by
        simp [xs, lineP, fwdL, ha0]
      constructor
      · intro t ht
        have sb := rs.stab_bound hr2
        rw [x0] at sb
        exact rs.posAt_of_stab hr2 (rs.stab_ge hr2 sb t (by omega))
      · intro t ht
        have rf := rs.reflect
        have sb := rf.stab_bound hr2
        simp only [neg_zero] at sb
        rw [x0] at sb
        have hp := rf.posAt_of_stab hr2 (rf.stab_ge hr2 sb (-t) (by omega))
        rcases hp with hz | ⟨p1, p2, p3⟩
        · exact Or.inl (fun s => by simpa using hz (-s))
        · right
          simp only [neg_neg] at p2
          refine ⟨by rw [show t - 1 = -(-t + 1) by ring]; exact p3, p2, ?_⟩
          rw [show t + 1 = -(-t - 1) by ring]; exact p1
    have px := pos x hxc (by unfold winN; push_cast; omega)
    have py := pos y hyc (by unfold winN; push_cast; omega)
    rw [L.window_pos hR hr' hG0 hxc hyc hallL (lo := -(winN B x y a : ℤ)) (hi := winN B x y a)
      (by omega) (by omega) (fun t ht => ⟨px.1 t ht, py.1 t ht⟩)
      (fun t ht => ⟨px.2 t ht, py.2 t ht⟩) 0]
    constructor
    · intro h k hk; exact h _ (by simp only [Finset.mem_Icc]; omega)
    · intro h t ht
      simp only [Finset.mem_Icc] at ht
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t + winN B x y a by omega)
      have := h k (by omega)
      rwa [show (k : ℤ) - winN B x y a = t by omega] at this

/-- Three vertices: the two positions `B`, `μ_a B`. -/
theorem allowed_three_iff {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {x y a : Fin n} (hxa : x ≠ a) (hya : y ≠ a)
    (hall : ∀ v, v = x ∨ v = y ∨ v = a) (δ : ℤ) :
    Allowed B g x y δ ↔ PTest B g x y δ ∧ PTest (mutate a B) (fstep B a g) x y δ := by
  obtain ⟨hB1, -, hg1⟩ := step_ok hB hMA hg a
  refine ⟨fun h => ⟨h.ptest, by simpa using h [a] (fun c hc => by
    rw [List.mem_singleton] at hc; subst hc; exact ⟨hxa.symm, hya.symm⟩)⟩, fun ⟨h0, h1⟩ w hw => ?_⟩
  have pos2 : ∀ w : List (Fin n), (∀ l ∈ w, l = a) → ∃ q : Fin n → ℤ, q x = 0 ∧ q y = 0 ∧
      ((mutateSeq w B = B ∧ EqOnArr B (ftrans B g w) (cob g q)) ∨
        (mutateSeq w B = mutate a B ∧ EqOnArr (mutate a B) (ftrans B g w) (cob (fstep B a g) q))) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro _; exact ⟨0, rfl, rfl, Or.inl ⟨rfl, by rw [cob_zero]; exact EqOnArr.refl _ _⟩⟩
    | append_singleton w l ih =>
      intro hw
      obtain ⟨q, hqx, hqy, h⟩ := ih (fun l' h => hw l' (List.mem_append_left _ h))
      have hl : l = a := hw l (by simp)
      subst hl
      rw [mutateSeq_append, ftrans_append]
      simp only [mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil]
      rcases h with ⟨e, h⟩ | ⟨e, h⟩
      · rw [e]
        have e1 := h.fstep hB l
        rw [fstep_cob] at e1
        exact ⟨q, hqx, hqy, Or.inr ⟨rfl, e1⟩⟩
      · rw [e, mutate_mutate]
        have e1 := h.fstep hB1 l
        rw [fstep_cob, mutate_mutate] at e1
        refine ⟨ind l (-1) + q, by simp only [Pi.add_apply, hqx, ind_ne hxa]; ring,
          by simp only [Pi.add_apply, hqy, ind_ne hya]; ring, Or.inl ⟨rfl, ?_⟩⟩
        rw [← cob_cob]
        exact e1.trans ((fstep_fstep hB hg l).cob q)
  obtain ⟨q, hqx, hqy, h⟩ := pos2 w (fun l hl => by
    rcases hall l with e | e | e
    · exact absurd e (hw l hl).1
    · exact absurd e (hw l hl).2
    · exact e)
  rcases h with ⟨e, h⟩ | ⟨e, h⟩
  · rw [e, h.ptest_iff hB, PTest_cob, hqx, hqy, sub_self, add_zero]; exact h0
  · rw [e, h.ptest_iff hB1, PTest_cob, hqx, hqy, sub_self, add_zero]; exact h1

/-- Two vertices: only the starting position. -/
theorem allowed_two_iff {B : Mat n} {g : Fin n → Fin n → ℤ} {x y : Fin n}
    (hall : ∀ v, v = x ∨ v = y) (δ : ℤ) : Allowed B g x y δ ↔ PTest B g x y δ := by
  refine ⟨fun h => h.ptest, fun h w hw => ?_⟩
  rcases w with _ | ⟨l, w⟩
  · exact h
  · exfalso; have := hw l (by simp); rcases hall l with e | e <;> tauto

/-- **The finite condition for a pair.** -/
def FinCond (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) : Prop :=
  (∀ a b : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → 0 ≤ B a b → LineOK B g x y a b) ∧
  (∀ a : Fin n, a ≠ x → a ≠ y → (∀ v, v = x ∨ v = y ∨ v = a) →
    PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0) ∧
  ((∀ v, v = x ∨ v = y) → PTest B g x y 0)

instance (B : Mat n) (g : Fin n → Fin n → ℤ) (x y : Fin n) : Decidable (FinCond B g x y) := by
  unfold FinCond
  haveI : ∀ a b : Fin n, Decidable (a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y → 0 ≤ B a b →
      LineOK B g x y a b) := fun a b => inferInstance
  haveI : ∀ a : Fin n, Decidable (a ≠ x → a ≠ y → (∀ v, v = x ∨ v = y ∨ v = a) →
      PTest B g x y 0 ∧ PTest (mutate a B) (fstep B a g) x y 0) := fun a => by
    haveI : Decidable (∀ v : Fin n, v = x ∨ v = y ∨ v = a) := inferInstance
    infer_instance
  haveI : Decidable ((∀ v : Fin n, v = x ∨ v = y) → PTest B g x y 0) := inferInstance
  infer_instance

/-- **The finite condition is exact** (`n ≤ 4`). -/
theorem allowed_iff_finCond {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {x y : Fin n} (hxy : x ≠ y) :
    Allowed B g x y 0 ↔ FinCond B g x y := by
  obtain ⟨f, s, hfs⟩ := exists_cover hn hxy
  have hall4 : ∀ a b : Fin n, a ≠ b → a ≠ x → a ≠ y → b ≠ x → b ≠ y →
      ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b := by
    intro a b hab hax hay hbx hby v
    by_cases h1 : v = x; · tauto
    by_cases h2 : v = y; · tauto
    have e1 := hfs v h1 h2; have e2 := hfs a hax hay; have e3 := hfs b hbx hby
    rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      first | exact Or.inr (Or.inr (Or.inl e2.symm)) | exact Or.inr (Or.inr (Or.inr e3.symm)) |
        exact absurd (e2.trans e3.symm) hab
  constructor
  · intro hA
    refine ⟨fun a b hab hax hay hbx hby hr => (allowed_iff_lineOK hB hMA hg hab hax.symm hbx.symm
      hay.symm hby.symm (hall4 a b hab hax hay hbx hby) hr).1 hA,
      fun a hax hay hall => (allowed_three_iff hB hMA hg hax.symm hay.symm hall 0).1 hA,
      fun hall => (allowed_two_iff hall 0).1 hA⟩
  · rintro ⟨c4, c3, c2⟩
    by_cases h2 : ∃ a b : Fin n, a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y
    · obtain ⟨a, b, hab, hax, hay, hbx, hby⟩ := h2
      rcases le_or_gt 0 (B a b) with hr | hr
      · exact (allowed_iff_lineOK hB hMA hg hab hax.symm hbx.symm hay.symm hby.symm
          (hall4 a b hab hax hay hbx hby) hr).2 (c4 a b hab hax hay hbx hby hr)
      · have hr' : 0 ≤ B b a := by have := hB a b; omega
        exact (allowed_iff_lineOK hB hMA hg hab.symm hbx.symm hax.symm hby.symm hay.symm
          (fun v => by rcases hall4 a b hab hax hay hbx hby v with e | e | e | e <;> tauto) hr').2
          (c4 b a hab.symm hbx hby hax hay hr')
    · push Not at h2
      by_cases h1 : ∃ a : Fin n, a ≠ x ∧ a ≠ y
      · obtain ⟨a, hax, hay⟩ := h1
        have hall : ∀ v, v = x ∨ v = y ∨ v = a := fun v => by
          by_cases e1 : v = x; · tauto
          by_cases e2 : v = y; · tauto
          by_cases e3 : v = a; · tauto
          exact absurd (h2 v a e3 e1 e2 hax) hay
        exact (allowed_three_iff hB hMA hg hax.symm hay.symm hall 0).2 (c3 a hax hay hall)
      · push Not at h1
        have hall : ∀ v, v = x ∨ v = y := fun v => by
          by_cases e : v = x
          · exact Or.inl e
          · exact Or.inr (h1 v e)
        exact (allowed_two_iff hall 0).2 (c2 hall)

/-! ### The test -/

/-- **The recognition test** for at most four vertices: the prescribed windings, and the finite
frozen-pair checks in the order's own gauge. -/
def tlpRank4Test (B : Mat n) (o : Equiv.Perm (Fin n)) : Bool :=
  decide (InLambda B o ∧ ∀ i j : Fin n, i ≠ j → FinCond B (cutDeg o) i j)

/-- **The test decides TLP** (`n ≤ 4`, mutation-acyclic) [P10-PROOF, "Full recognition on at most
four vertices", Theorem; P10-RESULTS item 7]. -/
theorem tlpRank4Test_iff {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) : tlpRank4Test B o = true ↔ TLP B o := by
  rw [tlpRank4Test, decide_eq_true_iff, tlp_rank4_iff_fpok hB hMA hn]
  by_cases hΛ : InLambda B o
  · have hg := isRef_cutDeg (totallyProper_of_inLambda hB hMA hΛ)
    simp only [hΛ, true_and, FPOK]
    exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun hij =>
      (allowed_iff_finCond hB hMA hg hn hij).symm
  · simp [hΛ]

/-- **TLP is decidable on at most four vertices** (for mutation-acyclic `B`), by the computable
test `tlpRank4Test`. -/
def decidable_tlp_rank4 {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
    (o : Equiv.Perm (Fin n)) : Decidable (TLP B o) :=
  decidable_of_iff _ (tlpRank4Test_iff hB hMA hn o)

end QuiverMutation.TLP
