import QuiverMutation.TLPRank4.WidthZero

/-!
# The width lemma (TLP3, milestone M2)

[P10-PROOF, "Full recognition on at most four vertices", "Width lemma"]:
`C_ij + C_ji ≥ 1` for distinct vertices, i.e. some `m` and `m + 1` both lie in the frozen-pair
interval (`width`), for `n ≤ 4`, a mutation-acyclic `B` and a reference `g` of the totally proper
class. Consequences (`allowed_edge_iff`, `allowed_dir_iff`): for adjacent vertices the interval is
exactly the edge interval, for vertices joined by a directed two-path exactly the interval of that
path.

Construction: the words avoiding `x, y` are the words on the two other vertices `a, b`; they are the
positions of the line `lineB, lineG` (forward plus steps, backward minus steps) up to a potential
supported on `a, b` (`word_pos`), so the line results (`IsLine.width_pos`, `IsLine.width_zero`)
apply. Three and two vertices are handled directly.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### The alternating centres -/

/-- `a` at even times, `b` at odd times. -/
def altc (a b : Fin n) (t : ℤ) : Fin n := if Even t then a else b

lemma altc_add_two (a b : Fin n) (t : ℤ) : altc a b (t + 2) = altc a b t := by
  unfold altc
  have : Even (t + 2) ↔ Even t := by
    rw [Int.even_add]; simp
  simp only [this]

lemma altc_succ_ne {a b : Fin n} (hab : a ≠ b) (t : ℤ) : altc a b (t + 1) ≠ altc a b t := by
  unfold altc
  by_cases h : Even t
  · have : ¬ Even (t + 1) := by rw [Int.even_add_one]; exact not_not.2 h
    rw [if_neg this, if_pos h]; exact hab.symm
  · have : Even (t + 1) := by rw [Int.even_add_one]; exact h
    rw [if_pos this, if_neg h]; exact hab

lemma altc_mem (a b : Fin n) (t : ℤ) : altc a b t = a ∨ altc a b t = b := by
  unfold altc; split_ifs <;> simp

lemma altc_cover {a b : Fin n} (hab : a ≠ b) (t : ℤ) {v : Fin n} (hv : v = a ∨ v = b) :
    v = altc a b t ∨ v = altc a b (t + 1) := by
  have h1 := altc_mem a b t
  have h2 := altc_mem a b (t + 1)
  have h3 := altc_succ_ne hab t
  rcases hv with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    simp_all

/-! ### The line through `(B, g)` -/

/-- The forward ray: plus steps at `a, b, a, …`. -/
def fwdL (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) : ℕ → Mat n × (Fin n → Fin n → ℤ)
  | 0 => (B, g)
  | k + 1 => ((mutate (altc a b k) (fwdL B g a b k).1),
      fstep (fwdL B g a b k).1 (altc a b k) (fwdL B g a b k).2)

/-- The backward ray: steps at `b, a, b, …` in the minus gauge. -/
def bwdL (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) : ℕ → Mat n × (Fin n → Fin n → ℤ)
  | 0 => (B, g)
  | k + 1 => ((mutate (altc a b (-((k : ℤ) + 1))) (bwdL B g a b k).1),
      cob (fstep (bwdL B g a b k).1 (altc a b (-((k : ℤ) + 1))) (bwdL B g a b k).2)
        (ind (altc a b (-((k : ℤ) + 1))) 1))

/-- The line. -/
def lineP (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) (t : ℤ) :
    Mat n × (Fin n → Fin n → ℤ) :=
  if 0 ≤ t then fwdL B g a b t.toNat else bwdL B g a b (-t).toNat

lemma lineP_nat (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) (k : ℕ) :
    lineP B g a b k = fwdL B g a b k := by
  simp [lineP]

lemma lineP_neg (B : Mat n) (g : Fin n → Fin n → ℤ) (a b : Fin n) (k : ℕ) :
    lineP B g a b (-(k : ℤ)) = bwdL B g a b k := by
  rcases k with _ | k
  · simp [lineP, fwdL, bwdL]
  · unfold lineP
    rw [if_neg (by omega)]
    congr 1

/-- Mutation-acyclicity, skewness and references along one step. -/
lemma step_ok {M : Mat n} {G : Fin n → Fin n → ℤ} (hM : IsSkew M) (hMA : MutationAcyclic M)
    (hG : IsRef M G) (k : Fin n) :
    IsSkew (mutate k M) ∧ MutationAcyclic (mutate k M) ∧ IsRef (mutate k M) (fstep M k G) := by
  refine ⟨mutate_isSkew hM, ?_, isRef_ftrans hM hMA hG [k]⟩
  obtain ⟨ks, h⟩ := hMA
  exact ⟨k :: ks, by simpa using h⟩

lemma fwdL_ok {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) (a b : Fin n) : ∀ k, IsSkew (fwdL B g a b k).1 ∧
      MutationAcyclic (fwdL B g a b k).1 ∧ IsRef (fwdL B g a b k).1 (fwdL B g a b k).2
  | 0 => ⟨hB, hMA, hg⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := fwdL_ok hB hMA hg a b k
    exact step_ok h1 h2 h3 _

lemma bwdL_ok {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) (a b : Fin n) : ∀ k, IsSkew (bwdL B g a b k).1 ∧
      MutationAcyclic (bwdL B g a b k).1 ∧ IsRef (bwdL B g a b k).1 (bwdL B g a b k).2
  | 0 => ⟨hB, hMA, hg⟩
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := bwdL_ok hB hMA hg a b k
    obtain ⟨e1, e2, e3⟩ := step_ok h1 h2 h3 (altc a b (-((k : ℤ) + 1)))
    exact ⟨e1, e2, e3.cob _⟩

lemma lineP_ok {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) (a b : Fin n) (t : ℤ) :
    IsSkew (lineP B g a b t).1 ∧ IsRef (lineP B g a b t).1 (lineP B g a b t).2 := by
  rcases le_or_gt 0 t with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [lineP_nat]; exact ⟨(fwdL_ok hB hMA hg a b k).1, (fwdL_ok hB hMA hg a b k).2.2⟩
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -t by omega)
    rw [show t = -(k : ℤ) by omega, lineP_neg]
    exact ⟨(bwdL_ok hB hMA hg a b k).1, (bwdL_ok hB hMA hg a b k).2.2⟩

lemma cob_ind_cancel (G : Fin n → Fin n → ℤ) (c : Fin n) :
    cob (cob G (ind c (-1))) (ind c 1) = G := by
  rw [cob_cob]
  have : ind c (-1) + ind c 1 = (0 : Fin n → ℤ) := by
    funext v; simp only [ind, Pi.add_apply, Pi.zero_apply]; split_ifs <;> ring
  rw [this, cob_zero]

/-- **The line through `(B, g)`** is a line of alternating formal plus steps. -/
theorem isLine_lineP {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {a b : Fin n} (hab : a ≠ b) :
    IsLine (fun t => (lineP B g a b t).1) (fun t => (lineP B g a b t).2) (altc a b) := by
  have ok := lineP_ok hB hMA hg a b
  -- the step relation in both directions
  have hstep : ∀ t, (lineP B g a b (t + 1)).1 = mutate (altc a b t) (lineP B g a b t).1 ∧
      EqOnArr (lineP B g a b (t + 1)).1 (lineP B g a b (t + 1)).2
        (fstep (lineP B g a b t).1 (altc a b t) (lineP B g a b t).2) := by
    intro t
    rcases le_or_gt 0 t with h | h
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, lineP_nat, lineP_nat]
      exact ⟨rfl, EqOnArr.refl _ _⟩
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -t - 1 by omega)
      have ht : t = -((k : ℤ) + 1) := by omega
      have ht1 : t + 1 = -(k : ℤ) := by omega
      rw [ht1, lineP_neg, ht, show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
        lineP_neg]
      set c := altc a b (-((k : ℤ) + 1)) with hc
      have hc' : altc a b (-((k + 1 : ℕ) : ℤ)) = c := by rw [hc]; push_cast; ring_nf
      simp only [bwdL, hc'.symm ▸ hc, ← hc]
      have hbk := bwdL_ok hB hMA hg a b k
      refine ⟨(mutate_mutate _ _).symm, ?_⟩
      rw [fstep_cob]
      have := fstep_fstep hbk.1 hbk.2.2 c
      exact (EqOnArr.cob this (ind c 1)).trans (by rw [cob_ind_cancel]; exact EqOnArr.refl _ _)
        |>.symm
  exact {
    skew := fun t => (ok t).1
    ref := fun t => (ok t).2
    step := fun t => (hstep t).1
    gstep := fun t => (hstep t).2
    alt := altc_add_two a b
    ne := altc_succ_ne hab }

/-! ### Words as positions of the line -/

/-- **Every word on `{a, b}` is a position of the line**, up to a potential vanishing at `x, y`. -/
theorem word_pos {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) {a b : Fin n} (hab : a ≠ b) {x y : Fin n} (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) :
    ∀ w : List (Fin n), (∀ l ∈ w, l = a ∨ l = b) → ∃ t : ℤ, ∃ q : Fin n → ℤ, q x = 0 ∧ q y = 0 ∧
      mutateSeq w B = (lineP B g a b t).1 ∧
        EqOnArr (lineP B g a b t).1 (ftrans B g w) (cob (lineP B g a b t).2 q) := by
  have L := isLine_lineP hB hMA hg hab
  have stp : ∀ t, (lineP B g a b (t + 1)).1 = mutate (altc a b t) (lineP B g a b t).1 := L.step
  have gst : ∀ t, EqOnArr (lineP B g a b (t + 1)).1 (lineP B g a b (t + 1)).2
      (fstep (lineP B g a b t).1 (altc a b t) (lineP B g a b t).2) := L.gstep
  have ok := lineP_ok hB hMA hg a b
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨0, 0, rfl, rfl, by simp [lineP, fwdL], ?_⟩
    simp only [ftrans_nil, cob_zero]
    rw [show (lineP B g a b 0) = (B, g) by simp [lineP, fwdL]]
    exact EqOnArr.refl _ _
  | append_singleton w l ih =>
    intro hw
    obtain ⟨t, q, hqx, hqy, hB', hG'⟩ := ih (fun l' h => hw l' (List.mem_append_left _ h))
    have hl : l = a ∨ l = b := hw l (by simp)
    rw [mutateSeq_append, ftrans_append]
    simp only [mutateSeq_cons, mutateSeq_nil, ftrans_cons, ftrans_nil]
    rw [hB']
    have e1 := hG'.fstep (ok t).1 l
    rw [fstep_cob] at e1
    rcases altc_cover hab t hl with h | h
    · refine ⟨t + 1, q, hqx, hqy, by rw [stp, h], ?_⟩
      rw [stp, ← h]
      rw [h] at e1 ⊢
      exact e1.trans ((gst t).symm.cob q |> fun e => by rw [stp] at e; exact e)
    · -- the other centre: step back
      have hc : altc a b (t + 1) = altc a b (t - 1) := by
        have := altc_add_two a b (t - 1); rwa [show t - 1 + 2 = t + 1 by ring] at this
      rw [hc] at h
      have st := stp (t - 1)
      rw [sub_add_cancel] at st
      have gs := gst (t - 1)
      rw [sub_add_cancel] at gs
      have ok1 := ok (t - 1)
      have hxl : x ≠ l := by rcases hl with rfl | rfl <;> assumption
      have hyl : y ≠ l := by rcases hl with rfl | rfl <;> assumption
      refine ⟨t - 1, ind l (-1) + q, by simp only [Pi.add_apply, hqx, ind_ne hxl]; ring,
        by simp only [Pi.add_apply, hqy, ind_ne hyl]; ring, ?_, ?_⟩
      · rw [st, ← h, mutate_mutate]
      · have e2 := gs.fstep (ok t).1 l
        rw [← h] at e2
        rw [st, ← h, mutate_mutate] at e1 e2
        rw [st, ← h]
        have e3 := fstep_fstep ok1.1 ok1.2 l
        rw [← cob_cob]
        exact e1.trans ((e2.cob q).trans (e3.cob q))

/-! ### The width lemma -/

lemma allowed_of_line {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) {a b x y : Fin n} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hall : ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b)
    {δ : ℤ} (h : ∀ t, PTest (lineP B g a b t).1 (lineP B g a b t).2 x y δ) :
    Allowed B g x y δ := by
  intro w hw
  obtain ⟨t, q, hqx, hqy, hB', hG'⟩ := word_pos hB hMA hg hab hxa hxb hya hyb w (fun l hl => by
    rcases hall l with e | e | e | e
    · exact absurd e (hw l hl).1
    · exact absurd e (hw l hl).2
    · exact Or.inl e
    · exact Or.inr e)
  rw [hB', (hG'.ptest_iff (lineP_ok hB hMA hg a b t).1), PTest_cob, hqx, hqy]
  simpa using h t

/-- **Width lemma, four vertices** [P10-PROOF, "Width lemma"]. -/
theorem width_four {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hall : ∀ v, v = x ∨ v = y ∨ v = a ∨ v = b) :
    ∃ m, Allowed B g x y m ∧ Allowed B g x y (m + 1) := by
  have core : ∀ a b : Fin n, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      (∀ v, v = x ∨ v = y ∨ v = a ∨ v = b) → 0 ≤ B a b →
      ∃ m, Allowed B g x y m ∧ Allowed B g x y (m + 1) := by
    intro a b hab hxa hxb hya hyb hall hr
    set g' := cob g (ind b (-g a b)) with hg'def
    have hg' : IsRef B g' := hg.cob _
    have hA : ∀ δ, Allowed B g' x y δ ↔ Allowed B g x y δ := fun δ => by
      rw [hg'def, Allowed_cob, ind_ne hxb, ind_ne hyb, sub_self, add_zero]
    have L := isLine_lineP hB hMA hg' hab
    have h00 : lineP B g' a b 0 = (B, g') := by simp [lineP, fwdL]
    have ha0 : altc a b 0 = a := by simp [altc]
    have hb1 : altc a b 1 = b := by simp [altc]
    have hR : ∀ t, (lineP B g' a b t).1 (altc a b t) (altc a b (t + 1)) = B a b := fun t => by
      have := L.central_const t
      simp only at this; rw [this, h00]; simp [ha0, hb1]
    have hx : ∀ t, x ≠ altc a b t := fun t => by rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
    have hy : ∀ t, y ≠ altc a b t := fun t => by rcases altc_mem a b t with h | h <;> rw [h] <;> assumption
    have hallL : ∀ t v, v ≠ x → v ≠ y → v = altc a b t ∨ v = altc a b (t + 1) := by
      intro t v h1 h2
      rcases hall v with e | e | e | e
      · exact absurd e h1
      · exact absurd e h2
      · exact altc_cover hab t (Or.inl e)
      · exact altc_cover hab t (Or.inr e)
    obtain ⟨m, hm⟩ : ∃ m, ∀ t, PTest (lineP B g' a b t).1 (lineP B g' a b t).2 x y m ∧
        PTest (lineP B g' a b t).1 (lineP B g' a b t).2 x y (m + 1) := by
      rcases lt_or_eq_of_le hr with hr | hr
      · have h0 : (lineP B g' a b 0).2 (altc a b 0) (altc a b (0 + 1)) = 0 := by
          rw [h00, ha0, zero_add, hb1]
          show g a b + ind b (-g a b) b - ind b (-g a b) a = 0
          rw [ind_self, ind_ne hab]; ring
        exact L.width_pos hR hr (L.central_deg hR hx hr h0) hx hy hallL
      · exact L.width_zero (fun t => by rw [hR t, ← hr]) hx hy hallL hxy
    refine ⟨m, (hA m).1 (allowed_of_line hB hMA hg' hab hxa hxb hya hyb hall (fun t => (hm t).1)),
      (hA (m + 1)).1 (allowed_of_line hB hMA hg' hab hxa hxb hya hyb hall (fun t => (hm t).2))⟩
  rcases le_or_gt 0 (B a b) with h | h
  · exact core a b hab hxa hxb hya hyb hall h
  · refine core b a hab.symm hxb hxa hyb hya (fun v => by rcases hall v with e | e | e | e <;> tauto) ?_
    have := hB a b; omega

/-- **Width lemma, three vertices**: the only other vertex `a` is mutated alone. -/
theorem width_three {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) {x y a : Fin n} (hxy : x ≠ y) (hxa : x ≠ a) (hya : y ≠ a)
    (hall : ∀ v, v = x ∨ v = y ∨ v = a) :
    ∃ m, Allowed B g x y m ∧ Allowed B g x y (m + 1) := by
  classical
  obtain ⟨hB1, -, hg1⟩ := step_ok hB hMA hg a
  -- the two positions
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
        have e3 := fstep_fstep hB hg l
        refine ⟨ind l (-1) + q, by simp only [Pi.add_apply, hqx, ind_ne hxa]; ring,
          by simp only [Pi.add_apply, hqy, ind_ne hya]; ring, Or.inl ⟨rfl, ?_⟩⟩
        rw [← cob_cob]
        exact e1.trans (e3.cob q)
  -- the two positions suffice
  suffices hs : ∃ m, ∀ δ, (δ = m ∨ δ = m + 1) →
      PTest B g x y δ ∧ PTest (mutate a B) (fstep B a g) x y δ by
    obtain ⟨m, hm⟩ := hs
    have key : ∀ δ, (δ = m ∨ δ = m + 1) → Allowed B g x y δ := by
      intro δ hδ w hw
      obtain ⟨q, hqx, hqy, h⟩ := pos2 w (fun l hl => by
        rcases hall l with e | e | e
        · exact absurd e (hw l hl).1
        · exact absurd e (hw l hl).2
        · exact e)
      rcases h with ⟨e, h⟩ | ⟨e, h⟩
      · rw [e, h.ptest_iff hB, PTest_cob, hqx, hqy, sub_self, add_zero]; exact (hm δ hδ).1
      · rw [e, h.ptest_iff hB1, PTest_cob, hqx, hqy, sub_self, add_zero]; exact (hm δ hδ).2
    exact ⟨m, key m (Or.inl rfl), key (m + 1) (Or.inr rfl)⟩
  have only : ∀ v, v ≠ x → v ≠ y → v = a := fun v h1 h2 => by
    rcases hall v with e | e | e
    · exact absurd e h1
    · exact absurd e h2
    · exact e
  have pt : ∀ M G δ, ETest M G x y δ → CTest M G x y a δ → PTest M G x y δ := fun M G δ k1 k2 =>
    ptest_iff.2 ⟨k1, fun v h1 h2 => by rw [only v h1 h2]; exact k2⟩
  have hself : ∀ δ, CTest (mutate a B) (fstep B a g) x y a δ ↔ CTest B g x y a δ :=
    fun δ => ctest_mut_self hB hxa hya
  have sx := hB x a; have sy := hB y a
  by_cases hD : DirV B x y a
  · obtain ⟨m, hm⟩ : ∃ m, ∀ δ, (δ = m ∨ δ = m + 1) → CTest B g x y a δ := by
      rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · refine ⟨cost B g x a - cost B g y a, fun δ hδ => ?_⟩
        rw [ctest_iff hB]
        exact ⟨fun _ _ => by omega, fun c d => by omega, fun _ _ => by omega⟩
      · refine ⟨cost B g x a - cost B g y a - 1, fun δ hδ => ?_⟩
        rw [ctest_iff hB]
        exact ⟨fun c d => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    have hD' : DirV (mutate a B) x y a := by
      unfold DirV at hD ⊢
      rw [mutate_apply_k_right, mutate_apply_k_right, mutate_apply_k_left, mutate_apply_k_left]
      rcases hD with ⟨p1, p2⟩ | ⟨p1, p2⟩
      · right; constructor <;> linarith
      · left; constructor <;> linarith
    refine ⟨m, fun δ hδ => ⟨pt _ _ _ (etest_of_ctest_dir hB hg hD (hm δ hδ)) (hm δ hδ),
      pt _ _ _ (etest_of_ctest_dir hB1 hg1 hD' ((hself δ).2 (hm δ hδ))) ((hself δ).2 (hm δ hδ))⟩⟩
  · have hnd := hD
    unfold DirV at hnd
    have hE : ∀ δ, mutate a B x y = B x y ∧
        (ETest (mutate a B) (fstep B a g) x y δ ↔ ETest B g x y δ) := fun δ =>
      etest_mut_nodir hB hxa hya (fun h => hnd (Or.inl h)) (fun h => hnd (Or.inr h))
    have sxy := hB x y
    by_cases hE0 : B x y = 0
    · have ev : ∀ M G δ, M x y = 0 → IsSkew M → ETest M G x y δ := fun M G δ h hM => by
        have := hM x y; exact ⟨fun c => by omega, fun c => by omega⟩
      have hE1 : mutate a B x y = 0 := by rw [(hE 0).1, hE0]
      by_cases hf : B x a ≠ 0 ∧ B y a ≠ 0
      · have hs : 0 < B x a ↔ 0 < B y a := by
          push Not at hnd
          constructor <;> intro h <;> by_contra h'
          · have := hnd.1 h; omega
          · have := hnd.2 h; omega
        refine ⟨cost B g x a - cost B g y a - 1, fun δ hδ => ?_⟩
        have hc : CTest B g x y a δ := by
          rw [ctest_iff hB]
          exact ⟨fun c d => by have := hs.1 c; omega, fun c d => by have := hs.2 c; omega,
            fun _ _ => by omega⟩
        exact ⟨pt _ _ _ (ev _ _ _ hE0 hB) hc, pt _ _ _ (ev _ _ _ hE1 hB1) ((hself δ).2 hc)⟩
      · refine ⟨0, fun δ hδ => ?_⟩
        have hc : CTest B g x y a δ := ctest_vacuous hB (by tauto) δ
        exact ⟨pt _ _ _ (ev _ _ _ hE0 hB) hc, pt _ _ _ (ev _ _ _ hE1 hB1) ((hself δ).2 hc)⟩
    · obtain ⟨m, hm0, hm1⟩ : ∃ m, ETest B g x y m ∧ ETest B g x y (m + 1) := by
        rcases lt_or_gt_of_ne hE0 with h | h
        · exact ⟨-g y x, ⟨fun a => by omega, fun _ => by omega⟩,
            ⟨fun a => by omega, fun _ => by omega⟩⟩
        · exact ⟨g x y - 1, ⟨fun _ => by omega, fun a => by omega⟩,
            ⟨fun _ => by omega, fun a => by omega⟩⟩
      refine ⟨m, fun δ hδ => ?_⟩
      have he : ETest B g x y δ := by rcases hδ with rfl | rfl; exact hm0; exact hm1
      have hc := ctest_of_etest' hB hg hE0 (v := a) he
      exact ⟨pt _ _ _ he hc, pt _ _ _ ((hE δ).2.2 he) ((hself δ).2 hc)⟩

/-- **Width lemma, two vertices**: only the edge. -/
theorem width_two {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) {x y : Fin n}
    (hall : ∀ v, v = x ∨ v = y) : ∃ m, Allowed B g x y m ∧ Allowed B g x y (m + 1) := by
  have nil : ∀ w, Avoid x y w → w = [] := fun w hw => by
    rcases w with _ | ⟨l, w⟩
    · rfl
    · exfalso; have := hw l (by simp); rcases hall l with e | e <;> tauto
  have pt : ∀ δ, ETest B g x y δ → Allowed B g x y δ := fun δ h w hw => by
    rw [nil w hw]
    exact ptest_iff.2 ⟨h, fun v h1 h2 => by rcases hall v with e | e <;> tauto⟩
  have sxy := hB x y
  by_cases hE0 : B x y = 0
  · exact ⟨0, pt _ ⟨fun c => by omega, fun c => by omega⟩, pt _ ⟨fun c => by omega, fun c => by omega⟩⟩
  · rcases lt_or_gt_of_ne hE0 with h | h
    · exact ⟨-g y x, pt _ ⟨fun a => by omega, fun _ => by omega⟩,
        pt _ ⟨fun a => by omega, fun _ => by omega⟩⟩
    · exact ⟨g x y - 1, pt _ ⟨fun _ => by omega, fun a => by omega⟩,
        pt _ ⟨fun _ => by omega, fun a => by omega⟩⟩

/-- **Width lemma** [P10-PROOF, "Width lemma"]: for `n ≤ 4`, a mutation-acyclic `B` and a
reference `g` of the totally proper class, the frozen-pair interval of two distinct vertices
contains two consecutive integers (`C_xy + C_yx ≥ 1`). -/
theorem width {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) (hn : n ≤ 4) {x y : Fin n} (hxy : x ≠ y) :
    ∃ m, Allowed B g x y m ∧ Allowed B g x y (m + 1) := by
  obtain ⟨f, s, hfs⟩ := exists_cover hn hxy
  by_cases h2 : ∃ a b : Fin n, a ≠ b ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y
  · obtain ⟨a, b, hab, hax, hay, hbx, hby⟩ := h2
    refine width_four hB hMA hg hxy hab (Ne.symm hax) (Ne.symm hbx) (Ne.symm hay) (Ne.symm hby)
      (fun v => ?_)
    by_cases h1 : v = x; · tauto
    by_cases h1' : v = y; · tauto
    have := hfs v h1 h1'; have := hfs a hax hay; have := hfs b hbx hby
    rcases this with e | e <;> rcases (hfs a hax hay) with e' | e' <;> rcases (hfs v h1 h1') with e'' | e'' <;>
      subst_vars <;> tauto
  · push Not at h2
    by_cases h1 : ∃ a : Fin n, a ≠ x ∧ a ≠ y
    · obtain ⟨a, hax, hay⟩ := h1
      refine width_three hB hMA hg hxy (Ne.symm hax) (Ne.symm hay) (fun v => ?_)
      by_cases e1 : v = x; · tauto
      by_cases e2 : v = y; · tauto
      by_cases e3 : v = a; · tauto
      exact absurd (h2 v a e3 e1 e2 hax) hay
    · push Not at h1
      refine width_two hB (fun v => ?_)
      by_cases e : v = x
      · exact Or.inl e
      · exact Or.inr (h1 v e)

/-! ### Exactness for edges and directed two-paths -/

/-- **For adjacent vertices the frozen-pair interval is exactly the edge interval.** -/
theorem allowed_edge_iff {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {x y : Fin n} (h : 0 < B x y)
    (δ : ℤ) : Allowed B g x y δ ↔ g x y - 1 ≤ δ ∧ δ ≤ g x y := by
  have hxy := ne_of_pos hB h
  have bnd : ∀ δ, Allowed B g x y δ → g x y - 1 ≤ δ ∧ δ ≤ g x y := fun δ hA => by
    have := hA.ptest.1 h; omega
  constructor
  · exact bnd δ
  · intro hδ
    obtain ⟨m, h1, h2⟩ := width hB hMA hg hn hxy
    have b1 := bnd _ h1; have b2 := bnd _ h2
    rcases (show δ = m ∨ δ = m + 1 by omega) with rfl | rfl
    · exact h1
    · exact h2

/-- **For vertices joined by a directed two-path the frozen-pair interval is exactly the interval
of that path.** -/
theorem allowed_dir_iff {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {x y v : Fin n} (h1 : 0 < B x v)
    (h2 : 0 < B v y) (δ : ℤ) :
    Allowed B g x y δ ↔ g x v + g v y - 1 ≤ δ ∧ δ ≤ g x v + g v y := by
  have hxv := ne_of_pos hB h1
  have hvy := ne_of_pos hB h2
  have hxy : x ≠ y := by rintro rfl; have := hB x v; omega
  have bnd : ∀ δ, Allowed B g x y δ → g x v + g v y - 1 ≤ δ ∧ δ ≤ g x v + g v y := fun δ hA => by
    have := (hA.ptest.2.2 v hxv.symm hvy).1 h1 h2; omega
  constructor
  · exact bnd δ
  · intro hδ
    obtain ⟨m, k1, k2⟩ := width hB hMA hg hn hxy
    have b1 := bnd _ k1; have b2 := bnd _ k2
    rcases (show δ = m ∨ δ = m + 1 by omega) with rfl | rfl
    · exact k1
    · exact k2

end QuiverMutation.TLP
