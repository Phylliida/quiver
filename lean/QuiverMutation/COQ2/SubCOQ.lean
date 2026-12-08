import QuiverMutation.COQ2.NCycle
import QuiverMutation.COQ.LambdaProper

/-!
# Proper COQs are detected on chordless cycles ([FN, Lemma 11.16, Thm 11.17])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

* `indO o w`: for an injective `w : Fin ℓ → Fin n` (a vertex subset), the induced linear order on
  `Fin ℓ`; `(B.submatrix w w, indO o w)` is the full subCOQ supported on the image of `w`
  [FN, Rem 11.2] (the induced cyclic ordering does not depend on the representative `o`).
* `properInClass_restrict` [FN, Rem 11.2]: properness passes to subCOQs.
* **`fn_lemma_11_16`**: `j` is proper in the wiggle class of `Q` iff for every chordless cycle `C ∋ j`,
  `j` is proper in the wiggle class of the subCOQ supported on `C`.
* **`fn_thm_11_17`**: a COQ is proper iff every subCOQ supported on a chordless cycle is proper.

The proof of `(b) ⇒ (a)` is the algorithm of [FN, Lemma 11.16], adapted from `COQ.LambdaProper`
(`not_incReach'`, `lt_decrease'`): in Case 1 the chordless cycle `C` found there carries, in the
induced order, the cyclic ordering `σ_→` of its traversal, so `wind(C) = 1 - ℓ` and `j` lies in the
middle of `v_{-1} ← j ← v_1`; by the corrected [FN, Prop 5.6] (`fn_prop_5_6`) `j` is not proper in the
class of that subCOQ, contradicting (b).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The linear order induced on `Fin ℓ` by `o` through the injective map `w`. -/
noncomputable def indO (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) (hw : Function.Injective w) :
    Equiv.Perm (Fin ℓ) :=
  ofKey (fun t => opos o (w t)) (fun _ _ h => hw (opos_injective o h))

lemma opos_indO_lt_iff (o : Equiv.Perm (Fin n)) {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : Function.Injective w)
    (a b : Fin ℓ) : opos (indO o w hw) a < opos (indO o w hw) b ↔ opos o (w a) < opos o (w b) :=
  opos_ofKey_lt_iff _ _ a b

lemma eta_indO (B : Mat n) (o : Equiv.Perm (Fin n)) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : Function.Injective w) (a b : Fin ℓ) :
    eta (B.submatrix w w) (indO o w hw) a b = eta B o (w a) (w b) := by
  unfold eta; simp only [submatrix_apply, opos_indO_lt_iff]

lemma wEquiv_indO {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') {ℓ : ℕ}
    {w : Fin ℓ → Fin n} (hw : Function.Injective w) :
    WEquiv (B.submatrix w w) (indO o w hw) (indO o' w hw) := by
  obtain ⟨g, hg⟩ := h.exists_pot hB
  refine wEquiv_of_pot (fun a b => hB _ _) (g := g ∘ w) fun a b hab => ?_
  exact (by rw [eta_indO, eta_indO]; exact hg _ _ hab : eta (B.submatrix w w) (indO o' w hw) a b -
    eta (B.submatrix w w) (indO o w hw) a b = (g ∘ w) a - (g ∘ w) b)

lemma isProperAt_indO {B : Mat n} {o : Equiv.Perm (Fin n)} {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : Function.Injective w) {t : Fin ℓ} (h : IsProperAt B o (w t)) :
    IsProperAt (B.submatrix w w) (indO o w hw) t := fun a c ha hc => by
  have := h (w a) (w c) ha hc
  unfold CycOrd at this ⊢; simp only [opos_indO_lt_iff]; exact this

/-- **[FN, Rem 11.2]** Properness of a vertex passes to every full subCOQ containing it. -/
lemma properInClass_restrict {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {ℓ : ℕ}
    {w : Fin ℓ → Fin n} (hw : Function.Injective w) {t : Fin ℓ} (h : ProperInClass B o (w t)) :
    ProperInClass (B.submatrix w w) (indO o w hw) t := by
  obtain ⟨o', ho', hp⟩ := h
  exact ⟨_, wEquiv_indO hB ho' hw, isProperAt_indO hw hp⟩

lemma properInClass_indO_transfer {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : WEquiv B o o') {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : Function.Injective w) {t : Fin ℓ}
    (hp : ProperInClass (B.submatrix w w) (indO o w hw) t) :
    ProperInClass (B.submatrix w w) (indO o' w hw) t := by
  obtain ⟨o'', h1, h2⟩ := hp
  exact ⟨o'', (wEquiv_indO hB (h.symm hB) hw).trans h1, h2⟩

/-- Condition (b) of [FN, Lemma 11.16] for the vertex `j`. -/
def SubProper (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n) (hw : IsChordlessCycle B w) (t : Fin ℓ), w t = j →
    ProperInClass (B.submatrix w w) (indO o w hw.inj) t

lemma SubProper.of_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)} {j : Fin n}
    (h : SubProper B o j) (he : WEquiv B o o') : SubProper B o' j :=
  fun ℓ w hw t ht => properInClass_indO_transfer hB he hw.inj (h ℓ w hw t ht)

/-- The cyclic sequence `j, L` with `L` increasing and `j` above `L` descends only at `j`. -/
lemma cyc_desc_list {o : Equiv.Perm (Fin n)} {j : Fin n} {L : List (Fin n)}
    (hpw : L.Pairwise (fun a b => opos o a < opos o b)) (hjmax : ∀ x ∈ L, opos o x < opos o j)
    (hne : L ≠ []) (t : Fin (L.length + 1)) :
    opos o ((j :: L).get (finRotate (L.length + 1) t)) < opos o ((j :: L).get t) ↔ t = 0 := by
  have hlen : 0 < L.length := List.length_pos_iff.2 hne
  refine Fin.cases ?_ (fun s => ?_) t
  · simp only [iff_true]
    have : finRotate (L.length + 1) 0 = Fin.succ ⟨0, hlen⟩ := by
      rw [finRotate_apply, zero_add]; ext; simp [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L.length + 1)]
    rw [this]
    simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ, Fin.val_zero,
      List.getElem_cons_zero]
    exact hjmax _ (List.getElem_mem _)
  · simp only [Fin.succ_ne_zero, iff_false, not_lt]
    by_cases hs : s.val + 1 < L.length
    · have : finRotate (L.length + 1) s.succ = Fin.succ ⟨s.val + 1, hs⟩ := by
        ext; rw [coe_finRotate_of_ne_last]
        · simp
        · intro e; have := congrArg Fin.val e; simp at this; omega
      rw [this]
      simp only [List.get_eq_getElem, Fin.val_succ, List.getElem_cons_succ]
      have := List.pairwise_iff_get.1 hpw s ⟨s.val + 1, hs⟩ (by simp [Fin.lt_def])
      simp only [List.get_eq_getElem] at this
      exact this.le
    · have hl : s.succ = Fin.last L.length := by ext; simp; omega
      have hmem := hjmax _ (List.get_mem L s)
      rw [show finRotate (L.length + 1) s.succ = 0 from by rw [hl, finRotate_last]]
      simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
        List.getElem_cons_succ]
      simp only [List.get_eq_getElem] at hmem
      exact hmem.le

lemma not_incReach' {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {i j k : Fin n} (hj : opos o j + 1 = n) (hi : 0 < B i j) (hk : 0 < B j k)
    (hik : opos o i < opos o k)
    (hgap : ∀ v, opos o i < opos o v → opos o v < opos o k → B j v = 0) (hsub : SubProper B o j) :
    ¬ IncReach B o i k := by
  intro hr
  classical
  have hex : ∃ m, ∃ l : List (Fin n), IncChain B o (i :: l) ∧
      (i :: l).getLast (List.cons_ne_nil _ _) = k ∧ l.length = m := by
    obtain ⟨l, h1, h2⟩ := hr; exact ⟨l.length, l, h1, h2, rfl⟩
  obtain ⟨l, hl, hlast, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List (Fin n), IncChain B o (i :: l') →
      (i :: l').getLast (List.cons_ne_nil _ _) = k → l.length ≤ l'.length := by
    intro l' h1 h2; rw [hlen]; exact Nat.find_min' hex ⟨l', h1, h2, rfl⟩
  have hki : i ≠ k := fun e => by rw [e] at hi; rw [hB] at hi; linarith
  have hkj : k ≠ j := (ne_of_pos hB hk).symm
  have hpj : opos o k < opos o j := by
    have := opos_lt o k; have := opos_injective' o hkj; omega
  -- `l = b :: l'`
  obtain ⟨b, l', rfl⟩ : ∃ b l', l = b :: l' := by
    rcases l with _ | ⟨b, l'⟩
    · exact absurd hlast.symm (by simpa using hki.symm)
    · exact ⟨b, l', rfl⟩
  have hpw := hl.pairwise
  -- every vertex of the path other than `k` precedes `k`
  have hbelow : ∀ x ∈ i :: b :: l', opos o x ≤ opos o k := by
    intro x hx
    have hLk : i :: b :: l' = (i :: b :: l').dropLast ++ [k] := by
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil i (b :: l'))]
      rw [hlast]
    have hpw' := hpw; rw [hLk, List.pairwise_append] at hpw'
    rw [hLk, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (hpw'.2.2 x hx k (by simp)).le
    · simp at hx; rw [hx]
  have habove : ∀ x ∈ b :: l', opos o i < opos o x := by
    intro x hx; exact (List.pairwise_cons.1 hpw).1 x hx
  have hjL : j ∉ i :: b :: l' := by
    intro hx; have := hbelow j hx; omega
  have hji : B j i < 0 := by rw [hB]; linarith
  have hkj' : B k j < 0 := by rw [hB]; linarith
  -- the cycle `j :: path` is chordless
  have hcc : IsChordlessCycle B
      (fun t : Fin ((i :: b :: l').length + 1) => (j :: i :: b :: l').get t) := by
    refine chordless_of_list hB ?_ (by simp) ?_ ?_ ?_
    · exact List.nodup_cons.2 ⟨hjL, hpw.imp fun {x y} h e => by rw [e] at h; exact lt_irrefl _ h⟩
    · exact hl.adj.cons (by intro y hy; simp at hy; subst hy; exact hji.ne)
    · rw [List.getLast_cons (List.cons_ne_nil _ _), hlast]; exact hkj'.ne
    · rintro ⟨A, M, Z, a, c, hdec, hM, hAZ, hac⟩
      obtain ⟨m0, M', rfl⟩ : ∃ m0 M', M = m0 :: M' := by
        rcases M with _ | ⟨m0, M'⟩
        · exact absurd rfl hM
        · exact ⟨m0, M', rfl⟩
      rcases A with _ | ⟨a', A'⟩
      · -- the chord starts at `j`
        simp only [List.nil_append] at hdec
        have hja := (List.cons.inj hdec).1
        have hdec2 := (List.cons.inj hdec).2
        subst hja
        have hZ : Z ≠ [] := hAZ.resolve_left (fun h => h rfl)
        have hpw' := hpw; rw [hdec2, List.pairwise_append] at hpw'
        have hm0 : m0 = i := by
          have := congrArg List.head? hdec2
          simp only [List.head?_cons, List.cons_append, Option.some.injEq] at this
          exact this.symm
        have h1 : opos o i < opos o c := by
          rw [← hm0]; exact hpw'.2.2 m0 (by simp) c (by simp)
        obtain ⟨z, Z', rfl⟩ : ∃ z Z', Z = z :: Z' := by
          rcases Z with _ | ⟨z, Z'⟩
          · exact absurd rfl hZ
          · exact ⟨z, Z', rfl⟩
        have h2 : opos o c < opos o k := by
          have hcz : opos o c < opos o z := by
            have := hpw'.2.1; rw [List.pairwise_cons] at this; exact this.1 z (by simp)
          have hz : z ∈ i :: b :: l' := by rw [hdec2]; simp
          exact lt_of_lt_of_le hcz (hbelow z hz)
        exact hac (hgap c h1 h2)
      · -- a shortcut of the path contradicts minimality
        rw [List.cons_append] at hdec
        replace hdec := (List.cons.inj hdec).2
        have hpw' := hpw; rw [hdec] at hpw'
        have hlt : opos o a < opos o c := by
          rw [List.pairwise_append] at hpw'
          exact (List.pairwise_cons.1 hpw'.2.1).1 c (by simp)
        have hc : (A' ++ [a] ++ (m0 :: M') ++ (c :: Z)).IsChain
            (fun a b => B a b ≠ 0 ∧ opos o a < opos o b) := by
          have : IncChain B o (A' ++ a :: (m0 :: M' ++ c :: Z)) := by rw [← hdec]; exact hl
          have e : A' ++ [a] ++ (m0 :: M') ++ (c :: Z) = A' ++ a :: (m0 :: M' ++ c :: Z) := by simp
          rw [e]; exact this
        have h1 : (A' ++ [a]).IsChain (fun a b => B a b ≠ 0 ∧ opos o a < opos o b) :=
          hc.left_of_append.left_of_append
        have h2 : (c :: Z).IsChain (fun a b => B a b ≠ 0 ∧ opos o a < opos o b) :=
          hc.right_of_append
        have hchain : IncChain B o (A' ++ [a] ++ (c :: Z)) := by
          refine h1.append h2 ?_
          intro x hx y hy
          rw [List.getLast?_append, List.getLast?_singleton] at hx
          simp only [Option.some_or, Option.mem_some_iff] at hx
          simp only [List.head?_cons, Option.mem_some_iff] at hy
          subst hx; subst hy; exact ⟨hac, hlt⟩
        have hhead : (A' ++ [a] ++ (c :: Z)).head? = some i := by
          have := congrArg List.head? hdec
          rcases A' with _ | ⟨a0, A0⟩
          · simp only [List.head?_cons, List.nil_append, Option.some.injEq] at this; simp [this]
          · simp only [List.head?_cons, List.cons_append, Option.some.injEq] at this; simp [this]
        obtain ⟨l2, hl2⟩ : ∃ l2, A' ++ [a] ++ (c :: Z) = i :: l2 := by
          rcases hL'' : A' ++ [a] ++ (c :: Z) with _ | ⟨x, l2⟩
          · rw [hL''] at hhead; simp at hhead
          · rw [hL''] at hhead; simp at hhead; exact ⟨l2, by rw [hhead]⟩
        have hlast2 : (i :: l2).getLast (List.cons_ne_nil _ _) = k := by
          have e1 : (A' ++ [a] ++ (c :: Z)).getLast (by simp) =
              (c :: Z).getLast (List.cons_ne_nil _ _) := List.getLast_append_of_ne_nil _ _
          have e2 : (A' ++ a :: (m0 :: M' ++ c :: Z)).getLast (by simp) =
              (c :: Z).getLast (List.cons_ne_nil _ _) :=
            (List.getLast_congr _ (by simp)
              (show A' ++ a :: (m0 :: M' ++ c :: Z) = (A' ++ a :: m0 :: M') ++ c :: Z by simp)).trans
              (List.getLast_append_of_ne_nil _ _)
          have e3 : (i :: l2).getLast (List.cons_ne_nil _ _) =
              (A' ++ [a] ++ (c :: Z)).getLast (by simp) :=
            List.getLast_congr _ _ hl2.symm
          have e4 : (i :: b :: l').getLast (List.cons_ne_nil _ _) =
              (A' ++ a :: (m0 :: M' ++ c :: Z)).getLast (by simp) :=
            List.getLast_congr _ _ hdec
          rw [e3, e1, ← e2, ← e4]; exact hlast
        have hlen2 := hmin l2 (by rw [← hl2]; exact hchain) hlast2
        have e1 := congrArg List.length hl2
        have e2 := congrArg List.length hdec
        simp only [List.length_append, List.length_cons, List.length_singleton,
          List.length_nil] at e1 e2 hlen2
        omega

  -- the subCOQ on the cycle `C = (j, i, b, …, k)` carries the cyclic ordering `σ_→` of `C`, in which
  -- `j` (in the middle of `k ← j ← i`) is not proper in the wiggle class (corrected [FN, Prop 5.6])
  set L := i :: b :: l' with hL
  have hP := hsub _ _ hcc 0 rfl
  set w : Fin (L.length + 1) → Fin n := fun t => (j :: L).get t with hwdef
  have hsc : IsChordlessCycle (B.submatrix w w) id :=
    ⟨hcc.three, Function.injective_id, fun t => hcc.adj t, fun a c h1 h2 h3 => hcc.chordless a c h1 h2 h3⟩
  have hBs : IsSkew (B.submatrix w w) := fun a c => hB _ _
  have hjmax : ∀ x ∈ L, opos o x < opos o j := fun x hx => by
    have := opos_lt o x; have := opos_injective' o (show x ≠ j from fun e => hjL (e ▸ hx)); omega
  have hdesc : descCount (indO o w hcc.inj) id = 1 := by
    unfold descCount
    rw [Finset.card_eq_one]
    refine ⟨0, Finset.ext fun t => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, id,
      opos_indO_lt_iff]
    exact cyc_desc_list hpw hjmax (List.cons_ne_nil _ _) t
  have hwind : wind (B.submatrix w w) (indO o w hcc.inj) id = 1 - (lCount (B.submatrix w w) id : ℤ) := by
    rw [wind_eq_desc hsc, hdesc]; simp
  have h0 : (finRotate (L.length + 1)).symm 0 = Fin.last L.length := by
    rw [Equiv.symm_apply_eq, finRotate_last]
  have h1 : (finRotate (L.length + 1)) 0 = 1 := by rw [finRotate_apply, zero_add]
  have hwl : w (Fin.last L.length) = k := by
    simp only [hwdef, List.get_eq_getElem, Fin.val_last]
    rw [show (j :: L)[L.length]'(by simp) = (j :: L).getLast (List.cons_ne_nil _ _) from by
      rw [List.getLast_eq_getElem]; simp]
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    exact hlast
  exact (fn_prop_5_6 hBs hsc (indO o w hcc.inj)).2.2.2 hwind 0
    (by simp only [h0, id, submatrix_apply, hwl]; exact hkj')
    (by simp only [h1, id, submatrix_apply]; exact hji) hP

lemma lt_decrease' {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    {j : Fin n} (hj : opos o j + 1 = n) (hne : (LTset B o j).Nonempty) (hsub : SubProper B o j) :
    ∃ o', WEquiv B o o' ∧ opos o' j + 1 = n ∧ LTset B o' j ⊂ LTset B o j := by
  classical
  obtain ⟨⟨i, k⟩, hmem, hmin⟩ :=
    Finset.exists_min_image (LTset B o j) (fun p => opos o p.2 - opos o p.1) hne
  simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨hi, hk, hik⟩ := hmem
  have hgap : ∀ v, opos o i < opos o v → opos o v < opos o k → B j v = 0 := by
    intro v h1 h2
    by_contra hv
    rcases lt_or_gt_of_ne hv with hv | hv
    · have := hmin (v, k) (by
        simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by rw [hB]; linarith, hk, h2⟩)
      simp only at this; omega
    · have := hmin (i, v) (by
        simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hi, hv, h1⟩)
      simp only at this; omega
  have hnr := not_incReach' hB hj hi hk hik hgap hsub
  have hkj : k ≠ j := (ne_of_pos hB hk).symm
  have hij : i ≠ j := ne_of_pos hB hi
  have hpk : opos o k < opos o j := by
    have := opos_lt o k; have := opos_injective' o hkj; omega
  have hpi : opos o i < opos o j := by
    have := opos_lt o i; have := opos_injective' o hij; omega
  -- the vertices reached from `i` before `k`
  set S : Finset (Fin n) := Finset.univ.filter fun v => IncReach B o i v ∧ opos o v < opos o k
    with hS
  have hSmem : ∀ v, v ∈ S ↔ IncReach B o i v ∧ opos o v < opos o k := by
    intro v; simp [hS]
  have hiS : i ∈ S := (hSmem i).2 ⟨incReach_refl B o i, hik⟩
  have hkS : k ∉ S := fun h => hnr ((hSmem k).1 h).1
  have hjS : j ∉ S := fun h => by have := ((hSmem j).1 h).2; omega
  have hSle : ∀ v ∈ S, opos o i ≤ opos o v := fun v hv => ((hSmem v).1 hv).1.le
  -- neighbours of `j` in `S`
  have hSnb : ∀ v ∈ S, B j v ≠ 0 → v = i := by
    intro v hv hjv
    have h1 := hSle v hv
    have h2 := ((hSmem v).1 hv).2
    by_contra hvi
    have := opos_injective' o hvi
    exact hjv (hgap v (by omega) h2)
  -- the keys
  obtain ⟨x, hx⟩ : ∃ x : Fin n → ℕ, ∀ v, x v = if v ∈ S then opos o k else opos o v :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨a, hax⟩ : ∃ a : Fin n → ℕ, ∀ v, a v = if v ∈ S then opos o v - opos o i + 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have ha : ∀ v, a v < n + 1 := by
    intro v; rw [hax]; have := opos_lt o v; split_ifs <;> omega
  obtain ⟨key, hkeydef⟩ : ∃ key : Fin n → ℕ, ∀ v, key v = (n + 1) * x v + a v := ⟨_, fun _ => rfl⟩
  have hkey_lt : ∀ v w, key v < key w ↔ x v < x w ∨ (x v = x w ∧ a v < a w) := by
    intro v w; rw [hkeydef, hkeydef]; exact key_lt_iff (ha v) (ha w)
  have hkeyeq : ∀ v w, key v = key w → x v = x w ∧ a v = a w := by
    intro v w hvw
    have hn1 : ¬ key v < key w := by rw [hvw]; exact lt_irrefl _
    have hn2 : ¬ key w < key v := by rw [hvw]; exact lt_irrefl _
    rw [hkey_lt] at hn1 hn2
    constructor
    · by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn1 (Or.inl h)
      · exact hn2 (Or.inl h)
    · by_contra hne
      have hxe : x v = x w := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with h | h
        · exact hn1 (Or.inl h)
        · exact hn2 (Or.inl h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact hn1 (Or.inr ⟨hxe, h⟩)
      · exact hn2 (Or.inr ⟨hxe.symm, h⟩)
  have hkeyinj : Function.Injective key := by
    intro v w hvw
    by_contra hne
    obtain ⟨e1, e2⟩ := hkeyeq v w hvw
    have hp := opos_injective' o hne
    rw [hx, hx] at e1; rw [hax, hax] at e2
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [if_pos hv, if_pos hw] at e2
      have := hSle v hv; have := hSle w hw; omega
    · rw [if_pos hv, if_neg hw] at e2; omega
    · rw [if_neg hv, if_pos hw] at e2; omega
    · rw [if_neg hv, if_neg hw] at e1; omega
  set o' := ofKey key hkeyinj with ho'
  have hcmp : ∀ v w, opos o' v < opos o' w ↔ key v < key w := fun v w => opos_ofKey_lt_iff _ _ v w
  -- the new order has the same orientation on joined pairs
  have hsame : SameOr B o o' := by
    intro v w hvw
    rw [hcmp, hkey_lt, hx, hx, hax, hax]
    have hvw' : v ≠ w := fun e => by rw [e] at hvw; have := hB w w; omega
    have hp := opos_injective' o hvw'
    have hwv : B w v ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hvw
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [if_pos hv, if_pos hv, if_pos hw, if_pos hw]
      have := hSle v hv; have := hSle w hw
      constructor
      · intro h; right; exact ⟨rfl, by omega⟩
      · rintro (h | ⟨-, h⟩)
        · exact absurd h (lt_irrefl _)
        · omega
    · -- `v ∈ S`, `w ∉ S`
      rw [if_pos hv, if_pos hv, if_neg hw, if_neg hw]
      have hvk := ((hSmem v).1 hv).2
      constructor
      · intro hlt
        left
        by_contra hge
        have hwk : opos o w ≤ opos o k := by omega
        rcases lt_or_eq_of_le hwk with hwk | hwk
        · exact hw ((hSmem w).2 ⟨((hSmem v).1 hv).1.step hvw hlt, hwk⟩)
        · have : w = k := opos_injective o hwk
          subst this
          exact hnr (((hSmem v).1 hv).1.step hvw hlt)
      · rintro (h | ⟨h, -⟩)
        · exact lt_trans hvk h
        · exact h ▸ hvk
    · -- `v ∉ S`, `w ∈ S`
      rw [if_neg hv, if_neg hv, if_pos hw, if_pos hw]
      have hwk := ((hSmem w).1 hw).2
      constructor
      · intro hlt; left; exact lt_trans hlt hwk
      · rintro (h | ⟨h, -⟩)
        · by_contra hge
          have hlt : opos o w < opos o v := by omega
          exact hv ((hSmem v).2 ⟨((hSmem w).1 hw).1.step hwv hlt, h⟩)
        · exfalso
          have : v = k := opos_injective o h
          subst this
          exact hnr (((hSmem w).1 hw).1.step hwv (by omega))
    · rw [if_neg hv, if_neg hv, if_neg hw, if_neg hw]
      constructor
      · intro h; left; exact h
      · rintro (h | ⟨-, h⟩)
        · exact h
        · exact absurd h (lt_irrefl _)
  have hwe : WEquiv B o o' := (swaps_of_sameOr hB hsame).mono fun _ _ h => Or.inr h
  refine ⟨o', hwe, ?_, ?_⟩
  · -- `j` is still last
    refine opos_ofKey_last key hkeyinj fun u hu => ?_
    rw [hkey_lt, hx, hx, if_neg hjS]
    have hpu : opos o u < opos o j := by
      have := opos_lt o u; have := opos_injective' o hu; omega
    by_cases huS : u ∈ S
    · rw [if_pos huS]; left; exact hpk
    · rw [if_neg huS]; left; exact hpu
  · -- fewer left turns
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(i, k), ?_, ?_⟩
      · simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, hk, hik⟩
      · simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        intro _ _ hlt
        rw [hcmp, hkey_lt, hx, hx, hax, hax, if_pos hiS, if_pos hiS, if_neg hkS, if_neg hkS] at hlt
        omega
    · intro p hp
      simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      obtain ⟨hp1, hp2, hp3⟩ := hp
      refine ⟨hp1, hp2, ?_⟩
      rw [hcmp, hkey_lt, hx, hx, hax, hax] at hp3
      have hbS : p.2 ∉ S := by
        intro hb
        have := hSnb p.2 hb hp2.ne'
        rw [this] at hp2
        have : B j i < 0 := by rw [hB]; linarith
        linarith
      rw [if_neg hbS, if_neg hbS] at hp3
      by_cases haS : p.1 ∈ S
      · have hpi := hSnb p.1 haS (by rw [hB]; exact neg_ne_zero.2 hp1.ne')
        rw [if_pos haS, if_pos haS] at hp3
        rw [hpi] at hp3 ⊢
        omega
      · rw [if_neg haS, if_neg haS] at hp3
        omega


/-- Strong induction on the number of left turns at `j` (with `j` last). -/
lemma properInClass_of_last' {B : Mat n} (hB : IsSkew B) {j : Fin n} :
    ∀ (N : ℕ) (o : Equiv.Perm (Fin n)), SubProper B o j → opos o j + 1 = n →
      (LTset B o j).card = N → ProperInClass B o j := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro o hsub hj hN
  by_cases he : (LTset B o j).Nonempty
  · obtain ⟨o', h1, h2, h3⟩ := lt_decrease' hB hj he hsub
    obtain ⟨o'', h4, h5⟩ := ih _ (by rw [← hN]; exact Finset.card_lt_card h3) o'
      (hsub.of_wEquiv hB h1) h2 rfl
    exact ⟨o'', h1.trans h4, h5⟩
  · refine ⟨o, WEquiv.refl _ _, fun i k hi hk => ?_⟩
    have hnot : (i, k) ∉ LTset B o j := fun h => he ⟨_, h⟩
    simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    have h1 := hnot hi hk
    have hik : i ≠ k := fun e => by rw [e] at hi; rw [hB] at hi; linarith
    have hij : i ≠ j := ne_of_pos hB hi
    have := opos_injective' o hik; have := opos_injective' o hij; have := opos_lt o i
    right; right; constructor <;> omega

/-- **[FN, Lemma 11.16]** For a vertex `j` of a COQ `(Q, σ)` the following are equivalent:
(a) `j` is proper in the wiggle class of `(Q, σ)`; (b) for every chordless cycle `C ∋ j` of `K_Q`,
`j` is proper in the wiggle class of the subCOQ supported on `C` (with the induced cyclic ordering).
A chordless cycle is `w : Fin ℓ → Fin n` (`IsChordlessCycle`), `j = w t`, and the subCOQ is
`(B.submatrix w w, indO o w)`. -/
theorem fn_lemma_11_16 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) (j : Fin n) :
    ProperInClass B o j ↔ SubProper B o j := by
  refine ⟨fun h ℓ w hw t ht => properInClass_restrict hB hw.inj (ht ▸ h), fun hsub => ?_⟩
  have hp : opos o j + 1 ≤ n := opos_lt o j
  have hj : opos (rot^[opos o j + 1] o) j + 1 = n := by
    rw [opos_rot_iter o j hp, if_neg (by omega)]; omega
  obtain ⟨o', h1, h2⟩ := properInClass_of_last' hB _ _
    (hsub.of_wEquiv hB (wEquiv_rot_iter B o _)) hj rfl
  exact ⟨o', (wEquiv_rot_iter B o _).trans h1, h2⟩

/-- **[FN, Thm 11.17]** A COQ `Q` is proper if and only if every (full) subCOQ of `Q` supported on a
chordless cycle of `K_Q` is proper. -/
theorem fn_thm_11_17 {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    IsProperCOQ B o ↔ ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n) (hw : IsChordlessCycle B w),
      IsProperCOQ (B.submatrix w w) (indO o w hw.inj) := by
  refine ⟨fun h ℓ w hw t => properInClass_restrict hB hw.inj (h (w t)), fun h j => ?_⟩
  exact (fn_lemma_11_16 hB o j).2 fun ℓ w hw t _ => h ℓ w hw t

end QuiverMutation.COQ2
