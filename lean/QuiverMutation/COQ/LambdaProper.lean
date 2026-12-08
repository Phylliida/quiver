import QuiverMutation.COQ.TotallyProper

/-!
# Orders of `Λ(B)` are proper

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.

**Theorem** (`isProperCOQ_of_inLambda`): if every chordless cycle of `B` has winding number `1`,
`-1` or `0` (forward oriented / backward oriented / neither) for the linear order `o`, then every
vertex is proper in the wiggle class of `(B, o)`; i.e. the COQ is proper [FN, Def 11.1].

The proof follows the algorithm in the proof of [FN, Lemma 11.16]: with `j` last, a left turn
`i → j → k` (`i` before `k`) with `k` closest to `i` has no neighbour of `j` strictly between them.
* If an increasing path of the underlying graph joins `i` to `k`, a shortest one closes up with `j`
  to a chordless cycle whose winding number is `≤ -1` without the cycle being backward oriented
  (`not_incReach`), contradicting `Λ`.
* Otherwise the vertices reachable from `i` by increasing paths before `k` are moved just after `k`.
  No arrow joins them to a vertex they pass, so this is a sequence of wiggles (`swaps_of_sameOr`),
  and the number of left turns at `j` drops (`lt_decrease`).
-/

namespace QuiverMutation.COQ

open Matrix QuiverMutation

variable {n : ℕ}

/-! ### Increasing chains -/

/-- A walk of the underlying graph along which the positions in `o` increase. -/
def IncChain (B : Mat n) (o : Equiv.Perm (Fin n)) (l : List (Fin n)) : Prop :=
  l.IsChain (fun a b => B a b ≠ 0 ∧ opos o a < opos o b)

lemma IncChain.pairwise {B : Mat n} {o : Equiv.Perm (Fin n)} {l : List (Fin n)}
    (h : IncChain B o l) : l.Pairwise (fun a b => opos o a < opos o b) := by
  haveI : IsTrans (Fin n) (fun a b => opos o a < opos o b) := ⟨fun _ _ _ => lt_trans⟩
  exact List.isChain_iff_pairwise.1 (h.imp fun _ _ h => h.2)

lemma IncChain.adj {B : Mat n} {o : Equiv.Perm (Fin n)} {l : List (Fin n)} (h : IncChain B o l) :
    l.IsChain (fun a b => B a b ≠ 0) := h.imp fun _ _ h => h.1

lemma wsum_incr_le {B : Mat n} {o : Equiv.Perm (Fin n)} :
    ∀ {l : List (Fin n)}, IncChain B o l → wsum (eta B o) l ≤ 0
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    rw [wsum_cons_cons]
    have h' : List.IsChain (fun a b => B a b ≠ 0 ∧ opos o a < opos o b) (a :: b :: l) := h
    have h1 : B a b ≠ 0 ∧ opos o a < opos o b := (List.isChain_cons_cons.1 h').1
    have h2 := wsum_incr_le (l := b :: l) h'.tail
    have : eta B o a b ≤ 0 := by unfold eta; split_ifs <;> omega
    linarith

lemma wsum_incr_le_neg {B : Mat n} {o : Equiv.Perm (Fin n)} {a b : Fin n} {l : List (Fin n)}
    (h : IncChain B o (a :: b :: l)) (hab : B a b < 0) : wsum (eta B o) (a :: b :: l) ≤ -1 := by
  rw [wsum_cons_cons]
  have h' : List.IsChain (fun a b => B a b ≠ 0 ∧ opos o a < opos o b) (a :: b :: l) := h
  have h1 : B a b ≠ 0 ∧ opos o a < opos o b := (List.isChain_cons_cons.1 h').1
  have h2 := wsum_incr_le (l := b :: l) h'.tail
  have : eta B o a b = -1 := by unfold eta; split_ifs <;> omega
  linarith

/-- `v` is reached from `i` by an increasing walk. -/
def IncReach (B : Mat n) (o : Equiv.Perm (Fin n)) (i v : Fin n) : Prop :=
  ∃ l : List (Fin n), IncChain B o (i :: l) ∧ (i :: l).getLast (List.cons_ne_nil _ _) = v

lemma incReach_refl (B : Mat n) (o : Equiv.Perm (Fin n)) (i : Fin n) : IncReach B o i i :=
  ⟨[], List.isChain_singleton _, rfl⟩

lemma IncReach.step {B : Mat n} {o : Equiv.Perm (Fin n)} {i u v : Fin n} (h : IncReach B o i u)
    (huv : B u v ≠ 0) (hlt : opos o u < opos o v) : IncReach B o i v := by
  obtain ⟨l, hl, hlast⟩ := h
  refine ⟨l ++ [v], ?_, ?_⟩
  · rw [← List.cons_append]
    refine hl.append (List.isChain_singleton _) ?_
    intro x hx y hy
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hlast, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    subst hx; subst hy; exact ⟨huv, hlt⟩
  · simp

lemma IncReach.le {B : Mat n} {o : Equiv.Perm (Fin n)} {i v : Fin n} (h : IncReach B o i v) :
    opos o i ≤ opos o v := by
  obtain ⟨l, hl, hlast⟩ := h
  have hpw := hl.pairwise
  have hmem := List.getLast_mem (List.cons_ne_nil i l)
  rw [hlast, List.mem_cons] at hmem
  rcases hmem with rfl | hmem
  · exact le_rfl
  · exact ((List.pairwise_cons.1 hpw).1 v hmem).le

/-! ### Case 1: an increasing path from `i` to `k` -/

/-- With `j` last, `i → j → k`, `i` before `k` and no neighbour of `j` strictly between them, no
increasing walk joins `i` to `k` when `o ∈ Λ(B)`. -/
lemma not_incReach {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {i j k : Fin n} (hj : opos o j + 1 = n) (hi : 0 < B i j) (hk : 0 < B j k)
    (hik : opos o i < opos o k)
    (hgap : ∀ v, opos o i < opos o v → opos o v < opos o k → B j v = 0) :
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
  -- the winding number
  have hw := hΛ _ _ hcc
  rw [wind_eq_sum_eta] at hw
  have hcyc := cyc_sum (eta B o) j (i :: b :: l')
  rw [hcyc, List.getLast_cons (List.cons_ne_nil _ _), hlast, wsum_cons_cons] at hw
  have e0 : eta B o j i = 0 := by
    unfold eta; have := habove b (by simp)
    have := hbelow i (by simp); split_ifs <;> omega
  have e1 : eta B o k j = -1 := by unfold eta; split_ifs <;> omega
  have hws := wsum_incr_le (l := i :: b :: l') hl
  have hnf : ¬ IsFwd B (fun t : Fin ((i :: b :: l').length + 1) => (j :: i :: b :: l').get t) := by
    intro h; have := h 0
    have e : (finRotate ((i :: b :: l').length + 1) 0) = 1 := by
      rw [finRotate_apply, zero_add]
    rw [e] at this
    simp at this; linarith
  rw [e0, e1, if_neg hnf] at hw
  split_ifs at hw with hbw
  · -- backward oriented: the first path edge is backward
    have h1 := hbw 1
    have e : (finRotate ((i :: b :: l').length + 1) 1) = 2 := by
      rw [finRotate_apply]; rfl
    rw [e] at h1
    have h1' : B i b < 0 := by simpa using h1
    have := wsum_incr_le_neg hl h1'
    omega
  · omega

/-! ### Case 2: moving the reachable vertices past `k` -/

/-- Left turns `i → j → k` (with `i` before `k`) at `j`; with `j` last these are the paths that
violate properness at `j`. -/
def LTset (B : Mat n) (o : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => 0 < B p.1 j ∧ 0 < B j p.2 ∧ opos o p.1 < opos o p.2

lemma key_lt_iff {M x y a b : ℕ} (ha : a < M) (hb : b < M) :
    M * x + a < M * y + b ↔ x < y ∨ (x = y ∧ a < b) := by
  constructor
  · intro h
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact Or.inl hxy
    · exact Or.inr ⟨rfl, by omega⟩
    · exfalso
      have : M * (y + 1) ≤ M * x := Nat.mul_le_mul_left M hxy
      rw [Nat.mul_add, Nat.mul_one] at this; omega
  · rintro (hxy | ⟨rfl, hab⟩)
    · have : M * (x + 1) ≤ M * y := Nat.mul_le_mul_left M hxy
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · omega

lemma opos_ofKey_last (f : Fin n → ℕ) (hf : Function.Injective f) {j : Fin n}
    (h : ∀ u, u ≠ j → f u < f j) : opos (ofKey f hf) j + 1 = n := by
  rw [opos_ofKey]
  show (Finset.univ.filter fun u => f u < f j).card + 1 = n
  have : (Finset.univ.filter fun u => f u < f j) = Finset.univ.erase j := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      and_true]
    constructor
    · rintro hu rfl; exact lt_irrefl _ hu
    · exact h u
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  have := j.isLt; omega

/-- **One step of the algorithm** of [FN, Lemma 11.16]: if `j` is last and has a left turn, a
wiggle equivalent order (with `j` still last) has fewer left turns at `j`. -/
lemma lt_decrease {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {j : Fin n} (hj : opos o j + 1 = n) (hne : (LTset B o j).Nonempty) :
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
  have hnr := not_incReach hB hΛ hj hi hk hik hgap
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
lemma properInClass_of_last {B : Mat n} (hB : IsSkew B) {j : Fin n} :
    ∀ (N : ℕ) (o : Equiv.Perm (Fin n)), InLambda B o → opos o j + 1 = n →
      (LTset B o j).card = N → ProperInClass B o j := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro o hΛ hj hN
  by_cases he : (LTset B o j).Nonempty
  · obtain ⟨o', h1, h2, h3⟩ := lt_decrease hB hΛ hj he
    obtain ⟨o'', h4, h5⟩ := ih _ (by rw [← hN]; exact Finset.card_lt_card h3) o'
      (InLambda.of_wEquiv hB hΛ h1) h2 rfl
    exact ⟨o'', h1.trans h4, h5⟩
  · refine ⟨o, WEquiv.refl _ _, fun i k hi hk => ?_⟩
    have hnot : (i, k) ∉ LTset B o j := fun h => he ⟨_, h⟩
    simp only [LTset, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hnot
    have h1 := hnot hi hk
    have hik : i ≠ k := fun e => by rw [e] at hi; rw [hB] at hi; linarith
    have hij : i ≠ j := ne_of_pos hB hi
    have := opos_injective' o hik; have := opos_injective' o hij; have := opos_lt o i
    right; right; constructor <;> omega

/-- **Orders of `Λ(B)` are proper** (cf. [FN, Lemma 11.16, Thm 11.17]): if every chordless cycle
has winding number `1`, `-1` or `0` according as it is forward oriented, backward oriented or
neither, then every vertex is proper in the wiggle class of `(B, o)`. -/
theorem isProperCOQ_of_inLambda {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o) : IsProperCOQ B o := by
  intro j
  have hp : opos o j + 1 ≤ n := opos_lt o j
  have hj : opos (rot^[opos o j + 1] o) j + 1 = n := by
    rw [opos_rot_iter o j hp, if_neg (by omega)]; omega
  obtain ⟨o', h1, h2⟩ := properInClass_of_last hB _ _
    (InLambda.of_wEquiv hB hΛ (wEquiv_rot_iter B o _)) hj rfl
  exact ⟨o', (wEquiv_rot_iter B o _).trans h1, h2⟩

end QuiverMutation.COQ
