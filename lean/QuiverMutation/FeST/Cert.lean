import QuiverMutation.FeST.Mutation

/-!
# Certified finite mutation classes (SURF3, FeST part (2))

A certificate for the finiteness of the mutation class of a quiver `Q : Mat n` is a binary tree whose nodes
carry an encoded quiver `c` (entry `(i, j)` in the 3-bit field `3 (n i + j)`, value `field − 2`) and, for every
vertex `k < n`, a target code `c'` and a permutation `p` (4-bit fields) with `μ_k (dec c) = relabel p (dec c')`.
The checker `checkTree` verifies every such equation entrywise and that every target occurs in the tree
(`mem`, a search which is sound without any ordering invariant).  Soundness: `closed_of_check`, and
`mutFinite_of_check` gives `MutFinite Q` once `Q = relabel π (dec c₀)` for a node `c₀`.  All checks run in
the kernel (`decide +kernel`).
-/

namespace QuiverMutation.FeST.Cert

open QuiverMutation

/-! ### Encoding -/

/-- The 3-bit field of entry `(i, j)` of the encoded quiver `c`. -/
def fld (n c i j : ℕ) : ℕ := (c >>> (3 * (n * i + j))) &&& 7

/-- Entry `(i, j)` of the encoded quiver `c`. -/
def ent (n c i j : ℕ) : ℤ := (fld n c i j : ℤ) - 2

/-- The decoded quiver. -/
def dec (n c : ℕ) : Mat n := fun i j => ent n c i j

/-- Entry `a` of an encoded permutation. -/
def pE (p a : ℕ) : ℕ := (p >>> (4 * a)) &&& 15

lemma fld_le (n c i j : ℕ) : fld n c i j ≤ 7 := Nat.and_le_right

/-- `∀ i < n, f i`. -/
def allBelow : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f m && allBelow m f

lemma allBelow_iff (m : ℕ) (f : ℕ → Bool) : allBelow m f = true ↔ ∀ i < m, f i = true := by
  induction m with
  | zero => simp [allBelow]
  | succ m ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h2 i h
      · exact h1
    · intro h; exact ⟨h m (Nat.lt_succ_self m), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

/-- `p` encodes an injective map `Fin n → Fin n` (fields `n, n+1, …` hold a left inverse). -/
def permOK (n p : ℕ) : Bool :=
  allBelow n (fun a => decide (pE p a < n) && pE p (n + pE p a) == a)

/-- The encoded quiver is skew-symmetric. -/
def skewOK (n c : ℕ) : Bool :=
  allBelow n (fun i => fld n c i i == 2 && allBelow i (fun j => fld n c i j + fld n c j i == 4))

/-- Entry `(i, j)` of `μ_k (dec c)` equals entry `(p i, p j)` of `dec c'` (natural-number form:
`[b]₊ = f − 2`, `[−b]₊ = 2 − f` with truncated subtraction, `f = b + 2`). -/
def entryOK (n c k c' p i j : ℕ) : Bool :=
  if i = k ∨ j = k then fld n c i j + fld n c' (pE p i) (pE p j) == 4
  else fld n c i j + (fld n c i k - 2) * (fld n c k j - 2) ==
    fld n c' (pE p i) (pE p j) + (2 - fld n c i k) * (2 - fld n c k j)

/-- The mutation equation for one edge (entries above the diagonal; skewness gives the rest). -/
def edgeOK (n c k c' p : ℕ) : Bool :=
  permOK n p && allBelow n (fun j => allBelow j (fun i => entryOK n c k c' p i j))

/-! ### Trees -/

/-- Certificate trees: nodes carry a code and, for `k = 0, 1, …`, either a direct entry `(c', p)` with
`μ_k (dec c) = relabel p (dec c')`, or an implied entry `(c', 2^(8n) + k')` referring to the direct entry `k'`
of the node `c'` (the reverse of that mutation edge). -/
inductive T
  | leaf
  | node (l : T) (c : ℕ) (es : List (ℕ × ℕ)) (r : T)

/-- Membership by search. -/
def mem : T → ℕ → Bool
  | .leaf, _ => false
  | .node l c _ r, x => if x < c then mem l x else if c < x then mem r x else true

/-- Lookup by search. -/
def find : T → ℕ → Option (List (ℕ × ℕ))
  | .leaf, _ => none
  | .node l c es r, x => if x < c then find l x else if c < x then find r x else some es

/-- Nodes of a tree. -/
def nodes : T → Set (ℕ × List (ℕ × ℕ))
  | .leaf => ∅
  | .node l c es r => nodes l ∪ {(c, es)} ∪ nodes r

/-- Codes of a tree. -/
def codes (t : T) : Set ℕ := Prod.fst '' nodes t

lemma mem_sound : ∀ (t : T) (x : ℕ), mem t x = true → x ∈ codes t
  | .leaf, x, h => by simp [mem] at h
  | .node l c es r, x, h => by
    simp only [mem] at h
    split_ifs at h with h1 h2
    · obtain ⟨q, hq, rfl⟩ := mem_sound l _ h; exact ⟨q, Or.inl (Or.inl hq), rfl⟩
    · obtain ⟨q, hq, rfl⟩ := mem_sound r _ h; exact ⟨q, Or.inr hq, rfl⟩
    · exact ⟨(c, es), Or.inl (Or.inr rfl), by simp only; omega⟩

lemma find_sound : ∀ (t : T) (x : ℕ) (es : List (ℕ × ℕ)), find t x = some es → (x, es) ∈ nodes t
  | .leaf, x, es, h => by simp [find] at h
  | .node l c es0 r, x, es, h => by
    simp only [find] at h
    split_ifs at h with h1 h2
    · exact Or.inl (Or.inl (find_sound l x es h))
    · exact Or.inr (find_sound r x es h)
    · cases h; have : x = c := by omega
      subst this; exact Or.inl (Or.inr rfl)

/-- The flag of implied entries. -/
def flag (n : ℕ) : ℕ := 1 <<< (8 * n)

/-- A direct entry. -/
def directOK (n : ℕ) (full : T) (c k c' p : ℕ) : Bool := mem full c' && edgeOK n c k c' p

/-- An implied entry: the direct entry `p &&& 15` of the node `c'` is a mutation edge back to `c`. -/
def impliedOK (n : ℕ) (full : T) (c k c' p : ℕ) : Bool :=
  match find full c' with
  | some es' => match es'[p &&& 15]? with
    | some (c'', p') => (c'' == c) && (p' >>> (8 * n) == 0) && (pE p' (p &&& 15) == k) && decide (p &&& 15 < n)
    | none => false
  | none => false

lemma impliedOK_sound {n : ℕ} {full : T} {c k c' p : ℕ} (h : impliedOK n full c k c' p = true) :
    ∃ es' p', find full c' = some es' ∧ es'[p &&& 15]? = some (c, p') ∧ (p' >>> (8 * n) == 0) = true ∧
      pE p' (p &&& 15) = k ∧ p &&& 15 < n := by
  unfold impliedOK at h
  split at h
  · rename_i es' hf
    split at h
    · rename_i c'' p' he'
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, hd⟩, hk⟩, hlt⟩ := h
      exact ⟨es', p', hf, he', by simp [hd], hk, hlt⟩
    · simp at h
  · simp at h

/-- All edges of a node. -/
def nodeOK (n : ℕ) (full : T) (c : ℕ) (es : List (ℕ × ℕ)) : Bool :=
  skewOK n c && es.length == n && allBelow n (fun k => match es[k]? with
    | some (c', p) => if p >>> (8 * n) == 0 then directOK n full c k c' p else impliedOK n full c k c' p
    | none => false)

/-- The checker. -/
def checkTree (n : ℕ) (full : T) : T → Bool
  | .leaf => true
  | .node l c es r => nodeOK n full c es && checkTree n full l && checkTree n full r

lemma nodes_ok (n : ℕ) (full : T) : ∀ t : T, checkTree n full t = true →
    ∀ q ∈ nodes t, nodeOK n full q.1 q.2 = true
  | .leaf, _, q, hq => by simp [nodes] at hq
  | .node l c es r, h, q, hq => by
    simp only [checkTree, Bool.and_eq_true] at h
    obtain ⟨⟨h0, hl⟩, hr⟩ := h
    simp only [nodes, Set.mem_union, Set.mem_singleton_iff] at hq
    rcases hq with (hq | rfl) | hq
    · exact nodes_ok n full l hl q hq
    · exact h0
    · exact nodes_ok n full r hr q hq

lemma nodes_finite : ∀ t : T, (nodes t).Finite
  | .leaf => Set.finite_empty
  | .node l _ _ r => ((nodes_finite l).union (Set.finite_singleton _)).union (nodes_finite r)

lemma codes_finite (t : T) : (codes t).Finite := (nodes_finite t).image _

/-! ### Soundness -/

/-- The permutation encoded by `p`. -/
noncomputable def perm {n p : ℕ} (h : permOK n p = true) : Equiv.Perm (Fin n) := by
  simp only [permOK, allBelow_iff, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Equiv.ofBijective (fun a => ⟨pE p a.1, (h a.1 a.2).1⟩) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => ?_, rfl⟩
  have h1 := (h a.1 a.2).2; have h2 := (h b.1 b.2).2
  simp only [Fin.mk.injEq] at hab
  rw [hab] at h1
  exact Fin.ext (h1.symm.trans h2)

lemma perm_apply {n p : ℕ} (h : permOK n p = true) (a : Fin n) : (perm h a).1 = pE p a.1 := rfl

lemma skew_dec {n c : ℕ} (h : skewOK n c = true) : IsSkew (dec n c) := by
  intro i j
  simp only [skewOK, allBelow_iff, Bool.and_eq_true, beq_iff_eq] at h
  simp only [dec, ent]
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · have := (h j.1 j.2).2 i.1 hij; push_cast [← this]; omega
  · have e : i = j := Fin.ext hij
    subst e; have := (h i.1 i.2).1; rw [this]; norm_num
  · have := (h i.1 i.2).2 j.1 hij; push_cast [← this]; omega

lemma pos_fld (x : ℕ) : pos ((x : ℤ) - 2) = ((x - 2 : ℕ) : ℤ) := by
  unfold pos; omega

lemma pos_neg_fld (x : ℕ) : pos (-((x : ℤ) - 2)) = ((2 - x : ℕ) : ℤ) := by
  unfold pos; omega

lemma entry_sound {n c k c' p i j : ℕ} (h : entryOK n c k c' p i j = true) :
    (if i = k ∨ j = k then -ent n c i j else
      ent n c i j + pos (ent n c i k) * pos (ent n c k j) - pos (-ent n c i k) * pos (-ent n c k j)) =
      ent n c' (pE p i) (pE p j) := by
  unfold entryOK at h
  split_ifs at h ⊢ with hk
  · simp only [beq_iff_eq] at h
    simp only [ent]; omega
  · simp only [beq_iff_eq] at h
    simp only [ent, pos_fld, pos_neg_fld]
    have h' := congrArg (fun x : ℕ => (x : ℤ)) h
    push_cast at h'
    linarith

lemma edge_sound {n c k c' p : ℕ} (hk : k < n) (hc : skewOK n c = true) (hc' : skewOK n c' = true)
    (h : edgeOK n c k c' p = true) :
    ∃ hp : permOK n p = true, mutate ⟨k, hk⟩ (dec n c) = relabel (perm hp) (dec n c') := by
  simp only [edgeOK, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  have hA := mutate_isSkew (k := ⟨k, hk⟩) (skew_dec hc)
  have hB : IsSkew (relabel (perm h.1) (dec n c')) := fun i j => skew_dec hc' _ _
  have up : ∀ i j : Fin n, i.1 < j.1 → mutate ⟨k, hk⟩ (dec n c) i j = relabel (perm h.1) (dec n c') i j := by
    intro i j hij
    have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h.2 j.1 j.2) i.1 hij
    rw [relabel_apply, dec, perm_apply, perm_apply, ← entry_sound this]
    simp only [mutate, dec, Fin.ext_iff]
  funext i j
  rcases lt_trichotomy i.1 j.1 with hij | hij | hij
  · exact up i j hij
  · have e : i = j := Fin.ext hij
    subst e
    have h1 := hA i i; have h2 := hB i i
    omega
  · rw [hA, hB, up j i hij]

lemma all_skew {n : ℕ} {full : T} (hfull : checkTree n full full = true) {c : ℕ} (hc : c ∈ codes full) :
    skewOK n c = true := by
  obtain ⟨q, hq, rfl⟩ := hc
  have := nodes_ok n full full hfull q hq
  simp only [nodeOK, Bool.and_eq_true] at this
  exact this.1.1

lemma direct_sound {n : ℕ} {full : T} (hfull : checkTree n full full = true) {c : ℕ} {es : List (ℕ × ℕ)}
    (hn : (c, es) ∈ nodes full) {k : Fin n} {c' p : ℕ} (he : es[k.1]? = some (c', p))
    (hd : (p >>> (8 * n) == 0) = true) :
    c' ∈ codes full ∧ ∃ hp : permOK n p = true, mutate k (dec n c) = relabel (perm hp) (dec n c') := by
  have h0 := nodes_ok n full full hfull _ hn
  simp only [nodeOK, Bool.and_eq_true] at h0
  have hk := (allBelow_iff _ _).1 h0.2 k.1 k.2
  rw [he] at hk
  simp only [hd, if_true, directOK, Bool.and_eq_true] at hk
  have hc' := mem_sound full c' hk.1
  have hc : c ∈ codes full := ⟨_, hn, rfl⟩
  exact ⟨hc', edge_sound k.2 (all_skew hfull hc) (all_skew hfull hc') hk.2⟩

lemma edge_any {n : ℕ} {full : T} (hfull : checkTree n full full = true) {c : ℕ} {es : List (ℕ × ℕ)}
    (hn : (c, es) ∈ nodes full) (k : Fin n) :
    ∃ c' ∈ codes full, ∃ π : Equiv.Perm (Fin n), mutate k (dec n c) = relabel π (dec n c') := by
  have h0 := nodes_ok n full full hfull _ hn
  simp only [nodeOK, Bool.and_eq_true] at h0
  have hk := (allBelow_iff _ _).1 h0.2 k.1 k.2
  cases he : es[k.1]? with
  | none => rw [he] at hk; simp at hk
  | some e =>
    obtain ⟨c', p⟩ := e
    by_cases hd : (p >>> (8 * n) == 0) = true
    · obtain ⟨hc', hp, heq⟩ := direct_sound hfull hn he hd
      exact ⟨c', hc', perm hp, heq⟩
    · rw [he] at hk
      simp only [hd] at hk
      obtain ⟨es', p', hf, he', hd', hk0, hlt⟩ := impliedOK_sound (by simpa using hk)
      have hn' := find_sound full c' es' hf
      obtain ⟨-, hp', heq'⟩ := direct_sound hfull hn' (k := ⟨p &&& 15, hlt⟩) he' hd'
      refine ⟨c', ⟨_, hn', rfl⟩, (perm hp').symm, ?_⟩
      set σ := perm hp'
      have hσ : σ ⟨p &&& 15, hlt⟩ = k := Fin.ext (by rw [perm_apply]; exact hk0)
      have h1 := relabel_mutate σ.symm (σ ⟨p &&& 15, hlt⟩) (dec n c')
      rw [Equiv.symm_apply_apply, heq', relabel_symm, hσ] at h1
      rw [h1, mutate_mutate]

/-- Closure of the certified set under mutation sequences. -/
lemma closed_of_check {n : ℕ} {full : T} (h : checkTree n full full = true) (ks : List (Fin n)) :
    ∀ c ∈ codes full, ∀ π : Equiv.Perm (Fin n), ∃ c' ∈ codes full, ∃ π' : Equiv.Perm (Fin n),
      mutateSeq ks (relabel π (dec n c)) = relabel π' (dec n c') := by
  induction ks with
  | nil => exact fun c hc π => ⟨c, hc, π, rfl⟩
  | cons k ks ih =>
    intro c hc π
    obtain ⟨q, hq, hqc⟩ := hc
    have hq' : (c, q.2) ∈ nodes full := by rw [← hqc]; exact hq
    obtain ⟨c1, hc1, σ, hσ⟩ := edge_any h hq' (π k)
    have : mutate k (relabel π (dec n c)) = relabel (π.trans σ) (dec n c1) := by
      rw [← relabel_mutate, hσ, relabel_relabel]
    simp only [mutateSeq, List.foldl_cons]
    have h2 := ih c1 hc1 (π.trans σ)
    simp only [mutateSeq] at h2
    rw [this]; exact h2

/-- **Certified finiteness of a mutation class.** -/
theorem mutFinite_of_check {n : ℕ} {full : T} (h : checkTree n full full = true) {Q : Mat n} {c0 : ℕ}
    (hc0 : mem full c0 = true) {π0 : Equiv.Perm (Fin n)} (hQ : Q = relabel π0 (dec n c0)) : MutFinite Q := by
  have hfin : {M : Mat n | ∃ c ∈ codes full, ∃ π : Equiv.Perm (Fin n), M = relabel π (dec n c)}.Finite := by
    have := ((codes_finite full).prod (Set.finite_univ (α := Equiv.Perm (Fin n)))).image
      (fun q : ℕ × Equiv.Perm (Fin n) => relabel q.2 (dec n q.1))
    refine this.subset ?_
    rintro M ⟨c, hc, π, rfl⟩
    exact ⟨(c, π), ⟨hc, Set.mem_univ _⟩, rfl⟩
  refine hfin.subset ?_
  rintro M ⟨ks, rfl⟩
  obtain ⟨c', hc', π', h'⟩ := closed_of_check h ks c0 (mem_sound full c0 hc0) π0
  exact ⟨c', hc', π', by rw [hQ, ← h']; rfl⟩

lemma relabel_eq_of {n c p : ℕ} (h : permOK n p = true) {Q : Mat n}
    (hQ : ∀ i j : Fin n, Q i j = ent n c (pE p i) (pE p j)) : Q = relabel (perm h) (dec n c) := by
  funext i j
  rw [hQ, relabel_apply]; rfl

/-- A quiver given by weighted arrows `(i, j, w)` (`w` arrows `i → j`). -/
def ofArrows (n : ℕ) (L : List (ℕ × ℕ × ℤ)) : Mat n := fun i j =>
  (L.map fun a => (if a.1 = i.1 ∧ a.2.1 = j.1 then a.2.2 else 0) - (if a.1 = j.1 ∧ a.2.1 = i.1 then a.2.2 else 0)).sum

end QuiverMutation.FeST.Cert
