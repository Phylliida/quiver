import QuiverMutation.ST.HurwitzWords

/-!
# Hurwitz transitivity (milestone M8; Igusa–Schiffler, *Exceptional sequences and clusters*, Thm 1.4)

Let `B` be skew, `S = cartan B` and `c = s_0 s_1 ⋯ s_{n-1}` (`coxeter B`). If `r_0, …, r_{n-1}`
are real roots with `s_{r_0} ⋯ s_{r_{n-1}} = c` (`reflProd`, left to right), then some braid word
takes `(e_0, …, e_{n-1})` to `(±r_0, …, ±r_{n-1})` (`hurwitz_transitive`).

**Conventions.** [IS] write `s_{β_1} ⋯ s_{β_m} = C⁻¹ = s_n ⋯ s_1`; relabelling the simple
reflections `s'_i = s_{n+1-i}` turns this into our `s_{r_0} ⋯ s_{r_{n-1}} = s_0 ⋯ s_{n-1}`, with the
factors in the same order. The projective roots (positive roots sent to negative roots by `c`) are
`q_l = s_{n-1} ⋯ s_{l+1} e_l`, i.e. `prod(A) e_s` for `rword n = [n-1, …, 0] = A ++ s :: C`
(`IsProjAt`); [IS]'s order `p_1, …, p_n` is the order of `rword n`.

**Proof** ([IS, §1.3–1.4], with chosen words instead of reduced expressions):
* a factorization of minimal length has pairwise distinct entries up to sign
  (`IsMinFact.pairwise`);
* greedy projective prefix ([IS, L 1.8]; `main_aux`, by induction on the length of the tail);
* for the tail, a presentation that is minimal in the prefix-lexicographic order of word lengths
  (`exists_prefix_min`); its last root is positive (`sign_of_split`, [IS, L 1.10]) and, if it is
  not projective, [IS, L 1.11–1.12] (`lemma33`) produce a smaller presentation: so the tail is
  empty (`tail_empty`);
* all roots projective forces `m = n` and the sequence `canon` ([IS, Cor 1.9]; `eq_canon`);
* both `(e_i)` and `(r_i)` are minimal factorizations, hence both are Hurwitz equivalent to
  `canon`.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### Definitions -/

/-- The Coxeter element `s_0 s_1 ⋯ s_{n-1}` as a word product. -/
def cox (S : Mat n) : Mat n := Kac.prod S (List.finRange n)

/-- The reversed Coxeter word `[n-1, …, 0]`. -/
def rword (n : ℕ) : List (Fin n) := (List.finRange n).reverse

/-- A factorization of `c` into reflections in real roots. -/
def IsFact (S : Mat n) (l : List (Vec n)) : Prop := (∀ x ∈ l, IsRealRoot S x) ∧ lprod S l = cox S

/-- A factorization of minimal length. -/
def IsMinFact (S : Mat n) (l : List (Vec n)) : Prop :=
  IsFact S l ∧ ∀ l', IsFact S l' → l.length ≤ l'.length

/-- `x = ±q`, `q` a projective root at position `< N` of `rword n`. -/
def IsProjAt (S : Mat n) (N : ℕ) (x : Vec n) : Prop :=
  ∃ (A : List (Fin n)) (s : Fin n) (C : List (Fin n)), rword n = A ++ s :: C ∧ A.length < N ∧
    (x = Kac.prod S A *ᵥ simple s ∨ x = -(Kac.prod S A *ᵥ simple s))

/-- No family Hurwitz equivalent to `l` has an entry `±q` with `q` projective at position `< N`. -/
def NoProj (S : Mat n) (N : ℕ) (l : List (Vec n)) : Prop :=
  ∀ τ, HR S l τ → ∀ x ∈ τ, ¬ IsProjAt S N x

/-- The canonical factorization `(q_{n-1}, q_{n-2}, …, q_0)`. -/
def canon (S : Mat n) : List (Vec n) := presRoots S [] ((rword n).map fun j => ([], j))

lemma coxeter_eq_cox (B : Mat n) : coxeter B = cox (cartan B) := rfl

lemma lprod_ofFn_simple (S : Mat n) : lprod S (List.ofFn simple) = cox S := by
  simp only [lprod, cox, Kac.prod, List.ofFn_eq_map, List.map_map]
  rfl

lemma length_rword (n : ℕ) : (rword n).length = n := by simp [rword]

/-! ### Generic helpers -/

section Generic

variable {S : Mat n}

lemma NoProj.of_HR {N : ℕ} {l l' : List (Vec n)} (h : NoProj S N l) (hl : HR S l l') :
    NoProj S N l' := fun τ hτ => h τ (hl.trans hτ)

/-- Moves on positions `≥ p` are moves on positions `≥ t` for `t ≤ p`. -/
lemma HR_drop_of_le {L L' : List (Vec n)} {p t : ℕ} (ht : t ≤ p) (hp : p ≤ L.length)
    (htake : L.take p = L'.take p) (h : HR S (L.drop p) (L'.drop p)) :
    HR S (L.drop t) (L'.drop t) := by
  have hl : (L.take p).length = p := by simp; omega
  have hl' : (L'.take p).length = p := by rw [← htake, hl]
  have e1 : L.drop t = (L.take p).drop t ++ L.drop p := by
    conv_lhs => rw [← List.take_append_drop p L]
    exact List.drop_append_of_le_length (by omega)
  have e2 : L'.drop t = (L'.take p).drop t ++ L'.drop p := by
    conv_lhs => rw [← List.take_append_drop p L']
    exact List.drop_append_of_le_length (by omega)
  rw [e1, e2, htake]
  exact h.append_left _

lemma HR_take_drop {L L' : List (Vec n)} {p : ℕ} (htake : L.take p = L'.take p)
    (h : HR S (L.drop p) (L'.drop p)) : HR S L L' := by
  rw [← List.take_append_drop p L, ← List.take_append_drop p L', htake]
  exact h.append_left _

/-- A prefix-lexicographically minimal element: equal entries before position `p` force a
weight at position `p` that is not smaller. -/
lemma exists_prefix_min {α : Type*} (f : α → ℕ) :
    ∀ (K : ℕ) (T : Set (List α)), (∀ l ∈ T, l.length = K) → T.Nonempty →
      ∃ l ∈ T, ∀ (Q1 : List α) (e : α) (Q2 : List α) (e' : α) (Q2' : List α),
        l = Q1 ++ e :: Q2 → Q1 ++ e' :: Q2' ∈ T → f e ≤ f e'
  | 0, T, hT, ⟨l, hl⟩ => by
    refine ⟨l, hl, fun Q1 e Q2 _ _ h _ => ?_⟩
    have := hT l hl; rw [h] at this; simp at this
  | K + 1, T, hT, hne => by
    classical
    have hex : ∃ v, ∃ x t, x :: t ∈ T ∧ f x = v := by
      obtain ⟨l, hl⟩ := hne
      obtain ⟨x, t, rfl⟩ : ∃ x t, l = x :: t := by
        cases l with
        | nil => have := hT _ hl; simp at this
        | cons x t => exact ⟨x, t, rfl⟩
      exact ⟨_, x, t, hl, rfl⟩
    obtain ⟨x0, t0, h0, hf0⟩ := Nat.find_spec hex
    set T' : Set (List α) := {t | x0 :: t ∈ T}
    obtain ⟨t1, ht1, hmin⟩ := exists_prefix_min f K T'
      (fun t ht => by have := hT _ ht; simpa using this) ⟨t0, h0⟩
    refine ⟨x0 :: t1, ht1, fun Q1 e Q2 e' Q2' hl hmem => ?_⟩
    cases Q1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      rw [hf0]
      exact Nat.find_min' hex ⟨e', Q2', hmem, rfl⟩
    | cons y Q1 =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      exact hmin Q1 e Q2 e' Q2' hl (by simpa using hmem)

variable (hS : IsCartanLike S)
include hS

lemma norm2_of_realRoot {l : List (Vec n)} (hl : ∀ x ∈ l, IsRealRoot S x) : Norm2 S l :=
  fun x hx => (hl x hx).bil_self hS

/-- [IS, L 1.5]: an equality of products gives a braid move. -/
lemma HR.of_lprod_eq {pre τ : List (Vec n)} {x γ : Vec n} (hpre : Norm2 S pre)
    (hτ : Norm2 S τ) (hx : bil S x x = 2) (hγ : bil S γ γ = 2)
    (h : lprod S (pre ++ γ :: τ) = lprod S (pre ++ τ ++ [x])) : HR S (τ ++ [x]) (γ :: τ) := by
  have h1 := HR.pullFront (S := S) τ x []
  rw [List.append_nil] at h1
  have hn : Norm2 S (τ ++ [x]) := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hτ y hy
    · simp at hy; rw [hy]; exact hx
  have h2 := h1.lprod_eq hS hn
  have hn' := h1.norm2 hS hn
  have hγ' : bil S (lprod S τ *ᵥ x) (lprod S τ *ᵥ x) = 2 := hn' _ (by simp)
  refine h1.trans (HR.of_signEq ?_)
  have e : reflMat S γ = reflMat S (lprod S τ *ᵥ x) := by
    rw [List.append_assoc, lprod_append, lprod_append, h2, lprod_cons, lprod_cons] at h
    have := lprod_cancel_left hpre h
    exact lprod_cancel_right hτ this
  refine List.Forall₂.cons ?_ (SignEq.refl τ)
  rcases eq_or_eq_neg_of_reflMat_eq hγ hγ' e with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

lemma IsFact.of_HR {l l' : List (Vec n)} (h : IsFact S l) (hl : HR S l l') : IsFact S l' :=
  ⟨hl.realRoot hS h.1, (hl.lprod_eq hS (norm2_of_realRoot hS h.1)).symm.trans h.2⟩

lemma IsMinFact.of_HR {l l' : List (Vec n)} (h : IsMinFact S l) (hl : HR S l l') :
    IsMinFact S l' :=
  ⟨h.1.of_HR hS hl, fun l'' h'' => by rw [← hl.length_eq]; exact h.2 l'' h''⟩

/-- Entries of a minimal factorization are pairwise distinct, also up to sign. -/
lemma IsMinFact.pairwise {l : List (Vec n)} (h : IsMinFact S l) :
    l.Pairwise fun x y => x ≠ y ∧ x ≠ -y := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  by_contra hcon
  have hab' : b = a ∨ b = -a := by
    by_cases h1 : a = b
    · exact Or.inl h1.symm
    · right; have : a = -b := by tauto
      rw [this, neg_neg]
  obtain ⟨r1, r2, rfl, ha, hb⟩ := List.cons_sublist_iff.1 hab
  obtain ⟨A, τ0, rfl⟩ := List.append_of_mem ha
  obtain ⟨τ1, C, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 hb)
  -- bring `b` next to `a`
  have hmove := (HR.toFront (S := S) (τ0 ++ τ1) b C).append_left (A ++ [a])
  have e1 : A ++ a :: τ0 ++ (τ1 ++ b :: C) = (A ++ [a]) ++ (τ0 ++ τ1 ++ b :: C) := by simp
  rw [← e1] at hmove
  have hF := h.1.of_HR hS hmove
  set rest := (τ0 ++ τ1).map (reflMat S b *ᵥ ·) ++ C
  have hra : bil S a a = 2 := (h.1.1 a (by simp)).bil_self hS
  have hcancel : reflMat S a * reflMat S b = 1 := by
    rcases hab' with rfl | rfl
    · exact reflMat_mul_self hra
    · rw [reflMat_neg]; exact reflMat_mul_self hra
  have hF' : IsFact S (A ++ rest) := by
    refine ⟨fun x hx => hF.1 x ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · simp [hx]
      · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr hx))
    · have := hF.2
      simp only [List.append_assoc, List.singleton_append, lprod_append, lprod_cons] at this
      rw [← Matrix.mul_assoc (reflMat S a), hcancel, Matrix.one_mul] at this
      rw [lprod_append]; exact this
  have := h.2 _ hF'
  simp only [rest, List.length_append, List.length_map, List.length_cons] at this
  omega

end Generic


/-! ### List helpers -/

section ListHelpers

lemma take_append_cons_of_lt {α : Type*} {Q1 : List α} {e : α} {Q2 : List α} {k : ℕ}
    (h : Q1.length < k) : (Q1 ++ e :: Q2).take k = Q1 ++ e :: Q2.take (k - Q1.length - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, k - Q1.length = d + 1 := ⟨k - Q1.length - 1, by omega⟩
  rw [List.take_append, List.take_of_length_le (by omega), hd, List.take_succ_cons]
  congr 3

lemma mem_drop_of_le {α : Type*} {L1 : List α} {x : α} {L2 : List α} {t : ℕ}
    (ht : t ≤ L1.length) : x ∈ (L1 ++ x :: L2).drop t := by
  rw [List.drop_append_of_le_length ht]; simp

lemma eq_map_of_gaps_nil {n : ℕ} :
    ∀ {P : List (List (Fin n) × Fin n)}, gaps P = [] → P = (fullWord P).map fun j => ([], j)
  | [], _ => rfl
  | (w, j) :: P, h => by
    rw [gaps_cons, List.append_eq_nil_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp only [fullWord_cons, List.nil_append, List.map_cons]
    rw [← eq_map_of_gaps_nil h]

lemma presRoots_split {S : Mat n} (Q1 : List (List (Fin n) × Fin n)) (w : List (Fin n)) (j : Fin n)
    (Q2 : List (List (Fin n) × Fin n)) :
    presRoots S [] (Q1 ++ (w, j) :: Q2) =
      presRoots S [] Q1 ++ (Kac.prod S (fullWord Q1 ++ w) *ᵥ simple j) ::
        presRoots S (fullWord Q1 ++ w ++ [j]) Q2 := by
  rw [presRoots_append, List.nil_append, presRoots_cons]

lemma simple_nonneg (j : Fin n) : Nonneg (simple j) := by
  intro i; simp only [simple, Pi.single_apply]; split_ifs <;> norm_num

end ListHelpers

/-! ### Projective roots, [IS, Cor 1.9], [IS, L 1.10, L 1.12] -/

section Coxeter

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- A positive real root sent by `c` to a vector that is not `≥ 0` is projective. -/
lemma isProjAt_of_not_nonneg_cox {v : Vec n} (hr : IsRealRoot (cartan B) v) (hv : Nonneg v)
    (hc : ¬ Nonneg (cox (cartan B) *ᵥ v)) : IsProjAt (cartan B) n v := by
  have hS := isCartanLike_cartan hB
  obtain ⟨A, s, C, hx, hC⟩ := exists_signChange hB (List.finRange n) hr hv hc
  refine ⟨C.reverse, s, A.reverse, ?_, ?_, Or.inl (prod_reverse_mulVec hS hC)⟩
  · simp [rword, hx]
  · have := congrArg List.length hx
    simp only [List.length_finRange, List.length_append, List.length_cons] at this
    simp only [List.length_reverse]; omega

omit hB in
/-- A letter in a gap of a prefix of `rword n` gives a projective root. -/
lemma isProjAt_of_gap {S : Mat n} {Ppr Q1 Q2 : List (List (Fin n) × Fin n)} {a b : List (Fin n)}
    {s j : Fin n} (hR : fullWord Ppr <+: rword n) (hP : Ppr = Q1 ++ (a ++ s :: b, j) :: Q2)
    {x : Vec n} (hx : x = Kac.prod S (fullWord Q1 ++ a) *ᵥ simple s ∨
      x = -(Kac.prod S (fullWord Q1 ++ a) *ᵥ simple s)) :
    IsProjAt S ((fullWord Q1).length + (a ++ s :: b).length) x := by
  obtain ⟨T, hT⟩ := hR
  refine ⟨fullWord Q1 ++ a, s, b ++ j :: fullWord Q2 ++ T, ?_, ?_, hx⟩
  · rw [← hT, hP, fullWord_append, fullWord_cons]; simp
  · simp

/-- [IS, Cor 1.9]: a factorization by projective roots in the order of `rword n` is `canon`. -/
lemma eq_canon {P : List (List (Fin n) × Fin n)} (hR : fullWord P <+: rword n)
    (hprod : lprod (cartan B) (presRoots (cartan B) [] P) = cox (cartan B)) :
    P = (rword n).map fun j => ([], j) := by
  have hS := isCartanLike_cartan hB
  obtain ⟨T, hT⟩ := hR
  have hA := lprod_presRoots hS [] P
  simp only [List.nil_append] at hA
  rw [hprod] at hA
  have hfin : List.finRange n = T.reverse ++ (fullWord P).reverse := by
    rw [← List.reverse_append, hT, rword, List.reverse_reverse]
  have hcox : cox (cartan B) =
      Kac.prod (cartan B) T.reverse * Kac.prod (cartan B) (fullWord P).reverse := by
    rw [cox, hfin, Kac.prod_append]
  rw [hcox, Matrix.mul_assoc, prod_reverse_mul_prod hS, Matrix.mul_one] at hA
  have h1 : Kac.prod (cartan B) (T.reverse ++ (gaps P).reverse) = 1 := by
    rw [Kac.prod_append, hA, prod_mul_prod_reverse hS]
  have hsub : List.Sublist (T.reverse ++ (gaps P).reverse) (List.finRange n) := by
    rw [hfin]
    exact (gaps_sublist_fullWord P).reverse.append_left _
  have hnil : T.reverse ++ (gaps P).reverse = [] := by
    by_contra hne
    exact prod_ne_one_of_nodup hS (hsub.nodup (List.nodup_finRange n)) hne h1
  simp only [List.append_eq_nil_iff, List.reverse_eq_nil_iff] at hnil
  obtain ⟨rfl, hg⟩ := hnil
  rw [List.append_nil] at hT
  rw [← hT]
  exact eq_map_of_gaps_nil hg

/-- [IS, L 1.10] (core): a presented root that is not positive is `∓` an earlier root, or
`-(w_0 j_0 ⋯ w_{p-1} j_{p-1} a) e_s` for a letter `s` of an earlier or the same gap
`w_p = a ++ s :: b`. -/
lemma sign_of_split {P1 : List (List (Fin n) × Fin n)} {w : List (Fin n)} {j : Fin n}
    (hneg : ¬ Nonneg (Kac.prod (cartan B) (fullWord P1 ++ w) *ᵥ simple j)) :
    (∃ Q1 w' j' Q2, P1 = Q1 ++ (w', j') :: Q2 ∧
      Kac.prod (cartan B) (fullWord Q1 ++ w') *ᵥ simple j' =
        -(Kac.prod (cartan B) (fullWord P1 ++ w) *ᵥ simple j)) ∨
    (∃ Q1 w' j' Q2 a s b, P1 ++ [(w, j)] = Q1 ++ (w', j') :: Q2 ∧ w' = a ++ s :: b ∧
      Kac.prod (cartan B) (fullWord Q1 ++ a) *ᵥ simple s =
        -(Kac.prod (cartan B) (fullWord P1 ++ w) *ᵥ simple j)) := by
  have hS := isCartanLike_cartan hB
  obtain ⟨A, s, C, hX, hC⟩ :=
    exists_signChange hB (fullWord P1 ++ w) (.simple j) (simple_nonneg j) hneg
  have hx : Kac.prod (cartan B) (fullWord P1 ++ w) *ᵥ simple j =
      -(Kac.prod (cartan B) A *ᵥ simple s) := by
    rw [hX, Kac.prod_append, Kac.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, hC,
      show Kac.r (cartan B) s *ᵥ simple s = -simple s from
        reflMat_mulVec_self (bil_simple_simple hS s), mulVec_neg]
  have hfw : fullWord (P1 ++ [(w, j)]) = A ++ s :: (C ++ [j]) := by
    rw [fullWord_append, fullWord_cons, fullWord_nil, ← List.append_assoc, hX]; simp
  obtain ⟨Q1, w', j', Q2, hsplit, hcase⟩ := fullWord_eq_append_cons hfw
  rcases hcase with ⟨a, b, hw', hA⟩ | ⟨hs, hA⟩
  · right
    exact ⟨Q1, w', j', Q2, a, s, b, hsplit, hw', by rw [hx, neg_neg, hA]⟩
  · left
    rcases List.eq_nil_or_concat Q2 with rfl | ⟨Q2', e, rfl⟩
    · exfalso
      obtain ⟨rfl, h2⟩ := List.append_inj' hsplit rfl
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
      obtain ⟨rfl, -⟩ := h2
      have := congrArg List.length hX
      rw [hA] at this
      simp at this
    · have hP1 : P1 = Q1 ++ (w', j') :: Q2' := by
        have : P1 ++ [(w, j)] = (Q1 ++ (w', j') :: Q2') ++ [e] := by
          rw [hsplit, List.concat_eq_append]; simp
        exact (List.append_inj' this rfl).1
      exact ⟨Q1, w', j', Q2', hP1, by rw [hx, neg_neg, hA, hs]⟩

/-- [IS, L 1.11–1.12] (core): if the last presented root `x` has `c x ≥ 0`, a letter `s` of some gap
`w_p = a ++ s :: b` gives a new presentation (`w_p` split into `(a, s), (b, j_p)`, last entry
dropped) of `(β_0, …, β_{p-1}, γ, β_p, …, β_{m-2})`, `γ = (w_0 j_0 ⋯ a) e_s`, with the same
product. -/
lemma lemma33 {PP P0 : List (List (Fin n) × Fin n)} {we : List (Fin n)} {je : Fin n}
    (hPP : PP = P0 ++ [(we, je)])
    (hprod : lprod (cartan B) (presRoots (cartan B) [] PP) = cox (cartan B))
    (hnp : Nonneg (cox (cartan B) *ᵥ (Kac.prod (cartan B) (fullWord P0 ++ we) *ᵥ simple je))) :
    ∃ P1 w j P2 a s b, PP = P1 ++ (w, j) :: P2 ∧ w = a ++ s :: b ∧
      presRoots (cartan B) [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast) =
        presRoots (cartan B) [] P1 ++ (Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s) ::
          (presRoots (cartan B) (fullWord P1) ((w, j) :: P2)).dropLast ∧
      lprod (cartan B) (presRoots (cartan B) [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast)) =
        cox (cartan B) := by
  have hS := isCartanLike_cartan hB
  set S := cartan B
  set x := Kac.prod S (fullWord P0 ++ we) *ᵥ simple je with hxdef
  have hA := lprod_presRoots hS [] PP
  simp only [List.nil_append] at hA
  rw [hprod] at hA
  have hfwPP : fullWord PP = (fullWord P0 ++ we) ++ [je] := by
    rw [hPP, fullWord_append, fullWord_cons, fullWord_nil]; simp
  -- `gaps(PP) e_{je} = -c x`
  have hgx : Kac.prod S (gaps PP) *ᵥ simple je = -(cox S *ᵥ x) := by
    rw [← hA, ← mulVec_mulVec, hfwPP, Kac.prod_concat, ← mulVec_mulVec,
      show Kac.r S je *ᵥ simple je = -simple je from reflMat_mulVec_self (bil_simple_simple hS je),
      mulVec_neg, mulVec_neg]
  have hxr : IsRealRoot S (cox S *ᵥ x) :=
    isRealRoot_prod_mulVec _ (isRealRoot_prod_mulVec _ (.simple je))
  have hneg : ¬ Nonneg (Kac.prod S (gaps PP) *ᵥ simple je) := by
    rw [hgx]
    intro h
    have h0 : cox S *ᵥ x = 0 := funext fun i => le_antisymm (by simpa using h i) (hnp i)
    have := hxr.bil_self hS
    rw [h0] at this; simp [bil] at this
  obtain ⟨A, s, C, hgA, hC⟩ := exists_signChange hB (gaps PP) (.simple je) (simple_nonneg je) hneg
  obtain ⟨P1, w, j, P2, a, b, hsplit, rfl, rfl, rfl⟩ := gaps_eq_append_cons hgA
  refine ⟨P1, a ++ s :: b, j, P2, a, s, b, hsplit, rfl, ?_, ?_⟩
  · -- the roots
    have hne : presRoots S (fullWord P1) ((a ++ s :: b, j) :: P2) ≠ [] := by simp
    have e1 : presRoots S (fullWord P1 ++ a ++ [s]) ((b, j) :: P2) =
        presRoots S (fullWord P1) ((a ++ s :: b, j) :: P2) := by
      simp only [presRoots_cons, List.append_assoc, List.cons_append, List.nil_append]
    have e2 : P1 ++ (a, s) :: ((b, j) :: P2).dropLast =
        (P1 ++ (a, s) :: (b, j) :: P2).dropLast := by
      rw [List.dropLast_append_of_ne_nil (by simp)]; rfl
    rw [e2, presRoots_dropLast, presRoots_split, e1,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_cons_of_ne_nil hne]
  · -- the product
    set PP' := P1 ++ (a, s) :: ((b, j) :: P2).dropLast
    -- the last entry of `P1 ++ (a, s) :: (b, j) :: P2` is `(w'', je)`
    obtain ⟨w'', hlast⟩ : ∃ w'', P1 ++ (a, s) :: (b, j) :: P2 = PP' ++ [(w'', je)] := by
      rcases List.eq_nil_or_concat P2 with rfl | ⟨P2', e, rfl⟩
      · rw [hPP] at hsplit
        obtain ⟨-, h2⟩ := List.append_inj' hsplit rfl
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
        obtain ⟨-, rfl⟩ := h2
        exact ⟨b, by simp [PP']⟩
      · rw [hPP, List.concat_eq_append] at hsplit
        have h3 : P0 ++ [(we, je)] = (P1 ++ (a ++ s :: b, j) :: P2') ++ [e] := by
          rw [hsplit]; simp
        obtain ⟨-, h4⟩ := List.append_inj' h3 rfl
        simp only [List.cons.injEq, and_true] at h4
        subst h4
        refine ⟨we, ?_⟩
        simp only [PP', List.concat_eq_append]
        rw [← List.cons_append (a := (b, j)) (as := P2'), List.dropLast_concat]; simp
    have hfw'' : fullWord (P1 ++ (a, s) :: (b, j) :: P2) = fullWord PP := by
      rw [hsplit]; simp [fullWord_append]
    have hg'' : gaps (P1 ++ (a, s) :: (b, j) :: P2) = gaps P1 ++ a ++ (b ++ gaps P2) := by
      simp [gaps_append]
    rw [hlast] at hfw'' hg''
    rw [fullWord_append, fullWord_cons, fullWord_nil] at hfw''
    rw [gaps_append, gaps_cons, gaps_nil, List.append_nil] at hg''
    have hconj : Kac.r S s * Kac.prod S (b ++ gaps P2) = Kac.prod S (b ++ gaps P2) * Kac.r S je := by
      have := reflMat_prod_mul hS (b ++ gaps P2) (simple je)
      rwa [hC] at this
    -- `c · fw(PP') · M = gaps(PP') · M` with `M = w'' je`
    have hL : Kac.prod S (fullWord PP) = Kac.prod S (fullWord PP') * Kac.prod S (w'' ++ [je]) := by
      rw [← hfw'', Kac.prod_append]
    have hR : Kac.prod S (gaps PP) = Kac.prod S (gaps PP') * Kac.prod S (w'' ++ [je]) := by
      have e : Kac.prod S (gaps PP) = Kac.prod S (gaps P1 ++ a ++ (b ++ gaps P2)) * Kac.r S je := by
        rw [hgA, Kac.prod_append S (gaps P1 ++ a) (s :: (b ++ gaps P2)), Kac.prod_cons, hconj,
          ← Matrix.mul_assoc, ← Kac.prod_append S (gaps P1 ++ a)]
      rw [e, ← hg'', Kac.prod_append S (gaps PP') w'', Kac.prod_concat S w'' je, Matrix.mul_assoc]
    have key : cox S * Kac.prod S (fullWord PP') * Kac.prod S (w'' ++ [je]) =
        Kac.prod S (gaps PP') * Kac.prod S (w'' ++ [je]) := by
      have h1 : cox S * Kac.prod S (fullWord PP) = Kac.prod S (gaps PP) := hA
      rw [hL, hR] at h1
      rw [Matrix.mul_assoc]; exact h1
    have key2 := prod_cancel_right hS _ key
    have hA' := lprod_presRoots hS [] PP'
    simp only [List.nil_append] at hA'
    rw [← hA'] at key2
    exact (prod_cancel_right hS _ key2).symm

end Coxeter


/-! ### The tail is empty -/

section Main

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- [IS, §1.4, proof of Thm 1.4]: if the prefix `Ppr` is a greedy projective prefix (`hinv`) and the
orbit of the tail contains no projective root at all (`hfin`), then the tail is empty. -/
theorem tail_empty {β : List (Vec n)} (hmin : IsMinFact (cartan B) β)
    {Ppr : List (List (Fin n) × Fin n)}
    (hpre : presRoots (cartan B) [] Ppr = β.take Ppr.length) (hR : fullWord Ppr <+: rword n)
    (hinv : ∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj (cartan B) ((fullWord Q1).length + w.length) (β.drop Q1.length))
    (hfin : NoProj (cartan B) n (β.drop Ppr.length)) : β.length = Ppr.length := by
  have hS := isCartanLike_cartan hB
  set S := cartan B with hSdef
  set k := Ppr.length with hkdef
  set m := β.length with hmdef
  have hk : k ≤ m := by
    have := congrArg List.length hpre
    simp only [length_presRoots, List.length_take] at this
    omega
  by_contra hne
  have hlt : k < m := lt_of_le_of_ne hk (Ne.symm hne)
  let T : Set (List (List (Fin n) × Fin n)) :=
    {PP | PP.take k = Ppr ∧ PP.length = m ∧ HR S (β.drop k) ((presRoots S [] PP).drop k)}
  have hTne : T.Nonempty := by
    obtain ⟨P0, hP0⟩ := exists_presRoots hS (fullWord Ppr) (l := β.drop k)
      (fun x hx => hmin.1.1 x (List.mem_of_mem_drop hx))
    refine ⟨Ppr ++ P0, List.take_left' rfl, ?_, ?_⟩
    · have := congrArg List.length hP0
      simp only [length_presRoots, List.length_drop] at this
      simp only [List.length_append]; omega
    · rw [presRoots_append, List.nil_append, hP0, hpre, List.drop_left' (by simp; omega)]
      exact HR.refl _
  obtain ⟨PP, ⟨hPPk, hPPm, hPPhr⟩, hPPmin⟩ :=
    exists_prefix_min (fun e : List (Fin n) × Fin n => e.1.length) m T (fun l hl => hl.2.1) hTne
  set β' := presRoots S [] PP with hβ'def
  have hβ'len : β'.length = m := by simp [β', hPPm]
  have hβ'take : β.take k = β'.take k := by
    have : β' = presRoots S [] Ppr ++ presRoots S (fullWord Ppr) (PP.drop k) := by
      rw [hβ'def]
      conv_lhs => rw [← List.take_append_drop k PP]
      rw [hPPk, presRoots_append, List.nil_append]
    rw [this, List.take_left' (by simp [k]), hpre]
  have hββ' : HR S β β' := HR_take_drop hβ'take hPPhr
  have hmin' : IsMinFact S β' := hmin.of_HR hS hββ'
  have hpw := hmin'.pairwise hS
  have hreal' : ∀ x ∈ β', IsRealRoot S x := hmin'.1.1
  have hdrop : ∀ t ≤ k, HR S (β.drop t) (β'.drop t) := fun t ht =>
    HR_drop_of_le ht hk hβ'take hPPhr
  have hsplitβ : ∀ Q1 e Q2, PP = Q1 ++ e :: Q2 →
      β'.take Q1.length = presRoots S [] Q1 ∧
        β'.drop Q1.length = presRoots S (fullWord Q1) (e :: Q2) := by
    intro Q1 e Q2 h
    have : β' = presRoots S [] Q1 ++ presRoots S (fullWord Q1) (e :: Q2) := by
      rw [hβ'def, h, presRoots_append, List.nil_append]
    rw [this]
    exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
  -- a presentation that is smaller at a position `≥ k` is impossible
  have key : ∀ Q1 (e : List (Fin n) × Fin n) Q2 e' Q2', PP = Q1 ++ e :: Q2 → k ≤ Q1.length →
      (Q1 ++ e' :: Q2').length = m →
      HR S (β'.drop Q1.length) ((presRoots S [] (Q1 ++ e' :: Q2')).drop Q1.length) →
      e.1.length ≤ e'.1.length := by
    intro Q1 e Q2 e' Q2' hPP hkQ hlen hhr
    refine hPPmin Q1 e Q2 e' Q2' hPP ⟨?_, hlen, ?_⟩
    · rw [List.take_append_of_le_length hkQ, ← hPPk, hPP, List.take_append_of_le_length hkQ]
    · have hQ1 : Q1.length ≤ β'.length := by
        have := congrArg List.length hPP
        simp only [List.length_append, List.length_cons] at this
        omega
      have htk : β'.take Q1.length = (presRoots S [] (Q1 ++ e' :: Q2')).take Q1.length := by
        rw [(hsplitβ Q1 e Q2 hPP).1, presRoots_append, List.take_left' (by simp)]
      exact hPPhr.trans (HR_drop_of_le hkQ hQ1 htk hhr)
  -- the last root `x`
  obtain ⟨P0, we, je, hPPlast⟩ : ∃ P0 we je, PP = P0 ++ [(we, je)] := by
    rcases List.eq_nil_or_concat PP with h | ⟨P0, ⟨we, je⟩, h⟩
    · exfalso; rw [h] at hPPm; simp at hPPm; omega
    · exact ⟨P0, we, je, by rw [h, List.concat_eq_append]⟩
  have hP0len : P0.length + 1 = m := by rw [← hPPm, hPPlast]; simp
  obtain ⟨x, hxdef⟩ : ∃ x, x = Kac.prod S (fullWord P0 ++ we) *ᵥ simple je := ⟨_, rfl⟩
  have hdropP0 : β'.drop P0.length = [x] := by
    rw [(hsplitβ P0 (we, je) [] hPPlast).2, presRoots_cons, presRoots_nil, hxdef]
  have hxmem : ∀ t ≤ P0.length, x ∈ β'.drop t := by
    intro t ht
    have h1 : (β'.drop t).drop (P0.length - t) = β'.drop P0.length := by
      rw [List.drop_drop]; congr 1; omega
    have h2 : x ∈ (β'.drop t).drop (P0.length - t) := by rw [h1, hdropP0]; simp
    exact List.mem_of_mem_drop h2
  have hxreal : IsRealRoot S x := hxdef ▸ isRealRoot_prod_mulVec _ (.simple je)
  have hxnp : ¬ IsProjAt S n x := hfin _ (hdrop k le_rfl) x (hxmem k (by omega))
  -- [IS, L 1.10]: `x` is positive
  have hxpos : Nonneg x := by
    by_contra hneg
    rw [hxdef] at hneg
    rcases sign_of_split hB hneg with ⟨Q1, w', j', Q2, hP0, hy⟩ |
        ⟨Q1, w', j', Q2, a, s, b, hP0, hw', hy⟩
    · -- an earlier root equals `-x`
      rw [← hxdef] at hy
      subst hP0
      have hβ'eq : β' = presRoots S [] Q1 ++ (Kac.prod S (fullWord Q1 ++ w') *ᵥ simple j') ::
          (presRoots S (fullWord Q1 ++ w' ++ [j']) Q2 ++ [x]) := by
        rw [hβ'def, hPPlast, List.append_assoc, List.cons_append, presRoots_split,
          presRoots_append, presRoots_cons, presRoots_nil, hxdef]
        simp [fullWord_append, List.append_assoc]
      rw [hβ'eq] at hpw
      have := (List.pairwise_cons.1 (List.pairwise_append.1 hpw).2.1).1 x (by simp)
      exact this.2 hy
    · -- a letter in a gap
      rw [← hxdef] at hy
      have hPPQ : PP = Q1 ++ (w', j') :: Q2 := hPPlast.trans hP0
      have hle : Q1.length ≤ P0.length := by
        have := congrArg List.length hP0
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        omega
      by_cases hpk : Q1.length < k
      · have hPpr : Ppr = Q1 ++ (w', j') :: Q2.take (k - Q1.length - 1) := by
          rw [← hPPk, hPPQ, take_append_cons_of_lt hpk]
        have hno := hinv Q1 w' j' _ hPpr
        subst hw'
        have hproj := isProjAt_of_gap (S := S) hR hPpr (x := x) (Or.inr (by rw [hy, neg_neg]))
        exact hno _ (hdrop _ hpk.le) x (hxmem _ hle) hproj
      · have hd := (hsplitβ Q1 (w', j') Q2 hPPQ).2
        have hxin : x ∈ presRoots S (fullWord Q1) ((w', j') :: Q2) := hd ▸ hxmem _ hle
        obtain ⟨τ, C, hτC⟩ := List.append_of_mem hxin
        have hmove := HR.toFront (S := S) τ x C
        have hsub : ∀ z ∈ τ ++ x :: C, IsRealRoot S z := by
          intro z hz
          rw [← hτC, ← hd] at hz
          exact hreal' z (List.mem_of_mem_drop hz)
        have hrest : ∀ y ∈ τ.map (reflMat S x *ᵥ ·) ++ C, IsRealRoot S y := fun y hy' =>
          hmove.realRoot hS hsub y (List.mem_cons_of_mem _ hy')
        obtain ⟨Pr, hPr⟩ := exists_presRoots hS (fullWord Q1 ++ a ++ [s]) hrest
        have hroots' : (presRoots S [] (Q1 ++ (a, s) :: Pr)).drop Q1.length =
            -x :: (τ.map (reflMat S x *ᵥ ·) ++ C) := by
          rw [presRoots_split, List.drop_left' (by simp), hPr, hy]
        have hhr : HR S (β'.drop Q1.length)
            ((presRoots S [] (Q1 ++ (a, s) :: Pr)).drop Q1.length) := by
          rw [hd, hτC, hroots']
          exact hmove.trans (HR.of_signEq (SignEq.cons_neg _ _))
        have hlen : (Q1 ++ (a, s) :: Pr).length = m := by
          have h1 := congrArg List.length hPr
          have h2 := congrArg List.length hτC
          have h3 := congrArg List.length hPPQ
          simp only [length_presRoots, List.length_append, List.length_map, List.length_cons]
            at h1 h2 h3
          simp only [List.length_append, List.length_cons]
          omega
        have := key Q1 (w', j') Q2 (a, s) Pr hPPQ (not_lt.1 hpk) hlen hhr
        simp only [hw', List.length_append, List.length_cons] at this
        omega
  -- [IS, L 1.11]: `x` is not projective, so `c x ≥ 0`
  have hcx : Nonneg (cox S *ᵥ x) := by
    by_contra h
    exact hxnp (isProjAt_of_not_nonneg_cox hB hxreal hxpos h)
  -- [IS, L 1.12]
  obtain ⟨P1, w, j, P2, a, s, b, hsplit, hw, hroots, hprod'⟩ :=
    lemma33 hB hPPlast hmin'.1.2 (by rw [← hxdef]; exact hcx)
  set L2 := presRoots S (fullWord P1) ((w, j) :: P2) with hL2def
  have hd2 := hsplitβ P1 (w, j) P2 hsplit
  have hL2ne : L2 ≠ [] := by simp [L2]
  have hβ'eq : β' = presRoots S [] P1 ++ L2 := by
    rw [← List.take_append_drop P1.length β', hd2.1, hd2.2]
  have hreal2 : ∀ z ∈ presRoots S [] P1 ++ L2, IsRealRoot S z := hβ'eq ▸ hreal'
  have hγreal : IsRealRoot S (Kac.prod S (fullWord P1 ++ a) *ᵥ simple s) :=
    isRealRoot_prod_mulVec _ (.simple s)
  have hL2split := (List.dropLast_append_getLast hL2ne).symm
  have hGE0 : HR S L2 ((Kac.prod S (fullWord P1 ++ a) *ᵥ simple s) :: L2.dropLast) := by
    have h := HR.of_lprod_eq hS (pre := presRoots S [] P1) (τ := L2.dropLast)
      (x := L2.getLast hL2ne) (γ := Kac.prod S (fullWord P1 ++ a) *ᵥ simple s)
      (norm2_of_realRoot hS fun z hz => hreal2 z (List.mem_append_left _ hz))
      (norm2_of_realRoot hS fun z hz => hreal2 z
        (List.mem_append_right _ (List.dropLast_subset _ hz)))
      ((hreal2 _ (List.mem_append_right _ (List.getLast_mem hL2ne))).bil_self hS)
      (hγreal.bil_self hS)
      (by rw [← hroots, hprod', List.append_assoc, ← hL2split, ← hβ'eq]; exact hmin'.1.2.symm)
    rwa [← hL2split] at h
  have hGE : HR S (β'.drop P1.length)
      ((presRoots S [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast)).drop P1.length) := by
    rw [hd2.2, hroots, List.drop_left' (by simp)]
    exact hGE0
  by_cases hpk : P1.length < k
  · have hPpr : Ppr = P1 ++ (w, j) :: P2.take (k - P1.length - 1) := by
      rw [← hPPk, hsplit, take_append_cons_of_lt hpk]
    have hno := hinv P1 w j _ hPpr
    subst hw
    have hproj := isProjAt_of_gap (S := S) hR hPpr
      (x := Kac.prod S (fullWord P1 ++ a) *ᵥ simple s) (Or.inl rfl)
    refine hno _ ((hdrop _ hpk.le).trans hGE) _ ?_ hproj
    rw [hroots, List.drop_left' (by simp)]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hlen : (P1 ++ (a, s) :: ((b, j) :: P2).dropLast).length = m := by
      have := congrArg List.length hsplit
      simp only [List.length_append, List.length_cons, List.length_dropLast] at this ⊢
      omega
    have := key P1 (w, j) P2 (a, s) _ hsplit (not_lt.1 hpk) hlen hGE
    simp only [hw, List.length_append, List.length_cons] at this
    omega

end Main


/-! ### The greedy projective prefix and the main theorem -/

section Final

variable {B : Mat n} (hB : IsSkew B)
include hB

/-- If the tail has no projective root in its orbit, the prefix is everything and is `canon`. -/
lemma finish_of_noProj {β : List (Vec n)} (hmin : IsMinFact (cartan B) β)
    {Ppr : List (List (Fin n) × Fin n)}
    (hpre : presRoots (cartan B) [] Ppr = β.take Ppr.length) (hR : fullWord Ppr <+: rword n)
    (hinv : ∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj (cartan B) ((fullWord Q1).length + w.length) (β.drop Q1.length))
    (hF : NoProj (cartan B) n (β.drop Ppr.length)) :
    HR (cartan B) β (canon (cartan B)) ∧ β.length = n := by
  have hlen := tail_empty hB hmin hpre hR hinv hF
  have hβ : β = presRoots (cartan B) [] Ppr := by rw [hpre, ← hlen, List.take_length]
  have hP := eq_canon hB hR (hβ ▸ hmin.1.2)
  refine ⟨?_, ?_⟩
  · rw [hβ, hP]; exact HR.refl _
  · rw [hlen, hP, List.length_map, length_rword]

/-- [IS, L 1.8]: grow the greedy projective prefix (induction on the length `d` of the tail). -/
theorem main_aux : ∀ (d : ℕ) (β : List (Vec n)) (Ppr : List (List (Fin n) × Fin n)),
    β.length = Ppr.length + d → IsMinFact (cartan B) β →
    presRoots (cartan B) [] Ppr = β.take Ppr.length → fullWord Ppr <+: rword n →
    (∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj (cartan B) ((fullWord Q1).length + w.length) (β.drop Q1.length)) →
    HR (cartan B) β (canon (cartan B)) ∧ β.length = n := by
  have hS := isCartanLike_cartan hB
  intro d
  induction d with
  | zero =>
    intro β Ppr hlen hmin hpre hR hinv
    refine finish_of_noProj hB hmin hpre hR hinv ?_
    intro τ hτ x hx
    have h1 := hτ.length_eq
    rw [List.length_drop, hlen, Nat.add_zero, Nat.sub_self] at h1
    rw [List.eq_nil_of_length_eq_zero h1.symm] at hx
    simp at hx
  | succ d ih =>
    intro β Ppr hlen hmin hpre hR hinv
    by_cases hF : NoProj (cartan B) n (β.drop Ppr.length)
    · exact finish_of_noProj hB hmin hpre hR hinv hF
    classical
    set S := cartan B with hSdef
    set k := Ppr.length with hkdef
    have hk : k ≤ β.length := by omega
    have hex : ∃ N, ∃ (τ : List (Vec n)) (x : Vec n) (A : List (Fin n)) (s : Fin n)
        (C : List (Fin n)), HR S (β.drop k) τ ∧ x ∈ τ ∧ rword n = A ++ s :: C ∧ A.length = N ∧
          (x = Kac.prod S A *ᵥ simple s ∨ x = -(Kac.prod S A *ᵥ simple s)) := by
      simp only [NoProj, not_forall, not_not] at hF
      obtain ⟨τ, hτ, x, hx, A, s, C, hRA, -, hxe⟩ := hF
      exact ⟨_, τ, x, A, s, C, hτ, hx, hRA, rfl, hxe⟩
    obtain ⟨τ, x, A, s, C, hτ, hx, hRA, hAN, hxe⟩ := Nat.find_spec hex
    have hNmin : NoProj S (Nat.find hex) (β.drop k) := by
      rintro τ' hτ' x' hx' ⟨A', s', C', hR', hlt', hxe'⟩
      exact Nat.find_min hex hlt' ⟨τ', x', A', s', C', hτ', hx', hR', rfl, hxe'⟩
    have hktake : (β.take k).length = k := by simp; omega
    have hβτ : HR S β (β.take k ++ τ) :=
      HR_take_drop (p := k) (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ)
    -- the new projective root comes after the prefix in `rword n`
    have hNk : (fullWord Ppr).length ≤ Nat.find hex := by
      rcases List.eq_nil_or_concat Ppr with h0 | ⟨Q1, ⟨w, j⟩, hPc⟩
      · rw [h0]; simp
      rw [List.concat_eq_append] at hPc
      have hno := hinv Q1 w j [] hPc
      have hkQ : k = Q1.length + 1 := by rw [hkdef, hPc]; simp
      set y := Kac.prod S (fullWord Q1 ++ w) *ᵥ simple j with hydef
      have htk : β.take k = presRoots S [] Q1 ++ [y] := by
        rw [← hpre, hPc, presRoots_append, List.nil_append, presRoots_cons, presRoots_nil]
      have hy : β.drop Q1.length = y :: β.drop k := by
        have e1 : β.drop Q1.length = (β.take k).drop Q1.length ++ β.drop k := by
          conv_lhs => rw [← List.take_append_drop k β]
          exact List.drop_append_of_le_length (by simp; omega)
        rw [e1, htk, List.drop_left' (by simp)]; rfl
      have hyτ : HR S (β.drop Q1.length) (y :: τ) := by rw [hy]; exact hτ.cons y
      have hfw : (fullWord Ppr).length = (fullWord Q1).length + w.length + 1 := by
        rw [hPc]
        simp only [fullWord_append, fullWord_cons, fullWord_nil, List.length_append,
          List.length_cons, List.length_nil]
        omega
      have hge : (fullWord Q1).length + w.length ≤ Nat.find hex := by
        by_contra hlt
        rw [not_le] at hlt
        exact hno _ hyτ x (List.mem_cons_of_mem _ hx) ⟨A, s, C, hRA, by omega, hxe⟩
      have hne : Nat.find hex ≠ (fullWord Q1).length + w.length := by
        intro hN
        obtain ⟨T, hT⟩ := hR
        rw [hPc, fullWord_append, fullWord_cons, fullWord_nil] at hT
        have hT' : (fullWord Q1 ++ w) ++ j :: T = A ++ s :: C := by
          rw [← hRA, ← hT]; simp
        obtain ⟨hA, hsC⟩ := List.append_inj hT' (by simp; omega)
        simp only [List.cons.injEq] at hsC
        obtain ⟨rfl, -⟩ := hsC
        have hpw := (hmin.of_HR hS hβτ).pairwise hS
        have := (List.pairwise_append.1 hpw).2.2 y (by rw [htk]; simp) x hx
        rcases hxe with h | h
        · exact this.1 (by rw [h, ← hA])
        · exact this.2 (by rw [h, ← hA, neg_neg])
      omega
    obtain ⟨wn, hwn⟩ := List.prefix_of_prefix_length_le hR ⟨s :: C, hRA.symm⟩ (by omega)
    obtain ⟨τ1, τ2, hτ12⟩ := List.append_of_mem hx
    have hττ'' : HR S τ (Kac.prod S A *ᵥ simple s :: (τ1.map (reflMat S x *ᵥ ·) ++ τ2)) := by
      rw [hτ12]
      refine (HR.toFront τ1 x τ2).trans (HR.of_signEq ?_)
      rcases hxe with h | h
      · rw [← h]; exact SignEq.refl _
      · refine List.Forall₂.cons (Or.inr ?_) (SignEq.refl _)
        rw [h, neg_neg]
    set τ'' := Kac.prod S A *ᵥ simple s :: (τ1.map (reflMat S x *ᵥ ·) ++ τ2) with hτ''def
    have hlenτ : τ''.length = d + 1 := by
      have := (hτ.trans hττ'').length_eq
      simp only [List.length_drop] at this
      omega
    have hββn : HR S β (β.take k ++ τ'') :=
      HR_take_drop (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ.trans hττ'')
    have hdropn : ∀ t ≤ k, HR S (β.drop t) ((β.take k ++ τ'').drop t) := fun t ht =>
      HR_drop_of_le ht hk (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ.trans hττ'')
    have IH := ih (β.take k ++ τ'') (Ppr ++ [(wn, s)])
      (by simp only [List.length_append, List.length_cons, List.length_nil, hktake, hlenτ]; omega)
      (hmin.of_HR hS hββn)
      (by
        have e1 : (β.take k ++ τ'').take (k + 1) = β.take k ++ [Kac.prod S A *ᵥ simple s] := by
          rw [List.take_append, hktake, List.take_of_length_le (l := β.take k) (by omega),
            Nat.add_sub_cancel_left]
          rfl
        rw [presRoots_append, List.nil_append, presRoots_cons, presRoots_nil, hpre, hwn,
          show (Ppr ++ [(wn, s)]).length = k + 1 by simp [k], e1])
      (by
        refine ⟨C, ?_⟩
        rw [hRA, fullWord_append, fullWord_cons, fullWord_nil, ← List.append_assoc, hwn]
        simp)
      (by
        intro Q1 w j Q2 h
        rcases List.eq_nil_or_concat Q2 with rfl | ⟨Q2', e, rfl⟩
        · obtain ⟨rfl, h2⟩ := List.append_inj' h rfl
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h2
          obtain ⟨rfl, rfl⟩ := h2
          have hlA : (fullWord Ppr).length + wn.length = Nat.find hex := by
            rw [← hAN, ← hwn, List.length_append]
          rw [hlA, List.drop_left' hktake]
          exact hNmin.of_HR (hτ.trans hττ'')
        · have h' : Ppr ++ [(wn, s)] = (Q1 ++ (w, j) :: Q2') ++ [e] := by
            rw [h, List.concat_eq_append]; simp
          obtain ⟨hP, -⟩ := List.append_inj' h' rfl
          have hQ1 : Q1.length ≤ k := by rw [hkdef, hP]; simp
          exact (hinv Q1 w j Q2' hP).of_HR (hdropn _ hQ1))
    exact ⟨hββn.trans IH.1, by rw [hββn.length_eq]; exact IH.2⟩

/-- A minimal factorization has length `n` and is Hurwitz equivalent to `canon`. -/
theorem minFact_hr_canon {β : List (Vec n)} (hβ : IsMinFact (cartan B) β) :
    HR (cartan B) β (canon (cartan B)) ∧ β.length = n :=
  main_aux hB β.length β [] (by simp) hβ (by simp) (List.nil_prefix)
    (fun Q1 w j Q2 h => by simp at h)

omit hB in
/-- **Hurwitz transitivity** ([IS, Thm 1.4]): every factorization of the Coxeter element into
reflections in real roots is reached, up to signs, from `(e_0, …, e_{n-1})` by the Hurwitz action. -/
theorem hurwitz_transitive {B0 : Mat n} (hskew : IsSkew B0) (_hup : UpperLabelled B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProd (cartan B0) r = coxeter B0) :
    ∃ w : List (Bool × ℕ), ∀ a,
      hurwitzWord (cartan B0) w simple a = r a ∨ hurwitzWord (cartan B0) w simple a = -r a := by
  classical
  have hS := isCartanLike_cartan hskew
  have hsimple : IsFact (cartan B0) (List.ofFn simple) := by
    refine ⟨fun x hx => ?_, lprod_ofFn_simple _⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact .simple a
  have hexf : ∃ k, ∃ l, IsFact (cartan B0) l ∧ l.length = k := ⟨_, _, hsimple, rfl⟩
  obtain ⟨l0, hl0, hl0len⟩ := Nat.find_spec hexf
  have hmin0 : IsMinFact (cartan B0) l0 :=
    ⟨hl0, fun l' hl' => hl0len ▸ Nat.find_min' hexf ⟨l', hl', rfl⟩⟩
  have hn := (minFact_hr_canon hskew hmin0).2
  have hge : ∀ l', IsFact (cartan B0) l' → n ≤ l'.length := fun l' hl' => by
    have := hmin0.2 l' hl'; omega
  have hrF : IsFact (cartan B0) (List.ofFn r) := by
    refine ⟨fun x hx => ?_, by rw [← reflProd_eq_lprod, hprod, coxeter_eq_cox]⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact hr a
  have hrmin : IsMinFact (cartan B0) (List.ofFn r) :=
    ⟨hrF, fun l' hl' => by simpa using hge l' hl'⟩
  have hsmin : IsMinFact (cartan B0) (List.ofFn simple) :=
    ⟨hsimple, fun l' hl' => by simpa using hge l' hl'⟩
  have h1 := (minFact_hr_canon hskew hrmin).1
  have h2 := (minFact_hr_canon hskew hsmin).1
  obtain ⟨w, hw⟩ := h2.trans (h1.symm hS (norm2_of_realRoot hS hrF.1))
  refine ⟨w, fun a => ?_⟩
  rw [← ofFn_hurwitzWord] at hw
  have hw' : List.Forall₂ (fun x y => y = x ∨ y = -x)
      (List.ofFn (hurwitzWord (cartan B0) w simple)) (List.ofFn r) := hw
  have := hw'.get (i := a.val) (by simp) (by simp)
  simp only [List.get_eq_getElem, List.getElem_ofFn] at this
  rcases this with h | h
  · exact Or.inl h.symm
  · right; rw [h, neg_neg]

end Final

end QuiverMutation.ST
