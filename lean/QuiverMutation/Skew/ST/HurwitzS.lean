import QuiverMutation.Skew.ST.HurwitzWordsS
import QuiverMutation.ST.Hurwitz

/-!
# Hurwitz transitivity for symmetrizable `B` (species port of `ST/Hurwitz.lean`; Igusa–Schiffler, Thm 1.4)

Species changes: reflections are `reflMatS d B` (coroots); the Hurwitz relation carries real roots (`HR`);
`eq_or_eq_neg_of_reflMatS_eq` (primitivity of real roots) replaces the norm-`2` argument. Headline:
**`hurwitz_transitiveS`**. The original header follows.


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

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym
open QuiverMutation.ST (cox rword IsProjAt canon coxeter_eq_cox length_rword presRoots fullWord gaps
  presRoots_cons gaps_cons isRealRoot_prod_mulVec exists_word_of_isRealRoot exists_prefix_min
  take_append_cons_of_lt mem_drop_of_le eq_map_of_gaps_nil presRoots_split simple_nonneg isProjAt_of_gap
  fullWord_cons presRoots_append fullWord_append gaps_append presRoots_dropLast gaps_sublist_fullWord
  isRealRoot_presRoots gaps_eq_append_cons fullWord_eq_append_cons flatten_eq_append_cons
  prod_mulVec_apply_of_not_mem presRoots_nil fullWord_nil length_presRoots gaps_nil)

variable {n : ℕ}

/-! ### Definitions -/

/-- A factorization of `c` into reflections in real roots. -/
def IsFact (d : Fin n → ℤ) (B : Mat n) (l : List (Vec n)) : Prop := (∀ x ∈ l, IsRealRoot (cartan B) x) ∧ lprod d B l = cox (cartan B)

/-- A factorization of minimal length. -/
def IsMinFact (d : Fin n → ℤ) (B : Mat n) (l : List (Vec n)) : Prop :=
  IsFact d B l ∧ ∀ l', IsFact d B l' → l.length ≤ l'.length

/-- No family Hurwitz equivalent to `l` has an entry `±q` with `q` projective at position `< N`. -/
def NoProj (d : Fin n → ℤ) (B : Mat n) (N : ℕ) (l : List (Vec n)) : Prop :=
  ∀ τ, HR d B l τ → ∀ x ∈ τ, ¬ IsProjAt (cartan B) N x

lemma lprod_ofFn_simple {d : Fin n → ℤ} {B : Mat n} (hSy : IsSymz d B) : lprod d B (List.ofFn simple) = cox (cartan B) := by
  simp only [lprod, cox, Kac.prod, List.ofFn_eq_map, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => reflMatS_simple hSy a


lemma r_simple_self {B : Mat n} (s : Fin n) : Kac.r (cartan B) s *ᵥ simple s = -simple s := by
  rw [show Kac.r (cartan B) s = rS B s from rfl, rS_mulVec, cartan_mulVec_simple_self]
  ext i; simp [simple, Pi.single_apply]; split_ifs <;> simp

/-! ### Generic helpers -/

section Generic

variable {d : Fin n → ℤ} {B : Mat n}

lemma NoProj.of_HR (hSy : IsSymz d B) {N : ℕ} {l l' : List (Vec n)} (h : NoProj d B N l)
    (hl : HR d B l l') : NoProj d B N l' := fun τ hτ => h τ (hl.trans hSy hτ)

/-- Moves on positions `≥ p` are moves on positions `≥ t` for `t ≤ p`. -/
lemma HR_drop_of_le {L L' : List (Vec n)} (hL : RRt d B L) {p t : ℕ} (ht : t ≤ p) (hp : p ≤ L.length)
    (htake : L.take p = L'.take p) (h : HR d B (L.drop p) (L'.drop p)) :
    HR d B (L.drop t) (L'.drop t) := by
  have hl : (L.take p).length = p := by simp; omega
  have hl' : (L'.take p).length = p := by rw [← htake, hl]
  have e1 : L.drop t = (L.take p).drop t ++ L.drop p := by
    conv_lhs => rw [← List.take_append_drop p L]
    exact List.drop_append_of_le_length (by omega)
  have e2 : L'.drop t = (L'.take p).drop t ++ L'.drop p := by
    conv_lhs => rw [← List.take_append_drop p L']
    exact List.drop_append_of_le_length (by omega)
  have hA : RRt d B ((L.take p).drop t) := fun y hy =>
    hL y (List.mem_of_mem_take (List.mem_of_mem_drop hy))
  rw [e1, e2, ← htake]
  exact h.append_left hA

lemma HR_take_drop {L L' : List (Vec n)} (hL : RRt d B L) {p : ℕ} (htake : L.take p = L'.take p)
    (h : HR d B (L.drop p) (L'.drop p)) : HR d B L L' := by
  rw [← List.take_append_drop p L, ← List.take_append_drop p L', ← htake]
  exact h.append_left fun y hy => hL y (List.mem_of_mem_take hy)

variable (hSy : IsSymz d B)
include hSy

omit hSy in
lemma norm2_of_realRoot {l : List (Vec n)} (hl : ∀ x ∈ l, IsRealRoot (cartan B) x) : RRt d B l := hl

/-- [IS, L 1.5]: an equality of products gives a braid move. -/
lemma HR.of_lprod_eq {pre τ : List (Vec n)} {x γ : Vec n} (hpre : RRt d B pre)
    (hτ : RRt d B τ) (hx : IsRealRoot (cartan B) x) (hγ : IsRealRoot (cartan B) γ)
    (h : lprod d B (pre ++ γ :: τ) = lprod d B (pre ++ τ ++ [x])) : HR d B (τ ++ [x]) (γ :: τ) := by
  have hn : RRt d B (τ ++ [x]) := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hτ y hy
    · simp at hy; rw [hy]; exact hx
  have h1 := HR.pullFront (d := d) (B := B) hSy τ x [] (by simpa using hn)
  rw [List.append_nil] at h1
  have h2 := h1.lprod_eq hSy
  have hn' := h1.rrt hSy
  have hγ' : IsRealRoot (cartan B) (lprod d B τ *ᵥ x) := hn' _ (by simp)
  refine h1.trans hSy (HR.of_signEq hn' ?_)
  have e : reflMatS d B γ = reflMatS d B (lprod d B τ *ᵥ x) := by
    rw [List.append_assoc, lprod_append, lprod_append, h2, lprod_cons, lprod_cons] at h
    have := lprod_cancel_left hSy hpre h
    exact lprod_cancel_right hSy hτ this
  refine List.Forall₂.cons ?_ (SignEq.refl τ)
  rcases eq_or_eq_neg_of_reflMatS_eq hSy hγ hγ' e with h' | h'
  · exact Or.inl h'
  · exact Or.inr h'

lemma IsFact.of_HR {l l' : List (Vec n)} (h : IsFact d B l) (hl : HR d B l l') : IsFact d B l' :=
  ⟨hl.realRoot hSy, (hl.lprod_eq hSy).symm.trans h.2⟩

lemma IsMinFact.of_HR {l l' : List (Vec n)} (h : IsMinFact d B l) (hl : HR d B l l') :
    IsMinFact d B l' :=
  ⟨h.1.of_HR hSy hl, fun l'' h'' => by rw [← hl.length_eq]; exact h.2 l'' h''⟩

/-- Entries of a minimal factorization are pairwise distinct, also up to sign. -/
lemma IsMinFact.pairwise {l : List (Vec n)} (h : IsMinFact d B l) :
    l.Pairwise fun x y => x ≠ y ∧ x ≠ -y := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  by_contra hcon
  have hab' : b = a ∨ b = -a := by
    by_cases h1 : a = b
    · exact Or.inl h1.symm
    · right; have : a = -b := by tauto
      rw [this, neg_neg]
  have hl := h.1.1
  obtain ⟨r1, r2, rfl, ha, hb⟩ := List.cons_sublist_iff.1 hab
  obtain ⟨A, τ0, rfl⟩ := List.append_of_mem ha
  obtain ⟨τ1, C, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 hb)
  -- bring `b` next to `a`
  have hA : RRt d B (A ++ [a]) := fun y hy => hl y (by
    rcases List.mem_append.1 hy with hy | hy
    · simp [hy]
    · simp at hy; simp [hy])
  have hT : RRt d B (τ0 ++ τ1 ++ b :: C) := fun y hy => hl y (by
    simp only [List.mem_append, List.mem_cons] at hy ⊢; tauto)
  have hmove := (HR.toFront (d := d) (B := B) hSy (τ0 ++ τ1) b C hT).append_left hA
  have e1 : A ++ a :: τ0 ++ (τ1 ++ b :: C) = (A ++ [a]) ++ (τ0 ++ τ1 ++ b :: C) := by simp
  rw [← e1] at hmove
  have hF := h.1.of_HR hSy hmove
  set rest := (τ0 ++ τ1).map (reflMatS d B b *ᵥ ·) ++ C
  have hra : IsRealRoot (cartan B) a := hl a (by simp)
  have hcancel : reflMatS d B a * reflMatS d B b = 1 := by
    rcases hab' with rfl | rfl
    · exact reflMatS_mul_self hSy hra
    · rw [reflMatS_neg hSy hra]; exact reflMatS_mul_self hSy hra
  have hF' : IsFact d B (A ++ rest) := by
    refine ⟨fun x hx => hF.1 x ?_, ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · simp [hx]
      · simp only [List.append_assoc, List.singleton_append, List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (Or.inr hx))
    · have := hF.2
      simp only [List.append_assoc, List.singleton_append, lprod_append, lprod_cons] at this
      rw [← Matrix.mul_assoc (reflMatS d B a), hcancel, Matrix.one_mul] at this
      rw [lprod_append]; exact this
  have := h.2 _ hF'
  simp only [rest, List.length_append, List.length_map, List.length_cons] at this
  omega

end Generic



/-! ### Projective roots, [IS, Cor 1.9], [IS, L 1.10, L 1.12] -/

section Coxeter

variable {d : Fin n → ℤ} {B : Mat n} (hSy : IsSymz d B)
include hSy

/-- A positive real root sent by `c` to a vector that is not `≥ 0` is projective. -/
lemma isProjAt_of_not_nonneg_cox {v : Vec n} (hr : IsRealRoot (cartan B) v) (hv : Nonneg v)
    (hc : ¬ Nonneg (cox (cartan B) *ᵥ v)) : IsProjAt (cartan B) n v := by
  obtain ⟨A, s, C, hx, hC⟩ := exists_signChangeS hSy (List.finRange n) hr hv hc
  refine ⟨C.reverse, s, A.reverse, ?_, ?_, Or.inl (prod_reverse_mulVecS hC)⟩
  · simp [rword, hx]
  · have := congrArg List.length hx
    simp only [List.length_finRange, List.length_append, List.length_cons] at this
    simp only [List.length_reverse]; omega

/-- [IS, Cor 1.9]: a factorization by projective roots in the order of `rword n` is `canon`. -/
lemma eq_canon {P : List (List (Fin n) × Fin n)} (hR : fullWord P <+: rword n)
    (hprod : lprod d B (presRoots (cartan B) [] P) = cox (cartan B)) :
    P = (rword n).map fun j => ([], j) := by
  obtain ⟨T, hT⟩ := hR
  have hA := lprod_presRootsS hSy [] P
  simp only [List.nil_append] at hA
  rw [hprod] at hA
  have hfin : List.finRange n = T.reverse ++ (fullWord P).reverse := by
    rw [← List.reverse_append, hT, rword, List.reverse_reverse]
  have hcox : cox (cartan B) =
      Kac.prod (cartan B) T.reverse * Kac.prod (cartan B) (fullWord P).reverse := by
    rw [cox, hfin, Kac.prod_append]
  rw [hcox, Matrix.mul_assoc, prod_reverse_mul_prodS, Matrix.mul_one] at hA
  have h1 : Kac.prod (cartan B) (T.reverse ++ (gaps P).reverse) = 1 := by
    rw [Kac.prod_append, hA, prod_mul_prod_reverseS]
  have hsub : List.Sublist (T.reverse ++ (gaps P).reverse) (List.finRange n) := by
    rw [hfin]
    exact (gaps_sublist_fullWord P).reverse.append_left _
  have hnil : T.reverse ++ (gaps P).reverse = [] := by
    by_contra hne
    exact prod_ne_one_of_nodupS (hsub.nodup (List.nodup_finRange n)) hne h1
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
  obtain ⟨A, s, C, hX, hC⟩ :=
    exists_signChangeS hSy (fullWord P1 ++ w) (.simple j) (simple_nonneg j) hneg
  have hx : Kac.prod (cartan B) (fullWord P1 ++ w) *ᵥ simple j =
      -(Kac.prod (cartan B) A *ᵥ simple s) := by
    rw [hX, Kac.prod_append, Kac.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, hC,
      show Kac.r (cartan B) s *ᵥ simple s = -simple s from
        r_simple_self s, mulVec_neg]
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
    (hprod : lprod d B (presRoots (cartan B) [] PP) = cox (cartan B))
    (hnp : Nonneg (cox (cartan B) *ᵥ (Kac.prod (cartan B) (fullWord P0 ++ we) *ᵥ simple je))) :
    ∃ P1 w j P2 a s b, PP = P1 ++ (w, j) :: P2 ∧ w = a ++ s :: b ∧
      presRoots (cartan B) [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast) =
        presRoots (cartan B) [] P1 ++ (Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s) ::
          (presRoots (cartan B) (fullWord P1) ((w, j) :: P2)).dropLast ∧
      lprod d B (presRoots (cartan B) [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast)) =
        cox (cartan B) := by
  set S := cartan B
  set x := Kac.prod (cartan B) (fullWord P0 ++ we) *ᵥ simple je with hxdef
  have hA := lprod_presRootsS hSy [] PP
  simp only [List.nil_append] at hA
  rw [hprod] at hA
  have hfwPP : fullWord PP = (fullWord P0 ++ we) ++ [je] := by
    rw [hPP, fullWord_append, fullWord_cons, fullWord_nil]; simp
  -- `gaps(PP) e_{je} = -c x`
  have hgx : Kac.prod (cartan B) (gaps PP) *ᵥ simple je = -(cox (cartan B) *ᵥ x) := by
    rw [← hA, ← mulVec_mulVec, hfwPP, Kac.prod_concat, ← mulVec_mulVec,
      show Kac.r (cartan B) je *ᵥ simple je = -simple je from r_simple_self je,
      mulVec_neg, mulVec_neg]
  have hxr : IsRealRoot (cartan B) (cox (cartan B) *ᵥ x) :=
    isRealRoot_prod_mulVec _ (isRealRoot_prod_mulVec _ (.simple je))
  have hneg : ¬ Nonneg (Kac.prod (cartan B) (gaps PP) *ᵥ simple je) := by
    rw [hgx]
    intro h
    have h0 : cox (cartan B) *ᵥ x = 0 := funext fun i => le_antisymm (by simpa using h i) (hnp i)
    exact realRoot_ne_zero hSy hxr h0
  obtain ⟨A, s, C, hgA, hC⟩ := exists_signChangeS hSy (gaps PP) (.simple je) (simple_nonneg je) hneg
  obtain ⟨P1, w, j, P2, a, b, hsplit, rfl, rfl, rfl⟩ := gaps_eq_append_cons hgA
  refine ⟨P1, a ++ s :: b, j, P2, a, s, b, hsplit, rfl, ?_, ?_⟩
  · -- the roots
    have hne : presRoots (cartan B) (fullWord P1) ((a ++ s :: b, j) :: P2) ≠ [] := by simp
    have e1 : presRoots (cartan B) (fullWord P1 ++ a ++ [s]) ((b, j) :: P2) =
        presRoots (cartan B) (fullWord P1) ((a ++ s :: b, j) :: P2) := by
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
    have hconj : Kac.r (cartan B) s * Kac.prod (cartan B) (b ++ gaps P2) = Kac.prod (cartan B) (b ++ gaps P2) * Kac.r (cartan B) je := by
      have := reflMatS_prod_mul hSy (b ++ gaps P2) (IsRealRoot.simple je)
      rw [hC, reflMatS_simple hSy, reflMatS_simple hSy] at this
      exact this
    -- `c · fw(PP') · M = gaps(PP') · M` with `M = w'' je`
    have hL : Kac.prod (cartan B) (fullWord PP) = Kac.prod (cartan B) (fullWord PP') * Kac.prod (cartan B) (w'' ++ [je]) := by
      rw [← hfw'', Kac.prod_append]
    have hR : Kac.prod (cartan B) (gaps PP) = Kac.prod (cartan B) (gaps PP') * Kac.prod (cartan B) (w'' ++ [je]) := by
      have e : Kac.prod (cartan B) (gaps PP) = Kac.prod (cartan B) (gaps P1 ++ a ++ (b ++ gaps P2)) * Kac.r (cartan B) je := by
        rw [hgA, Kac.prod_append S (gaps P1 ++ a) (s :: (b ++ gaps P2)), Kac.prod_cons, hconj,
          ← Matrix.mul_assoc, ← Kac.prod_append S (gaps P1 ++ a)]
      rw [e, ← hg'', Kac.prod_append S (gaps PP') w'', Kac.prod_concat S w'' je, Matrix.mul_assoc]
    have key : cox (cartan B) * Kac.prod (cartan B) (fullWord PP') * Kac.prod (cartan B) (w'' ++ [je]) =
        Kac.prod (cartan B) (gaps PP') * Kac.prod (cartan B) (w'' ++ [je]) := by
      have h1 : cox (cartan B) * Kac.prod (cartan B) (fullWord PP) = Kac.prod (cartan B) (gaps PP) := hA
      rw [hL, hR] at h1
      rw [Matrix.mul_assoc]; exact h1
    have key2 := prod_cancel_rightS _ key
    have hA' := lprod_presRootsS hSy [] PP'
    simp only [List.nil_append] at hA'
    rw [← hA'] at key2
    exact (prod_cancel_rightS _ key2).symm

end Coxeter


/-! ### The tail is empty -/

section Main

variable {d : Fin n → ℤ} {B : Mat n} (hSy : IsSymz d B)
include hSy

/-- [IS, §1.4, proof of Thm 1.4]: if the prefix `Ppr` is a greedy projective prefix (`hinv`) and the
orbit of the tail contains no projective root at all (`hfin`), then the tail is empty. -/
theorem tail_empty {β : List (Vec n)} (hmin : IsMinFact d B β)
    {Ppr : List (List (Fin n) × Fin n)}
    (hpre : presRoots (cartan B) [] Ppr = β.take Ppr.length) (hR : fullWord Ppr <+: rword n)
    (hinv : ∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj d B ((fullWord Q1).length + w.length) (β.drop Q1.length))
    (hfin : NoProj d B n (β.drop Ppr.length)) : β.length = Ppr.length := by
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
    {PP | PP.take k = Ppr ∧ PP.length = m ∧ HR d B (β.drop k) ((presRoots (cartan B) [] PP).drop k)}
  have hTne : T.Nonempty := by
    obtain ⟨P0, hP0⟩ := exists_presRootsS (fullWord Ppr) (l := β.drop k)
      (fun x hx => hmin.1.1 x (List.mem_of_mem_drop hx))
    refine ⟨Ppr ++ P0, List.take_left' rfl, ?_, ?_⟩
    · have := congrArg List.length hP0
      simp only [length_presRoots, List.length_drop] at this
      simp only [List.length_append]; omega
    · rw [presRoots_append, List.nil_append, hP0, hpre, List.drop_left' (by simp; omega)]
      exact HR.refl (fun x hx => hmin.1.1 x (List.mem_of_mem_drop hx))
  obtain ⟨PP, ⟨hPPk, hPPm, hPPhr⟩, hPPmin⟩ :=
    exists_prefix_min (fun e : List (Fin n) × Fin n => e.1.length) m T (fun l hl => hl.2.1) hTne
  set β' := presRoots (cartan B) [] PP with hβ'def
  have hβ'len : β'.length = m := by simp [β', hPPm]
  have hβ'take : β.take k = β'.take k := by
    have : β' = presRoots (cartan B) [] Ppr ++ presRoots (cartan B) (fullWord Ppr) (PP.drop k) := by
      rw [hβ'def]
      conv_lhs => rw [← List.take_append_drop k PP]
      rw [hPPk, presRoots_append, List.nil_append]
    rw [this, List.take_left' (by simp [k]), hpre]
  have hββ' : HR d B β β' := HR_take_drop hmin.1.1 hβ'take hPPhr
  have hmin' : IsMinFact d B β' := hmin.of_HR hSy hββ'
  have hpw := hmin'.pairwise hSy
  have hreal' : ∀ x ∈ β', IsRealRoot (cartan B) x := hmin'.1.1
  have hdrop : ∀ t ≤ k, HR d B (β.drop t) (β'.drop t) := fun t ht =>
    HR_drop_of_le hmin.1.1 ht hk hβ'take hPPhr
  have hsplitβ : ∀ Q1 e Q2, PP = Q1 ++ e :: Q2 →
      β'.take Q1.length = presRoots (cartan B) [] Q1 ∧
        β'.drop Q1.length = presRoots (cartan B) (fullWord Q1) (e :: Q2) := by
    intro Q1 e Q2 h
    have : β' = presRoots (cartan B) [] Q1 ++ presRoots (cartan B) (fullWord Q1) (e :: Q2) := by
      rw [hβ'def, h, presRoots_append, List.nil_append]
    rw [this]
    exact ⟨List.take_left' (by simp), List.drop_left' (by simp)⟩
  -- a presentation that is smaller at a position `≥ k` is impossible
  have key : ∀ Q1 (e : List (Fin n) × Fin n) Q2 e' Q2', PP = Q1 ++ e :: Q2 → k ≤ Q1.length →
      (Q1 ++ e' :: Q2').length = m →
      HR d B (β'.drop Q1.length) ((presRoots (cartan B) [] (Q1 ++ e' :: Q2')).drop Q1.length) →
      e.1.length ≤ e'.1.length := by
    intro Q1 e Q2 e' Q2' hPP hkQ hlen hhr
    refine hPPmin Q1 e Q2 e' Q2' hPP ⟨?_, hlen, ?_⟩
    · rw [List.take_append_of_le_length hkQ, ← hPPk, hPP, List.take_append_of_le_length hkQ]
    · have hQ1 : Q1.length ≤ β'.length := by
        have := congrArg List.length hPP
        simp only [List.length_append, List.length_cons] at this
        omega
      have htk : β'.take Q1.length = (presRoots (cartan B) [] (Q1 ++ e' :: Q2')).take Q1.length := by
        rw [(hsplitβ Q1 e Q2 hPP).1, presRoots_append, List.take_left' (by simp)]
      exact hPPhr.trans hSy (HR_drop_of_le hreal' hkQ hQ1 htk hhr)
  -- the last root `x`
  obtain ⟨P0, we, je, hPPlast⟩ : ∃ P0 we je, PP = P0 ++ [(we, je)] := by
    rcases List.eq_nil_or_concat PP with h | ⟨P0, ⟨we, je⟩, h⟩
    · exfalso; rw [h] at hPPm; simp at hPPm; omega
    · exact ⟨P0, we, je, by rw [h, List.concat_eq_append]⟩
  have hP0len : P0.length + 1 = m := by rw [← hPPm, hPPlast]; simp
  obtain ⟨x, hxdef⟩ : ∃ x, x = Kac.prod (cartan B) (fullWord P0 ++ we) *ᵥ simple je := ⟨_, rfl⟩
  have hdropP0 : β'.drop P0.length = [x] := by
    rw [(hsplitβ P0 (we, je) [] hPPlast).2, presRoots_cons, presRoots_nil, hxdef]
  have hxmem : ∀ t ≤ P0.length, x ∈ β'.drop t := by
    intro t ht
    have h1 : (β'.drop t).drop (P0.length - t) = β'.drop P0.length := by
      rw [List.drop_drop]; congr 1; omega
    have h2 : x ∈ (β'.drop t).drop (P0.length - t) := by rw [h1, hdropP0]; simp
    exact List.mem_of_mem_drop h2
  have hxreal : IsRealRoot (cartan B) x := hxdef ▸ isRealRoot_prod_mulVec _ (.simple je)
  have hxnp : ¬ IsProjAt (cartan B) n x := hfin _ (hdrop k le_rfl) x (hxmem k (by omega))
  -- [IS, L 1.10]: `x` is positive
  have hxpos : Nonneg x := by
    by_contra hneg
    rw [hxdef] at hneg
    rcases sign_of_split hSy hneg with ⟨Q1, w', j', Q2, hP0, hy⟩ |
        ⟨Q1, w', j', Q2, a, s, b, hP0, hw', hy⟩
    · -- an earlier root equals `-x`
      rw [← hxdef] at hy
      subst hP0
      have hβ'eq : β' = presRoots (cartan B) [] Q1 ++ (Kac.prod (cartan B) (fullWord Q1 ++ w') *ᵥ simple j') ::
          (presRoots (cartan B) (fullWord Q1 ++ w' ++ [j']) Q2 ++ [x]) := by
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
        have hproj := isProjAt_of_gap (S := cartan B) hR hPpr (x := x) (Or.inr (by rw [hy, neg_neg]))
        exact hno _ (hdrop _ hpk.le) x (hxmem _ hle) hproj
      · have hd := (hsplitβ Q1 (w', j') Q2 hPPQ).2
        have hxin : x ∈ presRoots (cartan B) (fullWord Q1) ((w', j') :: Q2) := hd ▸ hxmem _ hle
        obtain ⟨τ, C, hτC⟩ := List.append_of_mem hxin
        have hsub : ∀ z ∈ τ ++ x :: C, IsRealRoot (cartan B) z := by
          intro z hz
          rw [← hτC, ← hd] at hz
          exact hreal' z (List.mem_of_mem_drop hz)
        have hmove := HR.toFront hSy τ x C hsub
        have hrest : ∀ y ∈ τ.map (reflMatS d B x *ᵥ ·) ++ C, IsRealRoot (cartan B) y := fun y hy' =>
          hmove.realRoot hSy y (List.mem_cons_of_mem _ hy')
        obtain ⟨Pr, hPr⟩ := exists_presRootsS (fullWord Q1 ++ a ++ [s]) hrest
        have hroots' : (presRoots (cartan B) [] (Q1 ++ (a, s) :: Pr)).drop Q1.length =
            -x :: (τ.map (reflMatS d B x *ᵥ ·) ++ C) := by
          rw [presRoots_split, List.drop_left' (by simp), hPr, hy]
        have hhr : HR d B (β'.drop Q1.length)
            ((presRoots (cartan B) [] (Q1 ++ (a, s) :: Pr)).drop Q1.length) := by
          rw [hd, hτC, hroots']
          exact hmove.trans hSy (HR.of_signEq (hmove.rrt hSy) (SignEq.cons_neg _ _))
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
  have hcx : Nonneg (cox (cartan B) *ᵥ x) := by
    by_contra h
    exact hxnp (isProjAt_of_not_nonneg_cox hSy hxreal hxpos h)
  -- [IS, L 1.12]
  obtain ⟨P1, w, j, P2, a, s, b, hsplit, hw, hroots, hprod'⟩ :=
    lemma33 hSy hPPlast hmin'.1.2 (by rw [← hxdef]; exact hcx)
  set L2 := presRoots (cartan B) (fullWord P1) ((w, j) :: P2) with hL2def
  have hd2 := hsplitβ P1 (w, j) P2 hsplit
  have hL2ne : L2 ≠ [] := by simp [L2]
  have hβ'eq : β' = presRoots (cartan B) [] P1 ++ L2 := by
    rw [← List.take_append_drop P1.length β', hd2.1, hd2.2]
  have hreal2 : ∀ z ∈ presRoots (cartan B) [] P1 ++ L2, IsRealRoot (cartan B) z := hβ'eq ▸ hreal'
  have hγreal : IsRealRoot (cartan B) (Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s) :=
    isRealRoot_prod_mulVec _ (.simple s)
  have hL2split := (List.dropLast_append_getLast hL2ne).symm
  have hGE0 : HR d B L2 ((Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s) :: L2.dropLast) := by
    have h := HR.of_lprod_eq hSy (pre := presRoots (cartan B) [] P1) (τ := L2.dropLast)
      (x := L2.getLast hL2ne) (γ := Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s)
      (fun z hz => hreal2 z (List.mem_append_left _ hz))
      (fun z hz => hreal2 z (List.mem_append_right _ (List.dropLast_subset _ hz)))
      (hreal2 _ (List.mem_append_right _ (List.getLast_mem hL2ne)))
      hγreal
      (by rw [← hroots, hprod', List.append_assoc, ← hL2split, ← hβ'eq]; exact hmin'.1.2.symm)
    rwa [← hL2split] at h
  have hGE : HR d B (β'.drop P1.length)
      ((presRoots (cartan B) [] (P1 ++ (a, s) :: ((b, j) :: P2).dropLast)).drop P1.length) := by
    rw [hd2.2, hroots, List.drop_left' (by simp)]
    exact hGE0
  by_cases hpk : P1.length < k
  · have hPpr : Ppr = P1 ++ (w, j) :: P2.take (k - P1.length - 1) := by
      rw [← hPPk, hsplit, take_append_cons_of_lt hpk]
    have hno := hinv P1 w j _ hPpr
    subst hw
    have hproj := isProjAt_of_gap (S := cartan B) hR hPpr
      (x := Kac.prod (cartan B) (fullWord P1 ++ a) *ᵥ simple s) (Or.inl rfl)
    refine hno _ ((hdrop _ hpk.le).trans hSy hGE) _ ?_ hproj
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

variable {d : Fin n → ℤ} {B : Mat n} (hSy : IsSymz d B)
include hSy

/-- If the tail has no projective root in its orbit, the prefix is everything and is `canon`. -/
lemma finish_of_noProj {β : List (Vec n)} (hmin : IsMinFact d B β)
    {Ppr : List (List (Fin n) × Fin n)}
    (hpre : presRoots (cartan B) [] Ppr = β.take Ppr.length) (hR : fullWord Ppr <+: rword n)
    (hinv : ∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj d B ((fullWord Q1).length + w.length) (β.drop Q1.length))
    (hF : NoProj d B n (β.drop Ppr.length)) :
    HR d B β (canon (cartan B)) ∧ β.length = n := by
  have hlen := tail_empty hSy hmin hpre hR hinv hF
  have hβ : β = presRoots (cartan B) [] Ppr := by rw [hpre, ← hlen, List.take_length]
  have hP := eq_canon hSy hR (hβ ▸ hmin.1.2)
  refine ⟨?_, ?_⟩
  · have hr : RRt d B β := hmin.1.1
    rw [hβ, hP] at hr ⊢; exact HR.refl hr
  · rw [hlen, hP, List.length_map, length_rword]

/-- [IS, L 1.8]: grow the greedy projective prefix (induction on the length `d` of the tail). -/
theorem main_aux : ∀ (dd : ℕ) (β : List (Vec n)) (Ppr : List (List (Fin n) × Fin n)),
    β.length = Ppr.length + dd → IsMinFact d B β →
    presRoots (cartan B) [] Ppr = β.take Ppr.length → fullWord Ppr <+: rword n →
    (∀ Q1 w j Q2, Ppr = Q1 ++ (w, j) :: Q2 →
      NoProj d B ((fullWord Q1).length + w.length) (β.drop Q1.length)) →
    HR d B β (canon (cartan B)) ∧ β.length = n := by
  intro dd
  induction dd with
  | zero =>
    intro β Ppr hlen hmin hpre hR hinv
    refine finish_of_noProj hSy hmin hpre hR hinv ?_
    intro τ hτ x hx
    have h1 := hτ.length_eq
    rw [List.length_drop, hlen, Nat.add_zero, Nat.sub_self] at h1
    rw [List.eq_nil_of_length_eq_zero h1.symm] at hx
    simp at hx
  | succ dd ih =>
    intro β Ppr hlen hmin hpre hR hinv
    by_cases hF : NoProj d B n (β.drop Ppr.length)
    · exact finish_of_noProj hSy hmin hpre hR hinv hF
    classical
    set S := cartan B with hSdef
    set k := Ppr.length with hkdef
    have hk : k ≤ β.length := by omega
    have hex : ∃ N, ∃ (τ : List (Vec n)) (x : Vec n) (A : List (Fin n)) (s : Fin n)
        (C : List (Fin n)), HR d B (β.drop k) τ ∧ x ∈ τ ∧ rword n = A ++ s :: C ∧ A.length = N ∧
          (x = Kac.prod (cartan B) A *ᵥ simple s ∨ x = -(Kac.prod (cartan B) A *ᵥ simple s)) := by
      simp only [NoProj, not_forall, not_not] at hF
      obtain ⟨τ, hτ, x, hx, A, s, C, hRA, -, hxe⟩ := hF
      exact ⟨_, τ, x, A, s, C, hτ, hx, hRA, rfl, hxe⟩
    obtain ⟨τ, x, A, s, C, hτ, hx, hRA, hAN, hxe⟩ := Nat.find_spec hex
    have hNmin : NoProj d B (Nat.find hex) (β.drop k) := by
      rintro τ' hτ' x' hx' ⟨A', s', C', hR', hlt', hxe'⟩
      exact Nat.find_min hex hlt' ⟨τ', x', A', s', C', hτ', hx', hR', rfl, hxe'⟩
    have hktake : (β.take k).length = k := by simp; omega
    have hβτ : HR d B β (β.take k ++ τ) :=
      HR_take_drop hmin.1.1 (p := k) (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ)
    -- the new projective root comes after the prefix in `rword n`
    have hNk : (fullWord Ppr).length ≤ Nat.find hex := by
      rcases List.eq_nil_or_concat Ppr with h0 | ⟨Q1, ⟨w, j⟩, hPc⟩
      · rw [h0]; simp
      rw [List.concat_eq_append] at hPc
      have hno := hinv Q1 w j [] hPc
      have hkQ : k = Q1.length + 1 := by rw [hkdef, hPc]; simp
      set y := Kac.prod (cartan B) (fullWord Q1 ++ w) *ᵥ simple j with hydef
      have htk : β.take k = presRoots (cartan B) [] Q1 ++ [y] := by
        rw [← hpre, hPc, presRoots_append, List.nil_append, presRoots_cons, presRoots_nil]
      have hy : β.drop Q1.length = y :: β.drop k := by
        have e1 : β.drop Q1.length = (β.take k).drop Q1.length ++ β.drop k := by
          conv_lhs => rw [← List.take_append_drop k β]
          exact List.drop_append_of_le_length (by simp; omega)
        rw [e1, htk, List.drop_left' (by simp)]; rfl
      have hyr : IsRealRoot (cartan B) y := hmin.1.1 y (by
        have : y ∈ β.drop Q1.length := by rw [hy]; simp
        exact List.mem_of_mem_drop this)
      have hyτ : HR d B (β.drop Q1.length) (y :: τ) := by rw [hy]; exact hτ.cons hyr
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
        have hpw := (hmin.of_HR hSy hβτ).pairwise hSy
        have := (List.pairwise_append.1 hpw).2.2 y (by rw [htk]; simp) x hx
        rcases hxe with h | h
        · exact this.1 (by rw [h, ← hA])
        · exact this.2 (by rw [h, ← hA, neg_neg])
      omega
    obtain ⟨wn, hwn⟩ := List.prefix_of_prefix_length_le hR ⟨s :: C, hRA.symm⟩ (by omega)
    obtain ⟨τ1, τ2, hτ12⟩ := List.append_of_mem hx
    have hττ'' : HR d B τ (Kac.prod (cartan B) A *ᵥ simple s :: (τ1.map (reflMatS d B x *ᵥ ·) ++ τ2)) := by
      have hτr : RRt d B τ := hτ.rrt hSy
      rw [hτ12] at hτr ⊢
      have hTF := HR.toFront hSy τ1 x τ2 hτr
      refine hTF.trans hSy (HR.of_signEq (hTF.rrt hSy) ?_)
      rcases hxe with h | h
      · rw [← h]; exact SignEq.refl _
      · refine List.Forall₂.cons (Or.inr ?_) (SignEq.refl _)
        rw [h, neg_neg]
    set τ'' := Kac.prod (cartan B) A *ᵥ simple s :: (τ1.map (reflMatS d B x *ᵥ ·) ++ τ2) with hτ''def
    have hlenτ : τ''.length = dd + 1 := by
      have := (hτ.trans hSy hττ'').length_eq
      simp only [List.length_drop] at this
      omega
    have hββn : HR d B β (β.take k ++ τ'') :=
      HR_take_drop hmin.1.1 (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ.trans hSy hττ'')
    have hdropn : ∀ t ≤ k, HR d B (β.drop t) ((β.take k ++ τ'').drop t) := fun t ht =>
      HR_drop_of_le hmin.1.1 ht hk (by rw [List.take_left' hktake])
        (by rw [List.drop_left' hktake]; exact hτ.trans hSy hττ'')
    have IH := ih (β.take k ++ τ'') (Ppr ++ [(wn, s)])
      (by simp only [List.length_append, List.length_cons, List.length_nil, hktake, hlenτ]; omega)
      (hmin.of_HR hSy hββn)
      (by
        have e1 : (β.take k ++ τ'').take (k + 1) = β.take k ++ [Kac.prod (cartan B) A *ᵥ simple s] := by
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
          exact hNmin.of_HR hSy (hτ.trans hSy hττ'')
        · have h' : Ppr ++ [(wn, s)] = (Q1 ++ (w, j) :: Q2') ++ [e] := by
            rw [h, List.concat_eq_append]; simp
          obtain ⟨hP, -⟩ := List.append_inj' h' rfl
          have hQ1 : Q1.length ≤ k := by rw [hkdef, hP]; simp
          exact (hinv Q1 w j Q2' hP).of_HR hSy (hdropn _ hQ1))
    exact ⟨hββn.trans hSy IH.1, by rw [hββn.length_eq]; exact IH.2⟩

/-- A minimal factorization has length `n` and is Hurwitz equivalent to `canon`. -/
theorem minFact_hr_canon {β : List (Vec n)} (hβ : IsMinFact d B β) :
    HR d B β (canon (cartan B)) ∧ β.length = n :=
  main_aux hSy β.length β [] (by simp) hβ (by simp) (List.nil_prefix)
    (fun Q1 w j Q2 h => by simp at h)

omit hSy in
/-- **Hurwitz transitivity** ([IS, Thm 1.4]) for a skew-symmetrizable `B⁰` with coroot reflections: every
factorization of the Coxeter element into reflections in real roots is reached, up to signs, from
`(e_0, …, e_{n-1})` by the Hurwitz action. -/
theorem hurwitz_transitiveS {d : Fin n → ℤ} {B0 : Mat n} (h : IsSymz d B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProdS d B0 r = coxeter B0) :
    ∃ w : List (Bool × ℕ), ∀ a,
      hurwitzWord d B0 w simple a = r a ∨ hurwitzWord d B0 w simple a = -r a := by
  classical
  have hsimple : IsFact d B0 (List.ofFn simple) := by
    refine ⟨fun x hx => ?_, lprod_ofFn_simple h⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact .simple a
  have hexf : ∃ k, ∃ l, IsFact d B0 l ∧ l.length = k := ⟨_, _, hsimple, rfl⟩
  obtain ⟨l0, hl0, hl0len⟩ := Nat.find_spec hexf
  have hmin0 : IsMinFact d B0 l0 :=
    ⟨hl0, fun l' hl' => hl0len ▸ Nat.find_min' hexf ⟨l', hl', rfl⟩⟩
  have hn := (minFact_hr_canon h hmin0).2
  have hge : ∀ l', IsFact d B0 l' → n ≤ l'.length := fun l' hl' => by
    have := hmin0.2 l' hl'; omega
  have hrF : IsFact d B0 (List.ofFn r) := by
    refine ⟨fun x hx => ?_, by rw [← reflProd_eq_lprod, hprod, coxeter_eq_cox]⟩
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact hr a
  have hrmin : IsMinFact d B0 (List.ofFn r) :=
    ⟨hrF, fun l' hl' => by simpa using hge l' hl'⟩
  have hsmin : IsMinFact d B0 (List.ofFn simple) :=
    ⟨hsimple, fun l' hl' => by simpa using hge l' hl'⟩
  have h1 := (minFact_hr_canon h hrmin).1
  have h2 := (minFact_hr_canon h hsmin).1
  obtain ⟨-, w, hw⟩ := h2.trans h (h1.symm h)
  refine ⟨w, fun a => ?_⟩
  rw [← ofFn_hurwitzWord] at hw
  have hw' : List.Forall₂ (fun x y => y = x ∨ y = -x)
      (List.ofFn (hurwitzWord d B0 w simple)) (List.ofFn r) := hw
  have := hw'.get (i := a.val) (by simp) (by simp)
  simp only [List.get_eq_getElem, List.getElem_ofFn] at this
  rcases this with h | h
  · exact Or.inl h.symm
  · right; rw [h, neg_neg]

end Final

end QuiverMutation.Skew
