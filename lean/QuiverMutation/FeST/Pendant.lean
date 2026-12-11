import QuiverMutation.FeST.Acyc

/-!
# Mutation of MND quivers, and a pendant double edge (SURF5d)

* `MND.mut_nondec`, `MND.mut_del`, `MND.of_mut`: for `T = μ_k S` with `S` MND, `T` is non-decomposable, every
  `T ∖ u` (`u ≠ k`) is decomposable, so `T` is MND as soon as `T ∖ k` is decomposable.
* `MND.val_le_four`: no vertex of an MND quiver has five neighbours ([FeST, Cor 5.6]).
* `pendant_dec`: a quiver all of whose vertex deletions are decomposable, connected, with a pendant pair `a, c`
  (`N(a) ⊆ {c, z}`, `N(c) ⊆ {a, z}`) at a vertex `z` of valence `≤ 4`, is decomposable (`glue1` at the cut
  vertex `z`, the leaves at `z` put on the side of `a, c`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

/-- A closed set in a connected quiver is everything. -/
lemma QConn.closed {S : Matrix V V ℤ} (hc : QConn S) (P : V → Prop) {a x : V} (ha : P a) (hx : ¬ P x)
    (hcl : ∀ y z, P y → ¬ P z → S y z = 0) : False := by
  have hp := hc a x
  induction hp with
  | refl => exact hx ha
  | @tail y z _ hyz ih =>
    by_cases hy : P y
    · exact hyz (hcl y z hy hx)
    · exact ih hy

/-- Deleting `u ≠ k` commutes with mutating at `k`. -/
lemma gmutate_del (S : Matrix V V ℤ) {k u : V} (hk : k ≠ u) :
    (Tang.gmutate k S).submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val =
      Tang.gmutate (⟨k, hk⟩ : {v // v ≠ u}) (S.submatrix Subtype.val Subtype.val) :=
  Tang.gmutate_submatrix (Function.Embedding.subtype (· ≠ u)) S ⟨k, hk⟩

lemma gmutate_skew {S : Matrix V V ℤ} (hS : ∀ u w, S w u = -S u w) (k : V) :
    ∀ u w, Tang.gmutate k S w u = -Tang.gmutate k S u w :=
  Tang.GIsSkew.gmutate (fun i j => hS i j) k

lemma exists_two_outside (s : Finset V) (hs : s.card + 2 ≤ Fintype.card V) :
    ∃ y1 y2, y1 ≠ y2 ∧ y1 ∉ s ∧ y2 ∉ s := by
  have hc : 2 ≤ (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
  obtain ⟨y1, h1, y2, h2, h12⟩ := Finset.one_lt_card.1 (by omega : 1 < (Finset.univ \ s).card)
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2
  exact ⟨y1, y2, h12, h1, h2⟩

/-- **A pendant pair at a cut vertex is harmless**: in a connected quiver all of whose vertex deletions are
decomposable, a pair `a, c` with `N(a) ⊆ {c, z}`, `N(c) ⊆ {a, z}`, `a ~ c ~ z ~ a`, at a vertex `z` with at most
four neighbours, forces decomposability (`glue1` at `z`; the leaves at `z` join the side of `a, c`). -/
theorem pendant_dec {W : Type} [DecidableEq W] [Fintype W] {M : Matrix W W ℤ} (hS : ∀ u v, M v u = -M u v)
    (hmin : ∀ u, Decomposable (M.submatrix (Subtype.val : {v // v ≠ u} → W) Subtype.val))
    (hconn : QConn M) (hcard : 7 ≤ Fintype.card W)
    {a c z : W} (hac : a ≠ c) (haz : a ≠ z) (hcz : c ≠ z)
    (ha : ∀ x, M a x ≠ 0 → x = c ∨ x = z) (hc : ∀ x, M c x ≠ 0 → x = a ∨ x = z)
    (hac0 : M a c ≠ 0) (hcz0 : M c z ≠ 0) (haz0 : M a z ≠ 0)
    (h5 : ∀ x1 x2 x3 x4 x5 : W, x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x1 ≠ x5 → x2 ≠ x3 → x2 ≠ x4 → x2 ≠ x5 →
      x3 ≠ x4 → x3 ≠ x5 → x4 ≠ x5 → M x1 z ≠ 0 → M x2 z ≠ 0 → M x3 z ≠ 0 → M x4 z ≠ 0 → M x5 z ≠ 0 →
      False) :
    Decomposable M := by
  have diag : ∀ x, M x x = 0 := fun x => by have := hS x x; omega
  have symm : ∀ x y, M x y ≠ 0 → M y x ≠ 0 := fun x y hxy => by rw [hS]; exact neg_ne_zero.2 hxy
  let Lf : W → Prop := fun x => x ≠ a ∧ x ≠ c ∧ x ≠ z ∧ ∀ y, M x y ≠ 0 → y = z
  let R : W → Prop := fun x => x = a ∨ x = c ∨ Lf x
  let K : W → Prop := fun x => ¬ R x ∧ x ≠ z
  have lf_adj : ∀ x, Lf x → M x z ≠ 0 := by
    intro x hx h0
    refine hconn.closed (· = x) rfl (fun e => hx.1 e.symm) (fun y w hy hw => ?_)
    subst hy
    by_contra hne
    have := hx.2.2.2 w hne; subst this; exact hne h0
  have hsep : ∀ x y, K x → R y → M x y = 0 := by
    intro x y hx hy
    rcases hy with rfl | rfl | hy
    · by_contra hne
      rcases ha x (symm _ _ hne) with rfl | rfl
      · exact hx.1 (Or.inr (Or.inl rfl))
      · exact hx.2 rfl
    · by_contra hne
      rcases hc x (symm _ _ hne) with rfl | rfl
      · exact hx.1 (Or.inl rfl)
      · exact hx.2 rfl
    · by_contra hne
      exact hx.2 (hy.2.2.2 x (symm _ _ hne))
  have Rnb : ∀ w, R w → w ≠ a → ∀ y, M w y ≠ 0 → y = a ∨ y = z := by
    intro w hw hwa y hy
    rcases hw with rfl | rfl | hw
    · exact absurd rfl hwa
    · exact hc y hy
    · exact Or.inr (hw.2.2.2 y hy)
  have Kof : ∀ x, x ≠ a → x ≠ c → x ≠ z → ¬ Lf x → K x := fun x h1 h2 h3 h4 =>
    ⟨fun hr => by rcases hr with e | e | e; exact h1 e; exact h2 e; exact h4 e, h3⟩
  have lf_of : ∀ x, ¬ K x → x ≠ a → x ≠ c → x ≠ z → Lf x := fun x hK h1 h2 h3 => by
    by_contra hl; exact hK (Kof x h1 h2 h3 hl)
  -- a vertex of `K`
  obtain ⟨y1, y2, y3, h12, h13, h23, n1, n2, n3⟩ :=
    exists_three_outside ({a, c, z} : Finset W) (by have := Finset.card_le_three (a := a) (b := c) (c := z); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n1 n2 n3
  have hK0 : ∃ x, K x := by
    by_contra hno; push Not at hno
    have l1 := lf_of y1 (hno y1) n1.1 n1.2.1 n1.2.2
    have l2 := lf_of y2 (hno y2) n2.1 n2.2.1 n2.2.2
    have l3 := lf_of y3 (hno y3) n3.1 n3.2.1 n3.2.2
    exact h5 a c y1 y2 y3 hac (Ne.symm n1.1) (Ne.symm n2.1) (Ne.symm n3.1) (Ne.symm n1.2.1) (Ne.symm n2.2.1)
      (Ne.symm n3.2.1) h12 h13 h23 haz0 hcz0 (lf_adj _ l1) (lf_adj _ l2) (lf_adj _ l3)
  obtain ⟨x0, hx0⟩ := hK0
  -- a vertex of `K` adjacent to `z`
  have hy0 : ∃ y0, K y0 ∧ M z y0 ≠ 0 := by
    by_contra hno; push Not at hno
    refine hconn.closed (fun x => R x ∨ x = z) (x := x0) (Or.inl (Or.inl rfl))
      (fun hp => by rcases hp with hp | hp; exact hx0.1 hp; exact hx0.2 hp) (fun y x hy hx => ?_)
    · have hxK : K x := ⟨fun hr => hx (Or.inl hr), fun e => hx (Or.inr e)⟩
      rcases hy with hy | rfl
      · rw [hS]; rw [hsep x y hxK hy, neg_zero]
      · exact hno x hxK
  obtain ⟨y0, hy0K, hzy0⟩ := hy0
  have hy0a : y0 ≠ a := fun e => hy0K.1 (Or.inl e)
  have hy0c : y0 ≠ c := fun e => hy0K.1 (Or.inr (Or.inl e))
  have hy0z : y0 ≠ z := hy0K.2
  obtain ⟨k0, hk0, hk0z⟩ : ∃ k0, M y0 k0 ≠ 0 ∧ k0 ≠ z := by
    by_contra hno; push Not at hno
    exact hy0K.1 (Or.inr (Or.inr ⟨hy0a, hy0c, hy0z, fun y hy => hno y hy⟩))
  have hk0K : K k0 := ⟨fun hr => hk0 (hsep y0 k0 hy0K hr), hk0z⟩
  have hk0y0 : k0 ≠ y0 := fun e => by rw [e, diag] at hk0; exact hk0 rfl
  have hk0a : k0 ≠ a := fun e => hk0K.1 (Or.inl e)
  have hk0c : k0 ≠ c := fun e => hk0K.1 (Or.inr (Or.inl e))
  -- uniqueness of the `K`-neighbour of `z` in presence of a leaf
  have uniq : ∀ w u, Lf w → K u → M u z ≠ 0 → u = y0 := by
    intro w u hw hu huz
    by_contra hne
    have hua : u ≠ a := fun e => hu.1 (Or.inl e)
    have huc : u ≠ c := fun e => hu.1 (Or.inr (Or.inl e))
    have hwu : w ≠ u := fun e => hu.1 (Or.inr (Or.inr (e ▸ hw)))
    have hwy0 : w ≠ y0 := fun e => hy0K.1 (Or.inr (Or.inr (e ▸ hw)))
    exact h5 a c w u y0 hac (Ne.symm hw.1) (Ne.symm hua) (Ne.symm hy0a) (Ne.symm hw.2.1) (Ne.symm huc)
      (Ne.symm hy0c) hwu hwy0 hne haz0 hcz0 (lf_adj w hw) huz (symm _ _ hzy0)
  -- the base vertex of `K`
  obtain ⟨p1, p2, hp12, np1, np2⟩ := exists_two_outside ({a, c, z, y0, k0} : Finset W)
    (by have := Finset.card_le_five (a := a) (b := c) (c := z) (d := y0) (e := k0); omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at np1 np2
  obtain ⟨aK, haK, haKy0, haKk0⟩ : ∃ aK, K aK ∧ aK ≠ y0 ∧ aK ≠ k0 := by
    by_cases q1 : K p1
    · exact ⟨p1, q1, np1.2.2.2.1, np1.2.2.2.2⟩
    by_cases q2 : K p2
    · exact ⟨p2, q2, np2.2.2.2.1, np2.2.2.2.2⟩
    exfalso
    have l1 := lf_of p1 q1 np1.1 np1.2.1 np1.2.2.1
    have l2 := lf_of p2 q2 np2.1 np2.2.1 np2.2.2.1
    exact h5 a c p1 p2 y0 hac (Ne.symm np1.1) (Ne.symm np2.1) (Ne.symm hy0a) (Ne.symm np1.2.1)
      (Ne.symm np2.2.1) (Ne.symm hy0c) hp12 np1.2.2.2.1 np2.2.2.2.1 haz0 hcz0 (lf_adj _ l1) (lf_adj _ l2)
      (symm _ _ hzy0)
  refine glue1 hS hmin K R z (fun v => ?_) (fun v hv => hv.1) (fun hz => hz.2 rfl)
    (fun hz => by rcases hz with e | e | e; exact haz e.symm; exact hcz e.symm; exact e.2.2.1 rfl)
    hsep aK a haK (Or.inl rfl) ?_ ?_ ⟨c, Or.inr (Or.inl rfl), Ne.symm hac, symm _ _ hcz0⟩
    ⟨y0, hy0K, Ne.symm haKy0, hzy0⟩
  · by_cases hr : R v
    · exact Or.inr (Or.inl hr)
    by_cases hv : v = z
    · exact Or.inr (Or.inr hv)
    · exact Or.inl ⟨hr, hv⟩
  · intro u w hu hw hwa hsame
    refine hu.1 (Or.inr (Or.inr ⟨fun e => hu.1 (Or.inl e), fun e => hu.1 (Or.inr (Or.inl e)), hu.2,
      fun y hy => ?_⟩))
    have hyu : y ≠ u := fun e => by rw [e, diag] at hy; exact hy rfl
    have hya : y ≠ a := fun e => hy (e ▸ hsep u a hu (Or.inl rfl))
    have hyw : y ≠ w := fun e => hy (e ▸ hsep u w hu hw)
    rcases Rnb w hw hwa y ((hsame y hyu hyw hya).1 hy) with e | e
    · exact absurd e hya
    · exact e
  · intro u w hu huK hw hsame
    have hca : c ≠ a := Ne.symm hac
    have hcu : c ≠ u := fun e => hu.1 (Or.inr (Or.inl e.symm))
    have hcK : c ≠ aK := fun e => haK.1 (Or.inr (Or.inl e.symm))
    have hau : a ≠ u := fun e => hu.1 (Or.inl e.symm)
    have haK' : a ≠ aK := fun e => haK.1 (Or.inl e.symm)
    rcases hw with e | e | hw
    · rw [e] at hsame
      exact (hsame c hcu hca hcK).2 hac0 (hsep u c hu (Or.inr (Or.inl rfl)))
    · rw [e] at hsame
      exact (hsame a hau hac haK').2 (symm _ _ hac0) (hsep u a hu (Or.inl rfl))
    · have hzu : z ≠ u := fun e => hu.2 e.symm
      have hzw : z ≠ w := fun e => hw.2.2.1 e.symm
      have hzK : z ≠ aK := fun e => haK.2 e.symm
      have huz : M u z ≠ 0 := (hsame z hzu hzw hzK).2 (lf_adj w hw)
      have hu0 := uniq w u hw hu huz
      subst hu0
      have hkw : k0 ≠ w := fun e => hk0K.1 (Or.inr (Or.inr (e ▸ hw)))
      exact hk0z (hw.2.2.2 k0 ((hsame k0 hk0y0 hkw (Ne.symm haKk0)).1 hk0))

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

lemma mut_nondec (k : V) : ¬ Decomposable (Tang.gmutate k S) := fun hT => by
  have := hT.gmutate k
  rw [Tang.gmutate_gmutate] at this
  exact h.nondec this

lemma mut_del {k u : V} (hk : k ≠ u) :
    Decomposable ((Tang.gmutate k S).submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val) := by
  rw [gmutate_del S hk]; exact (h.dec u).gmutate _

/-- If `μ_k S ∖ k` is decomposable, `μ_k S` is MND. -/
lemma of_mut {k : V}
    (hk : Decomposable ((Tang.gmutate k S).submatrix (Subtype.val : {v // v ≠ k} → V) Subtype.val)) :
    MND (Tang.gmutate k S) where
  skew := gmutate_skew h.skew k
  nondec := h.mut_nondec k
  dec := fun u => by
    by_cases hu : k = u
    · subst hu; exact hk
    · exact h.mut_del hu
  card8 := h.card8

/-- **Valence at most four** ([FeST, Cor 5.6]). -/
theorem val_le_four {v x1 x2 x3 x4 x5 : V} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5) (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5)
    (n1 : S x1 v ≠ 0) (n2 : S x2 v ≠ 0) (n3 : S x3 v ≠ 0) (n4 : S x4 v ≠ 0) (n5 : S x5 v ≠ 0) : False := by
  have I : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c → 0 < S a v → 0 < S b v → 0 < S c v → False :=
    fun hab hbc hac ha hb hc => h.in_le_two hab hbc hac ha hb hc
  have O : ∀ {a b c : V}, a ≠ b → b ≠ c → a ≠ c → S a v < 0 → S b v < 0 → S c v < 0 → False :=
    fun hab hbc hac ha hb hc => h.out_le_two hab hbc hac ha hb hc
  rcases lt_or_gt_of_ne n1 with p1 | p1 <;> rcases lt_or_gt_of_ne n2 with p2 | p2 <;>
    rcases lt_or_gt_of_ne n3 with p3 | p3 <;> rcases lt_or_gt_of_ne n4 with p4 | p4 <;>
    rcases lt_or_gt_of_ne n5 with p5 | p5 <;>
    first
    | exact O h12 h23 h13 p1 p2 p3 | exact I h12 h23 h13 p1 p2 p3
    | exact O h12 h24 h14 p1 p2 p4 | exact I h12 h24 h14 p1 p2 p4
    | exact O h12 h25 h15 p1 p2 p5 | exact I h12 h25 h15 p1 p2 p5
    | exact O h13 h34 h14 p1 p3 p4 | exact I h13 h34 h14 p1 p3 p4
    | exact O h13 h35 h15 p1 p3 p5 | exact I h13 h35 h15 p1 p3 p5
    | exact O h14 h45 h15 p1 p4 p5 | exact I h14 h45 h15 p1 p4 p5
    | exact O h23 h34 h24 p2 p3 p4 | exact I h23 h34 h24 p2 p3 p4
    | exact O h23 h35 h25 p2 p3 p5 | exact I h23 h35 h25 p2 p3 p5
    | exact O h24 h45 h25 p2 p4 p5 | exact I h24 h45 h25 p2 p4 p5
    | exact O h34 h45 h35 p3 p4 p5 | exact I h34 h45 h35 p3 p4 p5

end MND

end QuiverMutation.FeST
