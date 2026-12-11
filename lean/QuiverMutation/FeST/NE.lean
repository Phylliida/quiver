import QuiverMutation.FeST.GlueX

/-!
# No exact pairs in a minimal non-decomposable quiver (SURF5c)

For `MND S` (FeST §5 standing hypotheses, `n ≥ 8`) and an exact pair `(x, x', ε)` (non-adjacent, rows equal up to
`ε = ±1`):

* `MND.side_le_one`: `x` has at most one out- and at most one in-neighbour ("small C");
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

/-- Connectivity from a hub. -/
lemma gconn_of_hub {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) {U : Finset V} {h0 : V}
    (hreach : ∀ y ∈ U, Relation.ReflTransGen (fun a b => a ∈ U ∧ b ∈ U ∧ S a b ≠ 0) h0 y) : GConn S U := by
  have hsym : Symmetric (fun a b => a ∈ U ∧ b ∈ U ∧ S a b ≠ 0) :=
    fun a b hab => ⟨hab.2.1, hab.1, by rw [hS]; exact neg_ne_zero.2 hab.2.2⟩
  intro a ha b hb
  exact (Relation.ReflTransGen.symmetric hsym (hreach a ha)).trans (hreach b hb)

lemma sign_ne {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide

lemma sq_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num

lemma ind01_t {p : Prop} [Decidable p] (hp : p) : ind01 p = 1 := by unfold ind01; rw [if_pos hp]
lemma ind01_f {p : Prop} [Decidable p] (hp : ¬ p) : ind01 p = 0 := by unfold ind01; rw [if_neg hp]

namespace FibSys

variable (Φ : FibSys V)

/-- An entry `±1` is the contribution of any common triangle. -/
lemma mat_eq_contrib_of_share {u w : V} (huw : Φ.mat u w = 1 ∨ Φ.mat u w = -1) {r : Φ.J} (hu : Φ.At u r)
    (hw : Φ.At w r) : Φ.mat u w = Φ.contrib r u w := by
  rw [mat_eq_sum]
  refine Fintype.sum_eq_single r (fun j hj => ?_)
  by_contra hne
  obtain ⟨h1, h2⟩ := Φ.at_of_contrib hne
  exact hj (Φ.share_one huw h1 hu h2 hw)

/-- The `A`-sum for `A = {x, x'}` when `x` lies in no triangle: no common triangle with `x'`. -/
lemma sumA_zero {x x' b b' : V} (hΦx : ∀ j i, x ∉ Φ.F j i) (hno : ¬ ∃ r, Φ.At x' r ∧ Φ.At b r ∧ Φ.At b' r) :
    ∑ j : {j : Φ.J // Φ.Meets (fun v => v = x ∨ v = x') j}, Φ.contrib j.1 b b' = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_contra hne
  obtain ⟨h1, h2⟩ := Φ.at_of_contrib hne
  obtain ⟨i, v, hv, hvA⟩ := j.2
  rcases hvA with rfl | rfl
  · exact hΦx j.1 i hv
  · exact hno ⟨j.1, ⟨i, hv⟩, h1, h2⟩

/-- The `A`-sum when `x'`, `b`, `b'` share a triangle `r` and `x' b` is a simple arrow. -/
lemma sumA_eq {x x' b b' : V} (hΦx : ∀ j i, x ∉ Φ.F j i) (hx'b : Φ.mat x' b = 1 ∨ Φ.mat x' b = -1) {r : Φ.J}
    (hx'r : Φ.At x' r) (hbr : Φ.At b r) :
    ∑ j : {j : Φ.J // Φ.Meets (fun v => v = x ∨ v = x') j}, Φ.contrib j.1 b b' = Φ.contrib r b b' := by
  obtain ⟨m, hm⟩ := hx'r
  rw [Fintype.sum_eq_single ⟨r, ⟨m, x', hm, Or.inr rfl⟩⟩]
  intro j hj
  by_contra hne
  obtain ⟨h1, -⟩ := Φ.at_of_contrib hne
  obtain ⟨i, v, hv, hvA⟩ := j.2
  rcases hvA with rfl | rfl
  · exact hΦx j.1 i hv
  · exact hj (Subtype.ext (Φ.share_one hx'b ⟨i, hv⟩ ⟨m, hm⟩ h1 hbr))

/-- Positions in a triangle of `x'`: `x' → b`, `b' → x'` give `b → b'`. -/
lemma contrib_of_pos {x' b b' : V} {r : Φ.J} {k : Fin 3} (hx' : x' ∈ Φ.F r k) (hb : Φ.contrib r x' b = 1)
    (hb' : Φ.contrib r x' b' = -1) : Φ.contrib r b b' = 1 := by
  have m1 := Φ.mem_of_contrib_pos hx' (by rw [hb]; norm_num)
  have m2 := Φ.mem_of_contrib_neg hx' (by rw [hb']; norm_num)
  rw [Φ.contrib_eval m1 m2]; fin_cases k <;> decide

end FibSys

/-- The `A`-sum is skew. -/
lemma sumA_skew {Φ : FibSys V} {A : V → Prop} (b b' : V) :
    ∑ j : {j : Φ.J // Φ.Meets A j}, Φ.contrib j.1 b' b = -∑ j : {j : Φ.J // Φ.Meets A j}, Φ.contrib j.1 b b' := by
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => Φ.contrib_skew j.1 b b'

/-- The triangles of a vertex lying in two given distinct triangles. -/
lemma two_tris {Φ : FibSys V} {v : V} {r q : Φ.J} (hrq : r ≠ q) (hr : Φ.At v r) (hq : Φ.At v q) :
    ∀ s, Φ.At v s → s = r ∨ s = q := fun s hs => by
  rcases Φ.at_two hr hq hs with e | e | e
  · exact absurd e hrq
  · exact Or.inl e.symm
  · exact Or.inr e.symm

lemma sub5_6 (a b c d e f : V) : ({a, b, c, d, e} : Finset V) ⊆ {a, b, c, d, e, f} := by
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢
  rcases hy with h | h | h | h | h <;> simp [h]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

/-- Core of "small C": if `S x o = S x o' = σ` (`o ≠ o'`), then `o` has no neighbour outside `{x, x'} ∪ N(x)`. -/
lemma no_outer {x x' o o' w : V} {ε σ : ℤ} (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ x')
    (hex : Exact S x x' ε) (hoo : o ≠ o') (ho : S x o = σ) (ho' : S x o' = σ) (hw : S o w ≠ 0)
    (hwx : w ≠ x) (hwx' : w ≠ x') (hxw : S x w = 0) : False := by
  have hσ0 := sign_ne hσ
  set P : Finset V := {x, x', o, o', w} with hP
  have hPc : P.card < Fintype.card V := by
    have : P.card ≤ 5 := Finset.card_le_five
    have := h.card8; omega
  obtain ⟨Θ, hΘ, -, hout⟩ := h.snd P hPc
  have hxP : x ∈ P := by simp [hP]
  have hx'P : x' ∈ P := by simp [hP]
  have hoP : o ∈ P := by simp [hP]
  have ho'P : o' ∈ P := by simp [hP]
  have hwP : w ∈ P := by simp [hP]
  have hrow := h.pair_row_snd hx hex hΘ hout hxP hx'P
  have Θxo : Θ.mat x o = σ := by rw [hΘ x o hxP hoP]; exact ho
  have Θxo' : Θ.mat x o' = σ := by rw [hΘ x o' hxP ho'P]; exact ho'
  have Θow : Θ.mat o w ≠ 0 := by rw [hΘ o w hoP hwP]; exact hw
  have Θxw : Θ.mat x w = 0 := by rw [hΘ x w hxP hwP]; exact hxw
  have Θxx' : Θ.mat x x' = 0 := by rw [hΘ x x' hxP hx'P]; exact hex.1.1
  have hσx : Θ.mat x o ≠ 0 := by rw [Θxo]; exact hσ0
  have how : o ≠ w := by rintro rfl; rw [hxw] at ho; exact hσ0 ho.symm
  have ho'w : o' ≠ w := by rintro rfl; rw [hxw] at ho'; exact hσ0 ho'.symm
  have hox' : o ≠ x' := by rintro rfl; rw [hex.1.1] at ho; exact hσ0 ho.symm
  have ho'x' : o' ≠ x' := by rintro rfl; rw [hex.1.1] at ho'; exact hσ0 ho'.symm
  -- `o` is not saturated if it shares a fibre with `o'`
  have notsat : ∀ r l, o ∈ Θ.F r l → o' ∈ Θ.F r l → ∀ j j', j ≠ j' → Θ.At o j → Θ.At o j' → False := by
    intro r l h1 h2 j j' hjj ⟨a, ha⟩ ⟨b, hb⟩
    have only := Θ.only_of_mate h1 h2 hoo
    exact hjj ((only j a ha).trans (only j' b hb).symm)
  rcases Θ.pair_cases hε hx hrow hσx with ⟨-, t, k, hxt, hx't⟩ |
      ⟨-, s, t, hts, h1, h2, h3, h4, hx2, -, hns, hnt⟩ | hdis
  · -- twins in one fibre `F t k`
    obtain ⟨l, hol, ho'l⟩ := Θ.same_fibre_of_mate hxt hx't hx hσ0 Θxo Θxo'
    have onlyo := Θ.only_of_mate hol ho'l hoo
    have onlyx := Θ.only_of_mate hxt hx't hx
    rw [Θ.mat_of_only onlyo] at Θow
    obtain ⟨-, ⟨m, hm⟩⟩ := Θ.at_of_contrib Θow
    by_cases hml : m = l
    · subst hml; exact Θow (Θ.contrib_same hol hm)
    by_cases hmk : m = k
    · subst hmk
      have sub : ({x, x', w} : Finset V) ⊆ Θ.F t m := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have c3 : ({x, x', w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx, Ne.symm hwx]), Finset.card_pair (Ne.symm hwx')]
      have := Finset.card_le_card sub; have := Θ.card_le t m; omega
    · apply Θ.contrib_ne_zero hxt hm (Ne.symm hmk); rw [← Θ.mat_of_only onlyx]; exact Θxw
  · -- anti-twins crossing in `s, t`
    obtain ⟨r, l, hol, ho'l⟩ := Θ.same_fibre_of_cross hts h1 h2 h3 h4 hx2 hns hnt Θxx' hσ0 hox' ho'x'
      Θxo Θxo'
    have onlyo := Θ.only_of_mate hol ho'l hoo
    have Θow' := Θow
    rw [Θ.mat_of_only onlyo] at Θow
    obtain ⟨-, ⟨m, hm⟩⟩ := Θ.at_of_contrib Θow
    have hr : r = s ∨ r = t := by
      obtain ⟨q, hq1, ⟨l2, hl2⟩⟩ := Θ.exists_at_of_ne hσx
      have := onlyo q l2 hl2; subst this; exact hx2 _ hq1
    obtain ⟨a, ha⟩ : Θ.At x r := by rcases hr with rfl | rfl; exacts [h1, h3]
    obtain ⟨b, hb⟩ : Θ.At x' r := by rcases hr with rfl | rfl; exacts [h2, h4]
    have xa : Θ.F r a = {x} := by
      rcases hr with rfl | rfl
      · obtain ⟨l3, hl3⟩ := h3; exact Θ.card_one_of_two (Ne.symm hts) ha hl3
      · obtain ⟨l3, hl3⟩ := h1; exact Θ.card_one_of_two hts ha hl3
    have x'b : Θ.F r b = {x'} := by
      rcases hr with rfl | rfl
      · obtain ⟨l3, hl3⟩ := h4; exact Θ.card_one_of_two (Ne.symm hts) hb hl3
      · obtain ⟨l3, hl3⟩ := h2; exact Θ.card_one_of_two hts hb hl3
    by_cases hml : m = l
    · subst hml; exact Θow (Θ.contrib_same hol hm)
    by_cases hma : m = a
    · subst hma; rw [xa, Finset.mem_singleton] at hm; exact hwx hm
    by_cases hmb : m = b
    · subst hmb; rw [x'b, Finset.mem_singleton] at hm; exact hwx' hm
    have hab : a ≠ b := by rintro rfl; rw [xa] at x'b; exact hx (Finset.singleton_inj.1 x'b)
    have hla : l ≠ a := by
      rintro rfl; rw [xa, Finset.mem_singleton] at hol
      rw [hol, Θ.mat_self] at Θxo; exact hσ0 Θxo.symm
    obtain ⟨c, -, -, hc⟩ := fin3_third hab
    rcases hc m with e | e | e
    · exact hma e
    · exact hmb e
    rcases hc l with e' | e' | e'
    · exact hla e'
    · rw [e', x'b, Finset.mem_singleton] at hol; exact hox' hol
    · exact hml (e.trans e'.symm)
  · -- disjoint stars
    obtain ⟨j, j', hxj, hoj, hx'j', hoj', hjj, ho2⟩ := Θ.pair_nbr_two hrow hdis hσx
    obtain ⟨q, hq1, hq2⟩ := Θ.exists_at_of_ne Θow
    rcases ho2 q hq1 with rfl | rfl
    · obtain ⟨r, l, h1, h2⟩ := Θ.same_fibre_of_nonadj hxj hq2 hwx.symm Θxw hσ0 how ho'w Θxo Θxo'
      exact notsat r l h1 h2 q j' hjj hoj hoj'
    · have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      have e1 : Θ.mat x' o = ε * σ := by rw [← Θxo, hrow, ← mul_assoc, hεε, one_mul]
      have e2 : Θ.mat x' o' = ε * σ := by rw [← Θxo', hrow, ← mul_assoc, hεε, one_mul]
      have e3 : Θ.mat x' w = 0 := by
        have := hrow w; rw [Θxw] at this
        rcases hε with rfl | rfl <;> linarith
      have hεσ : ε * σ ≠ 0 := mul_ne_zero (sign_ne hε) hσ0
      obtain ⟨r, l, h1, h2⟩ := Θ.same_fibre_of_nonadj hx'j' hq2 hwx'.symm e3 hεσ how ho'w e1 e2
      exact notsat r l h1 h2 j q hjj hoj hoj'

/-- Neighbours of an exact pair, outside the pair. -/
lemma pair_outer {x x' o o' : V} {ε σ : ℤ} (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ x')
    (hex : Exact S x x' ε) (hoo : o ≠ o') (ho : S x o = σ) (ho' : S x o' = σ) (w : V) (hw : S o w ≠ 0) :
    w = x ∨ w = x' ∨ S x w ≠ 0 := by
  by_contra hn; push Not at hn
  exact h.no_outer hε hσ hx hex hoo ho ho' hw hn.1 hn.2.1 hn.2.2

/-- **Small C**: a vertex of an exact pair has at most one neighbour of each sign. -/
theorem side_le_one {x x' : V} {ε σ : ℤ} (hε : ε = 1 ∨ ε = -1) (hσ : σ = 1 ∨ σ = -1) (hx : x ≠ x')
    (hex : Exact S x x' ε) : (Finset.univ.filter (fun c => S x c = σ)).card ≤ 1 := by
  by_contra hlt; push Not at hlt
  set Os := Finset.univ.filter (fun c => S x c = σ) with hOs
  set Is := Finset.univ.filter (fun c => S x c = -σ) with hIs
  obtain ⟨o1, ho1, o2, ho2, h12⟩ := Finset.one_lt_card.1 hlt
  have memO : ∀ c, c ∈ Os ↔ S x c = σ := fun c => by simp [hOs]
  have memI : ∀ c, c ∈ Is ↔ S x c = -σ := fun c => by simp [hIs]
  have hσ0 := sign_ne hσ
  have nbr : ∀ c, S x c ≠ 0 → c ∈ Os ∨ c ∈ Is := by
    intro c hc
    rcases h.simple x c with e | e | e
    · exact absurd e hc
    · rcases hσ with rfl | rfl
      · exact Or.inl ((memO c).2 e)
      · exact Or.inr ((memI c).2 (by rw [e]; norm_num))
    · rcases hσ with rfl | rfl
      · exact Or.inr ((memI c).2 e)
      · exact Or.inl ((memO c).2 e)
  have rowx' : ∀ z, S x' z = ε * S x z := by
    intro z; rw [h.exact_rowε hx hex z, ← mul_assoc, sq_sign hε, one_mul]
  have nbr' : ∀ c, S x' c ≠ 0 → c ∈ Os ∨ c ∈ Is := fun c hc => nbr c (by
    intro e; apply hc; rw [rowx', e, mul_zero])
  have outerO : ∀ o ∈ Os, ∀ w, S o w ≠ 0 → w = x ∨ w = x' ∨ S x w ≠ 0 := by
    intro o ho w hw
    obtain ⟨o', ho', hoo'⟩ : ∃ o' ∈ Os, o ≠ o' := by
      by_cases e : o = o1
      · exact ⟨o2, ho2, e ▸ h12⟩
      · exact ⟨o1, ho1, e⟩
    exact h.pair_outer hε hσ hx hex hoo' ((memO o).1 ho) ((memO o').1 ho') w hw
  have hxO : x ∉ Os := fun e => by have := (memO x).1 e; rw [h.diag] at this; exact hσ0 this.symm
  have hx'O : x' ∉ Os := fun e => by have := (memO x').1 e; rw [hex.1.1] at this; exact hσ0 this.symm
  have hxI : x ∉ Is := fun e => hσ0 (by have := (memI x).1 e; rw [h.diag] at this; linarith)
  have hx'I : x' ∉ Is := fun e => hσ0 (by have := (memI x').1 e; rw [hex.1.1] at this; linarith)
  have disj : Disjoint Os Is := by
    rw [Finset.disjoint_left]; intro c h1 h2
    have := (memO c).1 h1; have := (memI c).1 h2; apply hσ0; linarith
  have hcardOI : Os.card + Is.card ≤ 4 := by
    have sub : Os ∪ Is ⊆ Finset.univ.filter (fun z => S x z ≠ 0) := by
      intro c hc; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.1 hc with e | e
      · rw [(memO c).1 e]; exact hσ0
      · rw [(memI c).1 e]; exact neg_ne_zero.2 hσ0
    rw [← Finset.card_union_of_disjoint disj]
    exact (Finset.card_le_card sub).trans (h.pair_nbr_le_four hε hx hex)
  have h8 := h.card8
  rcases Nat.lt_or_ge Is.card 2 with hI | hI
  · set K : Finset V := insert x (insert x' Os) with hK
    have memK : ∀ z, z ∈ K ↔ z = x ∨ z = x' ∨ z ∈ Os := fun z => by simp [hK]
    have hKc : K.card = Os.card + 2 := by
      rw [hK, Finset.card_insert_of_notMem (by simp [hx, hxO]), Finset.card_insert_of_notMem hx'O]
    have closedK : ∀ y ∈ K, ∀ z, z ∉ K → z ∉ Is → S y z = 0 := by
      intro y hy z hz hzI
      rw [memK] at hy hz; push Not at hz
      by_contra hyz
      rcases hy with rfl | rfl | hy
      · rcases nbr z hyz with h' | h'; exacts [hz.2.2 h', hzI h']
      · rcases nbr' z hyz with h' | h'; exacts [hz.2.2 h', hzI h']
      · rcases outerO y hy z hyz with e | e | e
        · exact hz.1 e
        · exact hz.2.1 e
        · rcases nbr z e with h' | h'; exacts [hz.2.2 h', hzI h']
    rcases Nat.lt_or_ge Is.card 1 with hI0 | hI1
    · have hIe : Is = ∅ := Finset.card_eq_zero.1 (by omega)
      exact h.closed_small K (by omega) ((memK x).2 (Or.inl rfl))
        (fun y hy z hz => closedK y hy z hz (by rw [hIe]; exact Finset.notMem_empty z))
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show Is.card = 1 by omega)
      have hiI : i ∈ Is := by rw [hi]; exact Finset.mem_singleton_self i
      have hiK : i ∉ K := by
        rw [memK]; push Not
        exact ⟨fun e => hxI (e ▸ hiI), fun e => hx'I (e ▸ hiI),
          fun e => Finset.disjoint_left.1 disj e hiI⟩
      refine h.cut i K hiK (by omega) (by omega) ?_ ?_
      · refine gconn_of_hub h.skew (h0 := x) fun y hy => ?_
        have hxK : x ∈ K := (memK x).2 (Or.inl rfl)
        have ho1K : o1 ∈ K := (memK o1).2 (Or.inr (Or.inr ho1))
        rcases (memK y).1 hy with rfl | rfl | hy'
        · exact Relation.ReflTransGen.refl
        · refine Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨hxK, ho1K, ?_⟩) ⟨ho1K, hy, ?_⟩
          · rw [(memO o1).1 ho1]; exact hσ0
          · rw [h.skew, rowx', (memO o1).1 ho1]; exact neg_ne_zero.2 (mul_ne_zero (sign_ne hε) hσ0)
        · exact Relation.ReflTransGen.single ⟨hxK, hy, by rw [(memO y).1 hy']; exact hσ0⟩
      · intro y hy z hz hzi
        exact closedK y hy z hz (by rw [hi, Finset.mem_singleton]; exact hzi)
  · -- both sides have at least two elements: everything closed
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> norm_num
    obtain ⟨i1, hi1, i2, hi2, hi12⟩ := Finset.one_lt_card.1 (show 1 < Is.card by omega)
    have outerI : ∀ c ∈ Is, ∀ w, S c w ≠ 0 → w = x ∨ w = x' ∨ S x w ≠ 0 := by
      intro c hc w hw
      obtain ⟨c', hc', hcc'⟩ : ∃ c' ∈ Is, c ≠ c' := by
        by_cases e : c = i1
        · exact ⟨i2, hi2, e ▸ hi12⟩
        · exact ⟨i1, hi1, e⟩
      exact h.pair_outer hε hσ' hx hex hcc' ((memI c).1 hc) ((memI c').1 hc') w hw
    have hKc' : (insert x (insert x' (Os ∪ Is))).card ≤ Os.card + Is.card + 2 := by
      have := Finset.card_insert_le x (insert x' (Os ∪ Is))
      have := Finset.card_insert_le x' (Os ∪ Is)
      have := Finset.card_union_le Os Is
      omega
    set K : Finset V := insert x (insert x' (Os ∪ Is)) with hK
    have hKc : K.card ≤ Os.card + Is.card + 2 := hKc'
    have memK : ∀ z, z ∈ K ↔ z = x ∨ z = x' ∨ z ∈ Os ∨ z ∈ Is := fun z => by simp [hK]
    refine h.closed_small K (by omega) ((memK x).2 (Or.inl rfl)) (fun y hy z hz => ?_)
    rw [memK] at hy hz; push Not at hz
    by_contra hyz
    have inK : S x z ≠ 0 → False := fun e => by rcases nbr z e with h' | h'; exacts [hz.2.2.1 h', hz.2.2.2 h']
    rcases hy with rfl | rfl | hy | hy
    · exact inK hyz
    · exact inK (by intro e; apply hyz; rw [rowx', e, mul_zero])
    · rcases outerO y hy z hyz with e | e | e; exacts [hz.1 e, hz.2.1 e, inK e]
    · rcases outerI y hy z hyz with e | e | e; exacts [hz.1 e, hz.2.1 e, inK e]

/-- The neighbours of a vertex of an exact pair: at most two. -/
lemma pair_C_le_two {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε) :
    (Finset.univ.filter (fun c => S x c ≠ 0)).card ≤ 2 := by
  have e : Finset.univ.filter (fun c => S x c ≠ 0) =
      Finset.univ.filter (fun c => S x c = 1) ∪ Finset.univ.filter (fun c => S x c = -1) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rcases h.simple x c with e | e | e <;> rw [e] <;> norm_num
  rw [e]
  have := h.side_le_one hε (Or.inl rfl) hx hex
  have := h.side_le_one hε (Or.inr rfl) hx hex
  have := Finset.card_union_le (Finset.univ.filter (fun c => S x c = 1)) (Finset.univ.filter (fun c => S x c = -1))
  omega

/-- **No three pairwise exact vertices.** -/
theorem no_third {x x' m : V} {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) (hx : x ≠ x')
    (hxm : x ≠ m) (hx'm : x' ≠ m) (hex : Exact S x x' ε) (hexm : Exact S x m δ) : False := by
  set C := Finset.univ.filter (fun c => S x c ≠ 0) with hC
  have memC : ∀ c, c ∈ C ↔ S x c ≠ 0 := fun c => by simp [hC]
  have hC2 : C.card ≤ 2 := h.pair_C_le_two hε hx hex
  have h8 := h.card8
  have rx' : ∀ z, S x z = ε * S x' z := h.exact_rowε hx hex
  have rm : ∀ z, S x z = δ * S m z := h.exact_rowε hxm hexm
  have zx' : ∀ z, S x z = 0 → S x' z = 0 := fun z e => by
    have := rx' z; rw [e] at this; rcases hε with rfl | rfl <;> linarith
  have zm : ∀ z, S x z = 0 → S m z = 0 := fun z e => by
    have := rm z; rw [e] at this; rcases hδ with rfl | rfl <;> linarith
  have nzx' : ∀ z, S x z ≠ 0 → S x' z ≠ 0 := fun z e e' => e (by rw [rx', e', mul_zero])
  have nzm : ∀ z, S x z ≠ 0 → S m z ≠ 0 := fun z e e' => e (by rw [rm, e', mul_zero])
  have hxC : x ∉ C := fun e => (memC x).1 e (h.diag x)
  have hx'C : x' ∉ C := fun e => (memC x').1 e hex.1.1
  have hmC : m ∉ C := fun e => (memC m).1 e hexm.1.1
  -- `C` is nonempty
  obtain ⟨c0, hc0⟩ : C.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine h.closed_small {x} (by simp; omega) (Finset.mem_singleton_self x) (fun y hy z _ => ?_)
    rw [Finset.mem_singleton] at hy; subst hy
    by_contra e; have : z ∈ C := (memC z).2 e; rw [hne] at this; exact Finset.notMem_empty z this
  -- the property of the vertices around `C`
  let Q : V → Prop := fun z => (∀ y, y ∉ C → S z y = 0) ∧ ∀ c ∈ C, S z c ≠ 0
  have Qx : Q x := ⟨fun y hy => by by_contra e; exact hy ((memC y).2 e), fun c hc => (memC c).1 hc⟩
  have Qx' : Q x' := ⟨fun y hy => zx' y (by by_contra e; exact hy ((memC y).2 e)),
    fun c hc => nzx' c ((memC c).1 hc)⟩
  have Qm : Q m := ⟨fun y hy => zm y (by by_contra e; exact hy ((memC y).2 e)),
    fun c hc => nzm c ((memC c).1 hc)⟩
  -- every other vertex adjacent to `C` has property `Q` (minimality, with a witness)
  have claim : ∀ w, w ∉ C → w ≠ x → w ≠ x' → w ≠ m → ∀ c ∈ C, S c w ≠ 0 → Q w := by
    intro w hwC hwx hwx' hwm c hc hcw
    have hxw : S x w = 0 := by by_contra e; exact hwC ((memC w).2 e)
    by_contra hQ
    -- a witness `w2` outside, or a `C`-pattern that is not `±` the row of `x`
    have key : ∀ (P : Finset V), C ⊆ P → x ∈ P → x' ∈ P → m ∈ P → w ∈ P → P.card < Fintype.card V →
        ∃ γ : ℤ, (γ = 1 ∨ γ = -1) ∧ ∀ z ∈ P, z ≠ w → z ≠ x → z ≠ x' → z ≠ m → S w z = γ * S x z := by
      intro P hCP hxP hx'P hmP hwP hPc
      obtain ⟨Θ, hΘ, -, hout⟩ := h.snd P hPc
      have r1 := h.pair_row_snd hx hex hΘ hout hxP hx'P
      have r2 := h.pair_row_snd hxm hexm hΘ hout hxP hmP
      have hcP := hCP hc
      have Θxc : Θ.mat x c ≠ 0 := by rw [hΘ x c hxP hcP]; exact (memC c).1 hc
      have Θcw : Θ.mat c w ≠ 0 := by rw [hΘ c w hcP hwP]; exact hcw
      have Θxw : Θ.mat x w = 0 := by rw [hΘ x w hxP hwP]; exact hxw
      have dis : (∀ j, Θ.At x j → ¬ Θ.At x' j) ∨ (∀ j, Θ.At x j → ¬ Θ.At m j) := by
        by_contra hn; push Not at hn
        exact Θ.two_partners hε hδ hx hxm hx'm r1 r2 Θxc hn.1 hn.2
      have fin : ∀ (q : V) (e : ℤ), (q = x' ∨ q = m) → (e = 1 ∨ e = -1) →
          (∀ z, Θ.mat x z = e * Θ.mat q z) → w ≠ q → (∀ j, Θ.At x j → ¬ Θ.At q j) →
          ∃ γ : ℤ, (γ = 1 ∨ γ = -1) ∧ ∀ z ∈ P, z ≠ w → z ≠ x → z ≠ x' → z ≠ m → S w z = γ * S x z := by
        intro q e hq he rq hwq hd
        obtain ⟨γ, hγ, hz⟩ := Θ.disj_rel he rq hd Θxc Θcw hwx hwq Θxw
        refine ⟨γ, hγ, fun z hz' h1 h2 h3 h4 => ?_⟩
        have hzq : z ≠ q := by rcases hq with rfl | rfl; exacts [h3, h4]
        rw [← hΘ w z hwP hz', ← hΘ x z hxP hz']; exact hz z h1 h2 hzq
      rcases dis with d | d
      · exact fin x' ε (Or.inl rfl) hε r1 hwx' d
      · exact fin m δ (Or.inr rfl) hδ r2 hwm d
    by_cases hw2 : ∃ w2, w2 ∉ C ∧ w2 ≠ x ∧ w2 ≠ x' ∧ w2 ≠ m ∧ w2 ≠ w ∧ S w w2 ≠ 0
    · obtain ⟨w2, h1, h2, h3, h4, h5, h6⟩ := hw2
      have hPc' : (C ∪ {x, x', m, w, w2}).card < Fintype.card V := by
        have := Finset.card_union_le C {x, x', m, w, w2}
        have : ({x, x', m, w, w2} : Finset V).card ≤ 5 := Finset.card_le_five
        omega
      set P : Finset V := C ∪ {x, x', m, w, w2} with hP
      have hPc : P.card < Fintype.card V := hPc'
      obtain ⟨γ, -, hz⟩ := key P Finset.subset_union_left (by simp [hP]) (by simp [hP]) (by simp [hP])
        (by simp [hP]) hPc
      apply h6
      rw [hz w2 (by simp [hP]) h5 h2 h3 h4]
      have : S x w2 = 0 := by by_contra e; exact h1 ((memC w2).2 e)
      rw [this, mul_zero]
    · push Not at hw2
      have hPc' : (C ∪ {x, x', m, w}).card < Fintype.card V := by
        have := Finset.card_union_le C {x, x', m, w}
        have : ({x, x', m, w} : Finset V).card ≤ 4 := Finset.card_le_four
        omega
      set P : Finset V := C ∪ {x, x', m, w} with hP
      have hPc : P.card < Fintype.card V := hPc'
      obtain ⟨γ, hγ, hz⟩ := key P Finset.subset_union_left (by simp [hP]) (by simp [hP]) (by simp [hP])
        (by simp [hP]) hPc
      apply hQ
      refine ⟨fun y hy => ?_, fun c' hc' => ?_⟩
      · by_cases e1 : y = x
        · subst e1; rw [h.skew, hxw, neg_zero]
        by_cases e2 : y = x'
        · subst e2; rw [h.skew, zx' w hxw, neg_zero]
        by_cases e3 : y = m
        · subst e3; rw [h.skew, zm w hxw, neg_zero]
        by_cases e4 : y = w
        · subst e4; exact h.diag y
        exact hw2 y hy e1 e2 e3 e4
      · have hc'P : c' ∈ P := Finset.mem_union_left _ hc'
        have n1 : c' ≠ w := fun e => hwC (e ▸ hc')
        have n2 : c' ≠ x := fun e => hxC (e ▸ hc')
        have n3 : c' ≠ x' := fun e => hx'C (e ▸ hc')
        have n4 : c' ≠ m := fun e => hmC (e ▸ hc')
        rw [hz c' hc'P n1 n2 n3 n4]
        exact mul_ne_zero (sign_ne hγ) ((memC c').1 hc')
  -- the vertices around `C`
  set M := Finset.univ.filter (fun z => z ∉ C ∧ ∃ c ∈ C, S c z ≠ 0) with hM
  have memM : ∀ z, z ∈ M ↔ z ∉ C ∧ ∃ c ∈ C, S c z ≠ 0 := fun z => by simp [hM]
  have QM : ∀ z ∈ M, Q z := by
    intro z hz
    obtain ⟨hzC, c, hc, hcz⟩ := (memM z).1 hz
    by_cases e1 : z = x; · subst e1; exact Qx
    by_cases e2 : z = x'; · subst e2; exact Qx'
    by_cases e3 : z = m; · subst e3; exact Qm
    exact claim z hzC e1 e2 e3 c hc hcz
  rcases Nat.lt_or_ge M.card 5 with hM5 | hM5
  · have hKc' : (C ∪ M).card < Fintype.card V := by have := Finset.card_union_le C M; omega
    set K := C ∪ M with hK
    have hKc : K.card < Fintype.card V := hKc'
    have hxK : x ∈ K := Finset.mem_union_right _ ((memM x).2 ⟨hxC, c0, hc0, by
      rw [h.skew]; exact neg_ne_zero.2 ((memC c0).1 hc0)⟩)
    refine h.closed_small K hKc hxK (fun y hy z hz => ?_)
    have hzC : z ∉ C := fun e => hz (Finset.mem_union_left _ e)
    rcases Finset.mem_union.1 hy with hyC | hyM
    · by_contra e; exact hz (Finset.mem_union_right _ ((memM z).2 ⟨hzC, y, hyC, e⟩))
    · exact (QM y hyM).1 z hzC
  · obtain ⟨M', hM', hM'5⟩ := Finset.exists_subset_card_eq hM5
    have hPc' : (insert c0 M').card < Fintype.card V := by have := Finset.card_insert_le c0 M'; omega
    set P := insert c0 M' with hP
    have hPc : P.card < Fintype.card V := hPc'
    obtain ⟨Θ, hΘ, -, -⟩ := h.snd P hPc
    have hc0P : c0 ∈ P := Finset.mem_insert_self _ _
    have := Θ.nonadj_nbrs_le_four (c := c0) M' (fun u hu => by
        rw [hΘ c0 u hc0P (Finset.mem_insert_of_mem hu), h.skew]
        exact neg_ne_zero.2 ((QM u (hM' hu)).2 c0 hc0))
      (fun u hu u' hu' _ => by
        rw [hΘ u u' (Finset.mem_insert_of_mem hu) (Finset.mem_insert_of_mem hu')]
        exact (QM u (hM' hu)).1 u' ((memM u').1 (hM' hu')).1)
    omega

/-- A vertex whose row is `±` the row of `x` belongs to the exact pair. -/
lemma no_row_twin {x x' w : V} {ε γ : ℤ} (hε : ε = 1 ∨ ε = -1) (hγ : γ = 1 ∨ γ = -1) (hx : x ≠ x')
    (hex : Exact S x x' ε) (hwx : w ≠ x) (hwx' : w ≠ x') (hrow : ∀ z, S w z = γ * S x z) : False := by
  have hγγ := sq_sign hγ
  refine h.no_third hε hγ hx (Ne.symm hwx) (Ne.symm hwx') hex ⟨⟨?_, ?_⟩, fun z _ _ => ?_⟩
  · rw [h.skew, hrow, h.diag, mul_zero, neg_zero]
  · rw [hrow, h.diag, mul_zero]
  · rw [hrow, ← mul_assoc, hγγ, one_mul]

/-- **Witness lemma.** In a fibre system of a small full subquiver containing the pair, its neighbours and a
vertex `w` adjacent to the neighbourhood which is not `±` a twin of `x` inside `P`, the pair shares a triangle. -/
lemma share_of_witness {x x' c w : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε)
    {P : Finset V} {Θ : FibSys V} (hΘ : ∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v)
    (hout : ∀ u z, z ∉ P → Θ.mat u z = 0) (hxP : x ∈ P) (hx'P : x' ∈ P) (hcP : c ∈ P) (hwP : w ∈ P)
    (hCP : ∀ z, S x z ≠ 0 → z ∈ P) (hxc : S x c ≠ 0) (hcw : S c w ≠ 0) (hxw : S x w = 0)
    (hwx : w ≠ x) (hwx' : w ≠ x')
    (hwit : (∃ v ∈ P, v ≠ w ∧ v ≠ x ∧ v ≠ x' ∧ S x v = 0 ∧ S w v ≠ 0) ∨ (∀ z, S x z = 0 → z ≠ w → S w z = 0)) :
    ∃ j, Θ.At x j ∧ Θ.At x' j := by
  by_contra hn; push Not at hn
  have hrow := h.pair_row_snd hx hex hΘ hout hxP hx'P
  have Θxc : Θ.mat x c ≠ 0 := by rw [hΘ x c hxP hcP]; exact hxc
  have Θcw : Θ.mat c w ≠ 0 := by rw [hΘ c w hcP hwP]; exact hcw
  have Θxw : Θ.mat x w = 0 := by rw [hΘ x w hxP hwP]; exact hxw
  obtain ⟨δ, hδ, hz⟩ := Θ.disj_rel hε hrow hn Θxc Θcw hwx hwx' Θxw
  have hzS : ∀ z ∈ P, z ≠ w → z ≠ x → z ≠ x' → S w z = δ * S x z := fun z hzP h1 h2 h3 => by
    rw [← hΘ w z hwP hzP, ← hΘ x z hxP hzP]; exact hz z h1 h2 h3
  rcases hwit with ⟨v, hvP, h1, h2, h3, h4, h5⟩ | hall
  · exact h5 (by rw [hzS v hvP h1 h2 h3, h4, mul_zero])
  · have rx' := h.exact_rowε hx hex
    refine h.no_row_twin hε hδ hx hex hwx hwx' (fun z => ?_)
    by_cases hxz : S x z = 0
    · by_cases hzw : z = w
      · subst hzw; rw [h.diag, hxz, mul_zero]
      · rw [hall z hxz hzw, hxz, mul_zero]
    · have hzP := hCP z hxz
      have h1 : z ≠ w := by rintro rfl; exact hxz hxw
      have h2 : z ≠ x := by rintro rfl; exact hxz (h.diag z)
      have h3 : z ≠ x' := by rintro rfl; exact hxz hex.1.1
      exact hzS z hzP h1 h2 h3

/-- In a fibre system of `S ∖ x`, the triangles of `x'` contain only `x'` and neighbours of `x`. -/
lemma xtri_sub {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε) {Φ : FibSys V}
    (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    {j : Φ.J} (hj : Φ.At x' j) {z : V} (hz : Φ.At z j) : z = x' ∨ S x z ≠ 0 := by
  by_cases hzx' : z = x'
  · exact Or.inl hzx'
  right
  intro hxz
  have hzx : z ≠ x := by rintro rfl; obtain ⟨i, hi⟩ := hz; exact hΦx j i hi
  have rx' := h.exact_rowε hx hex
  have hx'z : S x' z = 0 := by
    have := rx' z; rw [hxz] at this; rcases hε with rfl | rfl <;> linarith
  have h0 : Φ.mat x' z = 0 := by rw [hΦ x' z (Ne.symm hx) hzx]; exact hx'z
  obtain ⟨δ, hδ, e⟩ := Φ.nonadj_rel hj hz (Ne.symm hzx') h0
  refine h.no_row_twin hε (show δ * ε = 1 ∨ δ * ε = -1 by
    rcases hδ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num) hx hex hzx hzx' (fun w => ?_)
  have hεε := sq_sign hε
  by_cases hwx : w = x
  · subst hwx; rw [h.skew, hxz, h.diag]; ring
  by_cases hwx' : w = x'
  · subst hwx'; rw [h.skew, hx'z, hex.1.1]; ring
  by_cases hwz : w = z
  · subst hwz; rw [h.diag, hxz]; ring
  rw [← hΦ z w hzx hwx, e w hwx' hwz, hΦ x' w (Ne.symm hx) hwx, rx' w,
    show δ * ε * (ε * S x' w) = δ * (ε * ε) * S x' w by ring, hεε, mul_one]

/-- **Re-insertion of an exact pair** via a gadget `Φg` correct on the rows of `x, x'`. -/
lemma glue_pair {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε)
    {Φ : FibSys V} (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    (Φg : FibSys V) (hmeet : ∀ j, ∃ i, x ∈ Φg.F j i)
    (hrow : ∀ a y, (a = x ∨ a = x') → Φg.mat a y = S a y)
    (hX1 : ∀ j i z, z ∈ Φg.F j i → z = x ∨ z = x' ∨ S x z ≠ 0)
    (hC1 : ∀ b j i, S x b ≠ 0 → b ∈ Φg.F j i → (Φg.F j i).card = 1 ∧ ∀ k l, b ∈ Φg.F k l → k = j)
    (hC2 : ∀ b b', S x b ≠ 0 → S x b' ≠ 0 → Φg.mat b b' =
      ∑ j : {j : Φ.J // Φ.Meets (fun v => v = x ∨ v = x') j}, Φ.contrib j.1 b b') : False := by
  have rx' := h.exact_rowε hx hex
  have nzx' : ∀ z, S x z ≠ 0 → S x' z ≠ 0 := fun z e e' => e (by rw [rx', e', mul_zero])
  have hxB : ¬ S x x ≠ 0 := fun e => e (h.diag x)
  have hx'B : ¬ S x x' ≠ 0 := fun e => e hex.1.1
  let G : GlueX V :=
    { A := fun v => v = x ∨ v = x'
      B := fun v => S x v ≠ 0
      Φ := Φg
      Ψ := Φ
      disjAB := by rintro v (rfl | rfl); exacts [hxB, hx'B]
      X1 := fun j _ i z hz => by
        rcases hX1 j i z hz with e | e | e
        · exact Or.inl (Or.inl e)
        · exact Or.inl (Or.inr e)
        · exact Or.inr e
      X2 := by
        rintro j ⟨i0, v, hv, hvA⟩ i z hz
        have hx'j : Φ.At x' j := by
          rcases hvA with rfl | rfl
          · exact absurd hv (hΦx j i0)
          · exact ⟨i0, hv⟩
        rcases h.xtri_sub hε hx hex hΦ hΦx hx'j ⟨i, hz⟩ with e | e
        · exact Or.inl (Or.inr e)
        · exact Or.inr e
      C1 := by
        intro b j j' i i' _ hj' hb hb'
        have hbB : S x b ≠ 0 := by
          rcases hX1 j i b hb with rfl | rfl | e
          · exact absurd ⟨i', b, hb', Or.inl rfl⟩ hj'
          · exact absurd ⟨i', b, hb', Or.inr rfl⟩ hj'
          · exact e
        obtain ⟨c1, u1⟩ := hC1 b j i hbB hb
        have hbx : b ≠ x := by rintro rfl; exact hbB (h.diag b)
        have hΦx'b : Φ.mat x' b ≠ 0 := by rw [hΦ x' b (Ne.symm hx) hbx]; exact nzx' b hbB
        obtain ⟨r, hr1, ⟨l, hl⟩⟩ := Φ.exists_at_of_ne hΦx'b
        have hrj' : r ≠ j' := by
          rintro rfl; obtain ⟨m, hm⟩ := hr1; exact hj' ⟨m, x', hm, Or.inr rfl⟩
        refine ⟨c1, by rw [Φ.card_one_of_two (Ne.symm hrj') hb' hl]; exact Finset.card_singleton b,
          fun k l' hk hbk => u1 k l' hbk, fun k l' hk hbk => ?_⟩
        rcases Φ.at_two ⟨l, hl⟩ ⟨i', hb'⟩ ⟨l', hbk⟩ with e | e | e
        · exact absurd e hrj'
        · exfalso; subst e; obtain ⟨m, hm⟩ := hr1; exact hk ⟨m, x', hm, Or.inr rfl⟩
        · exact e.symm }
  have hsideΦ : ∀ b b', G.sideΦ b b' = Φg.mat b b' := by
    intro b b'
    unfold GlueX.sideΦ
    rw [FibSys.mat_eq_sum]
    exact GlueData.sum_sub_of_zero _ (fun j => Φg.contrib j b b') (fun j hj => absurd (by
      obtain ⟨i, hi⟩ := hmeet j; exact ⟨i, x, hi, Or.inl rfl⟩) hj)
  apply h.nondec
  refine G.glue_dec S h.skew (fun a y ha => hrow a y ha) (fun u y hu hu' => ?_) (fun b b' hb hb' => ?_)
    (fun b b' hb hb' => ?_)
  · have hux : u ≠ x := fun e => hu (Or.inl e)
    by_cases hyx : y = x
    · subst hyx
      rw [FibSys.mat_eq_sum, Finset.sum_eq_zero fun j _ => Φ.contrib_of_not_mem' (hΦx j) u, h.skew]
      have : S y u = 0 := by by_contra e; exact hu' e
      rw [this, neg_zero]
    · exact hΦ u y hux hyx
  · exact hΦ b b' (by rintro rfl; exact hb (h.diag b)) (by rintro rfl; exact hb' (h.diag b'))
  · rw [hsideΦ]; exact hC2 b b' hb hb'

/-- Neighbour data of an exact pair (small `C`). -/
lemma pair_signs {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε) :
    (∀ b b', S x b = 1 → S x b' = 1 → b = b') ∧ (∀ b b', S x b = -1 → S x b' = -1 → b = b') := by
  constructor
  · intro b b' e e'
    exact Finset.card_le_one.1 (h.side_le_one hε (Or.inl rfl) hx hex) b (by simp [e]) b' (by simp [e'])
  · intro b b' e e'
    exact Finset.card_le_one.1 (h.side_le_one hε (Or.inr rfl) hx hex) b (by simp [e]) b' (by simp [e'])

/-- The `C2` condition for an exact pair reduces to the pair `(o, i)`. -/
lemma C2_of_oi {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε)
    (f g : V → V → ℤ) (hf : ∀ b b', f b' b = -f b b') (hg : ∀ b b', g b' b = -g b b')
    (hf0 : ∀ b, f b b = 0) (hg0 : ∀ b, g b b = 0)
    (hoi : ∀ b b', S x b = 1 → S x b' = -1 → f b b' = g b b') :
    ∀ b b', S x b ≠ 0 → S x b' ≠ 0 → f b b' = g b b' := by
  obtain ⟨u1, u2⟩ := h.pair_signs hε hx hex
  intro b b' hb hb'
  rcases h.simple x b with e | e | e
  · exact absurd e hb
  · rcases h.simple x b' with e' | e' | e'
    · exact absurd e' hb'
    · rw [u1 b b' e e', hf0, hg0]
    · exact hoi b b' e e'
  · rcases h.simple x b' with e' | e' | e'
    · exact absurd e' hb'
    · rw [hf, hg, hoi b' b e' e]
    · rw [u2 b b' e e', hf0, hg0]

/-- **Re-insertion of exact twins** when the triangles of `x'` in `Φ_x` realize `o → i`. -/
lemma glue_twin {x x' : V} (hx : x ≠ x') (hex : Exact S x x' 1) {Φ : FibSys V}
    (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    (hC : ∀ b b', S x b = 1 → S x b' = -1 →
      ∑ j : {j : Φ.J // Φ.Meets (fun v => v = x ∨ v = x') j}, Φ.contrib j.1 b b' = 1) : False := by
  set O := Finset.univ.filter (fun c => S x c = 1) with hO
  set I := Finset.univ.filter (fun c => S x c = -1) with hI
  have hO1 : O.card ≤ 1 := h.side_le_one (Or.inl rfl) (Or.inl rfl) hx hex
  have hI1 : I.card ≤ 1 := h.side_le_one (Or.inl rfl) (Or.inr rfl) hx hex
  have memO : ∀ c, c ∈ O ↔ S x c = 1 := fun c => by simp [hO]
  have memI : ∀ c, c ∈ I ↔ S x c = -1 := fun c => by simp [hI]
  have rx' : ∀ z, S x z = 1 * S x' z := h.exact_rowε hx hex
  have xO : x ∉ O := fun e => by rw [memO, h.diag] at e; norm_num at e
  have x'O : x' ∉ O := fun e => by rw [memO, hex.1.1] at e; norm_num at e
  have xI : x ∉ I := fun e => by rw [memI, h.diag] at e; norm_num at e
  have x'I : x' ∉ I := fun e => by rw [memI, hex.1.1] at e; norm_num at e
  have OI : Disjoint O I := Finset.disjoint_left.2 fun c h1 h2 => by
    rw [memO] at h1; rw [memI, h1] at h2; norm_num at h2
  have d01 : Disjoint ({x, x'} : Finset V) O := by
    rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [xO, x'O]
  have d02 : Disjoint ({x, x'} : Finset V) I := by
    rw [Finset.disjoint_left]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl; exacts [xI, x'I]
  let F : Fin 3 → Finset V := ![{x, x'}, O, I]
  have hc : ∀ i, (F i).card ≤ 2 := by
    intro i; fin_cases i
    · exact Finset.card_le_two
    · show O.card ≤ 2; omega
    · show I.card ≤ 2; omega
  have hd : ∀ i i', i ≠ i' → Disjoint (F i) (F i') := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> simp at hii
    exacts [d01, d02, d01.symm, OI, d02.symm, OI.symm]
  let Φg := FibSys.one F hc hd
  have mx : x ∈ F 0 := by simp [F]
  have mx' : x' ∈ F 0 := by simp [F]
  have rowg : ∀ a y, a ∈ F 0 → Φg.mat a y = S x y := by
    intro a y ha
    rw [FibSys.one_mat F hc hd ha y]
    show ind01 (y ∈ O) - ind01 (y ∈ I) = S x y
    rcases h.simple x y with e | e | e
    · rw [ind01_f (by rw [memO, e]; norm_num), ind01_f (by rw [memI, e]; norm_num), e]; rfl
    · rw [ind01_t ((memO y).2 e), ind01_f (by rw [memI, e]; norm_num), e]; rfl
    · rw [ind01_f (by rw [memO, e]; norm_num), ind01_t ((memI y).2 e), e]; rfl
  have card1 : ∀ i b, S x b ≠ 0 → b ∈ F i → (F i).card = 1 := by
    intro i b hb hbi
    fin_cases i
    · exfalso; change b ∈ ({x, x'} : Finset V) at hbi
      rw [Finset.mem_insert, Finset.mem_singleton] at hbi
      rcases hbi with rfl | rfl; exacts [hb (h.diag b), hb hex.1.1]
    · exact le_antisymm hO1 (Finset.card_pos.2 ⟨b, hbi⟩)
    · exact le_antisymm hI1 (Finset.card_pos.2 ⟨b, hbi⟩)
  refine h.glue_pair (Or.inl rfl) hx hex hΦ hΦx Φg (fun _ => ⟨0, mx⟩) (fun a y ha => ?_)
    (fun j i z hz => ?_) (fun b j i hb hbj => ⟨card1 i b hb hbj, fun k l _ => rfl⟩) ?_
  · rcases ha with rfl | rfl
    · exact rowg a y mx
    · rw [rowg a y mx', rx' y, one_mul]
  · change z ∈ F i at hz
    fin_cases i
    · change z ∈ ({x, x'} : Finset V) at hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · right; right; rw [(memO z).1 hz]; norm_num
    · right; right; rw [(memI z).1 hz]; norm_num
  · refine h.C2_of_oi (Or.inl rfl) hx hex _ _ (fun b b' => Φg.mat_skew' b b') (fun b b' => sumA_skew b b')
      (fun b => Φg.mat_self b) (fun b => Finset.sum_eq_zero fun j _ => Φ.contrib_self j.1 b)
      (fun b b' e e' => ?_)
    rw [hC b b' e e']
    have hb1 : b ∈ F 1 := (memO b).2 e
    rw [FibSys.one_mat F hc hd hb1 b']
    show ind01 (b' ∈ I) - ind01 (b' ∈ ({x, x'} : Finset V)) = 1
    rw [ind01_t ((memI b').2 e'), ind01_f (fun hm => Finset.disjoint_left.1 d02 hm ((memI b').2 e'))]; rfl

/-- **Re-insertion of exact anti-twins** when the triangles of `x'` in `Φ_x` contribute nothing to `(o, i)`. -/
lemma glue_anti {x x' : V} (hx : x ≠ x') (hex : Exact S x x' (-1)) {Φ : FibSys V}
    (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    (hC : ∀ b b', S x b = 1 → S x b' = -1 →
      ∑ j : {j : Φ.J // Φ.Meets (fun v => v = x ∨ v = x') j}, Φ.contrib j.1 b b' = 0) : False := by
  set O := Finset.univ.filter (fun c => S x c = 1) with hO
  set I := Finset.univ.filter (fun c => S x c = -1) with hI
  have hO1 : O.card ≤ 1 := h.side_le_one (Or.inr rfl) (Or.inl rfl) hx hex
  have hI1 : I.card ≤ 1 := h.side_le_one (Or.inr rfl) (Or.inr rfl) hx hex
  have memO : ∀ c, c ∈ O ↔ S x c = 1 := fun c => by simp [hO]
  have memI : ∀ c, c ∈ I ↔ S x c = -1 := fun c => by simp [hI]
  have rx' : ∀ z, S x z = -1 * S x' z := h.exact_rowε hx hex
  have xO : x ∉ O := fun e => by rw [memO, h.diag] at e; norm_num at e
  have x'O : x' ∉ O := fun e => by rw [memO, hex.1.1] at e; norm_num at e
  have xI : x ∉ I := fun e => by rw [memI, h.diag] at e; norm_num at e
  have x'I : x' ∉ I := fun e => by rw [memI, hex.1.1] at e; norm_num at e
  have OI : Disjoint O I := Finset.disjoint_left.2 fun c h1 h2 => by
    rw [memO] at h1; rw [memI, h1] at h2; norm_num at h2
  have sxx' : Disjoint ({x} : Finset V) {x'} := Finset.disjoint_singleton.2 hx
  have sxI : Disjoint ({x} : Finset V) I := Finset.disjoint_singleton_left.2 xI
  have sx'I : Disjoint ({x'} : Finset V) I := Finset.disjoint_singleton_left.2 x'I
  have sxO : Disjoint ({x} : Finset V) O := Finset.disjoint_singleton_left.2 xO
  have sx'O : Disjoint ({x'} : Finset V) O := Finset.disjoint_singleton_left.2 x'O
  let F : Fin 3 → Finset V := ![{x}, {x'}, I]
  let G : Fin 3 → Finset V := ![{x'}, {x}, O]
  have cF : ∀ i v, v ∈ F i → (F i).card = 1 := by
    intro i v hv; fin_cases i
    · exact Finset.card_singleton x
    · exact Finset.card_singleton x'
    · exact le_antisymm hI1 (Finset.card_pos.2 ⟨v, hv⟩)
  have cG : ∀ i v, v ∈ G i → (G i).card = 1 := by
    intro i v hv; fin_cases i
    · exact Finset.card_singleton x'
    · exact Finset.card_singleton x
    · exact le_antisymm hO1 (Finset.card_pos.2 ⟨v, hv⟩)
  have hc : ∀ i, (F i).card ≤ 2 := by
    intro i; fin_cases i
    · show ({x} : Finset V).card ≤ 2; simp
    · show ({x'} : Finset V).card ≤ 2; simp
    · show I.card ≤ 2; omega
  have hc' : ∀ i, (G i).card ≤ 2 := by
    intro i; fin_cases i
    · show ({x'} : Finset V).card ≤ 2; simp
    · show ({x} : Finset V).card ≤ 2; simp
    · show O.card ≤ 2; omega
  have hd : ∀ i i', i ≠ i' → Disjoint (F i) (F i') := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> simp at hii
    exacts [sxx', sxI, sxx'.symm, sx'I, sxI.symm, sx'I.symm]
  have hd' : ∀ i i', i ≠ i' → Disjoint (G i) (G i') := by
    intro i i' hii
    fin_cases i <;> fin_cases i' <;> simp at hii
    exacts [sxx'.symm, sx'O, sxx', sxO, sx'O.symm, sxO.symm]
  let Φg := FibSys.two F G hc hd hc' hd' (fun v i i' h1 h2 => ⟨cF i v h1, cG i' v h2⟩)
  have mxF : x ∈ F 0 := by simp [F]
  have mxG : x ∈ G 1 := by simp [G]
  have mx'F : x' ∈ F 1 := by simp [F]
  have mx'G : x' ∈ G 0 := by simp [G]
  have eqx : ∀ y, ind01 (y ∈ ({x} : Finset V)) = ind01 (y ∈ ({x} : Finset V)) := fun _ => rfl
  have val : ∀ y, ind01 (y ∈ O) - ind01 (y ∈ I) = S x y := by
    intro y
    rcases h.simple x y with e | e | e
    · rw [ind01_f (by rw [memO, e]; norm_num), ind01_f (by rw [memI, e]; norm_num), e]; rfl
    · rw [ind01_t ((memO y).2 e), ind01_f (by rw [memI, e]; norm_num), e]; rfl
    · rw [ind01_f (by rw [memO, e]; norm_num), ind01_t ((memI y).2 e), e]; rfl
  have inC : ∀ b, S x b ≠ 0 → (∀ k, b ∈ F k → k = 2) ∧ (∀ k, b ∈ G k → k = 2) := by
    intro b hb
    have hbx : b ≠ x := by rintro rfl; exact hb (h.diag b)
    have hbx' : b ≠ x' := by rintro rfl; exact hb hex.1.1
    constructor
    · intro k hk; fin_cases k
      · simp [F] at hk; exact absurd hk hbx
      · simp [F] at hk; exact absurd hk hbx'
      · rfl
    · intro k hk; fin_cases k
      · simp [G] at hk; exact absurd hk hbx'
      · simp [G] at hk; exact absurd hk hbx
      · rfl
  refine h.glue_pair (Or.inr rfl) hx hex hΦ hΦx Φg (fun j => ?_) (fun a y ha => ?_)
    (fun j i z hz => ?_) (fun b j i hb hbj => ?_) ?_
  · cases j
    · exact ⟨1, mxG⟩
    · exact ⟨0, mxF⟩
  · rw [FibSys.two_mat]
    rcases ha with ha | ha <;> rw [ha]
    · rw [FibSys.two_contrib_true F G _ _ _ _ _ mxF, FibSys.two_contrib_false F G _ _ _ _ _ mxG, ← val y]
      show ind01 (y ∈ ({x'} : Finset V)) - ind01 (y ∈ I) + (ind01 (y ∈ O) - ind01 (y ∈ ({x'} : Finset V))) = _
      ring
    · rw [FibSys.two_contrib_true F G _ _ _ _ _ mx'F, FibSys.two_contrib_false F G _ _ _ _ _ mx'G]
      show ind01 (y ∈ I) - ind01 (y ∈ ({x} : Finset V)) + (ind01 (y ∈ ({x} : Finset V)) - ind01 (y ∈ O)) = _
      have := val y; have := rx' y; linarith
  · cases j
    · change z ∈ G i at hz
      fin_cases i
      · simp [G] at hz; exact Or.inr (Or.inl hz)
      · simp [G] at hz; exact Or.inl hz
      · right; right; rw [(memO z).1 hz]; norm_num
    · change z ∈ F i at hz
      fin_cases i
      · simp [F] at hz; exact Or.inl hz
      · simp [F] at hz; exact Or.inr (Or.inl hz)
      · right; right; rw [(memI z).1 hz]; norm_num
  · obtain ⟨iF, iG⟩ := inC b hb
    cases j
    · change b ∈ G i at hbj
      have hi := iG i hbj; subst hi
      refine ⟨cG 2 b hbj, fun k l hk => ?_⟩
      cases k
      · rfl
      · exfalso; change b ∈ F l at hk; have := iF l hk; subst this
        exact Finset.disjoint_left.1 OI hbj hk
    · change b ∈ F i at hbj
      have hi := iF i hbj; subst hi
      refine ⟨cF 2 b hbj, fun k l hk => ?_⟩
      cases k
      · exfalso; change b ∈ G l at hk; have := iG l hk; subst this
        exact Finset.disjoint_left.1 OI hk hbj
      · rfl
  · refine h.C2_of_oi (Or.inr rfl) hx hex _ _ (fun b b' => Φg.mat_skew' b b') (fun b b' => sumA_skew b b')
      (fun b => Φg.mat_self b) (fun b => Finset.sum_eq_zero fun j _ => Φ.contrib_self j.1 b)
      (fun b b' e e' => ?_)
    rw [hC b b' e e', FibSys.two_mat]
    obtain ⟨iF, -⟩ := inC b (by rw [e]; norm_num)
    obtain ⟨-, iG'⟩ := inC b' (by rw [e']; norm_num)
    have hbF : ∀ k, b ∉ F k := fun k hk => by
      have := iF k hk; subst this; exact Finset.disjoint_left.1 OI ((memO b).2 e) hk
    have hb'G : ∀ k, b' ∉ G k := fun k hk => by
      have := iG' k hk; subst this; exact Finset.disjoint_left.1 OI hk ((memI b').2 e')
    rw [FibSys.two_contrib_true_out F G _ _ _ _ _ hbF, Φg.contrib_of_not_mem' (s := false) hb'G]; rfl

/-- The vertices adjacent to `x` are `o` and `i`. -/
lemma nbr_oi {x x' o i : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε)
    (ho : S x o = 1) (hi : S x i = -1) (z : V) (hz : S x z ≠ 0) : z = o ∨ z = i := by
  obtain ⟨u1, u2⟩ := h.pair_signs hε hx hex
  rcases h.simple x z with e | e | e
  · exact absurd e hz
  · exact Or.inl (u1 z o e ho)
  · exact Or.inr (u2 z i e hi)

/-- The twin gadget in a fibre system of a small subquiver. -/
lemma twin_gadget {x x' o i : V} (hx : x ≠ x') (hex : Exact S x x' 1) (ho : S x o = 1) (hi : S x i = -1)
    {P : Finset V} {Θ : FibSys V} (hΘ : ∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v)
    (hout : ∀ u z, z ∉ P → Θ.mat u z = 0) (hxP : x ∈ P) (hoP : o ∈ P) (hiP : i ∈ P)
    {t : Θ.J} {k : Fin 3} (hxt : x ∈ Θ.F t k) (hx't : x' ∈ Θ.F t k) :
    (∀ v, Θ.At v t → v = x ∨ v = x' ∨ v = o ∨ v = i) ∧ o ∈ Θ.F t (k + 1) ∧ i ∈ Θ.F t (k + 2) ∧
      (∀ r l, x ∈ Θ.F r l → r = t) := by
  have only := Θ.only_of_mate hxt hx't hx
  have rowx : ∀ v, Θ.mat x v = Θ.contrib t x v := Θ.mat_of_only only
  have Θxo : Θ.mat x o = 1 := by rw [hΘ x o hxP hoP]; exact ho
  have Θxi : Θ.mat x i = -1 := by rw [hΘ x i hxP hiP]; exact hi
  refine ⟨fun v ⟨l, hl⟩ => ?_, Θ.mem_of_contrib_pos hxt (by rw [← rowx, Θxo]; norm_num),
    Θ.mem_of_contrib_neg hxt (by rw [← rowx, Θxi]; norm_num), only⟩
  have hxv := Θ.contrib_row hxt v
  by_cases hlk : l = k
  · subst hlk
    have sub : ({x, x', v} : Finset V) ⊆ Θ.F t l := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    by_contra hn; push Not at hn
    have c3 : ({x, x', v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hx, Ne.symm hn.1]), Finset.card_pair (Ne.symm hn.2.1)]
    have := Finset.card_le_card sub; have := Θ.card_le t l; omega
  · have hvP : v ∈ P → S x v ≠ 0 → v = o ∨ v = i := fun _ e => h.nbr_oi (Or.inl rfl) hx hex ho hi v e
    have hne : Θ.mat x v ≠ 0 := by rw [rowx]; exact Θ.contrib_ne_zero hxt hl (Ne.symm hlk)
    have hvP' : v ∈ P := by by_contra hn; exact hne (hout x v hn)
    rcases hvP hvP' (by rw [← hΘ x v hxP hvP']; exact hne) with e | e
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr e))

set_option maxHeartbeats 1000000 in
/-- **Residual case R1** (twins whose neighbours `o, i` lie in different triangles of `x'` in `Φ_x`). -/
lemma resid_twin {x x' o i : V} (hx : x ≠ x') (hex : Exact S x x' 1) {Φ : FibSys V}
    (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    (ho : S x o = 1) (hi : S x i = -1) (hno : ¬ ∃ r, Φ.At x' r ∧ Φ.At o r ∧ Φ.At i r) : False := by
  have h8 := h.card8
  have rx : ∀ z, S x' z = S x z := fun z => by rw [h.exact_rowε hx hex z, one_mul]
  have nbr := h.nbr_oi (Or.inl rfl) hx hex ho hi
  have hox : o ≠ x := by rintro rfl; rw [h.diag] at ho; norm_num at ho
  have hix : i ≠ x := by rintro rfl; rw [h.diag] at hi; norm_num at hi
  have hox' : o ≠ x' := by rintro rfl; rw [hex.1.1] at ho; norm_num at ho
  have hix' : i ≠ x' := by rintro rfl; rw [hex.1.1] at hi; norm_num at hi
  have hoi : o ≠ i := by rintro rfl; rw [ho] at hi; norm_num at hi
  have Φx'o : Φ.mat x' o = 1 := by rw [hΦ x' o (Ne.symm hx) hox, rx, ho]
  have Φx'i : Φ.mat x' i = -1 := by rw [hΦ x' i (Ne.symm hx) hix, rx, hi]
  obtain ⟨ro, hx'ro, horo⟩ := Φ.exists_at_of_ne (by rw [Φx'o]; norm_num : Φ.mat x' o ≠ 0)
  obtain ⟨ri, hx'ri, hiri⟩ := Φ.exists_at_of_ne (by rw [Φx'i]; norm_num : Φ.mat x' i ≠ 0)
  have hiro : ¬ Φ.At i ro := fun e => hno ⟨ro, hx'ro, horo, e⟩
  have hori : ¬ Φ.At o ri := fun e => hno ⟨ri, hx'ri, e, hiri⟩
  have vro : ∀ v, Φ.At v ro → v = x' ∨ v = o := by
    intro v hv
    rcases h.xtri_sub (Or.inl rfl) hx hex hΦ hΦx hx'ro hv with e | e
    · exact Or.inl e
    · rcases nbr v e with rfl | rfl; exacts [Or.inr rfl, absurd hv hiro]
  have vri : ∀ v, Φ.At v ri → v = x' ∨ v = i := by
    intro v hv
    rcases h.xtri_sub (Or.inl rfl) hx hex hΦ hΦx hx'ri hv with e | e
    · exact Or.inl e
    · rcases nbr v e with rfl | rfl; exacts [absurd hv hori, Or.inr rfl]
  have nbv : ∀ (c : V) (rc : Φ.J), c ≠ x → (∀ v, Φ.At v rc → v = x' ∨ v = c) → ∀ w, w ≠ x → S c w ≠ 0 →
      w = x' ∨ ∃ q, q ≠ rc ∧ Φ.At c q ∧ Φ.At w q := by
    intro c rc hcx vrc w hwx hw
    obtain ⟨q, h1, h2⟩ := Φ.exists_at_of_ne (show Φ.mat c w ≠ 0 by rw [hΦ c w hcx hwx]; exact hw)
    by_cases hq : q = rc
    · subst hq; rcases vrc w h2 with e | e
      · exact Or.inl e
      · subst e; exact absurd (h.diag w) hw
    · exact Or.inr ⟨q, hq, h1, h2⟩
  have nbo := nbv o ro hox vro
  have nbi := nbv i ri hix vri
  have closedK : (∀ w, w ≠ x → w ≠ x' → w ≠ i → S o w = 0) → (∀ w, w ≠ x → w ≠ x' → w ≠ o → S i w = 0) →
      False := by
    intro c1 c2
    have c4 : ({x, x', o, i} : Finset V).card ≤ 4 := Finset.card_le_four
    refine h.closed_small {x, x', o, i} (by omega) (Finset.mem_insert_self x _) (fun y hy z hz => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
    rcases hy with rfl | rfl | rfl | rfl
    · by_contra e; rcases nbr z e with rfl | rfl; exacts [hz.2.2.1 rfl, hz.2.2.2 rfl]
    · by_contra e; rw [rx] at e; rcases nbr z e with rfl | rfl; exacts [hz.2.2.1 rfl, hz.2.2.2 rfl]
    · exact c1 z hz.1 hz.2.1 hz.2.2.2
    · exact c2 z hz.1 hz.2.1 hz.2.2.1
  have rowS : ∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → S x w = 0 := fun w h1 h2 h3 h4 => by
    by_contra e; rcases nbr w e with rfl | rfl; exacts [h3 rfl, h4 rfl]
  -- the local view through a small subquiver forces the twin gadget
  have local_ : ∀ (w : V), w ≠ x → w ≠ x' → w ≠ o → w ≠ i → ∀ c, (c = o ∨ c = i) → S c w ≠ 0 →
      ∀ (P : Finset V), {x, x', o, i, w} ⊆ P → P.card < Fintype.card V →
      ((∃ v ∈ P, v ≠ w ∧ v ≠ x ∧ v ≠ x' ∧ S x v = 0 ∧ S w v ≠ 0) ∨
        (∀ z, S x z = 0 → z ≠ w → S w z = 0)) →
      ∃ Θ : FibSys V, (∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v) ∧ (∀ u z, z ∉ P → Θ.mat u z = 0) ∧
        ∃ t k, x ∈ Θ.F t k ∧ x' ∈ Θ.F t k ∧ (∀ v, Θ.At v t → v = x ∨ v = x' ∨ v = o ∨ v = i) ∧
          o ∈ Θ.F t (k + 1) ∧ i ∈ Θ.F t (k + 2) := by
    intro w h1 h2 h3 h4 c hc hcw P hsub hPc hwit
    obtain ⟨Θ, hΘ, -, hout⟩ := h.snd P hPc
    have hxP : x ∈ P := hsub (by simp)
    have hx'P : x' ∈ P := hsub (by simp)
    have hoP : o ∈ P := hsub (by simp)
    have hiP : i ∈ P := hsub (by simp)
    have hwP : w ∈ P := hsub (by simp)
    have hcP : c ∈ P := by rcases hc with e | e <;> rw [e]; exacts [hoP, hiP]
    have hxc : S x c ≠ 0 := by rcases hc with e | e <;> rw [e]; rw [ho]; norm_num; rw [hi]; norm_num
    obtain ⟨j, hxj, hx'j⟩ := h.share_of_witness (Or.inl rfl) hx hex hΘ hout hxP hx'P hcP hwP (fun z hz => by
        rcases nbr z hz with e | e <;> rw [e]; exacts [hoP, hiP]) hxc hcw
      (rowS w h1 h2 h3 h4) h1 h2 hwit
    have hrow := h.pair_row_snd hx hex hΘ hout hxP hx'P
    have Θxo : Θ.mat x o ≠ 0 := by rw [hΘ x o hxP hoP, ho]; norm_num
    rcases Θ.pair_cases (Or.inl rfl) hx hrow Θxo with ⟨-, t, k, hxt, hx't⟩ | ⟨e, -⟩ | hd
    · obtain ⟨g1, g2, g3, -⟩ := h.twin_gadget hx hex ho hi hΘ hout hxP hoP hiP hxt hx't
      exact ⟨Θ, hΘ, hout, t, k, hxt, hx't, g1, g2, g3⟩
    · norm_num at e
    · exact absurd hx'j (hd j hxj)
  by_cases hoi0 : S o i = 0
  · ---------------- Case B: `o ≁ i`
    have pat : ∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → (S o w ≠ 0 ∨ S i w ≠ 0) → S o w = 1 ∧ S i w = -1 := by
      intro w h1 h2 h3 h4 hw
      obtain ⟨c, hc, hcw⟩ : ∃ c, (c = o ∨ c = i) ∧ S c w ≠ 0 := by
        rcases hw with e | e; exacts [⟨o, Or.inl rfl, e⟩, ⟨i, Or.inr rfl, e⟩]
      have fin : ∀ P : Finset V, {x, x', o, i, w} ⊆ P → P.card < Fintype.card V →
          ((∃ v ∈ P, v ≠ w ∧ v ≠ x ∧ v ≠ x' ∧ S x v = 0 ∧ S w v ≠ 0) ∨
            (∀ z, S x z = 0 → z ≠ w → S w z = 0)) → S o w = 1 ∧ S i w = -1 := by
        intro P hsub hPc hwit
        obtain ⟨Θ, hΘ, hout, t, k, hxt, hx't, g1, g2, g3⟩ := local_ w h1 h2 h3 h4 c hc hcw P hsub hPc hwit
        have hoP : o ∈ P := hsub (by simp)
        have hiP : i ∈ P := hsub (by simp)
        have hwP : w ∈ P := hsub (by simp)
        have Θoi : Θ.mat o i = 0 := by rw [hΘ o i hoP hiP]; exact hoi0
        have cti : Θ.contrib t o i = 1 := by rw [Θ.contrib_eval g2 g3]; fin_cases k <;> decide
        -- `o` lies in a second triangle `s` cancelling `o → i`
        obtain ⟨s', hs't, hs'⟩ : ∃ s', s' ≠ t ∧ Θ.contrib s' o i ≠ 0 := by
          by_contra hn; push Not at hn
          have := Θoi
          rw [FibSys.mat_eq_sum, Fintype.sum_eq_single t (fun r hr => hn r hr), cti] at this
          norm_num at this
        obtain ⟨os', is'⟩ := Θ.at_of_contrib hs'
        have o2 := two_tris (Ne.symm hs't) ⟨k + 1, g2⟩ os'
        have i2 := two_tris (Ne.symm hs't) ⟨k + 2, g3⟩ is'
        have Θoi' : Θ.mat o i = Θ.contrib t o i + Θ.contrib s' o i :=
          Θ.mat_eq_two (Ne.symm hs't) (fun r h1 h2 l hl => by rcases o2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) i
        have cs' : Θ.contrib s' o i = -1 := by rw [Θoi, cti] at Θoi'; linarith
        have hwt : ¬ Θ.At w t := fun e => by rcases g1 w e with e | e | e | e; exacts [h1 e, h2 e, h3 e, h4 e]
        have hcw' : Θ.mat c w ≠ 0 := by
          rw [hΘ c w (by rcases hc with e | e <;> rw [e]; exacts [hoP, hiP]) hwP]
          exact hcw
        obtain ⟨r, hcr, hwr⟩ := Θ.exists_at_of_ne hcw'
        have hrs : r = s' := by
          rcases hc with rfl | rfl
          · rcases o2 r hcr with e | e; exacts [absurd (e ▸ hwr) hwt, e]
          · rcases i2 r hcr with e | e; exacts [absurd (e ▸ hwr) hwt, e]
        subst hrs
        obtain ⟨a, ha⟩ := os'; obtain ⟨b, hb⟩ := is'; obtain ⟨c', hc'⟩ := hwr
        have oS : Θ.F r a = {o} := Θ.card_one_of_two hs't ha g2
        have iS : Θ.F r b = {i} := Θ.card_one_of_two hs't hb g3
        have hab : a ≠ b := by rintro rfl; rw [oS, Finset.mem_singleton] at hb; exact hoi hb.symm
        have hac : a ≠ c' := by rintro rfl; rw [oS, Finset.mem_singleton] at hc'; exact h3 hc'
        have hbc : b ≠ c' := by rintro rfl; rw [iS, Finset.mem_singleton] at hc'; exact h4 hc'
        have e1 := Θ.contrib_third ha hb hc' hab hac hbc
        have e2 := Θ.contrib_third hb ha hc' (Ne.symm hab) hbc hac
        have e3 := Θ.contrib_skew r o i
        have nt : ∀ z, Θ.contrib t z w = 0 := fun z => Θ.contrib_of_not_mem' (fun l hl => hwt ⟨l, hl⟩) z
        have mo := Θ.mat_eq_two (Ne.symm hs't) (fun r' h1 h2 l hl => by
          rcases o2 r' ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w
        have mi := Θ.mat_eq_two (Ne.symm hs't) (fun r' h1 h2 l hl => by
          rcases i2 r' ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) w
        rw [hΘ o w hoP hwP] at mo
        rw [hΘ i w hiP hwP] at mi
        rw [nt] at mo mi
        constructor <;> linarith
      by_cases hw2 : ∃ w2, w2 ≠ x ∧ w2 ≠ x' ∧ w2 ≠ o ∧ w2 ≠ i ∧ w2 ≠ w ∧ S w w2 ≠ 0
      · obtain ⟨w2, k1, k2, k3, k4, k5, k6⟩ := hw2
        exact fin {x, x', o, i, w, w2} (sub5_6 x x' o i w w2)
          (by have : ({x, x', o, i, w, w2} : Finset V).card ≤ 6 := by
                have := Finset.card_insert_le x {x', o, i, w, w2}
                have := Finset.card_le_five (a := x') (b := o) (c := i) (d := w) (e := w2); omega
              omega)
          (Or.inl ⟨w2, by simp, k5, k1, k2, rowS w2 k1 k2 k3 k4, k6⟩)
      · push Not at hw2
        have c5 : ({x, x', o, i, w} : Finset V).card ≤ 5 := Finset.card_le_five
        refine fin {x, x', o, i, w} (fun z hz => hz) (by omega) (Or.inr fun z hz hzw => ?_)
        by_cases e1 : z = x
        · subst e1; rw [h.skew, rowS w h1 h2 h3 h4, neg_zero]
        by_cases e2 : z = x'
        · subst e2; rw [h.skew, rx, rowS w h1 h2 h3 h4, neg_zero]
        by_cases e3 : z = o
        · subst e3; rw [ho] at hz; norm_num at hz
        by_cases e4 : z = i
        · subst e4; rw [hi] at hz; norm_num at hz
        exact hw2 z e1 e2 e3 e4 hzw
    by_cases hU : ∃ w, w ≠ x ∧ w ≠ x' ∧ w ≠ o ∧ w ≠ i ∧ (S o w ≠ 0 ∨ S i w ≠ 0)
    · obtain ⟨w, h1, h2, h3, h4, hw⟩ := hU
      obtain ⟨pw1, pw2⟩ := pat w h1 h2 h3 h4 hw
      rcases nbo w h1 (by rw [pw1]; norm_num) with e | ⟨so, hso, oso, wso⟩
      · exact h2 e
      rcases nbi w h1 (by rw [pw2]; norm_num) with e | ⟨si, hsi, isi, wsi⟩
      · exact h2 e
      have o2 := two_tris (Ne.symm hso) horo oso
      have i2 := two_tris (Ne.symm hsi) hiri isi
      have notro : ∀ z, z ≠ x' → z ≠ o → ¬ Φ.At z ro := fun z a b e => by
        rcases vro z e with e' | e'; exacts [a e', b e']
      have notri : ∀ z, z ≠ x' → z ≠ i → ¬ Φ.At z ri := fun z a b e => by
        rcases vri z e with e' | e'; exacts [a e', b e']
      have Φo : ∀ z, z ≠ x' → z ≠ o → Φ.mat o z = Φ.contrib so o z := fun z a b => by
        rw [Φ.mat_eq_two (Ne.symm hso) (fun r h1 h2 l hl => by rcases o2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) z,
          Φ.contrib_of_not_mem' (fun l hl => notro z a b ⟨l, hl⟩) o, zero_add]
      have Φi : ∀ z, z ≠ x' → z ≠ i → Φ.mat i z = Φ.contrib si i z := fun z a b => by
        rw [Φ.mat_eq_two (Ne.symm hsi) (fun r h1 h2 l hl => by rcases i2 r ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) z,
          Φ.contrib_of_not_mem' (fun l hl => notri z a b ⟨l, hl⟩) i, zero_add]
      have hsosi : so ≠ si := by
        intro e; subst e
        have c0 : Φ.contrib so o i = 0 := by rw [← Φo i hix' hoi.symm, hΦ o i hox hix]; exact hoi0
        obtain ⟨a, ha⟩ := oso; obtain ⟨b, hb⟩ := isi
        have hab : a = b := by
          by_contra hab; exact Φ.contrib_ne_zero ha hb hab c0
        subst hab
        have := Φ.mat_eq_of_same (Φ.same_of_pair ha hb hoi) x'
        rw [hΦ o x' hox (Ne.symm hx), hΦ i x' hix (Ne.symm hx), h.skew, h.skew x' i, rx, rx, ho, hi] at this
        norm_num at this
      have w2 := two_tris hsosi wso wsi
      -- `w` has no neighbours besides `o, i`
      have hwrow : ∀ z, S w z = -1 * S x z := by
        intro z
        by_cases e1 : z = o; · subst e1; rw [h.skew, pw1, ho]; norm_num
        by_cases e2 : z = i; · subst e2; rw [h.skew, pw2, hi]; norm_num
        have hxz : S x z = 0 := by by_contra e; rcases nbr z e with e' | e'; exacts [e1 e', e2 e']
        rw [hxz, mul_zero]
        by_contra hwz
        have hzx : z ≠ x := by rintro rfl; rw [h.skew, rowS w h1 h2 h3 h4] at hwz; exact hwz neg_zero
        have hzx' : z ≠ x' := by rintro rfl; rw [h.skew, rx, rowS w h1 h2 h3 h4] at hwz; exact hwz neg_zero
        have hzw : z ≠ w := by rintro rfl; exact hwz (h.diag z)
        obtain ⟨r, hwr, hzr⟩ := Φ.exists_at_of_ne (show Φ.mat w z ≠ 0 by rw [hΦ w z h1 hzx]; exact hwz)
        -- `z` is a neighbour of `o` (if `r = so`) or of `i` (if `r = si`), hence has the same pattern as `w`
        have key : ∀ (c : V) (sc : Φ.J), c ≠ x → (c = o ∨ c = i) → Φ.At c sc → Φ.At z sc → z ≠ c →
            S c z ≠ 0 := by
          intro c sc hcx hc hcs hzs hzc hcz0
          obtain ⟨δ, hδ, e⟩ := Φ.nonadj_rel hcs hzs (Ne.symm hzc) (by rw [hΦ c z hcx hzx]; exact hcz0)
          have e' := e x' (by rcases hc with rfl | rfl; exacts [hox'.symm, hix'.symm]) hzx'.symm
          rw [hΦ z x' hzx (Ne.symm hx), hΦ c x' hcx (Ne.symm hx)] at e'
          have hcx'0 : S c x' ≠ 0 := by
            rw [h.skew, rx]; rcases hc with rfl | rfl
            · rw [ho]; norm_num
            · rw [hi]; norm_num
          have : S z x' ≠ 0 := by rw [e']; exact mul_ne_zero (sign_ne hδ) hcx'0
          apply this; rw [h.skew, rx, hxz, neg_zero]
        have pz : S o z = 1 ∧ S i z = -1 := by
          refine pat z hzx hzx' e1 e2 ?_
          rcases w2 r hwr with rfl | rfl
          · exact Or.inl (key o r hox (Or.inl rfl) oso hzr e1)
          · exact Or.inr (key i r hix (Or.inr rfl) isi hzr e2)
        have cso : Φ.contrib so w z = 0 := by
          by_cases hzs : Φ.At z so
          · obtain ⟨k, hk⟩ := oso
            have m1 := Φ.mem_of_contrib_pos hk (by rw [← Φo w h2 h3, hΦ o w hox h1, pw1]; norm_num)
            have m2 := Φ.mem_of_contrib_pos hk (by rw [← Φo z hzx' e1, hΦ o z hox hzx, pz.1]; norm_num)
            exact Φ.contrib_same m1 m2
          · exact Φ.contrib_of_not_mem' (fun l hl => hzs ⟨l, hl⟩) w
        have csi : Φ.contrib si w z = 0 := by
          by_cases hzs : Φ.At z si
          · obtain ⟨k, hk⟩ := isi
            have m1 := Φ.mem_of_contrib_neg hk (by rw [← Φi w h2 h4, hΦ i w hix h1, pw2]; norm_num)
            have m2 := Φ.mem_of_contrib_neg hk (by rw [← Φi z hzx' e2, hΦ i z hix hzx, pz.2]; norm_num)
            exact Φ.contrib_same m1 m2
          · exact Φ.contrib_of_not_mem' (fun l hl => hzs ⟨l, hl⟩) w
        apply hwz
        rw [← hΦ w z h1 hzx, Φ.mat_eq_two hsosi (fun r' a b l hl => by
          rcases w2 r' ⟨l, hl⟩ with e | e; exacts [a e, b e]) z, cso, csi, add_zero]
      exact h.no_row_twin (Or.inl rfl) (Or.inr rfl) hx hex h1 h2 hwrow
    · push Not at hU
      refine closedK (fun w a b c => ?_) (fun w a b c => ?_)
      · by_cases e : w = o
        · subst e; exact h.diag w
        · exact (hU w a b e c).1
      · by_cases e : w = i
        · subst e; exact h.diag w
        · exact (hU w a b c e).2
  · ---------------- Case A: `o ∼ i`
    obtain ⟨q, hoq, hiq⟩ := Φ.exists_at_of_ne (show Φ.mat o i ≠ 0 by rw [hΦ o i hox hix]; exact hoi0)
    have hqro : q ≠ ro := fun e => hiro (e ▸ hiq)
    have hqri : q ≠ ri := fun e => hori (e ▸ hoq)
    have o2 := two_tris (Ne.symm hqro) horo hoq
    have i2 := two_tris (Ne.symm hqri) hiri hiq
    by_cases hz : ∃ z, Φ.At z q ∧ z ≠ o ∧ z ≠ i
    · obtain ⟨z, hzq, hzo, hzi⟩ := hz
      have hzx : z ≠ x := by rintro rfl; obtain ⟨l, hl⟩ := hzq; exact hΦx q l hl
      have hzx' : z ≠ x' := by
        rintro rfl; exact hqro (Φ.share_one (Or.inl Φx'o) hzq hx'ro hoq horo)
      have hxz : S x z = 0 := rowS z hzx hzx' hzo hzi
      obtain ⟨a, ha⟩ := hoq; obtain ⟨b, hb⟩ := hiq; obtain ⟨c, hc⟩ := hzq
      obtain ⟨ma, hma⟩ := horo; obtain ⟨mb, hmb⟩ := hiri
      have oS : Φ.F q a = {o} := Φ.card_one_of_two hqro ha hma
      have iS : Φ.F q b = {i} := Φ.card_one_of_two hqri hb hmb
      have hab : a ≠ b := by rintro rfl; rw [oS, Finset.mem_singleton] at hb; exact hoi hb.symm
      have hac : a ≠ c := by rintro rfl; rw [oS, Finset.mem_singleton] at hc; exact hzo hc
      have hbc : b ≠ c := by rintro rfl; rw [iS, Finset.mem_singleton] at hc; exact hzi hc
      have e1 := Φ.contrib_third ha hb hc hab hac hbc
      have e2 := Φ.contrib_third hb ha hc (Ne.symm hab) hbc hac
      have e3 := Φ.contrib_skew q o i
      have zro : ¬ Φ.At z ro := fun e => by rcases vro z e with e' | e'; exacts [hzx' e', hzo e']
      have zri : ¬ Φ.At z ri := fun e => by rcases vri z e with e' | e'; exacts [hzx' e', hzi e']
      have mo : ∀ y, ¬ Φ.At y ro → Φ.mat o y = Φ.contrib q o y := fun y hy => by
        rw [Φ.mat_eq_two (Ne.symm hqro) (fun r' a' b' l hl => by
          rcases o2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) y,
          Φ.contrib_of_not_mem' (fun l hl => hy ⟨l, hl⟩) o, zero_add]
      have mi : ∀ y, ¬ Φ.At y ri → Φ.mat i y = Φ.contrib q i y := fun y hy => by
        rw [Φ.mat_eq_two (Ne.symm hqri) (fun r' a' b' l hl => by
          rcases i2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) y,
          Φ.contrib_of_not_mem' (fun l hl => hy ⟨l, hl⟩) i, zero_add]
      have Soi : S o i = Φ.contrib q o i := by rw [← hΦ o i hox hix, mo i hiro]
      have Soz : S o z = -Φ.contrib q o i := by rw [← hΦ o z hox hzx, mo z zro, e1]
      have Siz : S i z = Φ.contrib q o i := by rw [← hΦ i z hix hzx, mi z zri, e2, e3, neg_neg]
      have hτ : Φ.contrib q o i = 1 ∨ Φ.contrib q o i = -1 := by
        rcases h.simple o i with e | e | e
        · exact absurd e hoi0
        · exact Or.inl (Soi ▸ e)
        · exact Or.inr (Soi ▸ e)
      by_cases hw2 : ∃ w2, w2 ≠ x ∧ w2 ≠ x' ∧ w2 ≠ o ∧ w2 ≠ i ∧ w2 ≠ z ∧ S z w2 ≠ 0
      · obtain ⟨w2, k1, k2, k3, k4, k5, k6⟩ := hw2
        have hcard : ({x, x', o, i, z, w2} : Finset V).card < Fintype.card V := by
          have := Finset.card_insert_le x {x', o, i, z, w2}
          have := Finset.card_le_five (a := x') (b := o) (c := i) (d := z) (e := w2); omega
        obtain ⟨Θ, hΘ, hout, t, k, hxt, hx't, g1, g2, g3⟩ := local_ z hzx hzx' hzo hzi o (Or.inl rfl)
          (by rw [Soz]; exact neg_ne_zero.2 (sign_ne hτ)) {x, x', o, i, z, w2} (sub5_6 x x' o i z w2) hcard
          (Or.inl ⟨w2, by simp, k5, k1, k2, rowS w2 k1 k2 k3 k4, k6⟩)
        have mo' : o ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mi' : i ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mz' : z ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mw2' : w2 ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have hzt : ¬ Θ.At z t := fun e => by rcases g1 z e with e | e | e | e; exacts [hzx e, hzx' e, hzo e, hzi e]
        have hw2t : ¬ Θ.At w2 t := fun e => by rcases g1 w2 e with e | e | e | e; exacts [k1 e, k2 e, k3 e, k4 e]
        obtain ⟨so, hzso, hoso⟩ := Θ.exists_at_of_ne (show Θ.mat z o ≠ 0 by
          rw [hΘ z o mz' mo', h.skew, Soz]; simp [sign_ne hτ])
        obtain ⟨si, hzsi, hisi⟩ := Θ.exists_at_of_ne (show Θ.mat z i ≠ 0 by
          rw [hΘ z i mz' mi', h.skew, Siz]; exact neg_ne_zero.2 (sign_ne hτ))
        have hsot : so ≠ t := fun e => hzt (e ▸ hzso)
        have hsit : si ≠ t := fun e => hzt (e ▸ hzsi)
        have oo2 := two_tris (Ne.symm hsot) ⟨k + 1, g2⟩ hoso
        have ii2 := two_tris (Ne.symm hsit) ⟨k + 2, g3⟩ hisi
        have hsosi : so ≠ si := by
          intro e; subst e
          have Θoi := Θ.mat_eq_two (Ne.symm hsot) (fun r' a' b' l hl => by
            rcases oo2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) i
          rw [hΘ o i mo' mi', Soi] at Θoi
          have ct : Θ.contrib t o i = 1 := by rw [Θ.contrib_eval g2 g3]; fin_cases k <;> decide
          obtain ⟨a', ha'⟩ := hoso; obtain ⟨b', hb'⟩ := hisi
          have oS' : Θ.F so a' = {o} := Θ.card_one_of_two hsot ha' g2
          have hab' : a' ≠ b' := by rintro rfl; rw [oS', Finset.mem_singleton] at hb'; exact hoi hb'.symm
          have cs := Θ.contrib_ne_zero ha' hb' hab'
          rcases Θ.contrib_abs_le so o i with e | e | e
          · exact cs e
          · rw [ct, e] at Θoi; rcases hτ with e' | e' <;> rw [e'] at Θoi <;> norm_num at Θoi
          · rw [ct, e] at Θoi; rcases hτ with e' | e' <;> rw [e'] at Θoi <;> norm_num at Θoi
        have zz := two_tris hsosi hzso hzsi
        obtain ⟨r, hzr, hw2r⟩ := Θ.exists_at_of_ne (show Θ.mat z w2 ≠ 0 by
          rw [hΘ z w2 mz' mw2']; exact k6)
        -- `w2` is not a neighbour of `o` (resp. `i`)
        have notnb : ∀ (cc : V) (rc : Φ.J), cc ≠ x → (cc = o ∨ cc = i) → (∀ v, Φ.At v rc → v = x' ∨ v = cc) →
            (∀ r', Φ.At cc r' → r' = rc ∨ r' = q) → S cc w2 = 0 := by
          intro cc rc hcx hcc vrc c2
          by_contra hcw
          rcases nbv cc rc hcx vrc w2 k1 hcw with e | ⟨q', hq', hcq', hwq'⟩
          · exact k2 e
          have := c2 q' hcq'
          rcases this with e | e
          · exact hq' e
          subst e
          obtain ⟨c'', hc''⟩ := hwq'
          have hc''c : c'' = c := by
            have n1 : c'' ≠ a := by rintro rfl; rw [oS, Finset.mem_singleton] at hc''; exact k3 hc''
            have n2 : c'' ≠ b := by rintro rfl; rw [iS, Finset.mem_singleton] at hc''; exact k4 hc''
            obtain ⟨d, -, -, hd⟩ := fin3_third hab
            have f1 : c = d := by rcases hd c with e | e | e; exacts [absurd e.symm hac, absurd e.symm hbc, e]
            rcases hd c'' with e | e | e; exacts [absurd e n1, absurd e n2, e.trans f1.symm]
          rw [hc''c] at hc''
          apply k6
          rw [← hΦ z w2 hzx k1, Φ.mat_eq_of_same (Φ.same_of_pair hc hc'' k5.symm) w2, Φ.mat_self]
        rcases zz r hzr with rfl | rfl
        · have h0 : Θ.mat o w2 = 0 := by
            rw [hΘ o w2 mo' mw2']; exact notnb o ro hox (Or.inl rfl) vro o2
          rcases Θ.nonadj_in_tri hoso hw2r (Ne.symm k3) h0 with ⟨l, hl, hl'⟩ | ⟨t2, ht2, hot2, hwt2, -, -⟩
          · rw [Θ.card_one_of_two hsot hl g2, Finset.mem_singleton] at hl'; exact k3 hl'
          · rcases oo2 t2 hot2 with e | e
            · subst e; exact hw2t hwt2
            · exact ht2 e
        · have h0 : Θ.mat i w2 = 0 := by
            rw [hΘ i w2 mi' mw2']; exact notnb i ri hix (Or.inr rfl) vri i2
          rcases Θ.nonadj_in_tri hisi hw2r (Ne.symm k4) h0 with ⟨l, hl, hl'⟩ | ⟨t2, ht2, hit2, hwt2, -, -⟩
          · rw [Θ.card_one_of_two hsit hl g3, Finset.mem_singleton] at hl'; exact k4 hl'
          · rcases ii2 t2 hit2 with e | e
            · subst e; exact hw2t hwt2
            · exact ht2 e
      · push Not at hw2
        refine h.no_row_twin (Or.inl rfl) hτ hx hex hzx hzx' (fun w => ?_)
        by_cases e1 : w = o; · subst e1; rw [ho, mul_one, h.skew, Soz, neg_neg]
        by_cases e2 : w = i; · subst e2; rw [hi, h.skew, Siz]; ring
        have hxw : S x w = 0 := by by_contra e; rcases nbr w e with e' | e'; exacts [e1 e', e2 e']
        rw [hxw, mul_zero]
        by_cases e3 : w = x; · subst e3; rw [h.skew, hxz, neg_zero]
        by_cases e4 : w = x'; · subst e4; rw [h.skew, rx, hxz, neg_zero]
        by_cases e5 : w = z; · subst e5; exact h.diag w
        exact hw2 w e3 e4 e1 e2 e5
    · push Not at hz
      refine closedK (fun w a b c => ?_) (fun w a b c => ?_)
      · by_contra e
        rcases nbo w a e with e' | ⟨q', hq', hoq', hwq'⟩
        · exact b e'
        rcases o2 q' hoq' with e'' | e''
        · exact hq' e''
        subst e''
        have hwo : w ≠ o := by rintro rfl; exact e (h.diag w)
        exact c (hz w hwq' hwo)
      · by_contra e
        rcases nbi w a e with e' | ⟨q', hq', hiq', hwq'⟩
        · exact b e'
        rcases i2 q' hiq' with e'' | e''
        · exact hq' e''
        subst e''
        have := hz w hwq' c; subst this; exact e (h.diag w)

/-- The anti-twin (crossing) gadget in a fibre system of a small subquiver. -/
lemma anti_gadget {x x' o i : V} (hx : x ≠ x') (hex : Exact S x x' (-1)) (ho : S x o = 1) (hi : S x i = -1)
    {P : Finset V} {Θ : FibSys V} (hΘ : ∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v)
    (hout : ∀ u z, z ∉ P → Θ.mat u z = 0) (hxP : x ∈ P) (hx'P : x' ∈ P) (hoP : o ∈ P) (hiP : i ∈ P)
    {s t : Θ.J} (hts : t ≠ s) (h1 : Θ.At x s) (h2 : Θ.At x' s) (h3 : Θ.At x t) (h4 : Θ.At x' t)
    (hx2 : ∀ r, Θ.At x r → r = s ∨ r = t) (hns : ∀ i, ¬ (x ∈ Θ.F s i ∧ x' ∈ Θ.F s i))
    (hnt : ∀ i, ¬ (x ∈ Θ.F t i ∧ x' ∈ Θ.F t i)) :
    ∃ go gi : Θ.J, go ≠ gi ∧ (∀ r, Θ.At x r → r = go ∨ r = gi) ∧ Θ.At o go ∧ Θ.At i gi ∧
      (∀ v, Θ.At v go → v = x ∨ v = x' ∨ v = o) ∧ (∀ v, Θ.At v gi → v = x ∨ v = x' ∨ v = i) := by
  have Θxx' : Θ.mat x x' = 0 := by rw [hΘ x x' hxP hx'P]; exact hex.1.1
  obtain ⟨hst, uniq, wh⟩ := Θ.cross_where hts h1 h2 h3 h4 hx2 hns hnt Θxx'
  have Θxo : Θ.mat x o = 1 := by rw [hΘ x o hxP hoP]; exact ho
  have Θxi : Θ.mat x i = -1 := by rw [hΘ x i hxP hiP]; exact hi
  have hox' : o ≠ x' := by rintro rfl; rw [hex.1.1] at ho; norm_num at ho
  have hix' : i ≠ x' := by rintro rfl; rw [hex.1.1] at hi; norm_num at hi
  have hox : o ≠ x := by rintro rfl; rw [h.diag] at ho; norm_num at ho
  have hix : i ≠ x := by rintro rfl; rw [h.diag] at hi; norm_num at hi
  obtain ⟨u1, -⟩ := h.pair_signs (Or.inr rfl) hx hex
  -- the vertices of the triangle of `o`
  have verts : ∀ go gi : Θ.J, go ≠ gi → (go = s ∨ go = t) → (∀ r, Θ.At x r → r = go ∨ r = gi) →
      Θ.At o go → ¬ Θ.At o gi → ∀ v, Θ.At v go → v = x ∨ v = x' ∨ v = o := by
    intro go gi hgg hgo xr ogo ogi v ⟨l, hl⟩
    by_cases hvx : v = x; · exact Or.inl hvx
    by_cases hvx' : v = x'; · exact Or.inr (Or.inl hvx')
    right; right
    obtain ⟨l', hl'⟩ := ogo
    have e := uniq go hgo v o l l' hvx' hvx hox' hox hl hl'
    subst e
    by_cases hvgi : Θ.At v gi
    · obtain ⟨m, hm⟩ := hvgi
      have := Θ.card_one_of_two hgg hl hm
      rw [this, Finset.mem_singleton] at hl'; exact hl'.symm
    · have hother : ∀ r, r ≠ go → r ≠ gi → ∀ l, x ∉ Θ.F r l := fun r a b l hl => by
        rcases xr r ⟨l, hl⟩ with e | e; exacts [a e, b e]
      have mv := Θ.mat_eq_two hgg hother v
      have mo := Θ.mat_eq_two hgg hother o
      rw [Θ.contrib_of_not_mem' (fun m hm => hvgi ⟨m, hm⟩) x] at mv
      rw [Θ.contrib_of_not_mem' (fun m hm => ogi ⟨m, hm⟩) x] at mo
      obtain ⟨a, ha⟩ : Θ.At x go := by rcases hgo with rfl | rfl; exacts [h1, h3]
      have same : Θ.contrib go x v = Θ.contrib go x o := by
        rw [Θ.contrib_eval ha hl, Θ.contrib_eval ha hl']
      have hv : Θ.mat x v = 1 := by rw [mv, same, ← mo, Θxo]
      have hvP : v ∈ P := by by_contra hn; rw [hout x v hn] at hv; norm_num at hv
      exact u1 v o (by rw [← hΘ x v hxP hvP]; exact hv) ho
  rcases wh o hox' (by rw [Θxo]; norm_num) with ⟨os, ot, eo⟩ | ⟨ot, os, eo⟩ <;>
    rcases wh i hix' (by rw [Θxi]; norm_num) with ⟨is, it, ei⟩ | ⟨it, is, ei⟩
  · exfalso; rw [Θxo] at eo; rw [Θxi] at ei; linarith
  · have xr : ∀ r, Θ.At x r → r = s ∨ r = t := hx2
    refine ⟨s, t, Ne.symm hts, xr, os, it, verts s t (Ne.symm hts) (Or.inl rfl) xr os ot, ?_⟩
    -- the triangle of `i`: same argument with `-1`
    intro v ⟨l, hl⟩
    by_cases hvx : v = x; · exact Or.inl hvx
    by_cases hvx' : v = x'; · exact Or.inr (Or.inl hvx')
    right; right
    obtain ⟨l', hl'⟩ := it
    have e := uniq t (Or.inr rfl) v i l l' hvx' hvx hix' hix hl hl'
    subst e
    by_cases hvs : Θ.At v s
    · obtain ⟨m, hm⟩ := hvs
      have := Θ.card_one_of_two hts hl hm
      rw [this, Finset.mem_singleton] at hl'; exact hl'.symm
    · have hother : ∀ r, r ≠ s → r ≠ t → ∀ l, x ∉ Θ.F r l := fun r a b l hl => by
        rcases hx2 r ⟨l, hl⟩ with e | e; exacts [a e, b e]
      have mv := Θ.mat_eq_two (Ne.symm hts) hother v
      have mi := Θ.mat_eq_two (Ne.symm hts) hother i
      rw [Θ.contrib_of_not_mem' (fun m hm => hvs ⟨m, hm⟩) x] at mv
      rw [Θ.contrib_of_not_mem' (fun m hm => is ⟨m, hm⟩) x] at mi
      obtain ⟨a, ha⟩ := h3
      have same : Θ.contrib t x v = Θ.contrib t x i := by
        rw [Θ.contrib_eval ha hl, Θ.contrib_eval ha hl']
      have hv : Θ.mat x v = -1 := by rw [mv, same, ← mi, Θxi]
      have hvP : v ∈ P := by by_contra hn; rw [hout x v hn] at hv; norm_num at hv
      exact (h.pair_signs (Or.inr rfl) hx hex).2 v i (by rw [← hΘ x v hxP hvP]; exact hv) hi
  · have xr : ∀ r, Θ.At x r → r = t ∨ r = s := fun r hr => (hx2 r hr).symm
    refine ⟨t, s, hts, xr, ot, is, verts t s hts (Or.inr rfl) xr ot os, ?_⟩
    intro v ⟨l, hl⟩
    by_cases hvx : v = x; · exact Or.inl hvx
    by_cases hvx' : v = x'; · exact Or.inr (Or.inl hvx')
    right; right
    obtain ⟨l', hl'⟩ := is
    have e := uniq s (Or.inl rfl) v i l l' hvx' hvx hix' hix hl hl'
    subst e
    by_cases hvt : Θ.At v t
    · obtain ⟨m, hm⟩ := hvt
      have := Θ.card_one_of_two (Ne.symm hts) hl hm
      rw [this, Finset.mem_singleton] at hl'; exact hl'.symm
    · have hother : ∀ r, r ≠ s → r ≠ t → ∀ l, x ∉ Θ.F r l := fun r a b l hl => by
        rcases hx2 r ⟨l, hl⟩ with e | e; exacts [a e, b e]
      have mv := Θ.mat_eq_two (Ne.symm hts) hother v
      have mi := Θ.mat_eq_two (Ne.symm hts) hother i
      rw [Θ.contrib_of_not_mem' (fun m hm => hvt ⟨m, hm⟩) x] at mv
      rw [Θ.contrib_of_not_mem' (fun m hm => it ⟨m, hm⟩) x] at mi
      obtain ⟨a, ha⟩ := h1
      have same : Θ.contrib s x v = Θ.contrib s x i := by
        rw [Θ.contrib_eval ha hl, Θ.contrib_eval ha hl']
      have hv : Θ.mat x v = -1 := by rw [mv, same, ← mi, Θxi]
      have hvP : v ∈ P := by by_contra hn; rw [hout x v hn] at hv; norm_num at hv
      exact (h.pair_signs (Or.inr rfl) hx hex).2 v i (by rw [← hΘ x v hxP hvP]; exact hv) hi
  · exfalso; rw [Θxo] at eo; rw [Θxi] at ei; linarith

set_option maxHeartbeats 1000000 in
/-- **Residual case R2** (anti-twins whose neighbours `o, i` lie in one triangle of `x'` in `Φ_x`). -/
lemma resid_anti {x x' o i : V} (hx : x ≠ x') (hex : Exact S x x' (-1)) {Φ : FibSys V}
    (hΦ : ∀ u v, u ≠ x → v ≠ x → Φ.mat u v = S u v) (hΦx : ∀ j i, x ∉ Φ.F j i)
    (ho : S x o = 1) (hi : S x i = -1) {r : Φ.J} (hx'r : Φ.At x' r) (hor : Φ.At o r) (hir : Φ.At i r) :
    False := by
  have h8 := h.card8
  have rx : ∀ z, S x' z = -S x z := fun z => by have := h.exact_rowε hx hex z; linarith
  have nbr := h.nbr_oi (Or.inr rfl) hx hex ho hi
  have hox : o ≠ x := by rintro rfl; rw [h.diag] at ho; norm_num at ho
  have hix : i ≠ x := by rintro rfl; rw [h.diag] at hi; norm_num at hi
  have hox' : o ≠ x' := by rintro rfl; rw [hex.1.1] at ho; norm_num at ho
  have hix' : i ≠ x' := by rintro rfl; rw [hex.1.1] at hi; norm_num at hi
  have hoi : o ≠ i := by rintro rfl; rw [ho] at hi; norm_num at hi
  have Φx'o : Φ.mat x' o = -1 := by rw [hΦ x' o (Ne.symm hx) hox, rx, ho]
  have Φx'i : Φ.mat x' i = 1 := by rw [hΦ x' i (Ne.symm hx) hix, rx, hi]; norm_num
  have vr : ∀ v, Φ.At v r → v = x' ∨ v = o ∨ v = i := by
    intro v hv
    rcases h.xtri_sub (Or.inr rfl) hx hex hΦ hΦx hx'r hv with e | e
    · exact Or.inl e
    · rcases nbr v e with e' | e'; exacts [Or.inr (Or.inl e'), Or.inr (Or.inr e')]
  have cxo : Φ.contrib r x' o = -1 := by
    rw [← Φ.mat_eq_contrib_of_share (Or.inr Φx'o) hx'r hor]; exact Φx'o
  have cxi : Φ.contrib r x' i = 1 := by
    rw [← Φ.mat_eq_contrib_of_share (Or.inl Φx'i) hx'r hir]; exact Φx'i
  obtain ⟨k0, hk0⟩ := hx'r
  have cro : Φ.contrib r o i = -1 := by
    rw [Φ.contrib_skew r i o, Φ.contrib_of_pos hk0 cxi cxo]
  have rowS : ∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → S x w = 0 := fun w h1 h2 h3 h4 => by
    by_contra e; rcases nbr w e with rfl | rfl; exacts [h3 rfl, h4 rfl]
  have nbv : ∀ c, c ≠ x → ∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → S c w ≠ 0 →
      ∃ q, q ≠ r ∧ Φ.At c q ∧ Φ.At w q := by
    intro c hcx w h1 h2 h3 h4 hw
    obtain ⟨q, hcq, hwq⟩ := Φ.exists_at_of_ne (show Φ.mat c w ≠ 0 by rw [hΦ c w hcx h1]; exact hw)
    by_cases hq : q = r
    · subst hq; rcases vr w hwq with e | e | e; exacts [absurd e h2, absurd e h3, absurd e h4]
    · exact ⟨q, hq, hcq, hwq⟩
  have closedK : (∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → S o w = 0) →
      (∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → S i w = 0) → False := by
    intro c1 c2
    have c4 : ({x, x', o, i} : Finset V).card ≤ 4 := Finset.card_le_four
    refine h.closed_small {x, x', o, i} (by omega) (Finset.mem_insert_self x _) (fun y hy z hz => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
    rcases hy with rfl | rfl | rfl | rfl
    · by_contra e; rcases nbr z e with rfl | rfl; exacts [hz.2.2.1 rfl, hz.2.2.2 rfl]
    · by_contra e; rw [rx] at e; rcases nbr z (fun e' => e (by rw [e', neg_zero])) with rfl | rfl
      exacts [hz.2.2.1 rfl, hz.2.2.2 rfl]
    · exact c1 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    · exact c2 z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  have local_ : ∀ (w : V), w ≠ x → w ≠ x' → w ≠ o → w ≠ i → ∀ c, (c = o ∨ c = i) → S c w ≠ 0 →
      ∀ (P : Finset V), {x, x', o, i, w} ⊆ P → P.card < Fintype.card V →
      ((∃ v ∈ P, v ≠ w ∧ v ≠ x ∧ v ≠ x' ∧ S x v = 0 ∧ S w v ≠ 0) ∨
        (∀ z, S x z = 0 → z ≠ w → S w z = 0)) →
      ∃ Θ : FibSys V, (∀ u v, u ∈ P → v ∈ P → Θ.mat u v = S u v) ∧ (∀ u z, z ∉ P → Θ.mat u z = 0) ∧
        ∃ go gi : Θ.J, go ≠ gi ∧ (∀ r, Θ.At x r → r = go ∨ r = gi) ∧ Θ.At o go ∧ Θ.At i gi ∧
          (∀ v, Θ.At v go → v = x ∨ v = x' ∨ v = o) ∧ (∀ v, Θ.At v gi → v = x ∨ v = x' ∨ v = i) := by
    intro w h1 h2 h3 h4 c hc hcw P hsub hPc hwit
    obtain ⟨Θ, hΘ, -, hout⟩ := h.snd P hPc
    have hxP : x ∈ P := hsub (by simp)
    have hx'P : x' ∈ P := hsub (by simp)
    have hoP : o ∈ P := hsub (by simp)
    have hiP : i ∈ P := hsub (by simp)
    have hwP : w ∈ P := hsub (by simp)
    have hcP : c ∈ P := by rcases hc with e | e <;> rw [e]; exacts [hoP, hiP]
    have hxc : S x c ≠ 0 := by rcases hc with e | e <;> rw [e]; rw [ho]; norm_num; rw [hi]; norm_num
    obtain ⟨j, hxj, hx'j⟩ := h.share_of_witness (Or.inr rfl) hx hex hΘ hout hxP hx'P hcP hwP (fun z hz => by
        rcases nbr z hz with e | e <;> rw [e]; exacts [hoP, hiP]) hxc hcw
      (rowS w h1 h2 h3 h4) h1 h2 hwit
    have hrow := h.pair_row_snd hx hex hΘ hout hxP hx'P
    have Θxo : Θ.mat x o ≠ 0 := by rw [hΘ x o hxP hoP, ho]; norm_num
    rcases Θ.pair_cases (Or.inr rfl) hx hrow Θxo with ⟨e, -⟩ | ⟨-, s, t, hts, g1, g2, g3, g4, hx2, -, hns, hnt⟩ | hd
    · norm_num at e
    · exact ⟨Θ, hΘ, hout, h.anti_gadget hx hex ho hi hΘ hout hxP hx'P hoP hiP hts g1 g2 g3 g4 hx2 hns hnt⟩
    · exact absurd hx'j (hd j hxj)
  -- triangles of `o` in a local fibre system
  have notin : ∀ (Θ : FibSys V) (go gi : Θ.J) (v : V), v ≠ x → v ≠ x' → v ≠ o → v ≠ i →
      (∀ v, Θ.At v go → v = x ∨ v = x' ∨ v = o) → (∀ v, Θ.At v gi → v = x ∨ v = x' ∨ v = i) →
      ¬ Θ.At v go ∧ ¬ Θ.At v gi := fun Θ go gi v a b c d vgo vgi =>
    ⟨fun e => by rcases vgo v e with e' | e' | e'; exacts [a e', b e', c e'],
     fun e => by rcases vgi v e with e' | e' | e'; exacts [a e', b e', d e']⟩
  by_cases hoi0 : S o i = 0
  · ---------------- Case B: `o ≁ i`: a second common triangle `q` with `o → i`
    obtain ⟨q, hqr, hq⟩ : ∃ q, q ≠ r ∧ Φ.contrib q o i ≠ 0 := by
      by_contra hn; push Not at hn
      have := hΦ o i hox hix
      rw [FibSys.mat_eq_sum, Fintype.sum_eq_single r (fun r' hr' => hn r' hr'), cro, hoi0] at this
      norm_num at this
    obtain ⟨hoq, hiq⟩ := Φ.at_of_contrib hq
    have o2 := two_tris (Ne.symm hqr) hor hoq
    have i2 := two_tris (Ne.symm hqr) hir hiq
    have Φoi := Φ.mat_eq_two (Ne.symm hqr) (fun r' a b l hl => by
      rcases o2 r' ⟨l, hl⟩ with e | e; exacts [a e, b e]) i
    rw [hΦ o i hox hix, hoi0, cro] at Φoi
    have cq : Φ.contrib q o i = 1 := by linarith
    by_cases hz : ∃ z, Φ.At z q ∧ z ≠ o ∧ z ≠ i
    · obtain ⟨z, hzq, hzo, hzi⟩ := hz
      have hzx : z ≠ x := by rintro rfl; obtain ⟨l, hl⟩ := hzq; exact hΦx q l hl
      have hzx' : z ≠ x' := by
        rintro rfl; exact hqr (Φ.share_one (Or.inr Φx'o) hzq ⟨k0, hk0⟩ hoq hor)
      have hzr : ¬ Φ.At z r := fun e => by rcases vr z e with e' | e' | e'; exacts [hzx' e', hzo e', hzi e']
      obtain ⟨a, ha⟩ := hoq; obtain ⟨b, hb⟩ := hiq; obtain ⟨c, hc⟩ := hzq
      obtain ⟨ma, hma⟩ := hor; obtain ⟨mb, hmb⟩ := hir
      have oS : Φ.F q a = {o} := Φ.card_one_of_two hqr ha hma
      have iS : Φ.F q b = {i} := Φ.card_one_of_two hqr hb hmb
      have hab : a ≠ b := by rintro rfl; rw [oS, Finset.mem_singleton] at hb; exact hoi hb.symm
      have hac : a ≠ c := by rintro rfl; rw [oS, Finset.mem_singleton] at hc; exact hzo hc
      have hbc : b ≠ c := by rintro rfl; rw [iS, Finset.mem_singleton] at hc; exact hzi hc
      have e1 := Φ.contrib_third ha hb hc hab hac hbc
      have e2 := Φ.contrib_third hb ha hc (Ne.symm hab) hbc hac
      have e3 := Φ.contrib_skew q o i
      have Soz : S o z = -1 := by
        rw [← hΦ o z hox hzx, Φ.mat_eq_two (Ne.symm hqr) (fun r' a' b' l hl => by
          rcases o2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) z,
          Φ.contrib_of_not_mem' (fun l hl => hzr ⟨l, hl⟩) o, e1, cq]; norm_num
      have Siz : S i z = 1 := by
        rw [← hΦ i z hix hzx, Φ.mat_eq_two (Ne.symm hqr) (fun r' a' b' l hl => by
          rcases i2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) z,
          Φ.contrib_of_not_mem' (fun l hl => hzr ⟨l, hl⟩) i, e2, e3, cq]; norm_num
      have hxz : S x z = 0 := rowS z hzx hzx' hzo hzi
      by_cases hw2 : ∃ w2, w2 ≠ x ∧ w2 ≠ x' ∧ w2 ≠ o ∧ w2 ≠ i ∧ w2 ≠ z ∧ S z w2 ≠ 0
      · obtain ⟨w2, k1, k2, k3, k4, k5, k6⟩ := hw2
        have hcard : ({x, x', o, i, z, w2} : Finset V).card < Fintype.card V := by
          have := Finset.card_insert_le x {x', o, i, z, w2}
          have := Finset.card_le_five (a := x') (b := o) (c := i) (d := z) (e := w2); omega
        obtain ⟨Θ, hΘ, hout, go, gi, hgg, xr, ogo, igi, vgo, vgi⟩ := local_ z hzx hzx' hzo hzi o (Or.inl rfl)
          (by rw [Soz]; norm_num) {x, x', o, i, z, w2} (sub5_6 x x' o i z w2) hcard
          (Or.inl ⟨w2, by simp, k5, k1, k2, rowS w2 k1 k2 k3 k4, k6⟩)
        have mo' : o ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mi' : i ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mz' : z ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        have mw2' : w2 ∈ ({x, x', o, i, z, w2} : Finset V) := by simp
        obtain ⟨zgo, zgi⟩ := notin Θ go gi z hzx hzx' hzo hzi vgo vgi
        obtain ⟨w2go, w2gi⟩ := notin Θ go gi w2 k1 k2 k3 k4 vgo vgi
        have ogi : ¬ Θ.At o gi := fun e => by rcases vgi o e with e' | e' | e'; exacts [hox e', hox' e', hoi e']
        have igo : ¬ Θ.At i go := fun e => by rcases vgo i e with e' | e' | e'; exacts [hix e', hix' e', hoi e'.symm]
        obtain ⟨so, hzso, hoso⟩ := Θ.exists_at_of_ne (show Θ.mat z o ≠ 0 by
          rw [hΘ z o mz' mo', h.skew, Soz]; norm_num)
        obtain ⟨si, hzsi, hisi⟩ := Θ.exists_at_of_ne (show Θ.mat z i ≠ 0 by
          rw [hΘ z i mz' mi', h.skew, Siz]; norm_num)
        have hsogo : so ≠ go := fun e => zgo (e ▸ hzso)
        have hsigi : si ≠ gi := fun e => zgi (e ▸ hzsi)
        have oo2 := two_tris (Ne.symm hsogo) ogo hoso
        have ii2 := two_tris (Ne.symm hsigi) igi hisi
        have hsosi : so ≠ si := by
          intro e; subst e
          have Θoi := Θ.mat_eq_two (Ne.symm hsogo) (fun r' a' b' l hl => by
            rcases oo2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) i
          rw [hΘ o i mo' mi', hoi0, Θ.contrib_of_not_mem' (fun l hl => igo ⟨l, hl⟩) o, zero_add] at Θoi
          obtain ⟨a', ha'⟩ := hoso; obtain ⟨b', hb'⟩ := hisi; obtain ⟨m', hm'⟩ := ogo
          have oS' : Θ.F so a' = {o} := Θ.card_one_of_two hsogo ha' hm'
          have hab' : a' ≠ b' := by rintro rfl; rw [oS', Finset.mem_singleton] at hb'; exact hoi hb'.symm
          exact Θ.contrib_ne_zero ha' hb' hab' Θoi.symm
        have zz := two_tris hsosi hzso hzsi
        obtain ⟨r2, hzr2, hw2r2⟩ := Θ.exists_at_of_ne (show Θ.mat z w2 ≠ 0 by
          rw [hΘ z w2 mz' mw2']; exact k6)
        have notnb : ∀ cc, cc ≠ x → (∀ r', Φ.At cc r' → r' = r ∨ r' = q) → S cc w2 = 0 := by
          intro cc hcx c2
          by_contra hcw
          obtain ⟨q', hq', hcq', hwq'⟩ := nbv cc hcx w2 k1 k2 k3 k4 hcw
          rcases c2 q' hcq' with e | e
          · exact hq' e
          subst e
          obtain ⟨c'', hc''⟩ := hwq'
          have hc''c : c'' = c := by
            have n1 : c'' ≠ a := by rintro rfl; rw [oS, Finset.mem_singleton] at hc''; exact k3 hc''
            have n2 : c'' ≠ b := by rintro rfl; rw [iS, Finset.mem_singleton] at hc''; exact k4 hc''
            obtain ⟨d, -, -, hd⟩ := fin3_third hab
            have f1 : c = d := by rcases hd c with e | e | e; exacts [absurd e.symm hac, absurd e.symm hbc, e]
            rcases hd c'' with e | e | e; exacts [absurd e n1, absurd e n2, e.trans f1.symm]
          rw [hc''c] at hc''
          apply k6
          rw [← hΦ z w2 hzx k1, Φ.mat_eq_of_same (Φ.same_of_pair hc hc'' k5.symm) w2, Φ.mat_self]
        rcases zz r2 hzr2 with rfl | rfl
        · have h0 : Θ.mat o w2 = 0 := by rw [hΘ o w2 mo' mw2']; exact notnb o hox o2
          rcases Θ.nonadj_in_tri hoso hw2r2 (Ne.symm k3) h0 with ⟨l, hl, hl'⟩ | ⟨t2, ht2, hot2, hwt2, -, -⟩
          · obtain ⟨m', hm'⟩ := ogo
            rw [Θ.card_one_of_two hsogo hl hm', Finset.mem_singleton] at hl'; exact k3 hl'
          · rcases oo2 t2 hot2 with e | e
            · subst e; exact w2go hwt2
            · exact ht2 e
        · have h0 : Θ.mat i w2 = 0 := by rw [hΘ i w2 mi' mw2']; exact notnb i hix i2
          rcases Θ.nonadj_in_tri hisi hw2r2 (Ne.symm k4) h0 with ⟨l, hl, hl'⟩ | ⟨t2, ht2, hit2, hwt2, -, -⟩
          · obtain ⟨m', hm'⟩ := igi
            rw [Θ.card_one_of_two hsigi hl hm', Finset.mem_singleton] at hl'; exact k4 hl'
          · rcases ii2 t2 hit2 with e | e
            · subst e; exact w2gi hwt2
            · exact ht2 e
      · push Not at hw2
        refine h.no_row_twin (Or.inr rfl) (Or.inl rfl) hx hex hzx hzx' (fun w => ?_)
        by_cases e1 : w = o; · subst e1; rw [ho, h.skew, Soz]; norm_num
        by_cases e2 : w = i; · subst e2; rw [hi, h.skew, Siz]; norm_num
        have hxw : S x w = 0 := by by_contra e; rcases nbr w e with e' | e'; exacts [e1 e', e2 e']
        rw [hxw, mul_zero]
        by_cases e3 : w = x; · subst e3; rw [h.skew, hxz, neg_zero]
        by_cases e4 : w = x'; · subst e4; rw [h.skew, rx, hxz, neg_zero, neg_zero]
        by_cases e5 : w = z; · subst e5; exact h.diag w
        exact hw2 w e3 e4 e1 e2 e5
    · push Not at hz
      refine closedK (fun w a b c d => ?_) (fun w a b c d => ?_)
      · by_contra e
        obtain ⟨q', hq', hoq', hwq'⟩ := nbv o hox w a b c d e
        rcases o2 q' hoq' with e'' | e''
        · exact hq' e''
        subst e''; exact d (hz w hwq' c)
      · by_contra e
        obtain ⟨q', hq', hiq', hwq'⟩ := nbv i hix w a b c d e
        rcases i2 q' hiq' with e'' | e''
        · exact hq' e''
        subst e''; exact d (hz w hwq' c)
  · ---------------- Case A: `o ∼ i`, `r` is their only common triangle
    have only_r : ∀ q, Φ.At o q → Φ.At i q → q = r := by
      intro q hoq hiq
      by_contra hqr
      have o2 := two_tris (Ne.symm hqr) hor hoq
      have Φoi := Φ.mat_eq_two (Ne.symm hqr) (fun r' a b l hl => by
        rcases o2 r' ⟨l, hl⟩ with e | e; exacts [a e, b e]) i
      rw [hΦ o i hox hix, cro] at Φoi
      obtain ⟨a, ha⟩ := hoq; obtain ⟨b, hb⟩ := hiq; obtain ⟨m, hm⟩ := hor
      have oS : Φ.F q a = {o} := Φ.card_one_of_two hqr ha hm
      have hab : a ≠ b := by rintro rfl; rw [oS, Finset.mem_singleton] at hb; exact hoi hb.symm
      have cne := Φ.contrib_ne_zero ha hb hab
      rcases h.simple o i with e | e | e <;> rcases Φ.contrib_abs_le q o i with f | f | f <;>
        first | exact hoi0 e | exact cne f | (rw [e, f] at Φoi; norm_num at Φoi)
    have Soi : S o i = -1 := by
      rw [← hΦ o i hox hix, FibSys.mat_eq_sum, Fintype.sum_eq_single r (fun q hq => by
        by_contra hne; obtain ⟨a1, a2⟩ := Φ.at_of_contrib hne; exact hq (only_r q a1 a2)), cro]
    have pat : ∀ w, w ≠ x → w ≠ x' → w ≠ o → w ≠ i → (S o w ≠ 0 ∨ S i w ≠ 0) → S o w = 1 ∧ S i w = -1 := by
      intro w h1 h2 h3 h4 hw
      obtain ⟨c, hc, hcw⟩ : ∃ c, (c = o ∨ c = i) ∧ S c w ≠ 0 := by
        rcases hw with e | e; exacts [⟨o, Or.inl rfl, e⟩, ⟨i, Or.inr rfl, e⟩]
      have fin : ∀ P : Finset V, {x, x', o, i, w} ⊆ P → P.card < Fintype.card V →
          ((∃ v ∈ P, v ≠ w ∧ v ≠ x ∧ v ≠ x' ∧ S x v = 0 ∧ S w v ≠ 0) ∨
            (∀ z, S x z = 0 → z ≠ w → S w z = 0)) → S o w = 1 ∧ S i w = -1 := by
        intro P hsub hPc hwit
        obtain ⟨Θ, hΘ, hout, go, gi, hgg, xr, ogo, igi, vgo, vgi⟩ := local_ w h1 h2 h3 h4 c hc hcw P hsub hPc hwit
        have hoP : o ∈ P := hsub (by simp)
        have hiP : i ∈ P := hsub (by simp)
        have hwP : w ∈ P := hsub (by simp)
        obtain ⟨wgo, wgi⟩ := notin Θ go gi w h1 h2 h3 h4 vgo vgi
        have ogi : ¬ Θ.At o gi := fun e => by rcases vgi o e with e' | e' | e'; exacts [hox e', hox' e', hoi e']
        have igo : ¬ Θ.At i go := fun e => by rcases vgo i e with e' | e' | e'; exacts [hix e', hix' e', hoi e'.symm]
        obtain ⟨q, hoq, hiq⟩ := Θ.exists_at_of_ne (show Θ.mat o i ≠ 0 by rw [hΘ o i hoP hiP, Soi]; norm_num)
        have hqgo : q ≠ go := fun e => igo (e ▸ hiq)
        have hqgi : q ≠ gi := fun e => ogi (e ▸ hoq)
        have o2 := two_tris (Ne.symm hqgo) ogo hoq
        have i2 := two_tris (Ne.symm hqgi) igi hiq
        have hcw' : Θ.mat c w ≠ 0 := by
          rw [hΘ c w (by rcases hc with e | e <;> rw [e]; exacts [hoP, hiP]) hwP]; exact hcw
        obtain ⟨r', hcr', hwr'⟩ := Θ.exists_at_of_ne hcw'
        have hwq : Θ.At w q := by
          rcases hc with rfl | rfl
          · rcases o2 r' hcr' with e | e
            · exact absurd (e ▸ hwr') wgo
            · exact e ▸ hwr'
          · rcases i2 r' hcr' with e | e
            · exact absurd (e ▸ hwr') wgi
            · exact e ▸ hwr'
        obtain ⟨a, ha⟩ := hoq; obtain ⟨b, hb⟩ := hiq; obtain ⟨c', hc'⟩ := hwq
        obtain ⟨ma, hma⟩ := ogo; obtain ⟨mb, hmb⟩ := igi
        have oS : Θ.F q a = {o} := Θ.card_one_of_two hqgo ha hma
        have iS : Θ.F q b = {i} := Θ.card_one_of_two hqgi hb hmb
        have hab : a ≠ b := by rintro rfl; rw [oS, Finset.mem_singleton] at hb; exact hoi hb.symm
        have hac : a ≠ c' := by rintro rfl; rw [oS, Finset.mem_singleton] at hc'; exact h3 hc'
        have hbc : b ≠ c' := by rintro rfl; rw [iS, Finset.mem_singleton] at hc'; exact h4 hc'
        have e1 := Θ.contrib_third ha hb hc' hab hac hbc
        have e2 := Θ.contrib_third hb ha hc' (Ne.symm hab) hbc hac
        have e3 := Θ.contrib_skew q o i
        have mo : ∀ y, ¬ Θ.At y go → Θ.mat o y = Θ.contrib q o y := fun y hy => by
          rw [Θ.mat_eq_two (Ne.symm hqgo) (fun r' a' b' l hl => by
            rcases o2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) y,
            Θ.contrib_of_not_mem' (fun l hl => hy ⟨l, hl⟩) o, zero_add]
        have mi : ∀ y, ¬ Θ.At y gi → Θ.mat i y = Θ.contrib q i y := fun y hy => by
          rw [Θ.mat_eq_two (Ne.symm hqgi) (fun r' a' b' l hl => by
            rcases i2 r' ⟨l, hl⟩ with e | e; exacts [a' e, b' e]) y,
            Θ.contrib_of_not_mem' (fun l hl => hy ⟨l, hl⟩) i, zero_add]
        have cq : Θ.contrib q o i = -1 := by rw [← mo i igo, hΘ o i hoP hiP, Soi]
        constructor
        · rw [← hΘ o w hoP hwP, mo w wgo, e1, cq]; norm_num
        · rw [← hΘ i w hiP hwP, mi w wgi, e2, e3, cq]; norm_num
      by_cases hw2 : ∃ w2, w2 ≠ x ∧ w2 ≠ x' ∧ w2 ≠ o ∧ w2 ≠ i ∧ w2 ≠ w ∧ S w w2 ≠ 0
      · obtain ⟨w2, k1, k2, k3, k4, k5, k6⟩ := hw2
        exact fin {x, x', o, i, w, w2} (sub5_6 x x' o i w w2)
          (by have := Finset.card_insert_le x {x', o, i, w, w2}
              have := Finset.card_le_five (a := x') (b := o) (c := i) (d := w) (e := w2); omega)
          (Or.inl ⟨w2, by simp, k5, k1, k2, rowS w2 k1 k2 k3 k4, k6⟩)
      · push Not at hw2
        have c5 : ({x, x', o, i, w} : Finset V).card ≤ 5 := Finset.card_le_five
        refine fin {x, x', o, i, w} (fun z hz => hz) (by omega) (Or.inr fun z hz hzw => ?_)
        by_cases e1 : z = x
        · subst e1; rw [h.skew, rowS w h1 h2 h3 h4, neg_zero]
        by_cases e2 : z = x'
        · subst e2; rw [h.skew, rx, rowS w h1 h2 h3 h4, neg_zero, neg_zero]
        by_cases e3 : z = o
        · subst e3; rw [ho] at hz; norm_num at hz
        by_cases e4 : z = i
        · subst e4; rw [hi] at hz; norm_num at hz
        exact hw2 z e1 e2 e3 e4 hzw
    by_cases hU : ∃ w, w ≠ x ∧ w ≠ x' ∧ w ≠ o ∧ w ≠ i ∧ (S o w ≠ 0 ∨ S i w ≠ 0)
    · obtain ⟨w, h1, h2, h3, h4, hw⟩ := hU
      obtain ⟨pw1, pw2⟩ := pat w h1 h2 h3 h4 hw
      obtain ⟨so, hso, oso, wso⟩ := nbv o hox w h1 h2 h3 h4 (by rw [pw1]; norm_num)
      obtain ⟨si, hsi, isi, wsi⟩ := nbv i hix w h1 h2 h3 h4 (by rw [pw2]; norm_num)
      have o2 := two_tris (Ne.symm hso) hor oso
      have i2 := two_tris (Ne.symm hsi) hir isi
      have notr : ∀ z, z ≠ x' → z ≠ o → z ≠ i → ¬ Φ.At z r := fun z a b c e => by
        rcases vr z e with e' | e' | e'; exacts [a e', b e', c e']
      have Φo : ∀ z, z ≠ x' → z ≠ o → z ≠ i → Φ.mat o z = Φ.contrib so o z := fun z a b c => by
        rw [Φ.mat_eq_two (Ne.symm hso) (fun r' h1 h2 l hl => by rcases o2 r' ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) z,
          Φ.contrib_of_not_mem' (fun l hl => notr z a b c ⟨l, hl⟩) o, zero_add]
      have Φi : ∀ z, z ≠ x' → z ≠ o → z ≠ i → Φ.mat i z = Φ.contrib si i z := fun z a b c => by
        rw [Φ.mat_eq_two (Ne.symm hsi) (fun r' h1 h2 l hl => by rcases i2 r' ⟨l, hl⟩ with e | e; exacts [h1 e, h2 e]) z,
          Φ.contrib_of_not_mem' (fun l hl => notr z a b c ⟨l, hl⟩) i, zero_add]
      have hsosi : so ≠ si := by
        intro e; subst e; exact hso (only_r so oso isi)
      have w2 := two_tris hsosi wso wsi
      have hwrow : ∀ z, S w z = -1 * S x z := by
        intro z
        by_cases e1 : z = o; · subst e1; rw [h.skew, pw1, ho]; norm_num
        by_cases e2 : z = i; · subst e2; rw [h.skew, pw2, hi]; norm_num
        have hxz : S x z = 0 := by by_contra e; rcases nbr z e with e' | e'; exacts [e1 e', e2 e']
        rw [hxz, mul_zero]
        by_contra hwz
        have hzx : z ≠ x := by rintro rfl; rw [h.skew, rowS w h1 h2 h3 h4] at hwz; exact hwz neg_zero
        have hzx' : z ≠ x' := by
          rintro rfl; rw [h.skew, rx, rowS w h1 h2 h3 h4, neg_zero, neg_zero] at hwz; exact hwz rfl
        obtain ⟨r2, hwr2, hzr2⟩ := Φ.exists_at_of_ne (show Φ.mat w z ≠ 0 by rw [hΦ w z h1 hzx]; exact hwz)
        have key : ∀ (cc : V) (sc : Φ.J), cc ≠ x → (cc = o ∨ cc = i) → Φ.At cc sc → Φ.At z sc → z ≠ cc →
            S cc z ≠ 0 := by
          intro cc sc hcx hc hcs hzs hzc hcz0
          obtain ⟨δ, hδ, e⟩ := Φ.nonadj_rel hcs hzs (Ne.symm hzc) (by rw [hΦ cc z hcx hzx]; exact hcz0)
          have e' := e x' (by rcases hc with rfl | rfl; exacts [hox'.symm, hix'.symm]) hzx'.symm
          rw [hΦ z x' hzx (Ne.symm hx), hΦ cc x' hcx (Ne.symm hx)] at e'
          have hcx'0 : S cc x' ≠ 0 := by
            rw [h.skew, rx]; rcases hc with rfl | rfl
            · rw [ho]; norm_num
            · rw [hi]; norm_num
          have : S z x' ≠ 0 := by rw [e']; exact mul_ne_zero (sign_ne hδ) hcx'0
          apply this; rw [h.skew, rx, hxz, neg_zero, neg_zero]
        have pz : S o z = 1 ∧ S i z = -1 := by
          refine pat z hzx hzx' e1 e2 ?_
          rcases w2 r2 hwr2 with rfl | rfl
          · exact Or.inl (key o r2 hox (Or.inl rfl) oso hzr2 e1)
          · exact Or.inr (key i r2 hix (Or.inr rfl) isi hzr2 e2)
        have cso : Φ.contrib so w z = 0 := by
          by_cases hzs : Φ.At z so
          · obtain ⟨k, hk⟩ := oso
            have m1 := Φ.mem_of_contrib_pos hk (by rw [← Φo w h2 h3 h4, hΦ o w hox h1, pw1]; norm_num)
            have m2 := Φ.mem_of_contrib_pos hk (by rw [← Φo z hzx' e1 e2, hΦ o z hox hzx, pz.1]; norm_num)
            exact Φ.contrib_same m1 m2
          · exact Φ.contrib_of_not_mem' (fun l hl => hzs ⟨l, hl⟩) w
        have csi : Φ.contrib si w z = 0 := by
          by_cases hzs : Φ.At z si
          · obtain ⟨k, hk⟩ := isi
            have m1 := Φ.mem_of_contrib_neg hk (by rw [← Φi w h2 h3 h4, hΦ i w hix h1, pw2]; norm_num)
            have m2 := Φ.mem_of_contrib_neg hk (by rw [← Φi z hzx' e1 e2, hΦ i z hix hzx, pz.2]; norm_num)
            exact Φ.contrib_same m1 m2
          · exact Φ.contrib_of_not_mem' (fun l hl => hzs ⟨l, hl⟩) w
        apply hwz
        rw [← hΦ w z h1 hzx, Φ.mat_eq_two hsosi (fun r' a b l hl => by
          rcases w2 r' ⟨l, hl⟩ with e | e; exacts [a e, b e]) z, cso, csi, add_zero]
      exact h.no_row_twin (Or.inr rfl) (Or.inr rfl) hx hex h1 h2 hwrow
    · push Not at hU
      exact closedK (fun w a b c d => (hU w a b c d).1) (fun w a b c d => (hU w a b c d).2)

/-- **No exact pairs** in a minimal non-decomposable quiver with at least eight vertices: no two non-adjacent
vertices have equal or opposite rows (twins / anti-twins). -/
theorem no_exact {x x' : V} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hx : x ≠ x') (hex : Exact S x x' ε) : False := by
  obtain ⟨Φ, hΦ, hΦx⟩ := h.fib x
  rcases hε with rfl | rfl
  · refine h.glue_twin hx hex hΦ hΦx (fun o i ho hi => ?_)
    have hox : o ≠ x := by rintro rfl; rw [h.diag] at ho; norm_num at ho
    have hix : i ≠ x := by rintro rfl; rw [h.diag] at hi; norm_num at hi
    have rx : ∀ z, S x' z = S x z := fun z => by rw [h.exact_rowε hx hex z, one_mul]
    have Φx'o : Φ.mat x' o = 1 := by rw [hΦ x' o (Ne.symm hx) hox, rx, ho]
    have Φx'i : Φ.mat x' i = -1 := by rw [hΦ x' i (Ne.symm hx) hix, rx, hi]
    by_cases same : ∃ r, Φ.At x' r ∧ Φ.At o r ∧ Φ.At i r
    · obtain ⟨r, hr1, hr2, hr3⟩ := same
      rw [Φ.sumA_eq hΦx (Or.inl Φx'o) hr1 hr2]
      obtain ⟨k, hk⟩ := hr1
      exact Φ.contrib_of_pos hk (by rw [← Φ.mat_eq_contrib_of_share (Or.inl Φx'o) ⟨k, hk⟩ hr2]; exact Φx'o)
        (by rw [← Φ.mat_eq_contrib_of_share (Or.inr Φx'i) ⟨k, hk⟩ hr3]; exact Φx'i)
    · exact (h.resid_twin hx hex hΦ hΦx ho hi same).elim
  · refine h.glue_anti hx hex hΦ hΦx (fun o i ho hi => ?_)
    by_cases same : ∃ r, Φ.At x' r ∧ Φ.At o r ∧ Φ.At i r
    · obtain ⟨r, hr1, hr2, hr3⟩ := same
      exact (h.resid_anti hx hex hΦ hΦx ho hi hr1 hr2 hr3).elim
    · exact Φ.sumA_zero hΦx same

end MND

end QuiverMutation.FeST
