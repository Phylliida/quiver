import QuiverMutation.TLPSurf.AnnSuff
import QuiverMutation.TLPSurf.PolyReach

/-!
# The reference order and sufficiency (TLPSURF4, affine A)

[P10] `P10-PROOF.md`, "All ranks of affine type A", "Changes of the list": "a list with sectors
splits to an ordinary acyclic cycle … start with zero heights on the split cycle, where this is a
topological order, and undo the splits".

* `ZZ p q z`: the zigzag all-bridge triangulation `(0, v)` (`p < v ≤ p+q`), `(u, p+1)` (`1 ≤ u < p`).
* `exists_zigzag`: every state reaches it by flips away from the cut.
* `zz_topological`: its quiver is acyclic with a topological order of reference degrees `0`.
* **`exists_refA`**: every state has a totally proper order with degrees `gP + δq`.
* **`tlpOnline_of_test`**: an order with degrees `gP + δH`, `H` passing the test, is online TLP.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.TLP.Annulus

open QuiverMutation QuiverMutation.TLP QuiverMutation.TLP.Polygon QuiverMutation.COQ
open scoped Classical

variable {m p q : ℕ}

/-- The zigzag chords. -/
def ZZ (p q : ℕ) (z : ℕ × ℕ) : Prop :=
  (z.1 = 0 ∧ p + 1 ≤ z.2 ∧ z.2 ≤ p + q) ∨ (1 ≤ z.1 ∧ z.1 + 1 ≤ p ∧ z.2 = p + 1)

/-- The list of zigzag chords. -/
noncomputable def zzList (p q : ℕ) : List (ℕ × ℕ) :=
  (((Finset.range (p + q + 2)) ×ˢ (Finset.range (p + q + 2))).filter (fun z => ZZ p q z)).toList

lemma mem_zzList {z : ℕ × ℕ} : z ∈ zzList p q ↔ ZZ p q z := by
  unfold zzList
  rw [Finset.mem_toList, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨⟨?_, ?_⟩, h⟩ <;> unfold ZZ at h <;> omega

lemma arrE_coords {E : ℕ × ℕ → Prop} {x y : ℕ × ℕ} (h : ArrE E x y) :
    (x.1 = y.1 ∧ x.2 < y.2) ∨ (x.2 = y.2 ∧ x.1 < y.1) ∨ x.1 = y.2 := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr h1)

/-- A diagonal outside the zigzag crosses a zigzag chord. -/
lemma cross_zz (hp : 1 ≤ p) (hq : 1 ≤ q) {z : ℕ × ℕ} (hz : IsDiag (p + q + 2) z)
    (hn : ¬ ZZ p q z) : ∃ w, ZZ p q w ∧ Cross w z := by
  rcases z with ⟨x, y⟩
  unfold IsDiag at hz; unfold ZZ at hn; simp only at hz hn
  by_cases hx : x = 0
  · subst hx
    refine ⟨(y - 1, p + 1), Or.inr ⟨show 1 ≤ y - 1 by omega, show y - 1 + 1 ≤ p by omega, rfl⟩,
      ?_⟩
    unfold Cross; simp only; omega
  by_cases hxp : x ≤ p
  · by_cases hy : y ≤ p
    · refine ⟨(x + 1, p + 1), Or.inr ⟨show 1 ≤ x + 1 by omega, show x + 1 + 1 ≤ p by omega, rfl⟩,
        ?_⟩
      unfold Cross; simp only; omega
    · refine ⟨(0, p + 1), Or.inl ⟨rfl, show p + 1 ≤ p + 1 from le_rfl, show p + 1 ≤ p + q by omega⟩,
        ?_⟩
      unfold Cross; simp only; omega
  · refine ⟨(0, x + 1), Or.inl ⟨rfl, show p + 1 ≤ x + 1 by omega, show x + 1 ≤ p + q by omega⟩, ?_⟩
    unfold Cross; simp only; omega

namespace ASt

lemma ext' {x y : ASt p q m} (hc : x.c = y.c) (hT : x.T = y.T) : x = y := by
  cases x; cases y; simp only at hc hT; subst hc; subst hT; rfl

lemma base_of_ne (x : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ x.c) : x.base k = x := by
  unfold base; rw [if_neg hk]

lemma step_c (x : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ x.c) : (x.step k).c = x.c := by
  unfold step; simp only; rw [x.base_of_ne hk]

lemma step_T (x : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ x.c) :
    (x.step k).T = aflip p q x.c x.T k := by
  unfold step; simp only; rw [x.base_of_ne hk]

lemma step_step (x : ASt p q m) {k : Fin (m + 1)} (hk : k ≠ x.c) : (x.step k).step k = x := by
  have h1 := x.step_c hk
  have hk' : k ≠ (x.step k).c := by rw [h1]; exact hk
  refine ext' ((x.step k).step_c hk' |>.trans h1) ?_
  rw [(x.step k).step_T hk', x.step_T hk, h1]
  obtain ⟨k', hk''⟩ := exists_pre hk
  funext i
  by_cases hic : i = x.c
  · rw [hic, aflip_apply_ne _ (Ne.symm hk), aflip_apply_ne _ (Ne.symm hk)]
  obtain ⟨i', rfl⟩ := exists_pre hic
  have e1 := aflip_comp (p := p) (q := q) (aflip p q x.c x.T k) hk hk''
  have e2 := aflip_comp (p := p) (q := q) x.T hk hk''
  have := congrFun e1 i'
  simp only [Function.comp_apply] at this
  rw [this, e2, flip_flip x.h.tri k']
  rfl

/-- Words away from the cut. -/
lemma seq_of_ne : ∀ (ks : List (Fin m)) (x : ASt p q m),
    (x.seq (ks.map x.c.succAbove)).c = x.c ∧
    (x.seq (ks.map x.c.succAbove)).T ∘ x.c.succAbove = flipSeq (p + q + 2) (x.T ∘ x.c.succAbove) ks
  | [], x => ⟨rfl, rfl⟩
  | k :: ks, x => by
    have hk : x.c.succAbove k ≠ x.c := Fin.succAbove_ne _ _
    have h1 := x.step_c hk
    have := seq_of_ne ks (x.step (x.c.succAbove k))
    rw [h1] at this
    simp only [List.map_cons, seq_cons]
    refine ⟨this.1, ?_⟩
    rw [this.2, flipSeq_cons, x.step_T hk, aflip_comp x.T hk rfl]

lemma seq_reverse : ∀ (ks : List (Fin (m + 1))) (x : ASt p q m), (∀ k ∈ ks, k ≠ x.c) →
    (x.seq ks).seq ks.reverse = x
  | [], x, _ => rfl
  | k :: ks, x, h => by
    have hk : k ≠ x.c := h k List.mem_cons_self
    have h1 := x.step_c hk
    rw [List.reverse_cons, seq_append, seq_cons x k ks, seq_reverse ks (x.step k)
      (fun k' hk' => by rw [h1]; exact h k' (List.mem_cons_of_mem _ hk'))]
    show (x.step k).step k = x
    exact x.step_step hk

/-- **Every state reaches the zigzag by flips away from the cut.** -/
theorem exists_zigzag (x : ASt p q m) : ∃ ks : List (Fin (m + 1)), (∀ k ∈ ks, k ≠ x.c) ∧
    (x.seq ks).c = x.c ∧ ∀ i, i ≠ x.c → ZZ p q ((x.seq ks).T i) := by
  have hp := x.h.hp; have hq := x.h.hq
  obtain ⟨ks, -, hks⟩ := exists_insert_list (zzList p q) (x.T ∘ x.c.succAbove) x.h.tri
    (fun z hz => by rw [mem_zzList] at hz; unfold ZZ at hz; omega)
    (fun z hz w hw => by
      rw [mem_zzList] at hz hw; unfold ZZ at hz hw; unfold Cross; omega)
    (fun _ => False) (fun _ h => h.elim)
  refine ⟨ks.map x.c.succAbove, fun k hk => ?_, (seq_of_ne ks x).1, fun i hi => ?_⟩
  · obtain ⟨k', -, rfl⟩ := List.mem_map.1 hk; exact Fin.succAbove_ne _ _
  · obtain ⟨hc, hT⟩ := seq_of_ne ks x
    have hT1 := isTri_flipSeq ks x.h.tri
    obtain ⟨i', rfl⟩ := exists_pre hi
    have e := congrFun hT i'
    simp only [Function.comp_apply] at e
    rw [e]
    by_contra hn
    obtain ⟨w, hw, hc'⟩ := cross_zz hp hq (hT1.diag i') hn
    exact edge_noncross hT1 (hks w (mem_zzList.2 hw)) (edge_of_diag i') hc'

/-- The topological key of the zigzag. -/
noncomputable def zkey (x : ASt p q m) (i : Fin (m + 1)) : ℕ :=
  if i = x.c then 2 * (p + q + 2) + 1
  else if (x.T i).1 = 0 then (x.T i).2 else (p + q + 2) + (x.T i).1

/-- **The zigzag is acyclic**, with a topological order of reference degrees `0`. -/
theorem zz_topological (x : ASt p q m) (hZ : ∀ i, i ≠ x.c → ZZ p q (x.T i)) :
    ∃ o : Equiv.Perm (Fin (m + 1)), TotallyProper x.B o ∧ HasCut x.B o (x.D 0) := by
  have hp := x.h.hp; have hq := x.h.hq
  have hinj : Function.Injective (zkey x) := by
    intro i j e
    unfold zkey at e
    by_cases hi : i = x.c <;> by_cases hj : j = x.c
    · rw [hi, hj]
    · rw [if_pos hi, if_neg hj] at e
      have := hZ j hj; unfold ZZ at this; split_ifs at e <;> omega
    · rw [if_neg hi, if_pos hj] at e
      have := hZ i hi; unfold ZZ at this; split_ifs at e <;> omega
    · rw [if_neg hi, if_neg hj] at e
      have h1 := hZ i hi; have h2 := hZ j hj
      unfold ZZ at h1 h2
      refine x.h.inj hi hj (Prod.ext ?_ ?_) <;> split_ifs at e <;> omega
  have harr : ∀ i j, 0 < x.B i j → zkey x i < zkey x j := by
    intro i j hij
    obtain ⟨u, w, hu, hw, ha⟩ := x.h.exists_arr hij
    have hij' : i ≠ j := by rintro rfl; rw [B, annB_self] at hij; exact lt_irrefl 0 hij
    unfold zkey
    by_cases hjc : j = x.c
    · rw [if_pos hjc]
      by_cases hic : i = x.c
      · exact absurd (hic.trans hjc.symm) hij'
      rw [if_neg hic]
      have := hZ i hic; unfold ZZ at this; split_ifs <;> omega
    rw [if_neg hjc]
    rw [sits_of_ne hjc hw] at ha
    have hwz := hZ j hjc
    have hl := x.h.lt hjc
    by_cases hic : i = x.c
    · exfalso
      rcases hu with hu | ⟨-, hu⟩
      · rw [hic, x.h.cut] at hu; rw [hu] at ha
        have := arrE_coords ha; unfold ZZ at hwz; simp only at this; omega
      · rw [hu] at ha
        have := arrE_coords ha; unfold ZZ at hwz; simp only at this; omega
    rw [if_neg hic]
    rw [sits_of_ne hic hu] at ha
    have huz := hZ i hic
    have := arrE_coords ha
    unfold ZZ at hwz huz
    split_ifs <;> omega
  refine ⟨ofKey (zkey x) hinj, neville_rem_1_2 x.B_isSkew (fun v w h => ?_), fun i j hij => ?_⟩
  · rw [opos_ofKey_lt_iff]; exact harr v w h
  · have h1 := harr i j hij
    have hbi : IsBr p (x.T i) := by
      by_cases hic : i = x.c
      · rw [hic]; exact x.h.br_cut
      · have := hZ i hic; unfold ZZ at this; unfold IsBr; omega
    have hbj : IsBr p (x.T j) := by
      by_cases hjc : j = x.c
      · rw [hjc]; exact x.h.br_cut
      · have := hZ j hjc; unfold ZZ at this; unfold IsBr; omega
    unfold D gP
    rw [if_pos hbi, if_pos hbj]
    unfold cutDeg
    rw [if_neg (by rw [opos_ofKey_lt_iff]; omega)]
    simp

/-- **A totally proper reference order for every state.** -/
theorem exists_refA (x : ASt p q m) : ∃ (o : Equiv.Perm (Fin (m + 1))) (q₀ : Fin (m + 1) → ℤ),
    TotallyProper x.B o ∧ HasCut x.B o (x.D q₀) := by
  obtain ⟨ks, hks, hc, hZ⟩ := exists_zigzag x
  set x₀ := x.seq ks
  obtain ⟨o₀, ho₀, hd₀⟩ := zz_topological x₀ (fun i hi => hZ i (by rw [← hc]; exact hi))
  have ht0 : Test p q x₀.T 0 := ⟨fun i j => by simp, fun i j _ _ => le_rfl,
    fun _ i j _ _ => rfl, fun _ i j _ _ => rfl⟩
  have hdeg0 : ∀ i j, 0 < x₀.B i j → 0 ≤ x₀.D 0 i j ∧ x₀.D 0 i j ≤ 1 := by
    intro i j hij
    rw [← hd₀ i j hij]; rcases cutDeg_mem o₀ i j with h | h <;> rw [h] <;> norm_num
  let z₀ : Fam p q m := ⟨(x₀, 0), ht0, hdeg0⟩
  obtain ⟨o, -, ho, hd⟩ := family_run (Bx := fun z : Fam p q m => z.1.1.B)
    (Dx := fun z : Fam p q m => z.1.1.D z.1.2) (nxt := Fam.nxt)
    (fun z => z.1.1.B_isSkew) (fun z k => Fam.hmut z k) (fun z k => Fam.hstep z k)
    ks.reverse z₀ o₀ ho₀ hd₀
  have hst : ∀ (ws : List (Fin (m + 1))) (z : Fam p q m),
      (nxtSeq Fam.nxt z ws).1.1 = z.1.1.seq ws := by
    intro ws
    induction ws with
    | nil => intro z; rfl
    | cons k ws ih =>
      intro z
      show (nxtSeq Fam.nxt (z.nxt k) ws).1.1 = (z.1.1.step k).seq ws
      rw [ih]; rfl
  have e : (nxtSeq Fam.nxt z₀ ks.reverse).1.1 = x := by
    rw [hst]; exact seq_reverse ks x hks
  refine ⟨o, (nxtSeq Fam.nxt z₀ ks.reverse).1.2, ?_, ?_⟩
  · rw [← e]; exact ho
  · have := hd; rw [e] at this; exact this

end ASt

/-- **Sufficiency, online** [P10, affine A, "Sufficiency"]: an order whose cut degrees are
`gP + δH` with `H` passing the test is online TLP. -/
theorem tlpOnline_of_test (x : ASt p q m) {o : Equiv.Perm (Fin (m + 1))} {H : Fin (m + 1) → ℤ}
    (hd : HasCut x.B o (x.D H)) (ht : Test p q x.T H) : TLPOnline x.B o := by
  have hB := x.B_isSkew
  obtain ⟨o₀, q₀, ho₀, hc₀⟩ := x.exists_refA
  have hh : IsHeight x.B o₀ o (H - q₀) := by
    intro i j hij
    rw [hd i j hij, hc₀ i j hij]
    unfold ASt.D
    simp only [Pi.sub_apply]; ring
  have hdeg : ∀ i j, 0 < x.B i j → 0 ≤ x.D H i j ∧ x.D H i j ≤ 1 := by
    intro i j hij
    rw [← hd i j hij]; rcases cutDeg_mem o i j with h | h <;> rw [h] <;> norm_num
  let z : Fam p q m := ⟨(x, H), ht, hdeg⟩
  exact family_tlpOnline (Bx := fun z : Fam p q m => z.1.1.B)
    (Dx := fun z : Fam p q m => z.1.1.D z.1.2) (nxt := Fam.nxt)
    (fun z => z.1.1.B_isSkew) (fun z k => Fam.hmut z k) (fun z k => Fam.hstep z k)
    (x := z) (hh.totallyProper hB ho₀) hd

end QuiverMutation.TLP.Annulus
