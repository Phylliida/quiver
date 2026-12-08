import QuiverMutation.FPSTConj2.BraidMonoid

/-!
# Positive isotopy and FPST Corollary 13.12

FPST Def. 13.1 (`def:positive-isotopy`): two positive braid words are *positive-isotopic* if they are related by
(i) Artin's braid relations, (ii) cyclic shifts (moving the last letter to the front), (iii) positive Markov moves
(adding a strand `k + 1` on top of a `k`-strand braid and inserting `σ_k` at one place) and their inverses.

* `qequiv_deleteU`: deleting a letter that is the only one at its level does not change the fence quiver (up to
  relabelling); this is the positive Markov move on fence quivers (FPST realise it by two tail attachments,
  Fig. `fig:positive-markov-as-tail-attachment`).
* `qequiv_of_posIso`: positive-isotopic words have mutation equivalent fence quivers (FPST Prop. 13.11,
  `pr:positive-isotopic=>move-equivalent`, quiver version).
* **`scannable_posIso`** (FPST Cor. 13.12, `cor:scannable+positive-isotopic`): scannable divides whose braids
  are positive-isotopic have mutation equivalent quivers.
-/

namespace QuiverMutation.FPSTConj

/-! ### Deleting a letter that is alone at its level (copy of `FPSTConj/Delete.lean` with a weaker hypothesis) -/

section delU

variable {w : ℕ → Ltr} {q : ℕ} (huniq : ∀ x, x ≠ q → (w x).lvl ≠ (w q).lvl)
include huniq

lemma ne_q_of_lvlU {x y : ℕ} (hy : y ≠ q) (hl : (w x).lvl = (w y).lvl) : x ≠ q := by
  rintro rfl; exact huniq y hy hl.symm

theorem hasPrev_delU (e : ℕ) : HasPrev (wev (w ∘ dsk q)) e ↔ HasPrev (wev w) (dsk q e) := by
  constructor
  · rintro ⟨r, hr, hl⟩
    exact ⟨dsk q r, (dsk_lt_iff q r e).2 hr, hl⟩
  · rintro ⟨r, hr, hl⟩
    have hrq : r ≠ q := ne_q_of_lvlU huniq (dsk_ne q e) hl
    refine ⟨und q r, ?_, ?_⟩
    · rw [← dsk_lt_iff q, dsk_und hrq]; exact hr
    · show (w (dsk q (und q r))).lvl = (w (dsk q e)).lvl
      rw [dsk_und hrq]; exact hl

theorem prv_delU {e : ℕ} (he : HasPrev (wev w) (dsk q e)) :
    prv (wev (w ∘ dsk q)) e = und q (prv (wev w) (dsk q e)) := by
  have h1 := prv_lt he
  have h2 := prv_lvl he
  have hpq : prv (wev w) (dsk q e) ≠ q := ne_q_of_lvlU huniq (dsk_ne q e) h2
  apply prv_eq_of
  · rw [← dsk_lt_iff q, dsk_und hpq]; exact h1
  · show (w (dsk q (und q _))).lvl = (w (dsk q e)).lvl
    rw [dsk_und hpq]; exact h2
  · intro r hr1 hr2 hl
    change (w (dsk q r)).lvl = (w (dsk q e)).lvl at hl
    rw [← dsk_lt_iff q, dsk_und hpq] at hr1
    exact prv_max hr1 ((dsk_lt_iff q r e).2 hr2) hl

theorem fq_delU {e f : ℕ} (he : HasPrev (wev w) (dsk q e)) (hf : HasPrev (wev w) (dsk q f)) :
    fq (w ∘ dsk q) e f = fq w (dsk q e) (dsk q f) := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, prv_delU huniq he, prv_delU huniq hf]
  have hpe : prv (wev w) (dsk q e) ≠ q := ne_q_of_lvlU huniq (dsk_ne q e) (prv_lvl he)
  have hpf : prv (wev w) (dsk q f) ≠ q := ne_q_of_lvlU huniq (dsk_ne q f) (prv_lvl hf)
  simp only [Function.comp, dsk_und hpe, dsk_und hpf]
  generalize ha : prv (wev w) (dsk q e) = a at *
  generalize hb : prv (wev w) (dsk q f) = b at *
  obtain ⟨a', rfl⟩ : ∃ a', a = dsk q a' := ⟨und q a, (dsk_und hpe).symm⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = dsk q b' := ⟨und q b, (dsk_und hpf).symm⟩
  simp only [und_dsk]
  exact fqLoc_congr (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)
    (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)
    (dsk_lt_iff q _ _) (dsk_lt_iff q _ _) (dsk_lt_iff q _ _)

end delU

lemma toW_del_mem (u v : List Ltr) (d : Ltr) {x : ℕ} (hx : x ≠ u.length) :
    toW (u ++ [d] ++ v) x ∈ u ++ v ∨ toW (u ++ [d] ++ v) x = ⟨true, 0⟩ := by
  simp only [toW, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge x u.length with h | h
  · left
    rw [List.append_assoc, List.getElem?_append_left h, List.getElem?_eq_getElem h]
    simp only [Option.getD_some]
    exact List.mem_append_left _ (List.getElem_mem h)
  · rw [List.append_assoc, List.getElem?_append_right h]
    obtain ⟨k, hk⟩ : ∃ k, x - u.length = k + 1 := ⟨x - u.length - 1, by omega⟩
    rw [hk, List.singleton_append, List.getElem?_cons_succ]
    rcases Nat.lt_or_ge k v.length with h' | h'
    · left
      rw [List.getElem?_eq_getElem h']
      exact List.mem_append_right _ (List.getElem_mem h')
    · right
      rw [List.getElem?_eq_none h']; rfl

/-- **Deleting a letter that is the only one at its level** relabels the fence quiver (positive Markov move). -/
theorem qequiv_deleteU (u v : List Ltr) (d : Ltr) (hd : d.lvl ≠ 0) (huv : ∀ x ∈ u ++ v, x.lvl ≠ d.lvl) :
    QEquiv (FQ (u ++ [d] ++ v)) (FQ (u ++ v)) := by
  have hd' : toW (u ++ [d] ++ v) u.length = d := by
    simp [toW, List.getD_eq_getElem?_getD, List.append_assoc]
  have hiso' : ∀ x, x ≠ u.length → (toW (u ++ [d] ++ v) x).lvl ≠ (toW (u ++ [d] ++ v) u.length).lvl := by
    intro x hx
    rw [hd']
    rcases toW_del_mem u v d hx with h | h
    · exact huv _ h
    · rw [h]; exact Ne.symm hd
  have hw : toW (u ++ v) = toW (u ++ [d] ++ v) ∘ dsk u.length := by
    funext x
    simp only [toW, Function.comp, dsk, List.getD_eq_getElem?_getD]
    split_ifs with h
    · rw [List.getElem?_append_left h, List.append_assoc, List.getElem?_append_left h]
    · rw [List.getElem?_append_right (by omega), List.append_assoc, List.getElem?_append_right (by omega)]
      rw [show x + 1 - u.length = (x - u.length) + 1 by omega]; simp
  unfold FQ
  rw [hw]
  have hlen : (u ++ [d] ++ v).length = (u ++ v).length + 1 := by simp; omega
  have hne : ∀ e : Face (toW (u ++ [d] ++ v)) (u ++ [d] ++ v).length, (e.1 : ℕ) ≠ u.length := by
    intro e h
    obtain ⟨r, hr, hl⟩ := e.2
    change (toW _ r).lvl = (toW _ (e.1 : ℕ)).lvl at hl
    have hr' : r < (e.1 : ℕ) := hr
    rw [h] at hl hr'
    exact hiso' r (by omega) hl
  refine QEquiv.symm (QEquiv.of_eq_submatrix
    (⟨fun e => ⟨⟨dsk u.length e.1, by have := e.1.2; have := hlen; unfold dsk; split_ifs <;> omega⟩,
        (hasPrev_delU hiso' e.1).1 e.2⟩,
      fun e => ⟨⟨und u.length e.1, by
          have h1 := e.1.2
          have := hlen
          have := hne e
          have : u.length ≤ (u ++ v).length := by simp
          unfold und; split_ifs <;> omega⟩, by
          rw [hasPrev_delU hiso', dsk_und (hne e)]; exact e.2⟩,
      fun e => by apply Subtype.ext; apply Fin.ext; simp [und_dsk],
      fun e => by
        apply Subtype.ext; apply Fin.ext
        simp [dsk_und (hne e)]⟩ : Face (toW (u ++ [d] ++ v) ∘ dsk u.length) (u ++ v).length ≃
          Face (toW (u ++ [d] ++ v)) (u ++ [d] ++ v).length) ?_)
  ext e f
  simp only [Matrix.submatrix_apply, fenceQuiver, Equiv.coe_fn_mk]
  exact fq_delU hiso' ((hasPrev_delU hiso' e.1).1 e.2) ((hasPrev_delU hiso' f.1).1 f.2)

/-! ### Positive isotopy (FPST Def. 13.1) -/

/-- One transformation of FPST Def. 13.1 on pairs (number of strands `k`, positive braid word over `σ_1 … σ_{k-1}`):
(i) a braid relation, (ii) a cyclic shift `w σ_i ↦ σ_i w`, (iii) a positive Markov move
`(k, w₁ w₂) ↦ (k + 1, w₁ σ_k w₂)` (`w₁ w₂ ∈ B_k⁺`). -/
inductive PIStep : ℕ × List ℕ → ℕ × List ℕ → Prop
  | braid (k : ℕ) {u v : List ℕ} (h : BRel u v) : PIStep (k, u) (k, v)
  | cyclic (k : ℕ) (u : List ℕ) (i : ℕ) : PIStep (k, u ++ [i]) (k, i :: u)
  | markov (k : ℕ) (u v : List ℕ) (hk : 1 ≤ k) (h : ∀ x ∈ u ++ v, 1 ≤ x ∧ x + 1 ≤ k) :
      PIStep (k, u ++ v) (k + 1, u ++ [k] ++ v)

/-- **Positive isotopy** (FPST Def. 13.1): the equivalence relation generated by `PIStep` (so inverse Markov moves
are included). -/
def PosIso : ℕ × List ℕ → ℕ × List ℕ → Prop := Relation.EqvGen PIStep

theorem qequiv_of_piStep {a b : ℕ × List ℕ} (h : PIStep a b) : QEquiv (FQ (σL a.2)) (FQ (σL b.2)) := by
  cases h with
  | braid k h => exact qequiv_of_braidEq (BraidEq.of_rel h)
  | cyclic k u i =>
    exact (qequiv_of_eq (by simp [σL])).trans
      ((qequiv_cyclic (σL u) ⟨true, i⟩ rfl (σL_sig u)).trans (qequiv_of_eq (by simp [σL])))
  | markov k u v hk h =>
    refine (qequiv_of_eq (by simp [σL])).trans
      ((qequiv_deleteU (σL u) (σL v) ⟨true, k⟩ (by simp only; omega) ?_).symm.trans (qequiv_of_eq (by simp [σL])))
    intro x hx
    simp only [σL, ← List.map_append, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := h y hy
    simp only; omega

/-- **FPST Prop. 13.11** (quiver version): positive-isotopic positive braid words have mutation equivalent fence
quivers. -/
theorem qequiv_of_posIso {a b : ℕ × List ℕ} (h : PosIso a b) : QEquiv (FQ (σL a.2)) (FQ (σL b.2)) := by
  induction h with
  | rel x y h => exact qequiv_of_piStep h
  | refl x => exact QEquiv.refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The braid word `β(D) = left(D) bulk(D) right(D) klub(D)` of a scannable divide (FPST Def. 11.3), as a list of
generator indices. -/
def ScanDivide.braidWord (D : ScanDivide) : List ℕ := D.L ++ D.w ++ D.R ++ D.w.reverse

lemma ScanDivide.beta_eq (D : ScanDivide) : D.beta = σL D.braidWord := rfl

/-- **FPST Corollary 13.12** (`cor:scannable+positive-isotopic`): scannable divides whose associated braids are
positive-isotopic have mutation equivalent quivers. (`D` has `k` strands, `D'` has `k'` strands.) -/
theorem scannable_posIso {D D' : ScanDivide} {k k' : ℕ} (hD : D.Valid k) (hD' : D'.Valid k')
    (h : PosIso (k, D.braidWord) (k', D'.braidWord)) : QEquiv D.quiver D'.quiver :=
  (D.quiver_qequiv_beta hD).trans <| (qequiv_of_posIso h).trans (D'.quiver_qequiv_beta hD').symm

end QuiverMutation.FPSTConj
