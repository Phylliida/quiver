import QuiverMutation.SimpleDesc.EvictCostReplay

/-!
# LEVICT costs: the data of a call (`LEVICT-PROOF.md` §8.1 "Data")

`Dat n` carries, besides LEVICT's call state `St`:
* the **base vector** `β` with `β_j = p_j(W − R)`, so `p_j(W) = β_j − Σ_{i∈A} G_{ji} R_i` (`pval_eq`), where `R` are the
  residence totals (zero off the residents);
* for every label `j` a **packed array** of its resident neighbours (`arr j`, length `len j`, positions `pos j`):
  insertion at the end and swap-removal are `O(1)` (`Dat.ins`, `Dat.evict`), iteration costs `len j`.

Arrays are modelled by functions updated at single entries (`Function.update`); a tick counts the entries written.
Operations: `pval` (`2 len j + 3` steps), `Dat.evict` (one column scan, `≈ 3n`), `Dat.ins` (`≈ 3n`), `Dat.addW`
(add a change of `W` on residents to `R`; `β` is unchanged). Further:
* `adjP`: adjacency lists of `A ∪ {x}` for the growth vector (`AdjOK`, `adjP_ok`);
* `bfs`: the component of `x` by breadth-first search over the arrays (`bfs_comp`);
* `deg_le_four` (PHASE-PROOF Lemma 2.6): in a PSD set every label has at most four neighbours.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Data of a call. -/
structure Dat (n : ℕ) where
  β : Vec n
  R : Vec n
  len : Fin n → ℕ
  arr : Fin n → ℕ → Fin n
  pos : Fin n → Fin n → ℕ

/-- The packed list of `j`. -/
def Dat.rl (D : Dat n) (j : Fin n) : List (Fin n) := (List.range (D.len j)).map (D.arr j)

/-- Packed arrays list exactly the resident neighbours. -/
def PK (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) : Prop :=
  ∀ j, (∀ k < D.len j, D.arr j k ∈ A ∧ D.arr j k ≠ j ∧ c.G j (D.arr j k) ≠ 0 ∧ D.pos j (D.arr j k) = k) ∧
    (∀ i ∈ A, i ≠ j → c.G j i ≠ 0 → D.pos j i < D.len j ∧ D.arr j (D.pos j i) = i)

/-- **Data invariant** for the total `W` and residents `A`. -/
structure DI (c : Ctx n) (W : Vec n) (A : Finset (Fin n)) (D : Dat n) : Prop where
  pk : PK c A D
  β : ∀ j, D.β j = c.p (W - D.R) j
  R0 : ∀ l, l ∉ A → D.R l = 0

section Lists

variable {c : Ctx n} {A : Finset (Fin n)} {D : Dat n}

lemma rl_nodup (h : PK c A D) (j : Fin n) : (D.rl j).Nodup := by
  unfold Dat.rl
  refine (List.nodup_range).map_on fun a ha b hb e => ?_
  rw [List.mem_range] at ha hb
  rw [← (h j).1 a ha |>.2.2.2, e, (h j).1 b hb |>.2.2.2]

lemma mem_rl (h : PK c A D) (j i : Fin n) : i ∈ D.rl j ↔ (i ∈ A ∧ i ≠ j ∧ c.G j i ≠ 0) := by
  unfold Dat.rl
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨((h j).1 k hk).1, ((h j).1 k hk).2.1, ((h j).1 k hk).2.2.1⟩
  · rintro ⟨hi, hij, hG⟩; exact ⟨D.pos j i, ((h j).2 i hi hij hG).1, ((h j).2 i hi hij hG).2⟩

lemma rl_length (D : Dat n) (j : Fin n) : (D.rl j).length = D.len j := by simp [Dat.rl]

lemma sum_rl (h : PK c A D) (j : Fin n) (f : Fin n → ℤ) :
    ((D.rl j).map f).sum = ∑ i ∈ A.filter (fun i => i ≠ j ∧ c.G j i ≠ 0), f i := by
  rw [← List.sum_toFinset _ (rl_nodup h j)]
  congr 1
  ext i; simp [mem_rl h]

end Lists

/-! ### Pairings from the base vector -/

/-- **Pairing of `j`** from the data: `β_j − Σ_{i ∈ rl j} G_{ji} R_i − [j ∈ A] G_{jj} R_j` (`2 len j + 3` steps). -/
def pval (c : Ctx n) (A : Finset (Fin n)) (D : Dat n) (j : Fin n) : ℤ :=
  D.β j - ((D.rl j).map fun i => c.G j i * D.R i).sum - (if j ∈ A then c.G j j * D.R j else 0)

lemma p_sub (c : Ctx n) (W R : Vec n) (j : Fin n) : c.p W j = c.p (W - R) j - ∑ l, R l * c.G l j := by
  simp only [Ctx.p, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring

theorem pval_eq {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (h : DI c W A D) (j : Fin n) :
    pval c A D j = c.p W j := by
  rw [pval, sum_rl h.pk, h.β, p_sub c W D.R j]
  have e : ∑ l, D.R l * c.G l j = ∑ l ∈ A, D.R l * c.G l j := by
    rw [← Finset.sum_subset (Finset.subset_univ A)]
    intro l _ hl; rw [h.R0 l hl, zero_mul]
  rw [e]
  have e2 : ∑ l ∈ A, D.R l * c.G l j =
      ∑ l ∈ A.filter (fun i => i ≠ j ∧ c.G j i ≠ 0), c.G j l * D.R l +
        ∑ l ∈ A.filter (fun i => ¬ (i ≠ j ∧ c.G j i ≠ 0)), D.R l * c.G l j := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun i => i ≠ j ∧ c.G j i ≠ 0)]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [c.gsym l j, mul_comm]
  have e3 : ∑ l ∈ A.filter (fun i => ¬ (i ≠ j ∧ c.G j i ≠ 0)), D.R l * c.G l j =
      if j ∈ A then c.G j j * D.R j else 0 := by
    rw [Finset.sum_eq_single j]
    · by_cases hj : j ∈ A
      · rw [if_pos hj, mul_comm]
      · rw [if_neg hj, h.R0 j hj, zero_mul]
    · intro l hl hlj
      simp only [mem_filter, not_and, not_not] at hl
      rw [c.gsym l j, hl.2 hlj, mul_zero]
    · intro hj
      by_cases hjA : j ∈ A
      · exact absurd (mem_filter.2 ⟨hjA, by simp⟩) hj
      · simp [hjA, h.R0 j hjA]
  rw [e2, e3]; ring

/-! ### Updates -/

/-- **Eviction** of the resident `i`: `β_j −= G_{ij} R_i`, `R_i = 0`, swap-removal of `i` from the arrays of its
neighbours (one scan of the labels). -/
def Dat.evict (c : Ctx n) (D : Dat n) (i : Fin n) : Dat n where
  β := fun j => D.β j - c.G i j * D.R i
  R := Function.update D.R i 0
  len := fun j => if j ≠ i ∧ c.G j i ≠ 0 then D.len j - 1 else D.len j
  arr := fun j => if j ≠ i ∧ c.G j i ≠ 0 then Function.update (D.arr j) (D.pos j i) (D.arr j (D.len j - 1))
    else D.arr j
  pos := fun j => if j ≠ i ∧ c.G j i ≠ 0 then Function.update (D.pos j) (D.arr j (D.len j - 1)) (D.pos j i)
    else D.pos j

/-- **Insertion** of the outsider `x`: appended to the arrays of its neighbours. -/
def Dat.ins (c : Ctx n) (D : Dat n) (x : Fin n) : Dat n where
  β := D.β
  R := D.R
  len := fun j => if j ≠ x ∧ c.G j x ≠ 0 then D.len j + 1 else D.len j
  arr := fun j => if j ≠ x ∧ c.G j x ≠ 0 then Function.update (D.arr j) (D.len j) x else D.arr j
  pos := fun j => if j ≠ x ∧ c.G j x ≠ 0 then Function.update (D.pos j) x (D.len j) else D.pos j

/-- A change `W → W'` on the residents is added to `R` (`β` unchanged). -/
def Dat.addW (D : Dat n) (W W' : Vec n) : Dat n := { D with R := fun l => D.R l + (W' l - W l) }

lemma DI.evict {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (h : DI c W A D) {i : Fin n}
    (hi : i ∈ A) : DI c W (A.erase i) (D.evict c i) := by
  refine ⟨fun j => ?_, fun j => ?_, fun l hl => ?_⟩
  · obtain ⟨h1, h2⟩ := h.pk j
    by_cases hc : j ≠ i ∧ c.G j i ≠ 0
    · obtain ⟨hpL, hpi⟩ := h2 i hi hc.1.symm hc.2
      set p := D.pos j i
      set L := D.len j
      have hL1 : L - 1 < L := by omega
      obtain ⟨hlA, hlj, hlG, hlp⟩ := h1 (L - 1) hL1
      simp only [Dat.evict, if_pos hc]
      refine ⟨fun k hk => ?_, fun i' hi' hi'j hG => ?_⟩
      · by_cases hkp : k = p
        · subst hkp
          rw [Function.update_self]
          have hli : D.arr j (L - 1) ≠ i := fun e => by
            have := hlp; rw [e] at this; omega
          refine ⟨mem_erase.2 ⟨hli, hlA⟩, hlj, hlG, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hkp]
          obtain ⟨hkA, hkj, hkG, hkpos⟩ := h1 k (by omega)
          have hki : D.arr j k ≠ i := fun e => hkp (by rw [← hkpos, e])
          have hkl : D.arr j k ≠ D.arr j (L - 1) := fun e => by
            have := hkpos; rw [e, hlp] at this; omega
          exact ⟨mem_erase.2 ⟨hki, hkA⟩, hkj, hkG, by rw [Function.update_of_ne hkl, hkpos]⟩
      · obtain ⟨hii, hi'A⟩ := mem_erase.1 hi'
        obtain ⟨hq, hqi⟩ := h2 i' hi'A hi'j hG
        by_cases hil : i' = D.arr j (L - 1)
        · rw [hil, Function.update_self]
          have hpne : p ≠ L - 1 := fun e => hii (by rw [hil, ← e, hpi])
          exact ⟨by omega, by rw [Function.update_self]⟩
        · rw [Function.update_of_ne hil]
          have hqL : D.pos j i' ≠ L - 1 := fun e => hil (by rw [← e, hqi])
          have hqp : D.pos j i' ≠ p := fun e => hii (by rw [← hqi, e, hpi])
          exact ⟨by omega, by rw [Function.update_of_ne hqp, hqi]⟩
    · simp only [Dat.evict, if_neg hc]
      refine ⟨fun k hk => ?_, fun i' hi' hi'j hG => h2 i' (mem_of_mem_erase hi') hi'j hG⟩
      obtain ⟨hkA, hkj, hkG, hkpos⟩ := h1 k hk
      refine ⟨mem_erase.2 ⟨fun e => ?_, hkA⟩, hkj, hkG, hkpos⟩
      rw [e] at hkj hkG
      exact hc ⟨hkj.symm, hkG⟩
  · have e : W - Function.update D.R i 0 = (W - D.R) + D.R i • ev i := by
      funext l; by_cases hl : l = i
      · subst hl; simp [ev]
      · simp [Function.update_of_ne hl, ev, Pi.single_apply, hl]
    simp only [Dat.evict]
    rw [e, p_fire, h.β j]; ring
  · simp only [Dat.evict]
    by_cases hli : l = i
    · subst hli; simp
    · rw [Function.update_of_ne hli]; exact h.R0 l (fun h' => hl (mem_erase.2 ⟨hli, h'⟩))

lemma DI.ins {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (h : DI c W A D) {x : Fin n}
    (hx : x ∉ A) : DI c W (insert x A) (D.ins c x) := by
  refine ⟨fun j => ?_, h.β, fun l hl => h.R0 l (fun h' => hl (mem_insert_of_mem h'))⟩
  obtain ⟨h1, h2⟩ := h.pk j
  by_cases hc : j ≠ x ∧ c.G j x ≠ 0
  · simp only [Dat.ins, if_pos hc]
    refine ⟨fun k hk => ?_, fun i' hi' hi'j hG => ?_⟩
    · by_cases hkL : k = D.len j
      · subst hkL
        refine ⟨by simp, by simpa using hc.1.symm, by simpa using hc.2, ?_⟩
        have e1 : Function.update (D.arr j) (D.len j) x (D.len j) = x := by
          unfold Function.update; simp
        rw [e1]; unfold Function.update; simp
      · rw [Function.update_of_ne hkL]
        obtain ⟨hkA, hkj, hkG, hkpos⟩ := h1 k (by omega)
        have hkx : D.arr j k ≠ x := fun e => hx (e ▸ hkA)
        exact ⟨mem_insert_of_mem hkA, hkj, hkG, by rw [Function.update_of_ne hkx, hkpos]⟩
    · rcases mem_insert.1 hi' with rfl | hi'A
      · rw [Function.update_self]; exact ⟨by omega, by rw [Function.update_self]⟩
      · have hix : i' ≠ x := fun e => hx (e ▸ hi'A)
        obtain ⟨hq, hqi⟩ := h2 i' hi'A hi'j hG
        rw [Function.update_of_ne hix]
        exact ⟨by omega, by rw [Function.update_of_ne (by omega), hqi]⟩
  · simp only [Dat.ins, if_neg hc]
    refine ⟨fun k hk => ?_, fun i' hi' hi'j hG => ?_⟩
    · obtain ⟨hkA, hkj, hkG, hkpos⟩ := h1 k hk
      exact ⟨mem_insert_of_mem hkA, hkj, hkG, hkpos⟩
    · rcases mem_insert.1 hi' with rfl | hi'A
      · exact absurd ⟨hi'j.symm, hG⟩ hc
      · exact h2 i' hi'A hi'j hG

lemma DI.addW {c : Ctx n} {W : Vec n} {A : Finset (Fin n)} {D : Dat n} (h : DI c W A D) {W' : Vec n}
    (hW : ∀ l, l ∉ A → W' l = W l) : DI c W' A (D.addW W W') := by
  refine ⟨h.pk, fun j => ?_, fun l hl => ?_⟩
  · have e : W' - (D.addW W W').R = W - D.R := by
      funext l; simp only [Dat.addW, Pi.sub_apply]; ring
    rw [e]; exact h.β j
  · simp only [Dat.addW]; rw [h.R0 l hl, hW l hl]; ring

lemma len_eq_card {c : Ctx n} {A : Finset (Fin n)} {D : Dat n} (h : PK c A D) (j : Fin n) :
    D.len j = (A.filter fun i => i ≠ j ∧ c.G j i ≠ 0).card := by
  rw [← rl_length D j, ← List.toFinset_card_of_nodup (rl_nodup h j)]
  congr 1; ext i; simp [mem_rl h]

/-! ### Lemma 2.6: degrees in PSD sets -/

/-- **PHASE-PROOF Lemma 2.6**: in a PSD subset of `S`, every label has at most four neighbours (the star witness
`v_l = 9`, `v = 4` on five neighbours, `LEVICT-PROOF.md` Lemma 3.2(c)). -/
theorem deg_le_four {c : Ctx n} (hc : CtxOK c) {P : Finset (Fin n)} (hPS : ∀ l ∈ P, c.inS l)
    (hpsd : UGStrategy.PSDon c.G P) {l : Fin n} (hl : l ∈ P) :
    (P.filter fun i => i ≠ l ∧ c.G l i ≠ 0).card ≤ 4 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨T, hT, hT5⟩ := Finset.exists_subset_card_eq (show 5 ≤ (P.filter fun i => i ≠ l ∧ c.G l i ≠ 0).card by
    omega)
  have hTP : ∀ i ∈ T, i ∈ P ∧ i ≠ l ∧ c.G l i ≠ 0 := fun i hi => by simpa using hT hi
  have hlT : l ∉ T := fun h => (hTP l h).2.1 rfl
  have hneg : ∀ i ∈ T, c.G i l ≤ -1 := fun i hi => by
    have h0 := hc.obt i l (hPS i (hTP i hi).1) (hPS l hl) (hTP i hi).2.1
    have h1 := (hTP i hi).2.2
    rw [c.gsym] at h1; omega
  set K := insert l T
  set v : Vec n := fun m => if m = l then 9 else 4
  have hw : UGCharge.Witness c.G K v 9 := by
    refine ⟨fun i _ => by simp only [v]; split_ifs <;> norm_num, fun i _ => by simp only [v]; split_ifs <;> norm_num,
      fun j hj => ?_⟩
    rw [Finset.sum_insert hlT]
    have hsumT : ∀ j, ∑ i ∈ T, v i * c.G i j = ∑ i ∈ T, 4 * c.G i j :=
      fun j => Finset.sum_congr rfl fun i hi => by
        simp only [v, if_neg (hTP i hi).2.1]
    rw [hsumT]
    simp only [v, if_pos rfl]
    rcases mem_insert.1 hj with rfl | hjT
    · have : ∑ i ∈ T, 4 * c.G i j ≤ ∑ _i ∈ T, (-4 : ℤ) :=
        Finset.sum_le_sum fun i hi => by have := hneg i hi; omega
      rw [Finset.sum_const, hT5] at this
      rw [hc.diag j]; simp at this; omega
    · have hjl : c.G l j ≤ -1 := by rw [c.gsym]; exact hneg j hjT
      rw [← Finset.add_sum_erase _ _ hjT, hc.diag j]
      have : ∑ i ∈ T.erase j, 4 * c.G i j ≤ 0 :=
        Finset.sum_nonpos fun i hi => by
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          have := hc.obt i j (hPS i (hTP i (mem_of_mem_erase hi)).1) (hPS j (hTP j hjT).1) hij
          omega
      omega
  refine not_psd_of_witness ⟨l, mem_insert_self _ _⟩ hw (psd_mono (fun i hi => ?_) hpsd)
  rcases mem_insert.1 hi with rfl | hi
  · exact hl
  · exact (hTP i hi).1

/-! ### Adjacency for the growth vector of `A ∪ {x}` -/

/-- Adjacency lists of `A ∪ {x}` (`x` an outsider). -/
def adjP (c : Ctx n) (D : Dat n) (x : Fin n) (l : Fin n) : List (Fin n) :=
  if l = x then D.rl x else if c.G l x ≠ 0 then x :: D.rl l else D.rl l

lemma adjP_ok {c : Ctx n} {A : Finset (Fin n)} {D : Dat n} (h : PK c A D) {x : Fin n} (hx : x ∉ A) :
    AdjOK c (adjP c D x) (insert x A) := by
  intro l hl
  by_cases hlx : l = x
  · subst hlx
    simp only [adjP]
    refine ⟨rl_nodup h l, fun h' => ((mem_rl h l l).1 h').2.1 rfl, fun m hm hml hG => ?_⟩
    rcases mem_insert.1 hm with rfl | hmA
    · exact absurd rfl hml
    · exact (mem_rl h l m).2 ⟨hmA, hml, hG⟩
  · have hlA : l ∈ A := (mem_insert.1 hl).resolve_left hlx
    simp only [adjP, if_neg hlx]
    by_cases hG : c.G l x ≠ 0
    · rw [if_pos hG]
      refine ⟨List.nodup_cons.2 ⟨fun h' => hx ((mem_rl h l x).1 h').1, rl_nodup h l⟩, ?_, ?_⟩
      · intro h'
        rcases List.mem_cons.1 h' with e | h'
        · exact hlx e
        · exact ((mem_rl h l l).1 h').2.1 rfl
      · intro m hm hml hGm
        rcases mem_insert.1 hm with rfl | hmA
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ ((mem_rl h l m).2 ⟨hmA, hml, hGm⟩)
    · rw [if_neg hG]
      refine ⟨rl_nodup h l, fun h' => ((mem_rl h l l).1 h').2.1 rfl, fun m hm hml hGm => ?_⟩
      rcases mem_insert.1 hm with rfl | hmA
      · exact absurd hGm hG
      · exact (mem_rl h l m).2 ⟨hmA, hml, hGm⟩

lemma adjP_length (c : Ctx n) (D : Dat n) (x l : Fin n) : (adjP c D x l).length ≤ D.len l + 1 := by
  unfold adjP; split_ifs with h1 h2
  · subst h1; simp [rl_length]
  · simp [rl_length]
  · simp [rl_length]

end QuiverMutation.SimpleDesc.Evict
