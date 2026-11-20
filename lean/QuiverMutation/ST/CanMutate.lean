import QuiverMutation.ST.Noncrossing

/-!
# Noncrossing mutation: [ST, L 4.18] (`CanMutate`) and the class rule (milestone M6)

[ST, L 4.18, L 6.1, L 6.3]; [RS3, Prop 2.13] in computed form; BLUEPRINT §2.4(B), (C), §5 M6;
descent.md §2, §5.

* **Definitions.** `passSet V i` (`J_2` of [ST, L 4.18] for a positive term `V i`, resp. `J'_2` for
  a negative one), `ncMut V i` (the noncrossing mutation at `i`, as a function), `cmut B0 i c` (the
  c-vector mutation rule on classes, `B = Cᵀ B⁰ C`).
* **Interface (descent.md §5).** `ncMut_self`, `ncMut_of_not_mem`, `ncMut_of_mem_pos`,
  `ncMut_of_mem_neg`; the `passSet` table `mem_passSet_pos_pos`, `mem_passSet_pos_neg`,
  `IsNoncrossing.mem_passSet_neg_neg`, `mem_passSet_neg_pos`.
* **Ordering lemma** ([ST, L 4.18], step 1). `exists_isExcSeq_sep` (a generic "put `S` before `T`"
  lemma for exceptional families, by an injective potential; no cycle arguments) and its two
  instances `IsNoncrossing.exists_order_pos` (`J_2 < J_3`) / `IsNoncrossing.exists_order_neg`
  (`J'_3 < J'_2`). The only nontrivial input is [ST]'s Hom-Ext cycle `i → b ⇝ l → i`, ruled out by
  `IsExcSeq.homExt_acyclic` applied to the whole family (`IsNoncrossing.homExt_acyclic`).
* **Exceptional order of `ncMut V i`** (steps 2–3): `IsExcSeq.lmut_block` / `rmut_block` with the
  permutation `σ * Fin.cycleIcc p q` / `σ * (Fin.cycleIcc p q)⁻¹`, then `IsExcSeq.of_X_eq`.
* **Noncrossing check** (step 4): `IsNoncrossing.ext_ncMut_pos/neg`. Every case is one M4 lemma
  ([ST, L 4.6] `ext_lmutD_lmutD_of`, [ST, L 4.7] in its `κ = 1` form `ext_*_eq_zero_of_one`,
  `ext_*D_eq_zero`, `ext_*_self_eq_zero`) or a shift computation; no relative positions are needed.
* **Main theorems.** `IsNoncrossing.ncMut` ([ST, L 4.18]: `ncMut V i` is noncrossing) and
  `IsNoncrossing.cls_ncMut` (classes mutate by `cmut`), with the explicit forms
  `IsNoncrossing.cls_ncMut_self` (`[V'_i] = -[V_i]`), `IsNoncrossing.cls_ncMut_of_ne_pos/neg`
  (`[V'_j] = [V_j] + dim Ext¹ · [V_i]`) and `IsNoncrossing.isRealRoot_ncMut` (`ncMut` preserves
  real-root classes).

**Name clash.** Once `IsNoncrossing.ncMut` (the theorem) exists, `ncMut V i` written inside
`namespace IsNoncrossing` resolves to the theorem; write `ST.ncMut V i` there.

Conventions: as in `ST/Noncrossing.lean`. A permutation `σ` is an order: position `p` holds index
`σ p`, and `σ.symm a` is the position of `a`.
-/

namespace QuiverMutation.ST

open Module Matrix

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Definitions -/

section Defs

open Classical in
/-- `J_2` of [ST, L 4.18] for `V i ∈ S` (`Ext¹(V i, V j) ≠ 0`), resp. `J'_2` for `V i ∈ S[-1]`
(`Ext¹(V j, V i) ≠ 0`): the terms that the mutated term passes. -/
noncomputable def passSet (V : Fin n → SRep k B0) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧
    if (V i).s = 0 then (V i).ext (V j) 1 ≠ 0 else (V j).ext (V i) 1 ≠ 0

open Classical in
/-- **Noncrossing mutation at `i`** (BLUEPRINT §2.4(B)): `V i` is shifted to the other side, every
term it passes is replaced by its left (`V i ∈ S`) or right (`V i ∈ S[-1]`) mutation, and all
other terms are kept. -/
noncomputable def ncMut (V : Fin n → SRep k B0) (i : Fin n) : Fin n → SRep k B0 :=
  fun j => if j = i then ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩
           else if j ∈ passSet V i then
             (if (V i).s = 0 then lmutD (V i) (V j) else rmutD (V j) (V i))
           else V j

/-- Class-level mutation: the c-vector mutation rule with `B = Cᵀ B⁰ C`. -/
def cmut (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : Fin n → Vec n := fun j =>
  if j = i then -c i
  else c j + pos ((if Nonneg (c i) then 1 else -1) * (c i ⬝ᵥ (B0 *ᵥ c j))) • c i

variable {V : Fin n → SRep k B0} {i j : Fin n}

lemma mem_passSet_of_pos (hi : (V i).s = 0) :
    j ∈ passSet V i ↔ j ≠ i ∧ (V i).ext (V j) 1 ≠ 0 := by
  simp [passSet, hi]

lemma mem_passSet_of_neg (hi : (V i).s ≠ 0) :
    j ∈ passSet V i ↔ j ≠ i ∧ (V j).ext (V i) 1 ≠ 0 := by
  simp [passSet, hi]

lemma self_not_mem_passSet (V : Fin n → SRep k B0) (i : Fin n) : i ∉ passSet V i := by
  simp [passSet]

lemma ne_of_mem_passSet (h : j ∈ passSet V i) : j ≠ i := fun e => by
  rw [e] at h; exact self_not_mem_passSet V i h

@[simp] lemma ncMut_self (V : Fin n → SRep k B0) (i : Fin n) :
    ncMut V i i = ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩ := by
  simp [ncMut]

/-- Terms off `passSet V i ∪ {i}` are unchanged. -/
@[simp] lemma ncMut_of_not_mem (hji : j ≠ i) (h : j ∉ passSet V i) : ncMut V i j = V j := by
  simp [ncMut, hji, h]

lemma ncMut_of_mem (h : j ∈ passSet V i) :
    ncMut V i j = if (V i).s = 0 then lmutD (V i) (V j) else rmutD (V j) (V i) := by
  simp [ncMut, ne_of_mem_passSet h, h]

lemma ncMut_of_mem_pos (hi : (V i).s = 0) (h : j ∈ passSet V i) :
    ncMut V i j = lmutD (V i) (V j) := by
  rw [ncMut_of_mem h, if_pos hi]

lemma ncMut_of_mem_neg (hi : (V i).s ≠ 0) (h : j ∈ passSet V i) :
    ncMut V i j = rmutD (V j) (V i) := by
  rw [ncMut_of_mem h, if_neg hi]

lemma ncMut_self_of_pos (hi : (V i).s = 0) : ncMut V i i = (V i).shift (-1) := by
  rw [ncMut_self, if_pos hi]
  simp [SRep.shift, hi]

lemma ncMut_self_of_neg (hi : (V i).s = -1) : ncMut V i i = (V i).shift 1 := by
  rw [ncMut_self, if_neg (by omega)]
  simp [SRep.shift, hi]

/-! #### The `passSet` table (descent.md §2) -/

/-- `V k = (X, 0)`, `V j = (Y, 0)`: `j ∈ J(k)` iff `Ext¹(X, Y) ≠ 0`. -/
theorem IsNoncrossing.mem_passSet_pos_pos (hV : IsNoncrossing V) {k j : Fin n}
    (hk : (V k).s = 0) (hj : (V j).s = 0) :
    j ∈ passSet V k ↔ extDim1 (V k).X (V j).X ≠ 0 := by
  rw [mem_passSet_of_pos hk, SRep.ext_eq_extDim1 (by omega)]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [e] at h
  exact h (hV.isExc k).2

/-- `V k = (X, 0)`, `V j = (N, -1)`: `j ∈ J(k)` iff `Hom(X, N) ≠ 0`. -/
theorem mem_passSet_pos_neg {k j : Fin n} (hk : (V k).s = 0) (hj : (V j).s = -1) :
    j ∈ passSet V k ↔ homDim (V k).X (V j).X ≠ 0 := by
  rw [mem_passSet_of_pos hk, SRep.ext_eq_homDim (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e] at hj; omega, h⟩⟩

/-- `V k = (N, -1)`, `V j = (M, -1)`: `j ∈ J(k)` iff `Ext¹(M, N) ≠ 0`. -/
theorem IsNoncrossing.mem_passSet_neg_neg (hV : IsNoncrossing V) {k j : Fin n}
    (hk : (V k).s = -1) (hj : (V j).s = -1) :
    j ∈ passSet V k ↔ extDim1 (V j).X (V k).X ≠ 0 := by
  rw [mem_passSet_of_neg (by omega), SRep.ext_eq_extDim1 (by omega)]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [e] at h
  exact h (hV.isExc k).2

/-- `V k = (N, -1)`, `V j = (X, 0)`: `j ∈ J(k)` iff `Hom(X, N) ≠ 0`. -/
theorem mem_passSet_neg_pos {k j : Fin n} (hk : (V k).s = -1) (hj : (V j).s = 0) :
    j ∈ passSet V k ↔ homDim (V j).X (V k).X ≠ 0 := by
  rw [mem_passSet_of_neg (by omega), SRep.ext_eq_homDim (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e] at hj; omega, h⟩⟩

end Defs

/-! ### Ordering ([ST, L 4.18], step 1) -/

section Order

/-- Precedence arrows of a family: `u → v` iff `u ≠ v` and `Hom(X_u, X_v) ≠ 0` or
`Ext¹(X_u, X_v) ≠ 0`. Every exceptional order puts `u` before `v`. -/
def precArrow {m : ℕ} (E : Fin m → SRep k B0) (u v : Fin m) : Prop :=
  u ≠ v ∧ (homDim (E u).X (E v).X ≠ 0 ∨ extDim1 (E u).X (E v).X ≠ 0)

/-- **Separation lemma.** Let `E` have an exceptional order. If no chain of precedence arrows
leads from a `T`-term to an `S`-term, some exceptional order puts every `S`-term before every
`T`-term. (Potential: `[reachable from T] · m + position`.) -/
theorem exists_isExcSeq_sep {m : ℕ} {E : Fin m → SRep k B0} {τ : Equiv.Perm (Fin m)}
    (hτ : IsExcSeq (E ∘ τ)) (S T : Fin m → Prop)
    (hST : ∀ s t, S s → T t → ¬ Relation.ReflTransGen (precArrow E) t s) :
    ∃ σ : Equiv.Perm (Fin m), IsExcSeq (E ∘ σ) ∧ ∀ s t, S s → T t → σ.symm s < σ.symm t := by
  classical
  let D : Fin m → Prop := fun a => ∃ t, T t ∧ Relation.ReflTransGen (precArrow E) t a
  let f : Fin m → ℕ := fun a => (if D a then m else 0) + τ.symm a
  let R : Fin m → Fin m → Prop := fun a b => precArrow E a b ∨ (S a ∧ T b)
  have hR : ∀ a b, R a b → f a < f b := by
    rintro a b (h | ⟨ha, hb⟩)
    · have h1 := Fin.lt_def.1 (hτ.symm_lt_of_ne_zero h.1 h.2)
      have h2 : D a → D b := fun ⟨t, ht, hta⟩ => ⟨t, ht, hta.tail h⟩
      simp only [f]
      by_cases ha : D a
      · rw [if_pos ha, if_pos (h2 ha)]; omega
      · rw [if_neg ha]; split_ifs <;> omega
    · have hDb : D b := ⟨b, hb, .refl⟩
      have hDa : ¬ D a := fun ⟨t, ht, hta⟩ => hST a t ha ht hta
      have := (τ.symm a).isLt
      simp only [f, if_pos hDb, if_neg hDa]
      omega
  have hexc : ∀ a, IsExc (E a).X := fun a => by simpa using hτ.1 (τ.symm a)
  obtain ⟨σ, hσ, hσR⟩ := exists_isExcSeq_of_acyclic hexc R (acyclic_of_lt f hR)
    (fun a b hab h => Or.inl ⟨hab, h⟩)
  refine ⟨σ, hσ, fun s t hs ht => hσR _ _ ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact Or.inr ⟨hs, ht⟩

variable {V : Fin n → SRep k B0}

namespace IsNoncrossing

variable (hV : IsNoncrossing V)
include hV

/-- The Hom-Ext quiver of a noncrossing family (indexed by `Fin n`, not by positions) is
acyclic ([ST, P 4.4] for the whole family). -/
lemma homExt_acyclic : ∀ a, ¬ Relation.TransGen (homExtArrow fun b => (V b).X) a a := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  intro a h
  apply hτ.homExt_acyclic (τ.symm a)
  refine Relation.TransGen.lift τ.symm (fun x y hxy => ⟨fun e => hxy.1 (τ.symm.injective e), ?_⟩) h
  simpa using hxy.2

/-- No precedence arrow leads from a negative to a positive term (NC3). -/
lemma s_eq_neg_one_of_prec {u v : Fin n} (h : precArrow V u v) (hu : (V u).s = -1) :
    (V v).s = -1 := by
  rcases hV.s_eq v with hv | hv
  · exfalso
    have := hV.homDim_eq_zero_of_neg_pos hu hv
    rcases h.2 with h' | h'
    · exact h' this.1
    · exact h' this.2
  · exact hv

lemma s_eq_neg_one_of_rtg {u v : Fin n} (h : Relation.ReflTransGen (precArrow V) u v)
    (hu : (V u).s = -1) : (V v).s = -1 := by
  induction h with
  | refl => exact hu
  | tail _ hbc ih => exact hV.s_eq_neg_one_of_prec hbc ih

/-- Between terms of the same sign a precedence arrow is a reversed Hom-Ext arrow (NC1/NC2 kill
`Hom`). -/
lemma homExtArrow_of_prec {u v : Fin n} (h : precArrow V u v) (hs : (V u).s = (V v).s) :
    homExtArrow (fun a => (V a).X) v u := by
  refine ⟨h.1.symm, Or.inr ?_⟩
  rcases h.2 with h' | h'
  · exact absurd (hV.homDim_eq_zero_of_s_eq h.1 hs) h'
  · exact h'

/-- A chain of precedence arrows between terms of the same sign stays in that sign and is a
reversed chain of Hom-Ext arrows. -/
lemma rtg_homExt_of_rtg {u v : Fin n} (h : Relation.ReflTransGen (precArrow V) u v)
    (hs : (V u).s = (V v).s) : Relation.ReflTransGen (homExtArrow fun a => (V a).X) v u := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    have hsb : (V u).s = (V b).s := by
      rcases hV.s_eq u with hu | hu
      · rcases hV.s_eq b with hb | hb
        · rw [hu, hb]
        · have := hV.s_eq_neg_one_of_prec hbc hb
          omega
      · rw [hu, hV.s_eq_neg_one_of_rtg hab hu]
    exact .head (hV.homExtArrow_of_prec hbc (hsb.symm.trans hs)) (ih hsb)

/-- If `Ext^r(V a, V b) ≠ 0` for some `r` (`a ≠ b`), then `(V a, V b)` is an exceptional pair:
every exceptional order puts `a` before `b`. -/
lemma pair_of_ext_ne_zero {a b : Fin n} (hab : a ≠ b) {r : ℤ} (h : (V a).ext (V b) r ≠ 0) :
    IsExc (V a).X ∧ IsExc (V b).X ∧ ∀ r, (V b).ext (V a) r = 0 := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  have hne : homDim (V a).X (V b).X ≠ 0 ∨ extDim1 (V a).X (V b).X ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h ((SRep.forall_ext_eq_zero_iff _ _).2 hc r)
  have := hτ.ext_eq_zero (hτ.symm_lt_of_ne_zero hab hne)
  refine ⟨hV.isExc a, hV.isExc b, ?_⟩
  simpa using this

/-- **Ordering, case 3a** (`V i ∈ S`): an exceptional order with `J_2` before `J_3`, where `J_3`
is the set of the other terms `l` with `Ext^•(V i, V l) ≠ 0`. -/
theorem exists_order_pos {i : Fin n} (hi : (V i).s = 0) :
    ∃ σ : Equiv.Perm (Fin n), IsExcSeq (V ∘ σ) ∧
      ∀ j l, j ∈ passSet V i → l ≠ i → l ∉ passSet V i → (¬ ∀ r, (V i).ext (V l) r = 0) →
        σ.symm j < σ.symm l := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  suffices hST : ∀ j l, j ∈ passSet V i →
      (l ≠ i ∧ l ∉ passSet V i ∧ ¬ ∀ r, (V i).ext (V l) r = 0) →
      ¬ Relation.ReflTransGen (precArrow V) l j by
    obtain ⟨σ, hσ, hσST⟩ := exists_isExcSeq_sep hτ _ _ hST
    exact ⟨σ, hσ, fun j l hj hli hlJ hl => hσST j l hj ⟨hli, hlJ, hl⟩⟩
  rintro j l hj ⟨hli, hlJ, hl⟩ hlj
  -- `l ∈ J_3`: `V l = (N, -1)` with `Ext¹(X_i, N) ≠ 0`
  rw [SRep.forall_ext_eq_zero_iff] at hl
  have hl1 : (V i).ext (V l) 1 = 0 := by
    by_contra h; exact hlJ ((mem_passSet_of_pos hi).2 ⟨hli, h⟩)
  have hls : (V l).s = -1 := by
    rcases hV.s_eq l with h | h
    · exfalso
      rw [SRep.ext_eq_extDim1 (by omega)] at hl1
      exact hl ⟨hV.homDim_eq_zero_of_s_eq hli.symm (by rw [hi, h]), hl1⟩
    · exact h
  rw [SRep.ext_eq_homDim (by omega)] at hl1
  have hle : extDim1 (V i).X (V l).X ≠ 0 := fun h => hl ⟨hl1, h⟩
  -- the chain `l ⇝ j` stays negative, so `j ∈ J_2^-`
  have hjs : (V j).s = -1 := hV.s_eq_neg_one_of_rtg hlj hls
  have hji := ne_of_mem_passSet hj
  have hj1 := ((mem_passSet_of_pos hi).1 hj).2
  rw [SRep.ext_eq_homDim (by omega)] at hj1
  -- the Hom-Ext cycle `i → j ⇝ l → i`
  have hjl := hV.rtg_homExt_of_rtg hlj (by rw [hls, hjs])
  have c1 : homExtArrow (fun a => (V a).X) i j := ⟨hji.symm, Or.inl hj1⟩
  have c2 : homExtArrow (fun a => (V a).X) l i := ⟨hli, Or.inr hle⟩
  exact hV.homExt_acyclic i ((Relation.TransGen.head' c1 hjl).tail c2)

/-- **Ordering, case 3b** (`V i ∈ S[-1]`): an exceptional order with `J'_3` before `J'_2`, where
`J'_3` is the set of the other terms `l` with `Ext^•(V l, V i) ≠ 0`. -/
theorem exists_order_neg {i : Fin n} (hi : (V i).s = -1) :
    ∃ σ : Equiv.Perm (Fin n), IsExcSeq (V ∘ σ) ∧
      ∀ j l, j ∈ passSet V i → l ≠ i → l ∉ passSet V i → (¬ ∀ r, (V l).ext (V i) r = 0) →
        σ.symm l < σ.symm j := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  suffices hST : ∀ l j, (l ≠ i ∧ l ∉ passSet V i ∧ ¬ ∀ r, (V l).ext (V i) r = 0) →
      j ∈ passSet V i → ¬ Relation.ReflTransGen (precArrow V) j l by
    obtain ⟨σ, hσ, hσST⟩ := exists_isExcSeq_sep hτ _ _ hST
    exact ⟨σ, hσ, fun j l hj hli hlJ hl => hσST l j ⟨hli, hlJ, hl⟩ hj⟩
  rintro l j ⟨hli, hlJ, hl⟩ hj hjl
  have hi' : (V i).s ≠ 0 := by omega
  -- `l ∈ J'_3`: `V l = (X, 0)` with `Ext¹(X, N_i) ≠ 0`
  rw [SRep.forall_ext_eq_zero_iff] at hl
  have hl1 : (V l).ext (V i) 1 = 0 := by
    by_contra h; exact hlJ ((mem_passSet_of_neg hi').2 ⟨hli, h⟩)
  have hls : (V l).s = 0 := by
    rcases hV.s_eq l with h | h
    · exact h
    · exfalso
      rw [SRep.ext_eq_extDim1 (by omega)] at hl1
      exact hl ⟨hV.homDim_eq_zero_of_s_eq hli (by rw [hi, h]), hl1⟩
  rw [SRep.ext_eq_homDim (by omega)] at hl1
  have hle : extDim1 (V l).X (V i).X ≠ 0 := fun h => hl ⟨hl1, h⟩
  -- the chain `j ⇝ l` ends positive, so it starts positive: `j ∈ J'^+_2`
  have hjs : (V j).s = 0 := by
    rcases hV.s_eq j with h | h
    · exact h
    · have := hV.s_eq_neg_one_of_rtg hjl h; omega
  have hji := ne_of_mem_passSet hj
  have hj1 := ((mem_passSet_of_neg hi').1 hj).2
  rw [SRep.ext_eq_homDim (by omega)] at hj1
  -- the Hom-Ext cycle `i → l ⇝ j → i`
  have hlj := hV.rtg_homExt_of_rtg hjl (by rw [hls, hjs])
  have c1 : homExtArrow (fun a => (V a).X) i l := ⟨hli.symm, Or.inr hle⟩
  have c2 : homExtArrow (fun a => (V a).X) j i := ⟨hji, Or.inl hj1⟩
  exact hV.homExt_acyclic i ((Relation.TransGen.head' c1 hlj).tail c2)

end IsNoncrossing

end Order

/-! ### The exceptional order of `ncMut V i` ([ST, L 4.18], steps 2–3) -/

section ExcOrder

variable {V : Fin n → SRep k B0}

lemma fin_add_one_eq [NeZero n] {c d : Fin n} (hd : (d : ℕ) = c + 1) : c + 1 = d := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by have := d.isLt; omega), hd]

/-- **Exceptional order of `ncMut V i`, case 3a** (`V i ∈ S`): braid `V i` to the right over the
block ending at the last `J_2` term (the non-`J_2` terms of the block commute with `V i`), then
shift it. -/
theorem IsNoncrossing.exists_isExcSeq_ncMut_pos (hV : IsNoncrossing V) {i : Fin n}
    (hi : (V i).s = 0) : ∃ τ : Equiv.Perm (Fin n), IsExcSeq (ncMut V i ∘ τ) := by
  classical
  haveI : NeZero n := NeZero.of_pos i.pos
  obtain ⟨σ, hσ, hord⟩ := hV.exists_order_pos hi
  obtain ⟨p, hp⟩ : ∃ p, σ.symm i = p := ⟨_, rfl⟩
  have hσp : σ p = i := by rw [← hp, Equiv.apply_symm_apply]
  have hσc : ∀ c, σ c = i → c = p := fun c h => by rw [← hp, ← h, Equiv.symm_apply_apply]
  -- every `J_2` term comes after `V i`
  have hJp : ∀ j ∈ passSet V i, p < σ.symm j := fun j hj => by
    have h1 := ((mem_passSet_of_pos hi).1 hj).2
    have hne : homDim (V i).X (V j).X ≠ 0 ∨ extDim1 (V i).X (V j).X ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 ((SRep.forall_ext_eq_zero_iff _ _).2 hc 1)
    rw [← hp]
    exact hσ.symm_lt_of_ne_zero (ne_of_mem_passSet hj).symm hne
  -- `q`: the position of the last `J_2` term (or `p`)
  obtain ⟨jq, hjq, hjq_eq⟩ :=
    Finset.exists_mem_eq_sup' (Finset.insert_nonempty i (passSet V i)) σ.symm
  obtain ⟨q, hq⟩ : ∃ q, σ.symm jq = q := ⟨_, rfl⟩
  have hle : ∀ j ∈ insert i (passSet V i), σ.symm j ≤ q := fun j hj => by
    rw [← hq, ← hjq_eq]; exact Finset.le_sup' σ.symm hj
  have hpq : p ≤ q := hp ▸ hle i (Finset.mem_insert_self _ _)
  have hJq : ∀ j ∈ passSet V i, σ.symm j ≤ q := fun j hj => hle j (Finset.mem_insert_of_mem hj)
  -- non-`J_2` terms of the block `(p, q]` commute with `V i`
  have hcomm : ∀ c, p < c → c ≤ q → σ c ∉ passSet V i → ∀ r, (V i).ext (V (σ c)) r = 0 := by
    intro c hpc hcq hcJ
    by_contra hne'
    have hci : σ c ≠ i := fun h => absurd (hσc c h) (ne_of_gt hpc)
    rcases Finset.mem_insert.1 hjq with h | h
    · rw [h, hp] at hq
      rw [← hq] at hcq
      exact absurd hpc (not_lt.2 hcq)
    · have := hord jq (σ c) h hci hcJ hne'
      rw [Equiv.symm_apply_apply, hq] at this
      exact absurd hcq (not_le.2 this)
  let F : Fin n → SRep k B0 := fun c =>
    if c = q then V i else ncMut V i (σ (Fin.cycleIcc p q c))
  have hF : IsExcSeq F := by
    refine hσ.lmut_block hpq (fun c hc => ?_) ?_ (fun c d hpc hcq hd => ?_)
    · have hcq : c ≠ q := by
        rintro rfl
        rcases hc with h | h
        · exact absurd (lt_of_lt_of_le h hpq) (lt_irrefl _)
        · exact absurd h (lt_irrefl _)
      have hcyc : Fin.cycleIcc p q c = c := by
        rcases hc with h | h
        · exact Fin.cycleIcc_of_lt h
        · exact Fin.cycleIcc_of_gt h
      have hci : σ c ≠ i := fun h => by
        have := hσc c h
        subst this
        rcases hc with h' | h'
        · exact lt_irrefl _ h'
        · exact absurd h' (not_lt.2 hpq)
      have hcJ : σ c ∉ passSet V i := fun hJ => by
        have h1 := hJp _ hJ
        have h2 := hJq _ hJ
        rw [Equiv.symm_apply_apply] at h1 h2
        rcases hc with h' | h'
        · exact lt_irrefl _ (h'.trans h1)
        · exact absurd h2 (not_le.2 h')
      simp only [F, if_neg hcq, hcyc, Function.comp_apply]
      exact ncMut_of_not_mem hci hcJ
    · simp only [F, if_pos rfl, Function.comp_apply, hσp]
    · have hcq' : c ≠ q := ne_of_lt hcq
      have hcyc : Fin.cycleIcc p q c = d := by
        rw [Fin.cycleIcc_of_ge_of_lt hpc hcq]; exact fin_add_one_eq hd
      have hpd : p < d := Fin.lt_def.2 (by have := Fin.le_def.1 hpc; omega)
      have hdq : d ≤ q := Fin.le_def.2 (by have := Fin.lt_def.1 hcq; omega)
      have hdi : σ d ≠ i := fun h => absurd (hσc d h) (ne_of_gt hpd)
      simp only [F, if_neg hcq', hcyc, Function.comp_apply, hσp]
      by_cases hdJ : σ d ∈ passSet V i
      · exact ncMut_of_mem_pos hi hdJ
      · rw [ncMut_of_not_mem hdi hdJ, lmutD_eq_self (hcomm d hpd hdq hdJ)]
  refine ⟨σ * Fin.cycleIcc p q, hF.of_X_eq fun c => ?_⟩
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, F]
  by_cases hcq : c = q
  · rw [if_pos hcq, hcq, Fin.cycleIcc_of_last hpq, hσp, ncMut_self]
  · rw [if_neg hcq]

/-- **Exceptional order of `ncMut V i`, case 3b** (`V i ∈ S[-1]`): braid `V i` to the left over
the block starting at the first `J'_2` term, then shift it. -/
theorem IsNoncrossing.exists_isExcSeq_ncMut_neg (hV : IsNoncrossing V) {i : Fin n}
    (hi : (V i).s = -1) : ∃ τ : Equiv.Perm (Fin n), IsExcSeq (ncMut V i ∘ τ) := by
  classical
  haveI : NeZero n := NeZero.of_pos i.pos
  have hi' : (V i).s ≠ 0 := by omega
  obtain ⟨σ, hσ, hord⟩ := hV.exists_order_neg hi
  obtain ⟨q, hq⟩ : ∃ q, σ.symm i = q := ⟨_, rfl⟩
  have hσq : σ q = i := by rw [← hq, Equiv.apply_symm_apply]
  have hσc : ∀ c, σ c = i → c = q := fun c h => by rw [← hq, ← h, Equiv.symm_apply_apply]
  -- every `J'_2` term comes before `V i`
  have hJq : ∀ j ∈ passSet V i, σ.symm j < q := fun j hj => by
    have h1 := ((mem_passSet_of_neg hi').1 hj).2
    have hne : homDim (V j).X (V i).X ≠ 0 ∨ extDim1 (V j).X (V i).X ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 ((SRep.forall_ext_eq_zero_iff _ _).2 hc 1)
    rw [← hq]
    exact hσ.symm_lt_of_ne_zero (ne_of_mem_passSet hj) hne
  -- `p`: the position of the first `J'_2` term (or `q`)
  obtain ⟨jp, hjp, hjp_eq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.insert_nonempty i (passSet V i)) σ.symm
  obtain ⟨p, hp⟩ : ∃ p, σ.symm jp = p := ⟨_, rfl⟩
  have hge : ∀ j ∈ insert i (passSet V i), p ≤ σ.symm j := fun j hj => by
    rw [← hp, ← hjp_eq]; exact Finset.inf'_le σ.symm hj
  have hpq : p ≤ q := hq ▸ hge i (Finset.mem_insert_self _ _)
  have hJp : ∀ j ∈ passSet V i, p ≤ σ.symm j := fun j hj => hge j (Finset.mem_insert_of_mem hj)
  -- non-`J'_2` terms of the block `[p, q)` commute with `V i`
  have hcomm : ∀ c, p ≤ c → c < q → σ c ∉ passSet V i → ∀ r, (V (σ c)).ext (V i) r = 0 := by
    intro c hpc hcq hcJ
    by_contra hne'
    have hci : σ c ≠ i := fun h => absurd (hσc c h) (ne_of_lt hcq)
    rcases Finset.mem_insert.1 hjp with h | h
    · rw [h, hq] at hp
      rw [hp] at hcq
      exact absurd hpc (not_le.2 hcq)
    · have := hord jp (σ c) h hci hcJ hne'
      rw [Equiv.symm_apply_apply, hp] at this
      exact absurd hpc (not_le.2 this)
  have hinv : ∀ c d, (Fin.cycleIcc p q) d = c → (Fin.cycleIcc p q)⁻¹ c = d := fun c d h => by
    rw [Equiv.Perm.inv_eq_iff_eq, h]
  let F : Fin n → SRep k B0 := fun c =>
    if c = p then V i else ncMut V i (σ ((Fin.cycleIcc p q)⁻¹ c))
  have hF : IsExcSeq F := by
    refine hσ.rmut_block hpq (fun c hc => ?_) ?_ (fun c d hpc hcq hd => ?_)
    · have hcp : c ≠ p := by
        rintro rfl
        rcases hc with h | h
        · exact absurd h (lt_irrefl _)
        · exact absurd (lt_of_le_of_lt hpq h) (lt_irrefl _)
      have hcyc : (Fin.cycleIcc p q)⁻¹ c = c := by
        apply hinv
        rcases hc with h | h
        · exact Fin.cycleIcc_of_lt h
        · exact Fin.cycleIcc_of_gt h
      have hci : σ c ≠ i := fun h => by
        have := hσc c h
        subst this
        rcases hc with h' | h'
        · exact absurd h' (not_lt.2 hpq)
        · exact lt_irrefl _ h'
      have hcJ : σ c ∉ passSet V i := fun hJ => by
        have h1 := hJp _ hJ
        have h2 := hJq _ hJ
        rw [Equiv.symm_apply_apply] at h1 h2
        rcases hc with h' | h'
        · exact absurd h1 (not_le.2 h')
        · exact lt_irrefl _ (h'.trans h2)
      simp only [F, if_neg hcp, hcyc, Function.comp_apply]
      exact ncMut_of_not_mem hci hcJ
    · simp only [F, if_pos rfl, Function.comp_apply, hσq]
    · have hcp : c ≠ p := ne_of_gt hpc
      have hpd : p ≤ d := Fin.le_def.2 (by have := Fin.lt_def.1 hpc; omega)
      have hdq : d < q := Fin.lt_def.2 (by have := Fin.le_def.1 hcq; omega)
      have hcyc : (Fin.cycleIcc p q)⁻¹ c = d := by
        apply hinv
        rw [Fin.cycleIcc_of_ge_of_lt hpd hdq]; exact fin_add_one_eq hd
      have hdi : σ d ≠ i := fun h => absurd (hσc d h) (ne_of_lt hdq)
      simp only [F, if_neg hcp, hcyc, Function.comp_apply, hσq]
      by_cases hdJ : σ d ∈ passSet V i
      · exact ncMut_of_mem_neg hi' hdJ
      · rw [ncMut_of_not_mem hdi hdJ, rmutD_eq_self (hcomm d hpd hdq hdJ)]
  refine ⟨σ * (Fin.cycleIcc p q)⁻¹, hF.of_X_eq fun c => ?_⟩
  simp only [Function.comp_apply, Equiv.Perm.coe_mul, F]
  by_cases hcp : c = p
  · rw [if_pos hcp, hcp, hinv p q (Fin.cycleIcc_of_last hpq), hσq, ncMut_self]
  · rw [if_neg hcp]

end ExcOrder

/-! ### `ncMut V i` is noncrossing ([ST, L 4.18], step 4) -/

section Noncrossing

variable {V : Fin n → SRep k B0} {i : Fin n}

namespace IsNoncrossing

variable (hV : IsNoncrossing V)
include hV

/-- Shifts stay in `{0, -1}`, case 3a. -/
lemma ncMut_s_pos (hi : (V i).s = 0) (a : Fin n) :
    (ncMut V i a).s = 0 ∨ (ncMut V i a).s = -1 := by
  by_cases hai : a = i
  · subst hai; rw [ncMut_self_of_pos hi]; simp [hi]
  by_cases ha : a ∈ passSet V i
  · rw [ncMut_of_mem_pos hi ha]
    have h1 := ((mem_passSet_of_pos hi).1 ha).2
    have hp := hV.pair_of_ext_ne_zero (Ne.symm hai) h1
    rcases hV.s_eq a with h | h
    · left
      rw [SRep.ext_eq_extDim1 (by omega)] at h1
      rw [lmutD_s_of_ext hp h1, h]
    · rcases lmutD_s (V i) (V a) with h' | h' <;> omega
  · rw [ncMut_of_not_mem hai ha]; exact hV.s_eq a

/-- Shifts stay in `{0, -1}`, case 3b. -/
lemma ncMut_s_neg (hi : (V i).s = -1) (a : Fin n) :
    (ncMut V i a).s = 0 ∨ (ncMut V i a).s = -1 := by
  have hi' : (V i).s ≠ 0 := by omega
  by_cases hai : a = i
  · subst hai; rw [ncMut_self_of_neg hi]; simp [hi]
  by_cases ha : a ∈ passSet V i
  · rw [ncMut_of_mem_neg hi' ha]
    have h1 := ((mem_passSet_of_neg hi').1 ha).2
    have hp := hV.pair_of_ext_ne_zero hai h1
    rcases hV.s_eq a with h | h
    · rcases rmutD_s (V a) (V i) with h' | h' <;> omega
    · right
      rw [SRep.ext_eq_extDim1 (by omega)] at h1
      rw [rmutD_s_of_ext hp h1, h]
  · rw [ncMut_of_not_mem hai ha]; exact hV.s_eq a

/-- The noncrossing vanishing conditions for `ncMut V i`, case 3a. -/
theorem ext_ncMut_pos (hi : (V i).s = 0) {a b : Fin n} (hab : a ≠ b) {r : ℤ}
    (hr : r = 0 ∨ r = -1) : (ncMut V i a).ext (ncMut V i b) r = 0 := by
  have hVr : ∀ a b, a ≠ b → (V a).ext (V b) r = 0 := fun a b h => by
    rcases hr with rfl | rfl
    · exact (hV.2.2 a b h).1
    · exact (hV.2.2 a b h).2
  have h1 : ∀ j ∈ passSet V i, (V i).ext (V j) 1 ≠ 0 := fun j hj =>
    ((mem_passSet_of_pos hi).1 hj).2
  have hpair : ∀ j ∈ passSet V i, IsExc (V i).X ∧ IsExc (V j).X ∧ ∀ r, (V j).ext (V i) r = 0 :=
    fun j hj => hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj).symm (h1 j hj)
  by_cases hai : a = i
  · subst hai
    rw [ncMut_self_of_pos hi, SRep.ext_shift_left]
    by_cases hb : b ∈ passSet V a
    · rw [ncMut_of_mem_pos hi hb]; exact ext_lmutD_eq_zero (hpair b hb) _
    · rw [ncMut_of_not_mem (Ne.symm hab) hb]
      rcases hr with rfl | rfl
      · by_contra h
        exact hb ((mem_passSet_of_pos hi).2 ⟨Ne.symm hab, by simpa using h⟩)
      · simpa using (hV.2.2 a b hab).1
  by_cases hbi : b = i
  · subst hbi
    rw [ncMut_self_of_pos hi, SRep.ext_shift_right]
    by_cases ha : a ∈ passSet V b
    · rw [ncMut_of_mem_pos hi ha]
      refine ext_lmutD_self_eq_zero (hpair a ha) fun κ hκ => ?_
      rw [SRep.deg_unique (hpair a ha) hκ (h1 a ha)]
      rcases hr with rfl | rfl <;> norm_num
    · rw [ncMut_of_not_mem hab ha]
      rcases hr with rfl | rfl
      · simpa using (hV.2.2 a b hab).2
      · apply SRep.ext_of_ne <;> rcases hV.s_eq a with h | h <;> rw [h, hi] <;> norm_num
  by_cases ha : a ∈ passSet V i <;> by_cases hb : b ∈ passSet V i
  · rw [ncMut_of_mem_pos hi ha, ncMut_of_mem_pos hi hb,
      ext_lmutD_lmutD_of (hpair a ha) (hpair b hb)]
    exact hVr a b hab
  · rw [ncMut_of_mem_pos hi ha, ncMut_of_not_mem hbi hb]
    exact ext_lmutD_left_eq_zero_of_one (hpair a ha) (h1 a ha) (hVr i b (Ne.symm hbi))
      (hVr a b hab)
  · rw [ncMut_of_not_mem hai ha, ncMut_of_mem_pos hi hb]
    exact ext_lmutD_right_eq_zero_of_one (hpair b hb) (h1 b hb) (hVr a i hai) (hVr a b hab)
  · rw [ncMut_of_not_mem hai ha, ncMut_of_not_mem hbi hb]
    exact hVr a b hab

/-- The noncrossing vanishing conditions for `ncMut V i`, case 3b. -/
theorem ext_ncMut_neg (hi : (V i).s = -1) {a b : Fin n} (hab : a ≠ b) {r : ℤ}
    (hr : r = 0 ∨ r = -1) : (ncMut V i a).ext (ncMut V i b) r = 0 := by
  have hi' : (V i).s ≠ 0 := by omega
  have hVr : ∀ a b, a ≠ b → (V a).ext (V b) r = 0 := fun a b h => by
    rcases hr with rfl | rfl
    · exact (hV.2.2 a b h).1
    · exact (hV.2.2 a b h).2
  have h1 : ∀ j ∈ passSet V i, (V j).ext (V i) 1 ≠ 0 := fun j hj =>
    ((mem_passSet_of_neg hi').1 hj).2
  have hpair : ∀ j ∈ passSet V i, IsExc (V j).X ∧ IsExc (V i).X ∧ ∀ r, (V i).ext (V j) r = 0 :=
    fun j hj => hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj) (h1 j hj)
  by_cases hai : a = i
  · subst hai
    rw [ncMut_self_of_neg hi, SRep.ext_shift_left]
    by_cases hb : b ∈ passSet V a
    · rw [ncMut_of_mem_neg hi' hb]
      refine ext_rmutD_self_eq_zero (hpair b hb) fun κ hκ => ?_
      rw [SRep.deg_unique (hpair b hb) hκ (h1 b hb)]
      rcases hr with rfl | rfl <;> norm_num
    · rw [ncMut_of_not_mem (Ne.symm hab) hb]
      rcases hr with rfl | rfl
      · simpa using (hV.2.2 a b hab).2
      · apply SRep.ext_of_ne <;> rcases hV.s_eq b with h | h <;> rw [h, hi] <;> norm_num
  by_cases hbi : b = i
  · subst hbi
    rw [ncMut_self_of_neg hi, SRep.ext_shift_right]
    by_cases ha : a ∈ passSet V b
    · rw [ncMut_of_mem_neg hi' ha]; exact ext_rmutD_eq_zero (hpair a ha) _
    · rw [ncMut_of_not_mem hab ha]
      rcases hr with rfl | rfl
      · by_contra h
        exact ha ((mem_passSet_of_neg hi').2 ⟨hab, by simpa using h⟩)
      · simpa using (hV.2.2 a b hab).1
  by_cases ha : a ∈ passSet V i <;> by_cases hb : b ∈ passSet V i
  · rw [ncMut_of_mem_neg hi' ha, ncMut_of_mem_neg hi' hb,
      ext_rmutD_rmutD_of (hpair a ha) (hpair b hb)]
    exact hVr a b hab
  · rw [ncMut_of_mem_neg hi' ha, ncMut_of_not_mem hbi hb]
    exact ext_rmutD_left_eq_zero_of_one (hpair a ha) (h1 a ha) (hVr a b hab)
      (hVr i b (Ne.symm hbi))
  · rw [ncMut_of_not_mem hai ha, ncMut_of_mem_neg hi' hb]
    exact ext_rmutD_right_eq_zero_of_one (hpair b hb) (h1 b hb) (hVr a b hab) (hVr a i hai)
  · rw [ncMut_of_not_mem hai ha, ncMut_of_not_mem hbi hb]
    exact hVr a b hab

end IsNoncrossing

/-- **[ST, L 4.18] (`CanMutate`)**: the noncrossing mutation of a noncrossing family at any index
is noncrossing. -/
theorem IsNoncrossing.ncMut (hV : IsNoncrossing V) (i : Fin n) : IsNoncrossing (ST.ncMut V i) := by
  rcases hV.s_eq i with hi | hi
  · exact ⟨hV.ncMut_s_pos hi, hV.exists_isExcSeq_ncMut_pos hi, fun a b hab =>
      ⟨hV.ext_ncMut_pos hi hab (Or.inl rfl), hV.ext_ncMut_pos hi hab (Or.inr rfl)⟩⟩
  · exact ⟨hV.ncMut_s_neg hi, hV.exists_isExcSeq_ncMut_neg hi, fun a b hab =>
      ⟨hV.ext_ncMut_neg hi hab (Or.inl rfl), hV.ext_ncMut_neg hi hab (Or.inr rfl)⟩⟩

end Noncrossing

/-! ### Classes mutate like c-vectors (BLUEPRINT §2.4(C); [ST, L 6.3], [RS3, Prop 2.13]) -/

section Classes

variable {V : Fin n → SRep k B0} {i j : Fin n}

lemma pos_natCast_sub {e d : ℕ} (h : e ≠ 0 → d = 0) : pos ((e : ℤ) - d) = e := by
  unfold pos
  by_cases he : e = 0
  · subst he; simp
  · rw [h he]; simp

lemma pos_eq_natCast {x : ℤ} {e d : ℕ} (hx : x = e - d) (h : e ≠ 0 → d = 0) : pos x = e := by
  rw [hx]; exact pos_natCast_sub h

namespace IsNoncrossing

variable (hskew : IsSkew B0) (hup : UpperLabelled B0) (hV : IsNoncrossing V)
include hskew hup hV

/-- The `ω`-sign computation, case 3a: `[ε ω([V i], [V j])]₊ = dim Ext¹(V i, V j)` for `j ≠ i`. -/
theorem pos_omega_pos (hi : (V i).s = 0) (hji : j ≠ i) :
    pos ((if Nonneg (V i).cls then 1 else -1) * bil B0 (V i).cls (V j).cls) =
      ((V i).ext (V j) 1 : ℤ) := by
  rw [hV.sign_cls, bil_skew_cls hskew hup, hi]
  rcases hV.s_eq j with hj | hj
  · -- `V j = (Y, 0)`: `ε ω = ext(X, Y) - ext(Y, X)`
    rw [hj, hV.homDim_eq_zero_of_s_eq hji.symm (by rw [hi, hj]),
      hV.homDim_eq_zero_of_s_eq hji (by rw [hi, hj]), SRep.ext_eq_extDim1 (by omega)]
    refine pos_eq_natCast (d := extDim1 (V j).X (V i).X) (by simp; ring) fun h => ?_
    have hp := hV.pair_of_ext_ne_zero hji.symm (r := 1)
      (by rwa [SRep.ext_eq_extDim1 (by omega)])
    exact ((SRep.forall_ext_eq_zero_iff _ _).1 hp.2.2).2
  · -- `V j = (N, -1)`: `ε ω = hom(X, N) - ext(X, N)`
    have h3 := hV.homDim_eq_zero_of_neg_pos hj hi
    rw [hj, h3.1, h3.2, SRep.ext_eq_homDim (by omega)]
    exact pos_eq_natCast (d := extDim1 (V i).X (V j).X) (by simp)
      fun h => (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hi hj).resolve_left h

/-- The `ω`-sign computation, case 3b: `[ε ω([V i], [V j])]₊ = dim Ext¹(V j, V i)` for `j ≠ i`. -/
theorem pos_omega_neg (hi : (V i).s = -1) (hji : j ≠ i) :
    pos ((if Nonneg (V i).cls then 1 else -1) * bil B0 (V i).cls (V j).cls) =
      ((V j).ext (V i) 1 : ℤ) := by
  rw [hV.sign_cls, bil_skew_cls hskew hup, hi]
  rcases hV.s_eq j with hj | hj
  · -- `V j = (X, 0)`: `ε ω = hom(X, N) - ext(X, N)`
    have h3 := hV.homDim_eq_zero_of_neg_pos hi hj
    rw [hj, h3.1, h3.2, SRep.ext_eq_homDim (by omega)]
    exact pos_eq_natCast (d := extDim1 (V j).X (V i).X) (by simp)
      fun h => (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hj hi).resolve_left h
  · -- `V j = (M, -1)`: `ε ω = ext(M, N) - ext(N, M)`
    rw [hj, hV.homDim_eq_zero_of_s_eq hji.symm (by rw [hi, hj]),
      hV.homDim_eq_zero_of_s_eq hji (by rw [hi, hj]), SRep.ext_eq_extDim1 (by omega)]
    refine pos_eq_natCast (d := extDim1 (V i).X (V j).X) (by simp; ring) fun h => ?_
    have hp := hV.pair_of_ext_ne_zero hji (r := 1) (by rwa [SRep.ext_eq_extDim1 (by omega)])
    exact ((SRep.forall_ext_eq_zero_iff _ _).1 hp.2.2).2

omit hskew hup in
/-- The mutated term itself: `[V'_i] = -[V_i]`. -/
theorem cls_ncMut_self (i : Fin n) : (ST.ncMut V i i).cls = -(V i).cls := by
  rcases hV.s_eq i with hi | hi
  · rw [ncMut_self_of_pos hi, SRep.cls_shift_neg_one]
  · rw [ncMut_self_of_neg hi, SRep.cls_shift_one]

/-- **Class of a mutated term, case 3a**: `[V'_j] = [V_j] + dim Ext¹(V i, V j) · [V i]` for
`j ≠ i` (`= s_{[V i]} [V_j]` on `J_2`, unchanged off `J_2`). -/
theorem cls_ncMut_of_ne_pos (hi : (V i).s = 0) (hji : j ≠ i) :
    (ST.ncMut V i j).cls = (V j).cls + ((V i).ext (V j) 1 : ℤ) • (V i).cls := by
  by_cases hj : j ∈ passSet V i
  · have h1 := ((mem_passSet_of_pos hi).1 hj).2
    have hp := hV.pair_of_ext_ne_zero hji.symm h1
    have hBA := (SRep.forall_ext_eq_zero_iff _ _).1 hp.2.2
    rw [ncMut_of_mem_pos hi hj, lmutD_cls hskew hup hp, reflMat_mulVec, bil_cartan_cls hskew hup,
      hBA.1, hBA.2, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [hi]
    rcases hV.s_eq j with hjs | hjs
    · rw [hjs, hV.homDim_eq_zero_of_s_eq hji.symm (by rw [hi, hjs]),
        SRep.ext_eq_extDim1 (by omega)]
      simp
    · rw [SRep.ext_eq_homDim (by omega) ] at h1 ⊢
      rw [hjs, (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hi hjs).resolve_left h1]
      simp
  · have h1 : (V i).ext (V j) 1 = 0 := by
      by_contra h; exact hj ((mem_passSet_of_pos hi).2 ⟨hji, h⟩)
    rw [ncMut_of_not_mem hji hj, h1]
    simp

/-- **Class of a mutated term, case 3b**: `[V'_j] = [V_j] + dim Ext¹(V j, V i) · [V i]` for
`j ≠ i`. -/
theorem cls_ncMut_of_ne_neg (hi : (V i).s = -1) (hji : j ≠ i) :
    (ST.ncMut V i j).cls = (V j).cls + ((V j).ext (V i) 1 : ℤ) • (V i).cls := by
  have hi' : (V i).s ≠ 0 := by omega
  by_cases hj : j ∈ passSet V i
  · have h1 := ((mem_passSet_of_neg hi').1 hj).2
    have hp := hV.pair_of_ext_ne_zero hji h1
    have hBA := (SRep.forall_ext_eq_zero_iff _ _).1 hp.2.2
    rw [ncMut_of_mem_neg hi' hj, rmutD_cls hskew hup hp, reflMat_mulVec, bil_cartan_cls hskew hup,
      hBA.1, hBA.2, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [hi]
    rcases hV.s_eq j with hjs | hjs
    · rw [SRep.ext_eq_homDim (by omega)] at h1 ⊢
      rw [hjs, (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hjs hi).resolve_left h1]
      simp
    · rw [hjs, hV.homDim_eq_zero_of_s_eq hji (by rw [hi, hjs]),
        SRep.ext_eq_extDim1 (by omega)]
      simp
  · have h1 : (V j).ext (V i) 1 = 0 := by
      by_contra h; exact hj ((mem_passSet_of_neg hi').2 ⟨hji, h⟩)
    rw [ncMut_of_not_mem hji hj, h1]
    simp

/-- **Classes mutate like c-vectors** (BLUEPRINT §2.4(C)): `[ncMut V i] = cmut B0 i [V]`. -/
theorem cls_ncMut (i : Fin n) :
    (fun j => (ST.ncMut V i j).cls) = cmut B0 i (fun j => (V j).cls) := by
  funext j
  simp only [cmut]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, hV.cls_ncMut_self]
  · rw [if_neg hji]
    change _ = _ + pos ((if Nonneg (V i).cls then 1 else -1) * bil B0 (V i).cls (V j).cls) • _
    rcases hV.s_eq i with hi | hi
    · rw [hV.pos_omega_pos hskew hup hi hji, hV.cls_ncMut_of_ne_pos hskew hup hi hji]
    · rw [hV.pos_omega_neg hskew hup hi hji, hV.cls_ncMut_of_ne_neg hskew hup hi hji]

/-- `ncMut` preserves real-root classes (classes change by `-1` and by the reflection in a real
root). -/
theorem isRealRoot_ncMut (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) (i : Fin n) :
    ∀ a, IsRealRoot (cartan B0) (ST.ncMut V i a).cls := by
  have hS := isCartanLike_cartan hskew
  intro a
  by_cases hai : a = i
  · subst hai
    rw [hV.cls_ncMut_self]
    exact (hroot a).neg hS
  by_cases ha : a ∈ passSet V i
  · rcases hV.s_eq i with h | h
    · have hp := hV.pair_of_ext_ne_zero (Ne.symm hai) ((mem_passSet_of_pos h).1 ha).2
      rw [ncMut_of_mem_pos h ha, lmutD_cls hskew hup hp]
      exact (IsRealRoot.reflMat_isW hS (hroot i)).isRealRoot (hroot a)
    · have h' : (V i).s ≠ 0 := by omega
      have hp := hV.pair_of_ext_ne_zero hai ((mem_passSet_of_neg h').1 ha).2
      rw [ncMut_of_mem_neg h' ha, rmutD_cls hskew hup hp]
      exact (IsRealRoot.reflMat_isW hS (hroot i)).isRealRoot (hroot a)
  · rw [ncMut_of_not_mem hai ha]; exact hroot a

end IsNoncrossing

end Classes

end QuiverMutation.ST
