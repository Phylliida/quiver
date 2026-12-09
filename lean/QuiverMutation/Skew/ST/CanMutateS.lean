import QuiverMutation.Skew.ST.NoncrossingS

/-!
# Noncrossing mutation: [ST, L 4.18] (`CanMutate`) and the class rule (milestone M6)

[ST, L 4.18, L 6.1, L 6.3]; [RS3, Prop 2.13] in computed form; BLUEPRINT §2.4(B), (C), §5 M6;
descent.md §2, §5.

* **Definitions.** `passSet V i` (`J_2` of [ST, L 4.18] for a positive term `V i`, resp. `J'_2` for
  a negative one), `ncMut V i` (the noncrossing mutation at `i`, as a function), `cmut B0 i c` (the
  c-vector mutation rule on classes, `B = Cᵀ B⁰ C`).
* **Interface (descent.md §5).** `ncMut_self`, `ncMut_of_not_mem`, `ncMut_of_mem_pos`,
  `ncMut_of_mem_neg`; the `passSet` table `mem_passSet_pos_pos`, `mem_passSet_pos_neg`,
  `IsNoncrossingS.mem_passSet_neg_neg`, `mem_passSet_neg_pos`.
* **Ordering lemma** ([ST, L 4.18], step 1). `exists_isExcSeq_sep` (a generic "put `S` before `T`"
  lemma for exceptional families, by an injective potential; no cycle arguments) and its two
  instances `IsNoncrossingS.exists_order_pos` (`J_2 < J_3`) / `IsNoncrossingS.exists_order_neg`
  (`J'_3 < J'_2`). The only nontrivial input is [ST]'s Hom-Ext cycle `i → b ⇝ l → i`, ruled out by
  `IsExcSeqS.homExt_acyclic` applied to the whole family (`IsNoncrossingS.homExt_acyclic`).
* **Exceptional order of `ncMut V i`** (steps 2–3): `IsExcSeqS.lmut_block` / `rmut_block` with the
  permutation `σ * Fin.cycleIcc p q` / `σ * (Fin.cycleIcc p q)⁻¹`, then `IsExcSeqS.of_X_eq`.
* **Noncrossing check** (step 4): `IsNoncrossingS.ext_ncMut_pos/neg`. Every case is one M4 lemma
  ([ST, L 4.6] `ext_lmutD_lmutD_of`, [ST, L 4.7] in its `κ = 1` form `ext_*_eq_zero_of_one`,
  `ext_*D_eq_zero`, `ext_*_self_eq_zero`) or a shift computation; no relative positions are needed.
* **Main theorems.** `IsNoncrossingS.ncMut` ([ST, L 4.18]: `ncMut V i` is noncrossing) and
  `IsNoncrossingS.cls_ncMut` (classes mutate by `cmut`), with the explicit forms
  `IsNoncrossingS.cls_ncMut_self` (`[V'_i] = -[V_i]`), `IsNoncrossingS.cls_ncMut_of_ne_pos/neg`
  (`[V'_j] = [V_j] + dim Ext¹ · [V_i]`) and `IsNoncrossingS.isRealRoot_ncMut` (`ncMut` preserves
  real-root classes).

**Name clash.** Once `IsNoncrossingS.ncMut` (the theorem) exists, `ncMut V i` written inside
`namespace IsNoncrossingS` resolves to the theorem; write `Skew.ncMut V i` there.

Conventions: as in `ST/Noncrossing.lean`. A permutation `σ` is an order: position `p` holds index
`σ p`, and `σ.symm a` is the position of `a`.
-/

namespace QuiverMutation.Skew

open Module Matrix

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### Definitions -/

section Defs

open Classical in
/-- `J_2` of [ST, L 4.18] for `V i ∈ S` (`Ext¹(V i, V j) ≠ 0`), resp. `J'_2` for `V i ∈ S[-1]`
(`Ext¹(V j, V i) ≠ 0`): the terms that the mutated term passes. -/
noncomputable def passSet (V : Fin n → SRepS S) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧
    if (V i).s = 0 then (V i).ext (V j) 1 ≠ 0 else (V j).ext (V i) 1 ≠ 0

open Classical in
/-- **Noncrossing mutation at `i`** (BLUEPRINT §2.4(B)): `V i` is shifted to the other side, every
term it passes is replaced by its left (`V i ∈ S`) or right (`V i ∈ S[-1]`) mutation, and all
other terms are kept. -/
noncomputable def ncMut (V : Fin n → SRepS S) (i : Fin n) : Fin n → SRepS S :=
  fun j => if j = i then ⟨(V i).X, if (V i).s = 0 then -1 else 0⟩
           else if j ∈ passSet V i then
             (if (V i).s = 0 then lmutD (V i) (V j) else rmutD (V j) (V i))
           else V j

/-- Class-level mutation for species: the `c`-vector mutation rule with `D B = Cᵀ (D B⁰) C`:
`c'_i = -c_i` and `c'_j = c_j + [ε ω(c_i, c_j)/d_i]₊ c_i` (`ω = Om d B⁰ = D B⁰`, `ε` the sign of `c_i`). -/
def cmutS (d : Fin n → ℤ) (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : Fin n → Vec n := fun j =>
  if j = i then -c i
  else c j + pos ((if Nonneg (c i) then 1 else -1) * (bil (SignCohSym.Om d B0) (c i) (c j) / d i)) • c i

variable {V : Fin n → SRepS S} {i j : Fin n}

lemma mem_passSet_of_pos (hi : (V i).s = 0) :
    j ∈ passSet V i ↔ j ≠ i ∧ (V i).ext (V j) 1 ≠ 0 := by
  simp [passSet, hi]

lemma mem_passSet_of_neg (hi : (V i).s ≠ 0) :
    j ∈ passSet V i ↔ j ≠ i ∧ (V j).ext (V i) 1 ≠ 0 := by
  simp [passSet, hi]

lemma self_not_mem_passSet (V : Fin n → SRepS S) (i : Fin n) : i ∉ passSet V i := by
  simp [passSet]

lemma ne_of_mem_passSet (h : j ∈ passSet V i) : j ≠ i := fun e => by
  rw [e] at h; exact self_not_mem_passSet V i h

@[simp] lemma ncMut_self (V : Fin n → SRepS S) (i : Fin n) :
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
  simp [SRepS.shift, hi]

lemma ncMut_self_of_neg (hi : (V i).s = -1) : ncMut V i i = (V i).shift 1 := by
  rw [ncMut_self, if_neg (by omega)]
  simp [SRepS.shift, hi]

/-! #### The `passSet` table (descent.md §2) -/

/-- `V k = (X, 0)`, `V j = (Y, 0)`: `j ∈ J(k)` iff `Ext¹(X, Y) ≠ 0`. -/
theorem IsNoncrossingS.mem_passSet_pos_pos (hV : IsNoncrossingS V) {k j : Fin n}
    (hk : (V k).s = 0) (hj : (V j).s = 0) :
    j ∈ passSet V k ↔ extDimS (V k).X (V j).X ≠ 0 := by
  rw [mem_passSet_of_pos hk, SRepS.ext_eq_extDim1 (by omega)]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [e] at h
  exact h (hV.isExc k).2.2

/-- `V k = (X, 0)`, `V j = (N, -1)`: `j ∈ J(k)` iff `Hom(X, N) ≠ 0`. -/
theorem mem_passSet_pos_neg {k j : Fin n} (hk : (V k).s = 0) (hj : (V j).s = -1) :
    j ∈ passSet V k ↔ homDimS (V k).X (V j).X ≠ 0 := by
  rw [mem_passSet_of_pos hk, SRepS.ext_eq_homDim (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e] at hj; omega, h⟩⟩

/-- `V k = (N, -1)`, `V j = (M, -1)`: `j ∈ J(k)` iff `Ext¹(M, N) ≠ 0`. -/
theorem IsNoncrossingS.mem_passSet_neg_neg (hV : IsNoncrossingS V) {k j : Fin n}
    (hk : (V k).s = -1) (hj : (V j).s = -1) :
    j ∈ passSet V k ↔ extDimS (V j).X (V k).X ≠ 0 := by
  rw [mem_passSet_of_neg (by omega), SRepS.ext_eq_extDim1 (by omega)]
  refine ⟨fun h => h.2, fun h => ⟨fun e => ?_, h⟩⟩
  rw [e] at h
  exact h (hV.isExc k).2.2

/-- `V k = (N, -1)`, `V j = (X, 0)`: `j ∈ J(k)` iff `Hom(X, N) ≠ 0`. -/
theorem mem_passSet_neg_pos {k j : Fin n} (hk : (V k).s = -1) (hj : (V j).s = 0) :
    j ∈ passSet V k ↔ homDimS (V j).X (V k).X ≠ 0 := by
  rw [mem_passSet_of_neg (by omega), SRepS.ext_eq_homDim (by omega)]
  exact ⟨fun h => h.2, fun h => ⟨fun e => by rw [e] at hj; omega, h⟩⟩

end Defs

/-! ### Ordering ([ST, L 4.18], step 1) -/

section Order

/-- Precedence arrows of a family: `u → v` iff `u ≠ v` and `Hom(X_u, X_v) ≠ 0` or
`Ext¹(X_u, X_v) ≠ 0`. Every exceptional order puts `u` before `v`. -/
def precArrow {m : ℕ} (E : Fin m → SRepS S) (u v : Fin m) : Prop :=
  u ≠ v ∧ (homDimS (E u).X (E v).X ≠ 0 ∨ extDimS (E u).X (E v).X ≠ 0)

/-- **Separation lemma.** Let `E` have an exceptional order. If no chain of precedence arrows
leads from a `T`-term to an `S`-term, some exceptional order puts every `S`-term before every
`T`-term. (Potential: `[reachable from T] · m + position`.) -/
theorem exists_isExcSeq_sep {m : ℕ} {E : Fin m → SRepS S} {τ : Equiv.Perm (Fin m)}
    (hτ : IsExcSeqS (E ∘ τ)) (S T : Fin m → Prop)
    (hST : ∀ s t, S s → T t → ¬ Relation.ReflTransGen (precArrow E) t s) :
    ∃ σ : Equiv.Perm (Fin m), IsExcSeqS (E ∘ σ) ∧ ∀ s t, S s → T t → σ.symm s < σ.symm t := by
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
  have hexc : ∀ a, IsExcS (E a).X := fun a => by simpa using hτ.1 (τ.symm a)
  obtain ⟨σ, hσ, hσR⟩ := exists_isExcSeq_of_acyclic hexc R (acyclic_of_lt f hR)
    (fun a b hab h => Or.inl ⟨hab, h⟩)
  refine ⟨σ, hσ, fun s t hs ht => hσR _ _ ?_⟩
  simp only [Equiv.apply_symm_apply]
  exact Or.inr ⟨hs, ht⟩

variable {V : Fin n → SRepS S}

namespace IsNoncrossingS

variable (hV : IsNoncrossingS V)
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
    have := hV.homDimS_eq_zero_of_neg_pos hu hv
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
  · exact absurd (hV.homDimS_eq_zero_of_s_eq h.1 hs) h'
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
    IsExcS (V a).X ∧ IsExcS (V b).X ∧ ∀ r, (V b).ext (V a) r = 0 := by
  obtain ⟨τ, hτ⟩ := hV.2.1
  have hne : homDimS (V a).X (V b).X ≠ 0 ∨ extDimS (V a).X (V b).X ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h ((SRepS.forall_ext_eq_zero_iff _ _).2 hc r)
  have := hτ.ext_eq_zero (hτ.symm_lt_of_ne_zero hab hne)
  refine ⟨hV.isExc a, hV.isExc b, ?_⟩
  simpa using this

/-- **Ordering, case 3a** (`V i ∈ S`): an exceptional order with `J_2` before `J_3`, where `J_3`
is the set of the other terms `l` with `Ext^•(V i, V l) ≠ 0`. -/
theorem exists_order_pos {i : Fin n} (hi : (V i).s = 0) :
    ∃ σ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ σ) ∧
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
  rw [SRepS.forall_ext_eq_zero_iff] at hl
  have hl1 : (V i).ext (V l) 1 = 0 := by
    by_contra h; exact hlJ ((mem_passSet_of_pos hi).2 ⟨hli, h⟩)
  have hls : (V l).s = -1 := by
    rcases hV.s_eq l with h | h
    · exfalso
      rw [SRepS.ext_eq_extDim1 (by omega)] at hl1
      exact hl ⟨hV.homDimS_eq_zero_of_s_eq hli.symm (by rw [hi, h]), hl1⟩
    · exact h
  rw [SRepS.ext_eq_homDim (by omega)] at hl1
  have hle : extDimS (V i).X (V l).X ≠ 0 := fun h => hl ⟨hl1, h⟩
  -- the chain `l ⇝ j` stays negative, so `j ∈ J_2^-`
  have hjs : (V j).s = -1 := hV.s_eq_neg_one_of_rtg hlj hls
  have hji := ne_of_mem_passSet hj
  have hj1 := ((mem_passSet_of_pos hi).1 hj).2
  rw [SRepS.ext_eq_homDim (by omega)] at hj1
  -- the Hom-Ext cycle `i → j ⇝ l → i`
  have hjl := hV.rtg_homExt_of_rtg hlj (by rw [hls, hjs])
  have c1 : homExtArrow (fun a => (V a).X) i j := ⟨hji.symm, Or.inl hj1⟩
  have c2 : homExtArrow (fun a => (V a).X) l i := ⟨hli, Or.inr hle⟩
  exact hV.homExt_acyclic i ((Relation.TransGen.head' c1 hjl).tail c2)

/-- **Ordering, case 3b** (`V i ∈ S[-1]`): an exceptional order with `J'_3` before `J'_2`, where
`J'_3` is the set of the other terms `l` with `Ext^•(V l, V i) ≠ 0`. -/
theorem exists_order_neg {i : Fin n} (hi : (V i).s = -1) :
    ∃ σ : Equiv.Perm (Fin n), IsExcSeqS (V ∘ σ) ∧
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
  rw [SRepS.forall_ext_eq_zero_iff] at hl
  have hl1 : (V l).ext (V i) 1 = 0 := by
    by_contra h; exact hlJ ((mem_passSet_of_neg hi').2 ⟨hli, h⟩)
  have hls : (V l).s = 0 := by
    rcases hV.s_eq l with h | h
    · exact h
    · exfalso
      rw [SRepS.ext_eq_extDim1 (by omega)] at hl1
      exact hl ⟨hV.homDimS_eq_zero_of_s_eq hli (by rw [hi, h]), hl1⟩
  rw [SRepS.ext_eq_homDim (by omega)] at hl1
  have hle : extDimS (V l).X (V i).X ≠ 0 := fun h => hl ⟨hl1, h⟩
  -- the chain `j ⇝ l` ends positive, so it starts positive: `j ∈ J'^+_2`
  have hjs : (V j).s = 0 := by
    rcases hV.s_eq j with h | h
    · exact h
    · have := hV.s_eq_neg_one_of_rtg hjl h; omega
  have hji := ne_of_mem_passSet hj
  have hj1 := ((mem_passSet_of_neg hi').1 hj).2
  rw [SRepS.ext_eq_homDim (by omega)] at hj1
  -- the Hom-Ext cycle `i → l ⇝ j → i`
  have hlj := hV.rtg_homExt_of_rtg hjl (by rw [hls, hjs])
  have c1 : homExtArrow (fun a => (V a).X) i l := ⟨hli.symm, Or.inr hle⟩
  have c2 : homExtArrow (fun a => (V a).X) j i := ⟨hji, Or.inl hj1⟩
  exact hV.homExt_acyclic i ((Relation.TransGen.head' c1 hlj).tail c2)

end IsNoncrossingS

end Order

/-! ### The exceptional order of `ncMut V i` ([ST, L 4.18], steps 2–3) -/

section ExcOrder

variable {V : Fin n → SRepS S}

lemma fin_add_one_eq [NeZero n] {c d : Fin n} (hd : (d : ℕ) = c + 1) : c + 1 = d := by
  apply Fin.ext
  rw [Fin.val_add_one_of_lt' (by have := d.isLt; omega), hd]

/-- **Exceptional order of `ncMut V i`, case 3a** (`V i ∈ S`): braid `V i` to the right over the
block ending at the last `J_2` term (the non-`J_2` terms of the block commute with `V i`), then
shift it. -/
theorem IsNoncrossingS.exists_isExcSeq_ncMut_pos (hV : IsNoncrossingS V) {i : Fin n}
    (hi : (V i).s = 0) : ∃ τ : Equiv.Perm (Fin n), IsExcSeqS (ncMut V i ∘ τ) := by
  classical
  haveI : NeZero n := NeZero.of_pos i.pos
  obtain ⟨σ, hσ, hord⟩ := hV.exists_order_pos hi
  obtain ⟨p, hp⟩ : ∃ p, σ.symm i = p := ⟨_, rfl⟩
  have hσp : σ p = i := by rw [← hp, Equiv.apply_symm_apply]
  have hσc : ∀ c, σ c = i → c = p := fun c h => by rw [← hp, ← h, Equiv.symm_apply_apply]
  -- every `J_2` term comes after `V i`
  have hJp : ∀ j ∈ passSet V i, p < σ.symm j := fun j hj => by
    have h1 := ((mem_passSet_of_pos hi).1 hj).2
    have hne : homDimS (V i).X (V j).X ≠ 0 ∨ extDimS (V i).X (V j).X ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 ((SRepS.forall_ext_eq_zero_iff _ _).2 hc 1)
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
  let F : Fin n → SRepS S := fun c =>
    if c = q then V i else ncMut V i (σ (Fin.cycleIcc p q c))
  have hF : IsExcSeqS F := by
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
theorem IsNoncrossingS.exists_isExcSeq_ncMut_neg (hV : IsNoncrossingS V) {i : Fin n}
    (hi : (V i).s = -1) : ∃ τ : Equiv.Perm (Fin n), IsExcSeqS (ncMut V i ∘ τ) := by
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
    have hne : homDimS (V j).X (V i).X ≠ 0 ∨ extDimS (V j).X (V i).X ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h1 ((SRepS.forall_ext_eq_zero_iff _ _).2 hc 1)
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
  let F : Fin n → SRepS S := fun c =>
    if c = p then V i else ncMut V i (σ ((Fin.cycleIcc p q)⁻¹ c))
  have hF : IsExcSeqS F := by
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

variable {V : Fin n → SRepS S} {i : Fin n}

namespace IsNoncrossingS

variable (hV : IsNoncrossingS V)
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
      rw [SRepS.ext_eq_extDim1 (by omega)] at h1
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
      rw [SRepS.ext_eq_extDim1 (by omega)] at h1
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
  have hpair : ∀ j ∈ passSet V i, IsExcS (V i).X ∧ IsExcS (V j).X ∧ ∀ r, (V j).ext (V i) r = 0 :=
    fun j hj => hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj).symm (h1 j hj)
  by_cases hai : a = i
  · subst hai
    rw [ncMut_self_of_pos hi, SRepS.ext_shift_left]
    by_cases hb : b ∈ passSet V a
    · rw [ncMut_of_mem_pos hi hb]; exact ext_lmutD_eq_zero (hpair b hb) _
    · rw [ncMut_of_not_mem (Ne.symm hab) hb]
      rcases hr with rfl | rfl
      · by_contra h
        exact hb ((mem_passSet_of_pos hi).2 ⟨Ne.symm hab, by simpa using h⟩)
      · simpa using (hV.2.2 a b hab).1
  by_cases hbi : b = i
  · subst hbi
    rw [ncMut_self_of_pos hi, SRepS.ext_shift_right]
    by_cases ha : a ∈ passSet V b
    · rw [ncMut_of_mem_pos hi ha]
      refine ext_lmutD_self_eq_zero (hpair a ha) fun κ hκ => ?_
      rw [SRepS.deg_unique (hpair a ha) hκ (h1 a ha)]
      rcases hr with rfl | rfl <;> norm_num
    · rw [ncMut_of_not_mem hab ha]
      rcases hr with rfl | rfl
      · simpa using (hV.2.2 a b hab).2
      · apply SRepS.ext_of_ne <;> rcases hV.s_eq a with h | h <;> rw [h, hi] <;> norm_num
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
  have hpair : ∀ j ∈ passSet V i, IsExcS (V j).X ∧ IsExcS (V i).X ∧ ∀ r, (V i).ext (V j) r = 0 :=
    fun j hj => hV.pair_of_ext_ne_zero (ne_of_mem_passSet hj) (h1 j hj)
  by_cases hai : a = i
  · subst hai
    rw [ncMut_self_of_neg hi, SRepS.ext_shift_left]
    by_cases hb : b ∈ passSet V a
    · rw [ncMut_of_mem_neg hi' hb]
      refine ext_rmutD_self_eq_zero (hpair b hb) fun κ hκ => ?_
      rw [SRepS.deg_unique (hpair b hb) hκ (h1 b hb)]
      rcases hr with rfl | rfl <;> norm_num
    · rw [ncMut_of_not_mem (Ne.symm hab) hb]
      rcases hr with rfl | rfl
      · simpa using (hV.2.2 a b hab).2
      · apply SRepS.ext_of_ne <;> rcases hV.s_eq b with h | h <;> rw [h, hi] <;> norm_num
  by_cases hbi : b = i
  · subst hbi
    rw [ncMut_self_of_neg hi, SRepS.ext_shift_right]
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

end IsNoncrossingS

/-- **[ST, L 4.18] (`CanMutate`)**: the noncrossing mutation of a noncrossing family at any index
is noncrossing. -/
theorem IsNoncrossingS.ncMut (hV : IsNoncrossingS V) (i : Fin n) : IsNoncrossingS (Skew.ncMut V i) := by
  rcases hV.s_eq i with hi | hi
  · exact ⟨hV.ncMut_s_pos hi, hV.exists_isExcSeq_ncMut_pos hi, fun a b hab =>
      ⟨hV.ext_ncMut_pos hi hab (Or.inl rfl), hV.ext_ncMut_pos hi hab (Or.inr rfl)⟩⟩
  · exact ⟨hV.ncMut_s_neg hi, hV.exists_isExcSeq_ncMut_neg hi, fun a b hab =>
      ⟨hV.ext_ncMut_neg hi hab (Or.inl rfl), hV.ext_ncMut_neg hi hab (Or.inr rfl)⟩⟩

end Noncrossing

/-! ### Classes mutate like c-vectors (BLUEPRINT §2.4(C); [ST, L 6.3], [RS3, Prop 2.13]) -/

section Classes

variable {V : Fin n → SRepS S} {i j : Fin n}

/-- `[(e - d)/h]₊ = e/h` when `h > 0` divides `e, d ≥ 0` and `e ≠ 0 → d = 0`. -/
lemma pos_div_sub {e d' h : ℤ} (hh : 0 < h) (he0 : 0 ≤ e) (hd0 : 0 ≤ d') (he : h ∣ e) (hd : h ∣ d')
    (hed : e ≠ 0 → d' = 0) : pos ((e - d') / h) = e / h := by
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := hd
  rw [← mul_sub, Int.mul_ediv_cancel_left _ hh.ne', Int.mul_ediv_cancel_left _ hh.ne']
  have ha : 0 ≤ a := by nlinarith
  have hb : 0 ≤ b := by nlinarith
  unfold pos
  rcases eq_or_ne a 0 with ha0 | ha0
  · subst ha0
    rw [zero_sub, max_eq_right (by omega)]
  · have hb0 : b = 0 := by
      have := hed (mul_ne_zero hh.ne' ha0)
      rcases mul_eq_zero.1 this with h1 | h1
      · omega
      · exact h1
    subst hb0
    rw [sub_zero, max_eq_left ha]

lemma dvd_hom_left {X : RepS S} (hX : IsExcS X) (Y : RepS S) : (homDimS X X : ℤ) ∣ homDimS X Y :=
  ⟨mIn X Y, by rw [homDimS_eq_mIn X Y hX.1 hX.2.1]; push_cast; ring⟩

lemma dvd_ext_left {X : RepS S} (hX : IsExcS X) (Y : RepS S) : (homDimS X X : ℤ) ∣ extDimS X Y :=
  ⟨mR X Y, by rw [extDimS_eq_mR X Y hX.1 hX.2.1]; push_cast; ring⟩

lemma dvd_hom_right {X : RepS S} (hX : IsExcS X) (Y : RepS S) : (homDimS X X : ℤ) ∣ homDimS Y X :=
  ⟨mOut Y X, by rw [homDimS_eq_mOut Y X hX.1 hX.2.1]; push_cast; ring⟩

lemma dvd_ext_right {X : RepS S} (hX : IsExcS X) (Y : RepS S) : (homDimS X X : ℤ) ∣ extDimS Y X :=
  ⟨mL Y X, by rw [extDimS_eq_mL Y X hX.1 hX.2.1]; push_cast; ring⟩

lemma homDimS_self_pos {X : RepS S} (hX : IsExcS X) : (0 : ℤ) < homDimS X X := by
  exact_mod_cast one_le_homDimS_self hX.1

/-- Reflections in classes of exceptional objects preserve `d(x) = (x, x)/2`. -/
lemma rootLen_reflMatS_cls (hR : RealS S d B0) {A : SRepS S} (hA : IsExcS A.X) (x : Vec n) :
    rootLen d B0 (reflMatS d B0 A.cls *ᵥ x) = rootLen d B0 x := by
  rw [reflMatS_cls hR hA]
  obtain ⟨c, hc⟩ : (homDimS A.X A.X : ℤ) ∣ bil (symz d B0) A.cls x :=
    dvd_bil_of_dvd (dvd_vecMul_symz_cls hR hA) x
  have hh := homDimS_self_pos hA
  have hvv : bil (symz d B0) A.cls A.cls = 2 * homDimS A.X A.X := by
    rw [bil_symz_cls hR, hA.2.2, neg_one_pow_natAbs_mul_self]; push_cast; ring
  have hxv : bil (symz d B0) x A.cls = bil (symz d B0) A.cls x := bil_symz_comm hR.1 _ _
  rw [hc, Int.mul_ediv_cancel_left _ hh.ne']
  unfold rootLen
  congr 1
  simp only [bil, mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at hvv hxv hc ⊢
  rw [hxv, hc, hvv]
  ring

namespace IsNoncrossingS

variable (hR : RealS S d B0) (hV : IsNoncrossingS V)
include hR hV

/-- The `ω`-sign computation, case 3a: `[ε ω([V i], [V j])/d_i]₊ = dim Ext¹(V i, V j)/d_i` for `j ≠ i`
(`d_i = dim End(V i)`). -/
theorem pos_omega_pos {e : ℤ} (hd : (homDimS (V i).X (V i).X : ℤ) = e) (hi : (V i).s = 0) (hji : j ≠ i) :
    pos ((if Nonneg (V i).cls then 1 else -1) * (bil (SignCohSym.Om d B0) (V i).cls (V j).cls / e)) =
      ((V i).ext (V j) 1 : ℤ) / e := by
  have hI := hV.isExc i
  have hsg : (if Nonneg (V i).cls then (1 : ℤ) else -1) = 1 := by rw [hV.sign_cls, hi]; rfl
  rw [hsg, one_mul, ← hd]
  rcases hV.s_eq j with hj | hj
  · have hω : bil (SignCohSym.Om d B0) (V i).cls (V j).cls =
        (extDimS (V i).X (V j).X : ℤ) - extDimS (V j).X (V i).X := by
      rw [bil_om_cls hR, hi, hj, hV.homDimS_eq_zero_of_s_eq hji.symm (by rw [hi, hj]),
        hV.homDimS_eq_zero_of_s_eq hji (by rw [hi, hj])]
      simp; ring
    rw [hω, SRepS.ext_eq_extDim1 (by omega)]
    refine pos_div_sub (homDimS_self_pos hI) (by positivity) (by positivity) (dvd_ext_left hI _)
      (dvd_ext_right hI _) fun h => ?_
    have hp := hV.pair_of_ext_ne_zero hji.symm (r := 1)
      (by rw [SRepS.ext_eq_extDim1 (by omega)]; exact_mod_cast h)
    exact_mod_cast ((SRepS.forall_ext_eq_zero_iff _ _).1 hp.2.2).2
  · have h3 := hV.homDimS_eq_zero_of_neg_pos hj hi
    have hω : bil (SignCohSym.Om d B0) (V i).cls (V j).cls =
        (homDimS (V i).X (V j).X : ℤ) - extDimS (V i).X (V j).X := by
      rw [bil_om_cls hR, hi, hj, h3.1, h3.2]
      simp
    rw [hω, SRepS.ext_eq_homDim (by omega)]
    exact pos_div_sub (homDimS_self_pos hI) (by positivity) (by positivity) (dvd_hom_left hI _)
      (dvd_ext_left hI _) fun h => by
        exact_mod_cast (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hi hj).resolve_left
          (by exact_mod_cast h)

/-- The `ω`-sign computation, case 3b: `[ε ω([V i], [V j])/d_i]₊ = dim Ext¹(V j, V i)/d_i` for `j ≠ i`. -/
theorem pos_omega_neg {e : ℤ} (hd : (homDimS (V i).X (V i).X : ℤ) = e) (hi : (V i).s = -1) (hji : j ≠ i) :
    pos ((if Nonneg (V i).cls then 1 else -1) * (bil (SignCohSym.Om d B0) (V i).cls (V j).cls / e)) =
      ((V j).ext (V i) 1 : ℤ) / e := by
  have hI := hV.isExc i
  have hsg : (if Nonneg (V i).cls then (1 : ℤ) else -1) = -1 := by rw [hV.sign_cls, hi]; rfl
  rw [hsg, ← hd]
  rcases hV.s_eq j with hj | hj
  · have h3 := hV.homDimS_eq_zero_of_neg_pos hi hj
    have hω : bil (SignCohSym.Om d B0) (V i).cls (V j).cls =
        -((homDimS (V j).X (V i).X : ℤ) - extDimS (V j).X (V i).X) := by
      rw [bil_om_cls hR, hi, hj, h3.1, h3.2]
      simp
    have hdv : (homDimS (V i).X (V i).X : ℤ) ∣ (homDimS (V j).X (V i).X : ℤ) - extDimS (V j).X (V i).X :=
      dvd_sub (dvd_hom_right hI _) (dvd_ext_right hI _)
    rw [hω, Int.neg_ediv_of_dvd hdv, neg_mul_neg, one_mul, SRepS.ext_eq_homDim (by omega)]
    exact pos_div_sub (homDimS_self_pos hI) (by positivity) (by positivity) (dvd_hom_right hI _)
      (dvd_ext_right hI _) fun h => by
        exact_mod_cast (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hj hi).resolve_left
          (by exact_mod_cast h)
  · have hω : bil (SignCohSym.Om d B0) (V i).cls (V j).cls =
        -((extDimS (V j).X (V i).X : ℤ) - extDimS (V i).X (V j).X) := by
      rw [bil_om_cls hR, hi, hj, hV.homDimS_eq_zero_of_s_eq hji.symm (by rw [hi, hj]),
        hV.homDimS_eq_zero_of_s_eq hji (by rw [hi, hj])]
      simp; ring
    have hdv : (homDimS (V i).X (V i).X : ℤ) ∣ (extDimS (V j).X (V i).X : ℤ) - extDimS (V i).X (V j).X :=
      dvd_sub (dvd_ext_right hI _) (dvd_ext_left hI _)
    rw [hω, Int.neg_ediv_of_dvd hdv, neg_mul_neg, one_mul, SRepS.ext_eq_extDim1 (by omega)]
    refine pos_div_sub (homDimS_self_pos hI) (by positivity) (by positivity) (dvd_ext_right hI _)
      (dvd_ext_left hI _) fun h => ?_
    have hp := hV.pair_of_ext_ne_zero hji (r := 1)
      (by rw [SRepS.ext_eq_extDim1 (by omega)]; exact_mod_cast h)
    exact_mod_cast ((SRepS.forall_ext_eq_zero_iff _ _).1 hp.2.2).2

omit hR in
/-- The mutated term itself: `[V'_i] = -[V_i]`. -/
theorem cls_ncMut_self (i : Fin n) : (Skew.ncMut V i i).cls = -(V i).cls := by
  rcases hV.s_eq i with hi | hi
  · rw [ncMut_self_of_pos hi, SRepS.cls_shift_neg_one]
  · rw [ncMut_self_of_neg hi, SRepS.cls_shift_one]

/-- **Class of a mutated term, case 3a**: `[V'_j] = [V_j] + (dim Ext¹(V i, V j)/d_i) · [V i]` for
`j ≠ i` (`= s_{[V i]} [V_j]` on `J_2`, unchanged off `J_2`). -/
theorem cls_ncMut_of_ne_pos (hi : (V i).s = 0) (hji : j ≠ i) :
    (Skew.ncMut V i j).cls =
      (V j).cls + (((V i).ext (V j) 1 : ℤ) / homDimS (V i).X (V i).X) • (V i).cls := by
  have hI := hV.isExc i
  by_cases hj : j ∈ passSet V i
  · have h1 := ((mem_passSet_of_pos hi).1 hj).2
    have hp := hV.pair_of_ext_ne_zero hji.symm h1
    have hBA := (SRepS.forall_ext_eq_zero_iff _ _).1 hp.2.2
    rw [ncMut_of_mem_pos hi hj, lmutD_cls hR hp, reflMatS_cls hR hI, bil_symz_cls hR,
      hBA.1, hBA.2, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [hi]
    rcases hV.s_eq j with hjs | hjs
    · rw [hjs, hV.homDimS_eq_zero_of_s_eq hji.symm (by rw [hi, hjs]),
        SRepS.ext_eq_extDim1 (by omega)]
      have hdv := dvd_ext_left hI (V j).X
      simp only [Int.natAbs_zero, pow_zero, one_mul, Nat.cast_zero, zero_sub, sub_zero, add_zero]
      rw [Int.neg_ediv_of_dvd hdv, neg_neg]
    · rw [SRepS.ext_eq_homDim (by omega)] at h1 ⊢
      rw [hjs, (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hi hjs).resolve_left h1]
      have hdv := dvd_hom_left hI (V j).X
      simp only [Int.natAbs_zero, pow_zero, one_mul, Nat.cast_zero, sub_zero, add_zero]
      rw [show (-1 : ℤ) ^ (-1 : ℤ).natAbs = -1 by rfl, neg_one_mul, Int.neg_ediv_of_dvd hdv, neg_neg]
  · have h1 : (V i).ext (V j) 1 = 0 := by
      by_contra h; exact hj ((mem_passSet_of_pos hi).2 ⟨hji, h⟩)
    rw [ncMut_of_not_mem hji hj, h1]
    simp

/-- **Class of a mutated term, case 3b**: `[V'_j] = [V_j] + (dim Ext¹(V j, V i)/d_i) · [V i]` for
`j ≠ i`. -/
theorem cls_ncMut_of_ne_neg (hi : (V i).s = -1) (hji : j ≠ i) :
    (Skew.ncMut V i j).cls =
      (V j).cls + (((V j).ext (V i) 1 : ℤ) / homDimS (V i).X (V i).X) • (V i).cls := by
  have hI := hV.isExc i
  have hi' : (V i).s ≠ 0 := by omega
  by_cases hj : j ∈ passSet V i
  · have h1 := ((mem_passSet_of_neg hi').1 hj).2
    have hp := hV.pair_of_ext_ne_zero hji h1
    have hBA := (SRepS.forall_ext_eq_zero_iff _ _).1 hp.2.2
    rw [ncMut_of_mem_neg hi' hj, rmutD_cls hR hp, reflMatS_cls hR hI, bil_symz_cls hR,
      hBA.1, hBA.2, sub_eq_add_neg, ← neg_smul]
    congr 2
    rw [hi]
    rcases hV.s_eq j with hjs | hjs
    · rw [SRepS.ext_eq_homDim (by omega)] at h1 ⊢
      rw [hjs, (hV.hom_eq_zero_or_ext_eq_zero_of_pos_neg hjs hi).resolve_left h1]
      have hdv := dvd_hom_right hI (V j).X
      simp only [Int.natAbs_zero, pow_zero, mul_one, Nat.cast_zero, sub_zero, zero_add]
      rw [show (-1 : ℤ) ^ (-1 : ℤ).natAbs = -1 by rfl, neg_one_mul, Int.neg_ediv_of_dvd hdv, neg_neg]
    · rw [hjs, hV.homDimS_eq_zero_of_s_eq hji (by rw [hi, hjs]),
        SRepS.ext_eq_extDim1 (by omega)]
      have hdv := dvd_ext_right hI (V j).X
      simp only [Nat.cast_zero, zero_sub, zero_add, neg_zero]
      rw [show (-1 : ℤ) ^ (-1 : ℤ).natAbs * (-1 : ℤ) ^ (-1 : ℤ).natAbs = 1 by rfl, one_mul,
        Int.neg_ediv_of_dvd hdv, neg_neg]
  · have h1 : (V j).ext (V i) 1 = 0 := by
      by_contra h; exact hj ((mem_passSet_of_neg hi').2 ⟨hji, h⟩)
    rw [ncMut_of_not_mem hji hj, h1]
    simp

/-- **Classes mutate like c-vectors**: `[ncMut V i] = cmutS d B0 i [V]` (given `dim End(V a) = d_a`). -/
theorem cls_ncMut (hd : ∀ a, (homDimS (V a).X (V a).X : ℤ) = d a) (i : Fin n) :
    (fun j => (Skew.ncMut V i j).cls) = cmutS d B0 i (fun j => (V j).cls) := by
  funext j
  simp only [cmutS]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, hV.cls_ncMut_self]
  · rw [if_neg hji]
    rcases hV.s_eq i with hi | hi
    · rw [hV.pos_omega_pos hR (hd i) hi hji, hV.cls_ncMut_of_ne_pos hR hi hji, hd i]
    · rw [hV.pos_omega_neg hR (hd i) hi hji, hV.cls_ncMut_of_ne_neg hR hi hji, hd i]

/-- `ncMut` preserves real-root classes (classes change by `-1` and by the reflection in a real
root). -/
theorem isRealRoot_ncMut (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) (i : Fin n) :
    ∀ a, IsRealRoot (cartan B0) (Skew.ncMut V i a).cls := by
  intro a
  by_cases hai : a = i
  · subst hai
    rw [hV.cls_ncMut_self]
    exact realRoot_neg hR.1 (hroot a)
  by_cases ha : a ∈ passSet V i
  · rcases hV.s_eq i with h | h
    · have hp := hV.pair_of_ext_ne_zero (Ne.symm hai) ((mem_passSet_of_pos h).1 ha).2
      rw [ncMut_of_mem_pos h ha, lmutD_cls hR hp]
      exact realRoot_reflMatS hR.1 (hroot i) (hroot a)
    · have h' : (V i).s ≠ 0 := by omega
      have hp := hV.pair_of_ext_ne_zero hai ((mem_passSet_of_neg h').1 ha).2
      rw [ncMut_of_mem_neg h' ha, rmutD_cls hR hp]
      exact realRoot_reflMatS hR.1 (hroot i) (hroot a)
  · rw [ncMut_of_not_mem hai ha]; exact hroot a

/-- `ncMut` preserves `d([V a]) = (x, x)/2`. -/
theorem rootLen_ncMut (i a : Fin n) :
    rootLen d B0 (Skew.ncMut V i a).cls = rootLen d B0 (V a).cls := by
  by_cases hai : a = i
  · subst hai
    rw [hV.cls_ncMut_self]
    simp only [rootLen, bil, mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  by_cases ha : a ∈ passSet V i
  · rcases hV.s_eq i with h | h
    · have hp := hV.pair_of_ext_ne_zero (Ne.symm hai) ((mem_passSet_of_pos h).1 ha).2
      rw [ncMut_of_mem_pos h ha, lmutD_cls hR hp, rootLen_reflMatS_cls hR (hV.isExc i)]
    · have h' : (V i).s ≠ 0 := by omega
      have hp := hV.pair_of_ext_ne_zero hai ((mem_passSet_of_neg h').1 ha).2
      rw [ncMut_of_mem_neg h' ha, rmutD_cls hR hp, rootLen_reflMatS_cls hR (hV.isExc i)]
  · rw [ncMut_of_not_mem hai ha]

/-- `ncMut` preserves `dim End(V a)`. -/
theorem homDimS_ncMut (i a : Fin n) :
    homDimS (Skew.ncMut V i a).X (Skew.ncMut V i a).X = homDimS (V a).X (V a).X := by
  have h1 := rootLen_cls hR ((hV.ncMut i).isExc a)
  have h2 := rootLen_cls hR (hV.isExc a)
  rw [hV.rootLen_ncMut hR i a] at h1
  exact_mod_cast h1.symm.trans h2

end IsNoncrossingS

end Classes

end QuiverMutation.Skew
