import QuiverMutation.Skew.ST.NoncrossingS
import QuiverMutation.Skew.ST.HurwitzS

/-!
# Braid lifting and the "if" direction of [ST, §8] (milestone M9)

[CB92, Lemma 9]; [IS, Thm 4.1 (2)⇒(1)]; [HK, Prop 4.6]; [ST, §8, proof of Thm 1.4, "if"].

* **Braid action on exceptional sequences of shifted objects** (`braidActS`, `braidWordS`). It mirrors
  the Hurwitz action `hurwitz` of M8 letter by letter:
  * `(true, i)`: `(…, E_i, E_{i+1}, …) ↦ (…, L_{E_i} E_{i+1}, E_i, …)` (`lmutD`);
  * `(false, i)`: `(…, E_i, E_{i+1}, …) ↦ (…, E_{i+1}, R_{E_{i+1}} E_i, …)` (`rmutD`);
  * the identity if `i + 1 ≥ m`.

  ([HK] call the `R`-direction `σ_i`; only the matching with `hurwitz` matters here.) Exceptional
  sequences are preserved (`IsExcSeqS.braidActS`, from M4's `lmut_adj`/`rmut_adj`), and since `lmutD`,
  `rmutD` are shifted so that `[L_A B] = s_{[A]} [B]` and `[R_B A] = s_{[B]} [A]` hold exactly,
  classes follow the Hurwitz action **with no signs** (`cls_braidWord`).
* **Reshifting** (`reshiftS`): replacing each term by the shift of its module in `{0, -1}` whose
  class is a prescribed `±`-class (`cls_reshift`).
* **[ST, §8]** (`IsExcSeqS.isNoncrossing`): a complete exceptional sequence in `S ∪ S[-1]` with the
  positive terms first, whose classes satisfy condition (2), is noncrossing. Same-sign pairs use
  condition (2) and [ST, L 4.1] (`hom_eq_zero_or_ext_eq_zero`); a negative term before a positive
  one is excluded by "positives first", so that pair is covered by exceptionality ([ST] leave this
  implicit: they only treat `E_i ∈ S`, `E_j ∈ S[-1]` with `i < j`).
* **[IS, Thm 4.1] (2)⇒(1)** (`exists_isExcSeq_of_reflProd`): real roots whose reflections
  multiply to `c` are exactly the classes of a complete exceptional sequence in `S ∪ S[-1]`.
  Hurwitz transitivity (M8) gives a braid word, `(S_1, …, S_n)` is braided along it, and each term
  is reshifted.
* **Main theorem** `exists_noncrossing_of_conditions`: vectors satisfying conditions (1)–(3) of
  [ST, Thm 1.4] are the classes of a noncrossing family (any field `k`). Proof:
  `exists_isExcSeq_of_reflProd` for `v ∘ τ`, then `IsExcSeqS.isNoncrossing`, reindex by `τ⁻¹`.
-/

namespace QuiverMutation.Skew

open Matrix

variable {n : ℕ} {k : Type} [Field k] {S : SpeciesS k n} {d : Fin n → ℤ} {B0 : Mat n}

/-! ### The braid action on sequences of shifted objects -/

section BraidAct

/-- One braid move on a sequence of shifted objects (BLUEPRINT §5 M9; same shape as `hurwitz`):
`(true, i)` puts `L_{E_i} E_{i+1}` at `i` and `E_i` at `i + 1`; `(false, i)` puts `E_{i+1}` at `i`
and `R_{E_{i+1}} E_i` at `i + 1`; identity if `i + 1 ≥ m`. -/
noncomputable def braidActS {m : ℕ} (g : Bool × ℕ) (E : Fin m → SRepS S) : Fin m → SRepS S :=
  fun a =>
    if h : g.2 + 1 < m then
      if a.val = g.2 then
        (if g.1 then lmutD (E ⟨g.2, by omega⟩) (E ⟨g.2 + 1, h⟩) else E ⟨g.2 + 1, h⟩)
      else if a.val = g.2 + 1 then
        (if g.1 then E ⟨g.2, by omega⟩ else rmutD (E ⟨g.2, by omega⟩) (E ⟨g.2 + 1, h⟩))
      else E a
    else E a

/-- A braid word acts letter by letter, first letter first (as `hurwitzWord`). -/
noncomputable def braidWordS {m : ℕ} (w : List (Bool × ℕ)) (E : Fin m → SRepS S) :
    Fin m → SRepS S :=
  w.foldl (fun E g => braidActS g E) E

@[simp] lemma braidWordS_nil {m : ℕ} (E : Fin m → SRepS S) : braidWordS [] E = E := rfl

@[simp] lemma braidWordS_cons {m : ℕ} (g : Bool × ℕ) (w : List (Bool × ℕ)) (E : Fin m → SRepS S) :
    braidWordS (g :: w) E = braidWordS w (braidActS g E) := rfl

lemma braidWordS_append {m : ℕ} (w w' : List (Bool × ℕ)) (E : Fin m → SRepS S) :
    braidWordS (w ++ w') E = braidWordS w' (braidWordS w E) := by
  simp [braidWordS, List.foldl_append]

lemma braidActS_of_not_lt {m : ℕ} {g : Bool × ℕ} (h : ¬ g.2 + 1 < m) (E : Fin m → SRepS S) :
    braidActS g E = E := by
  funext a
  simp [braidActS, h]

/-- `braidActS (true, i)` in the form of `IsExcSeqS.lmut_adj`. -/
lemma braidActS_true {m i : ℕ} (h : i + 1 < m) (E : Fin m → SRepS S) :
    braidActS (true, i) E = fun c =>
      if c = ⟨i, by omega⟩ then lmutD (E ⟨i, by omega⟩) (E ⟨i + 1, h⟩)
      else if c = ⟨i + 1, h⟩ then E ⟨i, by omega⟩ else E c := by
  funext c
  simp only [braidActS, dif_pos h, if_true, Fin.ext_iff]

/-- `braidActS (false, i)` in the form of `IsExcSeqS.rmut_adj`. -/
lemma braidActS_false {m i : ℕ} (h : i + 1 < m) (E : Fin m → SRepS S) :
    braidActS (false, i) E = fun c =>
      if c = ⟨i, by omega⟩ then E ⟨i + 1, h⟩
      else if c = ⟨i + 1, h⟩ then rmutD (E ⟨i, by omega⟩) (E ⟨i + 1, h⟩) else E c := by
  funext c
  simp only [braidActS, dif_pos h, Bool.false_eq_true, if_false, Fin.ext_iff]

/-- **Braid moves preserve exceptional sequences** ([CB92, L 9]; M4's `lmut_adj`/`rmut_adj`). -/
theorem IsExcSeqS.braidActS {m : ℕ} {E : Fin m → SRepS S} (hE : IsExcSeqS E) (g : Bool × ℕ) :
    IsExcSeqS (Skew.braidActS g E) := by
  obtain ⟨b, i⟩ := g
  by_cases h : i + 1 < m
  · cases b
    · rw [braidActS_false h]
      exact hE.rmut_adj (i := ⟨i, by omega⟩) (j := ⟨i + 1, h⟩) rfl
    · rw [braidActS_true h]
      exact hE.lmut_adj (i := ⟨i, by omega⟩) (j := ⟨i + 1, h⟩) rfl
  · rw [braidActS_of_not_lt h]
    exact hE

theorem IsExcSeqS.braidWordS {m : ℕ} {E : Fin m → SRepS S} (hE : IsExcSeqS E)
    (w : List (Bool × ℕ)) : IsExcSeqS (Skew.braidWordS w E) := by
  induction w generalizing E with
  | nil => exact hE
  | cons g w ih => exact ih (hE.braidActS g)

/-- One braid move acts on classes by the corresponding Hurwitz move ([ST, L 4.3]). -/
theorem cls_braidAct (hR : RealS S d B0) {m : ℕ}
    {E : Fin m → SRepS S} (hE : IsExcSeqS E) (g : Bool × ℕ) (a : Fin m) :
    (Skew.braidActS g E a).cls = hurwitz d B0 g (fun b => (E b).cls) a := by
  obtain ⟨b, i⟩ := g
  by_cases h : i + 1 < m
  · have hp : IsExcS (E ⟨i, by omega⟩).X ∧ IsExcS (E ⟨i + 1, h⟩).X ∧
        ∀ r, (E ⟨i + 1, h⟩).ext (E ⟨i, by omega⟩) r = 0 :=
      ⟨hE.1 _, hE.1 _, hE.ext_eq_zero (Fin.lt_def.2 (by simp))⟩
    simp only [Skew.braidActS, hurwitz, dif_pos h]
    split_ifs
    · exact lmutD_cls hR hp
    · rfl
    · rfl
    · exact rmutD_cls hR hp
    · rfl
  · simp [Skew.braidActS, hurwitz, h]

/-- **`cls_braidWord`**: classes of a braided exceptional sequence follow the Hurwitz action
exactly (no signs, thanks to the shifted mutations of M4). -/
theorem cls_braidWord (hR : RealS S d B0) {m : ℕ}
    {E : Fin m → SRepS S} (hE : IsExcSeqS E) (w : List (Bool × ℕ)) (a : Fin m) :
    ((w.foldl (fun E g => Skew.braidActS g E) E) a).cls =
      hurwitzWord d B0 w (fun b => (E b).cls) a := by
  induction w generalizing E with
  | nil => rfl
  | cons g w ih =>
    rw [List.foldl_cons, ih (hE.braidActS g), hurwitzWord_cons]
    congr 1
    funext b
    exact cls_braidAct hR hE g b

end BraidAct

/-! ### Reshifting to prescribed classes -/

section Reshift

/-- Replace each term by the shift of its module in `{0, -1}` given by the sign of `u`. -/
def reshiftS {m : ℕ} (E : Fin m → SRepS S) (u : Fin m → Vec n) : Fin m → SRepS S :=
  fun p => ⟨(E p).X, if Nonneg (u p) then 0 else -1⟩

@[simp] lemma reshiftS_X {m : ℕ} (E : Fin m → SRepS S) (u : Fin m → Vec n) (p : Fin m) :
    (reshiftS E u p).X = (E p).X := rfl

lemma reshiftS_s {m : ℕ} (E : Fin m → SRepS S) (u : Fin m → Vec n) (p : Fin m) :
    (reshiftS E u p).s = 0 ∨ (reshiftS E u p).s = -1 := by
  unfold reshiftS
  split_ifs <;> simp

lemma IsExcSeqS.reshiftS {m : ℕ} {E : Fin m → SRepS S} (hE : IsExcSeqS E) (u : Fin m → Vec n) :
    IsExcSeqS (Skew.reshiftS E u) :=
  hE.of_X_eq fun _ => rfl

/-- If `[E_p] = ±u_p` and `E_p` is exceptional, the reshifted term has class exactly `u_p`
(dimension vectors are nonnegative and nonzero). -/
lemma cls_reshift {m : ℕ} {E : Fin m → SRepS S} {u : Fin m → Vec n} {p : Fin m}
    (hE : IsExcS (E p).X) (hu : (E p).cls = u p ∨ (E p).cls = -u p) :
    (reshiftS E u p).cls = u p := by
  have hd : (E p).X.dimv = u p ∨ (E p).X.dimv = -u p := by
    rw [SRepS.dimv_eq_smul_cls]
    rcases neg_one_pow_eq_or ℤ (E p).s.natAbs with h | h <;> rw [h] <;>
      rcases hu with hu | hu <;> rw [hu] <;> simp
  have hnz := hE.dimv_ne_zero
  have hnn := (E p).X.dimv_nonneg
  by_cases hn : Nonneg (u p)
  · rw [SRepS.cls_of_s_eq_zero (by simp [reshiftS, hn]), reshiftS_X]
    rcases hd with hd | hd
    · exact hd
    · refine absurd ?_ hnz
      refine eq_zero_of_nonneg_of_nonpos hnn fun i => ?_
      rw [hd, Pi.neg_apply]
      exact neg_nonpos.2 (hn i)
  · rw [SRepS.cls_of_s_eq_neg_one (by simp [reshiftS, hn]), reshiftS_X]
    rcases hd with hd | hd
    · exact absurd (hd ▸ hnn) hn
    · rw [hd, neg_neg]

end Reshift

/-! ### [ST, §8]: exceptional sequences satisfying condition (2) are noncrossing -/

section Noncrossing

/-- **[ST, §8], "if", noncrossing check.** A complete exceptional sequence with terms in
`S ∪ S[-1]`, positive terms first, whose classes satisfy condition (2) of [ST, Thm 1.4], is
noncrossing. -/
theorem IsExcSeqS.isNoncrossing (hR : RealS S d B0)
    {F : Fin n → SRepS S} (hF : IsExcSeqS F) (hs : ∀ p, (F p).s = 0 ∨ (F p).s = -1)
    (hpos : ∀ p q, p < q → ¬ ((F p).s = -1 ∧ (F q).s = 0))
    (h2 : ∀ p q, p ≠ q → (F p).s = (F q).s → bil (symz d B0) (F p).cls (F q).cls ≤ 0) :
    IsNoncrossingS F := by
  refine isNoncrossing_of hs ⟨1, by simpa using hF⟩ (fun p q hpq hsq => ?_) (fun p q hp hq => ?_)
  · rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `p` before `q`: (2) gives `hom - ext ≤ 0`, and [ST, L 4.1] kills `hom`
      have hqp := hF.2 p q hlt
      have hb := h2 p q hpq hsq
      rw [bil_symz_cls hR, hsq, neg_one_pow_natAbs_mul_self, hqp.1, hqp.2, one_mul]
        at hb
      have L41 := hom_eq_zero_or_ext_eq_zero (hF.1 p) (hF.1 q) hqp
      push_cast at hb
      omega
    · exact (hF.2 q p hlt).1
  · have hpq : p ≠ q := by rintro rfl; omega
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · exact absurd ⟨hp, hq⟩ (hpos p q hlt)
    · exact hF.2 q p hlt

end Noncrossing

/-! ### Coxeter factorizations lift to exceptional sequences -/

/-- **[IS, Thm 4.1], (2)⇒(1), in shifted form**: if real roots `r_0, …, r_{n-1}` satisfy
`s_{r_0} ⋯ s_{r_{n-1}} = c`, there is a complete exceptional sequence of objects of `S ∪ S[-1]`
whose classes are exactly the `r_a` (over any field `k`). Hurwitz transitivity (M8) gives a braid
word taking `(e_a)` to `(±r_a)`; braiding `(S_1, …, S_n)` along it (`cls_braidWord`) and reshifting
(`cls_reshift`) gives the sequence. -/
theorem exists_isExcSeq_of_reflProd (hR : RealS S d B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProdS d B0 r = coxeter B0) :
    ∃ E : Fin n → SRepS S, IsExcSeqS E ∧ (∀ a, (E a).s = 0 ∨ (E a).s = -1) ∧
      ∀ a, (E a).cls = r a := by
  obtain ⟨w, hw⟩ := hurwitz_transitiveS hR.1 r hr hprod
  have hE : IsExcSeqS (braidWordS w (baseNC (S := S))) :=
    (isExcSeq_baseNC hR).braidWordS w
  have hEcls : ∀ p, (braidWordS w (baseNC (S := S)) p).cls = r p ∨
      (braidWordS w (baseNC (S := S)) p).cls = -r p := by
    intro p
    have h := cls_braidWord hR (isExcSeq_baseNC  hR) w p
    have hb : (fun b => (baseNC (S := S) b).cls) = simple :=
      funext fun b => baseNC_cls b
    rw [hb] at h
    rw [braidWordS, h]
    exact hw p
  exact ⟨reshiftS (braidWordS w baseNC) r, hE.reshiftS r, reshiftS_s _ r,
    fun p => cls_reshift (hE.1 p) (hEcls p)⟩

/-! ### The main theorem -/

/-- **[ST, Thm 1.4], "if", up to reachability**: vectors satisfying conditions (1)–(3) are the
classes of a noncrossing family (over any field `k`). -/
theorem exists_noncrossing_of_conditions (hR : RealS S d B0)
    (v : Fin n → Vec n) (h1 : ∀ a, IsRealRoot (cartan B0) (v a))
    (h2 : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (symz d B0) (v a) (v b) ≤ 0)
    (h3 : ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
      reflProdS d B0 (v ∘ τ) = coxeter B0) :
    ∃ V : Fin n → SRepS S, IsNoncrossingS V ∧ ∀ a, (V a).cls = v a := by
  obtain ⟨τ, hpos, hprod⟩ := h3
  -- an exceptional sequence in `S ∪ S[-1]` with classes `v ∘ τ` ([IS, Thm 4.1] + reshifting)
  obtain ⟨F, hF, hFs, hFcls⟩ :=
    exists_isExcSeq_of_reflProd  hR (v ∘ τ) (fun a => h1 (τ a)) hprod
  replace hFcls : ∀ p, (F p).cls = v (τ p) := hFcls
  have hsign : ∀ p q, (F p).s = (F q).s → SameSign (v (τ p)) (v (τ q)) := by
    intro p q hpq
    rw [← hFcls p, ← hFcls q]
    rcases hFs p with hp | hp
    · exact Or.inl ⟨SRepS.nonneg_cls_of_s_eq_zero hp, SRepS.nonneg_cls_of_s_eq_zero (hpq ▸ hp)⟩
    · exact Or.inr ⟨SRepS.nonpos_cls_of_s_eq_neg_one hp,
        SRepS.nonpos_cls_of_s_eq_neg_one (hpq ▸ hp)⟩
  have hNC : IsNoncrossingS F := by
    refine hF.isNoncrossing hR hFs (fun p q hlt hpq => ?_) (fun p q hne hpq => ?_)
    · refine hpos p q hlt ⟨?_, ?_⟩
      · rw [← hFcls p]; exact SRepS.nonpos_cls_of_s_eq_neg_one hpq.1
      · rw [← hFcls q]; exact SRepS.nonneg_cls_of_s_eq_zero hpq.2
    · rw [hFcls p, hFcls q]
      exact h2 _ _ (τ.injective.ne hne) (hsign p q hpq)
  -- reindex by `τ⁻¹`
  refine ⟨F ∘ τ.symm, hNC.comp_perm τ.symm, fun a => ?_⟩
  simp only [Function.comp_apply, hFcls, Equiv.apply_symm_apply]

end QuiverMutation.Skew
