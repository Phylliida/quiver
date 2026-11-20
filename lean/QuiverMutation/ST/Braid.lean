import QuiverMutation.ST.Noncrossing
import QuiverMutation.ST.Hurwitz

/-!
# Braid lifting and the "if" direction of [ST, §8] (milestone M9)

[CB92, Lemma 9]; [IS, Thm 4.1 (2)⇒(1)]; [HK, Prop 4.6]; [ST, §8, proof of Thm 1.4, "if"].

* **Braid action on exceptional sequences of shifted objects** (`braidAct`, `braidWord`). It mirrors
  the Hurwitz action `hurwitz` of M8 letter by letter:
  * `(true, i)`: `(…, E_i, E_{i+1}, …) ↦ (…, L_{E_i} E_{i+1}, E_i, …)` (`lmutD`);
  * `(false, i)`: `(…, E_i, E_{i+1}, …) ↦ (…, E_{i+1}, R_{E_{i+1}} E_i, …)` (`rmutD`);
  * the identity if `i + 1 ≥ m`.

  ([HK] call the `R`-direction `σ_i`; only the matching with `hurwitz` matters here.) Exceptional
  sequences are preserved (`IsExcSeq.braidAct`, from M4's `lmut_adj`/`rmut_adj`), and since `lmutD`,
  `rmutD` are shifted so that `[L_A B] = s_{[A]} [B]` and `[R_B A] = s_{[B]} [A]` hold exactly,
  classes follow the Hurwitz action **with no signs** (`cls_braidWord`).
* **Reshifting** (`reshift`): replacing each term by the shift of its module in `{0, -1}` whose
  class is a prescribed `±`-class (`cls_reshift`).
* **[ST, §8]** (`IsExcSeq.isNoncrossing`): a complete exceptional sequence in `S ∪ S[-1]` with the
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
  `exists_isExcSeq_of_reflProd` for `v ∘ τ`, then `IsExcSeq.isNoncrossing`, reindex by `τ⁻¹`.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### The braid action on sequences of shifted objects -/

section BraidAct

/-- One braid move on a sequence of shifted objects (BLUEPRINT §5 M9; same shape as `hurwitz`):
`(true, i)` puts `L_{E_i} E_{i+1}` at `i` and `E_i` at `i + 1`; `(false, i)` puts `E_{i+1}` at `i`
and `R_{E_{i+1}} E_i` at `i + 1`; identity if `i + 1 ≥ m`. -/
noncomputable def braidAct {m : ℕ} (g : Bool × ℕ) (E : Fin m → SRep k B0) : Fin m → SRep k B0 :=
  fun a =>
    if h : g.2 + 1 < m then
      if a.val = g.2 then
        (if g.1 then lmutD (E ⟨g.2, by omega⟩) (E ⟨g.2 + 1, h⟩) else E ⟨g.2 + 1, h⟩)
      else if a.val = g.2 + 1 then
        (if g.1 then E ⟨g.2, by omega⟩ else rmutD (E ⟨g.2, by omega⟩) (E ⟨g.2 + 1, h⟩))
      else E a
    else E a

/-- A braid word acts letter by letter, first letter first (as `hurwitzWord`). -/
noncomputable def braidWord {m : ℕ} (w : List (Bool × ℕ)) (E : Fin m → SRep k B0) :
    Fin m → SRep k B0 :=
  w.foldl (fun E g => braidAct g E) E

@[simp] lemma braidWord_nil {m : ℕ} (E : Fin m → SRep k B0) : braidWord [] E = E := rfl

@[simp] lemma braidWord_cons {m : ℕ} (g : Bool × ℕ) (w : List (Bool × ℕ)) (E : Fin m → SRep k B0) :
    braidWord (g :: w) E = braidWord w (braidAct g E) := rfl

lemma braidWord_append {m : ℕ} (w w' : List (Bool × ℕ)) (E : Fin m → SRep k B0) :
    braidWord (w ++ w') E = braidWord w' (braidWord w E) := by
  simp [braidWord, List.foldl_append]

lemma braidAct_of_not_lt {m : ℕ} {g : Bool × ℕ} (h : ¬ g.2 + 1 < m) (E : Fin m → SRep k B0) :
    braidAct g E = E := by
  funext a
  simp [braidAct, h]

/-- `braidAct (true, i)` in the form of `IsExcSeq.lmut_adj`. -/
lemma braidAct_true {m i : ℕ} (h : i + 1 < m) (E : Fin m → SRep k B0) :
    braidAct (true, i) E = fun c =>
      if c = ⟨i, by omega⟩ then lmutD (E ⟨i, by omega⟩) (E ⟨i + 1, h⟩)
      else if c = ⟨i + 1, h⟩ then E ⟨i, by omega⟩ else E c := by
  funext c
  simp only [braidAct, dif_pos h, if_true, Fin.ext_iff]

/-- `braidAct (false, i)` in the form of `IsExcSeq.rmut_adj`. -/
lemma braidAct_false {m i : ℕ} (h : i + 1 < m) (E : Fin m → SRep k B0) :
    braidAct (false, i) E = fun c =>
      if c = ⟨i, by omega⟩ then E ⟨i + 1, h⟩
      else if c = ⟨i + 1, h⟩ then rmutD (E ⟨i, by omega⟩) (E ⟨i + 1, h⟩) else E c := by
  funext c
  simp only [braidAct, dif_pos h, Bool.false_eq_true, if_false, Fin.ext_iff]

/-- **Braid moves preserve exceptional sequences** ([CB92, L 9]; M4's `lmut_adj`/`rmut_adj`). -/
theorem IsExcSeq.braidAct {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E) (g : Bool × ℕ) :
    IsExcSeq (ST.braidAct g E) := by
  obtain ⟨b, i⟩ := g
  by_cases h : i + 1 < m
  · cases b
    · rw [braidAct_false h]
      exact hE.rmut_adj (i := ⟨i, by omega⟩) (j := ⟨i + 1, h⟩) rfl
    · rw [braidAct_true h]
      exact hE.lmut_adj (i := ⟨i, by omega⟩) (j := ⟨i + 1, h⟩) rfl
  · rw [braidAct_of_not_lt h]
    exact hE

theorem IsExcSeq.braidWord {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E)
    (w : List (Bool × ℕ)) : IsExcSeq (ST.braidWord w E) := by
  induction w generalizing E with
  | nil => exact hE
  | cons g w ih => exact ih (hE.braidAct g)

/-- One braid move acts on classes by the corresponding Hurwitz move ([ST, L 4.3]). -/
theorem cls_braidAct (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ}
    {E : Fin m → SRep k B0} (hE : IsExcSeq E) (g : Bool × ℕ) (a : Fin m) :
    (ST.braidAct g E a).cls = hurwitz (cartan B0) g (fun b => (E b).cls) a := by
  obtain ⟨b, i⟩ := g
  by_cases h : i + 1 < m
  · have hp : IsExc (E ⟨i, by omega⟩).X ∧ IsExc (E ⟨i + 1, h⟩).X ∧
        ∀ r, (E ⟨i + 1, h⟩).ext (E ⟨i, by omega⟩) r = 0 :=
      ⟨hE.1 _, hE.1 _, hE.ext_eq_zero (Fin.lt_def.2 (by simp))⟩
    simp only [ST.braidAct, hurwitz, dif_pos h]
    split_ifs
    · exact lmutD_cls hskew hup hp
    · rfl
    · rfl
    · exact rmutD_cls hskew hup hp
    · rfl
  · simp [ST.braidAct, hurwitz, h]

/-- **`cls_braidWord`**: classes of a braided exceptional sequence follow the Hurwitz action
exactly (no signs, thanks to the shifted mutations of M4). -/
theorem cls_braidWord (hskew : IsSkew B0) (hup : UpperLabelled B0) {m : ℕ}
    {E : Fin m → SRep k B0} (hE : IsExcSeq E) (w : List (Bool × ℕ)) (a : Fin m) :
    ((w.foldl (fun E g => ST.braidAct g E) E) a).cls =
      hurwitzWord (cartan B0) w (fun b => (E b).cls) a := by
  induction w generalizing E with
  | nil => rfl
  | cons g w ih =>
    rw [List.foldl_cons, ih (hE.braidAct g), hurwitzWord_cons]
    congr 1
    funext b
    exact cls_braidAct hskew hup hE g b

end BraidAct

/-! ### Reshifting to prescribed classes -/

section Reshift

/-- Replace each term by the shift of its module in `{0, -1}` given by the sign of `u`. -/
def reshift {m : ℕ} (E : Fin m → SRep k B0) (u : Fin m → Vec n) : Fin m → SRep k B0 :=
  fun p => ⟨(E p).X, if Nonneg (u p) then 0 else -1⟩

@[simp] lemma reshift_X {m : ℕ} (E : Fin m → SRep k B0) (u : Fin m → Vec n) (p : Fin m) :
    (reshift E u p).X = (E p).X := rfl

lemma reshift_s {m : ℕ} (E : Fin m → SRep k B0) (u : Fin m → Vec n) (p : Fin m) :
    (reshift E u p).s = 0 ∨ (reshift E u p).s = -1 := by
  unfold reshift
  split_ifs <;> simp

lemma IsExcSeq.reshift {m : ℕ} {E : Fin m → SRep k B0} (hE : IsExcSeq E) (u : Fin m → Vec n) :
    IsExcSeq (ST.reshift E u) :=
  hE.of_X_eq fun _ => rfl

/-- If `[E_p] = ±u_p` and `E_p` is exceptional, the reshifted term has class exactly `u_p`
(dimension vectors are nonnegative and nonzero). -/
lemma cls_reshift {m : ℕ} {E : Fin m → SRep k B0} {u : Fin m → Vec n} {p : Fin m}
    (hE : IsExc (E p).X) (hu : (E p).cls = u p ∨ (E p).cls = -u p) :
    (reshift E u p).cls = u p := by
  have hd : (E p).X.dimv = u p ∨ (E p).X.dimv = -u p := by
    rw [SRep.dimv_eq_smul_cls]
    rcases neg_one_pow_eq_or ℤ (E p).s.natAbs with h | h <;> rw [h] <;>
      rcases hu with hu | hu <;> rw [hu] <;> simp
  have hnz := hE.dimv_ne_zero
  have hnn := (E p).X.dimv_nonneg
  by_cases hn : Nonneg (u p)
  · rw [SRep.cls_of_s_eq_zero (by simp [reshift, hn]), reshift_X]
    rcases hd with hd | hd
    · exact hd
    · refine absurd ?_ hnz
      refine eq_zero_of_nonneg_of_nonpos hnn fun i => ?_
      rw [hd, Pi.neg_apply]
      exact neg_nonpos.2 (hn i)
  · rw [SRep.cls_of_s_eq_neg_one (by simp [reshift, hn]), reshift_X]
    rcases hd with hd | hd
    · exact absurd (hd ▸ hnn) hn
    · rw [hd, neg_neg]

end Reshift

/-! ### [ST, §8]: exceptional sequences satisfying condition (2) are noncrossing -/

section Noncrossing

/-- **[ST, §8], "if", noncrossing check.** A complete exceptional sequence with terms in
`S ∪ S[-1]`, positive terms first, whose classes satisfy condition (2) of [ST, Thm 1.4], is
noncrossing. -/
theorem IsExcSeq.isNoncrossing (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {F : Fin n → SRep k B0} (hF : IsExcSeq F) (hs : ∀ p, (F p).s = 0 ∨ (F p).s = -1)
    (hpos : ∀ p q, p < q → ¬ ((F p).s = -1 ∧ (F q).s = 0))
    (h2 : ∀ p q, p ≠ q → (F p).s = (F q).s → bil (cartan B0) (F p).cls (F q).cls ≤ 0) :
    IsNoncrossing F := by
  refine isNoncrossing_of hs ⟨1, by simpa using hF⟩ (fun p q hpq hsq => ?_) (fun p q hp hq => ?_)
  · rcases lt_or_gt_of_ne hpq with hlt | hlt
    · -- `p` before `q`: (2) gives `hom - ext ≤ 0`, and [ST, L 4.1] kills `hom`
      have hqp := hF.2 p q hlt
      have hb := h2 p q hpq hsq
      rw [bil_cartan_cls hskew hup, hsq, neg_one_pow_natAbs_mul_self, hqp.1, hqp.2, one_mul]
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
theorem exists_isExcSeq_of_reflProd (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (r : Fin n → Vec n) (hr : ∀ a, IsRealRoot (cartan B0) (r a))
    (hprod : reflProd (cartan B0) r = coxeter B0) :
    ∃ E : Fin n → SRep k B0, IsExcSeq E ∧ (∀ a, (E a).s = 0 ∨ (E a).s = -1) ∧
      ∀ a, (E a).cls = r a := by
  obtain ⟨w, hw⟩ := hurwitz_transitive hskew hup r hr hprod
  have hE : IsExcSeq (braidWord w (baseNC (k := k) (B0 := B0))) :=
    (isExcSeq_baseNC hskew hup).braidWord w
  have hEcls : ∀ p, (braidWord w (baseNC (k := k) (B0 := B0)) p).cls = r p ∨
      (braidWord w (baseNC (k := k) (B0 := B0)) p).cls = -r p := by
    intro p
    have h := cls_braidWord hskew hup (isExcSeq_baseNC (k := k) hskew hup) w p
    have hb : (fun b => (baseNC (k := k) (B0 := B0) b).cls) = simple :=
      funext fun b => baseNC_cls b
    rw [hb] at h
    rw [braidWord, h]
    exact hw p
  exact ⟨reshift (braidWord w baseNC) r, hE.reshift r, reshift_s _ r,
    fun p => cls_reshift (hE.1 p) (hEcls p)⟩

/-! ### The main theorem -/

/-- **[ST, Thm 1.4], "if", up to reachability**: vectors satisfying conditions (1)–(3) are the
classes of a noncrossing family (over any field `k`). -/
theorem exists_noncrossing_of_conditions (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (v : Fin n → Vec n) (h1 : ∀ a, IsRealRoot (cartan B0) (v a))
    (h2 : ∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0)
    (h3 : ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
      reflProd (cartan B0) (v ∘ τ) = coxeter B0) :
    ∃ V : Fin n → SRep k B0, IsNoncrossing V ∧ ∀ a, (V a).cls = v a := by
  obtain ⟨τ, hpos, hprod⟩ := h3
  -- an exceptional sequence in `S ∪ S[-1]` with classes `v ∘ τ` ([IS, Thm 4.1] + reshifting)
  obtain ⟨F, hF, hFs, hFcls⟩ :=
    exists_isExcSeq_of_reflProd (k := k) hskew hup (v ∘ τ) (fun a => h1 (τ a)) hprod
  replace hFcls : ∀ p, (F p).cls = v (τ p) := hFcls
  have hsign : ∀ p q, (F p).s = (F q).s → SameSign (v (τ p)) (v (τ q)) := by
    intro p q hpq
    rw [← hFcls p, ← hFcls q]
    rcases hFs p with hp | hp
    · exact Or.inl ⟨SRep.nonneg_cls_of_s_eq_zero hp, SRep.nonneg_cls_of_s_eq_zero (hpq ▸ hp)⟩
    · exact Or.inr ⟨SRep.nonpos_cls_of_s_eq_neg_one hp,
        SRep.nonpos_cls_of_s_eq_neg_one (hpq ▸ hp)⟩
  have hNC : IsNoncrossing F := by
    refine hF.isNoncrossing hskew hup hFs (fun p q hlt hpq => ?_) (fun p q hne hpq => ?_)
    · refine hpos p q hlt ⟨?_, ?_⟩
      · rw [← hFcls p]; exact SRep.nonpos_cls_of_s_eq_neg_one hpq.1
      · rw [← hFcls q]; exact SRep.nonneg_cls_of_s_eq_zero hpq.2
    · rw [hFcls p, hFcls q]
      exact h2 _ _ (τ.injective.ne hne) (hsign p q hpq)
  -- reindex by `τ⁻¹`
  refine ⟨F ∘ τ.symm, hNC.comp_perm τ.symm, fun a => ?_⟩
  simp only [Function.comp_apply, hFcls, Equiv.apply_symm_apply]

end QuiverMutation.ST
