import QuiverMutation.Collatz.AffineTwoGen
import QuiverMutation.Tang.MetricSC2
import QuiverMutation.Tang.CompileN

/-!
# From mutation words to derivations (the area transfer)

`docs/collatz/BAND-BLUEPRINT.md`, §5 (B4). Generic in the presentation `rels` on `k + 1` generators: if some group
`P` satisfies the relators with generator images of infinite order, then a mutation word of length `d` between
the self-cancelling stage-2 endpoints of `u` yields a **derivation** of `u` (a product of conjugates of relators) of
length `≤ d / 4`.

The letters of Tang's free group act on `X = (Bool × P → F(k+1))` by *wreath maps* `z ↦ (q ↦ y q · z (σ q))`
(`wr`), with `σ` acting on the sheet `Bool` by a permutation (`IsW`):
* `x` swaps the sheets;
* the letters of generator `j` act on sheet `true` only, by `J_j` and `J_j A_j`, where
  `A_j z (true, ω) = a_j · z (true, ā_j⁻¹ ω)` and
  `J_j z (true, ā^m r) = a_j^{2m} · z (true, ā^{−m} r)` (twisted coset reversal; `J² = (J A)² = 1` needs
  `ā_j` of infinite order).

`Cheap β Φ` (`Φ` is pointwise left multiplication by elements of area `≤ β (sheet)`) is closed under products and
under conjugation by wreath maps (`IsW.cp`, which permutes the sheet budgets). Each normal square is cheap with
total budget `2`, so `ψ [x, subst u]` is cheap with total budget `≤ 2 ℓ` (`disc_cheap`); on the constant function
`1` it reads `u` on sheet `false` and `u⁻¹` on sheet `true`, so `u` has area `≤ ℓ`.

* `AreaLE rels g m`: `g` is `dval D` for a derivation `D` over `rels` with `D.length ≤ m`;
* **`area_of_mutateSeq`**.
-/

namespace Collatz

open Tang WordProblem QuiverMutation

variable {k : ℕ}

/-! ### Derivations -/

/-- Derivations over `k + 1` generators. -/
abbrev DerivK (k : ℕ) := List (Word (k + 1) × Word (k + 1) × Bool)

theorem dvalK_append (D D' : DerivK k) : dval (D ++ D') = dval D * dval D' := by
  simp [dval, List.map_append, List.prod_append]

theorem dvalK_inv : ∀ D : DerivK k, dval ((D.map fun t => (t.1, t.2.1, !t.2.2)).reverse) = (dval D)⁻¹
  | [] => by simp [dval]
  | t :: D => by
    rw [List.map_cons, List.reverse_cons, dvalK_append, dvalK_inv D]
    simp only [dval, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    cases t.2.2 <;> simp [mul_assoc]

theorem dvalK_conj (d : Word (k + 1)) : ∀ D : DerivK k,
    dval (D.map fun t => (d ++ t.1, t.2)) = FreeGroup.mk d * dval D * (FreeGroup.mk d)⁻¹
  | [] => by simp only [dval, List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
  | t :: D => by
    have ih := dvalK_conj d D
    simp only [dval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, ← FreeGroup.mul_mk]
    group

/-- `g` is a product of at most `m` conjugates of relators of `rels`. -/
def AreaLE (rels : List (Word (k + 1))) (g : FreeGroup (Fin (k + 1))) (m : ℕ) : Prop :=
  ∃ D : DerivK k, (∀ q ∈ D, q.2.1 ∈ rels) ∧ dval D = g ∧ D.length ≤ m

variable {rels : List (Word (k + 1))}

theorem AreaLE.one (m : ℕ) : AreaLE rels 1 m := ⟨[], by simp, by simp [dval], by simp⟩

theorem AreaLE.mono {g : FreeGroup (Fin (k + 1))} {m m' : ℕ} (h : AreaLE rels g m) (hm : m ≤ m') :
    AreaLE rels g m' := by
  obtain ⟨D, hD, hv, hl⟩ := h
  exact ⟨D, hD, hv, hl.trans hm⟩

theorem AreaLE.mul {g g' : FreeGroup (Fin (k + 1))} {m m' : ℕ} (h : AreaLE rels g m)
    (h' : AreaLE rels g' m') : AreaLE rels (g * g') (m + m') := by
  obtain ⟨D, hD, rfl, hl⟩ := h
  obtain ⟨D', hD', rfl, hl'⟩ := h'
  refine ⟨D ++ D', fun q hq => (List.mem_append.1 hq).elim (hD q) (hD' q), dvalK_append D D', ?_⟩
  simp only [List.length_append]; omega

theorem AreaLE.inv {g : FreeGroup (Fin (k + 1))} {m : ℕ} (h : AreaLE rels g m) : AreaLE rels g⁻¹ m := by
  obtain ⟨D, hD, rfl, hl⟩ := h
  refine ⟨(D.map fun t => (t.1, t.2.1, !t.2.2)).reverse, ?_, dvalK_inv D, by simpa using hl⟩
  intro q hq
  simp only [List.mem_reverse, List.mem_map] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact hD t ht

theorem AreaLE.conj {g : FreeGroup (Fin (k + 1))} {m : ℕ} (h : AreaLE rels g m) (x : FreeGroup (Fin (k + 1))) :
    AreaLE rels (x * g * x⁻¹) m := by
  obtain ⟨D, hD, rfl, hl⟩ := h
  refine ⟨D.map fun t => (x.toWord ++ t.1, t.2), ?_, ?_, by simpa using hl⟩
  · intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨t, ht, rfl⟩ := hq
    exact hD t ht
  · rw [dvalK_conj, FreeGroup.mk_toWord]

theorem AreaLE.rel {r : Word (k + 1)} (hr : r ∈ rels) : AreaLE rels (FreeGroup.mk r) 1 :=
  ⟨[([], r, true)], by simpa using hr, by simp [dval], by simp⟩

/-! ### Wreath maps and cheap maps -/

section Wreath

variable {P : Type*} [Group P]

/-- The wreath map `z ↦ (q ↦ y q · z (σ q))`. -/
def wr (y : Bool × P → FreeGroup (Fin (k + 1))) (σ : Equiv.Perm (Bool × P)) :
    Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))) where
  toFun z q := y q * z (σ q)
  invFun z q := (y (σ.symm q))⁻¹ * z (σ.symm q)
  left_inv z := by funext q; simp
  right_inv z := by funext q; simp

theorem wr_apply (y : Bool × P → FreeGroup (Fin (k + 1))) (σ : Equiv.Perm (Bool × P))
    (z : Bool × P → FreeGroup (Fin (k + 1))) (q : Bool × P) : wr y σ z q = y q * z (σ q) := rfl

theorem wr_inv_apply (y : Bool × P → FreeGroup (Fin (k + 1))) (σ : Equiv.Perm (Bool × P))
    (z : Bool × P → FreeGroup (Fin (k + 1))) (q : Bool × P) :
    (wr y σ)⁻¹ z q = (y (σ.symm q))⁻¹ * z (σ.symm q) := rfl

/-- `Ψ` is a wreath map acting on the sheet by `τ`. -/
def IsW (Ψ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) (τ : Equiv.Perm Bool) : Prop :=
  ∃ (y : Bool × P → FreeGroup (Fin (k + 1))) (σ : Equiv.Perm (Bool × P)),
    (∀ q, (σ q).1 = τ q.1) ∧ ∀ z q, Ψ z q = y q * z (σ q)

/-- `Φ` is pointwise left multiplication by elements of area at most `β (sheet)`. -/
def Cheap (rels : List (Word (k + 1))) (β : Bool → ℕ)
    (Φ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) : Prop :=
  ∃ v : Bool × P → FreeGroup (Fin (k + 1)), (∀ q, AreaLE rels (v q) (β q.1)) ∧ ∀ z q, Φ z q = v q * z q

theorem isW_wr (y : Bool × P → FreeGroup (Fin (k + 1))) (σ : Equiv.Perm (Bool × P)) (τ : Equiv.Perm Bool)
    (hσ : ∀ q, (σ q).1 = τ q.1) : IsW (wr y σ) τ := ⟨y, σ, hσ, fun _ _ => rfl⟩

theorem IsW.one : IsW (1 : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) 1 :=
  ⟨fun _ => 1, 1, fun _ => rfl, fun _ _ => by simp⟩

theorem IsW.mul {Ψ Ψ' : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))} {τ τ' : Equiv.Perm Bool}
    (h : IsW Ψ τ) (h' : IsW Ψ' τ') : IsW (Ψ * Ψ') (τ' * τ) := by
  obtain ⟨y, σ, hσ, hΨ⟩ := h
  obtain ⟨y', σ', hσ', hΨ'⟩ := h'
  refine ⟨fun q => y q * y' (σ q), σ.trans σ', fun q => ?_, fun z q => ?_⟩
  · simp only [Equiv.trans_apply, Equiv.Perm.mul_apply, hσ', hσ]
  · simp only [Equiv.Perm.mul_apply, hΨ, hΨ', Equiv.trans_apply, mul_assoc]

theorem IsW.inv_apply {Ψ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))}
    {y : Bool × P → FreeGroup (Fin (k + 1))} {σ : Equiv.Perm (Bool × P)}
    (hΨ : ∀ z q, Ψ z q = y q * z (σ q)) (z : Bool × P → FreeGroup (Fin (k + 1))) (q : Bool × P) :
    Ψ⁻¹ z q = (y (σ.symm q))⁻¹ * z (σ.symm q) := by
  have hw : Ψ⁻¹ z = fun q => (y (σ.symm q))⁻¹ * z (σ.symm q) := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    funext q
    rw [hΨ]
    simp
  rw [hw]

theorem IsW.inv {Ψ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))} {τ : Equiv.Perm Bool}
    (h : IsW Ψ τ) : IsW Ψ⁻¹ τ⁻¹ := by
  obtain ⟨y, σ, hσ, hΨ⟩ := h
  refine ⟨fun q => (y (σ.symm q))⁻¹, σ.symm, fun q => ?_, fun z q => IsW.inv_apply hΨ z q⟩
  have := hσ (σ.symm q)
  rw [Equiv.apply_symm_apply] at this
  rw [Equiv.Perm.inv_def, Equiv.eq_symm_apply]
  exact this.symm

theorem Cheap.one : Cheap rels 0 (1 : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) :=
  ⟨fun _ => 1, fun _ => AreaLE.one 0, fun _ _ => by simp⟩

theorem Cheap.mul {β β' : Bool → ℕ} {Φ Φ' : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))}
    (h : Cheap rels β Φ) (h' : Cheap rels β' Φ') : Cheap rels (β + β') (Φ * Φ') := by
  obtain ⟨v, hv, hΦ⟩ := h
  obtain ⟨v', hv', hΦ'⟩ := h'
  exact ⟨fun q => v q * v' q, fun q => (hv q).mul (hv' q), fun z q => by
    simp only [Equiv.Perm.mul_apply, hΦ, hΦ', mul_assoc]⟩

theorem Cheap.inv {β : Bool → ℕ} {Φ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))}
    (h : Cheap rels β Φ) : Cheap rels β Φ⁻¹ := by
  obtain ⟨v, hv, hΦ⟩ := h
  refine ⟨fun q => (v q)⁻¹, fun q => (hv q).inv, fun z q => ?_⟩
  have := IsW.inv_apply (σ := 1) (fun z q => (hΦ z q).trans (by rfl)) z q
  simpa using this

/-- **Conjugation by a wreath map permutes the sheet budgets.** -/
theorem IsW.cp {Ψ Φ : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))} {τ : Equiv.Perm Bool}
    {β : Bool → ℕ} (h : IsW Ψ τ) (hc : Cheap rels β Φ) : Cheap rels (β ∘ τ) (Ψ * Φ * Ψ⁻¹) := by
  obtain ⟨y, σ, hσ, hΨ⟩ := h
  obtain ⟨v, hv, hΦ⟩ := hc
  refine ⟨fun q => y q * v (σ q) * (y q)⁻¹, fun q => ?_, fun z q => ?_⟩
  · have := (hv (σ q)).conj (y q)
    rwa [hσ] at this
  · simp only [Equiv.Perm.mul_apply, hΨ, hΦ, IsW.inv_apply hΨ, Equiv.symm_apply_apply]
    group

theorem sum_comp_perm (β : Bool → ℕ) (τ : Equiv.Perm Bool) :
    (β ∘ τ) false + (β ∘ τ) true = β false + β true := by
  have hne : τ false ≠ τ true := fun h => Bool.false_ne_true (τ.injective h)
  simp only [Function.comp_apply]
  revert hne
  cases τ false <;> cases τ true <;> simp <;> omega

end Wreath

/-! ### The discrepancy recursion -/

section Disc

variable {P : Type*} [Group P]

/-- **Each reflection costs at most two relator conjugates.** -/
theorem disc_cheap (TL : List (GWord k))
    (ψ : FreeGroup (Gen k) →* Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))))
    (hW : ∀ g, ∃ τ, IsW (ψ g) τ)
    (hC : ∀ i, ∃ β : Bool → ℕ, β false + β true ≤ 2 ∧
      Cheap rels β (ψ (LetterRep.gw TL i) * ψ (LetterRep.gw TL i))) :
    ∀ l : List (Fin ([] :: TL).length), ∃ β : Bool → ℕ, β false + β true ≤ 2 * l.length ∧
      Cheap rels β (ψ (LetterRep.pairsOf TL l).1 * (ψ (LetterRep.pairsOf TL l).2)⁻¹)
  | [] => ⟨0, by simp, by simpa [LetterRep.pairsOf] using (Cheap.one (rels := rels) (P := P))⟩
  | i :: l => by
    obtain ⟨β, hβ, hc⟩ := disc_cheap TL ψ hW hC l
    obtain ⟨τ, hτ⟩ := hW (LetterRep.gw TL i)
    obtain ⟨β', hβ', hc'⟩ := hC i
    set A := (LetterRep.pairsOf TL l).1
    set B := (LetterRep.pairsOf TL l).2
    have hp : LetterRep.pairsOf TL (i :: l) = (LetterRep.gw TL i * B, (LetterRep.gw TL i)⁻¹ * A) := rfl
    rw [hp]
    have e : ψ (LetterRep.gw TL i * B) * (ψ ((LetterRep.gw TL i)⁻¹ * A))⁻¹ =
        (ψ (LetterRep.gw TL i) * (ψ A * (ψ B)⁻¹)⁻¹ * (ψ (LetterRep.gw TL i))⁻¹) *
          (ψ (LetterRep.gw TL i) * ψ (LetterRep.gw TL i)) := by
      simp only [map_mul, map_inv]
      group
    refine ⟨β ∘ τ + β', ?_, ?_⟩
    · have := sum_comp_perm β τ
      simp only [Pi.add_apply, List.length_cons] at this ⊢
      omega
    · rw [e]
      exact (hτ.cp hc.inv).mul hc'

end Disc

/-! ### The letters -/

section Letters

variable {P : Type*} [Group P] (g : Fin (k + 1) → P)

/-- The sheet swap. -/
def σX : Equiv.Perm (Bool × P) where
  toFun q := (!q.1, q.2)
  invFun q := (!q.1, q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- `Bool.not` as a permutation. -/
def notPerm : Equiv.Perm Bool := ⟨not, not, Bool.not_not, Bool.not_not⟩

/-- The twisted coset reversal on sheet `true`. -/
noncomputable def σJ (j : Fin (k + 1)) : Equiv.Perm (Bool × P) where
  toFun q := (q.1, if q.1 then orefl2 (g j) q.2 else q.2)
  invFun q := (q.1, if q.1 then orefl2 (g j) q.2 else q.2)
  left_inv q := by obtain ⟨b, ω⟩ := q; cases b <;> simp [orefl2_orefl2]
  right_inv q := by obtain ⟨b, ω⟩ := q; cases b <;> simp [orefl2_orefl2]

/-- `ω ↦ ā_j⁻¹ ω` on sheet `true`. -/
def σA (j : Fin (k + 1)) : Equiv.Perm (Bool × P) where
  toFun q := (q.1, if q.1 then (g j)⁻¹ * q.2 else q.2)
  invFun q := (q.1, if q.1 then g j * q.2 else q.2)
  left_inv q := by obtain ⟨b, ω⟩ := q; cases b <;> simp
  right_inv q := by obtain ⟨b, ω⟩ := q; cases b <;> simp

/-- `J_j`. -/
noncomputable def JJ (j : Fin (k + 1)) : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))) :=
  wr (fun q => if q.1 then FreeGroup.of j ^ (2 * oexp2 (g j) q.2) else 1) (σJ g j)

/-- `A_j`. -/
def AA (j : Fin (k + 1)) : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))) :=
  wr (fun q => if q.1 then FreeGroup.of j else 1) (σA g j)

/-- `x`. -/
def XX : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))) := wr (fun _ => 1) σX

theorem XX_apply (z : Bool × P → FreeGroup (Fin (k + 1))) (b : Bool) (ω : P) :
    (XX : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) z (b, ω) = z (!b, ω) := by
  simp [XX, wr_apply, σX]

/-- The letters. -/
noncomputable def letterW : Gen k → Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))
  | .x => XX
  | .pad e => if e = 0 then JJ g 0 else JJ g 0 * AA g 0
  | .t i => JJ g i.succ
  | .s i => JJ g i.succ * AA g i.succ

/-- The action of Tang's free group. -/
noncomputable def ψW : FreeGroup (Gen k) →* Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))) :=
  FreeGroup.lift (letterW g)

theorem ψW_of (q : Gen k) : ψW g (FreeGroup.of q) = letterW g q := FreeGroup.lift_apply_of

variable {g}

theorem oexp2_eq_of {a : P} (hinf : ∀ n m : ℤ, a ^ n = a ^ m → n = m) {x r : P} {n : ℤ}
    (hr : orep2 a x = r) (hx : x = a ^ n * r) : oexp2 a x = n := by
  have h := oexp2_spec a x
  rw [hr] at h
  exact hinf _ _ (mul_right_cancel (h.symm.trans hx))

theorem oexp2_orefl2 {a : P} (hinf : ∀ n m : ℤ, a ^ n = a ^ m → n = m) (ω : P) :
    oexp2 a (orefl2 a ω) = -oexp2 a ω := by
  refine oexp2_eq_of hinf ((orep2_mul_zpow a _ _).trans (orep2_orep2 a ω)) rfl

theorem oexp2_inv_orefl2 {a : P} (hinf : ∀ n m : ℤ, a ^ n = a ^ m → n = m) (ω : P) :
    oexp2 a (a⁻¹ * orefl2 a ω) = -oexp2 a ω - 1 := by
  have hx : a⁻¹ * orefl2 a ω = a ^ (-oexp2 a ω - 1) * orep2 a ω := by
    show a⁻¹ * (a ^ (-oexp2 a ω) * orep2 a ω) = _
    rw [← mul_assoc, ← zpow_neg_one, ← zpow_add]
    congr 2; ring
  refine oexp2_eq_of hinf ?_ hx
  rw [hx, orep2_mul_zpow, orep2_orep2]

variable (hinf : ∀ j (n m : ℤ), g j ^ n = g j ^ m → n = m)
include hinf

theorem JJ_sq (j : Fin (k + 1)) : JJ g j * JJ g j = 1 := by
  ext z ⟨b, ω⟩
  cases b
  · simp [JJ, wr_apply, σJ]
  · simp only [JJ, Equiv.Perm.mul_apply, wr_apply, σJ, Equiv.coe_fn_mk, if_true, Equiv.Perm.one_apply,
      orefl2_orefl2, oexp2_orefl2 (hinf j)]
    rw [← mul_assoc, ← zpow_add]
    simp

theorem JA_sq (j : Fin (k + 1)) : (JJ g j * AA g j) * (JJ g j * AA g j) = 1 := by
  ext z ⟨b, ω⟩
  cases b
  · simp [JJ, AA, wr_apply, σJ, σA]
  · have h1 : orefl2 (g j) ((g j)⁻¹ * orefl2 (g j) ω) = g j * ω := by
      rw [orefl2_inv_mul, orefl2_orefl2]
    simp only [JJ, AA, Equiv.Perm.mul_apply, wr_apply, σJ, σA, Equiv.coe_fn_mk, if_true,
      Equiv.Perm.one_apply, oexp2_inv_orefl2 (hinf j), h1, inv_mul_cancel_left]
    have : FreeGroup.of j ^ (2 * oexp2 (g j) ω) *
        (FreeGroup.of j * (FreeGroup.of j ^ (2 * (-oexp2 (g j) ω - 1)) * (FreeGroup.of j * z (true, ω)))) =
        z (true, ω) := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
      have e : FreeGroup.of j ^ (2 * oexp2 (g j) ω) * FreeGroup.of j *
          FreeGroup.of j ^ (2 * (-oexp2 (g j) ω - 1)) * FreeGroup.of j = 1 := by group
      rw [e, one_mul]
    exact this

theorem XX_sq : (XX : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1)))) * XX = 1 := by
  ext z ⟨b, ω⟩
  simp [XX, wr_apply, σX]

theorem letterW_sq (q : Gen k) : ψW g (FreeGroup.of q) * ψW g (FreeGroup.of q) = 1 := by
  rw [ψW_of]
  cases q with
  | x => exact XX_sq hinf
  | t i => exact JJ_sq hinf _
  | s i => exact JA_sq hinf _
  | pad e =>
    simp only [letterW]
    split_ifs
    · exact JJ_sq hinf _
    · exact JA_sq hinf _

omit hinf in
theorem isW_JJ (j : Fin (k + 1)) : IsW (JJ g j) 1 :=
  isW_wr _ _ _ fun q => by simp [σJ]

omit hinf in
theorem isW_AA (j : Fin (k + 1)) : IsW (AA g j) 1 :=
  isW_wr _ _ _ fun q => by simp [σA]

omit hinf in
theorem isW_letter (q : Gen k) : ∃ τ, IsW (ψW g (FreeGroup.of q)) τ := by
  rw [ψW_of]
  cases q with
  | x => exact ⟨notPerm, isW_wr _ _ _ fun q => rfl⟩
  | t i => exact ⟨1, isW_JJ _⟩
  | s i => exact ⟨1 * 1, (isW_JJ _).mul (isW_AA _)⟩
  | pad e =>
    simp only [letterW]
    split_ifs
    · exact ⟨1, isW_JJ _⟩
    · exact ⟨1 * 1, (isW_JJ _).mul (isW_AA _)⟩

omit hinf in
theorem isW_ψW (x : FreeGroup (Gen k)) : ∃ τ, IsW (ψW g x) τ := by
  induction x using FreeGroup.induction_on with
  | C1 => exact ⟨1, by rw [map_one]; exact IsW.one⟩
  | of q => exact isW_letter q
  | inv_of q h => obtain ⟨τ, h⟩ := h; exact ⟨τ⁻¹, by rw [map_inv]; exact h.inv⟩
  | mul x y hx hy =>
    obtain ⟨τ, hx⟩ := hx
    obtain ⟨τ', hy⟩ := hy
    exact ⟨τ' * τ, by rw [map_mul]; exact hx.mul hy⟩

theorem ψW_substLetterP (j : Fin (k + 1)) : ψW g (FreeGroup.mk (substLetterP j)) = AA g j := by
  cases j using Fin.cases with
  | zero =>
    show ψW g (FreeGroup.of (Gen.pad 0) * FreeGroup.of (Gen.pad 1)) = AA g 0
    rw [map_mul, ψW_of, ψW_of]
    simp only [letterW, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
    rw [← mul_assoc, JJ_sq hinf, one_mul]
  | succ i =>
    show ψW g (FreeGroup.of (Gen.t i) * FreeGroup.of (Gen.s i)) = AA g i.succ
    rw [map_mul, ψW_of, ψW_of]
    simp only [letterW]
    rw [← mul_assoc, JJ_sq hinf, one_mul]

theorem ψW_substWP (u : Word (k + 1)) : ψW g (FreeGroup.mk (substWP u)) = evalW (AA g) u := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    have e : substWP (p :: u) =
        (if p.2 then substLetterP p.1 else invW (substLetterP p.1)) ++ substWP u := by
      simp [substWP]
    rw [e, ← FreeGroup.mul_mk, map_mul, ih, evalW_cons]
    obtain ⟨i, b⟩ := p
    cases b
    · simp only [Bool.false_eq_true, if_false, mk_invW, map_inv, ψW_substLetterP hinf, cond_false]
    · simp only [if_true, ψW_substLetterP hinf, cond_true]

omit hinf in
theorem evalW_AA_apply (u : Word (k + 1)) (z : Bool × P → FreeGroup (Fin (k + 1))) (ω : P) :
    evalW (AA g) u z (true, ω) = FreeGroup.mk u * z (true, (evalW g u)⁻¹ * ω) ∧
      evalW (AA g) u z (false, ω) = z (false, ω) := by
  induction u generalizing z ω with
  | nil => exact ⟨by simp [show FreeGroup.mk ([] : Word (k + 1)) = 1 from rfl], by simp⟩
  | cons p u ih =>
    obtain ⟨j, b⟩ := p
    have hmk : FreeGroup.mk ((j, b) :: u) = FreeGroup.mk [(j, b)] * FreeGroup.mk u := by
      rw [FreeGroup.mul_mk]; rfl
    cases b
    · have h1 : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ := rfl
      simp only [evalW_cons, cond_false, Equiv.Perm.mul_apply, AA, wr_inv_apply, σA, Equiv.coe_fn_symm_mk,
        if_true, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_⟩
      · rw [(ih _ _).1, hmk, h1]
        simp [mul_assoc]
      · rw [(ih _ _).2]; simp
    · have h1 : FreeGroup.mk [(j, true)] = FreeGroup.of j := rfl
      simp only [evalW_cons, cond_true, Equiv.Perm.mul_apply, AA, wr_apply, σA, Equiv.coe_fn_mk,
        if_true, Bool.false_eq_true, if_false]
      refine ⟨?_, ?_⟩
      · rw [(ih _ _).1, hmk, h1]
        simp [mul_assoc]
      · rw [(ih _ _).2]; simp

end Letters

/-! ### Cheap normals -/

/-- The budget `1` on sheet `true`, `0` on sheet `false`. -/
def bTrue (b : Bool) : ℕ := if b then 1 else 0

section Normals

variable {P : Type*} [Group P] {g : Fin (k + 1) → P}
  (hinf : ∀ j (n m : ℤ), g j ^ n = g j ^ m → n = m) (hrel : ∀ r ∈ rels, evalW g r = 1)
include hinf hrel

theorem cheap_subst {r : Word (k + 1)} (hr : r ∈ rels) :
    Cheap rels bTrue (ψW g (FreeGroup.mk (substWP r))) := by
  rw [ψW_substWP hinf]
  refine ⟨fun q => if q.1 then FreeGroup.mk r else 1, fun q => ?_, fun z q => ?_⟩
  · obtain ⟨b, ω⟩ := q
    cases b
    · exact AreaLE.one 0
    · exact AreaLE.rel hr
  · obtain ⟨b, ω⟩ := q
    cases b
    · simp [(evalW_AA_apply r z ω).2]
    · simp [(evalW_AA_apply r z ω).1, hrel r hr]

theorem normal_cheap (n : GWord k) (hn : n ∈ gListP rels) :
    ∃ β : Bool → ℕ, β false + β true ≤ 2 ∧
      Cheap rels β (ψW g (FreeGroup.mk n) * ψW g (FreeGroup.mk n)) := by
  rcases List.mem_cons.1 hn with rfl | hn
  · exact ⟨0, by simp, by simpa using (Cheap.one (rels := rels) (P := P) (k := k))⟩
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap] at hn
  rcases hn with (⟨q, -, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, -, w, ⟨r, hr, rfl⟩, rfl⟩
  · refine ⟨0, by simp, ?_⟩
    rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, letterW_sq hinf]
    exact Cheap.one
  · refine ⟨bTrue + bTrue, by simp [bTrue], ?_⟩
    exact (cheap_subst hinf hrel hr).mul (cheap_subst hinf hrel hr)
  · rw [show FreeGroup.mk ((q, true) :: substWP r) = FreeGroup.of q * FreeGroup.mk (substWP r) by
      show FreeGroup.mk ([(q, true)] ++ substWP r) = _
      rw [← FreeGroup.mul_mk]; rfl, map_mul]
    set Q := ψW g (FreeGroup.of q)
    set V := ψW g (FreeGroup.mk (substWP r))
    have hQ : Q⁻¹ = Q := inv_eq_of_mul_eq_one_right (letterW_sq hinf q)
    obtain ⟨τ, hτ⟩ := isW_letter (g := g) q
    have e : Q * V * (Q * V) = Q * V * Q⁻¹ * V := by rw [hQ]; group
    refine ⟨bTrue ∘ τ + bTrue, ?_, ?_⟩
    · have h1 := sum_comp_perm bTrue τ
      have h2 : bTrue false + bTrue true = 1 := rfl
      simp only [Pi.add_apply]
      omega
    · rw [e]
      exact (hτ.cp (cheap_subst hinf hrel hr)).mul (cheap_subst hinf hrel hr)

end Normals

/-! ### The transfer -/

/-- **A mutation word of length `d` between the stage-2 endpoints of `u` yields a derivation of `u` of length at
most `d / 4`** (for any group `P` satisfying the relators with generator images of infinite order). -/
theorem area_of_mutateSeq (ρ : LetterRep k) (rels : List (Word (k + 1))) (u : Word (k + 1))
    {P : Type*} [Group P] (g : Fin (k + 1) → P) (hrel : ∀ r ∈ rels, evalW g r = 1)
    (hinf : ∀ j (n m : ℤ), g j ^ n = g j ^ m → n = m)
    {ks : List (Fin (NSC2 rels))} {π : Equiv.Perm (Fin (NSC2 rels))}
    (h : mutateSeq ks (quiverOfSC2 ρ rels (XTP ρ rels)) = relabel π (quiverOfSC2 ρ rels (YTP ρ rels u))) :
    ∃ D : DerivK k, (∀ q ∈ D, q.2.1 ∈ rels) ∧ dval D = FreeGroup.mk u ∧ 4 * D.length ≤ ks.length := by
  obtain ⟨l, hl, h4⟩ := refl_len_of_mutateSeq ρ rels u h
  have hC : ∀ i, ∃ β : Bool → ℕ, β false + β true ≤ 2 ∧
      Cheap rels β (ψW g (LetterRep.gw (TWP rels) i) * ψW g (LetterRep.gw (TWP rels) i)) :=
    fun i => normal_cheap hinf hrel _ (List.get_mem _ _)
  obtain ⟨β, hβ, hc⟩ := disc_cheap (TWP rels) (ψW g) (isW_ψW (g := g)) hC l
  rw [LetterRep.pairsOf_eq_of_prod ρ (TWP rels) (commWP u) l hl] at hc
  simp only [map_one, inv_one, mul_one] at hc
  obtain ⟨v, hv, hΦ⟩ := hc
  -- the commutator `[x, subst u]`
  have e : FreeGroup.mk (commWP u) = FreeGroup.of Gen.x * FreeGroup.mk (substWP u) * (FreeGroup.of Gen.x)⁻¹ *
      (FreeGroup.mk (substWP u))⁻¹ := by
    rw [commWP, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mk_invW]
    rfl
  set S := ψW g (FreeGroup.mk (substWP u)) with hS
  have hSu : S = evalW (AA g) u := ψW_substWP hinf u
  have hX : ψW g (FreeGroup.of Gen.x) = XX := ψW_of g Gen.x
  have hXi : (XX : Equiv.Perm (Bool × P → FreeGroup (Fin (k + 1))))⁻¹ = XX :=
    inv_eq_of_mul_eq_one_right (XX_sq hinf)
  have hS_t : ∀ (z : Bool × P → FreeGroup (Fin (k + 1))) (ω : P),
      S z (true, ω) = FreeGroup.mk u * z (true, (evalW g u)⁻¹ * ω) := fun z ω => by
    rw [hSu]; exact (evalW_AA_apply u z ω).1
  have hS_f : ∀ (z : Bool × P → FreeGroup (Fin (k + 1))) (ω : P), S z (false, ω) = z (false, ω) :=
    fun z ω => by rw [hSu]; exact (evalW_AA_apply u z ω).2
  -- `S⁻¹` on the constant function `1`
  have hw0 : S⁻¹ (fun _ => 1) = fun q => if q.1 then (FreeGroup.mk u)⁻¹ else 1 := by
    rw [Equiv.Perm.inv_eq_iff_eq]
    funext ⟨b, ω⟩
    cases b
    · rw [hS_f]; simp
    · rw [hS_t]
      show (1 : FreeGroup (Fin (k + 1))) = FreeGroup.mk u * (FreeGroup.mk u)⁻¹
      rw [mul_inv_cancel]
  have hval : ∀ b ω, ψW g (FreeGroup.mk (commWP u)) (fun _ => 1) (b, ω) =
      if b then (FreeGroup.mk u)⁻¹ else FreeGroup.mk u := by
    intro b ω
    rw [e, map_mul, map_mul, map_mul, map_inv, map_inv, hX, hXi, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hw0]
    cases b
    · rw [XX_apply, Bool.not_false, hS_t, XX_apply, Bool.not_true]
      simp
    · rw [XX_apply, Bool.not_true, hS_f, XX_apply, Bool.not_false]
      simp
  -- read off
  have hff : v (false, 1) = FreeGroup.mk u := by
    have := hΦ (fun _ => 1) (false, 1)
    rw [hval] at this
    simpa using this.symm
  have htt : v (true, 1) = (FreeGroup.mk u)⁻¹ := by
    have := hΦ (fun _ => 1) (true, 1)
    rw [hval] at this
    simpa using this.symm
  have a1 : AreaLE rels (FreeGroup.mk u) (β false) := hff ▸ hv (false, 1)
  have a2 : AreaLE rels (FreeGroup.mk u) (β true) := by
    have := (hv (true, 1)).inv
    rwa [htt, inv_inv] at this
  have hβ' : β false + β true ≤ 2 * l.length := hβ
  have amin : AreaLE rels (FreeGroup.mk u) l.length := by
    rcases le_total (β false) (β true) with hle | hle
    · exact a1.mono (by omega)
    · exact a2.mono (by omega)
  obtain ⟨D, hD, hv', hlen⟩ := amin
  exact ⟨D, hD, hv', by omega⟩

end Collatz
