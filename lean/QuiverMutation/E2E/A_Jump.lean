import QuiverMutation.E2E.A_Fold

/-!
# E2E (A): the deterministic macro-step function of the batched strategy

`docs/lean-ug/E2E-LINN-BLUEPRINT.md` §2. A single-step implementation of `E2E.GStep` cannot be polynomial: an
affine block may contain exponentially many `affCont` steps. `jumpN` makes one **macro-step** ("jump") per call:

* a blocked or within-bin Euclidean move (one counted step);
* a batch firing, a finite-component firing (one counted step);
* a round followed by the first firing of its batch (one uncounted and one counted step);
* the first firing of an affine block (`affStart`, counted) followed by the whole continuation of the block
  (`affCont` steps) through the affine jump `affJump` (`cont_spec`);
* the continuation of an open affine block (only possible at the start of a trace).

Results (form `A` symmetric, `0 < h_min = ev φ w / D`):
* **`jumpN_halt`** (no hypothesis): `jumpN c = none` only at halted configurations (`GHalted`);
* **`jumpN_spec`** (under `Inv`: `⟨γ_k, γ_k⟩ = 2`, `h_min ≤ h(γ_k) ≤ h_min 2^X`): `jumpN c = some c'` gives a path
  of `GStep` steps from `c` to `c'` with at least one counted step when `c` admits no `affCont` step, ending at a
  configuration that admits no `affCont` step (`NoCont`);
* **`jtrace_run`**: the trace `gtrace jumpN c₀` unfolds into a `GRun` from `c₀` whose counted steps are at least the
  number of jumps (minus one); with `E2E.EveryRunOK` this bounds the number of jumps by `N + 1`.
-/

namespace QuiverMutation.E2E.A

open Matrix Kac Accel Affine Finset LinN UGStrategy

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Deterministic choices -/

open Classical in
/-- The least element of `Fin n` satisfying `p`. -/
noncomputable def firstOf (p : Fin n → Prop) : Option (Fin n) := (List.finRange n).find? fun i => decide (p i)

lemma firstOf_some {p : Fin n → Prop} {i : Fin n} (h : firstOf p = some i) : p i := by
  classical
  have := List.find?_some h
  simpa using this

lemma firstOf_none {p : Fin n → Prop} (h : firstOf p = none) : ∀ i, ¬ p i := by
  classical
  intro i hi
  have := List.find?_eq_none.1 h i (List.mem_finRange i)
  simp only [decide_eq_true_eq] at this
  exact this hi

open Classical in
/-- The least pair of `Fin n × Fin n` (lexicographic) satisfying `p`. -/
noncomputable def firstPair (p : Fin n → Fin n → Prop) : Option (Fin n × Fin n) :=
  ((List.finRange n).product (List.finRange n)).find? fun ij => decide (p ij.1 ij.2)

lemma firstPair_some {p : Fin n → Fin n → Prop} {ij : Fin n × Fin n} (h : firstPair p = some ij) : p ij.1 ij.2 := by
  classical
  have := List.find?_some h
  simpa using this

lemma firstPair_none {p : Fin n → Fin n → Prop} (h : firstPair p = none) : ∀ i j, ¬ p i j := by
  classical
  intro i j hij
  have := List.find?_eq_none.1 h (i, j) (List.mem_product.2 ⟨List.mem_finRange i, List.mem_finRange j⟩)
  simp only [decide_eq_true_eq] at this
  exact this hij

/-! ### Pairing-level outputs of the steps -/

section Outputs

variable (M : Matrix (Fin n) (Fin n) ℤ) (hα : Fin n → ℝ) (d : BCfg (Fin n)) (σ : Fin n)

open Classical in
/-- Output of a batch firing at `σ`. -/
noncomputable def batchD : BCfg (Fin n) :=
  ⟨UGCharge.fire M d.p σ, d.h - (d.p σ : ℝ) * hα σ,
    if d.B.erase σ = ∅ ∧ d.rst = true then ∅ else d.I, d.B.erase σ,
    if d.B.erase σ = ∅ ∧ d.rst = true then false else d.rst, none⟩

/-- Output of a finite-component firing at `σ`. -/
noncomputable def foldD : BCfg (Fin n) :=
  ⟨UGCharge.fire M d.p σ, d.h - (d.p σ : ℝ) * hα σ, d.I, ∅, d.rst, none⟩

open Classical in
/-- Output of the first firing of an affine block at `σ`. -/
noncomputable def startD : BCfg (Fin n) :=
  ⟨UGCharge.fire M d.p σ, d.h - (d.p σ : ℝ) * hα σ, d.I, ∅, d.rst,
    if ∃ τ ∈ compOf M d.I σ, 0 < UGCharge.fire M d.p σ τ then some (compOf M d.I σ) else none⟩

open Classical in
/-- Output of a round. -/
noncomputable def roundD : BCfg (Fin n) :=
  ⟨d.p, d.h, if PSDon M (d.I ∪ posSet d.p) then d.I ∪ posSet d.p else d.I, posSet d.p,
    if PSDon M (d.I ∪ posSet d.p) then false else true, none⟩

end Outputs

section Jump

variable (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ)

open Classical in
/-- The configuration after a firing of `y` at `σ` with pairing-level output `d'`. -/
noncomputable def fireOut (c : GCfg n) (y σ : Fin n) (d' : BCfg (Fin n)) : GCfg n :=
  if gbin φ hmin (gfireV A c.st y σ) y = gbin φ hmin c.st y then
    ⟨gfireV A c.st y σ, some y, d'.I, d'.B, d'.rst, d'.aff⟩
  else ⟨gfireV A c.st y σ, none, ∅, ∅, false, none⟩

/-- The within-bin move condition on the pair `(i, j)`. -/
def WithinOK (Γ : Fin n → Vec n) (i j : Fin n) : Prop :=
  GClean A φ hmin Γ (gbin φ hmin Γ j) ∧ (∀ k, gbin φ hmin Γ k = gbin φ hmin Γ j → ¬ GBad A φ hmin Γ k) ∧
    i ≠ j ∧ gbin φ hmin Γ i = gbin φ hmin Γ j ∧ 0 < gpr A Γ i j ∧ ev φ (Γ i) < ev φ (Γ j) ∧
    GIsThick A φ (Γ i) (Γ j)

variable (O : Oracle φ) (D : ℕ) (w : Vec n) (X : ℕ)

/-- The continuation of an open block `⟨Γ₀, some y, I, ∅, rst, some C⟩`: the affine jump with floor `2^b h_min`
and the boundary firing. -/
noncomputable def contOut (Γ0 : Fin n → Vec n) (y : Fin n) (I : Finset (Fin n)) (rst : Bool)
    (C : Finset (Fin n)) : GCfg n :=
  fixCfg A φ hmin Γ0 y I rst C (C.filter (· ∈ glow φ hmin Γ0 y))
    (affJump A O D ((2 : ℤ) ^ (gbin φ hmin Γ0 y).toNat • w) (glow φ hmin Γ0 y) y X Γ0
      (C.filter (· ∈ glow φ hmin Γ0 y))).val

/-- After the first firing of a block: continue if the block is open. -/
noncomputable def afterStart (y : Fin n) (c : GCfg n) : GCfg n :=
  match c.aff with
  | some C => contOut A φ hmin O D w X c.st y c.I c.rst C
  | none => c

open Classical in
/-- **One macro-step of the batched strategy.** -/
noncomputable def jumpN (c : GCfg n) : Option (GCfg n) :=
  match firstOf (GFoldRoot A φ hmin c.st) with
  | some y =>
    if ∃ σ, GBlocked A φ hmin c.st y σ then
      (firstOf fun σ => GBlocked A φ hmin c.st y σ ∧ GIsThick A φ (c.st σ) (c.st y)).map fun σ =>
        ⟨gmoveV A φ c.st σ y, none, ∅, ∅, false, none⟩
    else
      match firstOf (· ∈ (gbcfg A φ hmin c y).B) with
      | some σ => some (fireOut A φ hmin c y σ
          (batchD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))
      | none =>
        match (gbcfg A φ hmin c y).aff with
        | some C => some (contOut A φ hmin O D w X c.st y c.I c.rst C)
        | none =>
          match firstOf fun τ => τ ∈ (gbcfg A φ hmin c y).I ∧ 0 < (gbcfg A φ hmin c y).p τ with
          | some σ =>
            if PDon (gAS A φ hmin c.st y) (compOf (gAS A φ hmin c.st y) (gbcfg A φ hmin c y).I σ) then
              some (fireOut A φ hmin c y σ
                (foldD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))
            else
              some (afterStart A φ hmin O D w X y (fireOut A φ hmin c y σ
                (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ)))
          | none =>
            (firstOf (· ∈ (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).B)).map fun σ =>
              fireOut A φ hmin
                ⟨c.st, some y, (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).I,
                  (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).B,
                  (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)).rst, none⟩ y σ
                (batchD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y)
                  (roundD (gAS A φ hmin c.st y) (gbcfg A φ hmin c y)) σ)
  | none =>
    (firstPair (WithinOK A φ hmin c.st)).map fun ij => ⟨gmoveV A φ c.st ij.1 ij.2, none, ∅, ∅, false, none⟩

end Jump

/-! ### Basic facts -/

section Facts

variable {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ}

lemma gbcfg_p (c : GCfg n) (y : Fin n) : (gbcfg A φ hmin c y).p = gpS A φ hmin c.st y := by
  unfold gbcfg; split_ifs <;> rfl

lemma gbcfg_h (c : GCfg n) (y : Fin n) : (gbcfg A φ hmin c y).h = ev φ (c.st y) := by
  unfold gbcfg; split_ifs <;> rfl

lemma good_gbcfg (c : GCfg n) (y : Fin n) : Good (gAS A φ hmin c.st y) (gbcfg A φ hmin c y) := by
  unfold gbcfg; split_ifs with h
  · exact h.2.good
  · exact good_init _ _

/-- The fold root is unique. -/
lemma foldRoot_unique {Γ : Fin n → Vec n} {y y' : Fin n} (h : GFoldRoot A φ hmin Γ y)
    (h' : GFoldRoot A φ hmin Γ y') : y = y' := by
  rcases lt_trichotomy (gbin φ hmin Γ y) (gbin φ hmin Γ y') with hb | hb | hb
  · exact absurd h.1 (h'.2.1 y hb).1
  · exact le_antisymm (h.2.2 y' hb.symm h'.1) (h'.2.2 y hb h.1)
  · exact absurd h'.1 (h.2.1 y' hb).1

/-- No within-bin move while a fold root exists. -/
lemma not_within_of_foldRoot {Γ : Fin n → Vec n} {y : Fin n} (h : GFoldRoot A φ hmin Γ y) {i j : Fin n}
    (hcl : GClean A φ hmin Γ (gbin φ hmin Γ j)) (hnb : ∀ k, gbin φ hmin Γ k = gbin φ hmin Γ j → ¬ GBad A φ hmin Γ k)
    (hij : i ≠ j) (hb : gbin φ hmin Γ i = gbin φ hmin Γ j) (hp : 0 < gpr A Γ i j) : False := by
  rcases lt_trichotomy (gbin φ hmin Γ j) (gbin φ hmin Γ y) with hj | hj | hj
  · exact (h.2.1 i (hb ▸ hj)).2 ⟨j, Ne.symm hij, hb.symm, hp⟩
  · exact hnb y hj.symm h.1
  · exact (hcl y hj).1 h.1

/-- At a fold root with no blocked pair there is no T-position. -/
lemma not_tpos {c : GCfg n} {y : Fin n} (hfr : GFoldRoot A φ hmin c.st y)
    (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) :
    ¬ TPos (ghαS φ hmin c.st y) (gbcfg A φ hmin c y).p (gbcfg A φ hmin c y).h := by
  rw [gbcfg_p, gbcfg_h]
  rintro (hall | ⟨i, hi, hle⟩)
  · obtain ⟨j, hj, hp⟩ := hfr.1
    have hjS : j ∈ glow φ hmin c.st y := mem_glow.2 hj
    have := hall j; rw [gpS_of_mem hjS] at this; omega
  · have hiS : i ∈ glow φ hmin c.st y := mem_glow_of_gpS_pos hi
    rw [gpS_of_mem hiS] at hi hle
    unfold ghαS at hle; rw [if_pos hiS] at hle
    exact hnb i ⟨mem_glow.1 hiS, hi, hle⟩

lemma posSet_nonempty {c : GCfg n} {y : Fin n} (hfr : GFoldRoot A φ hmin c.st y) :
    (posSet (gbcfg A φ hmin c y).p).Nonempty := by
  obtain ⟨j, hj, hp⟩ := hfr.1
  have hjS : j ∈ glow φ hmin c.st y := mem_glow.2 hj
  exact ⟨j, by rw [mem_posSet, gbcfg_p, gpS_of_mem hjS]; exact hp⟩

/-- The fold Gram matrix is a generalized Cartan matrix (roots, cleanness, symmetric form). -/
lemma gcm_gAS (hsym : ∀ x z : Vec n, bil A x z = bil A z x) {Γ : Fin n → Vec n} {y : Fin n}
    (hdiag : ∀ k, bil A (Γ k) (Γ k) = 2) (hcl : GClean A φ hmin Γ (gbin φ hmin Γ y)) :
    UGFinite.GCM (gAS A φ hmin Γ y) := by
  refine ⟨fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
  · unfold gAS
    by_cases h : i ∈ glow φ hmin Γ y
    · rw [if_pos ⟨h, h⟩]; exact hdiag i
    · rw [if_neg (fun h' => h h'.1), if_pos rfl]
  · unfold gAS
    by_cases h : i ∈ glow φ hmin Γ y ∧ j ∈ glow φ hmin Γ y
    · rw [if_pos h]
      have hib := mem_glow.1 h.1; have hjb := mem_glow.1 h.2
      rcases lt_trichotomy (gbin φ hmin Γ i) (gbin φ hmin Γ j) with hl | hl | hl
      · by_contra hc; push Not at hc
        exact (hcl j hjb).1 ⟨i, hl, by unfold gpr; rw [hsym]; exact hc⟩
      · by_contra hc; push Not at hc
        exact (hcl i hib).2 ⟨j, Ne.symm hij, hl.symm, hc⟩
      · by_contra hc; push Not at hc
        exact (hcl i hib).1 ⟨j, hl, hc⟩
    · rw [if_neg h, if_neg hij]
  · unfold gAS
    by_cases h : i ∈ glow φ hmin Γ y ∧ j ∈ glow φ hmin Γ y
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]; unfold gpr; exact hsym _ _
    · have h2 : ¬(j ∈ glow φ hmin Γ y ∧ i ∈ glow φ hmin Γ y) := fun h' => h ⟨h'.2, h'.1⟩
      rw [if_neg h, if_neg h2]
      by_cases hij : i = j
      · subst hij; rfl
      · rw [if_neg hij, if_neg (Ne.symm hij)]

/-- A firing keeps the norms `⟨γ, γ⟩ = 2`. -/
lemma diag_fire (hsym : ∀ x z : Vec n, bil A x z = bil A z x) {Γ : Fin n → Vec n}
    (hdiag : ∀ k, bil A (Γ k) (Γ k) = 2) (y σ : Fin n) : ∀ k, bil A (gfireV A Γ y σ k) (gfireV A Γ y σ k) = 2 := by
  intro k
  by_cases hk : k = y
  · subst hk
    rw [gfireV_self]
    unfold gpr
    have e1 : ∀ x v z : Vec n, ∀ c : ℤ, bil A z (x - c • v) = bil A z x - c * bil A z v := by
      intro x v z c; rw [hsym z, hsym z, hsym z]; exact bil_sub_smul_l A x v z c
    rw [bil_sub_smul_l, e1, e1, hdiag k, hdiag σ, hsym (Γ σ) (Γ k)]; ring
  · rw [show gfireV A Γ y σ k = Γ k by simp [gfireV, Function.update_of_ne hk]]; exact hdiag k

/-- The fold step of kind `k ≠ round` given a pairing-level step. -/
lemma foldStep_fire {c : GCfg n} {y σ : Fin n} {k : Kind} {d' : BCfg (Fin n)} (hfr : GFoldRoot A φ hmin c.st y)
    (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) (hk : k ≠ .round)
    (hbs : BStep (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) k σ d') :
    GFoldStep A φ hmin c (fireOut A φ hmin c y σ d') y k σ := by
  refine ⟨hfr, hnb, d', hbs, fun h => absurd h hk, fun _ => by unfold fireOut; split_ifs <;> rfl,
    fun hb => ?_, fun hb => ?_⟩
  · have hb' : gbin φ hmin (gfireV A c.st y σ) y = gbin φ hmin c.st y := by
      unfold fireOut at hb; split_ifs at hb <;> exact hb
    unfold fireOut; rw [if_pos hb']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · have hb' : gbin φ hmin (gfireV A c.st y σ) y ≠ gbin φ hmin c.st y := by
      unfold fireOut at hb; split_ifs at hb <;> exact hb
    unfold fireOut; rw [if_neg hb']; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma gcleared_mk (st : Fin n → Vec n) : GCleared (⟨st, none, ∅, ∅, false, none⟩ : GCfg n) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma fireOut_aff {c : GCfg n} {y σ : Fin n} {d' : BCfg (Fin n)} (h : d'.aff = none) :
    (fireOut A φ hmin c y σ d').aff = none := by
  unfold fireOut; split_ifs <;> simp [h]

end Facts

/-! ### Halting -/

section Halt

variable {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ} {O : Oracle φ} {D : ℕ} {w : Vec n} {X : ℕ}

/-- **`jumpN` stops only at halted configurations** (no hypothesis). -/
theorem jumpN_halt {c : GCfg n} (h : jumpN A φ hmin O D w X c = none) : GHalted A φ hmin c := by
  classical
  unfold jumpN at h
  cases hfr : firstOf (GFoldRoot A φ hmin c.st) with
  | some y =>
    rw [hfr] at h
    have hy := firstOf_some hfr
    simp only at h
    by_cases hbl : ∃ σ, GBlocked A φ hmin c.st y σ
    · rw [if_pos hbl, Option.map_eq_none_iff] at h
      have hnt := firstOf_none h
      intro c' hs
      cases hs with
      | @blocked y' σ' h1 h2 h3 h4 h5 =>
        have := foldRoot_unique hy h1; subst this
        exact hnt σ' ⟨h2, h3⟩
      | within h1 h2 h3 h4 h5 => exact not_within_of_foldRoot hy h1 h2 h3 h4 h5
      | @fold y' σ' k' hf =>
        have := foldRoot_unique hy hf.1; subst this
        obtain ⟨σ, hσ⟩ := hbl
        exact hf.2.1 σ hσ
    · rw [if_neg hbl] at h
      push Not at hbl
      exfalso
      revert h
      split
      · simp
      · split
        · simp
        · split
          · split_ifs <;> simp
          · rw [Option.map_eq_none_iff]
            intro h
            obtain ⟨σ, hσ⟩ := posSet_nonempty (c := c) hy
            exact firstOf_none h σ (by simp only [roundD]; exact hσ)
  | none =>
    rw [hfr] at h
    simp only [Option.map_eq_none_iff] at h
    have hno := firstOf_none hfr
    have hnw := firstPair_none h
    intro c' hs
    cases hs with
    | blocked h1 => exact hno _ h1
    | within h1 h2 h3 h4 h5 h6 h7 => exact hnw _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩
    | fold hf => exact hno _ hf.1

end Halt


/-! ### The jump realizes a path of strategy steps -/

section Spec

variable {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ} {O : Oracle φ} {D : ℕ} {w : Vec n} {X : ℕ}

/-- **Invariant of the configurations** visited by the jump: the vectors are roots and their heights lie in
`[h_min, h_min 2^X]`. (Along the runs of the strategy from the input-frame start these hold in the descent
setting: valid states, heights nonincreasing.) -/
structure Inv (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ) (X : ℕ) (c : GCfg n) : Prop where
  diag : ∀ k, bil A (c.st k) (c.st k) = 2
  hle : ∀ k, hmin ≤ ev φ (c.st k)
  hX : ∀ k, ev φ (c.st k) ≤ hmin * 2 ^ X

/-- **Global hypotheses**: a symmetric form and `0 < h_min = ev φ w / D`. -/
structure JHyp (A : Mat n) (φ : Fin n → ℝ) (hmin : ℝ) (D : ℕ) (w : Vec n) : Prop where
  sym : ∀ x z : Vec n, bil A x z = bil A z x
  hm : 0 < hmin
  hD : 0 < D
  hmw : hmin = ev φ w / D

/-- The continuation of an open block from a configuration whose control is that block. -/
lemma cont_case (hJ : JHyp A φ hmin D w) {c : GCfg n} {y : Fin n} {C : Finset (Fin n)} (hI : Inv A φ hmin X c)
    (hcur : c.cur = some y) (hB : c.bat = ∅) (haff : c.aff = some C)
    (hgN : GoodN (gAS A φ hmin c.st y) (gview A φ hmin c y)) (hfr : GFoldRoot A φ hmin c.st y)
    (hnb : ∀ τ, ¬ GBlocked A φ hmin c.st y τ) :
    GPath A φ hmin c (contOut A φ hmin O D w X c.st y c.I c.rst C) 0 ∧
      NoCont A φ hmin (contOut A φ hmin O D w X c.st y c.I c.rst C) ∧ ¬ NoCont A φ hmin c := by
  rcases c with ⟨st, cur, I, bat, rst, aff⟩
  simp only at hcur hB haff hnb hfr hgN ⊢
  subst hcur hB haff
  obtain ⟨τ, hτC, hτp⟩ := hgN.affpos C rfl
  simp only [gview] at hτp
  have hτS : τ ∈ glow φ hmin st y := mem_glow_of_gpS_pos hτp
  rw [gpS_of_mem hτS] at hτp
  have hd : BlockData A φ hmin st y I rst C := ⟨hJ.sym, hJ.hm, hgN.good, hfr, hI.hle⟩
  obtain ⟨h1, h2⟩ := cont_spec O hJ.hD hJ.hmw hd hI.diag ⟨τ, hτC, hτS, hτp⟩ (hI.hX y)
  exact ⟨h1, h2, fun hnc => hnc _ y τ (affCont_step (c := ⟨st, some y, I, ∅, rst, some C⟩) hJ.sym rfl rfl
    hgN.good hfr hnb hτC hτS hτp)⟩

/-- The first firing of an affine block followed by its continuation. -/
lemma afterStart_case (hJ : JHyp A φ hmin D w) {c : GCfg n} {y σ : Fin n} (hI : Inv A φ hmin X c)
    (hfr : GFoldRoot A φ hmin c.st y) (hM : UGFinite.GCM (gAS A φ hmin c.st y))
    (hbs : BStep (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) .affStart σ
      (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ)) :
    GPath A φ hmin (fireOut A φ hmin c y σ (startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y)
        (gbcfg A φ hmin c y) σ))
      (afterStart A φ hmin O D w X y (fireOut A φ hmin c y σ (startD (gAS A φ hmin c.st y)
        (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))) 0 ∧
    NoCont A φ hmin (afterStart A φ hmin O D w X y (fireOut A φ hmin c y σ (startD (gAS A φ hmin c.st y)
        (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ))) := by
  set M := gAS A φ hmin c.st y with hMdef
  set hα := ghαS φ hmin c.st y with hαdef
  set d := gbcfg A φ hmin c y with hddef
  set d' := startD M hα d σ with hd'def
  set c1 := fireOut A φ hmin c y σ d' with hc1
  cases ha : c1.aff with
  | none =>
    have : afterStart A φ hmin O D w X y c1 = c1 := by unfold afterStart; rw [ha]
    rw [this]; exact ⟨.refl _, noCont_of_aff_none ha⟩
  | some C =>
    have hafter : afterStart A φ hmin O D w X y c1 = contOut A φ hmin O D w X c1.st y c1.I c1.rst C := by
      unfold afterStart; rw [ha]
    rw [hafter]
    set Γ' := gfireV A c.st y σ with hΓ'
    have hbin : gbin φ hmin Γ' y = gbin φ hmin c.st y := by
      by_contra hb
      have : c1.aff = none := by rw [hc1]; unfold fireOut; rw [if_neg hb]
      rw [ha] at this; simp at this
    have hc1eq : c1 = ⟨Γ', some y, d.I, ∅, d.rst, d'.aff⟩ := by
      rw [hc1]; unfold fireOut; rw [if_pos hbin]; rfl
    have hd'aff : d'.aff = some C := by rw [← ha, hc1eq]
    have hag : AgreeOff Γ' c.st y := agree_fire (A := A) c.st y σ
    -- the fired node
    have hgd := good_gbcfg (A := A) (φ := φ) (hmin := hmin) c y
    obtain ⟨hpσ, hlt⟩ := step_pos hgd hbs (by decide)
    rw [← hddef] at hpσ hlt
    rw [show d.p = gpS A φ hmin c.st y from gbcfg_p c y] at hpσ hlt
    rw [show d.h = ev φ (c.st y) from gbcfg_h c y] at hlt
    have hσS : σ ∈ glow φ hmin c.st y := mem_glow_of_gpS_pos hpσ
    rw [gpS_of_mem hσS] at hpσ hlt
    rw [hαdef, show ghαS φ hmin c.st y σ = ev φ (c.st σ) by unfold ghαS; rw [if_pos hσS]] at hlt
    have hσy : σ ≠ y := ne_of_mem_glow hσS
    have hev1 : ev φ (Γ' y) = ev φ (c.st y) - gpr A c.st y σ * ev φ (c.st σ) := ev_fireAt A c.st σ
    have hσh := hI.hle σ
    have hpR : (0 : ℝ) < gpr A c.st y σ := by exact_mod_cast hpσ
    have h10 : 0 < ev φ (Γ' y) := by rw [hev1]; linarith
    have h1le : ev φ (Γ' y) ≤ ev φ (c.st y) := by rw [hev1]; nlinarith [hJ.hm]
    -- the new pairings
    have hgpS : gpS A φ hmin Γ' y = UGCharge.fire M (gpS A φ hmin c.st y) σ := gpS_fire hJ.sym hσS hbin
    have hpos : ∃ τ ∈ C, τ ∈ glow φ hmin Γ' y ∧ 0 < gpr A Γ' y τ := by
      have h' := hd'aff
      simp only [hd'def, startD] at h'
      split_ifs at h' with hex
      · cases h'
        obtain ⟨τ, hτC, hτp⟩ := hex
        rw [show d.p = gpS A φ hmin c.st y from gbcfg_p c y, ← hgpS] at hτp
        have hτS := mem_glow_of_gpS_pos hτp
        rw [gpS_of_mem hτS] at hτp
        exact ⟨τ, hτC, hτS, hτp⟩
    obtain ⟨τ, hτC, hτS, hτp⟩ := hpos
    -- the block data at `Γ'`
    have hgood : Good (gAS A φ hmin Γ' y) ⟨gpS A φ hmin Γ' y, ev φ (Γ' y), d.I, ∅, d.rst, some C⟩ := by
      rw [gAS_agree hag hbin]
      have := good_step hM hgd hbs
      exact good_congr this rfl rfl rfl rfl (by rw [hd'aff])
    have hfr' : GFoldRoot A φ hmin Γ' y :=
      gfoldRoot_agree hag hbin hfr ⟨τ, by rw [← glow_agree hag hbin]; exact hτS, hτp⟩
    have hle' : ∀ k, hmin ≤ ev φ (Γ' k) := by
      intro k
      by_cases hk : k = y
      · subst hk
        have h2 := (gbin_eq_iff_floor hJ.hm (hI.hle k) h10 h1le).1 hbin
        have : hmin ≤ 2 ^ (gbin φ hmin c.st k).toNat * hmin := by
          have := one_le_pow₀ (n := (gbin φ hmin c.st k).toNat) (by norm_num : (1 : ℝ) ≤ 2)
          nlinarith [hJ.hm]
        linarith
      · rw [hag k hk]; exact hI.hle k
    have hd : BlockData A φ hmin Γ' y d.I d.rst C := ⟨hJ.sym, hJ.hm, hgood, hfr', hle'⟩
    have hdiag' := diag_fire hJ.sym hI.diag y σ
    have hX' : ev φ (Γ' y) ≤ hmin * 2 ^ X := h1le.trans (hI.hX y)
    obtain ⟨h1, h2⟩ := cont_spec O hJ.hD hJ.hmw hd hdiag' ⟨τ, hτC, hτS, hτp⟩ hX'
    rw [hc1eq]
    simp only [hd'aff]
    exact ⟨h1, h2⟩

/-- **The jump realizes a path of strategy steps**: at least one counted step when no `affCont` step was
possible at the start, and no `affCont` step is possible at the end. -/
theorem jumpN_spec (hJ : JHyp A φ hmin D w) {c c' : GCfg n} (hI : Inv A φ hmin X c)
    (h : jumpN A φ hmin O D w X c = some c') :
    ∃ k, GPath A φ hmin c c' k ∧ (NoCont A φ hmin c → 1 ≤ k) ∧ NoCont A φ hmin c' := by
  classical
  unfold jumpN at h
  cases hfr : firstOf (GFoldRoot A φ hmin c.st) with
  | none =>
    rw [hfr] at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := firstPair_some hij
    exact ⟨1, .csingle (GStep.within h1 h2 h3 h4 h5 h6 h7 rfl (gcleared_mk _))
      (GCounted.within h1 h2 h3 h4 h5 h6 h7 rfl (gcleared_mk _)), fun _ => le_rfl,
      noCont_of_aff_none rfl⟩
  | some y =>
    rw [hfr] at h
    have hy := firstOf_some hfr
    simp only at h
    by_cases hbl : ∃ σ, GBlocked A φ hmin c.st y σ
    · rw [if_pos hbl] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨σ, hσ, rfl⟩ := h
      obtain ⟨h2, h3⟩ := firstOf_some hσ
      exact ⟨1, .csingle (GStep.blocked hy h2 h3 rfl (gcleared_mk _))
        (GCounted.blocked hy h2 h3 rfl (gcleared_mk _)), fun _ => le_rfl, noCont_of_aff_none rfl⟩
    · rw [if_neg hbl] at h
      push Not at hbl
      have hT := not_tpos (c := c) hy hbl
      have hM : UGFinite.GCM (gAS A φ hmin c.st y) := gcm_gAS hJ.sym hI.diag hy.2.1
      have hgd := good_gbcfg (A := A) (φ := φ) (hmin := hmin) c y
      cases hb : firstOf (· ∈ (gbcfg A φ hmin c y).B) with
      | some σ =>
        rw [hb] at h; simp only [Option.some.injEq] at h; subst h
        have hσ := firstOf_some hb
        have hbs := BStep.batch (A := gAS A φ hmin c.st y) (hα := ghαS φ hmin c.st y) (c := gbcfg A φ hmin c y)
          (c' := batchD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ) hσ hT rfl rfl rfl rfl
          (fun h1 h2 => by simp [batchD, h1, h2]) (fun h1 => by simp only [batchD, if_neg h1, and_self])
        have hst := foldStep_fire hy hbl (by decide) hbs
        exact ⟨1, .csingle (GStep.fold hst) (GCounted.fold hst (Or.inl rfl)), fun _ => le_rfl,
          noCont_of_aff_none (fireOut_aff rfl)⟩
      | none =>
        rw [hb] at h
        simp only at h
        have hB : (gbcfg A φ hmin c y).B = ∅ := Finset.eq_empty_of_forall_notMem (firstOf_none hb)
        cases ha : (gbcfg A φ hmin c y).aff with
        | some C =>
          rw [ha] at h; simp only [Option.some.injEq] at h; subst h
          have hview : c.cur = some y ∧ GoodN (gAS A φ hmin c.st y) (gview A φ hmin c y) := by
            by_contra hc
            have : gbcfg A φ hmin c y = gfresh A φ hmin c y := by unfold gbcfg; rw [if_neg hc]
            rw [this] at ha; simp [gfresh] at ha
          have hv : gbcfg A φ hmin c y = gview A φ hmin c y := by unfold gbcfg; rw [if_pos hview]
          rw [hv] at hB ha
          obtain ⟨h1, h2, h3⟩ := cont_case (O := O) hJ hI hview.1 hB ha hview.2 hy hbl
          exact ⟨0, h1, fun h' => absurd h' h3, h2⟩
        | none =>
          rw [ha] at h
          simp only at h
          cases hp : firstOf fun τ => τ ∈ (gbcfg A φ hmin c y).I ∧ 0 < (gbcfg A φ hmin c y).p τ with
          | some σ =>
            rw [hp] at h
            simp only at h
            obtain ⟨hσI, hσp⟩ := firstOf_some hp
            by_cases hpd : PDon (gAS A φ hmin c.st y) (compOf (gAS A φ hmin c.st y) (gbcfg A φ hmin c y).I σ)
            · rw [if_pos hpd] at h; simp only [Option.some.injEq] at h; subst h
              have hbs := BStep.fold (A := gAS A φ hmin c.st y) (hα := ghαS φ hmin c.st y)
                (c := gbcfg A φ hmin c y)
                (c' := foldD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ)
                hB ha hT hσI hσp hpd rfl rfl rfl rfl rfl rfl
              have hst := foldStep_fire hy hbl (by decide) hbs
              exact ⟨1, .csingle (GStep.fold hst) (GCounted.fold hst (Or.inr (Or.inl rfl))), fun _ => le_rfl,
                noCont_of_aff_none (fireOut_aff rfl)⟩
            · rw [if_neg hpd] at h; simp only [Option.some.injEq] at h; subst h
              have hbs := BStep.affStart (A := gAS A φ hmin c.st y) (hα := ghαS φ hmin c.st y)
                (c := gbcfg A φ hmin c y)
                (c' := startD (gAS A φ hmin c.st y) (ghαS φ hmin c.st y) (gbcfg A φ hmin c y) σ)
                hB ha hT hσI hσp hpd rfl rfl rfl rfl rfl
                (by simp only [startD]; split_ifs <;> rfl)
              have hst := foldStep_fire hy hbl (by decide) hbs
              obtain ⟨h1, h2⟩ := afterStart_case (O := O) hJ hI hy hM hbs
              exact ⟨1, .cstep (GStep.fold hst) (GCounted.fold hst (Or.inr (Or.inr rfl))) h1, fun _ => le_rfl,
                h2⟩
          | none =>
            rw [hp] at h
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨σ, hσ, rfl⟩ := h
            have hI0 : ∀ τ ∈ (gbcfg A φ hmin c y).I, (gbcfg A φ hmin c y).p τ ≤ 0 := fun τ hτ => by
              by_contra hc; exact firstOf_none hp τ ⟨hτ, not_le.1 hc⟩
            set M := gAS A φ hmin c.st y with hMdef
            set d := gbcfg A φ hmin c y with hddef
            set d1 := roundD M d with hd1
            have hbsR : BStep M (ghαS φ hmin c.st y) d .round σ d1 :=
              BStep.round hB ha hI0 hT rfl rfl rfl rfl (fun h1 => by simp [hd1, roundD, h1])
                (fun h1 => by simp [hd1, roundD, h1])
            set c1 : GCfg n := ⟨c.st, some y, d1.I, d1.B, d1.rst, none⟩ with hc1
            have hstR : GFoldStep A φ hmin c c1 y .round σ :=
              ⟨hy, hbl, d1, hbsR, fun _ => rfl, fun h => absurd rfl h, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩,
                fun hb => absurd rfl hb⟩
            have hgd1 : Good M d1 := good_step hM hgd hbsR
            have hview1 : gview A φ hmin c1 y = d1 := by
              simp only [gview, hc1, hd1, roundD]
              rw [hddef, gbcfg_p, gbcfg_h]
            have hbc1 : gbcfg A φ hmin c1 y = d1 := by
              unfold gbcfg
              rw [if_pos ⟨rfl, ⟨by rw [hview1]; exact hgd1, fun C hC => by rw [hview1] at hC; simp [hd1, roundD] at hC⟩⟩,
                hview1]
            have hσB := firstOf_some hσ
            have hT1 : ¬ TPos (ghαS φ hmin c1.st y) d1.p d1.h := hT
            have hbs := BStep.batch (A := gAS A φ hmin c1.st y) (hα := ghαS φ hmin c1.st y) (c := d1)
              (c' := batchD M (ghαS φ hmin c.st y) d1 σ) hσB hT1 rfl rfl rfl rfl
              (fun h1 h2 => by simp [batchD, h1, h2]) (fun h1 => by simp only [batchD, if_neg h1, and_self])
            have hbs' : BStep (gAS A φ hmin c1.st y) (ghαS φ hmin c1.st y) (gbcfg A φ hmin c1 y) .batch σ
                (batchD M (ghαS φ hmin c.st y) d1 σ) := by rw [hbc1]; exact hbs
            have hst := foldStep_fire (c := c1) hy hbl (by decide) hbs'
            exact ⟨1, .step (GStep.fold hstR) (.csingle (GStep.fold hst) (GCounted.fold hst (Or.inl rfl))),
              fun _ => le_rfl, noCont_of_aff_none (fireOut_aff rfl)⟩

end Spec

/-! ### Unfolding paths and traces into runs -/

section Trace

variable {A : Mat n} {φ : Fin n → ℝ} {hmin : ℝ}

open Classical in
lemma gcount_eq_sum (g : ℕ → GCfg n) (T : ℕ) :
    gcount A φ hmin g T = ∑ t ∈ range T, if GCounted A φ hmin (g t) (g (t + 1)) then 1 else 0 := by
  unfold gcount; rw [Finset.card_filter]

/-- Concatenation of two sequences at time `L`. -/
def seqApp (g f : ℕ → GCfg n) (L : ℕ) : ℕ → GCfg n := fun t => if t ≤ L then g t else f (t - L)

/-- **Concatenation of runs**: lengths and counted steps add up. -/
lemma run_app {g f : ℕ → GCfg n} {L L' : ℕ} (hg : GRun A φ hmin g L) (hf : GRun A φ hmin f L')
    (hgf : g L = f 0) :
    GRun A φ hmin (seqApp g f L) (L + L') ∧ seqApp g f L 0 = g 0 ∧ seqApp g f L (L + L') = f L' ∧
      gcount A φ hmin (seqApp g f L) (L + L') = gcount A φ hmin g L + gcount A φ hmin f L' := by
  classical
  have e1 : ∀ t, t ≤ L → seqApp g f L t = g t := fun t ht => by simp [seqApp, ht]
  have e2 : ∀ s, seqApp g f L (L + s) = f s := fun s => by
    unfold seqApp
    by_cases hs : s = 0
    · subst hs; simp [hgf]
    · rw [if_neg (by omega)]; congr 1; omega
  refine ⟨fun t ht => ?_, e1 0 (Nat.zero_le _), e2 L', ?_⟩
  · by_cases htL : t < L
    · rw [e1 t htL.le, e1 (t + 1) htL]; exact hg t htL
    · obtain ⟨s, rfl⟩ : ∃ s, t = L + s := ⟨t - L, by omega⟩
      rw [e2 s, show L + s + 1 = L + (s + 1) by ring, e2 (s + 1)]
      exact hf s (by omega)
  · rw [gcount_eq_sum, gcount_eq_sum, gcount_eq_sum, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun t ht => ?_
      have ht' := Finset.mem_range.1 ht
      rw [e1 t ht'.le, e1 (t + 1) ht']
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [e2 s, show L + s + 1 = L + (s + 1) by ring, e2 (s + 1)]

/-- **A path unfolds into a run** with at least as many counted steps. -/
lemma GPath.toRun {c c' : GCfg n} {k : ℕ} (h : GPath A φ hmin c c' k) :
    ∃ (L : ℕ) (f : ℕ → GCfg n), f 0 = c ∧ f L = c' ∧ GRun A φ hmin f L ∧ k ≤ gcount A φ hmin f L := by
  classical
  induction h with
  | refl c => exact ⟨0, fun _ => c, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), Nat.zero_le _⟩
  | @step c c' c'' k hs _ ih =>
    obtain ⟨L, f, hf0, hfL, hf, hk⟩ := ih
    have h1 : GRun A φ hmin (fun t => if t = 0 then c else c') 1 := fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa using hs
    obtain ⟨hr, h0, hL, hc⟩ := run_app h1 hf (by simp [hf0])
    refine ⟨1 + L, _, by rw [h0]; simp, by rw [hL, hfL], hr, by rw [hc]; omega⟩
  | @cstep c c' c'' k hs hcs _ ih =>
    obtain ⟨L, f, hf0, hfL, hf, hk⟩ := ih
    have h1 : GRun A φ hmin (fun t => if t = 0 then c else c') 1 := fun t ht => by
      obtain rfl : t = 0 := by omega
      simpa using hs
    have hc1 : gcount A φ hmin (fun t => if t = 0 then c else c') 1 = 1 := by
      unfold gcount
      simp only [Finset.range_one, Finset.filter_singleton]
      rw [if_pos (by simpa using hcs)]; rfl
    obtain ⟨hr, h0, hL, hc⟩ := run_app h1 hf (by simp [hf0])
    refine ⟨1 + L, _, by rw [h0]; simp, by rw [hL, hfL], hr, by rw [hc, hc1]; omega⟩

variable {O : Oracle φ} {D : ℕ} {w : Vec n} {X : ℕ}

/-- **The jump trace unfolds into a run** of the strategy whose counted steps bound the number of jumps
(`+1` for a continuation at the start). Hypothesis `hInv`: the ends of runs from `c₀` satisfy `Inv`. -/
theorem jtrace_run (hJ : JHyp A φ hmin D w) {c0 : GCfg n}
    (hInv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → Inv A φ hmin X (g T)) :
    ∀ T, (∀ t < T, (jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 t)).isSome) →
      ∃ (L : ℕ) (g : ℕ → GCfg n), g 0 = c0 ∧ GRun A φ hmin g L ∧
        g L = gtrace (jumpN A φ hmin O D w X) c0 T ∧ T ≤ gcount A φ hmin g L + 1 ∧
        (NoCont A φ hmin c0 → T ≤ gcount A φ hmin g L) ∧
        (0 < T → NoCont A φ hmin (gtrace (jumpN A φ hmin O D w X) c0 T)) := by
  intro T
  induction T with
  | zero =>
    intro _
    exact ⟨0, fun _ => c0, rfl, fun t ht => absurd ht (Nat.not_lt_zero _), rfl, by omega, fun _ => by omega,
      fun h => absurd h (lt_irrefl 0)⟩
  | succ T ih =>
    intro hsome
    obtain ⟨L, g, hg0, hg, hgL, hc1, hc2, hc3⟩ := ih fun t ht => hsome t (by omega)
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (hsome T (by omega))
    have htr : gtrace (jumpN A φ hmin O D w X) c0 (T + 1) = c' := by
      simp only [gtrace, hc', Option.getD_some]
    have hI := hInv L g hg0 hg
    rw [hgL] at hI
    obtain ⟨k, hp, hk, hnc⟩ := jumpN_spec hJ hI hc'
    obtain ⟨L', f, hf0, hfL, hf, hkf⟩ := hp.toRun
    obtain ⟨hr, h0, hL, hc⟩ := run_app hg hf (by rw [hgL, hf0])
    refine ⟨L + L', _, by rw [h0, hg0], hr, by rw [hL, hfL, htr], ?_, ?_, fun _ => by rw [htr]; exact hnc⟩
    · rw [hc]
      rcases Nat.eq_zero_or_pos T with hT | hT
      · omega
      · have := hk (hc3 hT); omega
    · intro hnc0
      rw [hc]
      rcases Nat.eq_zero_or_pos T with hT | hT
      · subst hT
        have : gtrace (jumpN A φ hmin O D w X) c0 0 = c0 := rfl
        rw [this] at hk
        have := hk hnc0; omega
      · have := hk (hc3 hT); have := hc2 hnc0; omega

/-- **The jump trace halts within `N + 2` jumps** when every run from `c₀` has at most `N` counted steps; the
halting configuration ends a run from `c₀` and is halted. -/
theorem jtrace_halts (hJ : JHyp A φ hmin D w) {c0 : GCfg n}
    (hInv : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → Inv A φ hmin X (g T)) {N : ℕ}
    (hN : ∀ (T : ℕ) (g : ℕ → GCfg n), g 0 = c0 → GRun A φ hmin g T → gcount A φ hmin g T ≤ N) :
    ∃ T ≤ N + 1, jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 T) = none ∧
      (∀ t < T, (jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 t)).isSome) ∧
      GHalted A φ hmin (gtrace (jumpN A φ hmin O D w X) c0 T) ∧
      ∃ (L : ℕ) (g : ℕ → GCfg n), g 0 = c0 ∧ GRun A φ hmin g L ∧ g L = gtrace (jumpN A φ hmin O D w X) c0 T := by
  classical
  have hex : ∃ T, T ≤ N + 1 ∧ jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 T) = none := by
    by_contra hno
    push Not at hno
    have hsome : ∀ t < N + 2, (jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 t)).isSome :=
      fun t ht => Option.isSome_iff_ne_none.2 (hno t (by omega))
    obtain ⟨L, g, hg0, hg, -, hc, -⟩ := jtrace_run (O := O) hJ hInv (N + 2) hsome
    have := hN L g hg0 hg
    omega
  let T := Nat.find hex
  have hT : T ≤ N + 1 ∧ _ := Nat.find_spec hex
  have hmin' : ∀ t < T, (jumpN A φ hmin O D w X (gtrace (jumpN A φ hmin O D w X) c0 t)).isSome := by
    intro t ht
    have := Nat.find_min hex ht
    rw [Option.isSome_iff_ne_none]
    intro h; exact this ⟨by omega, h⟩
  obtain ⟨L, g, hg0, hg, hgL, -⟩ := jtrace_run (O := O) hJ hInv T hmin'
  exact ⟨T, hT.1, hT.2, hmin', jumpN_halt hT.2, L, g, hg0, hg, hgL⟩

end Trace

end QuiverMutation.E2E.A
