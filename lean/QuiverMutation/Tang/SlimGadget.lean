import QuiverMutation.Tang.SlimMarker
import QuiverMutation.Tang.Q6Gen

/-!
# Slim gadget sets and the (⟸) direction (size reduction, milestone S-A3)

`docs/size-reduction/BLUEPRINT-S.md`, §2.1–2.3 (Lemma A.3 and Theorem A, (⟸)).

Tang's §6 attaches a 4-vertex gadget to every ordered pair of frozen indices. Only the pairs whose
entry can change along the pair moves of §5 are needed: marker–data and data–data (marker–marker
entries never change, `Tang/SlimMarker.lean`). A **slim gadget set** is a type `P` with an injective
map `ends : P → Fr × Fr` covering every such pair in one orientation (`SlimData`).

* `GadS`, `ActS`, `I6S`: the slim index types; `eAct : ActS ↪ Act`, `embS : I6S ↪ I6`.
* `M6S S E d`: the principal submatrix of `M6 E d` on the slim indices.
* `ff_correct_slim` (Lemma A.3): if every nonzero frozen–frozen entry is covered by a slim pair, the
  frozen–frozen block is cleared by gadget words of slim gadgets only.
* `zeroFF_shape`: the final matrix of §6, (⟸) (the closing `ext` of `mutEquivFix_of_reach5`, as a
  lemma).
* **`mutEquivFixS_of_rowOrbit`** (Theorem A, (⟸)):
  `RowOrbit (Dof E) X Y → MutEquivFixG (M6S S E X) (M6S S E Y)`. The proof runs in the full `M6`
  (pair moves, `ff_mod16`, pristine gadgets), clears the frozen–frozen block with slim gadgets only,
  and restricts to the slim indices (T7, `gmutateSeq_submatrix`).
-/

namespace Tang

open QuiverMutation Matrix

/-! ### Slim index types -/

/-- Slim gadget vertices: one 4-vertex gadget per element of `P`. -/
abbrev GadS (P : Type*) := P × Fin 4
/-- Slim active indices: the main component and the slim gadgets. -/
abbrev ActS (K P : Type*) := Kp K ⊕ GadS P
/-- All slim indices. -/
abbrev I6S (K R P : Type*) := ActS K P ⊕ Fr K R

instance instDecidableEqI6S {K R P : Type*} [DecidableEq K] [DecidableEq R] [DecidableEq P] :
    DecidableEq (I6S K R P) :=
  instDecidableEqSum

/-- A slim gadget set: injective `ends`, distinct ends, every pair of distinct frozen indices that
are not both markers is covered in one orientation, and every frozen index is an end. -/
structure SlimData (K R P : Type*) where
  ends : P → Fr K R × Fr K R
  inj : Function.Injective ends
  ne : ∀ p, (ends p).1 ≠ (ends p).2
  cover : ∀ f g : Fr K R, f ≠ g → ¬ (f.isLeft = true ∧ g.isLeft = true) →
    ∃ p, ends p = (f, g) ∨ ends p = (g, f)
  touch : ∀ f, ∃ p, (ends p).1 = f ∨ (ends p).2 = f

variable {K R P : Type*}

/-- The slim active indices inside the full ones. -/
def eActFun (S : SlimData K R P) : ActS K P → Act K R
  | Sum.inl a => Sum.inl a
  | Sum.inr q => Sum.inr (S.ends q.1, q.2)

lemma eActFun_injective (S : SlimData K R P) : Function.Injective (eActFun S) := by
  rintro (a | ⟨p, i⟩) (b | ⟨p', i'⟩) h <;> simp only [eActFun, Sum.inl.injEq, Sum.inr.injEq,
    reduceCtorEq, Prod.mk.injEq] at h
  · rw [h]
  · obtain ⟨h1, h2⟩ := h; rw [S.inj h1, h2]

/-- `ActS ↪ Act`. -/
def eAct (S : SlimData K R P) : ActS K P ↪ Act K R := ⟨eActFun S, eActFun_injective S⟩

/-- `I6S ↪ I6`: main component and frozen indices to themselves, slim gadget `(p, i)` to the gadget
vertex `(ends p, i)`. -/
def embS (S : SlimData K R P) : I6S K R P ↪ I6 K R :=
  (eAct S).sumMap (Function.Embedding.refl _)

@[simp] lemma embS_inl (S : SlimData K R P) (a : ActS K P) :
    embS S (Sum.inl a) = Sum.inl (eAct S a) := rfl
@[simp] lemma embS_inr (S : SlimData K R P) (f : Fr K R) :
    embS S (Sum.inr f) = Sum.inr f := rfl
@[simp] lemma eAct_inl (S : SlimData K R P) (a : Kp K) :
    eAct S (Sum.inl a) = Sum.inl a := rfl
@[simp] lemma eAct_inr (S : SlimData K R P) (q : GadS P) :
    eAct S (Sum.inr q) = Sum.inr (S.ends q.1, q.2) := rfl

variable [DecidableEq K] [DecidableEq R]

/-- Tang's §5–§6 matrix restricted to the slim indices. -/
def M6S (S : SlimData K R P) (E : Matrix K K ℤ) (d : R → K → ℤ) :
    Matrix (I6S K R P) (I6S K R P) ℤ :=
  (M6 E d).submatrix (embS S) (embS S)

/-! ### Clearing the frozen–frozen block with slim gadgets (Lemma A.3) -/

lemma sh_swap {ι : Type*} [DecidableEq ι] {f g : ι} (hfg : f ≠ g) : sh g f = -sh f g := by
  ext x y
  simp only [sh, neg_apply]
  by_cases h1 : x = f ∧ y = g
  · obtain ⟨rfl, rfl⟩ := h1
    simp [hfg, Ne.symm hfg]
  · by_cases h2 : x = g ∧ y = f
    · obtain ⟨rfl, rfl⟩ := h2
      simp [hfg, Ne.symm hfg]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2, neg_zero]

/-- Tang's gadget word `0, 2, 1, 3` on the slim gadget `p`. -/
def slimWord (p : P) : List (P × Fin 4) := [(p, 0), (p, 2), (p, 1), (p, 3)]

omit [DecidableEq K] [DecidableEq R] in
lemma slimWord_map (S : SlimData K R P) {p : P} {f g : Fr K R} (hp : S.ends p = (f, g)) :
    (slimWord p).map (fun w => (gd (S.ends w.1, w.2) : I6 K R)) = (gadWord f g).map gd := by
  simp [slimWord, gadWord, hp]

omit [DecidableEq K] [DecidableEq R] in
lemma slimWord_rev_map (S : SlimData K R P) {p : P} {f g : Fr K R} (hp : S.ends p = (f, g)) :
    (slimWord p).reverse.map (fun w => (gd (S.ends w.1, w.2) : I6 K R)) =
      (gadWord f g).reverse.map gd := by
  rw [List.map_reverse, slimWord_map S hp, List.map_reverse]

/-- **Lemma A.3.** If all slim gadgets are pristine, all frozen–frozen entries are multiples of 8
and every nonzero frozen–frozen entry is covered by a slim pair, then gadget words of slim gadgets
clear the frozen–frozen block. -/
theorem ff_correct_slim [Fintype K] [Fintype R] (S : SlimData K R P)
    {B : Matrix (I6 K R) (I6 K R) ℤ} (hB : GIsSkew B) (hpr : ∀ p, GadPristine B (S.ends p))
    (h8 : ∀ f g, 8 ∣ B (Sum.inr f) (Sum.inr g))
    (hcov : ∀ f g, B (Sum.inr f) (Sum.inr g) ≠ 0 → ∃ p, S.ends p = (f, g) ∨ S.ends p = (g, f)) :
    ∃ W : List (P × Fin 4), gmutateSeq (W.map fun w => gd (S.ends w.1, w.2)) B = zeroFF B := by
  induction hn : ffMass B using Nat.strong_induction_on generalizing B with
  | _ n ih =>
  by_cases hz : ∀ f g, B (Sum.inr f) (Sum.inr g) = 0
  · refine ⟨[], ?_⟩
    ext x y
    rcases x with x | h <;> rcases y with y | h' <;> simp [hz]
  · obtain ⟨f, hf⟩ := not_forall.1 hz
    obtain ⟨g, hfg0⟩ := not_forall.1 hf
    have hfg : f ≠ g := by rintro rfl; exact hfg0 (hB.diag _)
    have hne : (Sum.inr f : I6 K R) ≠ Sum.inr g := by simpa using hfg
    obtain ⟨p, hp⟩ := hcov f g hfg0
    obtain ⟨c, W₀, hW₀, hc⟩ : ∃ (c : ℤ) (W₀ : List (P × Fin 4)),
        gmutateSeq (W₀.map fun w => gd (S.ends w.1, w.2)) B = B + c • sh (Sum.inr f) (Sum.inr g) ∧
        ((B (Sum.inr f) (Sum.inr g) < 0 ∧ c = 8) ∨ (0 < B (Sum.inr f) (Sum.inr g) ∧ c = -8)) := by
      rcases hp with hp | hp
      · have hpr' : GadPristine B (f, g) := hp ▸ hpr p
        rcases lt_or_gt_of_ne hfg0 with hneg | hpos
        · refine ⟨8, slimWord p, ?_, Or.inl ⟨hneg, rfl⟩⟩
          rw [slimWord_map S hp]
          exact gmutateSeq_gadWord hB hfg hpr'
        · refine ⟨-8, (slimWord p).reverse, ?_, Or.inr ⟨hpos, rfl⟩⟩
          rw [slimWord_rev_map S hp, gmutateSeq_gadWord_rev hB hfg hpr']
          ext x y; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
      · have hpr' : GadPristine B (g, f) := hp ▸ hpr p
        have hsw : sh (Sum.inr g : I6 K R) (Sum.inr f) = -sh (Sum.inr f) (Sum.inr g) := sh_swap hne
        rcases lt_or_gt_of_ne hfg0 with hneg | hpos
        · refine ⟨8, (slimWord p).reverse, ?_, Or.inl ⟨hneg, rfl⟩⟩
          rw [slimWord_rev_map S hp, gmutateSeq_gadWord_rev hB (Ne.symm hfg) hpr', hsw]
          ext x y; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, neg_apply]; ring
        · refine ⟨-8, slimWord p, ?_, Or.inr ⟨hpos, rfl⟩⟩
          rw [slimWord_map S hp, gmutateSeq_gadWord hB (Ne.symm hfg) hpr', hsw]
          ext x y; simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]; ring
    have hc8 : (8 : ℤ) ∣ c := by rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
    have hlt := ffMass_add_sh_lt hB hfg (h8 f g) hc
    rw [hn] at hlt
    set B' : Matrix (I6 K R) (I6 K R) ℤ := B + c • sh (Sum.inr f) (Sum.inr g) with hB'
    have hcov' : ∀ f' g', B' (Sum.inr f') (Sum.inr g') ≠ 0 →
        ∃ p, S.ends p = (f', g') ∨ S.ends p = (g', f') := by
      intro f' g' h'
      by_cases h0 : B (Sum.inr f') (Sum.inr g') = 0
      · have hs : sh (Sum.inr f : I6 K R) (Sum.inr g) (Sum.inr f') (Sum.inr g') ≠ 0 := by
          intro hs; apply h'
          rw [hB', add_apply, smul_apply, smul_eq_mul, h0, hs, mul_zero, add_zero]
        simp only [sh, Sum.inr.injEq] at hs
        split_ifs at hs with h1 h2
        · obtain ⟨rfl, rfl⟩ := h1; exact ⟨p, hp⟩
        · obtain ⟨rfl, rfl⟩ := h2; exact ⟨p, hp.symm⟩
        · exact absurd rfl hs
      · exact hcov f' g' h0
    obtain ⟨W', hW'⟩ := ih _ hlt (hB.add_sh hne c) (fun q => (hpr q).add_sh f g c)
      (fun f' g' => by
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact dvd_add (h8 f' g') (Dvd.dvd.mul_right hc8 _)) hcov' rfl
    refine ⟨W₀ ++ W', ?_⟩
    rw [List.map_append, gmutateSeq_append, hW₀, hW', zeroFF_add_sh]

/-! ### The (⟸) direction -/

/-- The closing computation of §6, (⟸): a matrix with Shape `σ, Y`, pristine gadgets and a cleared
frozen–frozen block is `M6 E Y` relabelled by `σ` on the main component. -/
lemma zeroFF_shape {E : Matrix K K ℤ} {Y : R → K → ℤ} {B₁ : Matrix (I6 K R) (I6 K R) ℤ}
    {σ : Equiv.Perm (Kp K)} (hB₁ : GIsSkew B₁) (hsh : Shape E B₁ σ Y)
    (hpr : ∀ p, GadPristine B₁ p) :
    zeroFF B₁ = grelabel ((σ.sumCongr 1).sumCongr 1) (M6 E Y) := by
  ext x y
  rcases x with (a | g) | h <;> rcases y with (b | g') | h'
  · simp [hsh.kk]
  · simp [(hsh.gad a g').1]
  · rw [zeroFF_inl, hB₁]
    cases h' with
    | inl s => simp [hsh.mark]
    | inr c => simp [hsh.data]
  · simp [(hsh.gad b g).2]
  · simp only [zeroFF_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g.1).row g.2, M6_gd_row]
  · simp only [zeroFF_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g.1).row g.2, M6_gd_row]
  · cases h with
    | inl s => simp [hsh.mark]
    | inr c => simp [hsh.data]
  · simp only [zeroFF_inr_inl, grelabel_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.Perm.coe_one, id_eq]
    rw [(hpr g'.1).col g'.2, M6_gd_col]
  · simp

omit [DecidableEq K] [DecidableEq R] in
/-- The relabelling `σ` on the main component commutes with `embS`. -/
lemma embS_relabel (S : SlimData K R P) (σ : Equiv.Perm (Kp K)) (x : I6S K R P) :
    ((σ.sumCongr 1 : Equiv.Perm (Act K R)).sumCongr 1) (embS S x) =
      embS S (((σ.sumCongr 1 : Equiv.Perm (ActS K P)).sumCongr 1) x) := by
  rcases x with (a | ⟨p, i⟩) | f <;> rfl

/-- **Theorem A, (⟸).** A row orbit is realised in the slim matrix: pair moves on the main
component, then gadget words of slim gadgets only. -/
theorem mutEquivFixS_of_rowOrbit [Fintype K] [Fintype R] [DecidableEq P] (S : SlimData K R P)
    {E : Matrix K K ℤ} (hE : EHyp E) {X Y : R → K → ℤ} (h : RowOrbit (Dof E) X Y) :
    MutEquivFixG (M6S S E X) (M6S S E Y) := by
  obtain ⟨ks, σ, hsh, hmm⟩ := reach5MM_of_rowOrbit hE.skew h
  set B₁ := gmutateSeq (ks.map (kp (R := R))) (M6 E X) with hB₁def
  have hB₁ : GIsSkew B₁ := (M6_skew hE.skew X).gmutateSeq _
  have hpr : ∀ p, GadPristine B₁ p := fun p => (gadPristine_M6 E X p).gmutateSeq_kp ks
  have h8 : ∀ f g, 8 ∣ B₁ (Sum.inr f) (Sum.inr g) :=
    fun f g => dvd_trans (by norm_num) (ff_mod16 E X ks f g)
  have hcov : ∀ f g, B₁ (Sum.inr f) (Sum.inr g) ≠ 0 →
      ∃ p, S.ends p = (f, g) ∨ S.ends p = (g, f) := by
    intro f g hfg0
    have hfg : f ≠ g := by rintro rfl; exact hfg0 (hB₁.diag _)
    refine S.cover f g hfg ?_
    rintro ⟨hf, hg⟩
    cases f with
    | inl s =>
      cases g with
      | inl s' => exact hfg0 (hmm s s')
      | inr _ => simp at hg
    | inr _ => simp at hf
  obtain ⟨W, hW⟩ := ff_correct_slim S hB₁ (fun p => hpr _) h8 hcov
  -- the word, as slim letters
  set L : List (I6S K R P) := ks.map (fun a => Sum.inl (Sum.inl a)) ++
    W.map (fun w => Sum.inl (Sum.inr w)) with hL
  have hLmap : L.map (embS S) = ks.map (kp (R := R)) ++ W.map (fun w => gd (S.ends w.1, w.2)) := by
    simp [hL, Function.comp_def]
  have hfull : gmutateSeq (L.map (embS S)) (M6 E X) =
      grelabel ((σ.sumCongr 1).sumCongr 1) (M6 E Y) := by
    rw [hLmap, gmutateSeq_append, ← hB₁def, hW]
    exact zeroFF_shape hB₁ hsh hpr
  refine ⟨ks.map Sum.inl ++ W.map Sum.inr, σ.sumCongr 1, ?_⟩
  have hmap : (ks.map Sum.inl ++ W.map Sum.inr).map (Sum.inl : ActS K P → I6S K R P) = L := by
    simp [hL, Function.comp_def]
  rw [hmap]
  ext x y
  have h1 := congrFun (congrFun (gmutateSeq_submatrix (embS S) L (M6 E X)) x) y
  rw [hfull] at h1
  show gmutateSeq L ((M6 E X).submatrix (embS S) (embS S)) x y = _
  rw [← h1]
  simp only [submatrix_apply, grelabel_apply]
  rw [embS_relabel, embS_relabel]
  rfl

end Tang

/-
Axiom check (`lean/scratch-SA/AxiomsA3.lean`, 2026-11-30): `ff_correct_slim`, `zeroFF_shape`,
`mutEquivFixS_of_rowOrbit` depend on [propext, Classical.choice, Quot.sound]; `embS` on [propext];
`M6S` on [propext, Quot.sound].
-/
