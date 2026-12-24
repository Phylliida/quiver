import QuiverMutation.SimpleDesc.EvictIncFold
import QuiverMutation.SimpleDesc.EvictIncPay

/-!
# LEVICT §7, Lemma 7.6(a), (b): consecutive incidences

For a fold item `R = (τ, α)` of the run (`R ∈ FIs`): its component `fK R`, marks `fd R`, level `fL R` and the
**recorded value** `fnu R = h(ξ)(8m + L)` (the null deficit just after the fold, `fnu_eq`). With `σ = R`,
`σ' = R'` later on the same slot, `fK R` surviving up to `R'.1` and `i ∈ fK R ∩ fK R'`:
* (a) `fnu R' ≤ fnu R`;
* (b) if `fK R' ≠ fK R`, then `64·fnu R' < 9·fnu R`.
(`consec_ab`, from `FoldW.deficit` and `fold_large`: `σ'` fires more than `64 m' L'` at a label of `fK R' ∖ fK R`
adjacent to `fK R`, which pays at least that much.)
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite Affine EvictInc

variable {n : ℕ}

set_option linter.unusedSectionVars false

/-! ### Fold data -/

/-- The residents and growth vector after the pruning of the selection step from `s`. -/
def fAb (c : Ctx n) (F : EvFuel) (s : St n) : Finset (Fin n) × Vec n :=
  match prune c F (entOf c s) F.prune s.A with
  | .ok A b _ => (A, b)
  | .oof => (∅, 0)

lemma IsFold.fAb {c : Ctx n} {F : EvFuel} {s : St n} {A : Finset (Fin n)} {b W' : Vec n}
    (h : IsFold c F s A b W') : fAb c F s = (A, b) := by
  obtain ⟨evs, hp⟩ := h.pr
  unfold Evict.fAb; rw [hp]

lemma fold_unique {c : Ctx n} {F : EvFuel} {α : ℕ} {A : Finset (Fin n)} {b W' : Vec n}
    (h : IsFold c F (c.esq F α) A b W') :
    IsFold c F (c.esq F α) (fAb c F (c.esq F α)).1 (fAb c F (c.esq F α)).2 (c.ewsq F (α + 1)) := by
  rw [h.fAb, show c.ewsq F (α + 1) = W' from h.esq_succ]; exact h

variable [NeZero n]

/-- The component of the fold item `R`. -/
def fK (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Finset (Fin n) :=
  fC (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2) (fAb (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)).1

/-- The marks of the fold item `R`. -/
def fd (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Vec n :=
  Ctx.marks (fK F s R) (fAb (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)).2

/-- The level of the fold item `R`. -/
def fL (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : ℤ :=
  (ectxAt F s R.1).lev (fK F s R) (fd F s R) (fW1 (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2))

/-- **The recorded value** of the fold item `R`: the null deficit just after the fold. -/
def fnu (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : ℤ :=
  VtN (ectxAt F s R.1) (fK F s R) (fd F s R) ((ectxAt F s R.1).ewsq F (R.2 + 1))

lemma fis_fold {F : EvFuel} {s : OSt n} {B : ℕ} {R : ℕ × ℕ} (hR : R ∈ FIs F s B) :
    IsFold (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)
      (fAb (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)).1
      (fAb (ectxAt F s R.1) F ((ectxAt F s R.1).esq F R.2)).2 ((ectxAt F s R.1).ewsq F (R.2 + 1)) ∧
    finc F s R = (fK F s R).card ∧ R.2 < (ectxAt F s R.1).nadm F := by
  obtain ⟨⟨-, hα⟩, -, hpos⟩ := mem_FIs.1 hR
  obtain ⟨A, b, W', hf, he⟩ := incN_pos hpos
  have hf' := fold_unique hf
  refine ⟨hf', ?_, hf.lt_nadm hα⟩
  unfold finc fK; rw [he, hf.fAb]

/-! ### Local facts of one fold -/

section Local

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- The fold component is a null witness (and affine). -/
theorem fold_nullW {F : EvFuel} {s : St n} (hI : CI U Mt c s) {A : Finset (Fin n)} {b W' : Vec n}
    (hf : IsFold c F s A b W') :
    NullW c (fC c s A) (Ctx.marks (fC c s A) b) ∧ AffData (GJ c (fC c s A)) (fun a => Ctx.marks (fC c s A) b a) ∧
      (∀ l, l ∉ fC c s A → W' l = fW1 c s l) := by
  classical
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨evs, hp⟩ := hf.pr
  have hxS : c.inS (entOf c s) := (entrant_spec c s.A (snapOf c s) (srvOf s) s.W hf.ex).1
  have hgi : GI c (insert (entOf c s) A) b := (prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp).2
  have hj : entOf c s ∈ insert (entOf c s) A := mem_insert_self _ _
  have hCA : fC c s A ⊆ insert (entOf c s) A := Phase.comp_subset _ _ hj
  have hAS := hgi.ok.inS
  have hob := hcO.obtA hAS
  have hM := gcm_gcmOn c.gsym (fun l _ => hcO.diag l) hob
  have hAB : AffB (gcmOn c.G (insert (entOf c s) A)) (fC c s A) (Ctx.marks (fC c s A) b) :=
    affine_marks c.gsym hcO.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj hf.aff
  have hAD : AffData (GJ c (fC c s A)) (fun a => Ctx.marks (fC c s A) b a) := affData_of_affB hcO hCA hAS hAB
  have hCne : (fC c s A).Nonempty := ⟨_, Phase.self_mem_comp _ _ _⟩
  have h6 := (AffClass.affB_bound hM hAB hCne).2
  obtain ⟨-, hoff⟩ := fold_endTot hU hF hc hgi.ok hj hf.aff hf.lev hf.corr
  refine ⟨⟨fun a ha => hAS a (hCA ha), fun a ha => hAD.pos ⟨a, ha⟩, fun a _ => h6 a, fun b' hb' => ?_, hCne⟩,
    hAD, hoff⟩
  have := hAD.null ⟨b', hb'⟩
  unfold GJ at this
  rw [← Finset.sum_coe_sort (fC c s A)]
  rw [← this]
  exact sum_congr rfl fun a _ => by rw [c.gsym]; ring

/-- The score just after the fold is `−L`. -/
theorem fold_score {F : EvFuel} {s : St n} (hI : CI U Mt c s) {A : Finset (Fin n)} {b W' : Vec n}
    (hf : IsFold c F s A b W') :
    score c (fC c s A) (Ctx.marks (fC c s A) b) W' = -c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) := by
  obtain ⟨hN, -, hoff⟩ := fold_nullW hU hF hc hI hf
  rw [score_add_null (W := fW1 c s)]
  have h0 : ∑ l, (W' l - fW1 c s l) * nb c (fC c s A) (Ctx.marks (fC c s A) b) l = 0 :=
    sum_eq_zero fun l _ => by
      by_cases hl : l ∈ fC c s A
      · simp [nb, hN.null l hl]
      · rw [hoff l hl, sub_self, zero_mul]
  rw [h0, add_zero]
  unfold score Ctx.lev; ring

end Local

/-! ### Affine blocks: uniqueness of marks, no affine proper subset, a crossing edge -/

section Blocks

variable {C : Finset (Fin n)} {G G' : Matrix C C ℤ}

/-- Two primitive null vectors (each with an entry `1`) of the same affine block coincide. -/
lemma marks_unique {δ₁ δ₂ : C → ℤ} (h₁ : AffData G δ₁) (h₂ : AffData G' δ₂) (hGG : G = G')
    (o₁ : C) (ho₁ : δ₁ o₁ = 1) (o₂ : C) (ho₂ : δ₂ o₂ = 1) : δ₁ = δ₂ := by
  subst hGG
  -- `x = δ₂ − δ₂(o₁) δ₁` is a null vector vanishing at `o₁`
  set x : C → ℤ := δ₂ - δ₂ o₁ • δ₁
  have hQ : Q G x x = 0 := by
    have e1 : Q G x x = Q G δ₂ δ₂ - 2 * δ₂ o₁ * Q G δ₁ δ₂ + δ₂ o₁ ^ 2 * Q G δ₁ δ₁ := by
      simp only [x]; rw [Q_sub_self h₁.gcm]; simp only [Q_smul_left, Q_smul_right]
      rw [Q_symm h₁.gcm δ₂ δ₁]; ring
    rw [e1, Q_delta_left h₂, Q_delta_left h₁, Q_delta_right h₁]; ring
  have hx : x = 0 := by
    by_contra hne
    have := h₁.proper x hne ⟨o₁, by simp [x, ho₁]⟩
    omega
  have hd : δ₂ = δ₂ o₁ • δ₁ := by rw [← sub_eq_zero]; exact hx
  have h1 : δ₂ o₁ * δ₁ o₂ = 1 := by have := congr_fun hd o₂; simp at this; rw [← this, ho₂]
  have hp1 := h₂.pos o₁; have hp2 := h₁.pos o₂
  have : δ₂ o₁ = 1 := by nlinarith
  rw [hd, this, one_smul]

end Blocks

/-- Sums over a sub-block. -/
lemma sum_sub_block {R : Type*} [AddCommMonoid R] {C₀ C₁ : Finset (Fin n)} (hsub : C₁ ⊆ C₀) (f : Fin n → R) :
    ∑ b : C₀, (if (b : Fin n) ∈ C₁ then f b else 0) = ∑ b : C₁, f b := by
  classical
  rw [Finset.sum_coe_sort C₀ (fun b => if b ∈ C₁ then f b else 0), Finset.sum_coe_sort C₁ f, ← sum_filter]
  congr 1; ext b; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩

/-- An affine block contains no nonempty affine proper subset (in the same Gram matrix). -/
lemma aff_not_sub {G : Mat n} {C₀ C₁ : Finset (Fin n)} {δ₀ δ₁ : Vec n}
    (h₀ : AffData (fun a b : C₀ => G a b) (fun a => δ₀ a)) (h₁ : AffData (fun a b : C₁ => G a b) (fun a => δ₁ a))
    (hsub : C₁ ⊆ C₀) (hne1 : C₁.Nonempty) : C₁ = C₀ := by
  classical
  by_contra hne
  obtain ⟨v, hv0, hv1⟩ : ∃ v ∈ C₀, v ∉ C₁ := by
    by_contra h; push Not at h; exact hne (Subset.antisymm hsub h)
  set x : C₀ → ℤ := fun a => if (a : Fin n) ∈ C₁ then δ₁ a else 0
  have hxne : x ≠ 0 := by
    obtain ⟨u, hu⟩ := hne1
    intro h0
    have := congr_fun h0 ⟨u, hsub hu⟩
    simp only [x, if_pos hu, Pi.zero_apply] at this
    have := h₁.pos ⟨u, hu⟩; simp only at this; omega
  have hQ : Q (fun a b : C₀ => G a b) x x = 0 := by
    unfold Q
    have e : ∀ a : C₀, ∑ b : C₀, x a * G a b * x b =
        if (a : Fin n) ∈ C₁ then δ₁ a * ∑ b : C₁, G a b * δ₁ b else 0 := fun a => by
      by_cases ha : (a : Fin n) ∈ C₁
      · rw [if_pos ha, Finset.mul_sum, ← sum_sub_block hsub (fun b => δ₁ a * (G a b * δ₁ b))]
        refine sum_congr rfl fun b _ => ?_
        simp only [x, if_pos ha]; split_ifs <;> ring
      · rw [if_neg ha]; exact sum_eq_zero fun b _ => by simp [x, ha]
    rw [sum_congr rfl fun a _ => e a, sum_sub_block hsub (fun a => δ₁ a * ∑ b : C₁, G a b * δ₁ b)]
    exact sum_eq_zero fun a _ => by
      have := h₁.null a; simp only at this; rw [this, mul_zero]
  have := h₀.proper x hxne ⟨⟨v, hv0⟩, by simp [x, hv1]⟩
  omega

/-- **A cut of an affine block has an edge.** -/
lemma aff_cut {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {δ : ι → ℤ} (hA : AffData A δ)
    (X : Finset ι) (hX : X.Nonempty) {v : ι} (hv : v ∉ X) : ∃ a ∈ X, ∃ b, b ∉ X ∧ A a b ≠ 0 := by
  classical
  by_contra hno
  push Not at hno
  set x : ι → ℤ := fun i => if i ∈ X then δ i else 0
  have hAx : ∀ i ∈ X, ∑ j, A i j * x j = 0 := by
    intro i hi
    rw [← hA.null i]
    refine sum_congr rfl fun j _ => ?_
    simp only [x]
    split_ifs with hj
    · rfl
    · rw [hno i hi j hj]; simp
  have hQ : Q A x x = 0 := by
    unfold Q
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ X
    · rw [show ∑ j, x i * A i j * x j = x i * ∑ j, A i j * x j by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring,
        hAx i hi, mul_zero]
    · simp [x, hi]
  obtain ⟨u, hu⟩ := hX
  have hne : x ≠ 0 := fun h => by
    have := congr_fun h u
    simp only [x, if_pos hu, Pi.zero_apply] at this
    exact (hA.pos u).ne' this
  have := hA.proper x hne ⟨v, by simp [x, hv]⟩
  omega

/-! ### Lemma 7.6(a), (b) on the run -/

section Consec

variable {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ}

/-- The local data of a fold item. -/
lemma fis_local (hr : ERunOK U h₀ P F s) {R : ℕ × ℕ} (hR : R ∈ FIs F s B) :
    FoldW F s R.1 (R.2 + 1) (fK F s R) (fd F s R) ∧
    AffData (GJ (ectxAt F s R.1) (fK F s R)) (fun a => fd F s R a) ∧
    (∃ o ∈ fK F s R, fd F s R o = 1) ∧
    fnu F s R = (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) * (8 * (fK F s R).card + fL F s R) ∧
    0 < (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) ∧ 0 < fL F s R ∧
    (∀ a ∈ fK F s R, 64 * ((fK F s R).card : ℝ) * (fL F s R : ℝ) <
      ((ectxAt F s R.1).ewsq F (R.2 + 1) a - (ectxAt F s R.1).ewsq F R.2 a : ℤ)) ∧
    (∀ a ∈ fK F s R, (ectxAt F s R.1).inS a) := by
  obtain ⟨-, hC, -⟩ := mem_FIs.1 hR
  obtain ⟨hf, -, hlt⟩ := fis_fold hR
  obtain ⟨x₀, hc, hF, hcall⟩ := ecallAt_data hr hC
  have hI := ci_esq hr.hU hF hc hcall R.2 hlt.le
  obtain ⟨hN, hAD, -⟩ := fold_nullW hr.hU hF hc hI hf
  have hsc := fold_score hr.hU hF hc hI hf
  have hcO := ctxOK_of_frame hr.hU hF hc
  have hbig := ewsq_big hr.hU hF hc hcall (show R.2 + 1 ≤ (ectxAt F s R.1).nadm F from hlt)
  have hlarge := fold_large hr.hU hF hc hI hf
  obtain ⟨hAD', ho, hdo⟩ := fold_aff hr.hU hF hc
    ((prune_ok hcO F (entrant_spec _ _ _ _ _ hf.ex).1 F.prune _ hI.bi.inS _ _ _ hf.pr.choose_spec).2)
    (mem_insert_self _ _) hf.aff
  have hpx := (entrant_spec (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2).A
    (snapOf (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2)) (srvOf ((ectxAt F s R.1).esq F R.2))
    ((ectxAt F s R.1).esq F R.2).W hf.ex).2
  refine ⟨⟨hC, Nat.succ_le_of_lt hlt, hN⟩, hAD, ⟨_, ho, hdo⟩, ?_, by have := hcO.Hpos; omega, hf.lev,
    fun a ha => ?_, hN.inS⟩
  · unfold fnu VtN
    change (ectxAt F s R.1).ht ((ectxAt F s R.1).ewsq F (R.2 + 1)) *
      (8 * ((fK F s R).card : ℤ) - score (ectxAt F s R.1) (fK F s R) (fd F s R)
        ((ectxAt F s R.1).ewsq F (R.2 + 1))) = _
    have hsc' : score (ectxAt F s R.1) (fK F s R) (fd F s R) ((ectxAt F s R.1).ewsq F (R.2 + 1)) = -fL F s R := hsc
    rw [hsc']; ring
  · have h1 := hlarge a ha
    have h2 := fire_ge (c := ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2).W hpx a
    have h3 : ((((ectxAt F s R.1).ewsq F (R.2 + 1) a - fW1 (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2) a : ℤ)) : ℝ) ≤
        (((ectxAt F s R.1).ewsq F (R.2 + 1) a - (ectxAt F s R.1).ewsq F R.2 a : ℤ) : ℝ) := by
      have : (ectxAt F s R.1).ewsq F R.2 a = ((ectxAt F s R.1).esq F R.2).W a := rfl
      have h4 : (ectxAt F s R.1).ewsq F R.2 a ≤ fW1 (ectxAt F s R.1) ((ectxAt F s R.1).esq F R.2) a := by
        rw [this]; exact h2
      exact_mod_cast (by omega)
    exact lt_of_lt_of_le h1 h3

/-- **Lemma 7.6(a), (b)**: consecutive fold items on one slot, the earlier surviving, sharing a label. -/
theorem consec_ab (hr : ERunOK U h₀ P F s) {R R' : ℕ × ℕ} (hR : R ∈ FIs F s B) (hR' : R' ∈ FIs F s B)
    (hy : (ectxAt F s R'.1).y = (ectxAt F s R.1).y) (hlex : R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 < R'.2))
    (hs : ESurv F s (ectxAt F s R.1).y (fK F s R) R.1 R'.1) {i : Fin n} (hi : i ∈ fK F s R)
    (hi' : i ∈ fK F s R') :
    fnu F s R' ≤ fnu F s R ∧ (fK F s R' ≠ fK F s R → 64 * fnu F s R' < 9 * fnu F s R) := by
  classical
  obtain ⟨hw, hAD, ⟨o, ho, hdo⟩, hnu, hht, hL, hlg, hKS⟩ := fis_local hr hR
  obtain ⟨hw', hAD', ⟨o', ho', hdo'⟩, hnu', hht', hL', hlg', hKS'⟩ := fis_local hr hR'
  have hle1 : R.1 ≤ R'.1 := by omega
  obtain ⟨hdef1, hdef2⟩ := hw.deficit hr hw'.call hy hw'.le hs
    (by rcases hlex with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩)
  obtain ⟨hN', -, -⟩ := hw.at_call hr hle1 hs hy
  have hf' := hw.call_facts hr hle1 hs hw'.call hy
  have hpay0 : ∀ φ ∈ Ico (if R.1 = R'.1 then R.2 + 1 else 0) (R'.2 + 1),
      0 ≤ payN F s (fK F s R) (fd F s R) R'.1 φ :=
    fun φ hφ => hf'.2.2.1 φ (by simp only [mem_Ico] at hφ; have := hw'.le; omega)
  have hφs : (if R.1 = R'.1 then R.2 + 1 else 0) ≤ R'.2 := by
    split_ifs with h
    · rcases hlex with h' | ⟨-, h'⟩ <;> omega
    · omega
  have hpayk : payN F s (fK F s R) (fd F s R) R'.1 R'.2 ≤
      ∑ φ ∈ Ico (if R.1 = R'.1 then R.2 + 1 else 0) (R'.2 + 1), payN F s (fK F s R) (fd F s R) R'.1 φ :=
    single_le_sum hpay0 (by simp only [mem_Ico]; omega)
  have hsum0 := sum_nonneg hpay0
  have hfnu : fnu F s R = VtN (ectxAt F s R.1) (fK F s R) (fd F s R) ((ectxAt F s R.1).ewsq F (R.2 + 1)) := rfl
  -- the Gram matrix on the block `fK R` is unchanged
  have htr := hw.transfer hr hle1 hs
  have hGeq : ∀ a ∈ fK F s R, ∀ b ∈ fK F s R, (ectxAt F s R'.1).G a b = (ectxAt F s R.1).G a b :=
    fun a ha b hb => by rw [G_bil (hr.finv R'.1), G_bil (hr.finv R.1), (htr a ha).1, (htr b hb).1]
  -- (b)
  have hb : fK F s R' ≠ fK F s R → 64 * fnu F s R' < 9 * fnu F s R := by
    intro hK
    have hAD0 : AffData (fun a b : fK F s R => (ectxAt F s R'.1).G a b) (fun a => fd F s R a) := by
      have e : (fun a b : fK F s R => (ectxAt F s R'.1).G a b) = GJ (ectxAt F s R.1) (fK F s R) := by
        funext a b; exact hGeq a a.2 b b.2
      rw [e]; exact hAD
    have hnsub : ¬ fK F s R' ⊆ fK F s R := fun hsub => hK (aff_not_sub hAD0 hAD' hsub ⟨i, hi'⟩)
    obtain ⟨v, hv', hv⟩ : ∃ v ∈ fK F s R', v ∉ fK F s R := by
      by_contra h; push Not at h; exact hnsub h
    obtain ⟨a, haX, b, hbX, hab⟩ := aff_cut hAD' ((univ : Finset (fK F s R')).filter (fun a => (a : Fin n) ∈ fK F s R))
      ⟨⟨i, hi'⟩, by simp [hi]⟩ (v := ⟨v, hv'⟩) (by simp [hv])
    simp only [mem_filter, mem_univ, true_and] at haX hbX
    obtain ⟨x₁, hc₁, hF₁, hcall₁⟩ := ecallAt_data hr hw'.call
    have hcO₁ := ctxOK_of_frame hr.hU hF₁ hc₁
    have hnb := nb_one hcO₁ hN' (hKS' b b.2) hbX haX hab
    set c' := ectxAt F s R'.1
    set W₂ := c'.ewsq F (R'.2 + 1)
    set W₁ := c'.ewsq F R'.2
    have hNle : R'.2 + 1 ≤ c'.nadm F := hw'.le
    have hmono : ∀ l, W₁ l ≤ W₂ l := ewsq_mono hr.hU hF₁ hc₁ hcall₁ (Nat.le_succ R'.2) hNle
    have hterm : ∀ l ∈ univ, 0 ≤ (W₂ l - W₁ l) * nb c' (fK F s R) (fd F s R) l := fun l _ => by
      by_cases h0 : W₂ l = W₁ l
      · rw [h0, sub_self, zero_mul]
      · have hl : c'.inS l := by
          by_cases hz : W₂ l = 0
          · exact ewsq_supp hr.hU hF₁ hc₁ hcall₁ (Nat.le_of_succ_le hNle) l (by rw [hz] at h0; exact Ne.symm h0)
          · exact ewsq_supp hr.hU hF₁ hc₁ hcall₁ hNle l hz
        exact mul_nonneg (by have := hmono l; omega) (nb_nonneg hcO₁ hN' hl)
    have hsingle : (W₂ b - W₁ b) * nb c' (fK F s R) (fd F s R) b ≤
        ∑ l, (W₂ l - W₁ l) * nb c' (fK F s R) (fd F s R) l := single_le_sum hterm (mem_univ _)
    have hbig : 64 * ((fK F s R').card : ℤ) * fL F s R' < W₂ b - W₁ b := by
      have := hlg' b b.2; exact_mod_cast this
    have hpayb : c'.ht W₂ * (64 * ((fK F s R').card : ℤ) * fL F s R' + 1) ≤ payN F s (fK F s R) (fd F s R) R'.1 R'.2 := by
      show c'.ht W₂ * _ ≤ c'.ht W₂ * ∑ l, (W₂ l - W₁ l) * nb c' (fK F s R) (fd F s R) l
      apply mul_le_mul_of_nonneg_left _ hht'.le
      have : W₂ b - W₁ b ≤ (W₂ b - W₁ b) * nb c' (fK F s R) (fd F s R) b := by
        have := hmono b; nlinarith
      omega
    have hm1 : (1 : ℤ) ≤ (fK F s R').card := by exact_mod_cast (Finset.card_pos.2 ⟨i, hi'⟩)
    have h9 : 8 * ((fK F s R').card : ℤ) + fL F s R' ≤ 9 * (fK F s R').card * fL F s R' := by nlinarith
    rw [hnu']
    have hV1 : VtN c' (fK F s R) (fd F s R) W₂ + payN F s (fK F s R) (fd F s R) R'.1 R'.2 ≤ fnu F s R := by
      rw [hfnu]; linarith
    nlinarith
  refine ⟨?_, hb⟩
  by_cases hK : fK F s R' = fK F s R
  · have hd : fd F s R' = fd F s R := by
      have hGJ : GJ (ectxAt F s R'.1) (fK F s R) = GJ (ectxAt F s R.1) (fK F s R) := by
        funext a b; exact hGeq a a.2 b b.2
      have hAD'' : AffData (GJ (ectxAt F s R'.1) (fK F s R)) (fun a => fd F s R' a) := by
        have := hAD'; rw [hK] at this; exact this
      have hm := marks_unique hAD hAD'' hGJ.symm ⟨o, ho⟩ hdo ⟨o', hK ▸ ho'⟩ hdo'
      funext l
      by_cases hl : l ∈ fK F s R
      · exact (congr_fun hm ⟨l, hl⟩).symm
      · unfold fd Ctx.marks; rw [if_neg hl, if_neg (hK ▸ hl)]
    have : fnu F s R' = VtN (ectxAt F s R'.1) (fK F s R) (fd F s R) ((ectxAt F s R'.1).ewsq F (R'.2 + 1)) := by
      unfold fnu; rw [hK, hd]
    rw [this, hfnu]
    linarith
  · have h1 := hb hK
    have h2 : 0 < fnu F s R' := by
      rw [hnu']
      have : (0 : ℤ) ≤ ((fK F s R').card : ℤ) := Nat.cast_nonneg _
      exact mul_pos hht' (by linarith)
    omega

end Consec

end QuiverMutation.SimpleDesc.Evict
