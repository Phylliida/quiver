import QuiverMutation.TangNP.Basic

/-!
# Growth away from the cubes: the multipartite fork argument (Tang §9)

Tang (hexagon:2611.00163), §9, "Growth away from the control and output cubes" (a multipartite version
of the growth argument for forks, Warkentin §2). Vertices are partitioned into independent classes,
pairwise adjacent with weight `≥ 2`; one class is split into the return set `D ≠ ∅` and the unused part
`U`; the other classes are ordered `O₁,…,O_s, U, I₁,…,I_t` and arrows point forward, except that `D`
points to every `O_j` and receives from every `I_j`; and the cross inequality
`w(o→i) > w(d→o), w(i→d)` holds.

We encode a growth form by levels `ℓ : V → ℤ` and three numbers `μ < υ`, `τ`:
`D = ℓ⁻¹(μ)` (the minimal level), `U = ℓ⁻¹(υ)`, the `O`-classes are the levels in `(μ, υ)`, the
`I`-classes the levels above `υ`; `τ` bounds all levels. (Cyclically, `D` sits between `I_t` and `O₁`.)

* `GF P ℓ μ υ τ`: the growth form.
* `GF.gmutate_U`, `GF.gmutate_O`, `GF.gmutate_I`: a mutation outside `D` preserves the form (with the
  explicit new levels of Tang's proof: the mutated vertex becomes the new return set, the old `D` an
  ordered class, the rest of its class the new `U`) and weakly increases all absolute entries.
-/

namespace TangNP

open QuiverMutation Matrix Tang

/-! ### The correction term by signs -/

lemma corr_of_nonneg_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : corr a b = a * b := corr_pp ha hb

lemma corr_of_nonpos_nonpos {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) : corr a b = -(a * b) := by
  have := corr_nn (neg_nonneg.2 ha) (neg_nonneg.2 hb)
  simp only [neg_neg] at this
  rw [this]; ring

lemma corr_of_nonneg_nonpos {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) : corr a b = 0 := by
  have := corr_pn ha (neg_nonneg.2 hb)
  simpa only [neg_neg] using this

lemma corr_of_nonpos_nonneg {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) : corr a b = 0 := by
  have := corr_np (neg_nonneg.2 ha) hb
  simpa only [neg_neg] using this

variable {V : Type*} [DecidableEq V]

/-- **Growth form** (Tang §9) with return set `D = ℓ⁻¹(μ)`, unused part `U = ℓ⁻¹(υ)`, `O`-classes the
levels in `(μ, υ)`, `I`-classes the levels above `υ`. -/
structure GF (P : Matrix V V ℤ) (ℓ : V → ℤ) (μ υ τ : ℤ) : Prop where
  lo : ∀ x, μ ≤ ℓ x
  hi : ∀ x, ℓ x ≤ τ
  μυ : μ < υ
  same : ∀ x y, ℓ x = ℓ y → P x y = 0
  du : ∀ x y, ℓ x = μ → ℓ y = υ → P x y = 0
  fwd : ∀ x y, μ < ℓ x → ℓ x < ℓ y → 2 ≤ P x y
  dO : ∀ d y, ℓ d = μ → μ < ℓ y → ℓ y < υ → 2 ≤ P d y
  Id : ∀ d y, ℓ d = μ → υ < ℓ y → 2 ≤ P y d
  cross : ∀ d o i, ℓ d = μ → μ < ℓ o → ℓ o < υ → υ < ℓ i → P d o < P o i ∧ P i d < P o i

/-- All absolute entries weakly increase. -/
def AbsLe (P P' : Matrix V V ℤ) : Prop := ∀ x y, |P x y| ≤ |P' x y|

lemma AbsLe.refl (P : Matrix V V ℤ) : AbsLe P P := fun _ _ => le_rfl

lemma AbsLe.trans {P P' P'' : Matrix V V ℤ} (h : AbsLe P P') (h' : AbsLe P' P'') : AbsLe P P'' :=
  fun x y => (h x y).trans (h' x y)

lemma AbsLe.smul {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {P P' : Matrix V V ℤ} :
    AbsLe (ε • P) (ε • P') ↔ AbsLe P P' := by
  rcases hε with rfl | rfl <;> simp [AbsLe]

section Growth

variable {P : Matrix V V ℤ} {ℓ : V → ℤ} {μ υ τ : ℤ}

/-- Monotonicity from the sign pattern: if all corrections vanish except on pairs `x ∈ In, y ∈ Out`
(and their reverses), where the old entry is either `≥ 0` or dominated, absolute entries grow. -/
lemma absLe_of_pattern (hP : GIsSkew P) (k : V) (In Out : V → Prop)
    (hin : ∀ x, In x → 0 ≤ P x k) (hout : ∀ y, Out y → 0 ≤ P k y)
    (hclass : ∀ x, x ≠ k → (In x ∧ ¬ Out x ∧ P k x ≤ 0) ∨ (Out x ∧ ¬ In x ∧ P x k ≤ 0) ∨
      (P x k = 0 ∧ P k x = 0))
    (hdom : ∀ x y, x ≠ k → y ≠ k → In x → Out y → |P x y| ≤ P x y + P x k * P k y) :
    AbsLe P (gmutate k P) := by
  intro x y
  by_cases hx : x = k
  · subst hx; simp
  by_cases hy : y = k
  · subst hy; simp
  rw [gmutate_apply_of_ne hx hy]
  have hxk := hP x k
  have hyk := hP y k
  rcases hclass x hx with ⟨hIx, hOx, hkx⟩ | ⟨hOx, hIx, hxk'⟩ | ⟨h1, h2⟩
  · rcases hclass y hy with ⟨hIy, _, hky⟩ | ⟨hOy, _, _⟩ | ⟨h3, h4⟩
    · rw [corr_of_nonneg_nonpos (hin x hIx) hky]; simp
    · have := hdom x y hx hy hIx hOy
      rw [corr_of_nonneg_nonneg (hin x hIx) (hout y hOy)]
      exact this.trans (le_abs_self _)
    · rw [h4]; simp
  · rcases hclass y hy with ⟨hIy, _, hky⟩ | ⟨hOy, _, _⟩ | ⟨h3, h4⟩
    · -- reverse of an (In, Out) pair
      have := hdom y x hy hx hIy hOx
      have e1 : P y x = -P x y := hP x y
      have e2 : P y k = -P k y := hP k y
      have e3 : P k x = -P x k := hxk
      rw [corr_of_nonpos_nonpos hxk' (by linarith [hin y hIy])]
      rw [e1, e2, e3, abs_neg] at this
      calc |P x y| ≤ -P x y + -P k y * -P x k := this
        _ = -(P x y + -(P x k * P k y)) := by ring
        _ ≤ |P x y + -(P x k * P k y)| := neg_le_abs _
    · rw [corr_of_nonpos_nonneg hxk' (hout y hOy)]; simp
    · rw [h4]; simp
  · rw [h1]; simp

/-- **A mutation in `U`** (Tang: "its only directed two-step paths go from an outgoing class to an
incoming class ... the mutated vertex moves from `U` to `D`"). -/
theorem GF.gmutate_U (hP : GIsSkew P) (hG : GF P ℓ μ υ τ) {k : V} (hk : ℓ k = υ) :
    GF (gmutate k P) (fun x => if x = k then μ else ℓ x) μ υ τ ∧ AbsLe P (gmutate k P) := by
  have hdiag : ∀ x, P x x = 0 := hP.diag
  have E : ∀ x y, x ≠ k → y ≠ k → gmutate k P x y = P x y + corr (P x k) (P k y) :=
    fun x y hx hy => gmutate_apply_of_ne hx hy P
  have hIn : ∀ x, μ < ℓ x → ℓ x < υ → 2 ≤ P x k := fun x h1 h2 => hG.fwd x k h1 (by rw [hk]; exact h2)
  have hOut : ∀ y, υ < ℓ y → 2 ≤ P k y := fun y h => hG.fwd k y (by rw [hk]; exact hG.μυ) (by rw [hk]; exact h)
  have hZD : ∀ x, ℓ x = μ → P x k = 0 := fun x h => hG.du x k h hk
  have hZU : ∀ x, ℓ x = υ → P x k = 0 := fun x h => hG.same x k (by rw [h, hk])
  have skw : ∀ x y, P y x = -P x y := fun x y => hP x y
  have hμτ : μ ≤ τ := (hG.lo k).trans (hG.hi k)
  -- the sign of `P x k` by the level of `x`
  have hsgn : ∀ x, x ≠ k → (μ < ℓ x ∧ ℓ x < υ ∧ 2 ≤ P x k) ∨ (υ < ℓ x ∧ 2 ≤ P k x) ∨
      ((ℓ x = μ ∨ ℓ x = υ) ∧ P x k = 0) := by
    intro x _
    rcases lt_trichotomy (ℓ x) υ with h | h | h
    · rcases eq_or_lt_of_le (hG.lo x) with h' | h'
      · exact Or.inr (Or.inr ⟨Or.inl h'.symm, hZD x h'.symm⟩)
      · exact Or.inl ⟨h', h, hIn x h' h⟩
    · exact Or.inr (Or.inr ⟨Or.inr h, hZU x h⟩)
    · exact Or.inr (Or.inl ⟨h, hOut x h⟩)
  have hcorr0 : ∀ x y, x ≠ k → y ≠ k → ℓ x = ℓ y → corr (P x k) (P k y) = 0 := by
    intro x y hx hy hxy
    rcases hsgn x hx with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
    · rw [corr_of_nonneg_nonpos (by linarith) (by rw [← neg_nonneg, ← skw]; linarith [hIn y (hxy ▸ h1) (hxy ▸ h2)])]
    · rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith [hOut y (hxy ▸ h1)])]
    · rw [h3, corr_zero_left]
  have hcorrnn : ∀ x y, x ≠ k → y ≠ k → ℓ x < ℓ y → 0 ≤ corr (P x k) (P k y) := by
    intro x y hx hy hxy
    rcases hsgn x hx with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
    · rcases hsgn y hy with ⟨g1, g2, g3⟩ | ⟨g1, g3⟩ | ⟨_, g3⟩
      · rw [corr_of_nonneg_nonpos (by linarith) (by linarith [skw y k])]
      · rw [corr_of_nonneg_nonneg (by linarith) (by linarith)]; positivity
      · rw [show P k y = 0 by rw [skw y k, g3, neg_zero], corr_zero_right]
    · rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith [hOut y (by linarith)])]
    · rw [h3, corr_zero_left]
  refine ⟨⟨?_, ?_, hG.μυ, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; split_ifs; exacts [le_rfl, hG.lo x]
  · intro x; split_ifs; exacts [hμτ, hG.hi x]
  · intro x y hxy
    by_cases hx : x = k <;> by_cases hy : y = k
    · subst hx hy; simp [hdiag]
    · subst hx; simp only [if_pos rfl, if_neg hy] at hxy
      rw [gmutate_apply_left, skw y, hZD y hxy.symm]; simp
    · subst hy; simp only [if_pos rfl, if_neg hx] at hxy
      rw [gmutate_apply_right, hZD x hxy]; simp
    · simp only [if_neg hx, if_neg hy] at hxy
      rw [E x y hx hy, hG.same x y hxy, hcorr0 x y hx hy hxy, add_zero]
  · intro x y hx hy
    have hyk : y ≠ k := by intro e; subst e; simp at hy; exact absurd hy (ne_of_lt hG.μυ)
    simp only [if_neg hyk] at hy
    by_cases hxk : x = k
    · subst hxk; rw [gmutate_apply_left, skw y, hZU y hy]; simp
    · simp only [if_neg hxk] at hx
      rw [E x y hxk hyk, hG.du x y hx hy, hZD x hx, corr_zero_left, add_zero]
  · intro x y hx hxy
    have hxk : x ≠ k := by intro e; subst e; simp at hx
    have hyk : y ≠ k := by
      intro e; subst e; simp [hxk] at hxy hx; linarith
    simp only [if_neg hxk, if_neg hyk] at hx hxy
    rw [E x y hxk hyk]
    linarith [hG.fwd x y hx hxy, hcorrnn x y hxk hyk hxy]
  · intro d y hd hy1 hy2
    have hyk : y ≠ k := by intro e; subst e; simp at hy1
    simp only [if_neg hyk] at hy1 hy2
    by_cases hdk : d = k
    · subst hdk; rw [gmutate_apply_left, skw y]; linarith [hIn y hy1 hy2]
    · simp only [if_neg hdk] at hd
      rw [E d y hdk hyk, hZD d hd, corr_zero_left, add_zero]; exact hG.dO d y hd hy1 hy2
  · intro d y hd hy
    have hyk : y ≠ k := by
      intro e; subst e; simp at hy; exact absurd hy (not_lt.2 (le_of_lt hG.μυ))
    simp only [if_neg hyk] at hy
    by_cases hdk : d = k
    · subst hdk; rw [gmutate_apply_right, skw d y]; linarith [hOut y hy]
    · simp only [if_neg hdk] at hd
      rw [E y d hyk hdk, show P k d = 0 by rw [skw d k, hZD d hd, neg_zero], corr_zero_right,
        add_zero]
      exact hG.Id d y hd hy
  · intro d o i hd ho1 ho2 hi
    have hok : o ≠ k := by intro e; subst e; simp at ho1
    have hik : i ≠ k := by
      intro e; subst e; simp at hi; exact absurd hi (not_lt.2 (le_of_lt hG.μυ))
    simp only [if_neg hok, if_neg hik] at ho1 ho2 hi
    have X := hIn o ho1 ho2
    have Y := hOut i hi
    have hoi : P o i + corr (P o k) (P k i) = P o i + P o k * P k i := by
      rw [corr_of_nonneg_nonneg (by linarith) (by linarith)]
    have hfw := hG.fwd o i ho1 (by linarith)
    by_cases hdk : d = k
    · subst hdk
      rw [gmutate_apply_left, gmutate_apply_right, E o i hok hik, hoi, skw o d, skw d i]
      have h1 : 2 * P o d ≤ P o d * P d i := by nlinarith
      have h2 : 2 * P d i ≤ P o d * P d i := by nlinarith
      constructor <;> linarith
    · simp only [if_neg hdk] at hd
      rw [E d o hdk hok, E o i hok hik, E i d hik hdk, hoi, hZD d hd, corr_zero_left,
        show P k d = 0 by rw [skw d k, hZD d hd, neg_zero], corr_zero_right]
      have := hG.cross d o i hd ho1 ho2 hi
      constructor <;> nlinarith
  · refine absLe_of_pattern hP k (fun x => μ < ℓ x ∧ ℓ x < υ) (fun y => υ < ℓ y)
      (fun x hx => by linarith [hIn x hx.1 hx.2]) (fun y hy => by linarith [hOut y hy]) ?_ ?_
    · intro x hx
      rcases hsgn x hx with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact Or.inl ⟨⟨h1, h2⟩, by intro h; linarith, by linarith [skw x k]⟩
      · exact Or.inr (Or.inl ⟨h1, by intro h; linarith [h.2], by linarith [skw x k]⟩)
      · exact Or.inr (Or.inr ⟨h3, by rw [skw x k, h3, neg_zero]⟩)
    · intro x y _ _ hx hy
      have := hG.fwd x y hx.1 (by linarith [hx.2])
      rw [abs_of_nonneg (by linarith)]
      have := hIn x hx.1 hx.2; have := hOut y hy
      nlinarith

/-- **A mutation in an `O`-class** (Tang: "its incoming vertices lie in `D, O₁,…,O_{j-1}`; its outgoing
vertices lie in `O_{j+1},…,O_s,U,I₁,…,I_t`. These two lists become the new ordered lists on the two
sides, the new return set is `{k}`, and the new unused part of its class is `O_j ∖ {k}`"). -/
theorem GF.gmutate_O (hP : GIsSkew P) (hG : GF P ℓ μ υ τ) {k : V} (hk1 : μ < ℓ k) (hk2 : ℓ k < υ) :
    GF (gmutate k P) (fun x => if x = k then μ - 1 else ℓ x) (μ - 1) (ℓ k) τ ∧
      AbsLe P (gmutate k P) := by
  set lam := ℓ k with hlam
  have hdiag : ∀ x, P x x = 0 := hP.diag
  have E : ∀ x y, x ≠ k → y ≠ k → gmutate k P x y = P x y + corr (P x k) (P k y) :=
    fun x y hx hy => gmutate_apply_of_ne hx hy P
  have skw : ∀ x y, P y x = -P x y := fun x y => hP x y
  have hIn : ∀ x, ℓ x < lam → 2 ≤ P x k := by
    intro x hx
    rcases eq_or_lt_of_le (hG.lo x) with h | h
    · exact hG.dO x k h.symm hk1 hk2
    · exact hG.fwd x k h hx
  have hOut : ∀ y, lam < ℓ y → 2 ≤ P k y := fun y h => hG.fwd k y hk1 h
  have hZ : ∀ x, ℓ x = lam → P x k = 0 := fun x h => hG.same x k h
  have hμτ : μ ≤ τ := (hG.lo k).trans (hG.hi k)
  have hsgn : ∀ x, (ℓ x < lam ∧ 2 ≤ P x k) ∨ (lam < ℓ x ∧ 2 ≤ P k x) ∨ (ℓ x = lam ∧ P x k = 0) := by
    intro x
    rcases lt_trichotomy (ℓ x) lam with h | h | h
    · exact Or.inl ⟨h, hIn x h⟩
    · exact Or.inr (Or.inr ⟨h, hZ x h⟩)
    · exact Or.inr (Or.inl ⟨h, hOut x h⟩)
  have hcorr0 : ∀ x y, ℓ x = ℓ y → corr (P x k) (P k y) = 0 := by
    intro x y hxy
    rcases hsgn x with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
    · rw [corr_of_nonneg_nonpos (by linarith) (by linarith [skw y k, hIn y (hxy ▸ h1)])]
    · rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith [hOut y (hxy ▸ h1)])]
    · rw [h3, corr_zero_left]
  have hcorrnn : ∀ x y, ℓ x < ℓ y → 0 ≤ corr (P x k) (P k y) := by
    intro x y hxy
    rcases hsgn x with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
    · rcases hsgn y with ⟨g1, g3⟩ | ⟨g1, g3⟩ | ⟨_, g3⟩
      · rw [corr_of_nonneg_nonpos (by linarith) (by linarith [skw y k])]
      · rw [corr_of_nonneg_nonneg (by linarith) (by linarith)]; positivity
      · rw [show P k y = 0 by rw [skw y k, g3, neg_zero], corr_zero_right]
    · rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith [hOut y (by linarith)])]
    · rw [h3, corr_zero_left]
  have hio : ∀ x y, ℓ x < lam → lam < ℓ y → corr (P x k) (P k y) = P x k * P k y := fun x y hx hy =>
    corr_of_nonneg_nonneg (by linarith [hIn x hx]) (by linarith [hOut y hy])
  -- the key inequality on `D × I` pairs (Tang: `xy - z > (x-1)y ≥ y > max{x,z}`)
  have hDI : ∀ x y, ℓ x = μ → υ < ℓ y →
      P x k < P x y + P x k * P k y ∧ P k y < P x y + P x k * P k y ∧
        |P x y| ≤ P x y + P x k * P k y := by
    intro x y hx hy
    have X := hIn x (by rw [hx]; exact hk1)
    have Y := hOut y (by linarith)
    have Z := hG.Id x y hx hy
    obtain ⟨c1, c2⟩ := hG.cross x k y hx hk1 hk2 hy
    have hxy : P x y = -P y x := skw y x
    rw [hxy, abs_neg, abs_of_nonneg (by linarith)]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hlk : ∀ x, x ≠ k → (if x = k then μ - 1 else ℓ x) = ℓ x := fun x hx => if_neg hx
  refine ⟨⟨?_, ?_, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x; split_ifs; exacts [le_rfl, by linarith [hG.lo x]]
  · intro x; split_ifs; exacts [by linarith, hG.hi x]
  · intro x y hxy
    by_cases hx : x = k <;> by_cases hy : y = k
    · subst hx hy; simp [hdiag]
    · subst hx; simp [hy] at hxy; linarith [hG.lo y]
    · subst hy; simp [hx] at hxy; linarith [hG.lo x]
    · rw [hlk x hx, hlk y hy] at hxy
      rw [E x y hx hy, hG.same x y hxy, hcorr0 x y hxy, add_zero]
  · intro x y hx hy
    have hxk : x = k := by by_contra h; rw [hlk x h] at hx; linarith [hG.lo x]
    have hyk : y ≠ k := by intro e; subst e; subst hxk; simp at hy; linarith
    subst hxk
    rw [hlk y hyk] at hy
    rw [gmutate_apply_left, skw y, hZ y hy, neg_zero, neg_zero]
  · intro x y hx hxy
    have hxk : x ≠ k := by intro e; subst e; simp at hx
    have hyk : y ≠ k := by intro e; subst e; simp [hxk] at hxy; linarith [hG.lo x]
    rw [hlk x hxk, hlk y hyk] at hxy
    rw [hlk x hxk] at hx
    rw [E x y hxk hyk]
    rcases eq_or_lt_of_le (hG.lo x) with h | h
    · -- `x ∈ D`
      rcases lt_trichotomy (ℓ y) υ with g | g | g
      · linarith [hG.dO x y h.symm (by linarith) g, hcorrnn x y hxy]
      · rw [hG.du x y h.symm g, hio x y (by rw [← h]; exact hk1) (by rw [g]; exact hk2)]
        nlinarith [hIn x (by rw [← h]; exact hk1), hOut y (by rw [g]; exact hk2)]
      · rw [hio x y (by rw [← h]; exact hk1) (by linarith)]
        have := hDI x y h.symm g
        linarith [hIn x (by rw [← h]; exact hk1)]
    · linarith [hG.fwd x y h hxy, hcorrnn x y hxy]
  · intro d y hd hy1 hy2
    have hdk : d = k := by by_contra h; rw [hlk d h] at hd; linarith [hG.lo d]
    have hyk : y ≠ k := by intro e; subst e; simp at hy1
    subst hdk
    rw [hlk y hyk] at hy2
    rw [gmutate_apply_left, skw y]; linarith [hIn y hy2]
  · intro d y hd hy
    have hdk : d = k := by by_contra h; rw [hlk d h] at hd; linarith [hG.lo d]
    have hyk : y ≠ k := by intro e; subst e; subst hdk; simp at hy; linarith
    subst hdk
    rw [hlk y hyk] at hy
    rw [gmutate_apply_right, skw d y]; linarith [hOut y hy]
  · intro d o i hd ho1 ho2 hi
    have hdk : d = k := by by_contra h; rw [hlk d h] at hd; linarith [hG.lo d]
    have hok : o ≠ k := by intro e; subst e; simp at ho1
    have hik : i ≠ k := by intro e; subst e; subst hdk; simp at hi; linarith
    subst hdk
    rw [hlk o hok] at ho1 ho2
    rw [hlk i hik] at hi
    rw [gmutate_apply_left, gmutate_apply_right, E o i hok hik, hio o i ho2 hi, skw o d, skw d i]
    have X := hIn o ho2
    have Y := hOut i hi
    have h1 : 2 * P o d ≤ P o d * P d i := by nlinarith
    have h2 : 2 * P d i ≤ P o d * P d i := by nlinarith
    rcases eq_or_lt_of_le (hG.lo o) with h | h
    · rcases lt_trichotomy (ℓ i) υ with g | g | g
      · have := hG.dO o i h.symm (by linarith) g
        constructor <;> linarith
      · rw [hG.du o i h.symm g]; constructor <;> linarith
      · obtain ⟨c1, c2, _⟩ := hDI o i h.symm g
        constructor <;> linarith
    · have := hG.fwd o i h (by linarith)
      constructor <;> linarith
  · refine absLe_of_pattern hP k (fun x => ℓ x < lam) (fun y => lam < ℓ y)
      (fun x hx => by linarith [hIn x hx]) (fun y hy => by linarith [hOut y hy]) ?_ ?_
    · intro x _
      rcases hsgn x with ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact Or.inl ⟨h1, by intro h; linarith, by linarith [skw x k]⟩
      · exact Or.inr (Or.inl ⟨h1, by intro h; linarith, by linarith [skw x k]⟩)
      · exact Or.inr (Or.inr ⟨h3, by rw [skw x k, h3, neg_zero]⟩)
    · intro x y _ _ hx hy
      have X := hIn x hx
      have Y := hOut y hy
      rcases eq_or_lt_of_le (hG.lo x) with h | h
      · rcases lt_trichotomy (ℓ y) υ with g | g | g
        · have := hG.dO x y h.symm (by linarith) g
          rw [abs_of_nonneg (by linarith)]; nlinarith
        · rw [hG.du x y h.symm g]; simp; nlinarith
        · exact (hDI x y h.symm g).2.2
      · have := hG.fwd x y h (by linarith)
        rw [abs_of_nonneg (by linarith)]; nlinarith

/-- **A mutation in an `I`-class** (the case `k ∈ I_j`, obtained in Tang by reversing all arrows and
both block orders): the new return set is `{k}`, the old `D` becomes the last `I`-class. -/
theorem GF.gmutate_I (hP : GIsSkew P) (hG : GF P ℓ μ υ τ) {k : V} (hk : υ < ℓ k) :
    GF (gmutate k P) (fun x => if x = k then μ else if ℓ x = μ then τ + 1 else ℓ x) μ (ℓ k) (τ + 1) ∧
      AbsLe P (gmutate k P) := by
  set lam := ℓ k with hlam
  have hdiag : ∀ x, P x x = 0 := hP.diag
  have E : ∀ x y, x ≠ k → y ≠ k → gmutate k P x y = P x y + corr (P x k) (P k y) :=
    fun x y hx hy => gmutate_apply_of_ne hx hy P
  have skw : ∀ x y, P y x = -P x y := fun x y => hP x y
  have hk1 : μ < lam := lt_trans hG.μυ hk
  have hlt : lam ≤ τ := hG.hi k
  have hIn : ∀ x, μ < ℓ x → ℓ x < lam → 2 ≤ P x k := fun x h1 h2 => hG.fwd x k h1 h2
  have hOutI : ∀ y, lam < ℓ y → 2 ≤ P k y := fun y h => hG.fwd k y hk1 h
  have hOutD : ∀ y, ℓ y = μ → 2 ≤ P k y := fun y h => hG.Id y k h hk
  have hZ : ∀ x, ℓ x = lam → P x k = 0 := fun x h => hG.same x k h
  have hsgn : ∀ x, (μ < ℓ x ∧ ℓ x < lam ∧ 2 ≤ P x k) ∨ ((ℓ x = μ ∨ lam < ℓ x) ∧ 2 ≤ P k x) ∨
      (ℓ x = lam ∧ P x k = 0) := by
    intro x
    rcases eq_or_lt_of_le (hG.lo x) with h | h
    · exact Or.inr (Or.inl ⟨Or.inl h.symm, hOutD x h.symm⟩)
    rcases lt_trichotomy (ℓ x) lam with g | g | g
    · exact Or.inl ⟨h, g, hIn x h g⟩
    · exact Or.inr (Or.inr ⟨g, hZ x g⟩)
    · exact Or.inr (Or.inl ⟨Or.inr g, hOutI x g⟩)
  have hcorr0 : ∀ x y, ℓ x = ℓ y → corr (P x k) (P k y) = 0 := by
    intro x y hxy
    rcases hsgn x with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
    · rw [corr_of_nonneg_nonpos (by linarith) (by linarith [skw y k, hIn y (hxy ▸ h1) (hxy ▸ h2)])]
    · have : 2 ≤ P k y := by
        rcases h1 with h1 | h1
        · exact hOutD y (hxy ▸ h1)
        · exact hOutI y (hxy ▸ h1)
      rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith)]
    · rw [h3, corr_zero_left]
  have hio : ∀ x y, μ < ℓ x → ℓ x < lam → 2 ≤ P k y → corr (P x k) (P k y) = P x k * P k y :=
    fun x y h1 h2 hy => corr_of_nonneg_nonneg (by linarith [hIn x h1 h2]) (by linarith)
  -- the key inequality on `O × D` pairs
  have hOD : ∀ x y, μ < ℓ x → ℓ x < υ → ℓ y = μ →
      P x k < P x y + P x k * P k y ∧ P k y < P x y + P x k * P k y ∧
        |P x y| ≤ P x y + P x k * P k y := by
    intro x y hx1 hx2 hy
    have X := hIn x hx1 (by linarith)
    have Y := hOutD y hy
    have Z := hG.dO y x hy hx1 hx2
    obtain ⟨c1, c2⟩ := hG.cross y x k hy hx1 hx2 hk
    have hxy : P x y = -P y x := skw y x
    rw [hxy, abs_neg, abs_of_nonneg (by linarith)]
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  set ℓ' : V → ℤ := fun x => if x = k then μ else if ℓ x = μ then τ + 1 else ℓ x with hℓ'
  have hlk : ℓ' k = μ := by simp [hℓ']
  have hlD : ∀ x, x ≠ k → ℓ x = μ → ℓ' x = τ + 1 := fun x hx h => by simp [hℓ', hx, h]
  have hlN : ∀ x, x ≠ k → ℓ x ≠ μ → ℓ' x = ℓ x := fun x hx h => by simp [hℓ', hx, h]
  have hlne : ∀ x, x ≠ k → ℓ' x ≠ μ := by
    intro x hx
    by_cases h : ℓ x = μ
    · rw [hlD x hx h]; linarith
    · rw [hlN x hx h]; exact h
  -- the old level is recovered from the new one off `k`
  have hsame' : ∀ x y, x ≠ k → y ≠ k → ℓ' x = ℓ' y → ℓ x = ℓ y := by
    intro x y hx hy hxy
    by_cases h1 : ℓ x = μ <;> by_cases h2 : ℓ y = μ
    · rw [h1, h2]
    · rw [hlD x hx h1, hlN y hy h2] at hxy; linarith [hG.hi y]
    · rw [hlN x hx h1, hlD y hy h2] at hxy; linarith [hG.hi x]
    · rwa [hlN x hx h1, hlN y hy h2] at hxy
  refine ⟨⟨?_, ?_, hk1, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases hx : x = k
    · rw [hx, hlk]
    · by_cases h : ℓ x = μ
      · rw [hlD x hx h]; linarith [hG.lo k]
      · rw [hlN x hx h]; exact hG.lo x
  · intro x
    by_cases hx : x = k
    · rw [hx, hlk]; linarith
    · by_cases h : ℓ x = μ
      · rw [hlD x hx h]
      · rw [hlN x hx h]; linarith [hG.hi x]
  · intro x y hxy
    by_cases hx : x = k <;> by_cases hy : y = k
    · subst hx hy; simp [hdiag]
    · subst hx; rw [hlk] at hxy; exact absurd hxy.symm (hlne y hy)
    · subst hy; rw [hlk] at hxy; exact absurd hxy (hlne x hx)
    · have h := hsame' x y hx hy hxy
      rw [E x y hx hy, hG.same x y h, hcorr0 x y h, add_zero]
  · intro x y hx hy
    have hxk : x = k := by by_contra h; exact hlne x h hx
    have hyk : y ≠ k := by intro e; rw [e, hlk] at hy; linarith
    subst hxk
    have hy' : ℓ y = lam := by
      by_cases h : ℓ y = μ
      · rw [hlD y hyk h] at hy; linarith
      · rwa [hlN y hyk h] at hy
    rw [gmutate_apply_left, skw y, hZ y hy', neg_zero, neg_zero]
  · intro x y hx hxy
    have hxk : x ≠ k := by intro e; rw [e, hlk] at hx; exact lt_irrefl _ hx
    have hyk : y ≠ k := by intro e; rw [e, hlk] at hxy; linarith
    have hxD : ℓ x ≠ μ := by
      intro h; rw [hlD x hxk h] at hxy
      by_cases g : ℓ y = μ
      · rw [hlD y hyk g] at hxy; exact lt_irrefl _ hxy
      · rw [hlN y hyk g] at hxy; linarith [hG.hi y]
    rw [hlN x hxk hxD] at hx hxy
    rw [E x y hxk hyk]
    by_cases hyD : ℓ y = μ
    · -- `y ∈ D` (now the last `I`-class)
      rcases lt_trichotomy (ℓ x) υ with g | g | g
      · have := hOD x y hx g hyD
        rw [hio x y hx (by linarith) (hOutD y hyD)]
        linarith [hIn x hx (by linarith)]
      · rw [show P x y = 0 by rw [skw y x, hG.du y x hyD g, neg_zero],
          hio x y hx (by linarith) (hOutD y hyD)]
        nlinarith [hIn x hx (by linarith), hOutD y hyD]
      · have hId := hG.Id y x hyD g
        rcases hsgn x with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
        · rw [hio x y h1 h2 (hOutD y hyD)]; nlinarith [hOutD y hyD]
        · rw [corr_of_nonpos_nonneg (by linarith [skw x k]) (by linarith [hOutD y hyD])]; linarith
        · rw [h3, corr_zero_left]; linarith
    · rw [hlN y hyk hyD] at hxy
      have hfw := hG.fwd x y hx hxy
      rcases hsgn x with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨_, h3⟩
      · rcases hsgn y with ⟨g1, g2, g3⟩ | ⟨g1, g3⟩ | ⟨_, g3⟩
        · rw [corr_of_nonneg_nonpos (by linarith) (by linarith [skw y k])]; linarith
        · rw [corr_of_nonneg_nonneg (by linarith) (by linarith)]; nlinarith
        · rw [show P k y = 0 by rw [skw y k, g3, neg_zero], corr_zero_right]; linarith
      · have : 0 ≤ P k y := by
          rcases h1 with h1 | h1
          · exact absurd h1 hxD
          · linarith [hOutI y (by linarith)]
        rw [corr_of_nonpos_nonneg (by linarith [skw x k]) this]; linarith
      · rw [h3, corr_zero_left]; linarith
  · intro d y hd hy1 hy2
    have hdk : d = k := by by_contra h; exact hlne d h hd
    have hyk : y ≠ k := by intro e; rw [e, hlk] at hy1; exact lt_irrefl _ hy1
    subst hdk
    have hyD : ℓ y ≠ μ := by intro h; rw [hlD y hyk h] at hy2; linarith
    rw [hlN y hyk hyD] at hy1 hy2
    rw [gmutate_apply_left, skw y]; linarith [hIn y hy1 hy2]
  · intro d y hd hy
    have hdk : d = k := by by_contra h; exact hlne d h hd
    have hyk : y ≠ k := by intro e; rw [e, hlk] at hy; linarith
    subst hdk
    rw [gmutate_apply_right, skw d y]
    by_cases hyD : ℓ y = μ
    · linarith [hOutD y hyD]
    · rw [hlN y hyk hyD] at hy; linarith [hOutI y hy]
  · intro d o i hd ho1 ho2 hi
    have hdk : d = k := by by_contra h; exact hlne d h hd
    have hok : o ≠ k := by intro e; rw [e, hlk] at ho1; exact lt_irrefl _ ho1
    have hik : i ≠ k := by intro e; rw [e, hlk] at hi; linarith
    subst hdk
    have hoD : ℓ o ≠ μ := by intro h; rw [hlD o hok h] at ho2; linarith
    rw [hlN o hok hoD] at ho1 ho2
    have hYi : 2 ≤ P d i := by
      by_cases hiD : ℓ i = μ
      · exact hOutD i hiD
      · rw [hlN i hik hiD] at hi; exact hOutI i hi
    rw [gmutate_apply_left, gmutate_apply_right, E o i hok hik, hio o i ho1 ho2 hYi, skw o d, skw d i]
    have X := hIn o ho1 ho2
    have h1 : 2 * P o d ≤ P o d * P d i := by nlinarith
    have h2 : 2 * P d i ≤ P o d * P d i := by nlinarith
    by_cases hiD : ℓ i = μ
    · rcases lt_trichotomy (ℓ o) υ with g | g | g
      · obtain ⟨c1, c2, _⟩ := hOD o i ho1 g hiD
        constructor <;> linarith
      · rw [show P o i = 0 by rw [skw i o, hG.du i o hiD g, neg_zero]]; constructor <;> linarith
      · have := hG.Id i o hiD g
        constructor <;> linarith
    · rw [hlN i hik hiD] at hi
      have := hG.fwd o i ho1 (by linarith)
      constructor <;> linarith
  · refine absLe_of_pattern hP k (fun x => μ < ℓ x ∧ ℓ x < lam) (fun y => ℓ y = μ ∨ lam < ℓ y)
      (fun x hx => by linarith [hIn x hx.1 hx.2]) ?_ ?_ ?_
    · intro y hy
      rcases hy with hy | hy
      · linarith [hOutD y hy]
      · linarith [hOutI y hy]
    · intro x _
      rcases hsgn x with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
      · exact Or.inl ⟨⟨h1, h2⟩, by rintro (h | h) <;> linarith, by linarith [skw x k]⟩
      · exact Or.inr (Or.inl ⟨h1, by rintro ⟨g1, g2⟩; rcases h1 with h1 | h1 <;> linarith,
          by linarith [skw x k]⟩)
      · exact Or.inr (Or.inr ⟨h3, by rw [skw x k, h3, neg_zero]⟩)
    · intro x y _ _ hx hy
      have X := hIn x hx.1 hx.2
      rcases hy with hy | hy
      · have Y := hOutD y hy
        rcases lt_trichotomy (ℓ x) υ with g | g | g
        · exact (hOD x y hx.1 g hy).2.2
        · rw [show P x y = 0 by rw [skw y x, hG.du y x hy g, neg_zero]]; simp; nlinarith
        · have := hG.Id y x hy g
          rw [abs_of_nonneg (by linarith)]; nlinarith
      · have Y := hOutI y hy
        have := hG.fwd x y hx.1 (by linarith)
        rw [abs_of_nonneg (by linarith)]; nlinarith

end Growth

end TangNP
