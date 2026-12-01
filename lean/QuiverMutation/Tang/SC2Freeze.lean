import QuiverMutation.Tang.SCGuard

/-!
# Self-freezing and gcd identification without guard or anchors (self-cancelling stage 2, SC2-3)

`docs/size-reduction/SELF-CANCEL.md`, claim 5 and the stage-2 Lean plan. The final quiver is the old matrix
itself (frozen rows and columns scaled by `2 p_f`); every vertex is mutable.

* `zero_of_ker_self` (**self-freezing**): if the frozen rows `Q` of the target annihilate its active block
  (`Q P = 0`) and are linearly independent on the active columns, every kernel vector `w` of the target has
  `w_F = 0` (the active kernel equations give `P w_A = Qᵀ w_F`-type identities, hence `Σ_a (Qᵀ w_F)_a² = 0`);
* `unfreeze_self`: an ordinary equivalence whose endpoint relabelling fixes every frozen index is an equivalence
  by active mutations (non-strict Lemma 4.1 with the kernel column `𝟏` on the active indices, monotonicity,
  first-frozen-letter contradiction, as in `Tang/SCGuard.lean`);
* gcd identification (`RowHypS`, `rowGcd_scale_frozen`): with `F`-partners `g, h` (`|B f g| = |B f h| = 2`,
  `p_h = p_g + 2`, `p_g` odd) the row gcd of a frozen `f` is `4 p_f` or `8 p_f`; for odd distinct scales these
  values separate the frozen indices (`gMutEquiv_self_iff`).
-/

namespace Tang

open QuiverMutation Matrix

section SelfFreeze

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- The column `𝟏` on the active indices. -/
def vS : α ⊕ β → ℤ := fun z => match z with
  | Sum.inl _ => 1
  | Sum.inr _ => 0

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma vS_nonneg : ∀ z : α ⊕ β, 0 ≤ vS z := by
  intro z; rcases z with a | f <;> simp [vS]

/-- A frozen index. -/
def IsFrS (z : α ⊕ β) : Prop := ∃ f, z = Sum.inr f

instance : DecidablePred (IsFrS (α := α) (β := β)) := fun z => match z with
  | Sum.inl _ => isFalse (by rintro ⟨f, hf⟩; cases hf)
  | Sum.inr f => isTrue ⟨f, rfl⟩

omit [DecidableEq α] [DecidableEq β] in
lemma mulVec_vS (M : Matrix (α ⊕ β) (α ⊕ β) ℤ) (z : α ⊕ β) :
    (M *ᵥ vS) z = ∑ a, M z (Sum.inl a) := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sum_type]
  simp [vS]

omit [DecidableEq α] [DecidableEq β] in
theorem good_self {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B) (hev : ∀ x y, Even (B x y))
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) :
    Good (fun _ => True) (⟨B, vS⟩ : St (α ⊕ β)) where
  skew := hB
  even i j _ _ := hev i j
  frz i hi := absurd trivial hi
  ker z _ := by show (B *ᵥ vS) z = 0; rw [mulVec_vS]; exact hsum z

omit [DecidableEq α] [DecidableEq β] in
theorem inc_self (B : Matrix (α ⊕ β) (α ⊕ β) ℤ)
    (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b))) (k : α ⊕ β) :
    Inc (⟨B, vS⟩ : St (α ⊕ β)) k := by
  unfold Inc
  rcases k with a | f
  · simp only [budget]
    rw [Fintype.sum_sum_type]
    simp [vS, hinc a]
  · simp only [vS, mul_zero]; exact budget_nonneg vS_nonneg _

omit [DecidableEq α] [DecidableEq β] in
/-- **Self-freezing.** -/
lemma zero_of_ker_self {B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB' : GIsSkew B')
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    {w : α ⊕ β → ℤ} (hker : ∀ z, (B' *ᵥ w) z = 0) (f : β) : w (Sum.inr f) = 0 := by
  set z : α → ℤ := fun a => ∑ f, w (Sum.inr f) * B' (Sum.inr f) (Sum.inl a) with hzdef
  have hz : ∀ a, ∑ b, B' (Sum.inl a) (Sum.inl b) * w (Sum.inl b) = z a := by
    intro a
    have h := hker (Sum.inl a)
    simp only [mulVec, dotProduct] at h
    rw [Fintype.sum_sum_type] at h
    have e : ∑ f, B' (Sum.inl a) (Sum.inr f) * w (Sum.inr f) = -z a := by
      rw [hzdef, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hB' (Sum.inr f) (Sum.inl a)]; ring
    rw [e] at h
    linarith
  have hfz : ∀ f', ∑ a, B' (Sum.inr f') (Sum.inl a) * z a = 0 := by
    intro f'
    simp only [← hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have := hQP f' b
    calc ∑ a, B' (Sum.inr f') (Sum.inl a) * (B' (Sum.inl a) (Sum.inl b) * w (Sum.inl b))
        = (∑ a, B' (Sum.inr f') (Sum.inl a) * B' (Sum.inl a) (Sum.inl b)) * w (Sum.inl b) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by rw [this, zero_mul]
  have hzz : ∑ a, z a * z a = 0 := by
    calc ∑ a, z a * z a = ∑ a, (∑ f, w (Sum.inr f) * B' (Sum.inr f) (Sum.inl a)) * z a := rfl
      _ = ∑ f, w (Sum.inr f) * ∑ a, B' (Sum.inr f) (Sum.inl a) * z a := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp [hfz]
  have hz0 : ∀ a, z a = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => mul_self_nonneg (z a))).1 hzz a
      (Finset.mem_univ _)
    exact mul_self_eq_zero.1 this
  have := hind (fun f => w (Sum.inr f)) hz0
  exact congrFun this f

/-- Every frozen row is nonzero on the active columns. -/
def NZS (M : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop := ∀ f, ∃ a, M (Sum.inr f) (Sum.inl a) ≠ 0

omit [Fintype α] [Fintype β] in
lemma NZS.mut {M : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hN : NZS M) {k : α ⊕ β} (hk : ¬ IsFrS k) :
    NZS (Tang.gmutate k M) := by
  intro f
  rcases k with b | g
  · by_cases hb : M (Sum.inr f) (Sum.inl b) = 0
    · obtain ⟨a, ha⟩ := hN f
      have hab : a ≠ b := fun e => ha (e ▸ hb)
      refine ⟨a, ?_⟩
      rw [gmutate_apply_of_ne (show (Sum.inr f : α ⊕ β) ≠ Sum.inl b by simp)
        (show (Sum.inl a : α ⊕ β) ≠ Sum.inl b by simpa using hab), hb, corr_zero_left, add_zero]
      exact ha
    · exact ⟨b, by rw [gmutate_apply_right]; exact neg_ne_zero.2 hb⟩
  · exact absurd ⟨g, rfl⟩ hk

omit [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] in
lemma filterMap_getLeft_map {ks : List (α ⊕ β)} (h : ∀ z ∈ ks, ¬ IsFrS z) :
    (ks.filterMap Sum.getLeft?).map Sum.inl = ks := by
  induction ks with
  | nil => rfl
  | cons z ks ih =>
    rcases z with a | f
    · simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
      rw [ih (fun y hy => h y (by simp [hy]))]
    · exact absurd ⟨f, rfl⟩ (h _ (by simp))

/-- **Unfreezing by self-freezing.** If the endpoint relabelling fixes every frozen index, an ordinary
equivalence is an equivalence by active mutations with a relabelling fixing the frozen indices. -/
theorem unfreeze_self {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0)
    (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0) (hB' : GIsSkew B')
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    {ks : List (α ⊕ β)} {π : Equiv.Perm (α ⊕ β)} (h : gmutateSeq ks B = grelabel π B')
    (hfr : ∀ f, π (Sum.inr f) = Sum.inr f) : MutEquivFixG B B' := by
  set s₀ : St (α ⊕ β) := ⟨B, vS⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_self hB hev hsum
  obtain ⟨ks', hp, hrun⟩ := normalize hgood₀ vS_nonneg (fun k _ => inc_self B hinc k) ks
    (fun _ _ => trivial)
  have hendB : (s₀.run ks').B = grelabel π B' := by rw [hrun, St.run_B]; exact h
  -- frozen coordinates vanish at the endpoint
  have hend : ∀ f, (s₀.run ks').v (Sum.inr f) = 0 := by
    intro f
    have hker : ∀ z, (grelabel π B' *ᵥ (s₀.run ks').v) z = 0 := by
      intro z; rw [← hendB]; exact (hgood₀.run hp.active).ker z trivial
    have hker' : ∀ z, (B' *ᵥ ((s₀.run ks').v ∘ π.symm)) z = 0 := by
      intro z
      have := hker (π.symm z)
      rwa [mulVec_grelabel, Equiv.apply_symm_apply] at this
    have := zero_of_ker_self hB' hQP hind hker' f
    have hπ : π.symm (Sum.inr f) = Sum.inr f := by rw [Equiv.symm_apply_eq, hfr]
    simpa [hπ] using this
  have hzero : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → ∀ f, (s₀.run ks₁).v (Sum.inr f) = 0 := by
    intro ks₁ ks₂ he f
    rw [he] at hp hend
    have h1 := (hp.v_le (Sum.inr f)).1
    have h2 := (hp.v_le (Sum.inr f)).2
    have h0 : s₀.v (Sum.inr f) = 0 := rfl
    rw [hend f] at h2
    omega
  -- frozen rows stay nonzero on the active columns along prefixes without frozen letters
  have hinv : ∀ ks₁ ks₂, ks' = ks₁ ++ ks₂ → (∀ z ∈ ks₁, ¬ IsFrS z) → NZS (s₀.run ks₁).B := by
    intro ks₁
    induction ks₁ using List.reverseRecOn with
    | nil => intro _ _ _; exact hnz
    | append_singleton l z ih =>
      intro ks₂ he hno
      have he' : ks' = l ++ (z :: ks₂) := by rw [he]; simp
      have hl := ih (z :: ks₂) he' (fun y hy => hno y (by simp [hy]))
      rw [St.run_concat]
      exact hl.mut (hno z (by simp))
  -- no letter is frozen
  have hnofr : ∀ z ∈ ks', ¬ IsFrS z := by
    by_contra hcon
    push Not at hcon
    obtain ⟨pre, z, post, he, ⟨f, rfl⟩, hpre⟩ := exists_first IsFrS ks' hcon
    have hN := hinv pre (Sum.inr f :: post) he hpre
    set σ := s₀.run pre
    have hnn : ∀ i, 0 ≤ σ.v i := by
      rw [he, NonDecPath.append_iff] at hp
      exact hp.1.nonneg vS_nonneg
    have hmain : ∀ a, 0 < σ.v (Sum.inl a) := by
      intro a
      have hp' := hp
      rw [he] at hp'
      have : s₀.v (Sum.inl a) ≤ σ.v (Sum.inl a) := (hp'.v_le (Sum.inl a)).1
      have h1 : s₀.v (Sum.inl a) = 1 := rfl
      omega
    have hvf : σ.v (Sum.inr f) = 0 := hzero pre _ he f
    have hvf' : (σ.mut (Sum.inr f)).v (Sum.inr f) = 0 := by
      have := hzero (pre ++ [Sum.inr f]) post (by rw [he]; simp) f
      rwa [St.run_concat] at this
    rw [St.mut_v_self, hvf, sub_zero] at hvf'
    have hker : (σ.B *ᵥ σ.v) (Sum.inr f) = 0 := (hgood₀.run (fun _ _ => trivial)).ker _ trivial
    simp only [mulVec, dotProduct] at hker
    rw [Fintype.sum_sum_type] at hker
    have h2 : ∀ g, σ.B (Sum.inr f) (Sum.inr g) * σ.v (Sum.inr g) = 0 := by
      intro g; rw [hzero pre _ he g, mul_zero]
    simp only [h2, Finset.sum_const_zero, add_zero] at hker
    obtain ⟨a, ha⟩ := pos_entry_of_sum_zero hmain hker (hN f)
    have hb : pos (σ.B (Sum.inr f) (Sum.inl a)) * σ.v (Sum.inl a) ≤ budget σ.B σ.v (Sum.inr f) :=
      Finset.single_le_sum (f := fun y => pos (σ.B (Sum.inr f) y) * σ.v y)
        (fun y _ => mul_nonneg (pos_nonneg _) (hnn y)) (Finset.mem_univ _)
    rw [pos_of_nonneg ha.le] at hb
    have := mul_pos ha (hmain a)
    omega
  -- all letters are active
  have hsame : gmutateSeq ks' B = grelabel π B' := by
    have := St.run_B ks' s₀
    rw [hendB] at this
    exact this.symm
  have hα : ∀ a, ∃ b, π (Sum.inl a) = Sum.inl b := by
    intro a
    rcases hπ : π (Sum.inl a) with b | f
    · exact ⟨b, rfl⟩
    · rw [← hfr f] at hπ
      exact absurd (π.injective hπ) (by simp)
  choose pf hpf using hα
  have hpinj : Function.Injective pf := by
    intro a a' he
    have : π (Sum.inl a) = π (Sum.inl a') := by rw [hpf, hpf, he]
    simpa using π.injective this
  set π' := Equiv.ofBijective pf (Finite.injective_iff_bijective.1 hpinj) with hπ'
  refine ⟨ks'.filterMap Sum.getLeft?, π', ?_⟩
  rw [filterMap_getLeft_map hnofr, hsame]
  ext x y
  have hx : π x = (π'.sumCongr 1) x := by
    rcases x with a | f
    · rw [hpf]; rfl
    · rw [hfr]; rfl
  have hy : π y = (π'.sumCongr 1) y := by
    rcases y with a | f
    · rw [hpf]; rfl
    · rw [hfr]; rfl
  simp only [grelabel_apply, hx, hy]

end SelfFreeze

/-! ### Gcd identification of the frozen indices -/

section Gcd

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- Row hypotheses without guard: every frozen row has two frozen partners with entries `± 2` and odd scales
differing by `2`. -/
structure RowHypS (B : Matrix (α ⊕ β) (α ⊕ β) ℤ) (Kst : ℕ) (p : β → ℕ) : Prop where
  skew : GIsSkew B
  even : ∀ x y, Even (B x y)
  act : ∀ x, ∃ y, B (Sum.inl x) (Sum.inl y) ≠ 0 ∧ |B (Sum.inl x) (Sum.inl y)| ≤ (Kst : ℤ)
  fr : ∀ f, ∃ g h, |B (Sum.inr f) (Sum.inr g)| = 2 ∧ |B (Sum.inr f) (Sum.inr h)| = 2 ∧
    p h = p g + 2 ∧ Odd (p g)

variable {B : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}

omit [DecidableEq α] [DecidableEq β] in
lemma rowGcd_scale_act (hB : RowHypS B Kst p) (x : α) :
    0 < rowGcd (scale (lamG p) B) (Sum.inl x) ∧ rowGcd (scale (lamG p) B) (Sum.inl x) ≤ Kst := by
  obtain ⟨y, hy0, hyK⟩ := hB.act x
  have he : scale (lamG p) B (Sum.inl x) (Sum.inl y) = B (Sum.inl x) (Sum.inl y) := by simp
  have hne : scale (lamG p) B (Sum.inl x) (Sum.inl y) ≠ 0 := by rw [he]; exact hy0
  obtain ⟨h1, h2⟩ := rowGcd_pos_le hne
  exact ⟨h1, h2.trans (by rw [he]; exact hyK)⟩

omit [DecidableEq α] [DecidableEq β] in
/-- The row gcd of a frozen index is `4 p_f` or `8 p_f`. -/
lemma rowGcd_scale_frozen (hB : RowHypS B Kst p) (hp : ∀ f, 0 < p f) (f : β) :
    rowGcd (scale (lamG p) B) (Sum.inr f) = 4 * (p f : ℤ) ∨
      rowGcd (scale (lamG p) B) (Sum.inr f) = 8 * (p f : ℤ) := by
  obtain ⟨g, h, hg, hh, hgh, hodd⟩ := hB.fr f
  set G := rowGcd (scale (lamG p) B) (Sum.inr f) with hGdef
  have h4 : 4 * (p f : ℤ) ∣ G := by
    apply dvd_rowGcd
    intro y
    simp only [scale_apply, lamG_inr]
    obtain ⟨r, hr⟩ := hB.even (Sum.inr f) y
    rw [hr]
    exact ⟨lamG p y * r, by ring⟩
  have hd1 := rowGcd_dvd (scale (lamG p) B) (Sum.inr f) (Sum.inr g)
  have hd2 := rowGcd_dvd (scale (lamG p) B) (Sum.inr f) (Sum.inr h)
  simp only [scale_apply, lamG_inr] at hd1 hd2
  have habs1 : |2 * (p f : ℤ) * (2 * (p g : ℤ)) * B (Sum.inr f) (Sum.inr g)| = 8 * (p f : ℤ) * p g := by
    rw [abs_mul, hg, abs_of_nonneg (by positivity)]; ring
  have habs2 : |2 * (p f : ℤ) * (2 * (p h : ℤ)) * B (Sum.inr f) (Sum.inr h)| = 8 * (p f : ℤ) * p h := by
    rw [abs_mul, hh, abs_of_nonneg (by positivity)]; ring
  replace hd1 : G ∣ 8 * (p f : ℤ) * p g := by rw [← habs1]; exact (dvd_abs _ _).2 hd1
  replace hd2 : G ∣ 8 * (p f : ℤ) * p h := by rw [← habs2]; exact (dvd_abs _ _).2 hd2
  obtain ⟨t, ht⟩ := hodd
  have hph : (p h : ℤ) = 2 * t + 3 := by have := hgh; push_cast [this, ht]; ring
  have hpg : (p g : ℤ) = 2 * t + 1 := by push_cast [ht]; ring
  have h8 : G ∣ 8 * (p f : ℤ) := by
    have e : 8 * (p f : ℤ) = (t + 1) * (8 * (p f : ℤ) * p g) - t * (8 * (p f : ℤ) * p h) := by
      rw [hph, hpg]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
  have hp0 : 0 < (p f : ℤ) := by exact_mod_cast hp f
  obtain ⟨k, hk⟩ := h4
  have hGpos : 0 < G := by
    have hne : scale (lamG p) B (Sum.inr f) (Sum.inr g) ≠ 0 := by
      simp only [scale_apply, lamG_inr]
      have : B (Sum.inr f) (Sum.inr g) ≠ 0 := by intro e; rw [e] at hg; simp at hg
      have hpg0 : (p g : ℤ) ≠ 0 := by omega
      exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) this
    exact (rowGcd_pos_le hne).1
  have hk0 : 0 < k := by
    rw [hk] at hGpos
    by_contra hc; push Not at hc
    have : 4 * (p f : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    omega
  have hk2 : k ∣ 2 := by
    rw [hk] at h8
    have : 4 * (p f : ℤ) * k ∣ 4 * (p f : ℤ) * 2 := by rw [show 4 * (p f : ℤ) * 2 = 8 * p f by ring]; exact h8
    exact (mul_dvd_mul_iff_left (by positivity)).1 this
  have hkle := Int.le_of_dvd (by norm_num) hk2
  rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
  · left; rw [hk]; ring
  · right; rw [hk]; ring

/-- **Gcd identification and self-freezing.** -/
theorem gMutEquiv_self_iff {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}
    (hB : RowHypS B Kst p) (hB' : RowHypS B' Kst p)
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < 4 * p f) (hodd : ∀ f, Odd (p f)) :
    GMutEquiv (scale (lamG p) B) (scale (lamG p) B') ↔ MutEquivFixG B B' := by
  have hp0 : ∀ f, 0 < p f := fun f => by obtain ⟨r, hr⟩ := hodd f; omega
  rw [← mutEquivFixG_scale_iff hp0]
  constructor
  · rintro ⟨ks, π, h⟩
    have hg := rowGcd_of_gmutateSeq_eq h
    have hfr : ∀ f, π (Sum.inr f) = Sum.inr f := by
      intro f
      have e := hg (Sum.inr f)
      rcases hπ : π (Sum.inr f) with a | f'
      · exfalso
        rw [hπ] at e
        have h1 := (rowGcd_scale_act (p := p) hB' a).2
        have h2 := hbig f
        rcases rowGcd_scale_frozen hB hp0 f with h3 | h3 <;> rw [h3] at e <;> omega
      · rw [hπ] at e
        have hpp : p f = p f' := by
          obtain ⟨r, hr⟩ := hodd f
          obtain ⟨r', hr'⟩ := hodd f'
          rcases rowGcd_scale_frozen hB hp0 f with h3 | h3 <;>
            rcases rowGcd_scale_frozen hB' hp0 f' with h4 | h4 <;> rw [h3, h4] at e <;> omega
        rw [hinj hpp]
    have hsum' : ∀ x, ∑ a, scale (lamG p) B x (Sum.inl a) = 0 := by
      intro x
      simp only [scale_apply, lamG_inl, mul_one]
      rw [← Finset.mul_sum, hsum, mul_zero]
    have hinc' : ∀ a, 2 ≤ ∑ b, pos (scale (lamG p) B (Sum.inl a) (Sum.inl b)) := by
      intro a; simpa [scale_apply] using hinc a
    have hnz' : ∀ f, ∃ a, scale (lamG p) B (Sum.inr f) (Sum.inl a) ≠ 0 := by
      intro f
      obtain ⟨a, ha⟩ := hnz f
      refine ⟨a, ?_⟩
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one]
      exact mul_ne_zero (by have := hp0 f; positivity) ha
    have hQP' : ∀ f b, ∑ a, scale (lamG p) B' (Sum.inr f) (Sum.inl a) *
        scale (lamG p) B' (Sum.inl a) (Sum.inl b) = 0 := by
      intro f b
      simp only [scale_apply, lamG_inr, lamG_inl, mul_one, one_mul]
      have := hQP f b
      calc ∑ a, 2 * (p f : ℤ) * B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b)
          = 2 * (p f : ℤ) * ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hind' : ∀ w : β → ℤ, (∀ a, ∑ f, w f * scale (lamG p) B' (Sum.inr f) (Sum.inl a) = 0) →
        w = 0 := by
      intro w hw
      have h0 := hind (fun f => w f * (2 * p f)) (fun a => by
        have := hw a
        simp only [scale_apply, lamG_inr, lamG_inl, mul_one] at this
        rw [← this]
        exact Finset.sum_congr rfl fun f _ => by ring)
      funext f
      have := congrFun h0 f
      simp only [Pi.zero_apply] at this
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · have := hp0 f; omega
    exact unfreeze_self (scale_skew hB.skew p) (scale_even hB.even p) hsum' hinc' hnz'
      (scale_skew hB'.skew p) hQP' hind' h hfr
  · rintro ⟨ks, π, h⟩
    exact ⟨ks.map Sum.inl, π.sumCongr 1, h⟩

end Gcd

end Tang

/-
Axiom check (`lean/scratch-M/AxiomsSC2.lean`, 2026-11-30): the main theorems of this file depend on
[propext, Classical.choice, Quot.sound].
-/
