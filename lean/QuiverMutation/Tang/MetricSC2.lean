import QuiverMutation.Tang.InstanceSC2

/-!
# Metric extraction for the stage-2 self-cancelling quivers (milestone D1)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §1. The soundness direction of `refl_iff_mutEquivSC2m` with lengths tracked:
a mutation word of length `d` (plus a relabelling) between the stage-2 quivers of `X` and of `L X` yields a word of
`ℓ` reflections with product `L` and **`4 ℓ ≤ d`**. Every step only deletes or commutes letters:

* `normalize_len`, `normalize_strict_len`: normalization does not lengthen the word;
* `MutEquivFixGLen n`, `unfreeze_self_len`, `gMutEquiv_self_len`, `unscale_len`: self-freezing and gcd
  identification keep the word (frozen letters are absent);
* `decompGenLen`, `reach_of_shapeGenLen`, `reach_of_mutEquivFixG_MSC_len`, `rowOrbit_pm_len`: pair extraction
  gives at most half as many site letters as mutations;
* `sylW`, `two_mul_length_le_of_full`, `frame_lenG`: full syllables give at most half as many reflections as
  site letters;
* **`refl_len_SC2m`**, **`refl_len_of_mutateSeq`** (presentation level, any letter representation).

The proofs are length-tracking copies of `Tang/Normalize.lean`, `Tang/SC2Freeze.lean`, `Tang/SC2Core.lean`,
`Tang/FrameG.lean` and `Tang/InstanceSC2.lean` (committed files unchanged).
-/

namespace Tang

open QuiverMutation Matrix Frame FrameG

/-! ### Normalization with lengths -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `normalize` with lengths. -/
theorem normalize_len {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hb : ∀ k, act k → Inc s k) (ks : List ι) (hks : ∀ k ∈ ks, act k) :
    ∃ ks', NonDecPath act ks' s ∧ s.run ks' = s.run ks ∧ ks'.length ≤ ks.length := by
  induction hn : ks.length using Nat.strong_induction_on generalizing ks with
  | _ n ih =>
    rcases nonDec_or_split ks s hks with h | ⟨pre, k, post, heq, hp, hd⟩
    · exact ⟨ks, h, rfl, hn.le⟩
    · have hk : act k := hks k (by simp [heq])
      obtain ⟨pre', hlen, hact, hrun⟩ := bubble hs hnn hb pre k hp hk hd
      have hks' : ∀ x ∈ pre' ++ post, act x := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hact x hx
        · exact hks x (by simp [heq, hx])
      have hlt : (pre' ++ post).length < n := by
        rw [← hn, heq]; simp; omega
      obtain ⟨ks', hp', hrun', hlen'⟩ := ih _ hlt (pre' ++ post) hks' rfl
      refine ⟨ks', hp', ?_, by omega⟩
      rw [hrun', St.run_append, hrun, heq, ← St.run_append]
      simp

/-- `normalize_strict` with lengths. -/
theorem normalize_strict_len {act : ι → Prop} {s : St ι} (hs : Good act s) (hnn : ∀ i, 0 ≤ s.v i)
    (hpos : ∀ i, act i → 0 < s.v i) (hb : ∀ k, act k → SInc s k) (ks : List ι)
    (hks : ∀ k ∈ ks, act k) :
    ∃ ks', StrictPath act ks' s ∧ s.run ks' = s.run ks ∧ ks'.length ≤ ks.length := by
  obtain ⟨ks', hp, hrun, hlen⟩ := normalize_len hs hnn (fun k hk => le_of_lt (hb k hk)) ks hks
  exact ⟨ks', hp.strictPath hs hnn (fun i hi => ⟨hpos i hi, ne_of_gt (hb i hi)⟩), hrun, hlen⟩

end Norm

/-! ### Self-freezing and gcd identification with lengths -/

section Freeze

variable {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β]

/-- `MutEquivFixG` by a word of at most `n` active letters. -/
def MutEquivFixGLen (n : ℕ) (B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ) : Prop :=
  ∃ (ks : List α) (π : Equiv.Perm α), ks.length ≤ n ∧
    gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'

omit [Fintype α] [Fintype β] in
theorem MutEquivFixGLen.fixG {n : ℕ} {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (h : MutEquivFixGLen n B B') :
    MutEquivFixG B B' := by
  obtain ⟨ks, π, -, h⟩ := h
  exact ⟨ks, π, h⟩

omit [Fintype α] [Fintype β] in
/-- Unscaling keeps the word. -/
theorem unscale_len {p : β → ℕ} (hp : ∀ f, 0 < p f) {n : ℕ} {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ}
    (h : MutEquivFixGLen n (scale (lamG p) B) (scale (lamG p) B')) : MutEquivFixGLen n B B' := by
  have hpos := lamG_pos (α := α) hp
  have hone : ∀ (ks : List α), ∀ k ∈ ks.map (Sum.inl : α → α ⊕ β), lamG p k = 1 := by
    intro ks k hk
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hk
    rfl
  have hinv : ∀ (π : Equiv.Perm α) (i : α ⊕ β), lamG p ((π.sumCongr 1) i) = lamG p i := by
    intro π i; rcases i with x | f <;> rfl
  obtain ⟨ks, π, hlen, h⟩ := h
  refine ⟨ks, π, hlen, scale_injective (fun i => (hpos i).ne') ?_⟩
  rw [← gmutateSeq_scale hpos (hone ks), ← grelabel_scale (hinv π)]
  exact h

theorem unfreeze_self_len {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} (hB : GIsSkew B)
    (hev : ∀ x y, Even (B x y)) (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0)
    (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0) (hB' : GIsSkew B')
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    {ks : List (α ⊕ β)} {π : Equiv.Perm (α ⊕ β)} (h : gmutateSeq ks B = grelabel π B')
    (hfr : ∀ f, π (Sum.inr f) = Sum.inr f) : MutEquivFixGLen ks.length B B' := by
  set s₀ : St (α ⊕ β) := ⟨B, vS⟩ with hs₀
  have hgood₀ : Good (fun _ => True) s₀ := good_self hB hev hsum
  obtain ⟨ks', hp, hrun, hlenN⟩ := normalize_len hgood₀ vS_nonneg (fun k _ => inc_self B hinc k) ks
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
  refine ⟨ks'.filterMap Sum.getLeft?, π', (List.length_filterMap_le _ _).trans hlenN, ?_⟩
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

theorem gMutEquiv_self_len {B B' : Matrix (α ⊕ β) (α ⊕ β) ℤ} {p : β → ℕ} {Kst : ℕ}
    (hB : RowHypS B Kst p) (hB' : RowHypS B' Kst p)
    (hsum : ∀ x, ∑ a, B x (Sum.inl a) = 0) (hinc : ∀ a, 2 ≤ ∑ b, pos (B (Sum.inl a) (Sum.inl b)))
    (hnz : ∀ f, ∃ a, B (Sum.inr f) (Sum.inl a) ≠ 0)
    (hQP : ∀ f b, ∑ a, B' (Sum.inr f) (Sum.inl a) * B' (Sum.inl a) (Sum.inl b) = 0)
    (hind : ∀ w : β → ℤ, (∀ a, ∑ f, w f * B' (Sum.inr f) (Sum.inl a) = 0) → w = 0)
    (hinj : Function.Injective p) (hbig : ∀ f, Kst < 4 * p f) (hodd : ∀ f, Odd (p f))
    {ks : List (α ⊕ β)} {π : Equiv.Perm (α ⊕ β)}
    (h : gmutateSeq ks (scale (lamG p) B) = grelabel π (scale (lamG p) B')) : MutEquivFixGLen ks.length B B' := by
  have hp0 : ∀ f, 0 < p f := fun f => by obtain ⟨r, hr⟩ := hodd f; omega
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
  exact unscale_len hp0 (unfreeze_self_len (scale_skew hB.skew p) (scale_even hB.even p) hsum' hinc' hnz'
    (scale_skew hB'.skew p) hQP' hind' h hfr)

end Freeze

/-! ### Pair extraction with lengths -/

section Pair

variable {K μ R : Type*} [Fintype K] [DecidableEq K] [Fintype μ] [DecidableEq μ] [Fintype R]
  [DecidableEq R]

/-- `decompGen` with lengths: at most half as many site letters as mutations. -/
theorem decompGenLen {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ}
    (hF : ∀ f g, F g f = -F f g) (X : R → K → ℤ) :
    ∀ (n : ℕ) (ks : List (ISC K μ R)) (σ : Equiv.Perm (Kp K)) (d : R → K → ℤ),
      ks.length = n → StrictPath IsMainSC ks (s0SC E M X F) →
      ShapeSC E M ((s0SC E M X F).run ks).B σ d →
      ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
        ∃ l : List K, (∀ c, rowAct (Dof E) l (d₀ c) = d c) ∧ 2 * l.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ks σ d hlen hpath hsh
  have hgood0 : Good IsMainSC (s0SC E M X F) := good_MSC hE M X hF
  have hnn0 : ∀ i, 0 ≤ (s0SC E M X F).v i := v0SC_nonneg
  have hinc0 : ∀ k, IsMainSC k → Inc (s0SC E M X F) k := by
    rintro _ ⟨a, rfl⟩; exact le_of_lt (sInc_MSC hE M X F a)
  rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
  · exact ⟨σ, d, hsh, [], fun c => rfl, by simp⟩
  · rw [List.concat_eq_append] at hpath hsh hlen
    have hpath' := hpath
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hpath'
    obtain ⟨hp₀, ⟨a, rfl⟩, hsinc⟩ := hpath'
    set σ' := (s0SC E M X F).run ks₀ with hσ'
    have hgood' : Good IsMainSC σ' := hgood0.run hp₀.nonDecPath.active
    have hrun : (s0SC E M X F).run (ks₀ ++ [Sum.inl a]) = σ'.mut (Sum.inl a) := St.run_concat _ _ _
    rw [hrun] at hsh
    have hgoodn : Good IsMainSC (σ'.mut (Sum.inl a)) := hgood'.mut (isMainSC_inl a)
    have hdeca : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl a) <
        2 * (σ'.mut (Sum.inl a)).v (Sum.inl a) := by
      have := St.excess_mut hgood' (isMainSC_inl a); unfold SInc at hsinc; linarith
    set s := (σ a).1 with hs
    have hEss : E s s = 0 := by have := hE.skew s s; omega
    have hvm := mates_v_eqSC (st := σ'.mut (Sum.inl a)) hEinj hsh hgoodn.frz
      (fun b => hgoodn.ker _ (isMainSC_inl b)) s
    have hbm := mates_budget_eqSC hgoodn hsh s
    have hsa : σ a = (s, (σ a).2) := Prod.ext rfl rfl
    have step : ∀ (j : Kp K),
        budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) →
        (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 → j ≠ a →
        ((a = σ.symm (s, false) ∧ j = σ.symm (s, true)) ∨
          (a = σ.symm (s, true) ∧ j = σ.symm (s, false))) →
        ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
          ∃ l : List K, (∀ c, rowAct (Dof E) l (d₀ c) = d c) ∧ 2 * l.length ≤ n := by
      intro j hdecj hzja hja hcase
      have hzja' : σ'.B (Sum.inl j) (Sum.inl a) = 0 := by
        have : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = -σ'.B (Sum.inl j) (Sum.inl a) := by
          simp
        linarith
      have hja' : (Sum.inl a : ISC K μ R) ≠ Sum.inl j := by simpa using Ne.symm hja
      have hdecj' : budget σ'.B σ'.v (Sum.inl j) < 2 * σ'.v (Sum.inl j) := by
        rw [St.budget_mut_of_zero hja' hzja', St.mut_v_of_ne (by simpa using hja)] at hdecj
        exact hdecj
      obtain ⟨ks'', hp'', hrun'', hlen''⟩ :=
        pull_last hgood0 hnn0 hinc0 ks₀ (Sum.inl j) hp₀ (isMainSC_inl j) hdecj'
      set τ := (s0SC E M X F).run ks'' with hτ
      have hτj : σ' = τ.mut (Sum.inl j) := by
        show σ' = ((s0SC E M X F).run ks'').mut (Sum.inl j)
        rw [← St.run_concat, hrun'']
      have hpτ : StrictPath IsMainSC ks'' (s0SC E M X F) := hp''.append_left
      have hgoodτ : Good IsMainSC τ := hgood0.run hpτ.nonDecPath.active
      have hτB : τ.B = gmutate (Sum.inl j) (gmutate (Sum.inl a) (σ'.mut (Sum.inl a)).B) := by
        have e1 : (σ'.mut (Sum.inl a)).mut (Sum.inl a) = σ' := St.mut_mut hgood' (isMainSC_inl a)
        have e2 : σ'.mut (Sum.inl j) = τ := by rw [hτj]; exact St.mut_mut hgoodτ (isMainSC_inl j)
        have : ((σ'.mut (Sum.inl a)).mut (Sum.inl a)).mut (Sum.inl j) = τ := by rw [e1, e2]
        rw [← this]; rfl
      have hshτ : ShapeSC E M τ.B (σ.trans (Equiv.swap (s, false) (s, true)))
          (fun c => rowRefl (Dof E) s (d c)) := by
        rw [hτB]
        rcases hcase with ⟨ha1, hj1⟩ | ⟨ha1, hj1⟩
        · have := shape_pairMoveSC hE.skew hM hsh s
          unfold pairMv at this
          rw [← ha1, ← hj1] at this; exact this
        · have hkj : (Sum.inl (σ.symm (s, false)) : ISC K μ R) ≠ Sum.inl (σ.symm (s, true)) := by
            simp
          have h1 : (σ'.mut (Sum.inl a)).B (Sum.inl (σ.symm (s, false))) (Sum.inl (σ.symm (s, true)))
              = 0 := by rw [hsh.kk]; simp [B0_diag hEss]
          have h2 : (σ'.mut (Sum.inl a)).B (Sum.inl (σ.symm (s, true))) (Sum.inl (σ.symm (s, false)))
              = 0 := by rw [hsh.kk]; simp [B0_diag hEss]
          have := shape_pairMoveSC hE.skew hM hsh s
          unfold pairMv at this
          rw [gmutate_comm hkj h1 h2, ← ha1, ← hj1] at this; exact this
      have hlt : ks''.length < n := by
        rw [← hlen]; simp; omega
      obtain ⟨σ₀, d₀, hsh₀, l, hl, hl2⟩ := ih _ hlt ks'' _ _ rfl hpτ hshτ
      refine ⟨σ₀, d₀, hsh₀, l ++ [s], fun c => ?_, ?_⟩
      · rw [rowAct_concat, hl c, rowRefl_rowRefl (Dof_self E s)]
      · have h2 : ks₀.length + 1 = n := by rw [← hlen]; simp
        simp only [List.length_append, List.length_singleton]; omega
    cases he : (σ a).2
    · have ha : a = σ.symm (s, false) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, true) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) := by
        rw [hj, hbm, ← hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step j hdecj hzja hja (Or.inl ⟨ha, rfl⟩)
    · have ha : a = σ.symm (s, true) := by rw [Equiv.eq_symm_apply, hsa, he]
      set j := σ.symm (s, false) with hj
      have hja : j ≠ a := by
        intro e; have := congrArg σ e; rw [hj, Equiv.apply_symm_apply, hsa, he] at this; simp at this
      have hdecj : budget (σ'.mut (Sum.inl a)).B (σ'.mut (Sum.inl a)).v (Sum.inl j) <
          2 * (σ'.mut (Sum.inl a)).v (Sum.inl j) := by
        rw [hj, ← hbm, hvm, ← ha]; exact hdeca
      have hzja : (σ'.mut (Sum.inl a)).B (Sum.inl j) (Sum.inl a) = 0 := by
        rw [hsh.kk, hj, Equiv.apply_symm_apply, hsa, he, B0_diag hEss]
      exact step j hdecj hzja hja (Or.inr ⟨ha, rfl⟩)

/-- `reach_of_shapeGen` with lengths. -/
theorem reach_of_shapeGenLen {E : Matrix K K ℤ} (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    {M : μ → Kp K → ℤ} (hM : MateAnti M) {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ}
    (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ} (ks : List (Kp K)) (σ : Equiv.Perm (Kp K))
    (h : ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) σ Y) :
    ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
      ∃ l : List K, (∀ c, rowAct (Dof E) l (d₀ c) = Y c) ∧ 2 * l.length ≤ ks.length := by
  have hks : ∀ x ∈ ks.map (Sum.inl : Kp K → ISC K μ R), IsMainSC x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.1 hx
    exact isMainSC_inl a
  obtain ⟨ks', hp, hrun, hlen⟩ := normalize_strict_len (good_MSC hE M X hF) v0SC_nonneg
    (by rintro _ ⟨a, rfl⟩; simp) (by rintro _ ⟨a, rfl⟩; exact sInc_MSC hE M X F a) _ hks
  have hsh' : ShapeSC E M ((s0SC E M X F).run ks').B σ Y := by
    rw [hrun, St.run_B]; exact h
  obtain ⟨σ₀, d₀, hsh₀, l, hl, hl2⟩ := decompGenLen hE hEinj hM hF X ks'.length ks' σ Y rfl hp hsh'
  refine ⟨σ₀, d₀, hsh₀, l, hl, ?_⟩
  rw [List.length_map] at hlen; omega

/-- `reach_of_mutEquivFixG_MSC` with lengths. -/
theorem reach_of_mutEquivFixG_MSC_len {E : Matrix K K ℤ} (hE : EHyp E)
    (hEinj : ∀ z, E *ᵥ z = 0 → z = 0) {M : μ → Kp K → ℤ} (hM : MateAnti M)
    {F : Matrix (μ ⊕ R) (μ ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g) {X Y : R → K → ℤ} {n : ℕ}
    (h : MutEquivFixGLen n (MSC E M X F) (MSC E M Y F)) :
    ∃ (σ₀ : Equiv.Perm (Kp K)) (d₀ : R → K → ℤ), ShapeSC E M (MSC E M X F) σ₀ d₀ ∧
      ∃ l : List K, (∀ c, rowAct (Dof E) l (d₀ c) = Y c) ∧ 2 * l.length ≤ n := by
  obtain ⟨ks, π, hlen, hks⟩ := h
  have hsh : ShapeSC E M (gmutateSeq (ks.map Sum.inl) (MSC E M X F)) π Y :=
    ⟨fun a b => by rw [hks]; rfl, fun f a => by rw [hks]; rfl⟩
  obtain ⟨σ₀, d₀, hsh₀, l, hl, hl2⟩ := reach_of_shapeGenLen hE hEinj hM hF ks π hsh
  exact ⟨σ₀, d₀, hsh₀, l, hl, by omega⟩

variable {m : ℕ}

/-- `rowOrbit_pm_of_mutEquivFixG` with lengths. -/
theorem rowOrbit_pm_len (hm3 : 3 ≤ m) {E : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}
    (hE : EHyp E) (hEinj : ∀ z, E *ᵥ z = 0 → z = 0)
    (hne : ∀ s t : Fin m × Bool, s.1 ≠ t.1 → E s t ≠ 0) (hblk : ∀ i b b', E (i, b) (i, b') = 0)
    (hfl : ∀ i j, i ≠ j → ∀ b', |E (i, true) (j, b')| ≠ |E (i, false) (j, b')|)
    (hfr : ∀ i j, i ≠ j → ∀ b, |E (i, b) (j, true)| ≠ |E (i, b) (j, false)|)
    (sm : Fin m → Fin m → ℤ) (hsml : ∀ i j, i ≠ j → ∀ b b', sm i j ≤ |E (i, b) (j, b')|)
    (hsma : ∀ i j, i ≠ j → ∃ b b', |E (i, b) (j, b')| = sm i j)
    (hsmi : ∀ i j k l, sm i j = sm k l → (i = k ∧ j = l) ∨ (i = l ∧ j = k))
    {F : Matrix (Empty ⊕ R) (Empty ⊕ R) ℤ} (hF : ∀ f g, F g f = -F f g)
    {X Y : R → Fin m × Bool → ℤ} (hX : ∀ c i, X c (i, true) = -X c (i, false)) {n : ℕ}
    (h : MutEquivFixGLen n (MSC E (noMark m) X F) (MSC E (noMark m) Y F)) :
    (∃ l : List (Fin m × Bool), (∀ c, rowAct (Dof E) l (X c) = Y c) ∧ 2 * l.length ≤ n) ∨
      (∃ l : List (Fin m × Bool), (∀ c, rowAct (Dof E) l (-X c) = Y c) ∧ 2 * l.length ≤ n) := by
  obtain ⟨σ₀, d₀, hsh₀, hro⟩ := reach_of_mutEquivFixG_MSC_len hE hEinj noMark_mateAnti hF h
  rcases base_pm hm3 hne hblk hfl hfr sm hsml hsma hsmi hX hsh₀ with rfl | rfl
  · exact Or.inl hro
  · exact Or.inr hro

end Pair

/-! ### Syllables and reflections with lengths -/

section Syl

variable {m : ℕ}

/-- The number of sites fired by a syllable stack. -/
def sylW (st : List (Fin m × Bool × Bool)) : ℕ := (st.map fun q => q.2.1.toNat + q.2.2.toNat).sum

lemma sylW_cons (q : Fin m × Bool × Bool) (st : List (Fin m × Bool × Bool)) :
    sylW (q :: st) = q.2.1.toNat + q.2.2.toNat + sylW st := by
  simp [sylW]

lemma sylW_sylPush (s : Fin m × Bool) (st : List (Fin m × Bool × Bool)) :
    sylW (sylPush s st) ≤ sylW st + 1 := by
  obtain ⟨i, b⟩ := s
  cases st with
  | nil => cases b <;> simp [sylPush, sylW, sylBit]
  | cons q rest =>
    obtain ⟨j, p1, p2⟩ := q
    simp only [sylPush]
    split_ifs with h1 h2
    · rw [sylW_cons]; omega
    · rw [sylW_cons, sylW_cons]
      cases b <;> cases p1 <;> cases p2 <;> simp [sylXor, sylBit] <;> omega
    · rw [sylW_cons, sylW_cons]
      cases b <;> simp [sylBit] <;> omega

lemma sylW_foldl : ∀ (ks : List (Fin m × Bool)) (st : List (Fin m × Bool × Bool)),
    sylW (ks.foldl (fun st s => sylPush s st) st) ≤ sylW st + ks.length
  | [], st => by simp
  | s :: ks, st => by
    rw [List.foldl_cons]
    have h1 := sylW_foldl ks (sylPush s st)
    have h2 := sylW_sylPush s st
    simp only [List.length_cons]
    omega

lemma sylW_full : ∀ (st : List (Fin m × Bool × Bool)), (∀ q ∈ st, q.2 = (true, true)) →
    sylW st = 2 * st.length
  | [], _ => by simp [sylW]
  | q :: st, h => by
    rw [sylW_cons, sylW_full st (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')), h q List.mem_cons_self]
    simp only [Bool.toNat_true, List.length_cons]
    ring

/-- Full syllables: at most half as many syllables as letters. -/
theorem two_mul_length_le_of_full (ks : List (Fin m × Bool))
    (hfull : ∀ q ∈ sylStack ks, q.2 = (true, true)) : 2 * (sylStack ks).length ≤ ks.length := by
  rw [← sylW_full _ hfull]
  have := sylW_foldl ks []
  simpa [sylStack, sylW] using this

variable {v : Fin m → V4 → ℤ} {D : Matrix (Fin m × Bool) (Fin m × Bool) ℤ}

/-- The forward half of `frame_iffG`, with lengths: half as many reflections as site letters. -/
theorem frame_lenG (hv : FrameHyp m v) (hD : DHyp v D) (L L' : Matrix V4 V4 ℤ) (h1 : L * L' = 1)
    (_h2 : L' * L = 1) (ks : List (Fin m × Bool))
    (hks : ∀ a, rowAct D ks (fRow v (Pi.single a 1)) = fRow v (L *ᵥ Pi.single a 1)) :
    ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L ∧ 2 * l.length ≤ ks.length := by
  have hks' : ∀ a : V4, rowAct D ks (fRow v (Pi.single a 1)) = fRow v (L *ᵥ Pi.single a 1) := hks
  -- 1. reversing the word
  have hz : ∀ z : V4 → ℤ, z = ∑ a, z a • (Pi.single a 1 : V4 → ℤ) := fun z => by
    funext q; simp [Finset.sum_apply, Pi.single_apply]
  have hrev : ∀ z : V4 → ℤ, rowAct D ks.reverse (fRow v (L *ᵥ z)) = fRow v z := by
    intro z
    calc rowAct D ks.reverse (fRow v (L *ᵥ z))
        = rowAct D ks.reverse (fRow v (L *ᵥ ∑ a, z a • Pi.single a 1)) := by
          rw [← hz z]
      _ = ∑ a, z a • rowAct D ks.reverse (fRow v (L *ᵥ Pi.single a 1)) := by
          rw [mulVec_sum, fRow_sum, rowAct_sum]
          simp only [mulVec_smul, fRow_smul, rowAct_smul]
      _ = ∑ a, z a • fRow v (Pi.single a 1) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← hks' a, rowAct_reverse_rowAct (fun s => hD.self s)]
      _ = fRow v z := by
          conv_rhs => rw [hz z]
          rw [fRow_sum]
          simp only [fRow_smul]
  -- 2. the rows `f(v i)`, reversed, are antisymmetric
  have hanti : ∀ i, IsAntiRow (rowAct D ks.reverse (fRow v (v i))) := by
    intro i
    have e : v i = L *ᵥ (L' *ᵥ v i) := by rw [mulVec_mulVec, h1, one_mulVec]
    rw [e, hrev]
    exact Frame.fRow_anti _
  -- 3. the row `rowAct ks x₀` is symmetric
  have hsym : IsSymRow (rowAct D ks (x0G D)) := by
    intro i
    have hadj := adjointG hD ks (fun _ => -1) (Pi.single (i, false) 1 - Pi.single (i, true) 1)
    rw [vecMul_uG hD i, dot_anti_neg_one (hanti i), dotProduct_sub, dotProduct_single,
      dotProduct_single, mul_one, mul_one] at hadj
    have : x0G D = (fun _ => (-1 : ℤ)) ᵥ* D := rfl
    rw [this]
    linarith
  -- 4. every syllable is full
  have hfull := full_of_symG hD (x0_posG hD) (sylStack ks) (sylReduced_sylStack ks)
    (by rw [← rowAct_eq_stackActG hD]; exact hsym)
  set l := (sylStack ks).reverse.map Prod.fst with hl
  have hact : ∀ x, rowAct D ks x = rowAct D (l.flatMap pairOf) x := by
    intro x
    rw [rowAct_eq_stackActG hD, stackActG, flatMap_sylLetters_full _
      (fun q hq => hfull q (List.mem_reverse.1 hq))]
  -- 5. injectivity of `f`
  refine ⟨l.reverse, ?_, ?_⟩
  have hcol : ∀ a : V4, (l.reverse.map fun i => refl (v i)).prod *ᵥ Pi.single a 1 =
      L *ᵥ Pi.single a 1 := by
    intro a
    apply fRow_injective hv
    rw [← rowAct_flatMap_pairOf_fRowG hD, ← hact, hks' a]
  ext i j
  have := congrFun (hcol j) i
  simpa [mulVec_single_one] using this
  · rw [List.length_reverse, hl, List.length_map, List.length_reverse]
    exact two_mul_length_le_of_full ks hfull

end Syl

/-! ### The stage-2 instance -/

section Inst

variable {m : ℕ} {v : Fin m → V4 → ℤ}

/-- **Metric extraction** (`m ≥ 3` even, normals `≡ vec(1)` and `L ≡ 1` mod 4): a mutation word of length `d`
between the stage-2 quivers of `X` and of `L X` yields `ℓ` reflections with product `L` and `4 ℓ ≤ d`. -/
theorem refl_len_SC2m (hv : FrameHyp m v) (hm : Even m) (hm3 : 3 ≤ m)
    (hv4 : ∀ i q, ((v i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4)) (L L' : Matrix V4 V4 ℤ)
    (h1 : L * L' = 1) (h2 : L' * L = 1) (hL4 : red4 L = 1) {ks : List (Fin (NSC2of m))}
    {π : Equiv.Perm (Fin (NSC2of m))}
    (h : mutateSeq ks (quiverOfSC2m v fun a => fRow v (Pi.single a 1)) =
      relabel π (quiverOfSC2m v fun a => fRow v (L *ᵥ Pi.single a 1))) :
    ∃ l : List (Fin m), (l.map fun i => refl (v i)).prod = L ∧ 4 * l.length ≤ ks.length := by
  set X : V4 → Fin m × Bool → ℤ := fun a => fRow v (Pi.single a 1) with hX
  set Y : V4 → Fin m × Bool → ℤ := fun a => fRow v (L *ᵥ Pi.single a 1) with hY
  have hE := ehyp_EmatQ v hv
  have hD : Dof (EmatQ v) = DmatQ v := (DmatQ_eq_Dof v hv).symm
  have hnz : ∀ f, ∃ a, MSC (EmatQ v) (noMark m) X FSC2 (Sum.inr f) (Sum.inl a) ≠ 0 := by
    intro f
    rcases f with e | c
    · exact e.elim
    have hne : X c ≠ 0 := by
      intro h0
      have : (Pi.single c 1 : V4 → ℤ) = 0 := by
        apply Frame.fRow_injective hv
        rw [fRow_zero]; exact h0
      have := congrFun this c
      simp at this
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hne
    refine ⟨(t, false), ?_⟩
    simp only [MSC_fm, frSC_inr]
    exact mul_ne_zero (by norm_num) ht
  -- undo the numbering
  set e := eSC2g m with he
  have hg : gmutateSeq (ks.map e.symm) (scale (lamG (p2 m)) (MSC (EmatQ v) (noMark m) X FSC2)) =
      grelabel ((e.permCongr).symm π) (scale (lamG (p2 m)) (MSC (EmatQ v) (noMark m) Y FSC2)) := by
    apply (reindex e e).injective
    rw [reindex_gmutateSeq, List.map_map, reindex_grelabel, Equiv.apply_symm_apply]
    have : (e ∘ e.symm) = id := by funext x; simp
    rw [this, List.map_id]
    exact h
  have hfix := gMutEquiv_self_len (rowHypS_MSC hv X) (rowHypS_MSC hv Y)
    (sum_MSC2 (fun c i => fRow_anti v _ i)) (inc_MSC2 hv X) hnz (QP_MSC2 Y) (ind_MSC2 v hv h2)
    p2_injective p2_big p2_odd hg
  rw [List.length_map] at hfix
  rcases rowOrbit_pm_len hm3 hE (EmatQ_mulVec_inj hv hm)
      (fun s t hst => EmatQ_ne_zero hv hst) EmatQ_blk
      (fun i j hij b' => abs_EmatQ_flip_left hv hij b')
      (fun i j hij b => abs_EmatQ_flip_right hv hij b) smq
      (fun i j hij b b' => smq_le hv hij b b') (fun i j hij => smq_attained hv hij)
      (fun i j k l h => smq_inj h) FSC2_skew (fun c i => fRow_anti v _ i) hfix with
    ⟨ls, hls, hls2⟩ | ⟨ls, hls, hls2⟩
  · obtain ⟨l, hl, hl2⟩ := frame_lenG hv (dhyp_DmatQ v hv) L L' h1 h2 ls
      (fun a => by rw [← hD]; exact hls a)
    exact ⟨l, hl, by omega⟩
  · exfalso
    have hro' : RowOrbit (Dof (EmatQ v)) X (fun a => fRow v ((-L) *ᵥ Pi.single a 1)) := by
      refine ⟨ls, fun c => ?_⟩
      show rowAct (Dof (EmatQ v)) ls (X c) = fRow v ((-L) *ᵥ Pi.single c 1)
      have := hls c
      rw [rowAct_neg] at this
      have e2 : fRow v ((-L) *ᵥ Pi.single c 1) = -(Y c) := by rw [neg_mulVec, fRow_neg']
      rw [e2, ← this, neg_neg]
    have hmem := (frame_iffQ' hv (-L) (-L') (by rw [neg_mul_neg, h1])
      (by rw [neg_mul_neg, h2])).1 hro'
    exact neg_not_prod_refl hv4 hL4 hmem

end Inst

/-! ### The instance of a presentation -/

section T1

variable {k : ℕ} (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))

/-- **Metric extraction for a presentation**: a mutation word of length `d` from the source to the target of `u`
yields a word of `ℓ` reflections with product `L_u` and `4 ℓ ≤ d`. -/
theorem refl_len_of_mutateSeq (u : WordProblem.Word (k + 1)) {ks : List (Fin (NSC2 rels))}
    {π : Equiv.Perm (Fin (NSC2 rels))}
    (h : mutateSeq ks (quiverOfSC2 ρ rels (XTP ρ rels)) = relabel π (quiverOfSC2 ρ rels (YTP ρ rels u))) :
    ∃ l : List (Fin (mTP rels)), (l.map fun i => refl (ρ.vTP rels i)).prod = ρ.LTP rels u ∧
      4 * l.length ≤ ks.length :=
  refl_len_SC2m (ρ.frameHyp_vTP rels) (mTP_even rels) (by have := mTP_ge rels; omega) (vTP_mod4 ρ rels) _ _
    (ρ.LTP_mul_inv rels u) (ρ.LTP_inv_mul rels u) (LTP_mod4 ρ rels u) h

end T1

end Tang
