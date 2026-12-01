import QuiverMutation.Collatz.Tern.Base
import QuiverMutation.Collatz.Group

/-!
# The ternary Collatz group as a tower of HNN extensions

`docs/collatz/BAND-BLUEPRINT.md`, §2 (B1.3); the ternary analogue of `Collatz/Group.lean`.

Over `B3 = BS(1,3) ∗ ⟨b⟩`: the letter `t` (`θ3 1 0 g ↦ θ3 2 0 g`: `t a t⁻¹ = a²`, `t b t⁻¹ = b`, `t p t⁻¹ = p`) and
the letter `s` (`θ3 6 4 g ↦ θ3 2 1 g`: `s a⁶ s⁻¹ = a²`, `s b₄ s⁻¹ = b₁`, `s p s⁻¹ = p`). On level-`0` basis elements
`b_x = bx x` (`x ∈ ℤ[1/3]`) they act by the extended Collatz steps `x ↦ 2x`, `6k + 4 ↦ 2k + 1`.

`tGen3 = ⟨b₁, t, s⟩`, `CG3` its centralizing HNN extension (stable letter `c`), and

* **`collatz3_ac : [c, b_n] = 1 in CG3 ↔ n ∈ compOne`** (for `n : ℤ`).
-/

namespace Collatz.Tern

open WordProblem Multiplicative

/-! ### The data -/

/-- The HNN datum `θ3 M₁ c₁ g ↦ θ3 M₂ c₂ g`. -/
noncomputable def datum3 (M₁ c₁ M₂ c₂ : ℤ) (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) : HNNData B3 :=
  ⟨(θ3 M₁ c₁).range, (θ3 M₂ c₂).range,
    (MonoidHom.ofInjective (θ3_injective c₁ h₁)).symm.trans
      (MonoidHom.ofInjective (θ3_injective c₂ h₂))⟩

theorem datum3_φ {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) (g : B3)
    (h : θ3 M₁ c₁ g ∈ (datum3 M₁ c₁ M₂ c₂ h₁ h₂).H) :
    ((datum3 M₁ c₁ M₂ c₂ h₁ h₂).φ ⟨θ3 M₁ c₁ g, h⟩ : B3) = θ3 M₂ c₂ g := by
  have e : (⟨θ3 M₁ c₁ g, h⟩ : (datum3 M₁ c₁ M₂ c₂ h₁ h₂).H) =
      MonoidHom.ofInjective (θ3_injective c₁ h₁) g :=
    Subtype.ext (MonoidHom.ofInjective_apply _).symm
  rw [e]
  show ((MonoidHom.ofInjective (θ3_injective c₂ h₂))
    ((MonoidHom.ofInjective (θ3_injective c₁ h₁)).symm
      (MonoidHom.ofInjective (θ3_injective c₁ h₁) g)) : B3) = _
  rw [MulEquiv.symm_apply_apply, MonoidHom.ofInjective_apply]

/-- `t`: `t a t⁻¹ = a²`, `t b t⁻¹ = b`, `t p t⁻¹ = p`. -/
noncomputable def tDatum3 : HNNData B3 := datum3 1 0 2 0 one_ne_zero two_ne_zero

/-- `s`: `s a⁶ s⁻¹ = a²`, `s b₄ s⁻¹ = b₁`, `s p s⁻¹ = p`. -/
noncomputable def sDatum3 : HNNData B3 := datum3 6 4 2 1 (by norm_num) two_ne_zero

noncomputable def tern3Data : List (HNNData B3) := [tDatum3, sDatum3]

/-- The tower `⟨a, p, b, t, s | p a p⁻¹ = a³, …⟩`. -/
noncomputable def tern3Tower : Tower B3 := tower B3 tern3Data

noncomputable def tL3 : tern3Tower.P := tern3Tower.letter 0
noncomputable def sL3 : tern3Tower.P := tern3Tower.letter 1

theorem tower3_datum_rel (i : ℕ) (hi : i < tern3Data.length) {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0)
    (h₂ : M₂ ≠ 0) (hd : tern3Data[i] = datum3 M₁ c₁ M₂ c₂ h₁ h₂) (g : B3) :
    tern3Tower.letter i * tern3Tower.emb (θ3 M₁ c₁ g) =
      tern3Tower.emb (θ3 M₂ c₂ g) * tern3Tower.letter i := by
  have key : ∀ (d : HNNData B3), tern3Data[i] = d → ∀ h : d.H,
      tern3Tower.letter i * tern3Tower.emb h = tern3Tower.emb (d.φ h) * tern3Tower.letter i := by
    intro d hd' h
    subst hd'
    exact tower_letter_rel tern3Data i hi h
  have := key _ hd ⟨θ3 M₁ c₁ g, ⟨g, rfl⟩⟩
  rwa [datum3_φ] at this

theorem tL3_rel (g : B3) : tL3 * tern3Tower.emb (θ3 1 0 g) = tern3Tower.emb (θ3 2 0 g) * tL3 :=
  tower3_datum_rel 0 (by decide) one_ne_zero two_ne_zero rfl g

theorem sL3_rel (g : B3) : sL3 * tern3Tower.emb (θ3 6 4 g) = tern3Tower.emb (θ3 2 1 g) * sL3 :=
  tower3_datum_rel 1 (by decide) (by norm_num) two_ne_zero rfl g

/-! ### Level-zero basis elements -/

/-- `b_x` (`x ∈ ℤ[1/3]`, level `0`). -/
noncomputable def bx (x : Z3) : B3 := bb3 (SemidirectProduct.inl (ofAdd x))

theorem eaff_inl (M c : ℤ) (x : Z3) :
    eaff M c (SemidirectProduct.inl (ofAdd x)) = SemidirectProduct.inl (ofAdd ((M : Z3) * x + c)) := by
  rw [eaff, θΓ, SemidirectProduct.map_inl, cΓ, aΓ_zpow, ← map_mul]
  rfl

theorem θ3_bx (M c : ℤ) (x : Z3) : θ3 M c (bx x) = bx ((M : Z3) * x + c) := by
  rw [bx, θ3_bb3, eaff_inl]; rfl

theorem tL3_bx (x : Z3) : tL3 * tern3Tower.emb (bx x) = tern3Tower.emb (bx (2 * x)) * tL3 := by
  have := tL3_rel (bx x)
  rw [θ3_bx, θ3_bx] at this
  simpa using this

theorem sL3_bx (k : Z3) :
    sL3 * tern3Tower.emb (bx (6 * k + 4)) = tern3Tower.emb (bx (2 * k + 1)) * sL3 := by
  have := sL3_rel (bx k)
  rw [θ3_bx, θ3_bx] at this
  have e1 : ((6 : ℤ) : Z3) * k + ((4 : ℤ) : Z3) = 6 * k + 4 := by push_cast; ring
  have e2 : ((2 : ℤ) : Z3) * k + ((1 : ℤ) : Z3) = 2 * k + 1 := by push_cast; ring
  rwa [e1, e2] at this

/-! ### `⟨b₁, t, s⟩` and the `c`-extension -/

/-- `tGen3 = ⟨b₁, t, s⟩`. -/
noncomputable def tGen3 : Subgroup tern3Tower.P :=
  Subgroup.closure ({tern3Tower.emb (bx 1)} ∪ {x | x ∈ tern3Tower.letters})

/-- The ternary Collatz group model: the HNN extension centralizing `tGen3` (stable letter `c`). -/
abbrev CG3 := HNNExtension tern3Tower.P tGen3 tGen3 (MulEquiv.refl _)

theorem tern3Tower_letters : tern3Tower.letters.length = 2 := by
  rw [tern3Tower, tower_letters_length]; rfl

theorem tL3_mem : tL3 ∈ tGen3 :=
  Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by rw [tern3Tower_letters]; decide)))

theorem sL3_mem : sL3 ∈ tGen3 :=
  Subgroup.subset_closure (Or.inr (Tower.letter_mem _ (by rw [tern3Tower_letters]; decide)))

theorem bx1_mem : tern3Tower.emb (bx 1) ∈ tGen3 := Subgroup.subset_closure (Or.inl rfl)

theorem bx_mem_tGen3_iff_of_step {m n : Z3} (h : EStep m n) :
    tern3Tower.emb (bx m) ∈ tGen3 ↔ tern3Tower.emb (bx n) ∈ tGen3 := by
  rcases h with rfl | ⟨k, rfl, rfl⟩
  · exact (Collatz.mem_iff_of_conj tL3_mem (tL3_bx n)).symm
  · exact (Collatz.mem_iff_of_conj sL3_mem (sL3_bx k)).symm

theorem bx_mem_tGen3_of_mem {x : Z3} (hx : x ∈ C1) : tern3Tower.emb (bx x) ∈ tGen3 := by
  have key : ∀ y z : Z3, Relation.EqvGen EStep y z →
      (tern3Tower.emb (bx y) ∈ tGen3 ↔ tern3Tower.emb (bx z) ∈ tGen3) := by
    intro y z hyz
    induction hyz with
    | rel y z h => exact bx_mem_tGen3_iff_of_step h
    | refl y => exact Iff.rfl
    | symm y z _ ih => exact ih.symm
    | trans y z w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (key x 1 hx).2 bx1_mem

/-- The good set: level `0`, index in the extended component of `1`. -/
def S3 : Set Γ := {γ | γ.right = 1 ∧ toAdd γ.left ∈ C1}

theorem eaff_left' (M c : ℤ) (γ : Γ) :
    toAdd (eaff M c γ).left = (M : Z3) * toAdd γ.left + mul3 (toAdd γ.right) (c : Z3) := by
  apply Subtype.ext
  rw [eaff_left]
  simp [mul3_coe]

theorem mem_eaff_S3 (M c : ℤ) (γ : Γ) :
    eaff M c γ ∈ S3 ↔ γ.right = 1 ∧ (M : Z3) * toAdd γ.left + (c : Z3) ∈ C1 := by
  simp only [S3, Set.mem_setOf_eq, eaff_right, eaff_left']
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, toAdd_one, mul3_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, toAdd_one, mul3_zero]
    exact h2

theorem bx1_mem_TS : bx 1 ∈ TS3 S3 := by
  rw [bx, bb3_mem_TS3]
  exact ⟨rfl, Relation.EqvGen.refl _⟩

theorem tGen3_le : tGen3 ≤ tern3Tower.closure (TS3 S3) := by
  rw [tGen3, Subgroup.closure_le]
  rintro x (hx | hx)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subgroup.subset_closure (Or.inl ⟨bx 1, bx1_mem_TS, rfl⟩)
  · exact Subgroup.subset_closure (Or.inr hx)

theorem datum3_good (S : Set Γ) {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0)
    (hpre : eaff M₁ c₁ ⁻¹' S = eaff M₂ c₂ ⁻¹' S) :
    ∀ h : (datum3 M₁ c₁ M₂ c₂ h₁ h₂).H,
      (h : B3) ∈ TS3 S ↔ ((datum3 M₁ c₁ M₂ c₂ h₁ h₂).φ h : B3) ∈ TS3 S := by
  rintro ⟨_, g, rfl⟩
  rw [datum3_φ]
  exact θ3_mem_TS3_iff_of_preimage S h₁ h₂ hpre g

theorem tDatum3_good : ∀ h : tDatum3.H, (h : B3) ∈ TS3 S3 ↔ (tDatum3.φ h : B3) ∈ TS3 S3 := by
  refine datum3_good _ one_ne_zero two_ne_zero ?_
  ext γ
  simp only [Set.mem_preimage, mem_eaff_S3]
  refine and_congr_right fun _ => ?_
  simp only [Int.cast_one, one_mul, Int.cast_zero, add_zero, Int.cast_ofNat]
  exact (mem_C1_of_step (Or.inl rfl : EStep (2 * toAdd γ.left) (toAdd γ.left))).symm

theorem sDatum3_good : ∀ h : sDatum3.H, (h : B3) ∈ TS3 S3 ↔ (sDatum3.φ h : B3) ∈ TS3 S3 := by
  refine datum3_good _ (by norm_num) two_ne_zero ?_
  ext γ
  simp only [Set.mem_preimage, mem_eaff_S3]
  refine and_congr_right fun _ => ?_
  have e1 : ((6 : ℤ) : Z3) * toAdd γ.left + ((4 : ℤ) : Z3) = 6 * toAdd γ.left + 4 := by push_cast; ring
  have e2 : ((2 : ℤ) : Z3) * toAdd γ.left + ((1 : ℤ) : Z3) = 2 * toAdd γ.left + 1 := by push_cast; ring
  rw [e1, e2]
  exact (mem_C1_of_step (Or.inr ⟨toAdd γ.left, rfl, rfl⟩)).symm

theorem tern3Data_good :
    ∀ d ∈ tern3Data, ∀ h : d.H, (h : B3) ∈ TS3 S3 ↔ (d.φ h : B3) ∈ TS3 S3 := by
  intro d hd
  simp only [tern3Data, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact tDatum3_good
  · exact sDatum3_good

/-- `b_γ ∈ ⟨b₁, t, s⟩ ↔ γ ∈ S3`. -/
theorem bb3_mem_tGen3_iff (γ : Γ) : tern3Tower.emb (bb3 γ) ∈ tGen3 ↔ γ ∈ S3 := by
  constructor
  · intro h
    rw [← bb3_mem_TS3]
    exact (tower_good tern3Data (TS3 S3) tern3Data_good (bb3 γ)).1 (tGen3_le h)
  · rintro ⟨h1, h2⟩
    have hγ : γ = SemidirectProduct.inl (ofAdd (toAdd γ.left)) := by
      apply SemidirectProduct.ext
      · rfl
      · exact h1
    rw [hγ]
    exact bx_mem_tGen3_of_mem h2

/-- `b_n` in `CG3`. -/
noncomputable def bG3 (n : ℤ) : CG3 := HNNExtension.of (tern3Tower.emb (bb3 (aΓ ^ n)))

/-- **Ternary Collatz group theorem.** In `CG3`, `c` commutes with `b_n` iff `n ∈ compOne`. -/
theorem collatz3_ac (n : ℤ) :
    (HNNExtension.t : CG3) * bG3 n = bG3 n * HNNExtension.t ↔ n ∈ compOne := by
  rw [bG3, t_comm_iff, bb3_mem_tGen3_iff, aΓ_zpow]
  simp only [S3, Set.mem_setOf_eq, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
    toAdd_ofAdd, true_and]
  exact ext_comp_iff n

end Collatz.Tern
