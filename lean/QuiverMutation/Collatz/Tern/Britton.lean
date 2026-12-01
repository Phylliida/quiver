import QuiverMutation.Collatz.Tern.ExtWalk
import QuiverMutation.Collatz.Tern.Group
import QuiverMutation.Collatz.BrittonCount

/-!
# Quantitative Britton for the ternary tower: `|b_n|_H ≥ 2 δ(n) + 1`

`docs/collatz/BAND-BLUEPRINT.md`, §8a (I). The graded-Britton argument of D3 (`Collatz/BrittonCount.lean`,
`Collatz/GradedHNN.lean`, generic in the tower) at `tern3Tower`, with the radius-graded subgroups
`Aρ3 ρ = T_{ball3 ρ}` (level `0`, index in the extended ball of radius `ρ` on `ℤ[1/3]`). Extended distance from an
integer dominates `cdist` (`cdist_le_ext`, first-integer projection).

* `EWithin`, `eball`, **`cdist_le_ext`**;
* `hgen3`, `heval3`, **`heval3_length_ge : heval3 w = b_n → 2 δ(n) + 1 ≤ |w|`**;
* `hlen3`, **`hlen3_bx_ge`**, **`hlen3_gen_mul_bound`**.
-/

namespace Collatz.Tern

open WordProblem Multiplicative Collatz GradedHNN HNNExtension

/-! ### Extended balls -/

/-- `x` is at extended undirected distance at most `ℓ` from `1`. -/
inductive EWithin : ℕ → Z3 → Prop
  | base : EWithin 0 1
  | mono {ℓ : ℕ} {x : Z3} : EWithin ℓ x → EWithin (ℓ + 1) x
  | step {ℓ : ℕ} {x y : Z3} : EWithin ℓ x → (EStep x y ∨ EStep y x) → EWithin (ℓ + 1) y

/-- The extended ball. -/
def eball (ρ : ℕ) : Set Z3 := {x | EWithin ρ x}

theorem EWithin.le {ℓ ℓ' : ℕ} {x : Z3} (h : EWithin ℓ x) (hle : ℓ ≤ ℓ') : EWithin ℓ' x := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem eball_mono {ρ ρ' : ℕ} (h : ρ ≤ ρ') : eball ρ ⊆ eball ρ' := fun _ hx => EWithin.le hx h

theorem eball_adj {ρ : ℕ} {x y : Z3} (hx : x ∈ eball ρ) (h : EStep x y ∨ EStep y x) : y ∈ eball (ρ + 1) :=
  EWithin.step hx h

theorem one_mem_eball (ρ : ℕ) : (1 : Z3) ∈ eball ρ := EWithin.le EWithin.base (Nat.zero_le ρ)

/-- **Extended walks from an integer are at least as long as `δ`.** -/
theorem cdist_le_ext {ℓ : ℕ} {n : ℤ} (h : EWithin ℓ (n : Z3)) : cdist n ≤ ℓ := by
  have key : ∀ (ℓ : ℕ) (x : Z3), EWithin ℓ x → ∃ hx : x ∈ C1, Within ℓ (proj x (reachInt_of_mem hx)) := by
    intro ℓ x hw
    induction hw with
    | base =>
      refine ⟨Relation.EqvGen.refl _, ?_⟩
      have := proj_coe 1 (reachInt_of_mem (Relation.EqvGen.refl _))
      simp only [Int.cast_one] at this
      rw [this]
      exact Within.base
    | mono _ ih =>
      obtain ⟨hx, hw⟩ := ih
      exact ⟨hx, hw.mono⟩
    | @step ℓ x y _ hxy ih =>
      obtain ⟨hx, hw⟩ := ih
      rcases hxy with hs | hs
      · -- `y = Cext x`
        rw [eStep_iff] at hs
        subst hs
        have hx' : Cext x ∈ C1 := (mem_C1_of_step ((eStep_iff x _).2 rfl)).1 hx
        refine ⟨hx', ?_⟩
        by_cases hint : ∃ m : ℤ, x = (m : Z3)
        · obtain ⟨m, rfl⟩ := hint
          have e1 : proj (m : Z3) (reachInt_of_mem hx) = m := proj_coe m _
          have e2 : proj (Cext (m : Z3)) (reachInt_of_mem hx') = Cint m := by
            have : Cext (m : Z3) = ((Cint m : ℤ) : Z3) := Cext_coe m
            revert hx'
            rw [this]
            intro hx'
            exact proj_coe _ _
          rw [e1] at hw
          rw [e2]
          exact hw.step (Or.inl ((cStep_iff m _).2 rfl))
        · push_neg at hint
          rw [proj_Cext (reachInt_of_mem hx) hint]
          exact hw.mono
      · -- `x = Cext y`
        rw [eStep_iff] at hs
        subst hs
        have hy : y ∈ C1 := (mem_C1_of_step ((eStep_iff y _).2 rfl)).2 hx
        refine ⟨hy, ?_⟩
        by_cases hint : ∃ m : ℤ, y = (m : Z3)
        · obtain ⟨m, rfl⟩ := hint
          have e1 : proj (m : Z3) (reachInt_of_mem hy) = m := proj_coe m _
          have e2 : proj (Cext (m : Z3)) (reachInt_of_mem hx) = Cint m := by
            have : Cext (m : Z3) = ((Cint m : ℤ) : Z3) := Cext_coe m
            revert hx
            rw [this]
            intro hx hw
            exact proj_coe _ _
          rw [e2] at hw
          rw [e1]
          exact hw.step (Or.inr ((cStep_iff m _).2 rfl))
        · push_neg at hint
          rw [proj_Cext (reachInt_of_mem hy) hint] at hw
          exact hw.mono
  obtain ⟨hx, hw⟩ := key ℓ _ h
  rw [proj_coe] at hw
  exact cdist_le hw

/-! ### The graded subgroups -/

/-- Level `0`, index in the extended ball of radius `ρ`. -/
def ball3 (ρ : ℕ) : Set Γ := {γ | γ.right = 1 ∧ toAdd γ.left ∈ eball ρ}

/-- `A ρ = T_{ball3 ρ}`. -/
noncomputable def Aρ3 (ρ : ℕ) : Subgroup B3 := TS3 (ball3 ρ)

theorem Cl3_mono {S S' : Set Γ} (h : S ⊆ S') : Cl3 S ≤ Cl3 S' :=
  Subgroup.closure_mono (Set.image_mono h)

theorem Aρ3_mono : Monotone Aρ3 := fun ρ ρ' h x hx => by
  rw [Aρ3, mem_TS3_iff] at hx ⊢
  have hsub : ball3 ρ ⊆ ball3 ρ' := fun γ hγ => ⟨hγ.1, eball_mono h hγ.2⟩
  exact ⟨hx.1, Cl3_mono hsub hx.2⟩

theorem mem_eaff_ball3 (M c : ℤ) (γ : Γ) (ρ : ℕ) :
    eaff M c γ ∈ ball3 ρ ↔ γ.right = 1 ∧ (M : Z3) * toAdd γ.left + (c : Z3) ∈ eball ρ := by
  simp only [ball3, Set.mem_setOf_eq, eaff_right, eaff_left']
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, toAdd_one, mul3_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h1, toAdd_one, mul3_zero]
    exact h2

/-- A datum whose index maps are extended Collatz edges is graded. -/
theorem datum3_graded {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0)
    (hadj : ∀ x : Z3, EStep ((M₁ : Z3) * x + c₁) ((M₂ : Z3) * x + c₂) ∨
      EStep ((M₂ : Z3) * x + c₂) ((M₁ : Z3) * x + c₁)) :
    Graded Aρ3 (datum3 M₁ c₁ M₂ c₂ h₁ h₂) := by
  have hsub : ∀ ρ, eaff M₁ c₁ ⁻¹' ball3 ρ ⊆ eaff M₂ c₂ ⁻¹' ball3 (ρ + 1) := by
    intro ρ γ hγ
    simp only [Set.mem_preimage, mem_eaff_ball3] at hγ ⊢
    exact ⟨hγ.1, eball_adj hγ.2 (hadj _)⟩
  have hsub' : ∀ ρ, eaff M₂ c₂ ⁻¹' ball3 ρ ⊆ eaff M₁ c₁ ⁻¹' ball3 (ρ + 1) := by
    intro ρ γ hγ
    simp only [Set.mem_preimage, mem_eaff_ball3] at hγ ⊢
    exact ⟨hγ.1, eball_adj hγ.2 (hadj _).symm⟩
  constructor
  · rintro ⟨_, g, rfl⟩ ρ hg
    rw [datum3_φ]
    rw [Aρ3, θ3_mem_TS3_iff _ c₁ h₁] at hg
    rw [Aρ3, θ3_mem_TS3_iff _ c₂ h₂]
    exact ⟨hg.1, Cl3_mono (hsub ρ) hg.2⟩
  · rintro ⟨_, g, rfl⟩ ρ hg
    have hH : θ3 M₁ c₁ g ∈ (datum3 M₁ c₁ M₂ c₂ h₁ h₂).H := ⟨g, rfl⟩
    have e : (datum3 M₁ c₁ M₂ c₂ h₁ h₂).φ.symm ⟨θ3 M₂ c₂ g, ⟨g, rfl⟩⟩ = ⟨θ3 M₁ c₁ g, hH⟩ := by
      rw [MulEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [datum3_φ]
    rw [e]
    rw [Aρ3, θ3_mem_TS3_iff _ c₂ h₂] at hg
    rw [Aρ3, θ3_mem_TS3_iff _ c₁ h₁]
    exact ⟨hg.1, Cl3_mono (hsub' ρ) hg.2⟩

theorem tern3Data_graded : ∀ d ∈ tern3Data, Graded Aρ3 d := by
  intro d hd
  simp only [tern3Data, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · refine datum3_graded one_ne_zero two_ne_zero fun x => Or.inr (Or.inl ?_)
    push_cast; ring
  · refine datum3_graded (by norm_num) two_ne_zero fun x => Or.inr (Or.inr ⟨x, ?_, ?_⟩)
    · push_cast; ring
    · push_cast; ring

/-! ### Words in `H = ⟨b₁, t, s⟩` -/

/-- The generators `b₁, t, s` of `H`. -/
noncomputable def hgen3 : Fin 3 → tern3Tower.P := ![tern3Tower.emb (bx 1), tL3, sL3]

/-- The value of a word in the generators of `H`. -/
noncomputable def heval3 (w : List (Fin 3 × Bool)) : tern3Tower.P :=
  (w.map fun p => if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹).prod

theorem heval3_cons (p : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    heval3 (p :: w) = (if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * heval3 w := by
  simp [heval3]

theorem heval3_append (w w' : List (Fin 3 × Bool)) : heval3 (w ++ w') = heval3 w * heval3 w' := by
  simp [heval3, List.map_append, List.prod_append]

theorem tL3_mem_letters : tL3 ∈ tern3Tower.letters :=
  Tower.letter_mem _ (by rw [tern3Tower_letters]; decide)

theorem sL3_mem_letters : sL3 ∈ tern3Tower.letters :=
  Tower.letter_mem _ (by rw [tern3Tower_letters]; decide)

theorem bx1_mem_A0 : bx 1 ∈ Aρ3 0 := by
  rw [Aρ3, bx, bb3_mem_TS3]
  exact ⟨rfl, one_mem_eball 0⟩

theorem TC_heval3 (w : List (Fin 3 × Bool)) : TC Aρ3 tern3Data (heval3 w) 0 (nStable w) := by
  induction w with
  | nil => simpa [heval3, nStable] using TC_emb (A := Aρ3) tern3Data 1 0 (one_mem _)
  | cons p w ih =>
    rw [heval3_cons]
    obtain ⟨i, b⟩ := p
    have hletter : TC Aρ3 tern3Data (if b then hgen3 i else (hgen3 i)⁻¹) 0 (if i = 0 then 0 else 1) := by
      fin_cases i
      · cases b
        · simpa [hgen3] using TC_emb (A := Aρ3) tern3Data (bx 1)⁻¹ 0 (inv_mem bx1_mem_A0)
        · simpa [hgen3] using TC_emb (A := Aρ3) tern3Data (bx 1) 0 bx1_mem_A0
      · have := TC_letter (A := Aρ3) tern3Data tL3 tL3_mem_letters 0
        cases b
        · simpa [hgen3] using this.2
        · simpa [hgen3] using this.1
      · have := TC_letter (A := Aρ3) tern3Data sL3 sL3_mem_letters 0
        cases b
        · simpa [hgen3] using this.2
        · simpa [hgen3] using this.1
    have := TC_mul tern3Data _ _ 0 _ _ hletter ih
    refine TC_mono Aρ3_mono tern3Data _ 0 0 _ _ this le_rfl ?_
    simp only [nStable, List.filter_cons]
    by_cases h : i = 0 <;> simp [h] <;> omega

/-- **A word for `b_n` has at least `2 δ(n)` stable letters.** -/
theorem two_mul_cdist_le_nStable3 {n : ℤ} {w : List (Fin 3 × Bool)}
    (hw : heval3 w = tern3Tower.emb (bx n)) : 2 * cdist n ≤ nStable w := by
  have h := TC_heval3 w
  rw [hw] at h
  obtain ⟨ρ', hρ', hle⟩ := TC_claim Aρ3_mono tern3Data tern3Data_graded (bx n) 0 (nStable w) h
  rw [Aρ3, bx, bb3_mem_TS3] at hρ'
  have hn : EWithin ρ' (n : Z3) := by simpa using hρ'.2
  have := cdist_le_ext hn
  omega

theorem mem_letters3 {x : tern3Tower.P} (hx : x ∈ tern3Tower.letters) : x = tL3 ∨ x = sL3 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h2 := tern3Tower_letters
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · left; show _ = tern3Tower.letters.getD 0 1; rw [List.getD_eq_getElem _ _ hi]
  · right; show _ = tern3Tower.letters.getD 1 1; rw [List.getD_eq_getElem _ _ hi]

theorem bx_ne_one (x : Z3) : bx x ≠ 1 := by
  intro h
  have := congrArg SemidirectProduct.left h
  simp [bx, bb3] at this

theorem heval3_mem_closure_bot : ∀ (w : List (Fin 3 × Bool)), (∀ p ∈ w, p.1 ≠ 0) →
    heval3 w ∈ tern3Tower.closure ⊥
  | [], _ => one_mem _
  | p :: w, hall => by
    rw [heval3_cons]
    refine mul_mem ?_ (heval3_mem_closure_bot w fun q hq => hall q (List.mem_cons_of_mem _ hq))
    obtain ⟨i, b⟩ := p
    have hi := hall (i, b) List.mem_cons_self
    have hgi : hgen3 i ∈ tern3Tower.closure ⊥ := by
      fin_cases i
      · exact absurd rfl hi
      · exact Subgroup.subset_closure (Or.inr tL3_mem_letters)
      · exact Subgroup.subset_closure (Or.inr sL3_mem_letters)
    cases b
    · exact inv_mem hgi
    · exact hgi

/-- **A word for `b_n` contains a letter `b₁^{±1}`.** -/
theorem one_le_nB3 {n : ℤ} {w : List (Fin 3 × Bool)} (hw : heval3 w = tern3Tower.emb (bx n)) : 1 ≤ nB w := by
  by_contra h0
  have hall : ∀ p ∈ w, p.1 ≠ 0 := by
    intro p hp hp0
    have : p ∈ w.filter fun p => p.1 = 0 := List.mem_filter.2 ⟨hp, by simp [hp0]⟩
    have hpos : 0 < nB w := List.length_pos_of_mem this
    omega
  have hmem := heval3_mem_closure_bot w hall
  rw [hw] at hmem
  have hgood : ∀ d ∈ tern3Data, ∀ h : d.H,
      (h : B3) ∈ (⊥ : Subgroup B3) ↔ (d.φ h : B3) ∈ (⊥ : Subgroup B3) := by
    intro d _ h
    simp only [Subgroup.mem_bot]
    constructor
    · intro e
      have : h = 1 := Subtype.ext e
      rw [this, map_one]; rfl
    · intro e
      have : d.φ h = 1 := Subtype.ext e
      rw [MulEquiv.map_eq_one_iff] at this
      rw [this]; rfl
  have := (tower_good tern3Data ⊥ hgood (bx n)).1 hmem
  exact bx_ne_one n (Subgroup.mem_bot.1 this)

/-- **`2 δ(n) + 1 ≤ |w|`** for every word `w` in `b₁, t, s` with value `b_n`. -/
theorem heval3_length_ge {n : ℤ} {w : List (Fin 3 × Bool)} (hw : heval3 w = tern3Tower.emb (bx n)) :
    2 * cdist n + 1 ≤ w.length := by
  rw [length_eq_nStable_add_nB]
  have := two_mul_cdist_le_nStable3 hw
  have := one_le_nB3 hw
  omega

/-! ### The word length on `H` -/

open Classical in
/-- The word length in `b₁^{±1}, t^{±1}, s^{±1}` (`0` off `H`). -/
noncomputable def hlen3 (k : tern3Tower.P) : ℕ :=
  if h : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval3 w = k ∧ w.length = ℓ then Nat.find h else 0

theorem hlen3_spec {k : tern3Tower.P} (h : ∃ w, heval3 w = k) :
    ∃ w, heval3 w = k ∧ w.length = hlen3 k := by
  classical
  have h' : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval3 w = k ∧ w.length = ℓ := by
    obtain ⟨w, hw⟩ := h; exact ⟨w.length, w, hw, rfl⟩
  rw [hlen3, dif_pos h']
  exact Nat.find_spec h'

theorem hlen3_le {k : tern3Tower.P} {w : List (Fin 3 × Bool)} (hw : heval3 w = k) : hlen3 k ≤ w.length := by
  classical
  have h' : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval3 w = k ∧ w.length = ℓ := ⟨w.length, w, hw, rfl⟩
  rw [hlen3, dif_pos h']
  exact Nat.find_min' h' ⟨w, hw, rfl⟩

theorem hlen3_of_not {k : tern3Tower.P} (h : ¬ ∃ w, heval3 w = k) : hlen3 k = 0 := by
  classical
  have h' : ¬ ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval3 w = k ∧ w.length = ℓ := by
    rintro ⟨ℓ, w, hw, -⟩; exact h ⟨w, hw⟩
  rw [hlen3, dif_neg h']

theorem heval3_inv : ∀ (w : List (Fin 3 × Bool)),
    heval3 ((w.map fun p => (p.1, !p.2)).reverse) = (heval3 w)⁻¹
  | [] => by simp [heval3]
  | p :: w => by
    rw [List.map_cons, List.reverse_cons, heval3_append, heval3_inv w]
    rw [show heval3 (p :: w) = _ * heval3 w from heval3_cons p w, mul_inv_rev]
    congr 1
    obtain ⟨i, b⟩ := p
    cases b <;> simp [heval3]

theorem exists_heval3_of_mem {k : tern3Tower.P} (hk : k ∈ tGen3) : ∃ w, heval3 w = k := by
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨[(0, true)], by simp [heval3, hgen3, hx]⟩
    · rcases mem_letters3 hx with rfl | rfl
      · exact ⟨[(1, true)], by simp [heval3, hgen3]⟩
      · exact ⟨[(2, true)], by simp [heval3, hgen3]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w ++ w', heval3_append w w'⟩
  | inv x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨_, heval3_inv w⟩

/-- **`|b_n|_H ≥ 2 δ(n) + 1`** on the ternary tower. -/
theorem hlen3_bx_ge {n : ℤ} (hn : n ∈ compOne) : 2 * cdist n + 1 ≤ hlen3 (tern3Tower.emb (bx n)) := by
  have hmem : tern3Tower.emb (bx n) ∈ tGen3 := bx_mem_tGen3_of_mem ((ext_comp_iff n).2 hn)
  obtain ⟨w, hw, hlenw⟩ := hlen3_spec (exists_heval3_of_mem hmem)
  rw [← hlenw]
  exact heval3_length_ge hw

/-! ### Lipschitz bounds -/

theorem hlen3_gen_mul_le (p : Fin 3 × Bool) {k : tern3Tower.P} (hk : ∃ w, heval3 w = k) :
    hlen3 ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) ≤ hlen3 k + 1 := by
  obtain ⟨w, hw, hlw⟩ := hlen3_spec hk
  have := hlen3_le (k := (if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) (w := p :: w)
    (by rw [heval3_cons, hw])
  simp only [List.length_cons] at this
  omega

theorem mem_range_gen_mul3 (p : Fin 3 × Bool) {k : tern3Tower.P} :
    (∃ w, heval3 w = (if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) ↔ ∃ w, heval3 w = k := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(p.1, !p.2) :: w, ?_⟩
    rw [heval3_cons, hw]
    obtain ⟨i, b⟩ := p
    cases b <;> simp
  · rintro ⟨w, rfl⟩
    exact ⟨p :: w, heval3_cons p w⟩

/-- `|g k|_H ≤ |k|_H + 1` and `|k|_H ≤ |g k|_H + 1` for a generator `g^{±1}`. -/
theorem hlen3_gen_mul_bound (p : Fin 3 × Bool) (k : tern3Tower.P) :
    hlen3 ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) ≤ hlen3 k + 1 ∧
      hlen3 k ≤ hlen3 ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) + 1 := by
  by_cases hk : ∃ w, heval3 w = k
  · refine ⟨hlen3_gen_mul_le p hk, ?_⟩
    have hk' := (mem_range_gen_mul3 p).2 hk
    have := hlen3_gen_mul_le (p.1, !p.2) hk'
    have e : (if (p.1, !p.2).2 then hgen3 (p.1, !p.2).1 else (hgen3 (p.1, !p.2).1)⁻¹) *
        ((if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k) = k := by
      obtain ⟨i, b⟩ := p
      cases b <;> simp
    rw [e] at this
    exact this
  · have hk' : ¬ ∃ w, heval3 w = (if p.2 then hgen3 p.1 else (hgen3 p.1)⁻¹) * k :=
      fun h => hk ((mem_range_gen_mul3 p).1 h)
    rw [hlen3_of_not hk, hlen3_of_not hk']
    omega

end Collatz.Tern
