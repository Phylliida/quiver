import QuiverMutation.SimpleDesc.Bridge1
import QuiverMutation.SimpleDesc.Stretch

/-!
# SDESC: concrete stretches, part 2 — the abstract stretch of a run

`stretchSD`: the fixed-column form of a concrete stretch; `Run.stretch_SF`: it satisfies the abstract facts `SF`
(`SDESC-PROOF.md` (S1)–(S4), Lemma 3.4, Lemma 3.5).
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite Matrix

variable {n : ℕ} {κ : Cfg}

/-- The pivot at time `ρ`. -/
def pivAt (E : ℕ → Mat n) (h : ℕ → Vec n) (y : Fin n) (ρ : ℕ) : Fin n :=
  ((choosePair (E ρ) (h ρ)).getD (y, y)).1

/-- The abstract stretch of a concrete stretch starting at `α` with target `y`. -/
noncomputable def stretchSD (κ : Cfg) (E : ℕ → Mat n) (h : ℕ → Vec n) (α : ℕ) (y : Fin n) : SD (Fin n) where
  S := stS (h α) y
  G := stG (symA (E α)) (stS (h α) y)
  w := h α
  K := κ.K
  p ρ := symA (E (α + ρ)) y
  H ρ := h (α + ρ) y
  piv ρ := pivAt E h y (α + ρ)
  δ ρ := ev (pivAt E h y (α + ρ)) + (search κ (E (α + ρ)) (h (α + ρ)) (pivAt E h y (α + ρ)) y).getD 0
  k ρ := kOf κ (E (α + ρ)) (h (α + ρ)) (pivAt E h y (α + ρ)) y
  a ρ := aOf κ (E (α + ρ)) (h (α + ρ)) (pivAt E h y (α + ρ)) y

/-- `β = e_x + k δ`. -/
lemma betaOf_eq (E : Mat n) (h : Vec n) (x y : Fin n) :
    betaOf κ E h x y = ev x + kOf κ E h x y • (ev x + (search κ E h x y).getD 0) := by
  rcases hs : search κ E h x y with _ | z
  · rw [betaOf_none hs, kOf_none hs]; simp
  · rw [betaOf_some hs]; simp only [Option.getD_some]
    funext c; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- **The shift binds at the pairing limit** (smallness rules out the height limit). -/
lemma shiftK_bind {E : Mat n} {h : Vec n} {x y : Fin n} {z : Vec n} (hpos : ∀ j, 0 < h j)
    (hz : ∀ c, 0 ≤ z c) (hk : 1 ≤ shiftK E h x y z)
    (hsmall : 4 * (h x + shiftK E h x y z * (h ⬝ᵥ (ev x + z))) < h y) :
    0 < -(symA E y ⬝ᵥ (ev x + z)) ∧
      symA E x y < 2 * (shiftK E h x y z + 1) * -(symA E y ⬝ᵥ (ev x + z)) := by
  have hg : 0 < h ⬝ᵥ (ev x + z) := by
    rw [dotProduct_add, dot_ev]; have := dot_nonneg_of_nonneg hpos hz; have := hpos x; omega
  set g := h ⬝ᵥ (ev x + z)
  set L := -(symA E y ⬝ᵥ (ev x + z)) with hL
  set kh := (h y - 2 * h x) / (2 * g)
  have hkh : h y - 2 * h x < (kh + 1) * (2 * g) := Int.lt_ediv_add_one_mul_self _ (by omega)
  have hkdef : shiftK E h x y z = if 0 < L then min kh (symA E x y / (2 * L)) else kh := rfl
  set k := shiftK E h x y z
  -- the height limit cannot bind
  have hnot : k ≠ kh := by
    intro e
    rw [← e] at hkh
    have : (k + 1) * g ≤ 2 * k * g := by nlinarith
    have := hpos x
    nlinarith
  by_cases hL0 : 0 < L
  · rw [if_pos hL0] at hkdef
    have hkp : k = symA E x y / (2 * L) := by
      rcases min_choice kh (symA E x y / (2 * L)) with h1 | h1
      · rw [h1] at hkdef; exact absurd hkdef hnot
      · rw [h1] at hkdef; exact hkdef
    refine ⟨hL0, ?_⟩
    have := Int.lt_ediv_add_one_mul_self (symA E x y) (show 0 < 2 * L by omega)
    rw [← hkp] at this; linarith
  · rw [if_neg hL0] at hkdef; exact absurd hkdef hnot

/-- Both limits hold at `k = 1` ⇒ `k ≥ 1`. -/
lemma shiftK_ge_one {E : Mat n} {h : Vec n} {x y : Fin n} {z : Vec n}
    (hg : 0 < h ⬝ᵥ (ev x + z)) (hh : 2 * (h x + h ⬝ᵥ (ev x + z)) ≤ h y)
    (hL : -(symA E y ⬝ᵥ (ev x + z)) ≤ 0 ∨ 2 * -(symA E y ⬝ᵥ (ev x + z)) ≤ symA E x y) :
    1 ≤ shiftK E h x y z := by
  have hkh : 1 ≤ (h y - 2 * h x) / (2 * h ⬝ᵥ (ev x + z)) := by
    rw [Int.le_ediv_iff_mul_le (by omega)]; linarith
  unfold shiftK
  simp only
  split_ifs with hL0
  · refine le_min hkh ?_
    rcases hL with h1 | h1
    · omega
    · rw [Int.le_ediv_iff_mul_le (by omega)]; linarith
  · exact hkh

namespace Run

variable {E : ℕ → Mat n} {h : ℕ → Vec n} {M : ℕ → Mat n} {L : ℕ} (R : Run κ E h M L)
include R

/-- `G`-pairings with vectors supported on the block are the current pairings. -/
lemma gv_stG {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ : ℕ} (h1 : α ≤ ρ) (h2 : ρ ≤ β) {v : Vec n}
    (hv : ∀ c, c ∉ stS (h α) y → v c = 0) {c : Fin n} (hcS : c ∈ stS (h α) y) :
    gv (stG (symA (E α)) (stS (h α) y)) v c = (v ᵥ* symA (E ρ)) c := by
  obtain ⟨-, i2, -⟩ := R.stretch_inv hβ hst hc ρ h1 h2
  unfold gv
  simp only [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun c' _ => ?_
  by_cases hc' : c' ∈ stS (h α) y
  · have hy : c ≠ y := (mem_filter.1 hcS).2.1
    have hy' : c' ≠ y := (mem_filter.1 hc').2.1
    simp only [stG, if_pos (And.intro hcS hc')]
    rw [← i2 c c' hy hy', symA_symm]; ring
  · rw [hv c' hc']; ring

/-- The data of one step of a stretch. -/
lemma setup {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ : ℕ} (h1 : α ≤ ρ) (h2 : ρ < β) :
    ∃ x, choosePair (E ρ) (h ρ) = some (x, y) ∧ pivAt E h y ρ = x ∧ UnitDiag (E ρ) ∧ (∀ j, 0 < h ρ j) ∧
      M ρ = colOp y (ev y - aOf κ (E ρ) (h ρ) x y • betaOf κ (E ρ) (h ρ) x y) ∧
      0 < hNew κ (E ρ) (h ρ) x y ∧
      4 * (aOf κ (E ρ) (h ρ) x y * (h ρ ⬝ᵥ betaOf κ (E ρ) (h ρ) x y)) < h ρ y ∧
      x ∈ stS (h α) y := by
  obtain ⟨x, hcx⟩ := R.stretch_pair hβ hst hc h1 h2
  obtain ⟨hd, hp⟩ := R.inv ρ (by omega)
  have hsm := (hst ρ h1 h2).1
  have hb := hsm y
  rw [R.hh ρ (by omega)] at hb
  obtain ⟨hM, hn, h4⟩ := small_step hd hp hcx (R.stp ρ (by omega)) hb
  have hpiv : pivAt E h y ρ = x := by simp [pivAt, hcx]
  refine ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, ?_⟩
  obtain ⟨-, -, -, h4x⟩ := R.small_facts (by omega) hsm hcx
  obtain ⟨-, -, i3⟩ := R.stretch_inv hβ hst hc ρ h1 h2.le
  refine mem_filter.2 ⟨mem_univ _, choosePair_ne hcx, ?_⟩
  have := hp x
  have := bin_lt_of_two_le (hp x) (by omega : 2 * h ρ x ≤ h ρ y)
  rwa [i3, i3] at this

/-- The eligible set is the abstract `V`. -/
lemma V_eq {α β : ℕ} (hβ : β ≤ L) (hst : IsStretch E h α β) {x₀ y : Fin n}
    (hc : choosePair (E α) (h α) = some (x₀, y)) {ρ' : ℕ} (hρ : α + ρ' < β) {x : Fin n}
    (hpiv : pivAt E h y (α + ρ') = x) :
    (stretchSD κ E h α y).V ρ' = univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true := by
  ext j
  rw [mem_filter, R.elig_iff hβ hst hc (by omega) hρ]
  simp only [SD.V, SD.R, stretchSD, mem_filter, mem_univ, true_and, hpiv]
  rw [symA_symm (E (α + ρ')) x y]

/-- **The abstract stretch of a concrete stretch satisfies `SF`.** -/
theorem stretch_SF {μ : ℤ} (hAB : AffBound n κ μ) {α β : ℕ} (hβ : β ≤ L) (hαβ : α < β)
    (hst : IsStretch E h α β) {x₀ y : Fin n} (hc : choosePair (E α) (h α) = some (x₀, y)) :
    SF (stretchSD κ E h α y) μ (β - α) := by
  have hG := R.stG_gcm hβ hst hαβ hc
  set S := stS (h α) y with hSdef
  set G := stG (symA (E α)) S with hGdef
  have hSy : ∀ c ∈ S, c ≠ y := fun c hc => (mem_filter.1 hc).2.1
  -- `G` agrees with the current pairing on eligible labels
  have hGA : ∀ ρ, α ≤ ρ → ρ < β → ∀ x a b, elig κ (E ρ) (h ρ) x y a = true →
      elig κ (E ρ) (h ρ) x y b = true → G a b = symA (E ρ) a b := by
    intro ρ h1 h2 x a b ha hb
    have haS := ((R.elig_iff hβ hst hc h1 h2).1 ha).1
    have hbS := ((R.elig_iff hβ hst hc h1 h2).1 hb).1
    obtain ⟨-, i2, -⟩ := R.stretch_inv hβ hst hc ρ h1 h2.le
    simp only [hGdef, stG]
    rw [if_pos (And.intro haS hbS)]
    exact (i2 a b (hSy a haS) (hSy b hbS)).symm
  -- supports of `δ` and `t`
  have hδS : ∀ ρ, α ≤ ρ → ρ < β → ∀ x z, choosePair (E ρ) (h ρ) = some (x, y) →
      search κ (E ρ) (h ρ) x y = some z → ∀ c, (ev x + z) c ≠ 0 → elig κ (E ρ) (h ρ) x y c = true := by
    intro ρ h1 h2 x z hcx hs c hc'
    obtain ⟨hd, -⟩ := R.inv ρ (by omega)
    obtain ⟨hVx, ⟨-, -, hsupp⟩, -, -⟩ := search_spec hd hs
    by_cases hcx' : c = x
    · rw [hcx']; exact hVx
    · by_contra hn
      simp only [Bool.not_eq_true] at hn
      simp [ev, Pi.single_apply, hcx', hsupp c hn] at hc'
  have htS : ∀ ρ, α ≤ ρ → ρ < β → ∀ x, choosePair (E ρ) (h ρ) = some (x, y) → x ∈ S → ∀ c, c ∉ S →
      (aOf κ (E ρ) (h ρ) x y • betaOf κ (E ρ) (h ρ) x y) c = 0 := by
    intro ρ h1 h2 x hcx hxS c hcn
    obtain ⟨hd, hp⟩ := R.inv ρ (by omega)
    have := (betaOf_supp (κ := κ) hd hp hcx c).2
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hb : betaOf κ (E ρ) (h ρ) x y c = 0
    · rw [hb, mul_zero]
    · rcases this hb with h3 | h3
      · exact absurd (h3 ▸ hxS) hcn
      · exact absurd ((R.elig_iff hβ hst hc h1 h2).1 h3).1 hcn
  -- `δ` is supported in `S`
  have hδsupp : ∀ ρ, α ≤ ρ → ρ < β → ∀ x, choosePair (E ρ) (h ρ) = some (x, y) → x ∈ S → ∀ c,
      (ev x + (search κ (E ρ) (h ρ) x y).getD 0) c ≠ 0 → c ∈ S := by
    intro ρ h1 h2 x hcx hxS c hc'
    rcases hs : search κ (E ρ) (h ρ) x y with _ | z
    · rw [hs] at hc'
      have : c = x := by by_contra h; simp [ev, Pi.single_apply, h] at hc'
      rw [this]; exact hxS
    · rw [hs] at hc'
      exact ((R.elig_iff hβ hst hc h1 h2).1 (hδS ρ h1 h2 x z hcx hs c hc')).1
  -- `h(β) = h_x + k·h(δ)` with the frozen heights
  have hkey : ∀ ρ, α ≤ ρ → ρ < β → ∀ x, choosePair (E ρ) (h ρ) = some (x, y) → x ∈ S →
      h ρ ⬝ᵥ betaOf κ (E ρ) (h ρ) x y = h α x + kOf κ (E ρ) (h ρ) x y *
        ∑ c, (ev x + (search κ (E ρ) (h ρ) x y).getD 0) c * h α c := by
    intro ρ h1 h2 x hcx hxS
    obtain ⟨i1, -, -⟩ := R.stretch_inv hβ hst hc ρ h1 h2.le
    rw [betaOf_eq, dotProduct_add, dotProduct_smul, dot_ev, i1 x (hSy x hxS), smul_eq_mul]
    congr 2
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hδc : (ev x + (search κ (E ρ) (h ρ) x y).getD 0) c = 0
    · rw [hδc]; ring
    · rw [i1 c (hSy c (hδsupp ρ h1 h2 x hcx hxS c hδc))]; ring
  refine
    { gcm := hG
      wpos := fun c _ => (R.inv α (by omega)).2 c
      piv_mem := fun ρ' hρ' => by
        obtain ⟨x, -, hpiv, -, -, -, -, -, hxS⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show pivAt E h y (α + ρ') ∈ S; rw [hpiv]; exact hxS
      Rpos := fun ρ' hρ' => by
        obtain ⟨x, hcx, hpiv, -⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show 0 < symA (E (α + ρ')) y (pivAt E h y (α + ρ'))
        rw [hpiv, symA_symm]; exact (choosePair_spec hcx).1
      Rmax := fun ρ' hρ' c hcS => by
        obtain ⟨x, hcx, hpiv, -, -, -, -, -, -⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show symA (E (α + ρ')) y c ≤ symA (E (α + ρ')) y (pivAt E h y (α + ρ'))
        rw [hpiv]
        have hR := (choosePair_spec hcx).1
        by_cases hp : 0 < symA (E (α + ρ')) c y
        · have hlt := (R.stS_lt hβ hst hc (Nat.le_add_right α ρ') (by omega) hcS).2
          have hmem : (c, y) ∈ cands (E (α + ρ')) (h (α + ρ')) := mem_cands.2 ⟨hp, Or.inl hlt⟩
          have := ((choosePair_spec hcx).2.2 c y hmem).2 rfl
          rw [symA_symm _ y c, symA_symm _ y x]; exact this
        · rw [symA_symm _ y x, symA_symm _ y c]; push_neg at hp; linarith
      k0 := fun ρ' hρ' => by
        obtain ⟨x, hcx, hpiv, hd, hp, -⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show 0 ≤ kOf κ _ _ (pivAt E h y (α + ρ')) y; rw [hpiv]; exact kOf_nonneg hd hp hcx
      ord := fun ρ' hρ' hk => by
        obtain ⟨x, hcx, hpiv, -⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        change kOf κ _ _ (pivAt E h y (α + ρ')) y = 0 at hk
        show aOf κ _ _ (pivAt E h y (α + ρ')) y = symA (E (α + ρ')) y (pivAt E h y (α + ρ'))
        rw [hpiv] at hk ⊢
        rw [aOf, betaOf_eq, hk, zero_smul, add_zero, dot_ev]
      aR := fun ρ' hρ' => by
        obtain ⟨x, hcx, hpiv, hd, hp, -⟩ := R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show symA (E (α + ρ')) y (pivAt E h y (α + ρ')) ≤ 2 * aOf κ _ _ (pivAt E h y (α + ρ')) y
        rw [hpiv, symA_symm]; exact R_le_two_a hd hp hcx
      shift := fun ρ' hρ' hk => by
        obtain ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, hxS⟩ :=
          R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        have hρ1 : α ≤ α + ρ' := Nat.le_add_right α ρ'
        have hρ2 : α + ρ' < β := by omega
        change 1 ≤ kOf κ (E (α + ρ')) (h (α + ρ')) (pivAt E h y (α + ρ')) y at hk
        rw [hpiv] at hk
        rcases hs : search κ (E (α + ρ')) (h (α + ρ')) x y with _ | z
        · rw [kOf_none hs] at hk; omega
        obtain ⟨hVx, ⟨-, hz0, hzs⟩, -, hrad⟩ := search_spec hd hs
        have hδ : (stretchSD κ E h α y).δ ρ' = ev x + z := by
          simp only [stretchSD, hpiv, hs, Option.getD_some]
        have hkk : (stretchSD κ E h α y).k ρ' = shiftK (E (α + ρ')) (h (α + ρ')) x y z := by
          simp only [stretchSD, hpiv]; exact kOf_some hs
        have ha : (stretchSD κ E h α y).a ρ' = aOf κ (E (α + ρ')) (h (α + ρ')) x y := by
          simp only [stretchSD, hpiv]
        have hR : (stretchSD κ E h α y).R ρ' = symA (E (α + ρ')) x y := by
          simp only [SD.R, stretchSD, hpiv]; exact symA_symm _ y x
        have hL : (stretchSD κ E h α y).L ρ' = -(symA (E (α + ρ')) y ⬝ᵥ (ev x + z)) := by
          simp only [SD.L, hδ]; simp only [stretchSD, dotProduct]
        have hpv : (stretchSD κ E h α y).piv ρ' = x := hpiv
        have hC : (stretchSD κ E h α y).C ρ' =
            comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x := by
          simp only [SD.C]; rw [R.V_eq hβ hst hc hρ2 hpiv, hpv]; rfl
        have hk' : 1 ≤ shiftK (E (α + ρ')) (h (α + ρ')) x y z := by rw [← kOf_some hs]; exact hk
        have ha1 := one_le_a (κ := κ) hd hp hcx
        have hhb := hbeta_eq (κ := κ) hd hp hcx hs
        have hsmall' : 4 * (h (α + ρ') x + shiftK (E (α + ρ')) (h (α + ρ')) x y z *
            (h (α + ρ') ⬝ᵥ (ev x + z))) < h (α + ρ') y := by
          rw [hhb, kOf_some hs] at h4
          have hb0 : 0 ≤ h (α + ρ') x + shiftK (E (α + ρ')) (h (α + ρ')) x y z * (h (α + ρ') ⬝ᵥ (ev x + z)) := by
            rw [← kOf_some hs, ← hhb]; have := hx_le_hbeta (κ := κ) hd hp hcx; have := hp x; omega
          nlinarith
        obtain ⟨hLpos, hRlt⟩ := shiftK_bind hp hz0 hk' hsmall'
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [ha, hR, hkk, hL, aOf_eq hd hp hcx hs, kOf_some hs]; ring
        · rw [hL]; exact hLpos
        · rw [hR, hkk, hL]; exact hRlt
        · intro c; rw [hδ]
          have : (0 : ℤ) ≤ ev x c := by unfold ev; by_cases h' : c = x <;> simp [Pi.single_apply, h']
          simp only [Pi.add_apply]; linarith [hz0 c]
        · intro c hc'
          rw [hC]
          rw [hδ] at hc'
          by_cases hcx' : c = x
          · rw [hcx']; exact mem_comp_self (mem_filter.2 ⟨mem_univ _, hVx⟩)
          · have hzc : z c ≠ 0 := by simpa [ev, Pi.single_apply, hcx'] using hc'
            exact search_supp (hGA (α + ρ') hρ1 hρ2 x) hs c hzc
        · rw [hδ, hpv]; simp [ev]; exact hz0 x
        · intro c hcS
          rw [hδ]
          have hδS' : ∀ c', c' ∉ S → (ev x + z) c' = 0 := fun c' hc' => by
            by_contra hne
            exact hc' ((R.elig_iff hβ hst hc hρ1 hρ2).1 (hδS (α + ρ') hρ1 hρ2 x z hcx hs c' hne)).1
          by_cases hce : elig κ (E (α + ρ')) (h (α + ρ')) x y c = true
          · change gv G (ev x + z) c ≤ 0
            rw [R.gv_stG hβ hst hc hρ1 hρ2.le hδS' hcS, vecMul_symA]
            exact hrad c hce
          · have hc0 : (ev x + z) c = 0 := by
              by_contra hne; exact hce (hδS (α + ρ') hρ1 hρ2 x z hcx hs c hne)
            unfold gv
            refine Finset.sum_nonpos fun c' _ => ?_
            by_cases hcc : c' = c
            · rw [hcc, hc0, mul_zero]
            · have h1 := hG.off c c' (Ne.symm hcc)
              have h2 : (0 : ℤ) ≤ (ev x + z) c' := by
                have : (0 : ℤ) ≤ ev x c' := by unfold ev; by_cases h' : c' = x <;> simp [Pi.single_apply, h']
                simp only [Pi.add_apply]; linarith [hz0 c']
              exact mul_nonpos_of_nonpos_of_nonneg h1 h2
      small := fun ρ' hρ' => by
        obtain ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, hxS⟩ :=
          R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show 4 * (aOf κ _ _ (pivAt E h y (α + ρ')) y * (h α (pivAt E h y (α + ρ')) +
          kOf κ _ _ (pivAt E h y (α + ρ')) y * ∑ c, (ev (pivAt E h y (α + ρ')) +
            (search κ (E (α + ρ')) (h (α + ρ')) (pivAt E h y (α + ρ')) y).getD 0) c * h α c)) < h (α + ρ') y
        rw [hpiv, ← hkey (α + ρ') (Nat.le_add_right α ρ') (by omega) x hcx hxS]
        exact h4
      pstep := fun ρ' hρ' c hcS => by
        obtain ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, hxS⟩ :=
          R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        show symA (E (α + (ρ' + 1))) y c = symA (E (α + ρ')) y c - gv G ((stretchSD κ E h α y).t ρ') c
        have htdef : (stretchSD κ E h α y).t ρ' =
            aOf κ (E (α + ρ')) (h (α + ρ')) x y • betaOf κ (E (α + ρ')) (h (α + ρ')) x y := by
          simp only [SD.t, stretchSD, hpiv]; rw [betaOf_eq]; rfl
        rw [htdef, R.gv_stG hβ hst hc (Nat.le_add_right α ρ') (by omega)
          (htS (α + ρ') (Nat.le_add_right α ρ') (by omega) x hcx hxS) hcS]
        rw [show α + (ρ' + 1) = α + ρ' + 1 by ring, R.hE _ (by omega), symA_congr, hM, col_colOp,
          col_colOp, if_pos rfl, if_neg (hSy c hcS), pr_sub_left, pr_smul_left, pr_ev_ev, pr_ev_right,
          smul_vecMul]
        simp only [Pi.smul_apply, smul_eq_mul]
      Hstep := fun ρ' hρ' => by
        obtain ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, hxS⟩ :=
          R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        obtain ⟨i1, -, -⟩ := R.stretch_inv hβ hst hc (α + ρ') (Nat.le_add_right α ρ') (by omega)
        show h (α + (ρ' + 1)) y = h (α + ρ') y - ∑ c, (stretchSD κ E h α y).t ρ' c * h α c
        have htdef : (stretchSD κ E h α y).t ρ' =
            aOf κ (E (α + ρ')) (h (α + ρ')) x y • betaOf κ (E (α + ρ')) (h (α + ρ')) x y := by
          simp only [SD.t, stretchSD, hpiv]; rw [betaOf_eq]; rfl
        rw [htdef, show α + (ρ' + 1) = α + ρ' + 1 by ring, R.hh _ (by omega), vecMul_col, hM, col_colOp,
          if_pos rfl]
        have hsum : ∑ c, (aOf κ (E (α + ρ')) (h (α + ρ')) x y • betaOf κ (E (α + ρ')) (h (α + ρ')) x y) c *
            h α c = ∑ c, (aOf κ (E (α + ρ')) (h (α + ρ')) x y • betaOf κ (E (α + ρ')) (h (α + ρ')) x y) c *
            h (α + ρ') c := Finset.sum_congr rfl fun c _ => by
          by_cases hcS : c ∈ S
          · rw [i1 c (hSy c hcS)]
          · rw [htS (α + ρ') (Nat.le_add_right α ρ') (by omega) x hcx hxS c hcS, zero_mul, zero_mul]
        rw [hsum, dotProduct_sub, dotProduct_smul, dot_ev, smul_eq_mul]
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [dotProduct_comm]; simp only [dotProduct]
      Hpos := fun ρ' hρ' => (R.inv (α + ρ') (by omega)).2 y
      Hbin := fun ρ' hρ' => by
        obtain ⟨-, -, i3⟩ := R.stretch_inv hβ hst hc (α + ρ') (Nat.le_add_right α ρ') (by omega)
        show bin (h (α + ρ') y) = bin (h (α + 0) y); rw [i3, add_zero]
      srch := fun ρ' hρ' d hpV hA => by
        obtain ⟨x, hcx, hpiv, hd, hp, hM, hn, h4, hxS⟩ :=
          R.setup hβ hst hc (Nat.le_add_right α ρ') (by omega)
        have hρ1 : α ≤ α + ρ' := Nat.le_add_right α ρ'
        have hρ2 : α + ρ' < β := by omega
        obtain ⟨i1, -, -⟩ := R.stretch_inv hβ hst hc (α + ρ') hρ1 hρ2.le
        have hVeq := R.V_eq (κ := κ) hβ hst hc hρ2 hpiv
        have hpv : (stretchSD κ E h α y).piv ρ' = x := hpiv
        rw [hpv, hVeq] at hpV
        have hVx : elig κ (E (α + ρ')) (h (α + ρ')) x y x = true := (mem_filter.1 hpV).2
        have hC : (stretchSD κ E h α y).C ρ' =
            comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x := by
          simp only [SD.C]; rw [hVeq, hpv]; rfl
        rw [hC] at hA
        have hCne : (comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x).Nonempty :=
          ⟨x, mem_comp_self (mem_filter.2 ⟨mem_univ _, hVx⟩)⟩
        obtain ⟨-, hcap, -⟩ := hAB G _ d hG hA hCne
        have hsearch := search_affine hG (hGA (α + ρ') hρ1 hρ2 x) hVx hA hcap
        have hδ : (stretchSD κ E h α y).δ ρ' = d := by
          simp only [stretchSD, hpiv, hsearch, Option.getD_some]; abel
        refine ⟨fun hlim hLd => ?_, fun _ => hδ⟩
        show 1 ≤ kOf κ (E (α + ρ')) (h (α + ρ')) (pivAt E h y (α + ρ')) y
        rw [hpiv, kOf_some hsearch]
        have hdn : ∀ c, 0 ≤ d c := fun c => by
          by_cases h' : c ∈ comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x
          · exact (hA.pos c h').le
          · rw [hA.supp c h']
        have hdS : ∀ c, d c ≠ 0 → c ∈ S := fun c hc' => by
          by_contra hcS
          have hcC : c ∈ comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x := by
            by_contra h'; exact hc' (hA.supp c h')
          exact hcS ((R.elig_iff hβ hst hc hρ1 hρ2).1 (mem_filter.1 (comp_subset _ _ _ hcC)).2).1
        have hed : ev x + (d - ev x) = d := by abel
        have hhd : ∑ c, d c * h α c = h (α + ρ') ⬝ᵥ d := by
          simp only [dotProduct]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hdc : d c = 0
          · rw [hdc]; ring
          · rw [i1 c (hSy c (hdS c hdc))]; ring
        refine shiftK_ge_one ?_ ?_ ?_
        · rw [hed]
          have hxC : x ∈ comp G (univ.filter fun j => elig κ (E (α + ρ')) (h (α + ρ')) x y j = true) x :=
            mem_comp_self (mem_filter.2 ⟨mem_univ _, hVx⟩)
          have := Finset.single_le_sum (fun c _ => mul_nonneg (hp c).le (hdn c)) (mem_univ x)
          have := hA.pos x hxC; have := hp x
          simp only [dotProduct]; nlinarith
        · rw [hed, ← hhd, i1 x (hSy x hxS)]
          change 2 * (h α (pivAt E h y (α + ρ')) + ∑ c, d c * h α c) ≤ h (α + ρ') y at hlim
          rw [hpiv] at hlim; exact hlim
        · rw [hed]
          change -∑ c, symA (E (α + ρ')) y c * d c ≤ 0 ∨
            2 * -∑ c, symA (E (α + ρ')) y c * d c ≤ symA (E (α + ρ')) y (pivAt E h y (α + ρ')) at hLd
          rw [hpiv, symA_symm _ y x] at hLd
          exact hLd
      affb := fun J d hA hJS hJne => by
        obtain ⟨h1, -, h3⟩ := hAB G J d hG hA hJne
        exact ⟨h1, h3⟩ }

end Run

end QuiverMutation.SimpleDesc
