import QuiverMutation.Collatz.GradedHNN
import QuiverMutation.Collatz.Distance
import QuiverMutation.Collatz.Group

/-!
# Quantitative Britton for the Collatz tower: `|b_n|_H ≥ 2 δ(n) + 1` (milestone D3)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §2.4.

* `TC A ds x ρ m`: the cost of an element of a tower of one-letter HNN extensions: level by level a graded
  normal form (`GradedHNN.gprod`) whose base components have radius `ρ` (lie in `A ρ`) and whose stable letters
  number at most `m`. `TC_mono`, `TC_mul`, `TC_emb`, `TC_letter`.
* **`TC_claim`**: if every datum moves `A ρ` into `A (ρ + 1)` (both directions), an element `emb g` of cost
  `(ρ, m)` has `g ∈ A ρ'` with `2ρ' ≤ 2ρ + m` (graded Britton at each level, `GradedHNN.graded_of_gprod_eq`).
* The Collatz instance `A ρ = T_{ball ρ}` (`datum_graded`: the affine index maps of `t`, `s` are Collatz edges).
* Words in `H = ⟨b₁, t, s⟩`: `heval`, `nStable`, `nB`; **`two_mul_cdist_le_nStable`** (a word for `b_n` has at least
  `2 δ(n)` stable letters), **`one_le_nB`** (and at least one `b₁^{±1}`, via `tower_good` with `A = ⊥`).
* The word length `hlen` on `collatzTower.P` (`0` off `H`), **`hlen_bb_ge : 2 δ(n) + 1 ≤ |b_n|_H`**, and the
  Lipschitz bounds `hlen_gen_mul_le`, `hlen_le_gen_mul` used by the affine action (milestone D4).
-/

namespace Collatz

open HNNExtension WordProblem GradedHNN

/-! ### Costs in a tower -/

section TowerCost

variable {G : Type} [Group G] (A : ℕ → Subgroup G)

/-- The cost of an element of the tower `tower G ds`. -/
def TC : (ds : List (HNNData G)) → (tower G ds).P → ℕ → ℕ → Prop
  | [], x, ρ, _ => x ∈ A ρ
  | d :: ds, y, ρ, m => ∃ (h : (tower G ds).P) (m₀ : ℕ) (l : List (ℤˣ × (tower G ds).P × ℕ)),
      gprod (d.transport (tower G ds).emb (tower G ds).inj) h l = y ∧ TC ds h ρ m₀ ∧
        (∀ p ∈ l, TC ds p.2.1 ρ p.2.2) ∧ gcost m₀ l ≤ m

variable {A}

theorem TC_mono (hA : Monotone A) :
    ∀ (ds : List (HNNData G)) (x : (tower G ds).P) (ρ ρ' m m' : ℕ), TC A ds x ρ m → ρ ≤ ρ' → m ≤ m' →
      TC A ds x ρ' m'
  | [], x, ρ, ρ', m, m', h, hρ, _ => hA hρ h
  | d :: ds, y, ρ, ρ', m, m', ⟨h, m₀, l, he, hh, hl, hc⟩, hρ, hm =>
    ⟨h, m₀, l, he, TC_mono hA ds h ρ ρ' m₀ m₀ hh hρ le_rfl,
      fun p hp => TC_mono hA ds p.2.1 ρ ρ' p.2.2 p.2.2 (hl p hp) hρ le_rfl, hc.trans hm⟩

theorem gprod_mul {P : Type} [Group P] {H K : Subgroup P} (φ : H ≃* K) (h h' : P) (m₀' : ℕ)
    (l l' : List (ℤˣ × P × ℕ)) :
    ∃ (h'' : P) (l'' : List (ℤˣ × P × ℕ)), gprod φ h l * gprod φ h' l' = gprod φ h'' l'' ∧
      ((l = [] ∧ h'' = h * h' ∧ l'' = l') ∨
        (∃ l₀ r, l = l₀ ++ [r] ∧ h'' = h ∧ l'' = l₀ ++ (r.1, r.2.1 * h', r.2.2 + m₀') :: l')) := by
  rcases l.eq_nil_or_concat' with rfl | ⟨l₀, r, rfl⟩
  · exact ⟨h * h', l', by simp [gprod, mul_assoc], Or.inl ⟨rfl, rfl, rfl⟩⟩
  · refine ⟨h, l₀ ++ (r.1, r.2.1 * h', r.2.2 + m₀') :: l', ?_, Or.inr ⟨l₀, r, rfl, rfl, rfl⟩⟩
    simp [gprod, List.map_append, List.prod_append, mul_assoc]

theorem TC_mul : ∀ (ds : List (HNNData G)) (x y : (tower G ds).P) (ρ a b : ℕ),
    TC A ds x ρ a → TC A ds y ρ b → TC A ds (x * y) ρ (a + b)
  | [], x, y, ρ, a, b, hx, hy => mul_mem hx hy
  | d :: ds, x, y, ρ, a, b, hx, hy => by
    obtain ⟨h, m₀, l, hxe, hh, hl, hc⟩ := hx
    obtain ⟨h', m₀', l', hye, hh', hl', hc'⟩ := hy
    subst hxe hye
    obtain ⟨h'', l'', he, hcase⟩ := gprod_mul (d.transport (tower G ds).emb (tower G ds).inj) h h' m₀' l l'
    rcases hcase with ⟨hl0, hh'', hl''⟩ | ⟨l₀, r, hl0, hh'', hl''⟩
    · subst hl0
      rw [hh'', hl''] at he
      refine ⟨h * h', m₀ + m₀', l', he.symm, TC_mul ds h h' ρ m₀ m₀' hh hh', hl', ?_⟩
      simp only [gcost, List.map_nil, List.sum_nil, List.length_nil] at hc hc' ⊢
      omega
    · subst hl0
      rw [hh'', hl''] at he
      refine ⟨h, m₀, l₀ ++ (r.1, r.2.1 * h', r.2.2 + m₀') :: l', he.symm, hh, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with hp | rfl | hp
        · exact hl p (by simp [hp])
        · exact TC_mul ds r.2.1 h' ρ r.2.2 m₀' (hl r (by simp)) hh'
        · exact hl' p hp
      · simp only [gcost, List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append,
          List.length_cons, List.map_nil, List.sum_nil, List.length_nil] at hc hc' ⊢
        omega

theorem TC_emb : ∀ (ds : List (HNNData G)) (g : G) (ρ : ℕ), g ∈ A ρ → TC A ds ((tower G ds).emb g) ρ 0
  | [], g, ρ, hg => hg
  | d :: ds, g, ρ, hg => ⟨(tower G ds).emb g, 0, [], by simp [gprod]; rfl, TC_emb ds g ρ hg,
      fun p hp => by simp at hp, by simp [gcost]⟩

theorem TC_letter : ∀ (ds : List (HNNData G)) (x : (tower G ds).P), x ∈ (tower G ds).letters →
    ∀ ρ, TC A ds x ρ 1 ∧ TC A ds x⁻¹ ρ 1
  | [], x, hx, ρ => absurd hx (List.not_mem_nil (a := x))
  | d :: ds, x, hx, ρ => by
    have h1 : TC A ds (1 : (tower G ds).P) ρ 0 := by
      simpa using TC_emb (A := A) ds 1 ρ (one_mem _)
    rcases List.mem_cons.1 hx with rfl | hx
    · refine ⟨⟨1, 0, [(1, 1, 0)], by simp [gprod]; try rfl, h1, by simpa using h1, by simp [gcost]⟩,
        ⟨1, 0, [(-1, 1, 0)], by simp [gprod]; try rfl, h1, by simpa using h1, by simp [gcost]⟩⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hy1, hy2⟩ := TC_letter ds y hy ρ
      refine ⟨⟨y, 1, [], by simp [gprod]; try rfl, hy1, fun p hp => by simp at hp, by simp [gcost]⟩,
        ⟨y⁻¹, 1, [], by simp [gprod]; try rfl, hy2, fun p hp => by simp at hp, by simp [gcost]⟩⟩

/-- Graded goodness of a datum: `A ρ` is moved into `A (ρ + 1)` in both directions. -/
def Graded (A : ℕ → Subgroup G) (d : HNNData G) : Prop :=
  (∀ (h : d.H) (ρ : ℕ), (h : G) ∈ A ρ → (d.φ h : G) ∈ A (ρ + 1)) ∧
    (∀ (k : d.K) (ρ : ℕ), (k : G) ∈ A ρ → (d.φ.symm k : G) ∈ A (ρ + 1))

theorem transport_symm_apply' (d : HNNData G) {Q : Type} [Group Q] (f : G →* Q)
    (hf : Function.Injective f) (a : d.K.map f) (k : G) (hk : k ∈ d.K) (ha : (a : Q) = f k) :
    ((d.transport f hf).symm a : Q) = f (d.φ.symm ⟨k, hk⟩) := by
  set h := d.φ.symm ⟨k, hk⟩ with hh
  have hmem : f (h : G) ∈ d.H.map f := Subgroup.mem_map_of_mem f h.2
  have key : d.transport f hf ⟨f h, hmem⟩ = a := by
    apply Subtype.ext
    rw [transport_apply, hh, MulEquiv.apply_symm_apply, ha]
  rw [← key, MulEquiv.symm_apply_apply]

/-- **Graded Britton for a tower.** -/
theorem TC_claim (hA : Monotone A) :
    ∀ (ds : List (HNNData G)), (∀ d ∈ ds, Graded A d) → ∀ (g : G) (ρ m : ℕ),
      TC A ds ((tower G ds).emb g) ρ m → ∃ ρ', g ∈ A ρ' ∧ 2 * ρ' ≤ 2 * ρ + m
  | [], _, g, ρ, m, h => ⟨ρ, h, by omega⟩
  | d :: ds, hds, g, ρ, m, ⟨h, m₀, l, he, hh, hl, hc⟩ => by
    have hds' : ∀ d' ∈ ds, Graded A d' := fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')
    have hd := hds d List.mem_cons_self
    have ih := TC_claim hA ds hds'
    have hH : ∀ (x : (tower G ds).P) (hx : x ∈ d.H.map (tower G ds).emb) (ρ m : ℕ), TC A ds x ρ m →
        TC A ds (d.transport (tower G ds).emb (tower G ds).inj ⟨x, hx⟩ : (tower G ds).P) (ρ + m / 2 + 1) 0 := by
      intro x hx ρ m hC
      obtain ⟨h₀, hh₀, rfl⟩ := Subgroup.mem_map.1 hx
      obtain ⟨ρ', hρ', hle⟩ := ih h₀ ρ m hC
      rw [transport_apply' d _ _ _ h₀ hh₀ rfl]
      exact TC_mono hA ds _ (ρ' + 1) _ 0 0 (TC_emb ds _ _ (hd.1 ⟨h₀, hh₀⟩ ρ' hρ')) (by omega) le_rfl
    have hK : ∀ (x : (tower G ds).P) (hx : x ∈ d.K.map (tower G ds).emb) (ρ m : ℕ), TC A ds x ρ m →
        TC A ds ((d.transport (tower G ds).emb (tower G ds).inj).symm ⟨x, hx⟩ : (tower G ds).P)
          (ρ + m / 2 + 1) 0 := by
      intro x hx ρ m hC
      obtain ⟨k₀, hk₀, rfl⟩ := Subgroup.mem_map.1 hx
      obtain ⟨ρ', hρ', hle⟩ := ih k₀ ρ m hC
      rw [transport_symm_apply' d _ _ _ k₀ hk₀ rfl]
      exact TC_mono hA ds _ (ρ' + 1) _ 0 0 (TC_emb ds _ _ (hd.2 ⟨k₀, hk₀⟩ ρ' hρ')) (by omega) le_rfl
    obtain ⟨ρ', m', hC', hb⟩ := graded_of_gprod_eq (d.transport (tower G ds).emb (tower G ds).inj) (TC A ds)
      (fun x ρ ρ' m m' h1 h2 h3 => TC_mono hA ds x ρ ρ' m m' h1 h2 h3)
      (fun x y ρ a b hx hy => TC_mul ds x y ρ a b hx hy) hH hK ((tower G ds).emb g) l.length h m₀ l ρ rfl hh hl he
    obtain ⟨ρ'', hρ'', hle⟩ := ih g ρ' m' hC'
    exact ⟨ρ'', hρ'', by omega⟩

end TowerCost

/-! ### The Collatz instance -/

/-- The radius-graded subgroups `T_{ball ρ}`. -/
noncomputable def Aρ (ρ : ℕ) : Subgroup B := TS (ball ρ)

theorem Cl_mono {S S' : Set ℤ} (h : S ⊆ S') : Cl S ≤ Cl S' :=
  Subgroup.closure_mono (Set.image_mono h)

theorem Aρ_mono : Monotone Aρ := fun _ _ h x hx => by
  rw [Aρ, mem_TS_iff] at hx ⊢
  exact ⟨hx.1, Cl_mono (ball_mono h) hx.2⟩

theorem CAdj_symm {m n : ℤ} (h : CAdj m n) : CAdj n m := h.symm

/-- A datum whose two affine index maps are Collatz edges is graded. -/
theorem datum_graded {M₁ c₁ M₂ c₂ : ℤ} (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0)
    (hadj : ∀ n, CAdj (aff M₁ c₁ n) (aff M₂ c₂ n)) : Graded Aρ (datum M₁ c₁ M₂ c₂ h₁ h₂) := by
  constructor
  · rintro ⟨_, g, rfl⟩ ρ hg
    rw [datum_φ]
    rw [Aρ, θ_mem_TS_iff _ c₁ h₁] at hg
    rw [Aρ, θ_mem_TS_iff _ c₂ h₂]
    have hsub : aff M₁ c₁ ⁻¹' ball ρ ⊆ aff M₂ c₂ ⁻¹' ball (ρ + 1) :=
      fun n hn => ball_adj (n := aff M₁ c₁ n) hn (hadj n)
    exact ⟨hg.1, Cl_mono hsub hg.2⟩
  · rintro ⟨_, g, rfl⟩ ρ hg
    have hH : θ M₁ c₁ g ∈ (datum M₁ c₁ M₂ c₂ h₁ h₂).H := ⟨g, rfl⟩
    have e : (datum M₁ c₁ M₂ c₂ h₁ h₂).φ.symm ⟨θ M₂ c₂ g, ⟨g, rfl⟩⟩ = ⟨θ M₁ c₁ g, hH⟩ := by
      rw [MulEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [datum_φ]
    rw [e]
    rw [Aρ, θ_mem_TS_iff _ c₂ h₂] at hg
    rw [Aρ, θ_mem_TS_iff _ c₁ h₁]
    have hsub : aff M₂ c₂ ⁻¹' ball ρ ⊆ aff M₁ c₁ ⁻¹' ball (ρ + 1) :=
      fun n hn => ball_adj (n := aff M₂ c₂ n) hn (CAdj_symm (hadj n))
    exact ⟨hg.1, Cl_mono hsub hg.2⟩

theorem collatzData_graded : ∀ d ∈ collatzData, Graded Aρ d := by
  intro d hd
  simp only [collatzData, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact datum_graded one_ne_zero two_ne_zero fun n => Or.inr (Or.inl (by simp [aff]))
  · exact datum_graded (by norm_num) two_ne_zero fun n => Or.inr (Or.inr ⟨n, by simp [aff], by simp [aff]⟩)

/-! ### Words in `H = ⟨b₁, t, s⟩` -/

/-- The generators `b₁, t, s` of `H`. -/
noncomputable def hgen : Fin 3 → collatzTower.P := ![collatzTower.emb (bb 1), tL, sL]

/-- The value of a word in the generators of `H` and their inverses. -/
noncomputable def heval (w : List (Fin 3 × Bool)) : collatzTower.P :=
  (w.map fun p => if p.2 then hgen p.1 else (hgen p.1)⁻¹).prod

/-- The number of stable letters `t^{±1}, s^{±1}`. -/
def nStable (w : List (Fin 3 × Bool)) : ℕ := (w.filter fun p => !decide (p.1 = 0)).length

/-- The number of letters `b₁^{±1}`. -/
def nB (w : List (Fin 3 × Bool)) : ℕ := (w.filter fun p => p.1 = 0).length

theorem length_eq_nStable_add_nB (w : List (Fin 3 × Bool)) : w.length = nStable w + nB w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [nStable, nB, List.filter_cons, List.length_cons] at ih ⊢
    by_cases h : p.1 = 0 <;> simp [h] <;> omega

theorem heval_cons (p : Fin 3 × Bool) (w : List (Fin 3 × Bool)) :
    heval (p :: w) = (if p.2 then hgen p.1 else (hgen p.1)⁻¹) * heval w := by
  simp [heval]

theorem heval_append (w w' : List (Fin 3 × Bool)) : heval (w ++ w') = heval w * heval w' := by
  simp [heval, List.map_append, List.prod_append]

theorem tL_mem_letters : tL ∈ collatzTower.letters :=
  Tower.letter_mem _ (by rw [collatzTower_letters]; decide)

theorem sL_mem_letters : sL ∈ collatzTower.letters :=
  Tower.letter_mem _ (by rw [collatzTower_letters]; decide)

/-- The cost of a word: radius `0`, one per stable letter. -/
theorem TC_heval (w : List (Fin 3 × Bool)) : TC Aρ collatzData (heval w) 0 (nStable w) := by
  have hb1 : bb 1 ∈ Aρ 0 := (bb_mem_TS _ 1).2 (one_mem_ball 0)
  induction w with
  | nil => simpa [heval, nStable] using TC_emb (A := Aρ) collatzData 1 0 (one_mem _)
  | cons p w ih =>
    rw [heval_cons]
    obtain ⟨i, b⟩ := p
    have hletter : TC Aρ collatzData (if b then hgen i else (hgen i)⁻¹) 0 (if i = 0 then 0 else 1) := by
      fin_cases i
      · cases b
        · simpa [hgen] using TC_emb (A := Aρ) collatzData (bb 1)⁻¹ 0 (inv_mem hb1)
        · simpa [hgen] using TC_emb (A := Aρ) collatzData (bb 1) 0 hb1
      · have := TC_letter (A := Aρ) collatzData tL tL_mem_letters 0
        cases b
        · simpa [hgen] using this.2
        · simpa [hgen] using this.1
      · have := TC_letter (A := Aρ) collatzData sL sL_mem_letters 0
        cases b
        · simpa [hgen] using this.2
        · simpa [hgen] using this.1
    have := TC_mul collatzData _ _ 0 _ _ hletter ih
    refine TC_mono Aρ_mono collatzData _ 0 0 _ _ this le_rfl ?_
    simp only [nStable, List.filter_cons]
    by_cases h : i = 0 <;> simp [h] <;> omega

/-- **A word for `b_n` has at least `2 δ(n)` stable letters.** -/
theorem two_mul_cdist_le_nStable {n : ℤ} {w : List (Fin 3 × Bool)} (hw : heval w = collatzTower.emb (bb n)) :
    2 * cdist n ≤ nStable w := by
  have h := TC_heval w
  rw [hw] at h
  obtain ⟨ρ', hρ', hle⟩ := TC_claim Aρ_mono collatzData collatzData_graded (bb n) 0 (nStable w) h
  have hn : n ∈ ball ρ' := (bb_mem_TS _ n).1 hρ'
  have := cdist_le hn
  omega

theorem mem_letters {x : collatzTower.P} (hx : x ∈ collatzTower.letters) : x = tL ∨ x = sL := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h2 := collatzTower_letters
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl
  · left; show _ = collatzTower.letters.getD 0 1; rw [List.getD_eq_getElem _ _ hi]
  · right; show _ = collatzTower.letters.getD 1 1; rw [List.getD_eq_getElem _ _ hi]

theorem bb_ne_one (n : ℤ) : bb n ≠ 1 := by
  intro h
  have := congrArg SemidirectProduct.left h
  simp [bb] at this

theorem heval_mem_closure_bot : ∀ (w : List (Fin 3 × Bool)), (∀ p ∈ w, p.1 ≠ 0) →
    heval w ∈ collatzTower.closure ⊥
  | [], _ => one_mem _
  | p :: w, hall => by
    rw [heval_cons]
    refine mul_mem ?_ (heval_mem_closure_bot w fun q hq => hall q (List.mem_cons_of_mem _ hq))
    obtain ⟨i, b⟩ := p
    have hi := hall (i, b) List.mem_cons_self
    have hgi : hgen i ∈ collatzTower.closure ⊥ := by
      fin_cases i
      · exact absurd rfl hi
      · exact Subgroup.subset_closure (Or.inr tL_mem_letters)
      · exact Subgroup.subset_closure (Or.inr sL_mem_letters)
    cases b
    · exact inv_mem hgi
    · exact hgi

/-- **A word for `b_n` contains a letter `b₁^{±1}`.** -/
theorem one_le_nB {n : ℤ} {w : List (Fin 3 × Bool)} (hw : heval w = collatzTower.emb (bb n)) : 1 ≤ nB w := by
  by_contra h0
  have hall : ∀ p ∈ w, p.1 ≠ 0 := by
    intro p hp hp0
    have : p ∈ w.filter fun p => p.1 = 0 := List.mem_filter.2 ⟨hp, by simp [hp0]⟩
    have hpos : 0 < nB w := List.length_pos_of_mem this
    omega
  have hmem := heval_mem_closure_bot w hall
  rw [hw] at hmem
  have hgood : ∀ d ∈ collatzData, ∀ h : d.H, (h : B) ∈ (⊥ : Subgroup B) ↔ (d.φ h : B) ∈ (⊥ : Subgroup B) := by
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
  have := (tower_good collatzData ⊥ hgood (bb n)).1 hmem
  exact bb_ne_one n (Subgroup.mem_bot.1 this)

/-! ### The word length on `H` -/

open Classical in
/-- The word length in `b₁^{±1}, t^{±1}, s^{±1}` (`0` off `H`). -/
noncomputable def hlen (k : collatzTower.P) : ℕ :=
  if h : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval w = k ∧ w.length = ℓ then Nat.find h else 0

theorem hlen_spec {k : collatzTower.P} (h : ∃ w, heval w = k) :
    ∃ w, heval w = k ∧ w.length = hlen k := by
  classical
  have h' : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval w = k ∧ w.length = ℓ := by
    obtain ⟨w, hw⟩ := h; exact ⟨w.length, w, hw, rfl⟩
  rw [hlen, dif_pos h']
  exact Nat.find_spec h'

theorem hlen_le {k : collatzTower.P} {w : List (Fin 3 × Bool)} (hw : heval w = k) : hlen k ≤ w.length := by
  classical
  have h' : ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval w = k ∧ w.length = ℓ := ⟨w.length, w, hw, rfl⟩
  rw [hlen, dif_pos h']
  exact Nat.find_min' h' ⟨w, hw, rfl⟩

theorem hlen_of_not {k : collatzTower.P} (h : ¬ ∃ w, heval w = k) : hlen k = 0 := by
  classical
  have h' : ¬ ∃ ℓ, ∃ w : List (Fin 3 × Bool), heval w = k ∧ w.length = ℓ := by
    rintro ⟨ℓ, w, hw, -⟩; exact h ⟨w, hw⟩
  rw [hlen, dif_neg h']

theorem heval_inv : ∀ (w : List (Fin 3 × Bool)),
    heval ((w.map fun p => (p.1, !p.2)).reverse) = (heval w)⁻¹
  | [] => by simp [heval]
  | p :: w => by
    rw [List.map_cons, List.reverse_cons, heval_append, heval_inv w]
    rw [show heval (p :: w) = _ * heval w from heval_cons p w, mul_inv_rev]
    congr 1
    obtain ⟨i, b⟩ := p
    cases b <;> simp [heval]

/-- Every element of `tGen` is the value of a word. -/
theorem exists_heval_of_mem {k : collatzTower.P} (hk : k ∈ tGen) : ∃ w, heval w = k := by
  induction hk using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨[(0, true)], by simp [heval, hgen, hx]⟩
    · rcases mem_letters hx with rfl | rfl
      · exact ⟨[(1, true)], by simp [heval, hgen]⟩
      · exact ⟨[(2, true)], by simp [heval, hgen]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, rfl⟩ := hx
    obtain ⟨w', rfl⟩ := hy
    exact ⟨w ++ w', heval_append w w'⟩
  | inv x _ hx =>
    obtain ⟨w, rfl⟩ := hx
    exact ⟨_, heval_inv w⟩

/-- **`|b_n|_H ≥ 2 δ(n) + 1`** for every `n` in the component of `1`. -/
theorem hlen_bb_ge {n : ℤ} (hn : n ∈ compOne) : 2 * cdist n + 1 ≤ hlen (collatzTower.emb (bb n)) := by
  obtain ⟨w, hw, hlenw⟩ := hlen_spec (exists_heval_of_mem (bb_mem_tGen_of_mem hn))
  rw [← hlenw, length_eq_nStable_add_nB]
  have := two_mul_cdist_le_nStable hw
  have := one_le_nB hw
  omega

/-! ### Lipschitz bounds (for the affine action) -/

/-- The generators and their inverses as one-letter words. -/
theorem heval_single (p : Fin 3 × Bool) : heval [p] = if p.2 then hgen p.1 else (hgen p.1)⁻¹ := by
  simp [heval]

theorem hlen_gen_mul_le (p : Fin 3 × Bool) {k : collatzTower.P} (hk : ∃ w, heval w = k) :
    hlen ((if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) ≤ hlen k + 1 := by
  obtain ⟨w, hw, hlw⟩ := hlen_spec hk
  have := hlen_le (k := (if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) (w := p :: w) (by rw [heval_cons, hw])
  simp only [List.length_cons] at this
  omega

theorem mem_range_gen_mul (p : Fin 3 × Bool) {k : collatzTower.P} :
    (∃ w, heval w = (if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) ↔ ∃ w, heval w = k := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(p.1, !p.2) :: w, ?_⟩
    rw [heval_cons, hw]
    obtain ⟨i, b⟩ := p
    cases b <;> simp
  · rintro ⟨w, rfl⟩
    exact ⟨p :: w, heval_cons p w⟩

/-- `|g k|_H ≤ |k|_H + 1` and `|k|_H ≤ |g k|_H + 1` for a generator `g^{±1}` (on all of `collatzTower.P`). -/
theorem hlen_gen_mul_bound (p : Fin 3 × Bool) (k : collatzTower.P) :
    hlen ((if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) ≤ hlen k + 1 ∧
      hlen k ≤ hlen ((if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) + 1 := by
  by_cases hk : ∃ w, heval w = k
  · refine ⟨hlen_gen_mul_le p hk, ?_⟩
    have hk' := (mem_range_gen_mul p).2 hk
    have := hlen_gen_mul_le (p.1, !p.2) hk'
    have e : (if (p.1, !p.2).2 then hgen (p.1, !p.2).1 else (hgen (p.1, !p.2).1)⁻¹) *
        ((if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k) = k := by
      obtain ⟨i, b⟩ := p
      cases b <;> simp
    rw [e] at this
    exact this
  · have hk' : ¬ ∃ w, heval w = (if p.2 then hgen p.1 else (hgen p.1)⁻¹) * k :=
      fun h => hk ((mem_range_gen_mul p).1 h)
    rw [hlen_of_not hk, hlen_of_not hk']
    omega

end Collatz
