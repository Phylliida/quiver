import QuiverMutation.Tang.CompileN
import QuiverMutation.Collatz.Binary
import QuiverMutation.Collatz.Distance

/-!
# An explicit relator derivation of `[c, W(n) b W(n)⁻¹]` along the trajectory (upper-bound milestone U4)

`docs/collatz/DISTANCE-BLUEPRINT.md`, §6, step 4. In the free group `F(a, b, t, s, c)`:

* `RD x A S`: `x` is a product of `≤ A` conjugates `cⱼ rⱼ^{±1} cⱼ⁻¹` of the Collatz relators with total size
  (`Tang.dsize`) `≤ S`; `RD.mul`, `RD.inv`, `RD.conj` (conjugating by a word `d` costs `|d|` per term, additively),
  `RD.rel`.
* The basic congruences: `X h : t aʰ t⁻¹ ≡ a^{2h}`, `Y : t b t⁻¹ ≡ b`, `Zs k : s a^{6k} s⁻¹ ≡ a^{2k}`,
  `Q4 : s a⁴ b a⁻⁴ s⁻¹ ≡ a b a⁻¹`.
* The trajectory steps on `b_m = aᵐ b a⁻ᵐ`, the path `b_n ≡ V b₁ V⁻¹`, the binary spelling `W(n) ≡ aⁿ`, and the
  acceptance part `[c, V b₁ V⁻¹] ∈ R`; **`RD_collatzWordBin`**.
-/

namespace Collatz

open Tang WordProblem
open scoped commutatorElement

/-- Derivations over the Collatz relators. -/
abbrev DList := List (Word 5 × Word 5 × Bool)

/-- `x` has a derivation with `≤ A` terms and size `≤ S`. -/
def RD (x : FreeGroup (Fin 5)) (A S : ℕ) : Prop :=
  ∃ D : DList, (∀ t ∈ D, t.2.1 ∈ collatzRels) ∧ dval D = x ∧ D.length ≤ A ∧ dsize D ≤ S

theorem RD.one (A S : ℕ) : RD 1 A S := ⟨[], by simp, rfl, by simp, by simp [dsize]⟩

theorem RD.mono {x : FreeGroup (Fin 5)} {A S A' S' : ℕ} (h : RD x A S) (hA : A ≤ A') (hS : S ≤ S') :
    RD x A' S' := by
  obtain ⟨D, hD, hv, hl, hs⟩ := h
  exact ⟨D, hD, hv, hl.trans hA, hs.trans hS⟩

theorem RD.of_eq {x y : FreeGroup (Fin 5)} {A S : ℕ} (h : RD x A S) (e : x = y) : RD y A S := e ▸ h

theorem dval_append (D D' : DList) : dval (D ++ D') = dval D * dval D' := by
  simp [dval, List.map_append, List.prod_append]

theorem dsize_append (D D' : DList) : dsize (D ++ D') = dsize D + dsize D' := by
  simp [dsize, List.map_append, List.sum_append]

theorem RD.mul {x y : FreeGroup (Fin 5)} {A S A' S' : ℕ} (hx : RD x A S) (hy : RD y A' S') :
    RD (x * y) (A + A') (S + S') := by
  obtain ⟨D, hD, rfl, hl, hs⟩ := hx
  obtain ⟨D', hD', rfl, hl', hs'⟩ := hy
  refine ⟨D ++ D', fun t ht => ?_, dval_append D D', by simp; omega, by rw [dsize_append]; omega⟩
  rcases List.mem_append.1 ht with h | h
  · exact hD t h
  · exact hD' t h

theorem dval_inv : ∀ D : DList, dval ((D.map fun t => (t.1, t.2.1, !t.2.2)).reverse) = (dval D)⁻¹
  | [] => by simp [dval]
  | t :: D => by
    rw [List.map_cons, List.reverse_cons, dval_append, dval_inv D]
    simp only [dval, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
    cases t.2.2 <;> simp [mul_assoc]

theorem dsize_inv (D : DList) : dsize ((D.map fun t => (t.1, t.2.1, !t.2.2)).reverse) = dsize D := by
  simp [dsize, List.map_reverse, List.sum_reverse, Function.comp_def]

theorem RD.inv {x : FreeGroup (Fin 5)} {A S : ℕ} (hx : RD x A S) : RD x⁻¹ A S := by
  obtain ⟨D, hD, rfl, hl, hs⟩ := hx
  refine ⟨(D.map fun t => (t.1, t.2.1, !t.2.2)).reverse, fun t ht => ?_, dval_inv D, by simpa using hl,
    by rw [dsize_inv]; exact hs⟩
  simp only [List.mem_reverse, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact hD t' ht'

theorem dval_conj (d : Word 5) : ∀ D : DList,
    dval (D.map fun t => (d ++ t.1, t.2)) = FreeGroup.mk d * dval D * (FreeGroup.mk d)⁻¹
  | [] => by simp only [dval, List.map_nil, List.prod_nil, mul_one, mul_inv_cancel]
  | t :: D => by
    have ih := dval_conj d D
    simp only [dval, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, ← FreeGroup.mul_mk]
    group

theorem dsize_conj (d : Word 5) : ∀ D : DList,
    dsize (D.map fun t => (d ++ t.1, t.2)) = dsize D + d.length * D.length
  | [] => by simp [dsize]
  | t :: D => by
    have ih := dsize_conj d D
    simp only [dsize, List.map_cons, List.sum_cons, List.length_cons, List.length_append] at ih ⊢
    rw [ih]; ring

/-- Conjugation by a word costs `|d|` per term. -/
theorem RD.conj {x : FreeGroup (Fin 5)} {A S : ℕ} (hx : RD x A S) (d : Word 5) :
    RD (FreeGroup.mk d * x * (FreeGroup.mk d)⁻¹) A (S + d.length * A) := by
  obtain ⟨D, hD, rfl, hl, hs⟩ := hx
  refine ⟨D.map fun t => (d ++ t.1, t.2), fun t ht => ?_, dval_conj d D, by simpa using hl, ?_⟩
  · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    exact hD t' ht'
  · rw [dsize_conj]
    have := Nat.mul_le_mul_left d.length hl
    omega

/-- A relator. -/
theorem RD.rel {r : Word 5} (hr : r ∈ collatzRels) (ε : Bool) :
    RD (if ε then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) 1 (r.length + 1) := by
  refine ⟨[([], r, ε)], by simpa using hr, ?_, le_rfl, by simp [dsize]⟩
  simp [dval]

/-! ### Generators and relators as group elements -/

/-- The generators. -/
abbrev ga' : FreeGroup (Fin 5) := FreeGroup.of 0
abbrev gb' : FreeGroup (Fin 5) := FreeGroup.of 1
abbrev gt' : FreeGroup (Fin 5) := FreeGroup.of 2
abbrev gs' : FreeGroup (Fin 5) := FreeGroup.of 3
abbrev gc' : FreeGroup (Fin 5) := FreeGroup.of 4

theorem rel_mem (i : Fin 7) : collatzRels.get ⟨i, by rw [collatzRels_length]; exact i.2⟩ ∈ collatzRels :=
  List.get_mem _ _

/-- The word `aᵐ`. -/
def aW (m : ℕ) : Word 5 := List.replicate m (0, true)

theorem mk_aW (m : ℕ) : FreeGroup.mk (aW m) = ga' ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [aW, List.replicate_succ', ← FreeGroup.mul_mk, ← aW, ih, pow_succ]; rfl

theorem length_aW (m : ℕ) : (aW m).length = m := by simp [aW]

/-! ### The basic congruences -/

theorem r1_mem : [(2, false), (0, true), (0, true), (2, true), (0, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r2_mem : [(2, false), (1, true), (2, true), (1, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r3_mem : [(3, false), (0, true), (0, true), (3, true),
    (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r4_mem : [(3, false), (0, true), (1, true), (0, false), (3, true),
    (0, true), (0, true), (0, true), (0, true), (1, false),
    (0, false), (0, false), (0, false), (0, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r5_mem : [(4, true), (2, true), (4, false), (2, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r6_mem : [(4, true), (3, true), (4, false), (3, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp
theorem r7_mem : [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false),
    (0, false)] ∈ collatzRels := by
  rw [collatzRels_eq]; simp

/-- `mk` of a cons as a product (no loop). -/
theorem mkc (p : Fin 5 × Bool) (l : Word 5) :
    FreeGroup.mk (p :: l) = (if p.2 then FreeGroup.of p.1 else (FreeGroup.of p.1)⁻¹) * FreeGroup.mk l := by
  rw [mk_cons]; obtain ⟨i, b⟩ := p; cases b
  · simp [mk_false]
  · rfl

theorem mk_nil' : FreeGroup.mk ([] : Word 5) = 1 := rfl

theorem mkc_true (i : Fin 5) (l : Word 5) : FreeGroup.mk ((i, true) :: l) = FreeGroup.of i * FreeGroup.mk l := by
  rw [mkc, if_pos rfl]

theorem mk_single_true (i : Fin 5) : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl

/-- `t a t⁻¹ ≡ a²`, one term. -/
theorem RD_X1 : RD (gt' * ga' * gt'⁻¹ * (ga' ^ 2)⁻¹) 1 7 := by
  have h := (RD.rel r1_mem false).conj [(2, true)]
  refine (h.of_eq ?_).mono le_rfl (by simp)
  simp only [Bool.false_eq_true, if_false, mkc, mk_nil', if_true]
  group

/-- **`X h`: `t aʰ t⁻¹ ≡ a^{2h}`** with `h` terms and size `h² + 6h`. -/
theorem RD_X : ∀ h : ℕ, RD (gt' * ga' ^ h * gt'⁻¹ * (ga' ^ (2 * h))⁻¹) h (h * h + 6 * h)
  | 0 => by simpa using RD.one 0 0
  | h + 1 => by
    have ih := RD_X h
    have h1 := RD_X1.conj (aW (2 * h))
    rw [mk_aW, length_aW] at h1
    refine ((ih.mul h1).of_eq ?_).mono (by omega) (by nlinarith)
    group

/-- `Y : t b t⁻¹ ≡ b`. -/
theorem RD_Y : RD (gt' * gb' * gt'⁻¹ * gb'⁻¹) 1 6 := by
  have h := ((RD.rel r2_mem true).conj [(2, true)]).inv
  refine (h.of_eq ?_).mono le_rfl (by simp)
  simp only [if_true, mkc, mk_nil', Bool.false_eq_true, if_false]
  group

/-- `s a⁶ s⁻¹ ≡ a²`, one term. -/
theorem RD_Z1 : RD (gs' * ga' ^ 6 * gs'⁻¹ * (ga' ^ 2)⁻¹) 1 12 := by
  have h := (RD.rel r3_mem false).conj [(3, true)]
  refine (h.of_eq ?_).mono le_rfl (by simp)
  simp only [Bool.false_eq_true, if_false, mkc, mk_nil', if_true]
  group

/-- **`Zs k`: `s a^{6k} s⁻¹ ≡ a^{2k}`.** -/
theorem RD_Z : ∀ k : ℕ, RD (gs' * ga' ^ (6 * k) * gs'⁻¹ * (ga' ^ (2 * k))⁻¹) k (k * k + 12 * k)
  | 0 => by simpa using RD.one 0 0
  | k + 1 => by
    have ih := RD_Z k
    have h1 := RD_Z1.conj (aW (2 * k))
    rw [mk_aW, length_aW] at h1
    refine ((ih.mul h1).of_eq ?_).mono (by omega) (by nlinarith)
    group

/-- `Q4 : s a⁴ b a⁻⁴ s⁻¹ ≡ a b a⁻¹`. -/
theorem RD_Q : RD (gs' * (ga' ^ 4 * gb' * (ga' ^ 4)⁻¹) * gs'⁻¹ * (ga' * gb' * ga'⁻¹)⁻¹) 1 16 := by
  have h := (RD.rel r4_mem false).conj [(3, true)]
  refine (h.of_eq ?_).mono le_rfl (by simp)
  simp only [Bool.false_eq_true, if_false, mkc, mk_nil', if_true]
  group

/-! ### Words for the conjugators -/

/-- `b_m = aᵐ b a⁻ᵐ`. -/
abbrev bU (m : ℕ) : FreeGroup (Fin 5) := ga' ^ m * gb' * (ga' ^ m)⁻¹

theorem mk_invWord (w : Word 5) : FreeGroup.mk (invWord w) = (FreeGroup.mk w)⁻¹ :=
  (FreeGroup.inv_mk).symm

/-- The word of `b_m`. -/
def bW (m : ℕ) : Word 5 := aW m ++ (1, true) :: invWord (aW m)

theorem mk_bW (m : ℕ) : FreeGroup.mk (bW m) = bU m := by
  rw [bW, ← FreeGroup.mul_mk, mkc, mk_invWord, mk_aW]
  simp only [if_true, bU, gb']
  group

theorem length_invWord (w : Word 5) : (invWord w).length = w.length := by simp [invWord]

theorem length_bW (m : ℕ) : (bW m).length = 2 * m + 1 := by
  simp [bW, invWord, length_aW]; ring

/-! ### The trajectory steps -/

/-- **Even step**: `t b_j t⁻¹ ≡ b_{2j}`. -/
theorem RD_even (j : ℕ) :
    RD (gt' * bU j * gt'⁻¹ * (bU (2 * j))⁻¹) (2 * j + 1) (6 * j * j + 15 * j + 6) := by
  have h1 := RD_Y.conj (aW (2 * j))
  rw [mk_aW, length_aW] at h1
  have h2 := (RD_X j).inv.conj (bW (2 * j))
  rw [mk_bW, length_bW] at h2
  have h := ((RD_X j).mul h1).mul h2
  refine (h.of_eq ?_).mono (by omega) (by nlinarith)
  group

/-- **Odd step**: `s b_{6k+4} s⁻¹ ≡ b_{2k+1}`. -/
theorem RD_odd (k : ℕ) :
    RD (gs' * bU (6 * k + 4) * gs'⁻¹ * (bU (2 * k + 1))⁻¹) (2 * k + 1) (6 * k * k + 29 * k + 16) := by
  have h1 := RD_Q.conj (aW (2 * k))
  rw [mk_aW, length_aW] at h1
  have h2 := (RD_Z k).inv.conj (bW (2 * k + 1))
  rw [mk_bW, length_bW] at h2
  have h := ((RD_Z k).mul h1).mul h2
  refine (h.of_eq ?_).mono (by omega) (by nlinarith)
  group

/-- **One Collatz step**: `b_m ≡ g b_{C(m)} g⁻¹` with `g ∈ {t, s}`. -/
theorem RD_step (m : ℕ) : ∃ g : Fin 5, (g = 2 ∨ g = 3) ∧
    RD (bU m * (FreeGroup.of g * bU (collatz m) * (FreeGroup.of g)⁻¹)⁻¹) (2 * m + 1)
      (6 * m * m + 29 * m + 16) := by
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j := ⟨m / 2, by omega⟩
    rw [collatz_of_even hm, show 2 * j / 2 = j by omega]
    refine ⟨2, Or.inl rfl, ((RD_even j).inv.of_eq ?_).mono (by omega) (by nlinarith)⟩
    simp only [bU, ga', gb', gt', gs', gc', ga, gb, gt, gs, gc]
    group
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    rw [collatz_of_odd hm, show 3 * (2 * k + 1) + 1 = 6 * k + 4 by ring]
    refine ⟨3, Or.inr rfl, ((RD_odd k).inv.of_eq ?_).mono (by omega) (by nlinarith)⟩
    simp only [bU, ga', gb', gt', gs', gc', ga, gb, gt, gs, gc]
    group

/-! ### The path -/

/-- **The path**: `b_m ≡ V b₁ V⁻¹` with `V` a word in `t, s` of length `K` (the number of steps). -/
theorem RD_path : ∀ (K m M : ℕ), collatz^[K] m = 1 → (∀ i ≤ K, collatz^[i] m ≤ M) →
    ∃ V : Word 5, V.length = K ∧ (∀ p ∈ V, p = (2, true) ∨ p = (3, true)) ∧
      RD (bU m * (FreeGroup.mk V * bU 1 * (FreeGroup.mk V)⁻¹)⁻¹) (K * (2 * M + 1))
        (K * (6 * M * M + 29 * M + 16) + K * K * (2 * M + 1))
  | 0, m, M, hK, _ => by
    simp only [Function.iterate_zero, id] at hK
    subst hK
    refine ⟨[], rfl, by simp, ((RD.one 0 0).of_eq ?_).mono (by simp) (by simp)⟩
    simp only [mk_nil', one_mul, inv_one, mul_one, mul_inv_cancel]
  | K + 1, m, M, hK, hM => by
    rw [Function.iterate_succ_apply] at hK
    obtain ⟨V', hV'l, hV'g, hV'⟩ := RD_path K (collatz m) M hK (fun i hi => by
      have := hM (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    obtain ⟨g, hg, hstep⟩ := RD_step m
    have hm : m ≤ M := hM 0 (by omega)
    have h2 := hV'.conj [(g, true)]
    simp only [List.length_singleton, one_mul] at h2
    have hmm : m * m ≤ M * M := Nat.mul_le_mul hm hm
    refine ⟨(g, true) :: V', by simp [hV'l], ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · rcases hg with rfl | rfl <;> simp
      · exact hV'g p hp
    · have h := hstep.mul h2
      refine (h.of_eq ?_).mono ?_ ?_
      · simp only [mkc_true, mk_single_true, mk_nil']
        group
      · nlinarith
      · nlinarith

/-! ### The binary spelling -/

/-- **`W(m) ≡ aᵐ`.** -/
theorem RD_bin (m : ℕ) : RD (FreeGroup.mk (binW m) * (ga' ^ m)⁻¹) m (5 * m * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  match m with
  | 0 => simpa [binW] using RD.one 0 0
  | 1 => exact (RD.one 1 5).of_eq (by simp [binW, mkc, mk_nil', ga, ga'])
  | m + 2 =>
    set h := (m + 2) / 2 with hh
    set ε := m % 2 with hε
    have hsplit : m + 2 = 2 * h + ε := by omega
    have hh1 : 1 ≤ h := by omega
    have ihh := ih h (by omega)
    have h1 := (ihh.conj [(2, true)]).mul (RD_X h)
    have h2 := h1.conj (aW ε)
    rw [mk_aW, length_aW] at h2
    simp only [List.length_singleton, one_mul] at h2
    have hε1 : ε ≤ 1 := by omega
    have hεh : ε * (h + h) ≤ 1 * (h + h) := Nat.mul_le_mul_right _ hε1
    have hsq : 4 * (h * h) ≤ (m + 2) * (m + 2) := by rw [hsplit]; nlinarith
    refine (h2.of_eq ?_).mono (by omega) (by nlinarith)
    rw [binW, ← hh]
    have hW : FreeGroup.mk ((if m % 2 = 0 then [] else [(ga, true)]) ++
        (gt, true) :: (binW h ++ [(gt, false)])) =
        ga' ^ ε * (gt' * FreeGroup.mk (binW h) * gt'⁻¹) := by
      rw [← FreeGroup.mul_mk, mkc, ← FreeGroup.mul_mk, mkc, mk_nil']
      have : FreeGroup.mk (if m % 2 = 0 then [] else [(ga, true)]) = ga' ^ ε := by
        rcases Nat.mod_two_eq_zero_or_one m with hm | hm
        · rw [if_pos hm, show ε = 0 by omega]; rfl
        · rw [if_neg (by omega), show ε = 1 by omega]; simp [mkc, mk_nil', ga, ga']
      rw [this]
      simp only [if_true, Bool.false_eq_true, if_false, gt, gt']
      group
    rw [hW, hsplit]
    simp only [mkc, if_true, mk_nil', bU, ga', gb', gt', gs', gc', ga, gb, gt, gs, gc]
    group

/-- **`W(n) b W(n)⁻¹ ≡ b_n`.** -/
theorem RD_Wb (n : ℕ) :
    RD (FreeGroup.mk (bnWordBin n) * (bU n)⁻¹) (2 * n) (10 * n * n + (2 * n + 1) * n) := by
  have hb := RD_bin n
  have h2 := hb.inv.conj (bW n)
  rw [mk_bW, length_bW] at h2
  have h := hb.mul h2
  refine (h.of_eq ?_).mono (by omega) (by nlinarith)
  rw [bnWordBin, ← FreeGroup.mul_mk, mkc, mk_invWord]
  simp only [if_true, bU, ga', gb', gt', gs', gc', ga, gb, gt, gs, gc]
  group

/-! ### The acceptance part -/

theorem mk_r5 : FreeGroup.mk [((4 : Fin 5), true), (2, true), (4, false), (2, false)] = ⁅gc', gt'⁆ := by
  simp only [mkc, mk_nil', if_true, Bool.false_eq_true, if_false, commutatorElement_def]; group

theorem mk_r6 : FreeGroup.mk [((4 : Fin 5), true), (3, true), (4, false), (3, false)] = ⁅gc', gs'⁆ := by
  simp only [mkc, mk_nil', if_true, Bool.false_eq_true, if_false, commutatorElement_def]; group

theorem mk_r7 : FreeGroup.mk [((4 : Fin 5), true), (0, true), (1, true), (0, false), (4, false), (0, true),
    (1, false), (0, false)] = ⁅gc', bU 1⁆ := by
  simp only [mkc, mk_nil', if_true, Bool.false_eq_true, if_false, commutatorElement_def]; group

/-- **Acceptance**: `[c, V b₁ V⁻¹] ∈ R` for a word `V` in `t, s`. -/
theorem RD_acc : ∀ V : Word 5, (∀ p ∈ V, p = (2, true) ∨ p = (3, true)) →
    RD ⁅gc', FreeGroup.mk V * bU 1 * (FreeGroup.mk V)⁻¹⁆ (2 * V.length + 1)
      (2 * V.length * V.length + 20 * V.length + 9)
  | [], _ => by
    have h := RD.rel r7_mem true
    rw [if_pos rfl, mk_r7] at h
    simpa using h
  | p :: V, hV => by
    have ih := RD_acc V fun q hq => hV q (List.mem_cons_of_mem _ hq)
    -- `[c, g]`
    have hg : ∃ g : Fin 5, p = (g, true) ∧ RD ⁅gc', FreeGroup.of g⁆ 1 5 := by
      rcases hV p List.mem_cons_self with rfl | rfl
      · refine ⟨2, rfl, ?_⟩
        have h := RD.rel r5_mem true
        rw [if_pos rfl, mk_r5] at h
        exact h
      · refine ⟨3, rfl, ?_⟩
        have h := RD.rel r6_mem true
        rw [if_pos rfl, mk_r6] at h
        exact h
    obtain ⟨g, rfl, hcg⟩ := hg
    have h2 := ih.conj [(g, true)]
    have h3 := hcg.inv.conj ((g, true) :: (V ++ bW 1 ++ invWord V) ++ [(g, false)])
    simp only [List.length_singleton, one_mul, List.length_cons, List.length_nil, List.length_append, length_bW,
      length_invWord, zero_add] at h2 h3
    have h := (hcg.mul h2).mul h3
    refine (h.of_eq ?_).mono ?_ ?_
    · simp only [mkc, if_true, Bool.false_eq_true, if_false, ← FreeGroup.mul_mk, mk_invWord, mk_bW, mk_nil',
        commutatorElement_def]
      group
    · simp only [List.length_cons]; omega
    · simp only [List.length_cons]
      nlinarith

/-! ### The derivation of `[c, W(n) b W(n)⁻¹]` -/

/-- **The relator derivation of the binary Collatz word**, for `n` reaching `1` with trajectory bounded by `M`. -/
theorem RD_collatzWordBin (n : ℕ) (hn : ∃ k, collatz^[k] n = 1) (M : ℕ)
    (hM : ∀ i ≤ collatzStop n, collatz^[i] n ≤ M) :
    RD (FreeGroup.mk (collatzWordBin n))
      (2 * (2 * n + collatzStop n * (2 * M + 1)) + 2 * collatzStop n + 1)
      (2 * (10 * n * n + (2 * n + 1) * n + (collatzStop n * (6 * M * M + 29 * M + 16) +
        collatzStop n * collatzStop n * (2 * M + 1))) + (2 * n + collatzStop n * (2 * M + 1)) +
        (2 * collatzStop n * collatzStop n + 20 * collatzStop n + 9)) := by
  obtain ⟨V, hVl, hVg, hpath⟩ := RD_path (collatzStop n) n M (collatzStop_spec hn) hM
  have hδ := (RD_Wb n).mul hpath
  have hacc := RD_acc V hVg
  rw [hVl] at hacc
  have hc := hδ.conj [(4, true)]
  simp only [List.length_singleton, one_mul] at hc
  have h := (hc.mul hacc).mul hδ.inv
  refine (h.of_eq ?_).mono (by omega) (by omega)
  rw [collatzWordBin, commC]
  simp only [mkc, if_true, Bool.false_eq_true, if_false, ← FreeGroup.mul_mk, mk_invWord, mk_nil',
    commutatorElement_def, bU, ga', gb', gt', gs', gc', ga, gb, gt, gs, gc]
  group

end Collatz
