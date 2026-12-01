import QuiverMutation.Collatz.Tern.Britton
import QuiverMutation.Collatz.Tern.Presentation
import QuiverMutation.Collatz.AffineTwoGen
import QuiverMutation.Tang.CompileN

/-!
# Diagram-free count of the acceptance relators: `#c-uses ≥ 2 δ(n) + 1`

`docs/collatz/BAND-BLUEPRINT.md`, §8a (II). The free group on `a, b, t, s, c, p` acts on `ℤ^{tern3Tower.P}` by affine
maps: `a, b, t, s, p` by left translation, `c` by translation by `f = |·|_H` (`hlen3`). The carry, the `t,s`-relators
and `[p, t], [p, s]` act trivially, a `c`-relator `[c, h]` (`h ∈ {t, s, b₁}`) is the translation by `f − f(h⁻¹ ·)`,
bounded by `1` (`hlen3_gen_mul_bound`), and conjugation by affine isometries keeps such bounds. Hence the image of a
derivation is a translation bounded by its number of `c`-relator uses, while `[c, b_n]` translates the coordinate
`b_n` by `f(b_n) = |b_n|_H ≥ 2 δ(n) + 1` (`hlen3_bx_ge`).

* `cRels3`, `isCRel`, `isCRel_charged`;
* **`c_uses_ge`**.
-/

namespace Collatz.Tern

open WordProblem Multiplicative Collatz Tang

/-- The acceptance relators `[c, t], [c, s], [c, b₁]`. -/
def cRels3 : List (Word 6) :=
  [liftW (commC [(gt, true)]), liftW (commC [(gs, true)]), liftW (commC (bnWord 1))]

/-- Is `r` an acceptance relator? -/
def isCRel (r : Word 6) : Bool := decide (r ∈ cRels3)

theorem isCRel_charged {r : Word 6} (h : isCRel r = true) : charged r = true := by
  simp only [isCRel, decide_eq_true_eq, cRels3, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> decide

/-! ### The affine action -/

/-- The images of `a, b, t, s, (c), p` in `tern3Tower.P`. -/
noncomputable def gT6 : Fin 6 → tern3Tower.P :=
  ![tern3Tower.emb A3, tern3Tower.emb b3, tL3, sL3, 1, tern3Tower.emb P3]

/-- The weight `f = |·|_H`. -/
noncomputable def f3 (k : tern3Tower.P) : ℤ := (hlen3 k : ℤ)

/-- The generators as affine maps. -/
noncomputable def gP6 (j : Fin 6) : Equiv.Perm (tern3Tower.P → ℤ) :=
  if j = 4 then trP2 f3 else Lp2 (gT6 j)

/-- The action of the free group. -/
noncomputable def ψ6 : FreeGroup (Fin 6) →* Equiv.Perm (tern3Tower.P → ℤ) := FreeGroup.lift gP6

theorem ψ6_mk (w : Word 6) : ψ6 (FreeGroup.mk w) = evalW gP6 w := lift_mk_eq_evalW _ _

theorem isAI_gP6 (j : Fin 6) : IsAI (gP6 j) := by
  unfold gP6; split_ifs
  · exact isAI_trP2 _
  · exact isAI_Lp2 _

theorem isAI_gP6_inv (j : Fin 6) : IsAI (gP6 j)⁻¹ := by
  unfold gP6; split_ifs
  · exact ⟨id, 1, Or.inl rfl, -f3, fun z => by funext i; simp [trP2_inv_apply, sub_eq_add_neg]⟩
  · rw [← map_inv]; exact isAI_Lp2 _

theorem isAI_ψ6 (g : FreeGroup (Fin 6)) : IsAI (ψ6 g) := by
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact ⟨id, 1, Or.inl rfl, 0, fun z => by funext i; simp⟩
  | of j => rw [ψ6, FreeGroup.lift_apply_of]; exact isAI_gP6 j
  | inv_of j _ => rw [map_inv, ψ6, FreeGroup.lift_apply_of]; exact isAI_gP6_inv j
  | mul x y hx hy => rw [map_mul]; exact hx.mul hy

/-! ### Relators -/

theorem gens3_eq_of (j : Fin 6) (hj : j ≠ 4) : gens3 j = HNNExtension.of (gT6 j) := by
  fin_cases j <;> first | exact absurd rfl hj | rfl

theorem evalW_gens3_cfree : ∀ (r : Word 6), (∀ p ∈ r, p.1 ≠ 4) →
    evalW gens3 r = HNNExtension.of (evalW gT6 r)
  | [], _ => by simp
  | p :: r, h => by
    rw [evalW_cons, evalW_cons, evalW_gens3_cfree r (fun q hq => h q (List.mem_cons_of_mem _ hq)), map_mul]
    rw [gens3_eq_of p.1 (h p List.mem_cons_self)]
    obtain ⟨i, b⟩ := p
    cases b <;> simp

theorem evalW_gP6_cfree : ∀ (r : Word 6), (∀ p ∈ r, p.1 ≠ 4) → evalW gP6 r = Lp2 (evalW gT6 r)
  | [], _ => by simp
  | p :: r, h => by
    rw [evalW_cons, evalW_cons, evalW_gP6_cfree r (fun q hq => h q (List.mem_cons_of_mem _ hq)), map_mul]
    have hp := h p List.mem_cons_self
    have hg : gP6 p.1 = Lp2 (gT6 p.1) := by unfold gP6; rw [if_neg hp]
    obtain ⟨i, b⟩ := p
    cases b <;> simp [hg]

theorem evalW_gT6_rel {r : Word 6} (hr : r ∈ ternRels) (hc : ∀ p ∈ r, p.1 ≠ 4) : evalW gT6 r = 1 := by
  have h := relators3_hold r hr
  rw [evalW_gens3_cfree r hc] at h
  exact HNNExtension.of_injective (φ := MulEquiv.refl tGen3) (h.trans (map_one _).symm)

theorem f3_lip (i : Fin 3) (k : tern3Tower.P) : |f3 k - f3 ((hgen3 i)⁻¹ * k)| ≤ 1 := by
  have h := hlen3_gen_mul_bound (i, false) k
  simp only [Bool.false_eq_true, if_false] at h
  simp only [f3]
  rw [abs_le]
  constructor <;> omega

theorem cRel_isTr (i : Fin 3) :
    IsTr 1 (trP2 f3 * Lp2 (hgen3 i) * (trP2 f3)⁻¹ * (Lp2 (hgen3 i))⁻¹) := by
  rw [comm_trP2]
  exact isTr_trP2 (fun k => by exact_mod_cast f3_lip i k)

theorem bx1_eq' : tern3Tower.emb A3 * tern3Tower.emb b3 * (tern3Tower.emb A3)⁻¹ = hgen3 0 := by
  rw [bx1_eq.symm]; rfl

/-- **Every relator acts as a translation, bounded by `1` for the acceptance relators and `0` otherwise.** -/
theorem relator_isTr6 {r : Word 6} (hr : r ∈ ternRels) :
    IsTr (if isCRel r then 1 else 0) (ψ6 (FreeGroup.mk r)) := by
  rw [ψ6_mk]
  have hr' := hr
  simp only [ternRels, collatzRels_eq, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (rw [evalW_gP6_cfree _ (by decide), evalW_gT6_rel hr (by decide), map_one]
       exact IsTr.one _)
    | skip
  · have e : evalW gP6 (liftW [(4, true), (2, true), (4, false), (2, false)]) =
        trP2 f3 * Lp2 (hgen3 1) * (trP2 f3)⁻¹ * (Lp2 (hgen3 1))⁻¹ := by
      simp [liftW, evalW, gP6, gT6, hgen3, mul_assoc]
    rw [e, show isCRel (liftW [(4, true), (2, true), (4, false), (2, false)]) = true by decide]
    exact cRel_isTr 1
  · have e : evalW gP6 (liftW [(4, true), (3, true), (4, false), (3, false)]) =
        trP2 f3 * Lp2 (hgen3 2) * (trP2 f3)⁻¹ * (Lp2 (hgen3 2))⁻¹ := by
      simp [liftW, evalW, gP6, gT6, hgen3, mul_assoc]
    rw [e, show isCRel (liftW [(4, true), (3, true), (4, false), (3, false)]) = true by decide]
    exact cRel_isTr 2
  · have e : evalW gP6 (liftW [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false),
        (0, false)]) = trP2 f3 * Lp2 (hgen3 0) * (trP2 f3)⁻¹ * (Lp2 (hgen3 0))⁻¹ := by
      rw [← bx1_eq']
      simp [liftW, evalW, gP6, gT6, mul_assoc]
    rw [e, show isCRel (liftW [(4, true), (0, true), (1, true), (0, false), (4, false), (0, true), (1, false),
        (0, false)]) = true by decide]
    exact cRel_isTr 0

/-! ### Derivations -/

theorem ψ6_dval_isTr : ∀ D : List (Word 6 × Word 6 × Bool), (∀ q ∈ D, q.2.1 ∈ ternRels) →
    IsTr (D.countP (fun q => isCRel q.2.1)) (ψ6 (dval D))
  | [], _ => by simpa [dval] using IsTr.one (K := tern3Tower.P) 0
  | ⟨c, r, b⟩ :: D, hD => by
    have ih := ψ6_dval_isTr D fun q hq => hD q (List.mem_cons_of_mem _ hq)
    have hr := relator_isTr6 (hD ⟨c, r, b⟩ List.mem_cons_self)
    have hcp := (isAI_ψ6 (FreeGroup.mk c)).cp
    have hterm : IsTr (if isCRel r then 1 else 0)
        (ψ6 (FreeGroup.mk c * (if b then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) * (FreeGroup.mk c)⁻¹)) := by
      rw [map_mul, map_mul, map_inv]
      cases b
      · simp only [Bool.false_eq_true, if_false, map_inv]
        exact hcp _ _ hr.inv
      · simp only [if_true]
        exact hcp _ _ hr
    have e : dval (⟨c, r, b⟩ :: D) =
        (FreeGroup.mk c * (if b then FreeGroup.mk r else (FreeGroup.mk r)⁻¹) * (FreeGroup.mk c)⁻¹) * dval D := by
      simp only [dval, List.map_cons, List.prod_cons]
    rw [e, map_mul, List.countP_cons]
    have := hterm.mul ih
    refine this.mono (le_of_eq ?_)
    split_ifs <;> omega

/-! ### The target -/

theorem gP6_carry : gP6 5 * gP6 0 * (gP6 5)⁻¹ = gP6 0 ^ 3 := by
  have h := congrArg (fun x => Lp2 (tern3Tower.emb x)) P3_A3
  simp only [map_mul, map_inv, map_zpow] at h
  simpa [gP6, gT6] using h

theorem evalW_gT6_bn (n : ℕ) :
    tern3Tower.emb A3 ^ n * tern3Tower.emb b3 * (tern3Tower.emb A3 ^ n)⁻¹ =
      tern3Tower.emb (bx ((n : ℤ) : Z3)) := by
  have : bx ((n : ℤ) : Z3) = bb3 (cΓ n) := by rw [bx, cΓ, aΓ_zpow]
  rw [this, bb3_aΓ_pow]
  simp [map_mul, map_inv]

theorem ψ6_target (n : ℕ) :
    ψ6 (FreeGroup.mk (ternWord n)) =
      trP2 (fun k => f3 k - f3 ((tern3Tower.emb (bx ((n : ℤ) : Z3)))⁻¹ * k)) := by
  rw [ψ6_mk, evalW_ternWord gP6 gP6_carry, evalW_ternBn gP6 gP6_carry]
  have hb : gP6 0 ^ n * gP6 1 * (gP6 0 ^ n)⁻¹ = Lp2 (tern3Tower.emb (bx ((n : ℤ) : Z3))) := by
    rw [← evalW_gT6_bn n]
    simp [gP6, gT6, map_mul, map_inv, map_pow]
  rw [hb, show gP6 4 = trP2 f3 by simp [gP6], comm_trP2]

/-- **The number of acceptance-relator uses in any derivation of `u_n` is at least `2 δ(n) + 1`.** -/
theorem c_uses_ge (n : ℕ) (hn : ∃ k, collatz^[k] n = 1) (D : List (Word 6 × Word 6 × Bool))
    (hD : ∀ q ∈ D, q.2.1 ∈ ternRels) (hv : dval D = FreeGroup.mk (ternWord n)) :
    2 * cdist n + 1 ≤ D.countP (fun q => isCRel q.2.1) := by
  have hT := ψ6_dval_isTr D hD
  rw [hv, ψ6_target] at hT
  set hb := tern3Tower.emb (bx ((n : ℤ) : Z3))
  have hval := hT.apply_eq (v := fun k => f3 k - f3 (hb⁻¹ * k)) (fun z => rfl) hb
  rw [inv_mul_cancel] at hval
  have h1 : hlen3 (1 : tern3Tower.P) = 0 := by
    have := hlen3_le (k := (1 : tern3Tower.P)) (w := []) rfl
    simpa using this
  simp only [f3, h1, Nat.cast_zero, sub_zero, Nat.abs_cast] at hval
  have h2 : hlen3 hb ≤ D.countP (fun q => isCRel q.2.1) := by exact_mod_cast hval
  have h3 : 2 * cdist n + 1 ≤ hlen3 hb := hlen3_bx_ge ((natCast_mem_compOne_iff n).2 hn)
  omega

end Collatz.Tern
