import QuiverMutation.Comb.TauShift
import QuiverMutation.AxisFacts

/-!
# Signs of the Perron functionals on `d`-vectors (axiom-removal milestone M-A5)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.3 ("Signs of `p`, `q`"). Notation as in
`TauShift.lean`: `d_a(ks) = dvec B⁰ ks a`, `[τ^a P_i] = tclass B⁰ a i`, `tcls`, `IsRegClass`.
`p = pF sd` and `q = qF sd` are the Perron functionals of spectral data `sd` (`Spectral.lean`), and
`AxisFacts sd` is the package of proved facts about them (`AxisFacts.lean`, discharged by
`axisFacts`). Positivity of `p` (resp. `q`) on all transjective classes (`pF_tclass_pos`,
`qF_tclass_pos` in `Perron.lean`, whose import closure is not allowed in `Comb/`) enters as the
hypothesis `hpT` (resp. `hqT`); either one gives `TclassSep B⁰` (`tclassSep_of_ev_pos`).

* `perron_regClass`: `p(-v) < 0 < q(-v)` on a regular class `v` (minus the class of a regular
  module). Class-level `PerronCT.perron_regular_ct`.
* `pF_dvec_pos_or`: a `d`-vector is `-[τ^a P_i]` with `a ≤ 0` (minus a preprojective class), or
  `p(d) > 0`. Class-level `PerronCT.pF_cls_neg_ct` (there `[N] = -d`).
* `qF_dvec_neg_or` (for the `λ₋` side): a `d`-vector is `[τ^a P_i]` with `a ≥ 0`, or `q(d) < 0`.
* `exists_tclass_depth`: finitely many vectors avoid `±[τ^a P_i]` for `|a|` large. Replaces the
  depth argument through `T_cls_inj` in `select_pass` (and `select_pass_minus`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B0 : Mat n}

/-- A functional that is positive on all transjective classes separates them from their negatives
(for `p`: `TauShift.tclassSep`). -/
theorem tclassSep_of_ev_pos {φ : Fin n → ℝ}
    (h : ∀ (a : ℤ) (i : Fin n), 0 < ev φ (tclass B0 a i)) : TclassSep B0 := by
  intro a b i j e
  have h1 := h a i
  have h2 := h b j
  rw [e, ev_neg] at h1
  linarith

section Signs

variable {sd : SpectralData B0} (hF : AxisFacts sd) (hskew : IsSkew B0)
include hF hskew

/-- **`p < 0 < q` on regular classes** (class-level `perron_regular_ct`): if `v` is regular, then
`-v` is a positive real root outside `±T`, so `AxisFacts.perron` applies. -/
theorem perron_regClass {v : Vec n} (hv : IsRegClass B0 v) :
    ev (pF sd) (-v) < 0 ∧ 0 < ev (qF sd) (-v) := by
  obtain ⟨hn, hr, ht⟩ := hv
  refine hF.perron ⟨hr.neg (isCartanLike_cartan hskew), nonneg_neg_iff_nonpos.2 hn⟩
    (fun x hx => (ht x.1 x.2).2 ?_) (fun x hx => (ht x.1 x.2).1 (neg_inj.1 hx))
  rw [← hx, neg_neg]

/-- `p > 0 > q` on regular classes. -/
theorem pF_qF_regClass {v : Vec n} (hv : IsRegClass B0 v) :
    0 < ev (pF sd) v ∧ ev (qF sd) v < 0 := by
  have h := perron_regClass hF hskew hv
  rw [ev_neg, ev_neg] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

variable (hup : UpperLabelled B0)
include hup

/-- **Sign of `p` on `d`-vectors** (class-level `pF_cls_neg_ct`): `d_k(ks)` is minus a
preprojective class `-[τ^a P_i]` (`a ≤ 0`), or `p(d_k) > 0`. By the trichotomy: `tcls y` with
`y₁ ≥ 1` is a transjective class (`p > 0`), and a regular class has `p > 0` by
`pF_qF_regClass`. -/
theorem pF_dvec_pos_or (hpT : ∀ (a : ℤ) (i : Fin n), 0 < ev (pF sd) (tclass B0 a i))
    (ks : List (Fin n)) (k : Fin n) :
    (∃ (a : ℤ) (i : Fin n), a ≤ 0 ∧ dvec B0 ks k = -tclass B0 a i) ∨
      0 < ev (pF sd) (dvec B0 ks k) := by
  rcases dvec_tcls_or_regClass hskew hup (tclassSep_of_ev_pos hpT) ks k with ⟨y, hy⟩ | hreg
  · by_cases h : y.1 ≤ 0
    · exact Or.inl ⟨y.1, y.2, h, by rw [hy, tcls_of_nonpos B0 h]⟩
    · right
      rw [hy, tcls_of_pos B0 (by omega)]
      exact hpT _ _
  · exact Or.inr (pF_qF_regClass hF hskew hreg).1

/-- **Sign of `q` on `d`-vectors** (mirror, for the `λ₋` side): `d_k(ks)` is a transjective
class `[τ^a P_i]` with `a ≥ 0` (preinjective, or `[P_i]`), or `q(d_k) < 0`. -/
theorem qF_dvec_neg_or (hqT : ∀ (a : ℤ) (i : Fin n), 0 < ev (qF sd) (tclass B0 a i))
    (ks : List (Fin n)) (k : Fin n) :
    (∃ (a : ℤ) (i : Fin n), 0 ≤ a ∧ dvec B0 ks k = tclass B0 a i) ∨
      ev (qF sd) (dvec B0 ks k) < 0 := by
  rcases dvec_tcls_or_regClass hskew hup (tclassSep_of_ev_pos hqT) ks k with ⟨y, hy⟩ | hreg
  · by_cases h : y.1 ≤ 0
    · right
      rw [hy, tcls_of_nonpos B0 h, ev_neg, neg_lt_zero]
      exact hqT _ _
    · exact Or.inl ⟨y.1 - 1, y.2, by omega, by rw [hy, tcls_of_pos B0 (by omega)]⟩
  · exact Or.inr (pF_qF_regClass hF hskew hreg).2

end Signs

/-- **Depth**: finitely many vectors `d a` are not `±[τ^{y₁} P_{y₂}]` once `|y₁| ≥ M`, since
`tclass` is injective (`tclass_inj_of_sep`). -/
theorem exists_tclass_depth (hskew : IsSkew B0) (hup : UpperLabelled B0) (hT : TclassSep B0)
    {ι : Type*} [Fintype ι] (d : ι → Vec n) :
    ∃ M : ℕ, ∀ a (y : ℤ × Fin n), (y.1 ≤ -(M : ℤ) ∨ (M : ℤ) ≤ y.1) →
      d a ≠ tclass B0 y.1 y.2 ∧ d a ≠ -tclass B0 y.1 y.2 := by
  have hfin : ∀ v : Vec n, ∃ b : ℕ, ∀ y : ℤ × Fin n, tclass B0 y.1 y.2 = v →
      -(b : ℤ) < y.1 ∧ y.1 < b := by
    intro v
    by_cases h : ∃ y : ℤ × Fin n, tclass B0 y.1 y.2 = v
    · obtain ⟨y0, hy0⟩ := h
      refine ⟨y0.1.toNat + (-y0.1).toNat + 1, fun y hy => ?_⟩
      have := (tclass_inj_of_sep hskew hup hT (hy.trans hy0.symm)).1
      omega
    · push Not at h
      exact ⟨0, fun y hy => absurd hy (h y)⟩
  choose bnd hbnd using hfin
  set M := Finset.univ.sup fun a => bnd (d a) ⊔ bnd (-d a)
  have hM1 : ∀ a, bnd (d a) ≤ M := fun a =>
    le_trans le_sup_left (Finset.le_sup (f := fun a => bnd (d a) ⊔ bnd (-d a)) (Finset.mem_univ a))
  have hM2 : ∀ a, bnd (-d a) ≤ M := fun a =>
    le_trans le_sup_right (Finset.le_sup (f := fun a => bnd (d a) ⊔ bnd (-d a)) (Finset.mem_univ a))
  refine ⟨M, fun a y hy => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h1 := hbnd (d a) y h.symm
    have h2 := hM1 a
    omega
  · have h1 := hbnd (-d a) y (by rw [h, neg_neg])
    have h2 := hM2 a
    omega

end QuiverMutation
