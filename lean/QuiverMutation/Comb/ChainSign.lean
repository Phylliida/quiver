import QuiverMutation.Comb.PerronSign

/-!
# Class-level inputs of Theorem `chain` (axiom-removal milestone M-A7)

Blueprint `docs/axiom-removal/BLUEPRINT.md`, §3.3 and §5 (M-A7). Notation as in `TauShift.lean`:
`tcls y` is minus the class of the transjective lift `cT y`, `IsRegClass` is a regular class, and
`liftD B⁰ j` (`Reroot.lean`) is the class-level lift to the fundamental domain of the slice
`Σ_j = {τP_b : b < j} ∪ {P_b : b ≥ j}` (`[P_b] ↦ [I_b]` for `b < j`).

* `pF_liftD` (class-level `ChainCore.pF_liftP`): on a `d`-vector `d` (transjective or regular),
  `p(liftD j d) ≠ 0`; for `d = tcls y`, `p(liftD j d) < 0` exactly when `y` lies below `Σ_j`
  (`y₁ ≤ 1` for `y₂ < j`, `y₁ ≤ 0` otherwise); for regular `d`, `p(liftD j d) > 0`.
* `dvec_shift` (class-level `ChainCore.shift_ctOf`): `a` source rounds forwards and `b` backwards
  move a transjective `d`-vector `tcls y` to `tcls (y₁ + a - b, y₂)` and keep regular `d`-vectors
  regular (from (TS+) and (TS), `Reroot.lean`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ} {B0 : Mat n}

section Lift

variable {sd : SpectralData B0} (hF : AxisFacts sd) (hskew : IsSkew B0) (hup : UpperLabelled B0)
include hF hskew hup

/-- **The sign of `p` on lifted `d`-vectors** (class-level `pF_liftP`). Let `p > 0` on all
transjective classes. For `d = tcls y` or `d` regular: `p(liftD j d) ≠ 0`, and either `d = tcls y`
with `p(liftD j d) < 0` iff `y₁ ≤ 1` (for `y₂ < j`) resp. `y₁ ≤ 0` (for `y₂ ≥ j`), or `d` is regular
with `p(liftD j d) > 0`. The only class moved by `liftD j` is `tcls (1, i) = [P_i]` (`i < j`), to
`[I_i] = -[τP_i]`. -/
theorem pF_liftD (hpT : ∀ (a : ℤ) (i : Fin n), 0 < ev (pF sd) (tclass B0 a i)) (j : ℕ)
    {d : Vec n} (hd : (∃ y, d = tcls B0 y) ∨ IsRegClass B0 d) :
    ev (pF sd) (liftD B0 j d) ≠ 0 ∧
    ((∃ y, d = tcls B0 y ∧ (ev (pF sd) (liftD B0 j d) < 0 ↔
        y.1 ≤ (if (y.2 : ℕ) < j then 1 else 0))) ∨
      (IsRegClass B0 d ∧ 0 < ev (pF sd) (liftD B0 j d))) := by
  have hT := tclassSep_of_ev_pos hpT
  rcases hd with ⟨⟨a, i⟩, rfl⟩ | hR
  · by_cases ha0 : a ≤ 0
    · have hd : tcls B0 (a, i) = -tclass B0 a i := tcls_of_nonpos B0 ha0
      have hl : liftD B0 j (tcls B0 (a, i)) = tcls B0 (a, i) := by
        refine liftD_of_not fun b _ h => ?_
        rw [hd, ← tclass_zero_eq] at h
        exact hT 0 a b i h.symm
      rw [hl, hd, ev_neg]
      have := hpT a i
      refine ⟨by linarith, Or.inl ⟨(a, i), hd.symm, ⟨fun _ => ?_, fun _ => by linarith⟩⟩⟩
      simp only; split_ifs <;> omega
    · by_cases hb : a = 1 ∧ (i : ℕ) < j
      · obtain ⟨rfl, hij⟩ := hb
        have hl : liftD B0 j (tcls B0 (1, i)) = -tclass B0 1 i := by
          rw [tcls_one, liftD_projClass hij, tclass, ← coxeter_eq_coxPow_one hskew hup,
            coxeter_mulVec_projClass hskew hup, neg_neg]
        rw [hl, ev_neg]
        have := hpT 1 i
        refine ⟨by linarith, Or.inl ⟨(1, i), rfl, ⟨fun _ => ?_, fun _ => by linarith⟩⟩⟩
        simp only [if_pos hij, le_refl]
      · have hd : tcls B0 (a, i) = tclass B0 (a - 1) i := tcls_of_pos B0 (show 1 ≤ a by omega)
        have hl : liftD B0 j (tcls B0 (a, i)) = tcls B0 (a, i) := by
          refine liftD_of_not fun b hbj h => hb ?_
          rw [hd, ← tclass_zero_eq] at h
          obtain ⟨h1, h2⟩ := tclass_inj_of_sep hskew hup hT h
          exact ⟨by omega, h2 ▸ hbj⟩
        rw [hl, hd]
        have := hpT (a - 1) i
        refine ⟨this.ne', Or.inl ⟨(a, i), hd.symm, ⟨fun h => by linarith, fun h => ?_⟩⟩⟩
        exfalso
        simp only at h
        split_ifs at h with hij
        · exact hb ⟨by omega, hij⟩
        · omega
  · have hl : liftD B0 j d = d := liftD_of_not fun b _ => hR.ne_projClass b
    rw [hl]
    have := (pF_qF_regClass hF hskew hR).1
    exact ⟨this.ne', Or.inr ⟨hR, this⟩⟩

end Lift

/-- **Shifting a seed by source rounds**, class level (class-level `shift_ctOf`): `a` rounds
forwards and `b` rounds backwards move a transjective `d`-vector `tcls y` to
`tcls (y₁ + a - b, y₂)` and keep regular `d`-vectors regular. -/
theorem dvec_shift (hskew : IsSkew B0) (hup : UpperLabelled B0) (hT : TclassSep B0) (a b : ℕ)
    (ks : List (Fin n)) (c : Fin n) :
    (∀ y, dvec B0 ks c = tcls B0 y →
        dvec B0 (srcRep' n a ++ (srcRep' n b).reverse ++ ks) c = tcls B0 (y.1 + a - b, y.2)) ∧
      (IsRegClass B0 (dvec B0 ks c) →
        IsRegClass B0 (dvec B0 (srcRep' n a ++ (srcRep' n b).reverse ++ ks) c)) := by
  refine ⟨fun y hy => ?_, fun hR => ?_⟩
  · rw [List.append_assoc, dvec_srcRep_append hskew hup, dvec_revRep_append hskew hup, hy,
      iterate_tauInvD_tcls hskew hup hT, iterate_tauD_tcls hskew hup hT]
    congr 1
    ext <;> simp only; ring
  · have h1 := (regClass_revRep hskew hup hT hR b).1
    rw [List.append_assoc]
    exact (regClass_srcRep hskew hup hT h1 a).1

end QuiverMutation
