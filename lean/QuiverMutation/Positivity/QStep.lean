import QuiverMutation.Positivity.Joint

/-!
# The induction step `Q(d-1) ∧ R'2(d) ⇒ Q(d)`

* `posMod_zero`, `qpos_zero`.
* `qpos_step`: `QPos (d-1) → R2Pos d → QPos d`.
* `posMod_wide`: walls in directions with at least three nonzero coordinates need only `QPos (d-1)`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

lemma posMod_zero {n : ℕ} {B : Mat n} (hB : IsSkew B) {v : Fin n →₀ ℕ} {W : (OpFam n)ˣ}
    (hW : W ∈ G B (Sall n) AddClosed.sall) : PosMod hB 0 v W := by
  refine ⟨fun _ => 0, 0, ?_⟩
  have hm : W⁻¹ * posU hB v (fun _ => 0) 0 ∈ G B (Sall n) AddClosed.sall :=
    (G B _ _).mul_mem ((G B _ _).inv_mem hW) (posU_mem hB v _ 0)
  exact geS_one_mem AddClosed.sall (fun x hx => one_le_tdeg hx) (geS_zero_mem AddClosed.sall hm)

lemma qpos_zero : QPos 0 := fun _ _ hB c N _ _ y _ _ =>
  posMod_zero hB (G_mono _ _ (fun _ h => h.1)
    (zeroPart_mem AddClosed.sall zero_not_mem_sall hB y (gcsd_mem hB c N)))

/-- Walls of `gcsd` are positive mod `d` given the joint hypothesis at every joint. -/
theorem posMod_of_joints {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) {n : ℕ} {B : Mat n} (hB : IsSkew B)
    (c : Fin n → ℕ → ℕ) (N : ℕ) {w : Fin n →₀ ℕ} (hw : IsPrim w) {y : Fin n → ℝ} (hy : GenZ y w)
    (hyw : zval y w = 0)
    (hR : ∀ t : ℝ, ∀ i j : Fin n, i ≠ j → zval (zt y (zfun B w) t) (eb i) = 0 →
      zval (zt y (zfun B w) t) (eb j) = 0 → R2Pos d) :
    PosMod hB d w (zeroPart B (Sall n) AddClosed.sall y (gcsd hB c N)) :=
  walk_posMod hB hw (gcsd_mem hB c N) hyw (fun a _ ha => hy.par ha) d (posMod_psiR_gcsd hB hw c N d)
    fun t _ h => joint_step hd hQ hB c N hw hy t (hR t) h

/-- **Induction step**: `Q(d-1) ∧ R'2(d) ⇒ Q(d)`. -/
theorem qpos_step {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) (hR : R2Pos d) : QPos d :=
  fun _ _ hB c N _ hw _ hy hyw => posMod_of_joints hd hQ hB c N hw hy hyw fun _ _ _ _ _ _ => hR

/-- Walls in directions with at least three nonzero coordinates only need `Q(d-1)`. -/
theorem posMod_wide {d : ℕ} (hd : 1 ≤ d) (hQ : QPos (d - 1)) {n : ℕ} {B : Mat n} (hB : IsSkew B)
    (c : Fin n → ℕ → ℕ) (N : ℕ) {w : Fin n →₀ ℕ} (hw : IsPrim w)
    (hwide : ∀ i j : Fin n, ∃ l, l ≠ i ∧ l ≠ j ∧ w l ≠ 0) {y : Fin n → ℝ} (hy : GenZ y w)
    (hyw : zval y w = 0) :
    PosMod hB d w (zeroPart B (Sall n) AddClosed.sall y (gcsd hB c N)) := by
  refine posMod_of_joints hd hQ hB c N hw hy hyw fun t i j hij hi hj => ?_
  exfalso
  obtain ⟨l, hli, hlj, hl⟩ := hwide i j
  exact hl (eb_pair_coord hB hw hy (fun a _ ha => hy.par ha) hij hli hlj hi hj)

end QuiverMutation.Positivity
