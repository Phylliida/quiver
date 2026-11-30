import QuiverMutation.Tang.InstanceS
import QuiverMutation.Tang.InstanceIff
import QuiverMutation.Tang.SlimBound

/-!
# The slim instance with per-pair offsets and small scales (reductions R1 + R2)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.1–2.2. Intermediate instance with the **committed** letters
(`Tang.vT`, `Membership.lean`); the final instance (B-I1) is the same construction for the parabolic
letters of track L.

For a presentation `rels`:
* `ETP rels = EmatP (vT rels)`: off-block entries `±4` and `±(|A_ij| + 4)` instead of `±(Lodd ± A_ij/2)`;
* `pTP rels f = (2 mT + 5) + idxFr f`: frozen scales `≤ 4 mT + 8` instead of `> Kstar`;
* `quiverOfP rels d` on the slim index type and numbering of `quiverOfS` (`N = 50 mT + 52`);
* **`isTrivial_iff_mutEquivP`**.
-/

namespace Tang

open QuiverMutation Matrix

variable {k : ℕ} (rels : List (WordProblem.Word k))

/-- The per-pair skew matrix of the instance. -/
def ETP : Matrix (KT rels) (KT rels) ℤ := EmatP (vT rels)

/-- The small frozen scales `p_f = 2 mT + 5 + idx f`. -/
def pTP : Fr (KT rels) V4 → ℕ := fun f => (2 * mT rels + 5) + idxFr rels f

theorem pTP_injective : Function.Injective (pTP rels) := by
  intro f g h
  simp only [pTP] at h
  exact idxFr_injective rels (by omega)

theorem pTP_big (f : Fr (KT rels) V4) : 4 < pTP rels f := by
  simp only [pTP]; omega

theorem pTP_notSq (f g : Fr (KT rels) V4) : pTP rels f ≠ pTP rels g ^ 2 := by
  have hf := idxFr_lt rels f
  simp only [pTP]
  intro h
  have hP : 2 * mT rels + 5 ≤ 2 * mT rels + 5 + idxFr rels g := Nat.le_add_right _ _
  nlinarith

theorem pTP_le (f : Fr (KT rels) V4) : pTP rels f ≤ 4 * mT rels + 8 := by
  have := idxFr_lt rels f
  simp only [pTP]; omega

/-- The slim quiver with per-pair offsets and small scales (computable). -/
def quiverOfP (d : V4 → KT rels → ℤ) : Mat (NTS rels) :=
  Matrix.reindex (eTS rels) (eTS rels) (M7S (slimT rels) (ETP rels) (pTP rels) d)

theorem quiverOfP_skew (d : V4 → KT rels → ℤ) : IsSkew (quiverOfP rels d) := by
  intro i j
  have hE := ehyp_EmatP (vT rels) (frameHyp_vT rels)
  have h6 : GIsSkew (M6S (slimT rels) (ETP rels) d) := fun x y => M6_skew hE.skew d _ _
  simp only [quiverOfP, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact attach_skew (scale_skew h6 (pTP rels)) (GwG (pTP rels)) _ _

/-- **Tang's reduction with per-pair offsets and small scales** for the presentation `rels`. -/
theorem isTrivial_iff_mutEquivP (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔
      MutEquiv (quiverOfP rels (XT rels)) (quiverOfP rels (YT rels u)) := by
  have hv := frameHyp_vT rels
  have hf := frame_iffP (vT rels) hv (LT rels u) (Lam (adj2 (wmat (commW u))) 1)
    (LT_mul_inv rels u) (LT_inv_mul rels u)
  have hr := rowOrbit_iff_mutEquivS_EmatP (slimT rels) hv (pTP_injective rels) (pTP_big rels)
    (pTP_notSq rels) (eTS rels) (XT rels) (YT rels u)
  rw [isTrivial_iff_refl rels u, ← hf]
  exact hr

end Tang

/-
Axiom check (`lean/scratch-BF/SmokeI1.lean`, 2026-11-30): `isTrivial_iff_mutEquivP`, `quiverOfP_skew` depend
on [propext, Classical.choice, Quot.sound].
Smoke test (same file), `rels = ([] : List (Word 1))`, `NTS = 352`: main entry `(0,4)` is `4` (committed
`quiverOfS`: `8198`); gadget vertex `24` to its marker `240`: `-68 = -2 · 2 p_f` with `p_f = 17` (committed:
`-41060`); the nonzero entries of row `0` are `±4, ±6` (main block) and `-136, -232, -256` (frozen).
-/
