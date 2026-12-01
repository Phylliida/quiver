import QuiverMutation.SmallCancel.TheoremJ
import QuiverMutation.SmallCancel.FreeProd.Cert
import QuiverMutation.Tang.InstanceSC2

/-!
# The `3(r+1)` quiver instance (SC-M6, quiver side)

`docs/small-cancellation/BLUEPRINT-SC.md`, §1.2–1.3 and §5.4.

* `repF2`: the letters `α ↦ gmatH 0`, `β ↦ gmatH 1` (faithful, in `Γ(4)`, by the ping-pong of `PingPongN`);
* `span_TLJ`: the spanning condition (flag 4): the head normals `1, α, β` span the orthogonal complement of
  `z₀ = (1, 0, 1, −1)`, so it suffices that the first relator normal `W` has `W₁₁ − W₀₁ − W₀₀ ≠ 0` (checked per
  instance by a kernel computation on `I4`, `toMat_w4`);
* `hFtw h`: the twisted `F₂`-images `h_{g_j} = pair(h_j) · pair(h_x)⁻¹`, `h_x = pair(h_x)` of certificate words
  (`iota_hFtw`);
* **`isTrivial_iff_mutEquivJ`**: for any presentation with an odd number of relators, any certificate words
  (`WinHyp`, reduced, even length) and the spanning check, `u = 1 ↔` the two stage-2 quivers on
  `4 · 3(r+1) + 4` vertices are mutation equivalent.
-/

namespace SmallCancel.QuiverJ

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ Tang QuiverMutation Matrix WordProblem

/-! ### The letters -/

/-- `α ↦ gmatH 0`, `β ↦ gmatH 1`. -/
def repF2 : RepJ (Fin 2) where
  mat a := gmatH a
  det a := det_gmatH _
  inj := genH_injective (fun a : Fin 2 => (a : ℤ)) (fun a b h => by
    simp only at h; exact Fin.ext (by exact_mod_cast h))
  gamma4 a := genH_mem_gamma4 (fun a : Fin 2 => (a : ℤ)) a

/-! ### Fast word matrices -/

/-- `2 × 2` integer matrices as data. -/
structure I4 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
deriving DecidableEq

def I4.mul (x y : I4) : I4 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩

def I4.toMat (x : I4) : Matrix (Fin 2) (Fin 2) ℤ := !![x.a, x.b; x.c, x.d]

theorem I4.toMat_mul (x y : I4) : (x.mul y).toMat = x.toMat * y.toMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [I4.mul, I4.toMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The letter matrices as data. -/
def letI4 (q : Fin 2 × Bool) : I4 :=
  if q.2 then ⟨1 + 8 * (q.1 : ℤ), -16 * (q.1 : ℤ) ^ 2, 4, 1 - 8 * (q.1 : ℤ)⟩
  else ⟨1 - 8 * (q.1 : ℤ), 16 * (q.1 : ℤ) ^ 2, -4, 1 + 8 * (q.1 : ℤ)⟩

/-- The matrix of a word as data. -/
def w4 (w : W2) : I4 := w.foldr (fun q acc => (letI4 q).mul acc) ⟨1, 0, 0, 1⟩

theorem toMat_letI4 (q : Fin 2 × Bool) : (letI4 q).toMat = repF2.wletter q := by
  rcases q with ⟨a, b⟩
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [letI4, I4.toMat, RepJ.wletter, repF2, gmatH, adj2]

theorem toMat_w4 (w : W2) : (w4 w).toMat = repF2.wmat w := by
  induction w with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> rfl
  | cons q w ih =>
    rw [w4, List.foldr_cons, ← w4, I4.toMat_mul, ih, toMat_letI4]
    simp [RepJ.wmat]

/-! ### The spanning condition -/

theorem span_TLJ {k : ℕ} (hF : Fin (k + 1) → W2) (r0 : Word k) (rest : List (Word k))
    (hW : (w4 (relJW hF r0)).d - (w4 (relJW hF r0)).b - (w4 (relJW hF r0)).a ≠ 0) :
    ∀ z, (∀ i, bil z (repF2.vJ ([] :: TLJ (r0 :: rest) hF) i) = 0) → z = 0 := by
  intro z hz
  have e0 := hz ⟨0, by simp⟩
  have e1 := hz ⟨1, by simp [TLJ]⟩
  have e2 := hz ⟨2, by simp [TLJ]⟩
  have e3 := hz ⟨3, by simp [TLJ]⟩
  have hM : repF2.wmat (relJW hF r0) = (w4 (relJW hF r0)).toMat := (toMat_w4 _).symm
  simp only [RepJ.vJ, List.get_eq_getElem, TLJ, List.flatMap_cons, List.cons_append,
    List.getElem_cons_zero, List.getElem_cons_succ] at e0 e1 e2 e3
  rw [hM] at e3
  set W := w4 (relJW hF r0)
  simp only [Tang.bil, vec2] at e0 e1 e2 e3
  rw [← toMat_w4] at e0 e1 e2
  simp [w4, letI4, I4.mul, I4.toMat] at e0 e1 e2
  simp [I4.toMat] at e3
  have h01 : z (0, 1) = 0 := by linarith
  have h11 : z (1, 1) = -z (0, 0) := by linarith
  have h10 : z (1, 0) = z (0, 0) := by linarith
  have h3 : z (0, 0) * (W.d - W.b - W.a) = 0 := by
    linear_combination e3 + W.c * h01 + W.b * h10 - W.a * h11
  have h00 : z (0, 0) = 0 := (mul_eq_zero.1 h3).resolve_right hW
  funext q
  rcases q with ⟨q1, q2⟩
  fin_cases q1 <;> fin_cases q2 <;> simp <;> linarith

/-! ### Twisted images of certificate words -/

/-- `h_{g_j} = pair(h_j) · pair(h_x)⁻¹`, `h_x = pair(h_x)`. -/
def hFtw {k : ℕ} (h : Fin (k + 1) → List (Fin 3)) : Fin (k + 1) → W2 :=
  Fin.lastCases (pairW (h (Fin.last k))) fun j => pairW (h j.castSucc) ++ invA (pairW (h (Fin.last k)))

theorem iota_pairW' {w : List (Fin 3)} (hw : Even w.length) : iota (FreeGroup.mk (pairW w)) = hJ w := by
  obtain ⟨n, hn⟩ := hw
  exact iota_pairW n w (by omega)

theorem iota_hFtw {k : ℕ} (h : Fin (k + 1) → List (Fin 3)) (heven : ∀ j, Even (h j).length)
    (g : Fin (k + 1)) : iota (FreeGroup.mk (hFtw h g)) = ((Embed.subst h).comp tau) (FreeGroup.of g) := by
  induction g using Fin.lastCases with
  | last =>
    simp only [hFtw, Fin.lastCases_last, MonoidHom.comp_apply, tau, FreeGroup.lift_apply_of, if_true,
      Embed.subst]
    rw [iota_pairW' (heven _)]
  | cast j =>
    have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
    simp only [hFtw, Fin.lastCases_castSucc, MonoidHom.comp_apply, tau, FreeGroup.lift_apply_of, hne,
      if_false, map_mul, map_inv, Embed.subst]
    rw [← FreeGroup.mul_mk, map_mul, mk_invA, map_inv, iota_pairW' (heven _), iota_pairW' (heven _)]

/-! ### The instance -/

variable {k : ℕ} (rels : List (Word k)) (h : Fin (k + 1) → List (Fin 3))

/-- The words `[] :: 𝒯'`. -/
def GJ : List W2 := [] :: TLJ rels (hFtw h)

/-- The normals. -/
def vJG : Fin (GJ rels h).length → V4 → ℤ := repF2.vJ (GJ rels h)

/-- Source rows. -/
def XJ : V4 → Fin (GJ rels h).length × Bool → ℤ := fun a => fRow (vJG rels h) (Pi.single a 1)

/-- The target matrix `Λ(ρ [h_x, ũ], 1)`. -/
def LJ (u : Word k) : Matrix V4 V4 ℤ := Lam (repF2.wmat (commJW (hFtw h) u)) 1

/-- Target rows. -/
def YJ (u : Word k) : V4 → Fin (GJ rels h).length × Bool → ℤ :=
  fun a => fRow (vJG rels h) (LJ h u *ᵥ Pi.single a 1)

/-- The source quiver. -/
def srcJ : Mat (NSC2of (GJ rels h).length) := quiverOfSC2m (vJG rels h) (XJ rels h)

/-- The target quiver of `u`. -/
def tgtJ (u : Word k) : Mat (NSC2of (GJ rels h).length) := quiverOfSC2m (vJG rels h) (YJ rels h u)

theorem length_GJ : (GJ rels h).length = 3 * (rels.length + 1) := by
  rw [GJ, List.length_cons, length_TLJ]; ring

theorem NSC2of_GJ : NSC2of (GJ rels h).length = 12 * (rels.length + 1) + 4 := by
  rw [NSC2of_eq, length_GJ]; ring

/-- **Theorem J + eq. (membership) + the stage-2 quiver**: `u = 1` in `⟨Fin k | rels⟩` iff the source and the
target quivers (`12 (r + 1) + 4` vertices) are mutation equivalent. -/
theorem isTrivial_iff_mutEquivJ {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (heven : ∀ j, Even (h j).length) (hodd : Odd rels.length)
    (hspan : ∀ z, (∀ i, Tang.bil z (vJG rels h i) = 0) → z = 0) (u : Word k) :
    IsTrivial rels u ↔ MutEquiv (srcJ rels h) (tgtJ rels h u) := by
  rw [theoremJ rels (hFtw h) ((Embed.subst h).comp tau) (iota_hFtw h heven)
    (fun w hw => (twist_mem_iff h hW hred rels w).1 hw) u, repF2.mem_NJ_iff_refl (hasGensJ_TLJ rels _)]
  have hm : Even (GJ rels h).length := by
    rw [length_GJ]; obtain ⟨t, ht⟩ := hodd; exact ⟨3 * t + 3, by rw [ht]; ring⟩
  have hm3 : 3 ≤ (GJ rels h).length := by rw [length_GJ]; omega
  exact refl_iff_mutEquivSC2m (vJG rels h) (repF2.frameHyp_vJ (by omega) hspan) hm hm3
    (repF2.vJ_mod4 _) _ _ (repF2.lamJ_mul_inv _) (repF2.lamJ_inv_mul _) (repF2.lamJ_mod4 _)

end SmallCancel.QuiverJ
