import QuiverMutation.Tang.PingPong

/-!
# Parabolic letters: the half-spaced ping-pong family and a Nielsen move (milestone B-L1)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.3 (reduction R3).

The committed representation (`Tang/PingPong.lean`) sends the substituted generators `a_i = t_i s_i`
to products `gmat (4+2i) · gmat (5+2i)`, which are hyperbolic (`|tr| = 254`), so powers `a^n` and the
two-generator words cost `8` bits per letter. Here:

* `gmatH j = U'^j V U'^{-j} = !![1+8j, −16j²; 4, 1−8j]` with `U' = !![1,2;0,1]`, `V = !![1,0;4,1]`
  (in `Γ(4)`, which is normal in `SL(2,ℤ)`); in the coordinates `(v₀ − 2j v₁, v₁)` it is the shear
  `(p, w) ↦ (p, w + 4p)`, so the ping-pong proof of `PingPong.lean` goes through with spacing `2`:
  `genH_injective` for **any** injective index map `f : ι → ℤ`;
* the involution `nielsen : t i ↦ t i · s i, s i ↦ (s i)⁻¹` of `F(Gen k)`;
* `phiN = lift (genH idxN) ∘ nielsen` with `idxN : t i ↦ i, x ↦ −1, pad e ↦ −2−e, s i ↦ −4−i`:
  `phiN_injective`, `phiN_mem_gamma4`, and `phiN_ts : φN(t_i s_i) = gmatH i` (a parabolic, so
  powers of the substituted generators grow linearly);
* `spanH`: (F4) for the fixed normals `1, gmatH (−1), gmatH (−2), gmatH (−3)` (the images of `[]`, `x`,
  `pad 0`, `pad 1`, independent of `k`).
-/

namespace Tang

open Matrix

/-- `U'^j V U'^{-j}` with `U' = !![1,2;0,1]`, `V = !![1,0;4,1]`. -/
def gmatH (j : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1 + 8 * j, -16 * j ^ 2; 4, 1 - 8 * j]

lemma det_gmatH (j : ℤ) : (gmatH j).det = 1 := by
  rw [gmatH, det_fin_two_of]; ring

/-- The coordinate `p' = v₀ − 2 j v₁`. -/
def pcH (j : ℤ) (v : Fin 2 → ℤ) : ℤ := v 0 - 2 * j * v 1

lemma pcH_gmatH (j : ℤ) (v : Fin 2 → ℤ) : pcH j (gmatH j *ᵥ v) = pcH j v := by
  simp [pcH, gmatH, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma snd_gmatH (j : ℤ) (v : Fin 2 → ℤ) : (gmatH j *ᵥ v) 1 = v 1 + 4 * pcH j v := by
  simp [pcH, gmatH, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma pcH_adj (j : ℤ) (v : Fin 2 → ℤ) : pcH j (adj2 (gmatH j) *ᵥ v) = pcH j v := by
  simp [pcH, gmatH, adj2, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma snd_adjH (j : ℤ) (v : Fin 2 → ℤ) : (adj2 (gmatH j) *ᵥ v) 1 = v 1 - 4 * pcH j v := by
  simp [pcH, gmatH, adj2, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma nz_pcH {j : ℤ} (v : NZ) : pcH j v.1 ≠ 0 ∨ v.1 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply v.2
  funext i
  obtain ⟨h1, h2⟩ := h
  simp only [pcH, h2, mul_zero, sub_zero] at h1
  fin_cases i
  · simpa using h1
  · simpa using h2

lemma near_uniqueH {j j' : ℤ} {v : Fin 2 → ℤ} (h : |pcH j v| < |v 1|) (h' : |pcH j' v| < |v 1|) :
    j = j' := by
  by_contra hne
  have hd : pcH j v - pcH j' v = 2 * (j' - j) * v 1 := by simp only [pcH]; ring
  have h1 : |pcH j v - pcH j' v| < 2 * |v 1| := by
    calc |pcH j v - pcH j' v| ≤ |pcH j v| + |pcH j' v| := abs_sub _ _
      _ < 2 * |v 1| := by linarith
  rw [hd, abs_mul, abs_mul] at h1
  have h2 : (1 : ℤ) ≤ |j' - j| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hne))
  have h3 : 0 ≤ |v 1| := abs_nonneg _
  norm_num at h1
  nlinarith

variable {ι : Type} [Nontrivial ι] (f : ι → ℤ) (hf : Function.Injective f)

/-- The generator matrices in `SL(2, ℤ)`. -/
def genH (q : ι) : SpecialLinearGroup (Fin 2) ℤ := ⟨gmatH (f q), det_gmatH _⟩

def ppXH (q : ι) : Set NZ :=
  {v | v.1 1 ≠ 0 ∧ 0 ≤ pcH (f q) v.1 * v.1 1 ∧ |pcH (f q) v.1| < |v.1 1|}

def ppYH (q : ι) : Set NZ :=
  {v | pcH (f q) v.1 * v.1 1 < 0 ∧ |pcH (f q) v.1| < |v.1 1|}

include hf in
theorem genH_injective : Function.Injective (FreeGroup.lift (genH f)) := by
  apply FreeGroup.injective_lift_of_ping_pong (genH f) (ppXH f) (ppYH f)
  · intro q
    refine ⟨⟨![(2 * f q : ℤ), 1], by intro h; have := congrFun h 1; simp at this⟩, ?_⟩
    simp [ppXH, pcH]
  · intro q q' hne
    refine Set.disjoint_left.2 fun v hv hv' => hne (hf ?_)
    exact near_uniqueH hv.2.2 hv'.2.2
  · intro q q' hne
    refine Set.disjoint_left.2 fun v hv hv' => hne (hf ?_)
    exact near_uniqueH hv.2 hv'.2
  · intro q q'
    refine Set.disjoint_left.2 fun v hv hv' => ?_
    have he : q = q' := hf (near_uniqueH hv.2.2 hv'.2)
    subst he
    have := hv.2.1; have := hv'.1; omega
  · intro q
    rw [Set.smul_set_subset_iff]
    intro v hv
    have hv' : ¬ (pcH (f q) v.1 * v.1 1 < 0 ∧ |pcH (f q) v.1| < |v.1 1|) := hv
    obtain ⟨h1, h2, h3⟩ := arith_X _ _ (nz_pcH v) hv'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [NZ.smul_val, genH, pcH_gmatH, snd_gmatH] <;> assumption
  · intro q
    rw [Set.smul_set_subset_iff]
    intro v hv
    have hv' : ¬ (v.1 1 ≠ 0 ∧ 0 ≤ pcH (f q) v.1 * v.1 1 ∧ |pcH (f q) v.1| < |v.1 1|) := hv
    obtain ⟨h1, h2⟩ := arith_Y _ _ (nz_pcH v) hv'
    have hinv : (((genH f q)⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
        adj2 (gmatH (f q)) := by
      rw [adj2_eq_adjugate, Matrix.SpecialLinearGroup.coe_inv]; rfl
    refine ⟨?_, ?_⟩ <;>
      simp only [Pi.inv_apply, NZ.smul_val, hinv, pcH_adj, snd_adjH] <;> assumption

/-! ### The Nielsen involution on `Gen k` -/

/-- `t i ↦ t i · s i`, `s i ↦ (s i)⁻¹`, `x`, `pad e` fixed. -/
def nielsen (k : ℕ) : FreeGroup (Gen k) →* FreeGroup (Gen k) :=
  FreeGroup.lift fun q => match q with
    | .t i => FreeGroup.of (.t i) * FreeGroup.of (.s i)
    | .s i => (FreeGroup.of (.s i))⁻¹
    | q => FreeGroup.of q

theorem nielsen_nielsen (k : ℕ) : (nielsen k).comp (nielsen k) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun q => ?_
  cases q <;> simp [nielsen]

theorem nielsen_injective (k : ℕ) : Function.Injective (nielsen k) := by
  intro a b h
  have := congrArg (nielsen k) h
  simpa [← MonoidHom.comp_apply, nielsen_nielsen] using this

/-- An index map `Gen k → ℤ`: `t i ↦ i` (so `a_i ↦ gmatH i`), `x ↦ -1`, `pad e ↦ -2 - e`,
`s i ↦ -4 - i` (the indices of `x`, `pad e` do not depend on `k`). -/
def idxN {k : ℕ} : Gen k → ℤ
  | .t i => i
  | .x => -1
  | .pad e => -2 - e
  | .s i => -4 - i

theorem idxN_injective (k : ℕ) : Function.Injective (idxN (k := k)) := by
  intro q q' h
  cases q <;> cases q' <;> simp only [idxN] at h <;> first
    | rfl
    | omega
    | (congr 1; ext; omega)

/-- The new representation `φN = lift genH ∘ nielsen`. -/
def phiN (k : ℕ) : FreeGroup (Gen k) →* SpecialLinearGroup (Fin 2) ℤ :=
  (FreeGroup.lift (genH (idxN (k := k)))).comp (nielsen k)

theorem phiN_injective (k : ℕ) : Function.Injective (phiN k) :=
  (genH_injective _ (idxN_injective k)).comp (nielsen_injective k)

/-- `φN (t i · s i) = gmatH i`: the substituted generator `a_i` is a single parabolic. -/
theorem phiN_ts (k : ℕ) (i : Fin k) :
    ((phiN k (FreeGroup.of (.t i) * FreeGroup.of (.s i)) : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = gmatH i := by
  simp [phiN, nielsen, genH, idxN]

/-! ### `Γ(4)` and the spanning condition -/

omit [Nontrivial ι] in
lemma genH_mem_gamma4 (q : ι) : genH f q ∈ CongruenceSubgroup.Gamma 4 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [genH, gmatH, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  have h8 : (8 : ZMod 4) = 0 := by decide
  have h16 : (16 : ZMod 4) = 0 := by decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast
  simp [h8, h16, h4]

theorem phiN_mem_gamma4 (k : ℕ) (w : FreeGroup (Gen k)) : phiN k w ∈ CongruenceSubgroup.Gamma 4 := by
  have : (FreeGroup.lift (genH (idxN (k := k)))).range ≤ CongruenceSubgroup.Gamma 4 :=
    FreeGroup.range_lift_le (by rintro _ ⟨q, rfl⟩; exact genH_mem_gamma4 _ q)
  exact this ⟨_, rfl⟩

/-- (F4) for the fixed normals `1, gmatH (-1), gmatH (-2), gmatH (-3)`. -/
theorem spanH (z : V4 → ℤ) (e0 : bil z (fun q => (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) = 0)
    (e1 : bil z (fun q => gmatH (-1) q.1 q.2) = 0) (e2 : bil z (fun q => gmatH (-2) q.1 q.2) = 0)
    (e3 : bil z (fun q => gmatH (-3) q.1 q.2) = 0) : z = 0 := by
  simp [bil, gmatH] at e0 e1 e2 e3
  funext q
  rcases q with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp <;> omega

end Tang

/-
Axiom check (`lean/scratch-BF/AxiomsL1.lean`, 2026-11-30): `genH_injective`, `phiN_injective`, `phiN_ts`,
`phiN_mem_gamma4`, `spanH` depend on [propext, Classical.choice, Quot.sound]; `nielsen_injective` on
[propext, Quot.sound].
-/
