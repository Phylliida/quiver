import QuiverMutation.CKWild.Core
import QuiverMutation.AxisFactsProof

/-!
# Transport data: change of frame inside `W(X)`, and connectedness

Let `L` be transport data from `B` for the companion of an upper labelled `X`
(`IsTransport B (companion X) L`: `Lᵀ U_B L = U_X`, the `L e_a` are real roots of `B` and their
reflections generate `W(B)`).

* `isTransport_frame`: for `w ∈ W(X)` and an order `σ`, the vectors `L w e_{σ a}` are again transport
  data, for their Gram matrix `Wᵀ U_X W` (`W = (w e_{σ a})_a`). The point is that `L w L⁻¹ ∈ W(B)`
  (`transport_isW`), and conjugation by an element of the generated group permutes generating
  sets of reflections.
* `isConnected_of_transport`: if `B` is connected and wild, `X` is connected. Otherwise the
  eigenvector `L⁻¹ y⁻` of the block diagonal Coxeter matrix of `X` lies in one block (its projection
  to a block is again an eigenvector, and the eigenspace is a line), so `ℓ⁺ = χ(y⁻, ·)` vanishes on
  `L e_z` for `z` in the other block, against `p ≠ 0` on real roots (`axisFacts`, Corollary 2.3 of
  `docs/combinatorial-M/PROOF.md`).
-/

namespace QuiverMutation

namespace CKWild

open Matrix

variable {n : ℕ}

/-! ### Reflections along an isometry -/

lemma mul_reflMat_transport {S0 S1 L : Mat n} (hiso : Lᵀ * S0 * L = S1) (x : Vec n) :
    L * reflMat S1 x = reflMat S0 (L *ᵥ x) * L := by
  rw [ext_iff_mulVec]; intro z
  rw [← mulVec_mulVec, ← mulVec_mulVec, reflMat_mulVec, reflMat_mulVec, mulVec_sub, mulVec_smul,
    bil_mulVec_mulVec, hiso]

lemma isRealRoot_of_transport {S0 S1 L : Mat n} (hS0 : IsCartanLike S0) (hiso : Lᵀ * S0 * L = S1)
    (hcol : ∀ a, IsRealRoot S0 (L *ᵥ simple a)) {β : Vec n} (hβ : IsRealRoot S1 β) :
    IsRealRoot S0 (L *ᵥ β) := by
  induction hβ with
  | simple a => exact hcol a
  | reflect i _ ih =>
    rw [mulVec_mulVec, mul_reflMat_transport hiso, ← mulVec_mulVec]
    exact ((hcol i).reflMat_isW hS0).isRealRoot ih

lemma isW_of_isWgen {S : Mat n} {gs : Fin n → Vec n} (hS : IsCartanLike S)
    (hgs : ∀ a, IsRealRoot S (gs a)) {M : Mat n} (h : IsWgen S gs M) : IsW S M := by
  induction h with
  | one => exact .one
  | mul i _ ih => exact ((hgs i).reflMat_isW hS).comp ih

lemma isWgen_exists_inv {S : Mat n} {gs : Fin n → Vec n} (hS : IsCartanLike S)
    (hgs : ∀ a, IsRealRoot S (gs a)) {M : Mat n} (h : IsWgen S gs M) :
    ∃ N, IsWgen S gs N ∧ N * M = 1 ∧ M * N = 1 := by
  induction h with
  | one => exact ⟨1, .one, by simp, by simp⟩
  | @mul i M _ ih =>
    obtain ⟨N, hN, h1, h2⟩ := ih
    have hss := reflMat_mul_self ((hgs i).bil_self hS)
    refine ⟨N * reflMat S (gs i), hN.comp (IsWgen.gen i), ?_, ?_⟩
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (reflMat S (gs i)), hss, Matrix.one_mul, h1]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc M, h2, Matrix.one_mul, hss]

/-- `L W(X) = ⟨s_{L e}⟩ L`: every `M ∈ W(X)` satisfies `L M = g L` with `g` a product of the
reflections `s_{L e_a}`. -/
lemma transport_isW {S0 S1 L : Mat n} (hiso : Lᵀ * S0 * L = S1) {M : Mat n} (hM : IsW S1 M) :
    ∃ g, IsWgen S0 (fun a => L *ᵥ simple a) g ∧ L * M = g * L := by
  induction hM with
  | one => exact ⟨1, .one, by simp⟩
  | @mul i M _ ih =>
    obtain ⟨g, hg, hLM⟩ := ih
    refine ⟨reflMat S0 (L *ᵥ simple i) * g, .mul i hg, ?_⟩
    calc L * (reflMat S1 (simple i) * M) = (L * reflMat S1 (simple i)) * M := by
          rw [Matrix.mul_assoc]
      _ = reflMat S0 (L *ᵥ simple i) * (L * M) := by
          rw [mul_reflMat_transport hiso, Matrix.mul_assoc]
      _ = reflMat S0 (L *ᵥ simple i) * g * L := by rw [hLM, Matrix.mul_assoc]

/-- **Change of frame inside `W(X)`.** -/
theorem isTransport_frame {Q X L w : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hskX : IsSkew X) (hupX : UpperLabelled X) (hL : IsTransport Q (companion X) L)
    (hw : IsW (cartan X) w) (σ : Equiv.Perm (Fin n)) :
    IsTransport Q ((colMat fun a => w *ᵥ simple (σ a))ᵀ * companion X *
      colMat fun a => w *ᵥ simple (σ a)) (L * colMat fun a => w *ᵥ simple (σ a)) := by
  obtain ⟨hgram, hroots, hgen⟩ := hL
  set W := colMat fun a => w *ᵥ simple (σ a) with hWdef
  have hS0 := isCartanLike_cartan hskew
  have hiso : Lᵀ * cartan Q * L = cartan X := by
    rw [cartan_eq_companion_add hskew hup, cartan_eq_companion_add hskX hupX, ← hgram]
    simp [Matrix.mul_add, Matrix.add_mul, transpose_mul, Matrix.mul_assoc]
  have hWe : ∀ a, W *ᵥ simple a = w *ᵥ simple (σ a) := fun a => colMat_mulVec_simple _ a
  obtain ⟨g, hg, hLw⟩ := transport_isW hiso hw
  have hgW : IsW (cartan Q) g := isW_of_isWgen hS0 hroots hg
  obtain ⟨N, hN, hNg, hgN⟩ := isWgen_exists_inv hS0 hroots hg
  have hL2 : ∀ a, (L * W) *ᵥ simple a = g *ᵥ (L *ᵥ simple (σ a)) := by
    intro a
    rw [← mulVec_mulVec, hWe, mulVec_mulVec, hLw, ← mulVec_mulVec]
  refine ⟨?_, fun a => ?_, fun k => ?_⟩
  · calc (L * W)ᵀ * companion Q * (L * W) = Wᵀ * (Lᵀ * companion Q * L) * W := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = Wᵀ * companion X * W := by rw [hgram]
  · rw [hL2]; exact hgW.isRealRoot (hroots _)
  · -- conjugation by `g` maps `⟨s_{L e}⟩` into `⟨s_{L W e}⟩`
    have hconj : ∀ M, IsWgen (cartan Q) (fun a => L *ᵥ simple a) M →
        IsWgen (cartan Q) (fun a => (L * W) *ᵥ simple a) (g * M * N) := by
      intro M hM
      induction hM with
      | one => rw [Matrix.mul_one, hgN]; exact .one
      | @mul i M _ ih =>
        have e : g * (reflMat (cartan Q) (L *ᵥ simple i) * M) * N =
            reflMat (cartan Q) ((L * W) *ᵥ simple (σ.symm i)) * (g * M * N) := by
          rw [hL2, Equiv.apply_symm_apply, reflMat_mulVec_conj hS0 hgW hNg hgN]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc N g, hNg, Matrix.one_mul]
        rw [e]; exact .mul _ ih
    have hk := hconj _ ((hN.comp (hgen k)).comp hg)
    have e : g * (N * reflMat (cartan Q) (simple k) * g) * N = reflMat (cartan Q) (simple k) := by
      simp only [← Matrix.mul_assoc]
      rw [hgN, Matrix.one_mul, Matrix.mul_assoc, hgN, Matrix.mul_one]
    rwa [e] at hk

/-! ### Connectedness -/

/-- The block projection of a real vector to the vertices satisfying `P`. -/
noncomputable def bproj (P : Fin n → Prop) (Y : Fin n → ℝ) : Fin n → ℝ := by
  classical exact fun v => if P v then Y v else 0

lemma bproj_apply_pos {P : Fin n → Prop} {Y : Fin n → ℝ} {v : Fin n} (h : P v) :
    bproj P Y v = Y v := by
  classical
  simp only [bproj, if_pos h]

lemma bproj_apply_neg {P : Fin n → Prop} {Y : Fin n → ℝ} {v : Fin n} (h : ¬ P v) :
    bproj P Y v = 0 := by
  classical
  simp only [bproj, if_neg h]

/-- No pairing across a block decomposition of a block diagonal matrix. -/
lemma chiR_block_zero {U : Mat n} {P : Fin n → Prop}
    (hblock : ∀ v w, P v → ¬ P w → U v w = 0 ∧ U w v = 0) {a b : Fin n → ℝ}
    (ha : ∀ v, ¬ P v → a v = 0) (hb : ∀ w, P w → b w = 0) : chiR U a b = 0 ∧ chiR U b a = 0 := by
  constructor
  · simp only [chiR, dotProduct, mulVec]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : P v
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hw : P w
      · rw [hb w hw, mul_zero, mul_zero]
      · simp [toReal, (hblock v w hv hw).1]
    · rw [ha v hv, zero_mul]
  · simp only [chiR, dotProduct, mulVec]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases hw : P w
    · rw [hb w hw, zero_mul]
    · rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : P v
      · simp [toReal, (hblock v w hv hw).2]
      · rw [ha v hv, mul_zero, mul_zero]

lemma chiR_add_left' (U : Mat n) (a b c : Fin n → ℝ) : chiR U (a + b) c = chiR U a c + chiR U b c := by
  simp [chiR, add_dotProduct]

lemma chiR_add_right' (U : Mat n) (a b c : Fin n → ℝ) :
    chiR U a (b + c) = chiR U a b + chiR U a c := by
  simp [chiR, mulVec_add, dotProduct_add]

lemma bproj_add_compl (P : Fin n → Prop) (Y : Fin n → ℝ) :
    bproj P Y + bproj (fun v => ¬ P v) Y = Y := by
  classical
  funext v
  by_cases h : P v
  · rw [Pi.add_apply, bproj_apply_pos h, bproj_apply_neg (P := fun v => ¬ P v) (by simpa using h),
      add_zero]
  · rw [Pi.add_apply, bproj_apply_neg h, bproj_apply_pos (P := fun v => ¬ P v) h, zero_add]

/-- **Transport data force connectedness.** -/
theorem isConnected_of_transport {B X L : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (hskX : IsSkew X)
    (hL : IsTransport B (companion X) L) : IsConnected X := by
  classical
  obtain ⟨hgram, hroots, -⟩ := hL
  obtain ⟨sd⟩ := spectralData_nonempty hskew hup hconn hwild
  have hF := axisFacts hskew hup hconn hwild sd
  by_contra hX
  unfold IsConnected at hX
  push Not at hX
  obtain ⟨i, j, hij⟩ := hX
  set P : Fin n → Prop := fun v => Relation.ReflTransGen (Adj X) i v with hPdef
  have hPi : P i := Relation.ReflTransGen.refl
  have hPj : ¬ P j := hij
  set U' := companion X with hU'def
  set U0 := companion B with hU0def
  -- `U'` is block diagonal for `P`
  have hX0 : ∀ v w, P v → ¬ P w → X v w = 0 := by
    intro v w hv hw
    by_contra h0
    exact hw (hv.tail h0)
  have hblock : ∀ v w, P v → ¬ P w → U' v w = 0 ∧ U' w v = 0 := by
    intro v w hv hw
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    have h1 := hX0 v w hv hw
    have h2 : X w v = 0 := by rw [hskX v w, h1, neg_zero]
    constructor
    · simp only [U', companion, if_neg hvw, h1, neg_zero, ite_self]
    · simp only [U', companion, if_neg (Ne.symm hvw), h2, neg_zero, ite_self]
  -- the real inverse of `L`
  have hdetL := det_isUnit_of_gram (companion_isUnitri B) (companion_isUnitri X) hgram
  have hdetLR : IsUnit (toReal L).det := by
    rw [toReal, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hdetL.map _
  set Li := (toReal L)⁻¹ with hLidef
  have hLLi : toReal L * Li = 1 := mul_nonsing_inv _ hdetLR
  have hLiL : Li * toReal L = 1 := nonsing_inv_mul _ hdetLR
  have hiso : ∀ a b, chiR U' a b = chiR U0 (toReal L *ᵥ a) (toReal L *ᵥ b) := by
    intro a b
    simp only [chiR]
    rw [← hgram, toReal_mul, toReal_mul, toReal_transpose, ← mulVec_mulVec, ← mulVec_mulVec]
    conv_lhs => rw [dotProduct_mulVec, vecMul_transpose]
  have hρ0 : sd.ρ ≠ 0 := by linarith [sd.one_lt]
  -- `χ₀(x, y⁻) = -ρ χ₀(y⁻, x)`
  have hym : ∀ x, chiR U0 x sd.ym = -sd.ρ * chiR U0 sd.ym x := by
    intro x
    have h := chiR_mulVec_coxeter hskew hup sd.ym x
    rw [sd.ym_eig] at h
    simp only [chiR, mulVec_smul, dotProduct_smul, smul_eq_mul] at h ⊢
    rw [h]; field_simp; ring
  set Ym := Li *ᵥ sd.ym with hYmdef
  have hLYm : toReal L *ᵥ Ym = sd.ym := by rw [mulVec_mulVec, hLLi, one_mulVec]
  have hYm : ∀ z, chiR U' z Ym = -sd.ρ * chiR U' Ym z := by
    intro z; rw [hiso, hiso, hLYm]; exact hym _
  -- the projection of `Ym` to the block `P` is again an eigenvector
  set Q' : Fin n → Prop := fun v => ¬ P v
  have hblock' : ∀ v w, Q' v → ¬ Q' w → U' v w = 0 ∧ U' w v = 0 := by
    intro v w hv hw
    have hw' : P w := by simpa [Q'] using hw
    exact (hblock w v hw' hv).symm
  set YP := bproj P Ym
  set YQ := bproj Q' Ym
  have hYPQ : YP + YQ = Ym := bproj_add_compl P Ym
  have hsuppP : ∀ (a : Fin n → ℝ) v, ¬ P v → bproj P a v = 0 := fun a v h => bproj_apply_neg h
  have hsuppQ : ∀ (a : Fin n → ℝ) v, P v → bproj Q' a v = 0 :=
    fun a v h => bproj_apply_neg (P := Q') (by simpa [Q'] using h)
  have hYP : ∀ z, chiR U' z YP = -sd.ρ * chiR U' YP z := by
    intro z
    have hz : bproj P z + bproj Q' z = z := bproj_add_compl P z
    have h0 := chiR_block_zero hblock (hsuppP z) (hsuppQ Ym)
    have h1 := chiR_block_zero hblock (hsuppP Ym) (hsuppQ z)
    have e1 : chiR U' z YP = chiR U' (bproj P z) Ym := by
      conv_lhs => rw [← hz]
      conv_rhs => rw [← hYPQ]
      rw [chiR_add_left', chiR_add_right', h0.1, h1.2]
    have e2 : chiR U' YP z = chiR U' Ym (bproj P z) := by
      conv_lhs => rw [← hz]
      conv_rhs => rw [← hYPQ]
      rw [chiR_add_right', chiR_add_left', h1.1, h0.2]
    rw [e1, e2, hYm]
  -- hence `L YP = c y⁻`
  set yP := toReal L *ᵥ YP
  have hyP : ∀ x, chiR U0 x yP = -sd.ρ * chiR U0 yP x := by
    intro x
    have e : x = toReal L *ᵥ (Li *ᵥ x) := by rw [mulVec_mulVec, hLLi, one_mulVec]
    rw [e, ← hiso, ← hiso, hYP]
  have heig : ∀ y, (yP ᵥ* toReal U0) ⬝ᵥ (toReal (coxeter B) *ᵥ y) =
      sd.ρ * ((yP ᵥ* toReal U0) ⬝ᵥ y) := by
    intro y
    rw [← dotProduct_mulVec, ← dotProduct_mulVec]
    have h1 := chiR_mulVec_coxeter hskew hup y yP
    have h2 := hyP y
    simp only [chiR] at h1 h2
    linarith
  obtain ⟨c, hc⟩ := left_eig_eq_smul_ellP hskew hup sd heig
  have hyPc : yP = c • sd.ym := by
    have hall : ∀ y, chiR U0 (yP - c • sd.ym) y = 0 := by
      intro y
      have := congrArg (· ⬝ᵥ y) hc
      simp only [ellP, smul_dotProduct, smul_eq_mul] at this
      simp only [chiR, sub_dotProduct, smul_dotProduct, smul_eq_mul]
      rw [← dotProduct_mulVec, ← dotProduct_mulVec] at this
      linarith
    exact sub_eq_zero.1 (eq_zero_of_chiR_forall hall)
  have hYPc : YP = c • Ym := by
    have : toReal L *ᵥ YP = toReal L *ᵥ (c • Ym) := by rw [mulVec_smul, hLYm]; exact hyPc
    have := congrArg (Li *ᵥ ·) this
    simpa only [mulVec_mulVec, hLiL, one_mulVec] using this
  -- `Ym` is supported in one block
  have hYm0 : Ym ≠ 0 := by
    intro h
    have := sd.ym_pos i
    rw [← hLYm, h, mulVec_zero] at this
    simp at this
  have hYPneg : ∀ v, ¬ P v → YP v = 0 := fun v h => bproj_apply_neg h
  have hYPpos : ∀ v, P v → YP v = Ym v := fun v h => bproj_apply_pos h
  have hsplit : (∀ v, ¬ P v → Ym v = 0) ∨ (∀ v, P v → Ym v = 0) := by
    by_cases hc1 : c = 1
    · left; intro v hv
      have := congrFun hYPc v
      rw [hc1, one_smul, hYPneg v hv] at this
      exact this.symm
    by_cases hc0 : c = 0
    · right; intro v hv
      have := congrFun hYPc v
      rw [hc0, zero_smul, hYPpos v hv] at this
      exact this
    exfalso
    apply hYm0
    funext v
    have := congrFun hYPc v
    simp only [Pi.smul_apply, smul_eq_mul] at this
    by_cases hv : P v
    · rw [hYPpos v hv] at this
      have : (1 - c) * Ym v = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (by linarith : c = 1) hc1
      · simpa using h
    · rw [hYPneg v hv] at this
      rcases mul_eq_zero.1 this.symm with h | h
      · exact absurd h hc0
      · simpa using h
  -- `ℓ⁺` vanishes on `L e_z` for `z` in the other block: contradiction with `p ≠ 0`
  have hvanish : ∀ z : Fin n, (∀ v, (P v ↔ P z) → Ym v = 0) →
      ev (pF sd) (L *ᵥ simple z) = 0 := by
    intro z hz
    have hval : ev (pF sd) (L *ᵥ simple z) = -chiR U' Ym (vR (simple z)) := by
      rw [ev_eq_dotProduct, ← toReal_mulVec, hiso, hLYm]
      simp only [pF, neg_dotProduct, ellP_dot]
      rfl
    rw [hval, neg_eq_zero]
    by_cases hPz : P z
    · have h := chiR_block_zero (P := fun v => ¬ P v) hblock' (a := Ym) (b := vR (simple z))
        (fun v hv => hz v (by simp only [not_not] at hv; exact ⟨fun _ => hPz, fun _ => hv⟩))
        (fun w hw => by
          have hwz : w ≠ z := fun h => hw (h ▸ hPz)
          simp [vR, simple, hwz])
      exact h.1
    · have h := chiR_block_zero (P := P) hblock (a := Ym) (b := vR (simple z))
        (fun v hv => hz v ⟨fun h => absurd h hv, fun h => absurd h hPz⟩)
        (fun w hw => by
          have hwz : w ≠ z := fun h => hPz (h ▸ hw)
          simp [vR, simple, hwz])
      exact h.1
  rcases hsplit with hs | hs
  · -- `Ym` lives on `P`: use `j ∉ P`
    have := hvanish j (fun v hv => hs v (by rw [hv]; exact hPj))
    exact (hF.pq_ne (hroots j)).1 this
  · -- `Ym` lives off `P`: use `i ∈ P`
    have := hvanish i (fun v hv => hs v (hv.2 hPi))
    exact (hF.pq_ne (hroots i)).1 this

end CKWild

end QuiverMutation
