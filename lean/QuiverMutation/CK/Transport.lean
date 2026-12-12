import QuiverMutation.CKWild.TheoremA
import QuiverMutation.CK.Full

/-!
# Transport data: composition, relabelling, connectedness

`IsTransport Q U L` (`AnyClass.lean`): `Lᵀ U_Q L = U`, the columns `L e_a` are real roots of `Q`,
and their reflections generate `W(Q)`.

* `IsTransport.comp'`: transport data compose (`L₁ L₂`).
* `isTransport_permMat`: a relabelling between two upper labellings is transport data.
* `isConnected_of_transport_gen`: transport data from a connected `Q` to the companion of an upper
  labelled `X` force `X` to be connected, **for every type** (the wild case is
  `CKWild.isConnected_of_transport`). Proof: pull the simple reflections of `Q` back to `X`'s
  frame; `s_{f_k}` (`f_k = L⁻¹ e_k`) lies in `W(X)`, which preserves the coordinate blocks of a
  disconnected `X`, and `(f_k, f_k) = 2` forces `f_k` into one block; then `Q` splits.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {n : ℕ}

/-! ### Composition and relabelling -/

/-- `s_{L x} = L s_x L⁻¹` along an isometry `L`. -/
lemma reflMat_transport_conj {S0 S1 L N : Mat n} (hiso : Lᵀ * S0 * L = S1) (hLN : L * N = 1)
    (x : Vec n) : reflMat S0 (L *ᵥ x) = L * reflMat S1 x * N := by
  rw [CKWild.mul_reflMat_transport hiso, Matrix.mul_assoc, hLN, Matrix.mul_one]

/-- **Transport data compose.** -/
theorem IsTransport.comp' {Q0 Q1 Q2 L1 L2 : Mat n} (h0s : IsSkew Q0) (h0u : UpperLabelled Q0)
    (h1s : IsSkew Q1) (h1u : UpperLabelled Q1) (h1 : IsTransport Q0 (companion Q1) L1)
    (h2 : IsTransport Q1 (companion Q2) L2) : IsTransport Q0 (companion Q2) (L1 * L2) := by
  obtain ⟨g1, r1, gen1⟩ := h1
  obtain ⟨g2, r2, gen2⟩ := h2
  have hS0 := isCartanLike_cartan h0s
  have hiso : L1ᵀ * cartan Q0 * L1 = cartan Q1 := CKFin.gram_cartan_of_transport h0s h0u h1s h1u g1
  have hdet : IsUnit L1.det := det_isUnit_of_gram (companion_isUnitri Q0) (companion_isUnitri Q1) g1
  set N := L1⁻¹
  have hL1N : L1 * N = 1 := mul_nonsing_inv L1 hdet
  have hNL1 : N * L1 = 1 := nonsing_inv_mul L1 hdet
  have hcol : ∀ a, (L1 * L2) *ᵥ simple a = L1 *ᵥ (L2 *ᵥ simple a) := fun a =>
    (mulVec_mulVec _ _ _).symm
  have hr := reflMat_transport_conj hiso hL1N
  refine ⟨?_, fun a => ?_, fun k => ?_⟩
  · calc (L1 * L2)ᵀ * companion Q0 * (L1 * L2) = L2ᵀ * (L1ᵀ * companion Q0 * L1) * L2 := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [g1, g2]
  · rw [hcol]; exact CKWild.isRealRoot_of_transport hS0 hiso r1 (r2 a)
  · have hconj : ∀ M, IsWgen (cartan Q1) (fun a => L2 *ᵥ simple a) M →
        IsWgen (cartan Q0) (fun a => (L1 * L2) *ᵥ simple a) (L1 * M * N) := by
      intro M hM
      induction hM with
      | one => rw [Matrix.mul_one, hL1N]; exact .one
      | @mul i M _ ih =>
        have e : L1 * (reflMat (cartan Q1) (L2 *ᵥ simple i) * M) * N =
            reflMat (cartan Q0) ((L1 * L2) *ᵥ simple i) * (L1 * M * N) := by
          rw [hcol, hr]
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc N L1, hNL1, Matrix.one_mul]
        rw [e]; exact .mul _ ih
    refine IsWgen.of_gens (fun b => ?_) (gen1 k)
    have := hconj _ (gen2 b)
    rwa [← hr] at this

/-- A relabelling between two upper labellings is transport data. -/
theorem isTransport_permMat {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (σ : Equiv.Perm (Fin n)) (hup' : UpperLabelled (relabel σ B)) :
    IsTransport B (companion (relabel σ B)) (permMat σ) := by
  have hcol : ∀ a, permMat σ *ᵥ simple a = simple (σ a) := fun a => by
    rw [permMat, colMat_mulVec_simple]
  refine ⟨permMat_gram hskew hup σ hup', fun a => ?_, fun k => ?_⟩
  · rw [hcol]; exact .simple _
  · have hfun : (fun a => permMat σ *ᵥ simple a) = fun a => simple (σ a) := funext hcol
    rw [hfun]
    have := IsWgen.gen (S := cartan B) (gs := fun a => simple (σ a)) (σ.symm k)
    simpa using this

/-! ### Connectedness -/

section Blocks

variable {S : Mat n} {P : Fin n → Prop} [DecidablePred P]

/-- Supported on the vertices satisfying `P`. -/
def SuppOn (P : Fin n → Prop) (y : Vec n) : Prop := ∀ w, ¬ P w → y w = 0

lemma bil_eq_zero_of_block (hb : ∀ v w, P v → ¬ P w → S v w = 0) {y z : Vec n}
    (hy : SuppOn P y) (hz : SuppOn (fun w => ¬ P w) z) : bil S y z = 0 := by
  simp only [bil, dotProduct, mulVec]
  refine Finset.sum_eq_zero fun v _ => ?_
  by_cases hv : P v
  · rw [Finset.sum_eq_zero fun w _ => ?_, mul_zero]
    by_cases hw : P w
    · rw [hz w (not_not.2 hw), mul_zero]
    · rw [hb v w hv hw, zero_mul]
  · rw [hy v hv, zero_mul]

/-- Elements of `W(S)` preserve the vectors supported on a block of `S`. -/
lemma IsW.suppOn (hb : ∀ v w, ¬ P v → P w → S v w = 0) {g : Mat n} (hg : IsW S g) {y : Vec n}
    (hy : SuppOn P y) : SuppOn P (g *ᵥ y) := by
  induction hg with
  | one => simpa using hy
  | @mul a g _ ih =>
    rw [← mulVec_mulVec, reflMat_mulVec]
    by_cases ha : P a
    · intro w hw
      have hwa : w ≠ a := fun h => hw (h ▸ ha)
      simp [ih w hw, simple, hwa]
    · have h0 : bil S (simple a) (g *ᵥ y) = 0 := by
        have hb' : ∀ v w, (fun x => ¬ P x) v → ¬ (fun x => ¬ P x) w → S v w = 0 :=
          fun v w hv hw => hb v w hv (not_not.1 hw)
        refine bil_eq_zero_of_block hb' (fun w hw => ?_) (fun w hw => ih w (fun h => hw (not_not.2 h)))
        have hwa : w ≠ a := fun h => hw (h ▸ ha)
        simp [simple, hwa]
      rw [h0, zero_smul, sub_zero]; exact ih

end Blocks

lemma cartan_block_zero {X : Mat n} (hX : IsSkew X) {P : Fin n → Prop}
    (h0 : ∀ v w, P v → ¬ P w → X v w = 0) :
    (∀ v w, P v → ¬ P w → cartan X v w = 0) ∧ (∀ v w, ¬ P v → P w → cartan X v w = 0) := by
  constructor
  · intro v w hv hw
    have hvw : v ≠ w := fun h => hw (h ▸ hv)
    simp [cartan, hvw, h0 v w hv hw]
  · intro v w hv hw
    have hvw : v ≠ w := fun h => hv (h ▸ hw)
    have h1 := h0 w v hw hv
    have h2 := hX v w
    have h3 : X v w = 0 := by omega
    simp [cartan, hvw, h3]

/-- `f_k = L⁻¹ e_k` lies in one coordinate block of `X`. -/
lemma transport_block_dichotomy {Q X L M : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hskX : IsSkew X) (hupX : UpperLabelled X) (hL : IsTransport Q (companion X) L)
    (hLM : L * M = 1) (hML : M * L = 1) {P : Fin n → Prop} [DecidablePred P]
    (h0 : ∀ v w, P v → ¬ P w → X v w = 0) (k : Fin n) :
    (∀ w, ¬ P w → M w k = 0) ∨ (∀ w, P w → M w k = 0) := by
  obtain ⟨hgram, -, hgen⟩ := hL
  have hiso := CKFin.gram_cartan_of_transport hskew hup hskX hupX hgram
  have hSX := isCartanLike_cartan hskX
  obtain ⟨hb1, hb2⟩ := cartan_block_zero hskX h0
  set f : Vec n := M *ᵥ simple k with hfdef
  have hfw : ∀ w, f w = M w k := fun w => by simp [hfdef, simple]
  have hLf : L *ᵥ f = simple k := by rw [hfdef, mulVec_mulVec, hLM, one_mulVec]
  -- `s_f ∈ W(X)`
  have hr := reflMat_transport_conj hiso hLM
  have hpull : ∀ g, IsWgen (cartan Q) (fun a => L *ᵥ simple a) g → IsW (cartan X) (M * g * L) := by
    intro g hg
    induction hg with
    | one => rw [Matrix.mul_one, hML]; exact .one
    | @mul a g _ ih =>
      have e : M * (reflMat (cartan Q) (L *ᵥ simple a) * g) * L =
          reflMat (cartan X) (simple a) * (M * g * L) := by
        rw [hr]
        simp only [← Matrix.mul_assoc]
        rw [hML, Matrix.one_mul]
      rw [e]; exact .mul a ih
  have hsf : IsW (cartan X) (reflMat (cartan X) f) := by
    have h := hpull _ (hgen k)
    have e : M * reflMat (cartan Q) (simple k) * L = reflMat (cartan X) f := by
      rw [← hLf, hr]
      simp only [← Matrix.mul_assoc]
      rw [hML, Matrix.one_mul, Matrix.mul_assoc, hML, Matrix.mul_one]
    rwa [e] at h
  have hff : bil (cartan X) f f = 2 := by
    rw [← hiso, ← bil_mulVec_mulVec, hLf]
    exact bil_simple_simple (isCartanLike_cartan hskew) k
  -- split `f = f₁ + f₂`
  set f1 : Vec n := fun w => if P w then f w else 0
  set f2 : Vec n := fun w => if P w then 0 else f w
  have hf12 : f = f1 + f2 := by ext w; by_cases h : P w <;> simp [f1, f2, h]
  have hs1 : SuppOn P f1 := fun w hw => by simp [f1, hw]
  have hs2 : SuppOn (fun w => ¬ P w) f2 := fun w hw => by simp [f2, not_not.1 hw]
  have hb2' : ∀ v w, ¬ P v → ¬ ¬ P w → cartan X v w = 0 := fun v w hv hw => hb2 v w hv (not_not.1 hw)
  have hb1' : ∀ v w, ¬ ¬ P v → ¬ P w → cartan X v w = 0 := fun v w hv hw => hb1 v w (not_not.1 hv) hw
  have h12 : bil (cartan X) f1 f2 = 0 := bil_eq_zero_of_block hb1 hs1 hs2
  have h21 : bil (cartan X) f2 f1 = 0 := by rw [bil_comm hSX]; exact h12
  have hbil_add_l : ∀ x y z : Vec n, bil (cartan X) (x + y) z = bil (cartan X) x z + bil (cartan X) y z :=
    fun x y z => by simp [bil, add_dotProduct]
  have hbil_add_r : ∀ x y z : Vec n, bil (cartan X) x (y + z) = bil (cartan X) x y + bil (cartan X) x z :=
    fun x y z => by simp [bil, mulVec_add, dotProduct_add]
  have hf1 : bil (cartan X) f f1 = bil (cartan X) f1 f1 := by rw [hf12, hbil_add_l, h21, add_zero]
  have hf2 : bil (cartan X) f f2 = bil (cartan X) f2 f2 := by rw [hf12, hbil_add_l, h12, zero_add]
  have hsum : bil (cartan X) f1 f1 + bil (cartan X) f2 f2 = 2 := by
    rw [← hff, hf12, hbil_add_l, hbil_add_r, hbil_add_r, h12, h21]; ring
  -- `s_f` preserves both blocks
  have hW1 : SuppOn P (reflMat (cartan X) f *ᵥ f1) := IsW.suppOn hb2 hsf hs1
  have hW2 : SuppOn (fun w => ¬ P w) (reflMat (cartan X) f *ᵥ f2) := IsW.suppOn hb1' hsf hs2
  rw [reflMat_mulVec, hf1] at hW1
  rw [reflMat_mulVec, hf2] at hW2
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨w1, hw1, hfw1⟩, ⟨w2, hw2, hfw2⟩⟩ := hcon
  have e1 := hW1 w1 hw1
  have e2 := hW2 w2 (not_not.2 hw2)
  have hf1w : f1 w1 = 0 := hs1 w1 hw1
  have hf2w : f2 w2 = 0 := hs2 w2 (not_not.2 hw2)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hf1w, hf2w, hfw] at e1 e2
  have z1 : bil (cartan X) f1 f1 = 0 := by
    rcases mul_eq_zero.1 (by linarith : bil (cartan X) f1 f1 * M w1 k = 0) with h | h
    · exact h
    · exact absurd h hfw1
  have z2 : bil (cartan X) f2 f2 = 0 := by
    rcases mul_eq_zero.1 (by linarith : bil (cartan X) f2 f2 * M w2 k = 0) with h | h
    · exact h
    · exact absurd h hfw2
  rw [z1, z2] at hsum; norm_num at hsum

/-- **Transport data force connectedness**, for every type of `Q`. -/
theorem isConnected_of_transport_gen {Q X L : Mat n} (hskew : IsSkew Q) (hup : UpperLabelled Q)
    (hconn : IsConnected Q) (hskX : IsSkew X) (hupX : UpperLabelled X)
    (hL : IsTransport Q (companion X) L) : IsConnected X := by
  classical
  have hgram := hL.1
  have hiso := CKFin.gram_cartan_of_transport hskew hup hskX hupX hgram
  have hdet := det_isUnit_of_gram (companion_isUnitri _) (companion_isUnitri _) hgram
  set M := L⁻¹
  have hLM : L * M = 1 := mul_nonsing_inv L hdet
  have hML : M * L = 1 := nonsing_inv_mul L hdet
  by_contra hX
  unfold IsConnected at hX
  push Not at hX
  obtain ⟨i, j, hij⟩ := hX
  set P : Fin n → Prop := fun v => Relation.ReflTransGen (Adj X) i v
  have hPi : P i := Relation.ReflTransGen.refl
  have hPj : ¬ P j := hij
  have h0 : ∀ v w, P v → ¬ P w → X v w = 0 := by
    intro v w hv hw
    by_contra h
    exact hw (hv.tail h)
  obtain ⟨hb1, -⟩ := cartan_block_zero hskX h0
  have hdich := transport_block_dichotomy hskew hup hskX hupX hL hLM hML h0
  set I1 : Fin n → Prop := fun k => ∀ w, ¬ P w → M w k = 0
  -- vertices of `Q` with different status are not joined
  have hsep : ∀ a b, I1 a → ¬ I1 b → Q a b = 0 := by
    intro a b ha hb
    have hb' : ∀ w, P w → M w b = 0 := (hdich b).resolve_left hb
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    have hfa : M *ᵥ simple a = fun w => M w a := by
      ext w; simp [mulVec, dotProduct, simple, Pi.single_apply]
    have hfb : M *ᵥ simple b = fun w => M w b := by
      ext w; simp [mulVec, dotProduct, simple, Pi.single_apply]
    have hc : cartan Q a b = 0 := by
      have e : cartan Q a b = bil (cartan X) (M *ᵥ simple a) (M *ᵥ simple b) := by
        rw [← hiso, ← bil_mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hLM, one_mulVec, one_mulVec]
        simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
      rw [e, hfa, hfb]
      exact bil_eq_zero_of_block hb1 (fun w hw => ha w hw) (fun w hw => hb' w (not_not.1 hw))
    simpa [cartan, hab] using hc
  have hall : ∀ a b, (I1 a ↔ I1 b) := by
    intro a b
    have hpath := hconn a b
    induction hpath with
    | refl => exact Iff.rfl
    | @tail c d _ hcd ih =>
      refine ih.trans ⟨fun hc => ?_, fun hd => ?_⟩
      · by_contra hd; exact hcd (hsep c d hc hd)
      · by_contra hc
        apply hcd
        have := hsep d c hd hc
        rw [hskew, this, neg_zero]
  have hentry : ∀ w, (M * L) w w = 1 := fun w => by rw [hML]; simp
  by_cases hI : I1 j
  · -- every `f_k` vanishes at `j`
    have := hentry j
    rw [mul_apply, Finset.sum_eq_zero fun k _ => by
      rw [show M j k = 0 from ((hall j k).1 hI) j hPj, zero_mul]] at this
    exact zero_ne_one this
  · have := hentry i
    rw [mul_apply, Finset.sum_eq_zero fun k _ => by
      have hk : ¬ I1 k := fun h => hI ((hall j k).2 h)
      rw [show M i k = 0 from ((hdich k).resolve_left hk) i hPi, zero_mul]] at this
    exact zero_ne_one this

end CK

end QuiverMutation
