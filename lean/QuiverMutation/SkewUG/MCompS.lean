import QuiverMutation.SkewUG.MPlayS
import QuiverMutation.SkewUG.MSepS

/-!
# Words on a component and plays of `y`, symmetrizable (SKEWAFF2)

Template: `Affine/Comp.lean`. A component is a list `cs` of nodes of `S`, `c a = cs.get a`. Its matrix
`compRS a b = ⟨(Γ c_b)^∨, Γ c_a⟩` and the positions `posVS a = ⟨(Γ c_a)^∨, Γ y⟩` make a firing of `c a` in the
state (`fireAtS`) a firing of `a` of the functional with `fireG (compRS)ᵀ` (the convention of `fastS`), so a word
on the component is played by `runWS`, with positions `playG` and fired totals `regG`; `stateOfS T` is the state
after fired totals `T`.

* `posVS_runWS`, `runWS_eq_stateOfS`: the dictionary;
* **`reach_runWS`**: a positive play of the positions whose end state is not flagged is a legal play;
* `sgcm_compRS`, `psd_compRS`: on a frame, `compRS` is a symmetrizable GCM (symmetrizer `Π_{k ≠ a} (c_k, c_k)`),
  positive semidefinite when the span of the `c_a` is.
-/

namespace QuiverMutation

namespace SkewUG

open Matrix Accel UGFinite Affine

set_option linter.unusedSectionVars false

variable {n : ℕ} (G : Mat n) {φ : Fin n → ℝ}

/-- The matrix of a component: `compRS a b = ⟨(Γ c_b)^∨, Γ c_a⟩`. -/
def compRS (Γ : Fin n → Vec n) (cs : List (Fin n)) : Matrix (Fin cs.length) (Fin cs.length) ℤ :=
  fun a b => copG G (Γ (cs.get b)) (Γ (cs.get a))

/-- The positions on a component. -/
def posVS (Γ : Fin n → Vec n) (y : Fin n) (cs : List (Fin n)) : Fin cs.length → ℤ :=
  fun a => posS G Γ y (cs.get a)

/-- Playing a word of the component. -/
def runWS (y : Fin n) (cs : List (Fin n)) : (Fin n → Vec n) → List (Fin cs.length) → Fin n → Vec n
  | Γ, [] => Γ
  | Γ, a :: w => runWS y cs (fireAtS G Γ y (cs.get a)) w

/-- The state after fired totals `T`. -/
def stateOfS (Γ : Fin n → Vec n) (y : Fin n) (cs : List (Fin n)) (T : Fin cs.length → ℤ) : Fin n → Vec n :=
  Function.update Γ y (Γ y - ∑ a, T a • Γ (cs.get a))

/-- The total fired value. -/
def firedSumS {m : ℕ} (T : Fin m → ℤ) : ℕ := ∑ a, (T a).natAbs

variable {S : Finset (Fin n)} {y : Fin n} {cs : List (Fin n)}

lemma cs_ne_yS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (a : Fin cs.length) :
    cs.get a ≠ y := fun h => hF.yS (h ▸ hcs a)

lemma compRS_fire {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (σ : Fin n) :
    compRS G (fireAtS G Γ y σ) cs = compRS G Γ cs := by
  funext a b
  simp only [compRS, fireAtS_ne (cs_ne_yS G hF hcs a), fireAtS_ne (cs_ne_yS G hF hcs b)]

lemma posVS_fire {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (a : Fin cs.length) :
    posVS G (fireAtS G Γ y (cs.get a)) y cs = fireG (compRS G Γ cs).transpose (posVS G Γ y cs) a := by
  funext b
  simp only [posVS, fireG, compRS, Matrix.transpose_apply, smul_eq_mul]
  rw [posS_fireAtS hF (hcs b)]; ring

lemma FrameS_runWS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) :
    ∀ w, FrameS G φ S y (runWS G y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => exact hF
  | cons a w ih => exact ih (hF.fire _)

lemma compRS_runWS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, compRS G (runWS G y cs Γ w) cs = compRS G Γ cs := by
  intro w
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih => simp only [runWS]; rw [ih (hF.fire _), compRS_fire G hF hcs]

lemma posVS_runWS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, posVS G (runWS G y cs Γ w) y cs = playG (compRS G Γ cs).transpose (posVS G Γ y cs) w := by
  intro w
  induction w generalizing Γ with
  | nil => rfl
  | cons a w ih =>
    simp only [runWS, playG_cons]
    rw [ih (hF.fire _), compRS_fire G hF hcs, posVS_fire G hF hcs]

lemma runWS_ne {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w {τ : Fin n}, τ ≠ y → runWS G y cs Γ w τ = Γ τ := by
  intro w
  induction w generalizing Γ with
  | nil => intros; rfl
  | cons a w ih => intro τ hτ; simp only [runWS]; rw [ih (hF.fire _) hτ, fireAtS_ne hτ]

lemma runWS_eq_stateOfS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, runWS G y cs Γ w = stateOfS Γ y cs (regG (compRS G Γ cs).transpose (posVS G Γ y cs) w) := by
  intro w
  induction w generalizing Γ with
  | nil =>
    funext τ
    by_cases hτ : τ = y
    · subst hτ; simp [runWS, stateOfS, regG]
    · simp [runWS, stateOfS, regG, Function.update_of_ne hτ]
  | cons a w ih =>
    simp only [runWS]
    rw [ih (hF.fire _), compRS_fire G hF hcs, posVS_fire G hF hcs, regG_cons]
    funext τ
    by_cases hτ : τ = y
    · subst hτ
      simp only [stateOfS, Function.update_self, fireAtS_self]
      have e1 : ∀ b, fireAtS G Γ τ (cs.get a) (cs.get b) = Γ (cs.get b) :=
        fun b => fireAtS_ne (cs_ne_yS G hF hcs b)
      simp only [e1, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      have e2 : ∑ b, (Pi.single a (posVS G Γ τ cs a) : Fin cs.length → ℤ) b • Γ (cs.get b) =
          posVS G Γ τ cs a • Γ (cs.get a) := by
        rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
          (fun h => absurd (Finset.mem_univ a) h), Pi.single_eq_same]
      rw [e2]
      simp only [posVS]
      abel
    · simp only [stateOfS, Function.update_of_ne hτ, fireAtS_ne hτ]

/-- `Flag` persists along a positive play. -/
lemma flag_runWS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) w → FlagS G φ S y Γ →
      FlagS G φ S y (runWS G y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => intro _ h; exact h
  | cons a w ih =>
    intro hw hfl
    obtain ⟨ha, hw'⟩ := hw
    simp only [runWS]
    refine ih (hF.fire _) ?_ (flag_fireS hF (hcs a) ha hfl)
    rw [compRS_fire G hF hcs, posVS_fire G hF hcs]; exact hw'

/-- **A positive play ending at a non-flagged state is a legal play.** -/
theorem reach_runWS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) :
    ∀ w, PosPlay (compRS G Γ cs).transpose (posVS G Γ y cs) w → ¬ FlagS G φ S y (runWS G y cs Γ w) →
      ReachS G φ S y cs.toFinset Γ (runWS G y cs Γ w) := by
  intro w
  induction w generalizing Γ with
  | nil => intro _ _; exact .refl _
  | cons a w ih =>
    intro hw hfl
    obtain ⟨ha, hw'⟩ := hw
    have hw'' : PosPlay (compRS G (fireAtS G Γ y (cs.get a)) cs).transpose
        (posVS G (fireAtS G Γ y (cs.get a)) y cs) w := by
      rw [compRS_fire G hF hcs, posVS_fire G hF hcs]; exact hw'
    have hT : ¬ TPosS G φ S y Γ := by
      intro hT
      exact hfl (flag_runWS G hF hcs (a :: w) ⟨ha, hw'⟩ (Or.inl hT))
    exact .step _ hT (List.mem_toFinset.2 (List.get_mem _ _)) ha (ih (hF.fire _) hw'' hfl)

/-! ### The component matrix is a symmetrizable GCM -/

/-- The norms `N_a = (c_a, c_a)`. -/
def normC (Γ : Fin n → Vec n) (cs : List (Fin n)) (a : Fin cs.length) : ℤ := bil G (Γ (cs.get a)) (Γ (cs.get a))

/-- The symmetrizer of `compRS`: `e_a = Π_{k ≠ a} N_k`. -/
def symC (Γ : Fin n → Vec n) (cs : List (Fin n)) : Fin cs.length → ℤ := eT (normC G Γ cs)

lemma two_bil_eq {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (a b : Fin cs.length) :
    normC G Γ cs b * compRS G Γ cs a b = 2 * bil G (Γ (cs.get b)) (Γ (cs.get a)) := by
  unfold normC compRS copG
  exact Int.mul_ediv_cancel' (hF.dvd _ (hcs b) _)

lemma sgcm_compRS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S) (hnd : cs.Nodup) :
    SGCM (compRS G Γ cs) (symC G Γ cs) where
  diag a := copG_self (hF.npos _ (hcs a))
  off a b hab := by
    have hne : cs.get b ≠ cs.get a := fun h => hab ((List.Nodup.get_inj_iff hnd).1 h.symm)
    exact copG_nonpos (hF.npos _ (hcs b)) (hF.off _ (hcs b) _ (hcs a) hne)
  pos a := by unfold symC eT normC; exact Finset.prod_pos fun k _ => hF.npos _ (hcs k)
  sym a b := by
    have hNa := hF.npos _ (hcs a)
    have hNb := hF.npos _ (hcs b)
    have h1 := two_bil_eq G hF hcs a b
    have h2 := two_bil_eq G hF hcs b a
    have hs := hF.symm (Γ (cs.get a)) (Γ (cs.get b))
    have ea := eT_mul (normC G Γ cs) a
    have eb := eT_mul (normC G Γ cs) b
    unfold symC
    apply mul_right_cancel₀ (show normC G Γ cs a * normC G Γ cs b ≠ 0 by
      unfold normC; positivity)
    calc eT (normC G Γ cs) a * compRS G Γ cs a b * (normC G Γ cs a * normC G Γ cs b)
        = (eT (normC G Γ cs) a * normC G Γ cs a) * (normC G Γ cs b * compRS G Γ cs a b) := by ring
      _ = (∏ j, normC G Γ cs j) * (2 * bil G (Γ (cs.get b)) (Γ (cs.get a))) := by rw [ea, h1]
      _ = (∏ j, normC G Γ cs j) * (2 * bil G (Γ (cs.get a)) (Γ (cs.get b))) := by rw [hs]
      _ = (eT (normC G Γ cs) b * normC G Γ cs b) * (normC G Γ cs a * compRS G Γ cs b a) := by rw [eb, h2]
      _ = eT (normC G Γ cs) b * compRS G Γ cs b a * (normC G Γ cs a * normC G Γ cs b) := by ring

/-- The span of the component is positive semidefinite. -/
def PsdSpanS (Γ : Fin n → Vec n) (cs : List (Fin n)) : Prop :=
  ∀ x : Fin cs.length → ℤ, 0 ≤ bil G (∑ a, x a • Γ (cs.get a)) (∑ a, x a • Γ (cs.get a))

lemma bil_sum_sum (x : Fin cs.length → ℤ) (v : Fin cs.length → Vec n) :
    bil G (∑ a, x a • v a) (∑ b, x b • v b) = ∑ a, ∑ b, x a * x b * bil G (v a) (v b) := by
  unfold bil
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma psd_compRS {Γ : Fin n → Vec n} (hF : FrameS G φ S y Γ) (hcs : ∀ a, cs.get a ∈ S)
    (hpsd : PsdSpanS G Γ cs) (x : Fin cs.length → ℤ) : 0 ≤ Q (DA (compRS G Γ cs) (symC G Γ cs)) x x := by
  have hP : 0 < ∏ j, normC G Γ cs j := Finset.prod_pos fun k _ => hF.npos _ (hcs k)
  have key : Q (DA (compRS G Γ cs) (symC G Γ cs)) x x * ∏ j, normC G Γ cs j =
      2 * bil G (∑ a, (x a * symC G Γ cs a) • Γ (cs.get a)) (∑ a, (x a * symC G Γ cs a) • Γ (cs.get a)) := by
    rw [bil_sum_sum]
    unfold Q DA
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 := two_bil_eq G hF hcs a b
    have eb := eT_mul (normC G Γ cs) b
    have hs := hF.symm (Γ (cs.get a)) (Γ (cs.get b))
    unfold symC
    calc x a * (eT (normC G Γ cs) a * compRS G Γ cs a b) * x b * ∏ j, normC G Γ cs j
        = x a * x b * eT (normC G Γ cs) a * eT (normC G Γ cs) b *
            (normC G Γ cs b * compRS G Γ cs a b) := by rw [← eb]; ring
      _ = _ := by rw [h1, hs]; ring
  have h2 := hpsd fun a => x a * symC G Γ cs a
  have : 0 ≤ Q (DA (compRS G Γ cs) (symC G Γ cs)) x x * ∏ j, normC G Γ cs j := by rw [key]; positivity
  exact nonneg_of_mul_nonneg_left this hP

end SkewUG

end QuiverMutation
