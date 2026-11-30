import Mathlib
open Turing PartrecToTM2

deriving instance Fintype for Turing.PartrecToTM2.K'

namespace WPProbe

noncomputable def U : ℕ →. ℕ := fun m => (Denumerable.ofNat Nat.Partrec.Code m.unpair.1).eval m.unpair.2

theorem U_partrec : Partrec U := by
  unfold U
  exact Nat.Partrec.Code.eval_part.comp ((Computable.ofNat _).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

theorem exists_univ : ∃ c : ToPartrec.Code, ∀ v : List.Vector ℕ 1, c.eval v.1 = pure <$> U v.head :=
  ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 U_partrec)

noncomputable def univCode : ToPartrec.Code := Classical.choose exists_univ

theorem univCode_eval (m : ℕ) : univCode.eval [m] = pure <$> U m := by
  have := Classical.choose_spec exists_univ ⟨[m], rfl⟩
  simpa using this

def UΛ : Type := PartrecToTM2.Λ'
noncomputable instance : Inhabited UΛ := ⟨trNormal univCode Cont'.halt⟩

def M₂ : UΛ → TM2.Stmt (fun _ : K' => Γ') UΛ (Option Γ') := PartrecToTM2.tr

theorem M₂_supports : TM2.Supports M₂ (codeSupp univCode Cont'.halt) :=
  PartrecToTM2.tr_supports _ _

theorem init_eq (m : ℕ) :
    (TM2.init K'.main (trList [m]) : TM2.Cfg (fun _ : K' => Γ') UΛ (Option Γ')) =
      PartrecToTM2.init univCode [m] := by
  simp only [TM2.init, PartrecToTM2.init]
  congr 1
  funext k; cases k <;> rfl

theorem tm2_dom (m : ℕ) : (TM2.eval M₂ K'.main (trList [m])).Dom ↔ (U m).Dom := by
  unfold TM2.eval
  rw [Part.map_Dom, init_eq]
  have := PartrecToTM2.tr_eval univCode [m]
  change (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init univCode [m])).Dom ↔ _
  rw [this, univCode_eval]
  simp

abbrev Γ₁ := TM2to1.Γ' K' (fun _ : K' => Γ')
abbrev Λ₁ := TM2to1.Λ' K' (fun _ : K' => Γ') UΛ (Option Γ')
noncomputable def M₁ : Λ₁ → TM1.Stmt Γ₁ Λ₁ (Option Γ') := TM2to1.tr M₂

theorem tm1_dom (m : ℕ) :
    (TM1.eval M₁ (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (U m).Dom :=
  (TM2to1.tr_eval_dom M₂ K'.main (trList [m])).trans (tm2_dom m)

noncomputable def S₁ : Finset Λ₁ := TM2to1.trSupp M₂ (codeSupp univCode Cont'.halt)
theorem M₁_supports : TM1.Supports M₁ S₁ := TM2to1.tr_supports M₂ M₂_supports

abbrev Λ₀ := TM1to0.Λ' M₁
noncomputable def M₀ : TM0.Machine Γ₁ Λ₀ := TM1to0.tr M₁
noncomputable def S₀ : Finset Λ₀ := TM1to0.trStmts M₁ S₁
theorem M₀_supports : TM0.Supports M₀ ↑S₀ := TM1to0.tr_supports M₁ M₁_supports

theorem tm0_dom (m : ℕ) :
    (TM0.eval M₀ (TM2to1.trInit K'.main (trList [m]))).Dom ↔ (U m).Dom := by
  rw [M₀, TM1to0.tr_eval]; exact tm1_dom m

example : Fintype Γ₁ := inferInstance

theorem trInit_eq (m : ℕ) : TM2to1.trInit K'.main (trList [m]) =
    ((true, Function.update (fun _ => none) K'.main (some Γ'.cons)) : Γ₁) ::
      (trNat m).reverse.map (fun a => ((false, Function.update (fun _ => none) K'.main (some a)) : Γ₁)) := by
  simp only [TM2to1.trInit, trList, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.map_cons, List.headI_cons,
    List.tail_cons, List.map_reverse]
  rfl

/-! transport to ℕ -/
noncomputable def eΓ : Γ₁ ≃ Fin (Fintype.card Γ₁) := Fintype.equivFin Γ₁
theorem card_pos : 0 < Fintype.card Γ₁ := Fintype.card_pos
noncomputable def encΓ (x : Γ₁) : ℕ :=
  Equiv.swap ((eΓ default : ℕ)) 0 (eΓ x : ℕ)
noncomputable def decΓ (n : ℕ) : Γ₁ :=
  if h : Equiv.swap ((eΓ default : ℕ)) 0 n < Fintype.card Γ₁ then eΓ.symm ⟨_, h⟩ else default
theorem decΓ_encΓ (x : Γ₁) : decΓ (encΓ x) = x := by
  simp [decΓ, encΓ]
noncomputable def f₁ : PointedMap Γ₁ ℕ := ⟨encΓ, by simp [encΓ]⟩
noncomputable def f₂ : PointedMap ℕ Γ₁ := ⟨decΓ, by simp [decΓ]⟩
theorem encΓ_lt (x : Γ₁) : encΓ x < Fintype.card Γ₁ := by
  unfold encΓ
  rcases (eΓ x) with ⟨i, hi⟩
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [card_pos]

end WPProbe
