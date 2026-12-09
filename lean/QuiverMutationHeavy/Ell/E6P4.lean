import QuiverMutationHeavy.Ell.E6T

/-! Certificate checks, type `E6^(1,1)`, representatives 40–48 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e6Ct_40 : Fin 8 → Mat 8 := ![e6C_23, e6C_27, e6C_33, e6C_44, e6C_25, e6C_23, e6C_34, e6C_44]
def e6Kt_40 : Fin 8 → Fin 8 → ℕ := ![e6K_23, e6K_27, e6K_33, e6K_44, e6K_25, e6K_23, e6K_34, e6K_44]
theorem e6ok_40 : CheckData e6C_40 e6K_40 e6P_40 e6G_40 e6Ct_40 e6Kt_40 e6Q_40 e6H_40 := by
  decide +kernel
theorem e6ca_40 : e6cert.CheckAt ⟨40, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_40
def e6Ct_41 : Fin 8 → Mat 8 := ![e6C_34, e6C_28, e6C_43, e6C_36, e6C_23, e6C_36, e6C_23, e6C_37]
def e6Kt_41 : Fin 8 → Fin 8 → ℕ := ![e6K_34, e6K_28, e6K_43, e6K_36, e6K_23, e6K_36, e6K_23, e6K_37]
theorem e6ok_41 : CheckData e6C_41 e6K_41 e6P_41 e6G_41 e6Ct_41 e6Kt_41 e6Q_41 e6H_41 := by
  decide +kernel
theorem e6ca_41 : e6cert.CheckAt ⟨41, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_41
def e6Ct_42 : Fin 8 → Mat 8 := ![e6C_37, e6C_28, e6C_25, e6C_45, e6C_33, e6C_45, e6C_33, e6C_48]
def e6Kt_42 : Fin 8 → Fin 8 → ℕ := ![e6K_37, e6K_28, e6K_25, e6K_45, e6K_33, e6K_45, e6K_33, e6K_48]
theorem e6ok_42 : CheckData e6C_42 e6K_42 e6P_42 e6G_42 e6Ct_42 e6Kt_42 e6Q_42 e6H_42 := by
  decide +kernel
theorem e6ca_42 : e6cert.CheckAt ⟨42, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_42
def e6Ct_43 : Fin 8 → Mat 8 := ![e6C_31, e6C_41, e6C_26, e6C_46, e6C_35, e6C_46, e6C_35, e6C_29]
def e6Kt_43 : Fin 8 → Fin 8 → ℕ := ![e6K_31, e6K_41, e6K_26, e6K_46, e6K_35, e6K_46, e6K_35, e6K_29]
theorem e6ok_43 : CheckData e6C_43 e6K_43 e6P_43 e6G_43 e6Ct_43 e6Kt_43 e6Q_43 e6H_43 := by
  decide +kernel
theorem e6ca_43 : e6cert.CheckAt ⟨43, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_43
def e6Ct_44 : Fin 8 → Mat 8 := ![e6C_36, e6C_33, e6C_35, e6C_36, e6C_26, e6C_40, e6C_37, e6C_40]
def e6Kt_44 : Fin 8 → Fin 8 → ℕ := ![e6K_36, e6K_33, e6K_35, e6K_36, e6K_26, e6K_40, e6K_37, e6K_40]
theorem e6ok_44 : CheckData e6C_44 e6K_44 e6P_44 e6G_44 e6Ct_44 e6Kt_44 e6Q_44 e6H_44 := by
  decide +kernel
theorem e6ca_44 : e6cert.CheckAt ⟨44, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_44
def e6Ct_45 : Fin 8 → Mat 8 := ![e6C_28, e6C_27, e6C_42, e6C_42, e6C_27, e6C_38, e6C_34, e6C_48]
def e6Kt_45 : Fin 8 → Fin 8 → ℕ := ![e6K_28, e6K_27, e6K_42, e6K_42, e6K_27, e6K_38, e6K_34, e6K_48]
theorem e6ok_45 : CheckData e6C_45 e6K_45 e6P_45 e6G_45 e6Ct_45 e6Kt_45 e6Q_45 e6H_45 := by
  decide +kernel
theorem e6ca_45 : e6cert.CheckAt ⟨45, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_45
def e6Ct_46 : Fin 8 → Mat 8 := ![e6C_47, e6C_36, e6C_43, e6C_43, e6C_36, e6C_38, e6C_38, e6C_30]
def e6Kt_46 : Fin 8 → Fin 8 → ℕ := ![e6K_47, e6K_36, e6K_43, e6K_43, e6K_36, e6K_38, e6K_38, e6K_30]
theorem e6ok_46 : CheckData e6C_46 e6K_46 e6P_46 e6G_46 e6Ct_46 e6Kt_46 e6Q_46 e6H_46 := by
  decide +kernel
theorem e6ca_46 : e6cert.CheckAt ⟨46, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_46
def e6Ct_47 : Fin 8 → Mat 8 := ![e6C_48, e6C_39, e6C_46, e6C_46, e6C_39, e6C_46, e6C_39, e6C_31]
def e6Kt_47 : Fin 8 → Fin 8 → ℕ := ![e6K_48, e6K_39, e6K_46, e6K_46, e6K_39, e6K_46, e6K_39, e6K_31]
theorem e6ok_47 : CheckData e6C_47 e6K_47 e6P_47 e6G_47 e6Ct_47 e6Kt_47 e6Q_47 e6H_47 := by
  decide +kernel
theorem e6ca_47 : e6cert.CheckAt ⟨47, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_47
def e6Ct_48 : Fin 8 → Mat 8 := ![e6C_32, e6C_42, e6C_45, e6C_45, e6C_42, e6C_45, e6C_42, e6C_47]
def e6Kt_48 : Fin 8 → Fin 8 → ℕ := ![e6K_32, e6K_42, e6K_45, e6K_45, e6K_42, e6K_45, e6K_42, e6K_47]
theorem e6ok_48 : CheckData e6C_48 e6K_48 e6P_48 e6G_48 e6Ct_48 e6Kt_48 e6Q_48 e6H_48 := by
  decide +kernel
theorem e6ca_48 : e6cert.CheckAt ⟨48, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_48

theorem e6chunk4 : ∀ (i : ℕ) (h : i < 49), 40 ≤ i → i < 49 → e6cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e6ca_40, e6ca_41, e6ca_42, e6ca_43, e6ca_44, e6ca_45, e6ca_46, e6ca_47, e6ca_48]

end QuiverMutation.COQ3
