import QuiverMutationHeavy.Ell.E6T

/-! Certificate checks, type `E6^(1,1)`, representatives 30–39 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e6Ct_30 : Fin 8 → Mat 8 := ![e6C_31, e6C_35, e6C_29, e6C_29, e6C_35, e6C_15, e6C_28, e6C_46]
def e6Kt_30 : Fin 8 → Fin 8 → ℕ := ![e6K_31, e6K_35, e6K_29, e6K_29, e6K_35, e6K_15, e6K_28, e6K_46]
theorem e6ok_30 : CheckData e6C_30 e6K_30 e6P_30 e6G_30 e6Ct_30 e6Kt_30 e6Q_30 e6H_30 := by
  decide +kernel
theorem e6ca_30 : e6cert.CheckAt ⟨30, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_30
def e6Ct_31 : Fin 8 → Mat 8 := ![e6C_16, e6C_43, e6C_30, e6C_30, e6C_43, e6C_30, e6C_43, e6C_47]
def e6Kt_31 : Fin 8 → Fin 8 → ℕ := ![e6K_16, e6K_43, e6K_30, e6K_30, e6K_43, e6K_30, e6K_43, e6K_47]
theorem e6ok_31 : CheckData e6C_31 e6K_31 e6P_31 e6G_31 e6Ct_31 e6Kt_31 e6Q_31 e6H_31 := by
  decide +kernel
theorem e6ca_31 : e6cert.CheckAt ⟨31, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_31
def e6Ct_32 : Fin 8 → Mat 8 := ![e6C_48, e6C_37, e6C_34, e6C_34, e6C_37, e6C_34, e6C_37, e6C_16]
def e6Kt_32 : Fin 8 → Fin 8 → ℕ := ![e6K_48, e6K_37, e6K_34, e6K_34, e6K_37, e6K_34, e6K_37, e6K_16]
theorem e6ok_32 : CheckData e6C_32 e6K_32 e6P_32 e6G_32 e6Ct_32 e6Kt_32 e6Q_32 e6H_32 := by
  decide +kernel
theorem e6ca_32 : e6cert.CheckAt ⟨32, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_32
def e6Ct_33 : Fin 8 → Mat 8 := ![e6C_18, e6C_17, e6C_18, e6C_27, e6C_42, e6C_40, e6C_44, e6C_27]
def e6Kt_33 : Fin 8 → Fin 8 → ℕ := ![e6K_18, e6K_17, e6K_18, e6K_27, e6K_42, e6K_40, e6K_44, e6K_27]
theorem e6ok_33 : CheckData e6C_33 e6K_33 e6P_33 e6G_33 e6Ct_33 e6Kt_33 e6Q_33 e6H_33 := by
  decide +kernel
theorem e6ca_33 : e6cert.CheckAt ⟨33, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_33
def e6Ct_34 : Fin 8 → Mat 8 := ![e6C_45, e6C_40, e6C_37, e6C_37, e6C_40, e6C_17, e6C_41, e6C_32]
def e6Kt_34 : Fin 8 → Fin 8 → ℕ := ![e6K_45, e6K_40, e6K_37, e6K_37, e6K_40, e6K_17, e6K_41, e6K_32]
theorem e6ok_34 : CheckData e6C_34 e6K_34 e6P_34 e6G_34 e6Ct_34 e6Kt_34 e6Q_34 e6H_34 := by
  decide +kernel
theorem e6ca_34 : e6cert.CheckAt ⟨34, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_34
def e6Ct_35 : Fin 8 → Mat 8 := ![e6C_44, e6C_30, e6C_23, e6C_38, e6C_19, e6C_18, e6C_43, e6C_27]
def e6Kt_35 : Fin 8 → Fin 8 → ℕ := ![e6K_44, e6K_30, e6K_23, e6K_38, e6K_19, e6K_18, e6K_43, e6K_27]
theorem e6ok_35 : CheckData e6C_35 e6K_35 e6P_35 e6G_35 e6Ct_35 e6Kt_35 e6Q_35 e6H_35 := by
  decide +kernel
theorem e6ca_35 : e6cert.CheckAt ⟨35, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_35
def e6Ct_36 : Fin 8 → Mat 8 := ![e6C_44, e6C_41, e6C_24, e6C_39, e6C_20, e6C_46, e6C_18, e6C_44]
def e6Kt_36 : Fin 8 → Fin 8 → ℕ := ![e6K_44, e6K_41, e6K_24, e6K_39, e6K_20, e6K_46, e6K_18, e6K_44]
theorem e6ok_36 : CheckData e6C_36 e6K_36 e6P_36 e6G_36 e6Ct_36 e6Kt_36 e6Q_36 e6H_36 := by
  decide +kernel
theorem e6ca_36 : e6cert.CheckAt ⟨36, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_36
def e6Ct_37 : Fin 8 → Mat 8 := ![e6C_19, e6C_41, e6C_42, e6C_34, e6C_44, e6C_34, e6C_44, e6C_32]
def e6Kt_37 : Fin 8 → Fin 8 → ℕ := ![e6K_19, e6K_41, e6K_42, e6K_34, e6K_44, e6K_34, e6K_44, e6K_32]
theorem e6ok_37 : CheckData e6C_37 e6K_37 e6P_37 e6G_37 e6Ct_37 e6Kt_37 e6Q_37 e6H_37 := by
  decide +kernel
theorem e6ca_37 : e6cert.CheckAt ⟨37, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_37
def e6Ct_38 : Fin 8 → Mat 8 := ![e6C_46, e6C_35, e6C_20, e6C_21, e6C_46, e6C_20, e6C_35, e6C_45]
def e6Kt_38 : Fin 8 → Fin 8 → ℕ := ![e6K_46, e6K_35, e6K_20, e6K_21, e6K_46, e6K_20, e6K_35, e6K_45]
theorem e6ok_38 : CheckData e6C_38 e6K_38 e6P_38 e6G_38 e6Ct_38 e6Kt_38 e6Q_38 e6H_38 := by
  decide +kernel
theorem e6ca_38 : e6cert.CheckAt ⟨38, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_38
def e6Ct_39 : Fin 8 → Mat 8 := ![e6C_25, e6C_36, e6C_22, e6C_22, e6C_36, e6C_47, e6C_21, e6C_26]
def e6Kt_39 : Fin 8 → Fin 8 → ℕ := ![e6K_25, e6K_36, e6K_22, e6K_22, e6K_36, e6K_47, e6K_21, e6K_26]
theorem e6ok_39 : CheckData e6C_39 e6K_39 e6P_39 e6G_39 e6Ct_39 e6Kt_39 e6Q_39 e6H_39 := by
  decide +kernel
theorem e6ca_39 : e6cert.CheckAt ⟨39, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_39

theorem e6chunk3 : ∀ (i : ℕ) (h : i < 49), 30 ≤ i → i < 40 → e6cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e6ca_30, e6ca_31, e6ca_32, e6ca_33, e6ca_34, e6ca_35, e6ca_36, e6ca_37, e6ca_38, e6ca_39]

end QuiverMutation.COQ3
