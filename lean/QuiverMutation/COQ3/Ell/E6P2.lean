import QuiverMutation.COQ3.Ell.E6T

/-! Certificate checks, type `E6^(1,1)`, representatives 20–29 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e6Ct_20 : Fin 8 → Mat 8 := ![e6C_26, e6C_23, e6C_12, e6C_9, e6C_36, e6C_38, e6C_8, e6C_25]
def e6Kt_20 : Fin 8 → Fin 8 → ℕ := ![e6K_26, e6K_23, e6K_12, e6K_9, e6K_36, e6K_38, e6K_8, e6K_25]
theorem e6ok_20 : CheckData e6C_20 e6K_20 e6P_20 e6G_20 e6Ct_20 e6Kt_20 e6Q_20 e6H_20 := by
  decide +kernel
theorem e6ca_20 : e6cert.CheckAt ⟨20, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_20
def e6Ct_21 : Fin 8 → Mat 8 := ![e6C_15, e6C_18, e6C_9, e6C_9, e6C_18, e6C_38, e6C_39, e6C_17]
def e6Kt_21 : Fin 8 → Fin 8 → ℕ := ![e6K_15, e6K_18, e6K_9, e6K_9, e6K_18, e6K_38, e6K_39, e6K_17]
theorem e6ok_21 : CheckData e6C_21 e6K_21 e6P_21 e6G_21 e6Ct_21 e6Kt_21 e6Q_21 e6H_21 := by
  decide +kernel
theorem e6ca_21 : e6cert.CheckAt ⟨21, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_21
def e6Ct_22 : Fin 8 → Mat 8 := ![e6C_12, e6C_24, e6C_13, e6C_39, e6C_9, e6C_39, e6C_9, e6C_12]
def e6Kt_22 : Fin 8 → Fin 8 → ℕ := ![e6K_12, e6K_24, e6K_13, e6K_39, e6K_9, e6K_39, e6K_9, e6K_12]
theorem e6ok_22 : CheckData e6C_22 e6K_22 e6P_22 e6G_22 e6Ct_22 e6Kt_22 e6Q_22 e6H_22 := by
  decide +kernel
theorem e6ca_22 : e6cert.CheckAt ⟨22, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_22
def e6Ct_23 : Fin 8 → Mat 8 := ![e6C_40, e6C_14, e6C_35, e6C_20, e6C_11, e6C_10, e6C_41, e6C_40]
def e6Kt_23 : Fin 8 → Fin 8 → ℕ := ![e6K_40, e6K_14, e6K_35, e6K_20, e6K_11, e6K_10, e6K_41, e6K_40]
theorem e6ok_23 : CheckData e6C_23 e6K_23 e6P_23 e6G_23 e6Ct_23 e6Kt_23 e6Q_23 e6H_23 := by
  decide +kernel
theorem e6ca_23 : e6cert.CheckAt ⟨23, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_23
def e6Ct_24 : Fin 8 → Mat 8 := ![e6C_24, e6C_10, e6C_36, e6C_22, e6C_12, e6C_36, e6C_10, e6C_24]
def e6Kt_24 : Fin 8 → Fin 8 → ℕ := ![e6K_24, e6K_10, e6K_36, e6K_22, e6K_12, e6K_36, e6K_10, e6K_24]
theorem e6ok_24 : CheckData e6C_24 e6K_24 e6P_24 e6G_24 e6Ct_24 e6Kt_24 e6Q_24 e6H_24 := by
  decide +kernel
theorem e6ca_24 : e6cert.CheckAt ⟨24, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_24
def e6Ct_25 : Fin 8 → Mat 8 := ![e6C_11, e6C_15, e6C_42, e6C_20, e6C_40, e6C_20, e6C_40, e6C_39]
def e6Kt_25 : Fin 8 → Fin 8 → ℕ := ![e6K_11, e6K_15, e6K_42, e6K_20, e6K_40, e6K_20, e6K_40, e6K_39]
theorem e6ok_25 : CheckData e6C_25 e6K_25 e6P_25 e6G_25 e6Ct_25 e6Kt_25 e6Q_25 e6H_25 := by
  decide +kernel
theorem e6ca_25 : e6cert.CheckAt ⟨25, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_25
def e6Ct_26 : Fin 8 → Mat 8 := ![e6C_39, e6C_17, e6C_43, e6C_20, e6C_44, e6C_20, e6C_44, e6C_11]
def e6Kt_26 : Fin 8 → Fin 8 → ℕ := ![e6K_39, e6K_17, e6K_43, e6K_20, e6K_44, e6K_20, e6K_44, e6K_11]
theorem e6ok_26 : CheckData e6C_26 e6K_26 e6P_26 e6G_26 e6Ct_26 e6Kt_26 e6Q_26 e6H_26 := by
  decide +kernel
theorem e6ca_26 : e6cert.CheckAt ⟨26, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_26
def e6Ct_27 : Fin 8 → Mat 8 := ![e6C_14, e6C_15, e6C_33, e6C_14, e6C_45, e6C_35, e6C_40, e6C_33]
def e6Kt_27 : Fin 8 → Fin 8 → ℕ := ![e6K_14, e6K_15, e6K_33, e6K_14, e6K_45, e6K_35, e6K_40, e6K_33]
theorem e6ok_27 : CheckData e6C_27 e6K_27 e6P_27 e6G_27 e6Ct_27 e6Kt_27 e6Q_27 e6H_27 := by
  decide +kernel
theorem e6ca_27 : e6cert.CheckAt ⟨27, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_27
def e6Ct_28 : Fin 8 → Mat 8 := ![e6C_45, e6C_14, e6C_18, e6C_18, e6C_14, e6C_30, e6C_41, e6C_42]
def e6Kt_28 : Fin 8 → Fin 8 → ℕ := ![e6K_45, e6K_14, e6K_18, e6K_18, e6K_14, e6K_30, e6K_41, e6K_42]
theorem e6ok_28 : CheckData e6C_28 e6K_28 e6P_28 e6G_28 e6Ct_28 e6Kt_28 e6Q_28 e6H_28 := by
  decide +kernel
theorem e6ca_28 : e6cert.CheckAt ⟨28, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_28
def e6Ct_29 : Fin 8 → Mat 8 := ![e6C_43, e6C_16, e6C_19, e6C_14, e6C_30, e6C_14, e6C_30, e6C_19]
def e6Kt_29 : Fin 8 → Fin 8 → ℕ := ![e6K_43, e6K_16, e6K_19, e6K_14, e6K_30, e6K_14, e6K_30, e6K_19]
theorem e6ok_29 : CheckData e6C_29 e6K_29 e6P_29 e6G_29 e6Ct_29 e6Kt_29 e6Q_29 e6H_29 := by
  decide +kernel
theorem e6ca_29 : e6cert.CheckAt ⟨29, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_29

theorem e6chunk2 : ∀ (i : ℕ) (h : i < 49), 20 ≤ i → i < 30 → e6cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e6ca_20, e6ca_21, e6ca_22, e6ca_23, e6ca_24, e6ca_25, e6ca_26, e6ca_27, e6ca_28, e6ca_29]

end QuiverMutation.COQ3
