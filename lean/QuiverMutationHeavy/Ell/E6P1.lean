import QuiverMutationHeavy.Ell.E6T

/-! Certificate checks, type `E6^(1,1)`, representatives 10–19 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e6Ct_10 : Fin 8 → Mat 8 := ![e6C_10, e6C_6, e6C_18, e6C_9, e6C_4, e6C_23, e6C_24, e6C_10]
def e6Kt_10 : Fin 8 → Fin 8 → ℕ := ![e6K_10, e6K_6, e6K_18, e6K_9, e6K_4, e6K_23, e6K_24, e6K_10]
theorem e6ok_10 : CheckData e6C_10 e6K_10 e6P_10 e6G_10 e6Ct_10 e6Kt_10 e6Q_10 e6H_10 := by
  decide +kernel
theorem e6ca_10 : e6cert.CheckAt ⟨10, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_10
def e6Ct_11 : Fin 8 → Mat 8 := ![e6C_25, e6C_7, e6C_19, e6C_4, e6C_23, e6C_4, e6C_23, e6C_26]
def e6Kt_11 : Fin 8 → Fin 8 → ℕ := ![e6K_25, e6K_7, e6K_19, e6K_4, e6K_23, e6K_4, e6K_23, e6K_26]
theorem e6ok_11 : CheckData e6C_11 e6K_11 e6P_11 e6G_11 e6Ct_11 e6Kt_11 e6Q_11 e6H_11 := by
  decide +kernel
theorem e6ca_11 : e6cert.CheckAt ⟨11, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_11
def e6Ct_12 : Fin 8 → Mat 8 := ![e6C_22, e6C_4, e6C_20, e6C_5, e6C_24, e6C_20, e6C_4, e6C_22]
def e6Kt_12 : Fin 8 → Fin 8 → ℕ := ![e6K_22, e6K_4, e6K_20, e6K_5, e6K_24, e6K_20, e6K_4, e6K_22]
theorem e6ok_12 : CheckData e6C_12 e6K_12 e6P_12 e6G_12 e6Ct_12 e6Kt_12 e6Q_12 e6H_12 := by
  decide +kernel
theorem e6ca_12 : e6cert.CheckAt ⟨12, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_12
def e6Ct_13 : Fin 8 → Mat 8 := ![e6C_13, e6C_5, e6C_22, e6C_22, e6C_5, e6C_22, e6C_5, e6C_13]
def e6Kt_13 : Fin 8 → Fin 8 → ℕ := ![e6K_13, e6K_5, e6K_22, e6K_22, e6K_5, e6K_22, e6K_5, e6K_13]
theorem e6ok_13 : CheckData e6C_13 e6K_13 e6P_13 e6G_13 e6Ct_13 e6Kt_13 e6Q_13 e6H_13 := by
  decide +kernel
theorem e6ca_13 : e6cert.CheckAt ⟨13, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_13
def e6Ct_14 : Fin 8 → Mat 8 := ![e6C_27, e6C_7, e6C_8, e6C_6, e6C_28, e6C_29, e6C_23, e6C_27]
def e6Kt_14 : Fin 8 → Fin 8 → ℕ := ![e6K_27, e6K_7, e6K_8, e6K_6, e6K_28, e6K_29, e6K_23, e6K_27]
theorem e6ok_14 : CheckData e6C_14 e6K_14 e6P_14 e6G_14 e6Ct_14 e6Kt_14 e6Q_14 e6H_14 := by
  decide +kernel
theorem e6ca_14 : e6cert.CheckAt ⟨14, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_14
def e6Ct_15 : Fin 8 → Mat 8 := ![e6C_7, e6C_27, e6C_8, e6C_8, e6C_27, e6C_30, e6C_25, e6C_21]
def e6Kt_15 : Fin 8 → Fin 8 → ℕ := ![e6K_7, e6K_27, e6K_8, e6K_8, e6K_27, e6K_30, e6K_25, e6K_21]
theorem e6ok_15 : CheckData e6C_15 e6K_15 e6P_15 e6G_15 e6Ct_15 e6Kt_15 e6Q_15 e6H_15 := by
  decide +kernel
theorem e6ca_15 : e6cert.CheckAt ⟨15, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_15
def e6Ct_16 : Fin 8 → Mat 8 := ![e6C_31, e6C_29, e6C_7, e6C_7, e6C_29, e6C_7, e6C_29, e6C_32]
def e6Kt_16 : Fin 8 → Fin 8 → ℕ := ![e6K_31, e6K_29, e6K_7, e6K_7, e6K_29, e6K_7, e6K_29, e6K_32]
theorem e6ok_16 : CheckData e6C_16 e6K_16 e6P_16 e6G_16 e6Ct_16 e6Kt_16 e6Q_16 e6H_16 := by
  decide +kernel
theorem e6ca_16 : e6cert.CheckAt ⟨16, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_16
def e6Ct_17 : Fin 8 → Mat 8 := ![e6C_21, e6C_33, e6C_8, e6C_8, e6C_33, e6C_34, e6C_26, e6C_7]
def e6Kt_17 : Fin 8 → Fin 8 → ℕ := ![e6K_21, e6K_33, e6K_8, e6K_8, e6K_33, e6K_34, e6K_26, e6K_7]
theorem e6ok_17 : CheckData e6C_17 e6K_17 e6P_17 e6G_17 e6Ct_17 e6Kt_17 e6Q_17 e6H_17 := by
  decide +kernel
theorem e6ca_17 : e6cert.CheckAt ⟨17, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_17
def e6Ct_18 : Fin 8 → Mat 8 := ![e6C_33, e6C_28, e6C_10, e6C_21, e6C_8, e6C_35, e6C_36, e6C_33]
def e6Kt_18 : Fin 8 → Fin 8 → ℕ := ![e6K_33, e6K_28, e6K_10, e6K_21, e6K_8, e6K_35, e6K_36, e6K_33]
theorem e6ok_18 : CheckData e6C_18 e6K_18 e6P_18 e6G_18 e6Ct_18 e6Kt_18 e6Q_18 e6H_18 := by
  decide +kernel
theorem e6ca_18 : e6cert.CheckAt ⟨18, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_18
def e6Ct_19 : Fin 8 → Mat 8 := ![e6C_37, e6C_29, e6C_11, e6C_8, e6C_35, e6C_8, e6C_35, e6C_29]
def e6Kt_19 : Fin 8 → Fin 8 → ℕ := ![e6K_37, e6K_29, e6K_11, e6K_8, e6K_35, e6K_8, e6K_35, e6K_29]
theorem e6ok_19 : CheckData e6C_19 e6K_19 e6P_19 e6G_19 e6Ct_19 e6Kt_19 e6Q_19 e6H_19 := by
  decide +kernel
theorem e6ca_19 : e6cert.CheckAt ⟨19, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_19

theorem e6chunk1 : ∀ (i : ℕ) (h : i < 49), 10 ≤ i → i < 20 → e6cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e6ca_10, e6ca_11, e6ca_12, e6ca_13, e6ca_14, e6ca_15, e6ca_16, e6ca_17, e6ca_18, e6ca_19]

end QuiverMutation.COQ3
