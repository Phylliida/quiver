import QuiverMutation.COQ3.Ell.E6T

/-! Certificate checks, type `E6^(1,1)`, representatives 0–9 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e6Ct_0 : Fin 8 → Mat 8 := ![e6C_0, e6C_1, e6C_2, e6C_2, e6C_1, e6C_2, e6C_1, e6C_0]
def e6Kt_0 : Fin 8 → Fin 8 → ℕ := ![e6K_0, e6K_1, e6K_2, e6K_2, e6K_1, e6K_2, e6K_1, e6K_0]
theorem e6ok_0 : CheckData e6C_0 e6K_0 e6P_0 e6G_0 e6Ct_0 e6Kt_0 e6Q_0 e6H_0 := by
  decide +kernel
theorem e6ca_0 : e6cert.CheckAt ⟨0, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_0
def e6Ct_1 : Fin 8 → Mat 8 := ![e6C_1, e6C_0, e6C_3, e6C_4, e6C_5, e6C_4, e6C_5, e6C_1]
def e6Kt_1 : Fin 8 → Fin 8 → ℕ := ![e6K_1, e6K_0, e6K_3, e6K_4, e6K_5, e6K_4, e6K_5, e6K_1]
theorem e6ok_1 : CheckData e6C_1 e6K_1 e6P_1 e6G_1 e6Ct_1 e6Kt_1 e6Q_1 e6H_1 := by
  decide +kernel
theorem e6ca_1 : e6cert.CheckAt ⟨1, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_1
def e6Ct_2 : Fin 8 → Mat 8 := ![e6C_3, e6C_6, e6C_0, e6C_7, e6C_4, e6C_7, e6C_4, e6C_3]
def e6Kt_2 : Fin 8 → Fin 8 → ℕ := ![e6K_3, e6K_6, e6K_0, e6K_7, e6K_4, e6K_7, e6K_4, e6K_3]
theorem e6ok_2 : CheckData e6C_2 e6K_2 e6P_2 e6G_2 e6Ct_2 e6Kt_2 e6Q_2 e6H_2 := by
  decide +kernel
theorem e6ca_2 : e6cert.CheckAt ⟨2, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_2
def e6Ct_3 : Fin 8 → Mat 8 := ![e6C_2, e6C_6, e6C_1, e6C_8, e6C_9, e6C_8, e6C_9, e6C_2]
def e6Kt_3 : Fin 8 → Fin 8 → ℕ := ![e6K_2, e6K_6, e6K_1, e6K_8, e6K_9, e6K_8, e6K_9, e6K_2]
theorem e6ok_3 : CheckData e6C_3 e6K_3 e6P_3 e6G_3 e6Ct_3 e6Kt_3 e6Q_3 e6H_3 := by
  decide +kernel
theorem e6ca_3 : e6cert.CheckAt ⟨3, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_3
def e6Ct_4 : Fin 8 → Mat 8 := ![e6C_9, e6C_2, e6C_8, e6C_1, e6C_10, e6C_11, e6C_12, e6C_9]
def e6Kt_4 : Fin 8 → Fin 8 → ℕ := ![e6K_9, e6K_2, e6K_8, e6K_1, e6K_10, e6K_11, e6K_12, e6K_9]
theorem e6ok_4 : CheckData e6C_4 e6K_4 e6P_4 e6G_4 e6Ct_4 e6Kt_4 e6Q_4 e6H_4 := by
  decide +kernel
theorem e6ca_4 : e6cert.CheckAt ⟨4, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_4
def e6Ct_5 : Fin 8 → Mat 8 := ![e6C_5, e6C_1, e6C_9, e6C_9, e6C_1, e6C_12, e6C_13, e6C_5]
def e6Kt_5 : Fin 8 → Fin 8 → ℕ := ![e6K_5, e6K_1, e6K_9, e6K_9, e6K_1, e6K_12, e6K_13, e6K_5]
theorem e6ok_5 : CheckData e6C_5 e6K_5 e6P_5 e6G_5 e6Ct_5 e6Kt_5 e6Q_5 e6H_5 := by
  decide +kernel
theorem e6ca_5 : e6cert.CheckAt ⟨5, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_5
def e6Ct_6 : Fin 8 → Mat 8 := ![e6C_6, e6C_2, e6C_3, e6C_14, e6C_10, e6C_14, e6C_10, e6C_6]
def e6Kt_6 : Fin 8 → Fin 8 → ℕ := ![e6K_6, e6K_2, e6K_3, e6K_14, e6K_10, e6K_14, e6K_10, e6K_6]
theorem e6ok_6 : CheckData e6C_6 e6K_6 e6P_6 e6G_6 e6Ct_6 e6Kt_6 e6Q_6 e6H_6 := by
  decide +kernel
theorem e6ca_6 : e6cert.CheckAt ⟨6, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_6
def e6Ct_7 : Fin 8 → Mat 8 := ![e6C_15, e6C_14, e6C_2, e6C_2, e6C_14, e6C_16, e6C_11, e6C_17]
def e6Kt_7 : Fin 8 → Fin 8 → ℕ := ![e6K_15, e6K_14, e6K_2, e6K_2, e6K_14, e6K_16, e6K_11, e6K_17]
theorem e6ok_7 : CheckData e6C_7 e6K_7 e6P_7 e6G_7 e6Ct_7 e6Kt_7 e6Q_7 e6H_7 := by
  decide +kernel
theorem e6ca_7 : e6cert.CheckAt ⟨7, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_7
def e6Ct_8 : Fin 8 → Mat 8 := ![e6C_17, e6C_14, e6C_4, e6C_3, e6C_18, e6C_19, e6C_20, e6C_15]
def e6Kt_8 : Fin 8 → Fin 8 → ℕ := ![e6K_17, e6K_14, e6K_4, e6K_3, e6K_18, e6K_19, e6K_20, e6K_15]
theorem e6ok_8 : CheckData e6C_8 e6K_8 e6P_8 e6G_8 e6Ct_8 e6Kt_8 e6Q_8 e6H_8 := by
  decide +kernel
theorem e6ca_8 : e6cert.CheckAt ⟨8, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_8
def e6Ct_9 : Fin 8 → Mat 8 := ![e6C_4, e6C_10, e6C_5, e6C_21, e6C_3, e6C_20, e6C_22, e6C_4]
def e6Kt_9 : Fin 8 → Fin 8 → ℕ := ![e6K_4, e6K_10, e6K_5, e6K_21, e6K_3, e6K_20, e6K_22, e6K_4]
theorem e6ok_9 : CheckData e6C_9 e6K_9 e6P_9 e6G_9 e6Ct_9 e6Kt_9 e6Q_9 e6H_9 := by
  decide +kernel
theorem e6ca_9 : e6cert.CheckAt ⟨9, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e6ok_9

theorem e6chunk0 : ∀ (i : ℕ) (h : i < 49), 0 ≤ i → i < 10 → e6cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e6ca_0, e6ca_1, e6ca_2, e6ca_3, e6ca_4, e6ca_5, e6ca_6, e6ca_7, e6ca_8, e6ca_9]

end QuiverMutation.COQ3
