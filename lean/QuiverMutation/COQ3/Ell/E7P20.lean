import QuiverMutation.COQ3.Ell.E7T

/-! Certificate checks, type `E7^(1,1)`, representatives 500–505 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e7Ct_500 : Fin 9 → Mat 9 := ![e7C_466, e7C_480, e7C_447, e7C_405, e7C_465, e7C_450, e7C_403, e7C_497, e7C_431]
def e7Kt_500 : Fin 9 → Fin 9 → ℕ := ![e7K_466, e7K_480, e7K_447, e7K_405, e7K_465, e7K_450, e7K_403, e7K_497, e7K_431]
theorem e7ok_500 : CheckData e7C_500 e7K_500 e7P_500 e7G_500 e7Ct_500 e7Kt_500 e7Q_500 e7H_500 := by
  decide +kernel
theorem e7ca_500 : e7cert.CheckAt ⟨500, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_500
def e7Ct_501 : Fin 9 → Mat 9 := ![e7C_505, e7C_504, e7C_413, e7C_454, e7C_438, e7C_444, e7C_454, e7C_411, e7C_442]
def e7Kt_501 : Fin 9 → Fin 9 → ℕ := ![e7K_505, e7K_504, e7K_413, e7K_454, e7K_438, e7K_444, e7K_454, e7K_411, e7K_442]
theorem e7ok_501 : CheckData e7C_501 e7K_501 e7P_501 e7G_501 e7Ct_501 e7Kt_501 e7Q_501 e7H_501 := by
  decide +kernel
theorem e7ca_501 : e7cert.CheckAt ⟨501, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_501
def e7Ct_502 : Fin 9 → Mat 9 := ![e7C_452, e7C_466, e7C_454, e7C_415, e7C_462, e7C_460, e7C_413, e7C_453, e7C_480]
def e7Kt_502 : Fin 9 → Fin 9 → ℕ := ![e7K_452, e7K_466, e7K_454, e7K_415, e7K_462, e7K_460, e7K_413, e7K_453, e7K_480]
theorem e7ok_502 : CheckData e7C_502 e7K_502 e7P_502 e7G_502 e7Ct_502 e7Kt_502 e7Q_502 e7H_502 := by
  decide +kernel
theorem e7ca_502 : e7cert.CheckAt ⟨502, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_502
def e7Ct_503 : Fin 9 → Mat 9 := ![e7C_433, e7C_432, e7C_454, e7C_433, e7C_432, e7C_454, e7C_454, e7C_432, e7C_433]
def e7Kt_503 : Fin 9 → Fin 9 → ℕ := ![e7K_433, e7K_432, e7K_454, e7K_433, e7K_432, e7K_454, e7K_454, e7K_432, e7K_433]
theorem e7ok_503 : CheckData e7C_503 e7K_503 e7P_503 e7G_503 e7Ct_503 e7Kt_503 e7Q_503 e7H_503 := by
  decide +kernel
theorem e7ca_503 : e7cert.CheckAt ⟨503, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_503
def e7Ct_504 : Fin 9 → Mat 9 := ![e7C_439, e7C_439, e7C_501, e7C_470, e7C_439, e7C_501, e7C_470, e7C_501, e7C_470]
def e7Kt_504 : Fin 9 → Fin 9 → ℕ := ![e7K_439, e7K_439, e7K_501, e7K_470, e7K_439, e7K_501, e7K_470, e7K_501, e7K_470]
theorem e7ok_504 : CheckData e7C_504 e7K_504 e7P_504 e7G_504 e7Ct_504 e7Kt_504 e7Q_504 e7H_504 := by
  decide +kernel
theorem e7ca_504 : e7cert.CheckAt ⟨504, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_504
def e7Ct_505 : Fin 9 → Mat 9 := ![e7C_466, e7C_470, e7C_446, e7C_452, e7C_494, e7C_501, e7C_473, e7C_447, e7C_472]
def e7Kt_505 : Fin 9 → Fin 9 → ℕ := ![e7K_466, e7K_470, e7K_446, e7K_452, e7K_494, e7K_501, e7K_473, e7K_447, e7K_472]
theorem e7ok_505 : CheckData e7C_505 e7K_505 e7P_505 e7G_505 e7Ct_505 e7Kt_505 e7Q_505 e7H_505 := by
  decide +kernel
theorem e7ca_505 : e7cert.CheckAt ⟨505, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e7ok_505

theorem e7chunk20 : ∀ (i : ℕ) (h : i < 506), 500 ≤ i → i < 506 → e7cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e7ca_500, e7ca_501, e7ca_502, e7ca_503, e7ca_504, e7ca_505]

end QuiverMutation.COQ3
