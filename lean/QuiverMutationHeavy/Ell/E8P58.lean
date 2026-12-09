import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2900–2949 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2900 : Fin 10 → Mat 10 := ![e8C_3944, e8C_3242, e8C_1884, e8C_1799, e8C_1749, e8C_2901, e8C_2891, e8C_1893, e8C_2898, e8C_4074]
def e8Kt_2900 : Fin 10 → Fin 10 → ℕ := ![e8K_3944, e8K_3242, e8K_1884, e8K_1799, e8K_1749, e8K_2901, e8K_2891, e8K_1893, e8K_2898, e8K_4074]
theorem e8ok_2900 : CheckData e8C_2900 e8K_2900 e8P_2900 e8G_2900 e8Ct_2900 e8Kt_2900 e8Q_2900 e8H_2900 := by
  decide +kernel
theorem e8ca_2900 : e8cert.CheckAt ⟨2900, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2900
def e8Ct_2901 : Fin 10 → Mat 10 := ![e8C_3947, e8C_3245, e8C_1885, e8C_1800, e8C_1752, e8C_1894, e8C_1899, e8C_2900, e8C_1898, e8C_4080]
def e8Kt_2901 : Fin 10 → Fin 10 → ℕ := ![e8K_3947, e8K_3245, e8K_1885, e8K_1800, e8K_1752, e8K_1894, e8K_1899, e8K_2900, e8K_1898, e8K_4080]
theorem e8ok_2901 : CheckData e8C_2901 e8K_2901 e8P_2901 e8G_2901 e8Ct_2901 e8Kt_2901 e8Q_2901 e8H_2901 := by
  decide +kernel
theorem e8ca_2901 : e8cert.CheckAt ⟨2901, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2901
def e8Ct_2902 : Fin 10 → Mat 10 := ![e8C_3579, e8C_3325, e8C_4412, e8C_1759, e8C_2924, e8C_2922, e8C_2639, e8C_4359, e8C_4036, e8C_2807]
def e8Kt_2902 : Fin 10 → Fin 10 → ℕ := ![e8K_3579, e8K_3325, e8K_4412, e8K_1759, e8K_2924, e8K_2922, e8K_2639, e8K_4359, e8K_4036, e8K_2807]
theorem e8ok_2902 : CheckData e8C_2902 e8K_2902 e8P_2902 e8G_2902 e8Ct_2902 e8Kt_2902 e8Q_2902 e8H_2902 := by
  decide +kernel
theorem e8ca_2902 : e8cert.CheckAt ⟨2902, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2902
def e8Ct_2903 : Fin 10 → Mat 10 := ![e8C_4450, e8C_3327, e8C_4432, e8C_1761, e8C_2925, e8C_2646, e8C_3612, e8C_3621, e8C_1762, e8C_2809]
def e8Kt_2903 : Fin 10 → Fin 10 → ℕ := ![e8K_4450, e8K_3327, e8K_4432, e8K_1761, e8K_2925, e8K_2646, e8K_3612, e8K_3621, e8K_1762, e8K_2809]
theorem e8ok_2903 : CheckData e8C_2903 e8K_2903 e8P_2903 e8G_2903 e8Ct_2903 e8Kt_2903 e8Q_2903 e8H_2903 := by
  decide +kernel
theorem e8ca_2903 : e8cert.CheckAt ⟨2903, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2903
def e8Ct_2904 : Fin 10 → Mat 10 := ![e8C_1762, e8C_4363, e8C_4451, e8C_2602, e8C_3184, e8C_2923, e8C_4452, e8C_4362, e8C_4450, e8C_2810]
def e8Kt_2904 : Fin 10 → Fin 10 → ℕ := ![e8K_1762, e8K_4363, e8K_4451, e8K_2602, e8K_3184, e8K_2923, e8K_4452, e8K_4362, e8K_4450, e8K_2810]
theorem e8ok_2904 : CheckData e8C_2904 e8K_2904 e8P_2904 e8G_2904 e8Ct_2904 e8Kt_2904 e8Q_2904 e8H_2904 := by
  decide +kernel
theorem e8ca_2904 : e8cert.CheckAt ⟨2904, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2904
def e8Ct_2905 : Fin 10 → Mat 10 := ![e8C_4451, e8C_4230, e8C_1762, e8C_1896, e8C_2927, e8C_2894, e8C_4368, e8C_4453, e8C_4432, e8C_1835]
def e8Kt_2905 : Fin 10 → Fin 10 → ℕ := ![e8K_4451, e8K_4230, e8K_1762, e8K_1896, e8K_2927, e8K_2894, e8K_4368, e8K_4453, e8K_4432, e8K_1835]
theorem e8ok_2905 : CheckData e8C_2905 e8K_2905 e8P_2905 e8G_2905 e8Ct_2905 e8Kt_2905 e8Q_2905 e8H_2905 := by
  decide +kernel
theorem e8ca_2905 : e8cert.CheckAt ⟨2905, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2905
def e8Ct_2906 : Fin 10 → Mat 10 := ![e8C_4362, e8C_3331, e8C_4454, e8C_1763, e8C_2928, e8C_2516, e8C_3813, e8C_1762, e8C_3820, e8C_4359]
def e8Kt_2906 : Fin 10 → Fin 10 → ℕ := ![e8K_4362, e8K_3331, e8K_4454, e8K_1763, e8K_2928, e8K_2516, e8K_3813, e8K_1762, e8K_3820, e8K_4359]
theorem e8ok_2906 : CheckData e8C_2906 e8K_2906 e8P_2906 e8G_2906 e8Ct_2906 e8Kt_2906 e8Q_2906 e8H_2906 := by
  decide +kernel
theorem e8ca_2906 : e8cert.CheckAt ⟨2906, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2906
def e8Ct_2907 : Fin 10 → Mat 10 := ![e8C_4455, e8C_3336, e8C_4441, e8C_1766, e8C_2610, e8C_3893, e8C_4118, e8C_2911, e8C_1767, e8C_2815]
def e8Kt_2907 : Fin 10 → Fin 10 → ℕ := ![e8K_4455, e8K_3336, e8K_4441, e8K_1766, e8K_2610, e8K_3893, e8K_4118, e8K_2911, e8K_1767, e8K_2815]
theorem e8ok_2907 : CheckData e8C_2907 e8K_2907 e8P_2907 e8G_2907 e8Ct_2907 e8Kt_2907 e8Q_2907 e8H_2907 := by
  decide +kernel
theorem e8ca_2907 : e8cert.CheckAt ⟨2907, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2907
def e8Ct_2908 : Fin 10 → Mat 10 := ![e8C_1767, e8C_3136, e8C_4456, e8C_2567, e8C_3847, e8C_4235, e8C_3212, e8C_1772, e8C_4455, e8C_2816]
def e8Kt_2908 : Fin 10 → Fin 10 → ℕ := ![e8K_1767, e8K_3136, e8K_4456, e8K_2567, e8K_3847, e8K_4235, e8K_3212, e8K_1772, e8K_4455, e8K_2816]
theorem e8ok_2908 : CheckData e8C_2908 e8K_2908 e8P_2908 e8G_2908 e8Ct_2908 e8Kt_2908 e8Q_2908 e8H_2908 := by
  decide +kernel
theorem e8ca_2908 : e8cert.CheckAt ⟨2908, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2908
def e8Ct_2909 : Fin 10 → Mat 10 := ![e8C_4456, e8C_4237, e8C_1767, e8C_1897, e8C_2611, e8C_3894, e8C_4457, e8C_1773, e8C_4441, e8C_1841]
def e8Kt_2909 : Fin 10 → Fin 10 → ℕ := ![e8K_4456, e8K_4237, e8K_1767, e8K_1897, e8K_2611, e8K_3894, e8K_4457, e8K_1773, e8K_4441, e8K_1841]
theorem e8ok_2909 : CheckData e8C_2909 e8K_2909 e8P_2909 e8G_2909 e8Ct_2909 e8Kt_2909 e8Q_2909 e8H_2909 := by
  decide +kernel
theorem e8ca_2909 : e8cert.CheckAt ⟨2909, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2909
def e8Ct_2910 : Fin 10 → Mat 10 := ![e8C_3212, e8C_3340, e8C_3981, e8C_1768, e8C_2609, e8C_3892, e8C_1767, e8C_2920, e8C_4037, e8C_3215]
def e8Kt_2910 : Fin 10 → Fin 10 → ℕ := ![e8K_3212, e8K_3340, e8K_3981, e8K_1768, e8K_2609, e8K_3892, e8K_1767, e8K_2920, e8K_4037, e8K_3215]
theorem e8ok_2910 : CheckData e8C_2910 e8K_2910 e8P_2910 e8G_2910 e8Ct_2910 e8Kt_2910 e8Q_2910 e8H_2910 := by
  decide +kernel
theorem e8ca_2910 : e8cert.CheckAt ⟨2910, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2910
def e8Ct_2911 : Fin 10 → Mat 10 := ![e8C_4458, e8C_3343, e8C_4447, e8C_1769, e8C_2612, e8C_3895, e8C_2602, e8C_1770, e8C_2907, e8C_2818]
def e8Kt_2911 : Fin 10 → Fin 10 → ℕ := ![e8K_4458, e8K_3343, e8K_4447, e8K_1769, e8K_2612, e8K_3895, e8K_2602, e8K_1770, e8K_2907, e8K_2818]
theorem e8ok_2911 : CheckData e8C_2911 e8K_2911 e8P_2911 e8G_2911 e8Ct_2911 e8Kt_2911 e8Q_2911 e8H_2911 := by
  decide +kernel
theorem e8ca_2911 : e8cert.CheckAt ⟨2911, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2911
def e8Ct_2912 : Fin 10 → Mat 10 := ![e8C_1770, e8C_3607, e8C_4459, e8C_2583, e8C_3866, e8C_4245, e8C_3608, e8C_4458, e8C_1772, e8C_2819]
def e8Kt_2912 : Fin 10 → Fin 10 → ℕ := ![e8K_1770, e8K_3607, e8K_4459, e8K_2583, e8K_3866, e8K_4245, e8K_3608, e8K_4458, e8K_1772, e8K_2819]
theorem e8ok_2912 : CheckData e8C_2912 e8K_2912 e8P_2912 e8G_2912 e8Ct_2912 e8Kt_2912 e8Q_2912 e8H_2912 := by
  decide +kernel
theorem e8ca_2912 : e8cert.CheckAt ⟨2912, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2912
def e8Ct_2913 : Fin 10 → Mat 10 := ![e8C_4459, e8C_4247, e8C_1770, e8C_1898, e8C_2613, e8C_3896, e8C_4460, e8C_4447, e8C_1773, e8C_1844]
def e8Kt_2913 : Fin 10 → Fin 10 → ℕ := ![e8K_4459, e8K_4247, e8K_1770, e8K_1898, e8K_2613, e8K_3896, e8K_4460, e8K_4447, e8K_1773, e8K_1844]
theorem e8ok_2913 : CheckData e8C_2913 e8K_2913 e8P_2913 e8G_2913 e8Ct_2913 e8Kt_2913 e8Q_2913 e8H_2913 := by
  decide +kernel
theorem e8ca_2913 : e8cert.CheckAt ⟨2913, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2913
def e8Ct_2914 : Fin 10 → Mat 10 := ![e8C_3608, e8C_3346, e8C_4461, e8C_1771, e8C_2517, e8C_3890, e8C_1770, e8C_3615, e8C_1774, e8C_3612]
def e8Kt_2914 : Fin 10 → Fin 10 → ℕ := ![e8K_3608, e8K_3346, e8K_4461, e8K_1771, e8K_2517, e8K_3890, e8K_1770, e8K_3615, e8K_1774, e8K_3612]
theorem e8ok_2914 : CheckData e8C_2914 e8K_2914 e8P_2914 e8G_2914 e8Ct_2914 e8Kt_2914 e8Q_2914 e8H_2914 := by
  decide +kernel
theorem e8ca_2914 : e8cert.CheckAt ⟨2914, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2914
def e8Ct_2915 : Fin 10 → Mat 10 := ![e8C_2082, e8C_1772, e8C_4462, e8C_3310, e8C_4463, e8C_4254, e8C_3606, e8C_3136, e8C_3607, e8C_2821]
def e8Kt_2915 : Fin 10 → Fin 10 → ℕ := ![e8K_2082, e8K_1772, e8K_4462, e8K_3310, e8K_4463, e8K_4254, e8K_3606, e8K_3136, e8K_3607, e8K_2821]
theorem e8ok_2915 : CheckData e8C_2915 e8K_2915 e8P_2915 e8G_2915 e8Ct_2915 e8Kt_2915 e8Q_2915 e8H_2915 := by
  decide +kernel
theorem e8ca_2915 : e8cert.CheckAt ⟨2915, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2915
def e8Ct_2916 : Fin 10 → Mat 10 := ![e8C_1773, e8C_4464, e8C_1772, e8C_3010, e8C_3497, e8C_4026, e8C_4465, e8C_4456, e8C_4459, e8C_1846]
def e8Kt_2916 : Fin 10 → Fin 10 → ℕ := ![e8K_1773, e8K_4464, e8K_1772, e8K_3010, e8K_3497, e8K_4026, e8K_4465, e8K_4456, e8K_4459, e8K_1846]
theorem e8ok_2916 : CheckData e8C_2916 e8K_2916 e8P_2916 e8G_2916 e8Ct_2916 e8Kt_2916 e8Q_2916 e8H_2916 := by
  decide +kernel
theorem e8ca_2916 : e8cert.CheckAt ⟨2916, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2916
def e8Ct_2917 : Fin 10 → Mat 10 := ![e8C_1774, e8C_3606, e8C_4466, e8C_2601, e8C_3673, e8C_4255, e8C_1772, e8C_3811, e8C_3608, e8C_3609]
def e8Kt_2917 : Fin 10 → Fin 10 → ℕ := ![e8K_1774, e8K_3606, e8K_4466, e8K_2601, e8K_3673, e8K_4255, e8K_1772, e8K_3811, e8K_3608, e8K_3609]
theorem e8ok_2917 : CheckData e8C_2917 e8K_2917 e8P_2917 e8G_2917 e8Ct_2917 e8Kt_2917 e8Q_2917 e8H_2917 := by
  decide +kernel
theorem e8ca_2917 : e8cert.CheckAt ⟨2917, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2917
def e8Ct_2918 : Fin 10 → Mat 10 := ![e8C_4465, e8C_4258, e8C_2919, e8C_3012, e8C_2615, e8C_3898, e8C_1773, e8C_4467, e8C_4460, e8C_2983]
def e8Kt_2918 : Fin 10 → Fin 10 → ℕ := ![e8K_4465, e8K_4258, e8K_2919, e8K_3012, e8K_2615, e8K_3898, e8K_1773, e8K_4467, e8K_4460, e8K_2983]
theorem e8ok_2918 : CheckData e8C_2918 e8K_2918 e8P_2918 e8G_2918 e8Ct_2918 e8Kt_2918 e8Q_2918 e8H_2918 := by
  decide +kernel
theorem e8ca_2918 : e8cert.CheckAt ⟨2918, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2918
def e8Ct_2919 : Fin 10 → Mat 10 := ![e8C_4466, e8C_4468, e8C_1774, e8C_2921, e8C_2608, e8C_3891, e8C_2918, e8C_4469, e8C_4461, e8C_4470]
def e8Kt_2919 : Fin 10 → Fin 10 → ℕ := ![e8K_4466, e8K_4468, e8K_1774, e8K_2921, e8K_2608, e8K_3891, e8K_2918, e8K_4469, e8K_4461, e8K_4470]
theorem e8ok_2919 : CheckData e8C_2919 e8K_2919 e8P_2919 e8G_2919 e8Ct_2919 e8Kt_2919 e8Q_2919 e8H_2919 := by
  decide +kernel
theorem e8ca_2919 : e8cert.CheckAt ⟨2919, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2919
def e8Ct_2920 : Fin 10 → Mat 10 := ![e8C_3811, e8C_3355, e8C_4152, e8C_1776, e8C_2478, e8C_3889, e8C_2910, e8C_1774, e8C_3815, e8C_3813]
def e8Kt_2920 : Fin 10 → Fin 10 → ℕ := ![e8K_3811, e8K_3355, e8K_4152, e8K_1776, e8K_2478, e8K_3889, e8K_2910, e8K_1774, e8K_3815, e8K_3813]
theorem e8ok_2920 : CheckData e8C_2920 e8K_2920 e8P_2920 e8G_2920 e8Ct_2920 e8Kt_2920 e8Q_2920 e8H_2920 := by
  decide +kernel
theorem e8ca_2920 : e8cert.CheckAt ⟨2920, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2920
def e8Ct_2921 : Fin 10 → Mat 10 := ![e8C_3968, e8C_4292, e8C_2919, e8C_1775, e8C_2550, e8C_3963, e8C_3012, e8C_4099, e8C_4053, e8C_3006]
def e8Kt_2921 : Fin 10 → Fin 10 → ℕ := ![e8K_3968, e8K_4292, e8K_2919, e8K_1775, e8K_2550, e8K_3963, e8K_3012, e8K_4099, e8K_4053, e8K_3006]
theorem e8ok_2921 : CheckData e8C_2921 e8K_2921 e8P_2921 e8G_2921 e8Ct_2921 e8Kt_2921 e8Q_2921 e8H_2921 := by
  decide +kernel
theorem e8ca_2921 : e8cert.CheckAt ⟨2921, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2921
def e8Ct_2922 : Fin 10 → Mat 10 := ![e8C_4471, e8C_3361, e8C_4413, e8C_1778, e8C_2463, e8C_2632, e8C_2902, e8C_4043, e8C_3964, e8C_2827]
def e8Kt_2922 : Fin 10 → Fin 10 → ℕ := ![e8K_4471, e8K_3361, e8K_4413, e8K_1778, e8K_2463, e8K_2632, e8K_2902, e8K_4043, e8K_3964, e8K_2827]
theorem e8ok_2922 : CheckData e8C_2922 e8K_2922 e8P_2922 e8G_2922 e8Ct_2922 e8Kt_2922 e8Q_2922 e8H_2922 := by
  decide +kernel
theorem e8ca_2922 : e8cert.CheckAt ⟨2922, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2922
def e8Ct_2923 : Fin 10 → Mat 10 := ![e8C_1780, e8C_4354, e8C_3489, e8C_2542, e8C_2370, e8C_4270, e8C_2904, e8C_3634, e8C_3839, e8C_2830]
def e8Kt_2923 : Fin 10 → Fin 10 → ℕ := ![e8K_1780, e8K_4354, e8K_3489, e8K_2542, e8K_2370, e8K_4270, e8K_2904, e8K_3634, e8K_3839, e8K_2830]
theorem e8ok_2923 : CheckData e8C_2923 e8K_2923 e8P_2923 e8G_2923 e8Ct_2923 e8Kt_2923 e8Q_2923 e8H_2923 := by
  decide +kernel
theorem e8ca_2923 : e8cert.CheckAt ⟨2923, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2923
def e8Ct_2924 : Fin 10 → Mat 10 := ![e8C_3981, e8C_3385, e8C_4415, e8C_1785, e8C_2929, e8C_2902, e8C_2628, e8C_4422, e8C_4001, e8C_2866]
def e8Kt_2924 : Fin 10 → Fin 10 → ℕ := ![e8K_3981, e8K_3385, e8K_4415, e8K_1785, e8K_2929, e8K_2902, e8K_2628, e8K_4422, e8K_4001, e8K_2866]
theorem e8ok_2924 : CheckData e8C_2924 e8K_2924 e8P_2924 e8G_2924 e8Ct_2924 e8Kt_2924 e8Q_2924 e8H_2924 := by
  decide +kernel
theorem e8ca_2924 : e8cert.CheckAt ⟨2924, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2924
def e8Ct_2925 : Fin 10 → Mat 10 := ![e8C_3933, e8C_3387, e8C_4433, e8C_1787, e8C_2640, e8C_2903, e8C_4044, e8C_3975, e8C_1788, e8C_2868]
def e8Kt_2925 : Fin 10 → Fin 10 → ℕ := ![e8K_3933, e8K_3387, e8K_4433, e8K_1787, e8K_2640, e8K_2903, e8K_4044, e8K_3975, e8K_1788, e8K_2868]
theorem e8ok_2925 : CheckData e8C_2925 e8K_2925 e8P_2925 e8G_2925 e8Ct_2925 e8Kt_2925 e8Q_2925 e8H_2925 := by
  decide +kernel
theorem e8ca_2925 : e8cert.CheckAt ⟨2925, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2925
def e8Ct_2926 : Fin 10 → Mat 10 := ![e8C_1788, e8C_3185, e8C_3946, e8C_2424, e8C_3855, e8C_3184, e8C_3543, e8C_3905, e8C_3933, e8C_2869]
def e8Kt_2926 : Fin 10 → Fin 10 → ℕ := ![e8K_1788, e8K_3185, e8K_3946, e8K_2424, e8K_3855, e8K_3184, e8K_3543, e8K_3905, e8K_3933, e8K_2869]
theorem e8ok_2926 : CheckData e8C_2926 e8K_2926 e8P_2926 e8G_2926 e8Ct_2926 e8Kt_2926 e8Q_2926 e8H_2926 := by
  decide +kernel
theorem e8ca_2926 : e8cert.CheckAt ⟨2926, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2926
def e8Ct_2927 : Fin 10 → Mat 10 := ![e8C_3946, e8C_4283, e8C_1788, e8C_1902, e8C_2641, e8C_2905, e8C_4141, e8C_4472, e8C_4433, e8C_1870]
def e8Kt_2927 : Fin 10 → Fin 10 → ℕ := ![e8K_3946, e8K_4283, e8K_1788, e8K_1902, e8K_2641, e8K_2905, e8K_4141, e8K_4472, e8K_4433, e8K_1870]
theorem e8ok_2927 : CheckData e8C_2927 e8K_2927 e8P_2927 e8G_2927 e8Ct_2927 e8Kt_2927 e8Q_2927 e8H_2927 := by
  decide +kernel
theorem e8ca_2927 : e8cert.CheckAt ⟨2927, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2927
def e8Ct_2928 : Fin 10 → Mat 10 := ![e8C_3905, e8C_3391, e8C_4473, e8C_1789, e8C_2513, e8C_2906, e8C_3988, e8C_1788, e8C_3960, e8C_4422]
def e8Kt_2928 : Fin 10 → Fin 10 → ℕ := ![e8K_3905, e8K_3391, e8K_4473, e8K_1789, e8K_2513, e8K_2906, e8K_3988, e8K_1788, e8K_3960, e8K_4422]
theorem e8ok_2928 : CheckData e8C_2928 e8K_2928 e8P_2928 e8G_2928 e8Ct_2928 e8Kt_2928 e8Q_2928 e8H_2928 := by
  decide +kernel
theorem e8ca_2928 : e8cert.CheckAt ⟨2928, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2928
def e8Ct_2929 : Fin 10 → Mat 10 := ![e8C_3927, e8C_3401, e8C_4417, e8C_1793, e8C_2625, e8C_2463, e8C_2924, e8C_4039, e8C_3961, e8C_2884]
def e8Kt_2929 : Fin 10 → Fin 10 → ℕ := ![e8K_3927, e8K_3401, e8K_4417, e8K_1793, e8K_2625, e8K_2463, e8K_2924, e8K_4039, e8K_3961, e8K_2884]
theorem e8ok_2929 : CheckData e8C_2929 e8K_2929 e8P_2929 e8G_2929 e8Ct_2929 e8Kt_2929 e8Q_2929 e8H_2929 := by
  decide +kernel
theorem e8ca_2929 : e8cert.CheckAt ⟨2929, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2929
def e8Ct_2930 : Fin 10 → Mat 10 := ![e8C_2787, e8C_4164, e8C_1811, e8C_4132, e8C_4403, e8C_2939, e8C_2933, e8C_1801, e8C_4474, e8C_4475]
def e8Kt_2930 : Fin 10 → Fin 10 → ℕ := ![e8K_2787, e8K_4164, e8K_1811, e8K_4132, e8K_4403, e8K_2939, e8K_2933, e8K_1801, e8K_4474, e8K_4475]
theorem e8ok_2930 : CheckData e8C_2930 e8K_2930 e8P_2930 e8G_2930 e8Ct_2930 e8Kt_2930 e8Q_2930 e8H_2930 := by
  decide +kernel
theorem e8ca_2930 : e8cert.CheckAt ⟨2930, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2930
def e8Ct_2931 : Fin 10 → Mat 10 := ![e8C_2788, e8C_4165, e8C_1812, e8C_4113, e8C_4398, e8C_2940, e8C_1803, e8C_4476, e8C_1801, e8C_4477]
def e8Kt_2931 : Fin 10 → Fin 10 → ℕ := ![e8K_2788, e8K_4165, e8K_1812, e8K_4113, e8K_4398, e8K_2940, e8K_1803, e8K_4476, e8K_1801, e8K_4477]
theorem e8ok_2931 : CheckData e8C_2931 e8K_2931 e8P_2931 e8G_2931 e8Ct_2931 e8Kt_2931 e8Q_2931 e8H_2931 := by
  decide +kernel
theorem e8ca_2931 : e8cert.CheckAt ⟨2931, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2931
def e8Ct_2932 : Fin 10 → Mat 10 := ![e8C_2789, e8C_4166, e8C_2953, e8C_4131, e8C_3659, e8C_2941, e8C_2938, e8C_3662, e8C_4477, e8C_1801]
def e8Kt_2932 : Fin 10 → Fin 10 → ℕ := ![e8K_2789, e8K_4166, e8K_2953, e8K_4131, e8K_3659, e8K_2941, e8K_2938, e8K_3662, e8K_4477, e8K_1801]
theorem e8ok_2932 : CheckData e8C_2932 e8K_2932 e8P_2932 e8G_2932 e8Ct_2932 e8Kt_2932 e8Q_2932 e8H_2932 := by
  decide +kernel
theorem e8ca_2932 : e8cert.CheckAt ⟨2932, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2932
def e8Ct_2933 : Fin 10 → Mat 10 := ![e8C_2790, e8C_4167, e8C_1814, e8C_4094, e8C_4394, e8C_2945, e8C_1802, e8C_2930, e8C_4478, e8C_4479]
def e8Kt_2933 : Fin 10 → Fin 10 → ℕ := ![e8K_2790, e8K_4167, e8K_1814, e8K_4094, e8K_4394, e8K_2945, e8K_1802, e8K_2930, e8K_4478, e8K_4479]
theorem e8ok_2933 : CheckData e8C_2933 e8K_2933 e8P_2933 e8G_2933 e8Ct_2933 e8Kt_2933 e8Q_2933 e8H_2933 := by
  decide +kernel
theorem e8ca_2933 : e8cert.CheckAt ⟨2933, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2933
def e8Ct_2934 : Fin 10 → Mat 10 := ![e8C_2791, e8C_4168, e8C_1815, e8C_4084, e8C_4392, e8C_1809, e8C_4480, e8C_2936, e8C_1802, e8C_4481]
def e8Kt_2934 : Fin 10 → Fin 10 → ℕ := ![e8K_2791, e8K_4168, e8K_1815, e8K_4084, e8K_4392, e8K_1809, e8K_4480, e8K_2936, e8K_1802, e8K_4481]
theorem e8ok_2934 : CheckData e8C_2934 e8K_2934 e8P_2934 e8G_2934 e8Ct_2934 e8Kt_2934 e8Q_2934 e8H_2934 := by
  decide +kernel
theorem e8ca_2934 : e8cert.CheckAt ⟨2934, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2934
def e8Ct_2935 : Fin 10 → Mat 10 := ![e8C_2792, e8C_4169, e8C_2958, e8C_4093, e8C_3909, e8C_2430, e8C_4482, e8C_1804, e8C_4481, e8C_1802]
def e8Kt_2935 : Fin 10 → Fin 10 → ℕ := ![e8K_2792, e8K_4169, e8K_2958, e8K_4093, e8K_3909, e8K_2430, e8K_4482, e8K_1804, e8K_4481, e8K_1802]
theorem e8ok_2935 : CheckData e8C_2935 e8K_2935 e8P_2935 e8G_2935 e8Ct_2935 e8Kt_2935 e8Q_2935 e8H_2935 := by
  decide +kernel
theorem e8ca_2935 : e8cert.CheckAt ⟨2935, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2935
def e8Ct_2936 : Fin 10 → Mat 10 := ![e8C_2793, e8C_4170, e8C_1817, e8C_4103, e8C_4397, e8C_1810, e8C_2962, e8C_1803, e8C_2934, e8C_4483]
def e8Kt_2936 : Fin 10 → Fin 10 → ℕ := ![e8K_2793, e8K_4170, e8K_1817, e8K_4103, e8K_4397, e8K_1810, e8K_2962, e8K_1803, e8K_2934, e8K_4483]
theorem e8ok_2936 : CheckData e8C_2936 e8K_2936 e8P_2936 e8G_2936 e8Ct_2936 e8Kt_2936 e8Q_2936 e8H_2936 := by
  decide +kernel
theorem e8ca_2936 : e8cert.CheckAt ⟨2936, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2936
def e8Ct_2937 : Fin 10 → Mat 10 := ![e8C_2794, e8C_4171, e8C_2961, e8C_4112, e8C_3913, e8C_2434, e8C_4484, e8C_4483, e8C_1804, e8C_1803]
def e8Kt_2937 : Fin 10 → Fin 10 → ℕ := ![e8K_2794, e8K_4171, e8K_2961, e8K_4112, e8K_3913, e8K_2434, e8K_4484, e8K_4483, e8K_1804, e8K_1803]
theorem e8ok_2937 : CheckData e8C_2937 e8K_2937 e8P_2937 e8G_2937 e8Ct_2937 e8Kt_2937 e8Q_2937 e8H_2937 := by
  decide +kernel
theorem e8ca_2937 : e8cert.CheckAt ⟨2937, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2937
def e8Ct_2938 : Fin 10 → Mat 10 := ![e8C_2795, e8C_4173, e8C_4485, e8C_4130, e8C_3918, e8C_2436, e8C_1804, e8C_4486, e8C_4484, e8C_2932]
def e8Kt_2938 : Fin 10 → Fin 10 → ℕ := ![e8K_2795, e8K_4173, e8K_4485, e8K_4130, e8K_3918, e8K_2436, e8K_1804, e8K_4486, e8K_4484, e8K_2932]
theorem e8ok_2938 : CheckData e8C_2938 e8K_2938 e8P_2938 e8G_2938 e8Ct_2938 e8Kt_2938 e8Q_2938 e8H_2938 := by
  decide +kernel
theorem e8ca_2938 : e8cert.CheckAt ⟨2938, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2938
def e8Ct_2939 : Fin 10 → Mat 10 := ![e8C_2796, e8C_4174, e8C_1822, e8C_4069, e8C_4386, e8C_2942, e8C_2930, e8C_1805, e8C_4487, e8C_4488]
def e8Kt_2939 : Fin 10 → Fin 10 → ℕ := ![e8K_2796, e8K_4174, e8K_1822, e8K_4069, e8K_4386, e8K_2942, e8K_2930, e8K_1805, e8K_4487, e8K_4488]
theorem e8ok_2939 : CheckData e8C_2939 e8K_2939 e8P_2939 e8G_2939 e8Ct_2939 e8Kt_2939 e8Q_2939 e8H_2939 := by
  decide +kernel
theorem e8ca_2939 : e8cert.CheckAt ⟨2939, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2939
def e8Ct_2940 : Fin 10 → Mat 10 := ![e8C_2797, e8C_4175, e8C_1823, e8C_4059, e8C_4384, e8C_1807, e8C_2931, e8C_4489, e8C_1805, e8C_4490]
def e8Kt_2940 : Fin 10 → Fin 10 → ℕ := ![e8K_2797, e8K_4175, e8K_1823, e8K_4059, e8K_4384, e8K_1807, e8K_2931, e8K_4489, e8K_1805, e8K_4490]
theorem e8ok_2940 : CheckData e8C_2940 e8K_2940 e8P_2940 e8G_2940 e8Ct_2940 e8Kt_2940 e8Q_2940 e8H_2940 := by
  decide +kernel
theorem e8ca_2940 : e8cert.CheckAt ⟨2940, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2940
def e8Ct_2941 : Fin 10 → Mat 10 := ![e8C_2798, e8C_4176, e8C_2965, e8C_4068, e8C_3929, e8C_2423, e8C_2932, e8C_4491, e8C_4490, e8C_1805]
def e8Kt_2941 : Fin 10 → Fin 10 → ℕ := ![e8K_2798, e8K_4176, e8K_2965, e8K_4068, e8K_3929, e8K_2423, e8K_2932, e8K_4491, e8K_4490, e8K_1805]
theorem e8ok_2941 : CheckData e8C_2941 e8K_2941 e8P_2941 e8G_2941 e8Ct_2941 e8Kt_2941 e8Q_2941 e8H_2941 := by
  decide +kernel
theorem e8ca_2941 : e8cert.CheckAt ⟨2941, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2941
def e8Ct_2942 : Fin 10 → Mat 10 := ![e8C_2799, e8C_4177, e8C_1825, e8C_4050, e8C_4382, e8C_1806, e8C_2945, e8C_2939, e8C_4492, e8C_4493]
def e8Kt_2942 : Fin 10 → Fin 10 → ℕ := ![e8K_2799, e8K_4177, e8K_1825, e8K_4050, e8K_4382, e8K_1806, e8K_2945, e8K_2939, e8K_4492, e8K_4493]
theorem e8ok_2942 : CheckData e8C_2942 e8K_2942 e8P_2942 e8G_2942 e8Ct_2942 e8Kt_2942 e8Q_2942 e8H_2942 := by
  decide +kernel
theorem e8ca_2942 : e8cert.CheckAt ⟨2942, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2942
def e8Ct_2943 : Fin 10 → Mat 10 := ![e8C_2800, e8C_4178, e8C_1826, e8C_4046, e8C_2835, e8C_4494, e8C_2946, e8C_2944, e8C_1806, e8C_3935]
def e8Kt_2943 : Fin 10 → Fin 10 → ℕ := ![e8K_2800, e8K_4178, e8K_1826, e8K_4046, e8K_2835, e8K_4494, e8K_2946, e8K_2944, e8K_1806, e8K_3935]
theorem e8ok_2943 : CheckData e8C_2943 e8K_2943 e8P_2943 e8G_2943 e8Ct_2943 e8Kt_2943 e8Q_2943 e8H_2943 := by
  decide +kernel
theorem e8ca_2943 : e8cert.CheckAt ⟨2943, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2943
def e8Ct_2944 : Fin 10 → Mat 10 := ![e8C_2801, e8C_4179, e8C_1827, e8C_4055, e8C_2837, e8C_2958, e8C_2948, e8C_1807, e8C_2943, e8C_3938]
def e8Kt_2944 : Fin 10 → Fin 10 → ℕ := ![e8K_2801, e8K_4179, e8K_1827, e8K_4055, e8K_2837, e8K_2958, e8K_2948, e8K_1807, e8K_2943, e8K_3938]
theorem e8ok_2944 : CheckData e8C_2944 e8K_2944 e8P_2944 e8G_2944 e8Ct_2944 e8Kt_2944 e8Q_2944 e8H_2944 := by
  decide +kernel
theorem e8ca_2944 : e8cert.CheckAt ⟨2944, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2944
def e8Ct_2945 : Fin 10 → Mat 10 := ![e8C_2802, e8C_4180, e8C_1828, e8C_3013, e8C_2991, e8C_1808, e8C_2933, e8C_2942, e8C_2985, e8C_2997]
def e8Kt_2945 : Fin 10 → Fin 10 → ℕ := ![e8K_2802, e8K_4180, e8K_1828, e8K_3013, e8K_2991, e8K_1808, e8K_2933, e8K_2942, e8K_2985, e8K_2997]
theorem e8ok_2945 : CheckData e8C_2945 e8K_2945 e8P_2945 e8G_2945 e8Ct_2945 e8Kt_2945 e8Q_2945 e8H_2945 := by
  decide +kernel
theorem e8ca_2945 : e8cert.CheckAt ⟨2945, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2945
def e8Ct_2946 : Fin 10 → Mat 10 := ![e8C_2803, e8C_4181, e8C_1829, e8C_4074, e8C_2842, e8C_4495, e8C_2947, e8C_2943, e8C_1808, e8C_3944]
def e8Kt_2946 : Fin 10 → Fin 10 → ℕ := ![e8K_2803, e8K_4181, e8K_1829, e8K_4074, e8K_2842, e8K_4495, e8K_2947, e8K_2943, e8K_1808, e8K_3944]
theorem e8ok_2946 : CheckData e8C_2946 e8K_2946 e8P_2946 e8G_2946 e8Ct_2946 e8Kt_2946 e8Q_2946 e8H_2946 := by
  decide +kernel
theorem e8ca_2946 : e8cert.CheckAt ⟨2946, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2946
def e8Ct_2947 : Fin 10 → Mat 10 := ![e8C_2804, e8C_4182, e8C_1830, e8C_4080, e8C_2844, e8C_2961, e8C_1809, e8C_2948, e8C_2946, e8C_3947]
def e8Kt_2947 : Fin 10 → Fin 10 → ℕ := ![e8K_2804, e8K_4182, e8K_1830, e8K_4080, e8K_2844, e8K_2961, e8K_1809, e8K_2948, e8K_2946, e8K_3947]
theorem e8ok_2947 : CheckData e8C_2947 e8K_2947 e8P_2947 e8G_2947 e8Ct_2947 e8Kt_2947 e8Q_2947 e8H_2947 := by
  decide +kernel
theorem e8ca_2947 : e8cert.CheckAt ⟨2947, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2947
def e8Ct_2948 : Fin 10 → Mat 10 := ![e8C_2805, e8C_4183, e8C_1820, e8C_3009, e8C_2848, e8C_1819, e8C_1810, e8C_2944, e8C_2947, e8C_3010]
def e8Kt_2948 : Fin 10 → Fin 10 → ℕ := ![e8K_2805, e8K_4183, e8K_1820, e8K_3009, e8K_2848, e8K_1819, e8K_1810, e8K_2944, e8K_2947, e8K_3010]
theorem e8ok_2948 : CheckData e8C_2948 e8K_2948 e8P_2948 e8G_2948 e8Ct_2948 e8Kt_2948 e8Q_2948 e8H_2948 := by
  decide +kernel
theorem e8ca_2948 : e8cert.CheckAt ⟨2948, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2948
def e8Ct_2949 : Fin 10 → Mat 10 := ![e8C_1831, e8C_2677, e8C_4474, e8C_1831, e8C_2968, e8C_2963, e8C_2955, e8C_2951, e8C_1811, e8C_2968]
def e8Kt_2949 : Fin 10 → Fin 10 → ℕ := ![e8K_1831, e8K_2677, e8K_4474, e8K_1831, e8K_2968, e8K_2963, e8K_2955, e8K_2951, e8K_1811, e8K_2968]
theorem e8ok_2949 : CheckData e8C_2949 e8K_2949 e8P_2949 e8G_2949 e8Ct_2949 e8Kt_2949 e8Q_2949 e8H_2949 := by
  decide +kernel
theorem e8ca_2949 : e8cert.CheckAt ⟨2949, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2949

theorem e8chunk58 : ∀ (i : ℕ) (h : i < 5739), 2900 ≤ i → i < 2950 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2900, e8ca_2901, e8ca_2902, e8ca_2903, e8ca_2904, e8ca_2905, e8ca_2906, e8ca_2907, e8ca_2908, e8ca_2909, e8ca_2910, e8ca_2911, e8ca_2912, e8ca_2913, e8ca_2914, e8ca_2915, e8ca_2916, e8ca_2917, e8ca_2918, e8ca_2919, e8ca_2920, e8ca_2921, e8ca_2922, e8ca_2923, e8ca_2924, e8ca_2925, e8ca_2926, e8ca_2927, e8ca_2928, e8ca_2929, e8ca_2930, e8ca_2931, e8ca_2932, e8ca_2933, e8ca_2934, e8ca_2935, e8ca_2936, e8ca_2937, e8ca_2938, e8ca_2939, e8ca_2940, e8ca_2941, e8ca_2942, e8ca_2943, e8ca_2944, e8ca_2945, e8ca_2946, e8ca_2947, e8ca_2948, e8ca_2949]

end QuiverMutation.COQ3
