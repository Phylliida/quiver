import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2800–2849 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2800 : Fin 10 → Mat 10 := ![e8C_1704, e8C_4328, e8C_2943, e8C_2519, e8C_2153, e8C_4351, e8C_2803, e8C_2801, e8C_1685, e8C_3534]
def e8Kt_2800 : Fin 10 → Fin 10 → ℕ := ![e8K_1704, e8K_4328, e8K_2943, e8K_2519, e8K_2153, e8K_4351, e8K_2803, e8K_2801, e8K_1685, e8K_3534]
theorem e8ok_2800 : CheckData e8C_2800 e8K_2800 e8P_2800 e8G_2800 e8Ct_2800 e8Kt_2800 e8Q_2800 e8H_2800 := by
  decide +kernel
theorem e8ca_2800 : e8cert.CheckAt ⟨2800, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2800
def e8Ct_2801 : Fin 10 → Mat 10 := ![e8C_1706, e8C_4329, e8C_2944, e8C_2527, e8C_2154, e8C_3003, e8C_2805, e8C_1686, e8C_2800, e8C_3537]
def e8Kt_2801 : Fin 10 → Fin 10 → ℕ := ![e8K_1706, e8K_4329, e8K_2944, e8K_2527, e8K_2154, e8K_3003, e8K_2805, e8K_1686, e8K_2800, e8K_3537]
theorem e8ok_2801 : CheckData e8C_2801 e8K_2801 e8P_2801 e8G_2801 e8Ct_2801 e8Kt_2801 e8Q_2801 e8H_2801 := by
  decide +kernel
theorem e8ca_2801 : e8cert.CheckAt ⟨2801, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2801
def e8Ct_2802 : Fin 10 → Mat 10 := ![e8C_1709, e8C_4330, e8C_2945, e8C_2550, e8C_2615, e8C_1687, e8C_2790, e8C_2799, e8C_3012, e8C_4154]
def e8Kt_2802 : Fin 10 → Fin 10 → ℕ := ![e8K_1709, e8K_4330, e8K_2945, e8K_2550, e8K_2615, e8K_1687, e8K_2790, e8K_2799, e8K_3012, e8K_4154]
theorem e8ok_2802 : CheckData e8C_2802 e8K_2802 e8P_2802 e8G_2802 e8Ct_2802 e8Kt_2802 e8Q_2802 e8H_2802 := by
  decide +kernel
theorem e8ca_2802 : e8cert.CheckAt ⟨2802, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2802
def e8Ct_2803 : Fin 10 → Mat 10 := ![e8C_1710, e8C_4331, e8C_2946, e8C_2545, e8C_2156, e8C_4352, e8C_2804, e8C_2800, e8C_1687, e8C_3545]
def e8Kt_2803 : Fin 10 → Fin 10 → ℕ := ![e8K_1710, e8K_4331, e8K_2946, e8K_2545, e8K_2156, e8K_4352, e8K_2804, e8K_2800, e8K_1687, e8K_3545]
theorem e8ok_2803 : CheckData e8C_2803 e8K_2803 e8P_2803 e8G_2803 e8Ct_2803 e8Kt_2803 e8Q_2803 e8H_2803 := by
  decide +kernel
theorem e8ca_2803 : e8cert.CheckAt ⟨2803, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2803
def e8Ct_2804 : Fin 10 → Mat 10 := ![e8C_1712, e8C_4332, e8C_2947, e8C_2552, e8C_2157, e8C_3004, e8C_1688, e8C_2805, e8C_2803, e8C_3548]
def e8Kt_2804 : Fin 10 → Fin 10 → ℕ := ![e8K_1712, e8K_4332, e8K_2947, e8K_2552, e8K_2157, e8K_3004, e8K_1688, e8K_2805, e8K_2803, e8K_3548]
theorem e8ok_2804 : CheckData e8C_2804 e8K_2804 e8P_2804 e8G_2804 e8Ct_2804 e8Kt_2804 e8Q_2804 e8H_2804 := by
  decide +kernel
theorem e8ca_2804 : e8cert.CheckAt ⟨2804, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2804
def e8Ct_2805 : Fin 10 → Mat 10 := ![e8C_1715, e8C_4333, e8C_2948, e8C_2457, e8C_2158, e8C_1886, e8C_1689, e8C_2801, e8C_2804, e8C_3554]
def e8Kt_2805 : Fin 10 → Fin 10 → ℕ := ![e8K_1715, e8K_4333, e8K_2948, e8K_2457, e8K_2158, e8K_1886, e8K_1689, e8K_2801, e8K_2804, e8K_3554]
theorem e8ok_2805 : CheckData e8C_2805 e8K_2805 e8P_2805 e8G_2805 e8Ct_2805 e8Kt_2805 e8Q_2805 e8H_2805 := by
  decide +kernel
theorem e8ca_2805 : e8cert.CheckAt ⟨2805, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2805
def e8Ct_2806 : Fin 10 → Mat 10 := ![e8C_4334, e8C_3120, e8C_1831, e8C_1758, e8C_2865, e8C_2826, e8C_2812, e8C_2808, e8C_1690, e8C_4353]
def e8Kt_2806 : Fin 10 → Fin 10 → ℕ := ![e8K_4334, e8K_3120, e8K_1831, e8K_1758, e8K_2865, e8K_2826, e8K_2812, e8K_2808, e8K_1690, e8K_4353]
theorem e8ok_2806 : CheckData e8C_2806 e8K_2806 e8P_2806 e8G_2806 e8Ct_2806 e8Kt_2806 e8Q_2806 e8H_2806 := by
  decide +kernel
theorem e8ca_2806 : e8cert.CheckAt ⟨2806, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2806
def e8Ct_2807 : Fin 10 → Mat 10 := ![e8C_3634, e8C_3121, e8C_2967, e8C_2902, e8C_2866, e8C_2827, e8C_2813, e8C_2811, e8C_4354, e8C_1690]
def e8Kt_2807 : Fin 10 → Fin 10 → ℕ := ![e8K_3634, e8K_3121, e8K_2967, e8K_2902, e8K_2866, e8K_2827, e8K_2813, e8K_2811, e8K_4354, e8K_1690]
theorem e8ok_2807 : CheckData e8C_2807 e8K_2807 e8P_2807 e8G_2807 e8Ct_2807 e8Kt_2807 e8Q_2807 e8H_2807 := by
  decide +kernel
theorem e8ca_2807 : e8cert.CheckAt ⟨2807, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2807
def e8Ct_2808 : Fin 10 → Mat 10 := ![e8C_4335, e8C_3122, e8C_1833, e8C_1760, e8C_2867, e8C_2828, e8C_1887, e8C_1691, e8C_2806, e8C_4132]
def e8Kt_2808 : Fin 10 → Fin 10 → ℕ := ![e8K_4335, e8K_3122, e8K_1833, e8K_1760, e8K_2867, e8K_2828, e8K_1887, e8K_1691, e8K_2806, e8K_4132]
theorem e8ok_2808 : CheckData e8C_2808 e8K_2808 e8P_2808 e8G_2808 e8Ct_2808 e8Kt_2808 e8Q_2808 e8H_2808 := by
  decide +kernel
theorem e8ca_2808 : e8cert.CheckAt ⟨2808, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2808
def e8Ct_2809 : Fin 10 → Mat 10 := ![e8C_4355, e8C_3123, e8C_2969, e8C_2903, e8C_2868, e8C_2829, e8C_2820, e8C_4356, e8C_1692, e8C_1691]
def e8Kt_2809 : Fin 10 → Fin 10 → ℕ := ![e8K_4355, e8K_3123, e8K_2969, e8K_2903, e8K_2868, e8K_2829, e8K_2820, e8K_4356, e8K_1692, e8K_1691]
theorem e8ok_2809 : CheckData e8C_2809 e8K_2809 e8P_2809 e8G_2809 e8Ct_2809 e8Kt_2809 e8Q_2809 e8H_2809 := by
  decide +kernel
theorem e8ca_2809 : e8cert.CheckAt ⟨2809, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2809
def e8Ct_2810 : Fin 10 → Mat 10 := ![e8C_1692, e8C_4357, e8C_2970, e8C_2904, e8C_3155, e8C_2830, e8C_4344, e8C_3632, e8C_4355, e8C_2789]
def e8Kt_2810 : Fin 10 → Fin 10 → ℕ := ![e8K_1692, e8K_4357, e8K_2970, e8K_2904, e8K_3155, e8K_2830, e8K_4344, e8K_3632, e8K_4355, e8K_2789]
theorem e8ok_2810 : CheckData e8C_2810 e8K_2810 e8P_2810 e8G_2810 e8Ct_2810 e8Kt_2810 e8Q_2810 e8H_2810 := by
  decide +kernel
theorem e8ca_2810 : e8cert.CheckAt ⟨2810, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2810
def e8Ct_2811 : Fin 10 → Mat 10 := ![e8C_3632, e8C_3125, e8C_4358, e8C_4359, e8C_2870, e8C_2831, e8C_2825, e8C_1692, e8C_4360, e8C_2807]
def e8Kt_2811 : Fin 10 → Fin 10 → ℕ := ![e8K_3632, e8K_3125, e8K_4358, e8K_4359, e8K_2870, e8K_2831, e8K_2825, e8K_1692, e8K_4360, e8K_2807]
theorem e8ok_2811 : CheckData e8C_2811 e8K_2811 e8P_2811 e8G_2811 e8Ct_2811 e8Kt_2811 e8Q_2811 e8H_2811 := by
  decide +kernel
theorem e8ca_2811 : e8cert.CheckAt ⟨2811, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2811
def e8Ct_2812 : Fin 10 → Mat 10 := ![e8C_4337, e8C_3126, e8C_1837, e8C_1764, e8C_2871, e8C_1901, e8C_2814, e8C_2806, e8C_1693, e8C_4361]
def e8Kt_2812 : Fin 10 → Fin 10 → ℕ := ![e8K_4337, e8K_3126, e8K_1837, e8K_1764, e8K_2871, e8K_1901, e8K_2814, e8K_2806, e8K_1693, e8K_4361]
theorem e8ok_2812 : CheckData e8C_2812 e8K_2812 e8P_2812 e8G_2812 e8Ct_2812 e8Kt_2812 e8Q_2812 e8H_2812 := by
  decide +kernel
theorem e8ca_2812 : e8cert.CheckAt ⟨2812, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2812
def e8Ct_2813 : Fin 10 → Mat 10 := ![e8C_4362, e8C_3127, e8C_2973, e8C_2639, e8C_2872, e8C_2636, e8C_2817, e8C_2807, e8C_4363, e8C_1693]
def e8Kt_2813 : Fin 10 → Fin 10 → ℕ := ![e8K_4362, e8K_3127, e8K_2973, e8K_2639, e8K_2872, e8K_2636, e8K_2817, e8K_2807, e8K_4363, e8K_1693]
theorem e8ok_2813 : CheckData e8C_2813 e8K_2813 e8P_2813 e8G_2813 e8Ct_2813 e8Kt_2813 e8Q_2813 e8H_2813 := by
  decide +kernel
theorem e8ca_2813 : e8cert.CheckAt ⟨2813, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2813
def e8Ct_2814 : Fin 10 → Mat 10 := ![e8C_4339, e8C_3128, e8C_1839, e8C_1765, e8C_2873, e8C_1889, e8C_1694, e8C_1887, e8C_2812, e8C_4113]
def e8Kt_2814 : Fin 10 → Fin 10 → ℕ := ![e8K_4339, e8K_3128, e8K_1839, e8K_1765, e8K_2873, e8K_1889, e8K_1694, e8K_1887, e8K_2812, e8K_4113]
theorem e8ok_2814 : CheckData e8C_2814 e8K_2814 e8P_2814 e8G_2814 e8Ct_2814 e8Kt_2814 e8Q_2814 e8H_2814 := by
  decide +kernel
theorem e8ca_2814 : e8cert.CheckAt ⟨2814, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2814
def e8Ct_2815 : Fin 10 → Mat 10 := ![e8C_4364, e8C_3129, e8C_2974, e8C_2907, e8C_2874, e8C_2845, e8C_4365, e8C_2818, e8C_1695, e8C_1694]
def e8Kt_2815 : Fin 10 → Fin 10 → ℕ := ![e8K_4364, e8K_3129, e8K_2974, e8K_2907, e8K_2874, e8K_2845, e8K_4365, e8K_2818, e8K_1695, e8K_1694]
theorem e8ok_2815 : CheckData e8C_2815 e8K_2815 e8P_2815 e8G_2815 e8Ct_2815 e8Kt_2815 e8Q_2815 e8H_2815 := by
  decide +kernel
theorem e8ca_2815 : e8cert.CheckAt ⟨2815, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2815
def e8Ct_2816 : Fin 10 → Mat 10 := ![e8C_1695, e8C_1961, e8C_2975, e8C_2908, e8C_3590, e8C_3552, e8C_1962, e8C_1698, e8C_4364, e8C_2792]
def e8Kt_2816 : Fin 10 → Fin 10 → ℕ := ![e8K_1695, e8K_1961, e8K_2975, e8K_2908, e8K_3590, e8K_3552, e8K_1962, e8K_1698, e8K_4364, e8K_2792]
theorem e8ok_2816 : CheckData e8C_2816 e8K_2816 e8P_2816 e8G_2816 e8Ct_2816 e8Kt_2816 e8Q_2816 e8H_2816 := by
  decide +kernel
theorem e8ca_2816 : e8cert.CheckAt ⟨2816, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2816
def e8Ct_2817 : Fin 10 → Mat 10 := ![e8C_1962, e8C_3131, e8C_3125, e8C_3215, e8C_2875, e8C_2847, e8C_1695, e8C_2825, e8C_3186, e8C_2813]
def e8Kt_2817 : Fin 10 → Fin 10 → ℕ := ![e8K_1962, e8K_3131, e8K_3125, e8K_3215, e8K_2875, e8K_2847, e8K_1695, e8K_2825, e8K_3186, e8K_2813]
theorem e8ok_2817 : CheckData e8C_2817 e8K_2817 e8P_2817 e8G_2817 e8Ct_2817 e8Kt_2817 e8Q_2817 e8H_2817 := by
  decide +kernel
theorem e8ca_2817 : e8cert.CheckAt ⟨2817, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2817
def e8Ct_2818 : Fin 10 → Mat 10 := ![e8C_4366, e8C_3132, e8C_2978, e8C_2911, e8C_2876, e8C_2849, e8C_4131, e8C_1697, e8C_2815, e8C_1696]
def e8Kt_2818 : Fin 10 → Fin 10 → ℕ := ![e8K_4366, e8K_3132, e8K_2978, e8K_2911, e8K_2876, e8K_2849, e8K_4131, e8K_1697, e8K_2815, e8K_1696]
theorem e8ok_2818 : CheckData e8C_2818 e8K_2818 e8P_2818 e8G_2818 e8Ct_2818 e8Kt_2818 e8Q_2818 e8H_2818 := by
  decide +kernel
theorem e8ca_2818 : e8cert.CheckAt ⟨2818, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2818
def e8Ct_2819 : Fin 10 → Mat 10 := ![e8C_1697, e8C_3562, e8C_2979, e8C_2912, e8C_3600, e8C_3558, e8C_3563, e8C_4366, e8C_1698, e8C_2794]
def e8Kt_2819 : Fin 10 → Fin 10 → ℕ := ![e8K_1697, e8K_3562, e8K_2979, e8K_2912, e8K_3600, e8K_3558, e8K_3563, e8K_4366, e8K_1698, e8K_2794]
theorem e8ok_2819 : CheckData e8C_2819 e8K_2819 e8P_2819 e8G_2819 e8Ct_2819 e8Kt_2819 e8Q_2819 e8H_2819 := by
  decide +kernel
theorem e8ca_2819 : e8cert.CheckAt ⟨2819, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2819
def e8Ct_2820 : Fin 10 → Mat 10 := ![e8C_3563, e8C_3134, e8C_4367, e8C_3612, e8C_2877, e8C_2851, e8C_1697, e8C_3737, e8C_1699, e8C_2809]
def e8Kt_2820 : Fin 10 → Fin 10 → ℕ := ![e8K_3563, e8K_3134, e8K_4367, e8K_3612, e8K_2877, e8K_2851, e8K_1697, e8K_3737, e8K_1699, e8K_2809]
theorem e8ok_2820 : CheckData e8C_2820 e8K_2820 e8P_2820 e8G_2820 e8Ct_2820 e8Kt_2820 e8Q_2820 e8H_2820 := by
  decide +kernel
theorem e8ca_2820 : e8cert.CheckAt ⟨2820, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2820
def e8Ct_2821 : Fin 10 → Mat 10 := ![e8C_1961, e8C_1698, e8C_3092, e8C_2915, e8C_2915, e8C_3562, e8C_1698, e8C_1961, e8C_3562, e8C_3092]
def e8Kt_2821 : Fin 10 → Fin 10 → ℕ := ![e8K_1961, e8K_1698, e8K_3092, e8K_2915, e8K_2915, e8K_3562, e8K_1698, e8K_1961, e8K_3562, e8K_3092]
theorem e8ok_2821 : CheckData e8C_2821 e8K_2821 e8P_2821 e8G_2821 e8Ct_2821 e8Kt_2821 e8Q_2821 e8H_2821 := by
  decide +kernel
theorem e8ca_2821 : e8cert.CheckAt ⟨2821, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2821
def e8Ct_2822 : Fin 10 → Mat 10 := ![e8C_1699, e8C_1698, e8C_4344, e8C_3609, e8C_3609, e8C_3563, e8C_1698, e8C_1699, e8C_3563, e8C_4344]
def e8Kt_2822 : Fin 10 → Fin 10 → ℕ := ![e8K_1699, e8K_1698, e8K_4344, e8K_3609, e8K_3609, e8K_3563, e8K_1698, e8K_1699, e8K_3563, e8K_4344]
theorem e8ok_2822 : CheckData e8C_2822 e8K_2822 e8P_2822 e8G_2822 e8Ct_2822 e8Kt_2822 e8Q_2822 e8H_2822 := by
  decide +kernel
theorem e8ca_2822 : e8cert.CheckAt ⟨2822, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2822
def e8Ct_2823 : Fin 10 → Mat 10 := ![e8C_4344, e8C_3635, e8C_1699, e8C_4368, e8C_2878, e8C_2853, e8C_1847, e8C_3632, e8C_4367, e8C_1835]
def e8Kt_2823 : Fin 10 → Fin 10 → ℕ := ![e8K_4344, e8K_3635, e8K_1699, e8K_4368, e8K_2878, e8K_2853, e8K_1847, e8K_3632, e8K_4367, e8K_1835]
theorem e8ok_2823 : CheckData e8C_2823 e8K_2823 e8P_2823 e8G_2823 e8Ct_2823 e8Kt_2823 e8Q_2823 e8H_2823 := by
  decide +kernel
theorem e8ca_2823 : e8cert.CheckAt ⟨2823, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2823
def e8Ct_2824 : Fin 10 → Mat 10 := ![e8C_3609, e8C_3138, e8C_4368, e8C_1699, e8C_2607, e8C_2854, e8C_1774, e8C_3813, e8C_3612, e8C_1762]
def e8Kt_2824 : Fin 10 → Fin 10 → ℕ := ![e8K_3609, e8K_3138, e8K_4368, e8K_1699, e8K_2607, e8K_2854, e8K_1774, e8K_3813, e8K_3612, e8K_1762]
theorem e8ok_2824 : CheckData e8C_2824 e8K_2824 e8P_2824 e8G_2824 e8Ct_2824 e8Kt_2824 e8Q_2824 e8H_2824 := by
  decide +kernel
theorem e8ca_2824 : e8cert.CheckAt ⟨2824, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2824
def e8Ct_2825 : Fin 10 → Mat 10 := ![e8C_1699, e8C_2817, e8C_2811, e8C_2879, e8C_2879, e8C_2855, e8C_2817, e8C_1699, e8C_2855, e8C_2811]
def e8Kt_2825 : Fin 10 → Fin 10 → ℕ := ![e8K_1699, e8K_2817, e8K_2811, e8K_2879, e8K_2879, e8K_2855, e8K_2817, e8K_1699, e8K_2855, e8K_2811]
theorem e8ok_2825 : CheckData e8C_2825 e8K_2825 e8P_2825 e8G_2825 e8Ct_2825 e8Kt_2825 e8Q_2825 e8H_2825 := by
  decide +kernel
theorem e8ca_2825 : e8cert.CheckAt ⟨2825, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2825
def e8Ct_2826 : Fin 10 → Mat 10 := ![e8C_4345, e8C_3139, e8C_1850, e8C_1777, e8C_1896, e8C_2832, e8C_2806, e8C_2828, e8C_1700, e8C_4369]
def e8Kt_2826 : Fin 10 → Fin 10 → ℕ := ![e8K_4345, e8K_3139, e8K_1850, e8K_1777, e8K_1896, e8K_2832, e8K_2806, e8K_2828, e8K_1700, e8K_4369]
theorem e8ok_2826 : CheckData e8C_2826 e8K_2826 e8P_2826 e8G_2826 e8Ct_2826 e8Kt_2826 e8Q_2826 e8H_2826 := by
  decide +kernel
theorem e8ca_2826 : e8cert.CheckAt ⟨2826, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2826
def e8Ct_2827 : Fin 10 → Mat 10 := ![e8C_4370, e8C_3140, e8C_2986, e8C_2922, e8C_2895, e8C_2833, e8C_2807, e8C_2831, e8C_4371, e8C_1700]
def e8Kt_2827 : Fin 10 → Fin 10 → ℕ := ![e8K_4370, e8K_3140, e8K_2986, e8K_2922, e8K_2895, e8K_2833, e8K_2807, e8K_2831, e8K_4371, e8K_1700]
theorem e8ok_2827 : CheckData e8C_2827 e8K_2827 e8P_2827 e8G_2827 e8Ct_2827 e8Kt_2827 e8Q_2827 e8H_2827 := by
  decide +kernel
theorem e8ca_2827 : e8cert.CheckAt ⟨2827, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2827
def e8Ct_2828 : Fin 10 → Mat 10 := ![e8C_4347, e8C_3141, e8C_1852, e8C_1779, e8C_1902, e8C_1888, e8C_2808, e8C_1701, e8C_2826, e8C_4094]
def e8Kt_2828 : Fin 10 → Fin 10 → ℕ := ![e8K_4347, e8K_3141, e8K_1852, e8K_1779, e8K_1902, e8K_1888, e8K_2808, e8K_1701, e8K_2826, e8K_4094]
theorem e8ok_2828 : CheckData e8C_2828 e8K_2828 e8P_2828 e8G_2828 e8Ct_2828 e8Kt_2828 e8Q_2828 e8H_2828 := by
  decide +kernel
theorem e8ca_2828 : e8cert.CheckAt ⟨2828, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2828
def e8Ct_2829 : Fin 10 → Mat 10 := ![e8C_4372, e8C_3142, e8C_2987, e8C_2646, e8C_2645, e8C_2838, e8C_2809, e8C_4373, e8C_1702, e8C_1701]
def e8Kt_2829 : Fin 10 → Fin 10 → ℕ := ![e8K_4372, e8K_3142, e8K_2987, e8K_2646, e8K_2645, e8K_2838, e8K_2809, e8K_4373, e8K_1702, e8K_1701]
theorem e8ok_2829 : CheckData e8C_2829 e8K_2829 e8P_2829 e8G_2829 e8Ct_2829 e8Kt_2829 e8Q_2829 e8H_2829 := by
  decide +kernel
theorem e8ca_2829 : e8cert.CheckAt ⟨2829, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2829
def e8Ct_2830 : Fin 10 → Mat 10 := ![e8C_1702, e8C_4374, e8C_2988, e8C_2923, e8C_3630, e8C_3541, e8C_2810, e8C_4375, e8C_4372, e8C_2798]
def e8Kt_2830 : Fin 10 → Fin 10 → ℕ := ![e8K_1702, e8K_4374, e8K_2988, e8K_2923, e8K_3630, e8K_3541, e8K_2810, e8K_4375, e8K_4372, e8K_2798]
theorem e8ok_2830 : CheckData e8C_2830 e8K_2830 e8P_2830 e8G_2830 e8Ct_2830 e8Kt_2830 e8Q_2830 e8H_2830 := by
  decide +kernel
theorem e8ca_2830 : e8cert.CheckAt ⟨2830, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2830
def e8Ct_2831 : Fin 10 → Mat 10 := ![e8C_4375, e8C_3144, e8C_4376, e8C_4043, e8C_2896, e8C_2840, e8C_2811, e8C_1702, e8C_4377, e8C_2827]
def e8Kt_2831 : Fin 10 → Fin 10 → ℕ := ![e8K_4375, e8K_3144, e8K_4376, e8K_4043, e8K_2896, e8K_2840, e8K_2811, e8K_1702, e8K_4377, e8K_2827]
theorem e8ok_2831 : CheckData e8C_2831 e8K_2831 e8P_2831 e8G_2831 e8Ct_2831 e8Kt_2831 e8Q_2831 e8H_2831 := by
  decide +kernel
theorem e8ca_2831 : e8cert.CheckAt ⟨2831, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2831
def e8Ct_2832 : Fin 10 → Mat 10 := ![e8C_4349, e8C_3145, e8C_1856, e8C_1781, e8C_1898, e8C_2834, e8C_1901, e8C_2826, e8C_1703, e8C_4378]
def e8Kt_2832 : Fin 10 → Fin 10 → ℕ := ![e8K_4349, e8K_3145, e8K_1856, e8K_1781, e8K_1898, e8K_2834, e8K_1901, e8K_2826, e8K_1703, e8K_4378]
theorem e8ok_2832 : CheckData e8C_2832 e8K_2832 e8P_2832 e8G_2832 e8Ct_2832 e8Kt_2832 e8Q_2832 e8H_2832 := by
  decide +kernel
theorem e8ca_2832 : e8cert.CheckAt ⟨2832, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2832
def e8Ct_2833 : Fin 10 → Mat 10 := ![e8C_4379, e8C_3146, e8C_2990, e8C_2632, e8C_2631, e8C_2836, e8C_2636, e8C_2827, e8C_4380, e8C_1703]
def e8Kt_2833 : Fin 10 → Fin 10 → ℕ := ![e8K_4379, e8K_3146, e8K_2990, e8K_2632, e8K_2631, e8K_2836, e8K_2636, e8K_2827, e8K_4380, e8K_1703]
theorem e8ok_2833 : CheckData e8C_2833 e8K_2833 e8P_2833 e8G_2833 e8Ct_2833 e8Kt_2833 e8Q_2833 e8H_2833 := by
  decide +kernel
theorem e8ca_2833 : e8cert.CheckAt ⟨2833, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2833
def e8Ct_2834 : Fin 10 → Mat 10 := ![e8C_4351, e8C_3147, e8C_1858, e8C_1782, e8C_1894, e8C_1704, e8C_2841, e8C_1888, e8C_2832, e8C_4084]
def e8Kt_2834 : Fin 10 → Fin 10 → ℕ := ![e8K_4351, e8K_3147, e8K_1858, e8K_1782, e8K_1894, e8K_1704, e8K_2841, e8K_1888, e8K_2832, e8K_4084]
theorem e8ok_2834 : CheckData e8C_2834 e8K_2834 e8P_2834 e8G_2834 e8Ct_2834 e8Kt_2834 e8Q_2834 e8H_2834 := by
  decide +kernel
theorem e8ca_2834 : e8cert.CheckAt ⟨2834, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2834
def e8Ct_2835 : Fin 10 → Mat 10 := ![e8C_3641, e8C_3148, e8C_2943, e8C_2418, e8C_2153, e8C_4381, e8C_2842, e8C_2837, e8C_1705, e8C_1704]
def e8Kt_2835 : Fin 10 → Fin 10 → ℕ := ![e8K_3641, e8K_3148, e8K_2943, e8K_2418, e8K_2153, e8K_4381, e8K_2842, e8K_2837, e8K_1705, e8K_1704]
theorem e8ok_2835 : CheckData e8C_2835 e8K_2835 e8P_2835 e8G_2835 e8Ct_2835 e8Kt_2835 e8Q_2835 e8H_2835 := by
  decide +kernel
theorem e8ca_2835 : e8cert.CheckAt ⟨2835, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2835
def e8Ct_2836 : Fin 10 → Mat 10 := ![e8C_3645, e8C_3150, e8C_4382, e8C_3931, e8C_2152, e8C_1705, e8C_2843, e8C_2840, e8C_4383, e8C_2833]
def e8Kt_2836 : Fin 10 → Fin 10 → ℕ := ![e8K_3645, e8K_3150, e8K_4382, e8K_3931, e8K_2152, e8K_1705, e8K_2843, e8K_2840, e8K_4383, e8K_2833]
theorem e8ok_2836 : CheckData e8C_2836 e8K_2836 e8P_2836 e8G_2836 e8Ct_2836 e8Kt_2836 e8Q_2836 e8H_2836 := by
  decide +kernel
theorem e8ca_2836 : e8cert.CheckAt ⟨2836, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2836
def e8Ct_2837 : Fin 10 → Mat 10 := ![e8C_3650, e8C_3151, e8C_2944, e8C_2420, e8C_2154, e8C_4093, e8C_2848, e8C_1707, e8C_2835, e8C_1706]
def e8Kt_2837 : Fin 10 → Fin 10 → ℕ := ![e8K_3650, e8K_3151, e8K_2944, e8K_2420, e8K_2154, e8K_4093, e8K_2848, e8K_1707, e8K_2835, e8K_1706]
theorem e8ok_2837 : CheckData e8C_2837 e8K_2837 e8P_2837 e8G_2837 e8Ct_2837 e8Kt_2837 e8Q_2837 e8H_2837 := by
  decide +kernel
theorem e8ca_2837 : e8cert.CheckAt ⟨2837, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2837
def e8Ct_2838 : Fin 10 → Mat 10 := ![e8C_3654, e8C_3153, e8C_4384, e8C_3922, e8C_2150, e8C_1707, e8C_2851, e8C_4385, e8C_1708, e8C_2829]
def e8Kt_2838 : Fin 10 → Fin 10 → ℕ := ![e8K_3654, e8K_3153, e8K_4384, e8K_3922, e8K_2150, e8K_1707, e8K_2851, e8K_4385, e8K_1708, e8K_2829]
theorem e8ok_2838 : CheckData e8C_2838 e8K_2838 e8P_2838 e8G_2838 e8Ct_2838 e8Kt_2838 e8Q_2838 e8H_2838 := by
  decide +kernel
theorem e8ca_2838 : e8cert.CheckAt ⟨2838, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2838
def e8Ct_2839 : Fin 10 → Mat 10 := ![e8C_3661, e8C_4272, e8C_1708, e8C_3923, e8C_2151, e8C_1805, e8C_2853, e8C_4386, e8C_4384, e8C_1854]
def e8Kt_2839 : Fin 10 → Fin 10 → ℕ := ![e8K_3661, e8K_4272, e8K_1708, e8K_3923, e8K_2151, e8K_1805, e8K_2853, e8K_4386, e8K_4384, e8K_1854]
theorem e8ok_2839 : CheckData e8C_2839 e8K_2839 e8P_2839 e8G_2839 e8Ct_2839 e8Kt_2839 e8Q_2839 e8H_2839 := by
  decide +kernel
theorem e8ca_2839 : e8cert.CheckAt ⟨2839, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2839
def e8Ct_2840 : Fin 10 → Mat 10 := ![e8C_3662, e8C_3157, e8C_4387, e8C_4388, e8C_2149, e8C_2836, e8C_2855, e8C_1708, e8C_4389, e8C_2831]
def e8Kt_2840 : Fin 10 → Fin 10 → ℕ := ![e8K_3662, e8K_3157, e8K_4387, e8K_4388, e8K_2149, e8K_2836, e8K_2855, e8K_1708, e8K_4389, e8K_2831]
theorem e8ok_2840 : CheckData e8C_2840 e8K_2840 e8P_2840 e8G_2840 e8Ct_2840 e8Kt_2840 e8Q_2840 e8H_2840 := by
  decide +kernel
theorem e8ca_2840 : e8cert.CheckAt ⟨2840, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2840
def e8Ct_2841 : Fin 10 → Mat 10 := ![e8C_4352, e8C_3159, e8C_1859, e8C_1783, e8C_1895, e8C_1710, e8C_1889, e8C_2834, e8C_1901, e8C_4103]
def e8Kt_2841 : Fin 10 → Fin 10 → ℕ := ![e8K_4352, e8K_3159, e8K_1859, e8K_1783, e8K_1895, e8K_1710, e8K_1889, e8K_2834, e8K_1901, e8K_4103]
theorem e8ok_2841 : CheckData e8C_2841 e8K_2841 e8P_2841 e8G_2841 e8Ct_2841 e8Kt_2841 e8Q_2841 e8H_2841 := by
  decide +kernel
theorem e8ca_2841 : e8cert.CheckAt ⟨2841, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2841
def e8Ct_2842 : Fin 10 → Mat 10 := ![e8C_3675, e8C_3160, e8C_2946, e8C_2425, e8C_2156, e8C_4390, e8C_2844, e8C_2835, e8C_1711, e8C_1710]
def e8Kt_2842 : Fin 10 → Fin 10 → ℕ := ![e8K_3675, e8K_3160, e8K_2946, e8K_2425, e8K_2156, e8K_4390, e8K_2844, e8K_2835, e8K_1711, e8K_1710]
theorem e8ok_2842 : CheckData e8C_2842 e8K_2842 e8P_2842 e8G_2842 e8Ct_2842 e8Kt_2842 e8Q_2842 e8H_2842 := by
  decide +kernel
theorem e8ca_2842 : e8cert.CheckAt ⟨2842, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2842
def e8Ct_2843 : Fin 10 → Mat 10 := ![e8C_3679, e8C_3162, e8C_2991, e8C_2638, e8C_2155, e8C_1711, e8C_2847, e8C_2836, e8C_4391, e8C_2636]
def e8Kt_2843 : Fin 10 → Fin 10 → ℕ := ![e8K_3679, e8K_3162, e8K_2991, e8K_2638, e8K_2155, e8K_1711, e8K_2847, e8K_2836, e8K_4391, e8K_2636]
theorem e8ok_2843 : CheckData e8C_2843 e8K_2843 e8P_2843 e8G_2843 e8Ct_2843 e8Kt_2843 e8Q_2843 e8H_2843 := by
  decide +kernel
theorem e8ca_2843 : e8cert.CheckAt ⟨2843, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2843
def e8Ct_2844 : Fin 10 → Mat 10 := ![e8C_3682, e8C_3163, e8C_2947, e8C_2427, e8C_2157, e8C_4112, e8C_1713, e8C_2848, e8C_2842, e8C_1712]
def e8Kt_2844 : Fin 10 → Fin 10 → ℕ := ![e8K_3682, e8K_3163, e8K_2947, e8K_2427, e8K_2157, e8K_4112, e8K_1713, e8K_2848, e8K_2842, e8K_1712]
theorem e8ok_2844 : CheckData e8C_2844 e8K_2844 e8P_2844 e8G_2844 e8Ct_2844 e8Kt_2844 e8Q_2844 e8H_2844 := by
  decide +kernel
theorem e8ca_2844 : e8cert.CheckAt ⟨2844, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2844
def e8Ct_2845 : Fin 10 → Mat 10 := ![e8C_3686, e8C_3165, e8C_4392, e8C_3893, e8C_2142, e8C_1713, e8C_4393, e8C_2849, e8C_1714, e8C_2815]
def e8Kt_2845 : Fin 10 → Fin 10 → ℕ := ![e8K_3686, e8K_3165, e8K_4392, e8K_3893, e8K_2142, e8K_1713, e8K_4393, e8K_2849, e8K_1714, e8K_2815]
theorem e8ok_2845 : CheckData e8C_2845 e8K_2845 e8P_2845 e8G_2845 e8Ct_2845 e8Kt_2845 e8Q_2845 e8H_2845 := by
  decide +kernel
theorem e8ca_2845 : e8cert.CheckAt ⟨2845, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2845
def e8Ct_2846 : Fin 10 → Mat 10 := ![e8C_3693, e8C_4238, e8C_1714, e8C_3894, e8C_2143, e8C_1802, e8C_4394, e8C_1718, e8C_4392, e8C_1841]
def e8Kt_2846 : Fin 10 → Fin 10 → ℕ := ![e8K_3693, e8K_4238, e8K_1714, e8K_3894, e8K_2143, e8K_1802, e8K_4394, e8K_1718, e8K_4392, e8K_1841]
theorem e8ok_2846 : CheckData e8C_2846 e8K_2846 e8P_2846 e8G_2846 e8Ct_2846 e8Kt_2846 e8Q_2846 e8H_2846 := by
  decide +kernel
theorem e8ca_2846 : e8cert.CheckAt ⟨2846, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2846
def e8Ct_2847 : Fin 10 → Mat 10 := ![e8C_3694, e8C_3169, e8C_4395, e8C_4160, e8C_2141, e8C_2843, e8C_1714, e8C_2855, e8C_4396, e8C_2817]
def e8Kt_2847 : Fin 10 → Fin 10 → ℕ := ![e8K_3694, e8K_3169, e8K_4395, e8K_4160, e8K_2141, e8K_2843, e8K_1714, e8K_2855, e8K_4396, e8K_2817]
theorem e8ok_2847 : CheckData e8C_2847 e8K_2847 e8P_2847 e8G_2847 e8Ct_2847 e8Kt_2847 e8Q_2847 e8H_2847 := by
  decide +kernel
theorem e8ca_2847 : e8cert.CheckAt ⟨2847, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2847
def e8Ct_2848 : Fin 10 → Mat 10 := ![e8C_3705, e8C_3170, e8C_2948, e8C_2431, e8C_2158, e8C_2594, e8C_1716, e8C_2837, e8C_2844, e8C_1715]
def e8Kt_2848 : Fin 10 → Fin 10 → ℕ := ![e8K_3705, e8K_3170, e8K_2948, e8K_2431, e8K_2158, e8K_2594, e8K_1716, e8K_2837, e8K_2844, e8K_1715]
theorem e8ok_2848 : CheckData e8C_2848 e8K_2848 e8P_2848 e8G_2848 e8Ct_2848 e8Kt_2848 e8Q_2848 e8H_2848 := by
  decide +kernel
theorem e8ca_2848 : e8cert.CheckAt ⟨2848, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2848
def e8Ct_2849 : Fin 10 → Mat 10 := ![e8C_3708, e8C_3172, e8C_4397, e8C_3895, e8C_2144, e8C_1716, e8C_4130, e8C_1717, e8C_2845, e8C_2818]
def e8Kt_2849 : Fin 10 → Fin 10 → ℕ := ![e8K_3708, e8K_3172, e8K_4397, e8K_3895, e8K_2144, e8K_1716, e8K_4130, e8K_1717, e8K_2845, e8K_2818]
theorem e8ok_2849 : CheckData e8C_2849 e8K_2849 e8P_2849 e8G_2849 e8Ct_2849 e8Kt_2849 e8Q_2849 e8H_2849 := by
  decide +kernel
theorem e8ca_2849 : e8cert.CheckAt ⟨2849, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2849

theorem e8chunk56 : ∀ (i : ℕ) (h : i < 5739), 2800 ≤ i → i < 2850 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2800, e8ca_2801, e8ca_2802, e8ca_2803, e8ca_2804, e8ca_2805, e8ca_2806, e8ca_2807, e8ca_2808, e8ca_2809, e8ca_2810, e8ca_2811, e8ca_2812, e8ca_2813, e8ca_2814, e8ca_2815, e8ca_2816, e8ca_2817, e8ca_2818, e8ca_2819, e8ca_2820, e8ca_2821, e8ca_2822, e8ca_2823, e8ca_2824, e8ca_2825, e8ca_2826, e8ca_2827, e8ca_2828, e8ca_2829, e8ca_2830, e8ca_2831, e8ca_2832, e8ca_2833, e8ca_2834, e8ca_2835, e8ca_2836, e8ca_2837, e8ca_2838, e8ca_2839, e8ca_2840, e8ca_2841, e8ca_2842, e8ca_2843, e8ca_2844, e8ca_2845, e8ca_2846, e8ca_2847, e8ca_2848, e8ca_2849]

end QuiverMutation.COQ3
