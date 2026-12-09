import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 1900–1949 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_1900 : Fin 10 → Mat 10 := ![e8C_3009, e8C_2769, e8C_1819, e8C_1398, e8C_2501, e8C_1109, e8C_3011, e8C_3007, e8C_3008, e8C_2411]
def e8Kt_1900 : Fin 10 → Fin 10 → ℕ := ![e8K_3009, e8K_2769, e8K_1819, e8K_1398, e8K_2501, e8K_1109, e8K_3011, e8K_3007, e8K_3008, e8K_2411]
theorem e8ok_1900 : CheckData e8C_1900 e8K_1900 e8P_1900 e8G_1900 e8Ct_1900 e8Kt_1900 e8Q_1900 e8H_1900 := by
  decide +kernel
theorem e8ca_1900 : e8cert.CheckAt ⟨1900, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1900
def e8Ct_1901 : Fin 10 → Mat 10 := ![e8C_2841, e8C_2770, e8C_1111, e8C_1110, e8C_1709, e8C_3011, e8C_1109, e8C_2812, e8C_2832, e8C_3012]
def e8Kt_1901 : Fin 10 → Fin 10 → ℕ := ![e8K_2841, e8K_2770, e8K_1111, e8K_1110, e8K_1709, e8K_3011, e8K_1109, e8K_2812, e8K_2832, e8K_3012]
theorem e8ok_1901 : CheckData e8C_1901 e8K_1901 e8P_1901 e8G_1901 e8Ct_1901 e8Kt_1901 e8Q_1901 e8H_1901 := by
  decide +kernel
theorem e8ca_1901 : e8cert.CheckAt ⟨1901, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1901
def e8Ct_1902 : Fin 10 → Mat 10 := ![e8C_1893, e8C_2774, e8C_1114, e8C_1113, e8C_1746, e8C_1896, e8C_3013, e8C_2828, e8C_2885, e8C_2927]
def e8Kt_1902 : Fin 10 → Fin 10 → ℕ := ![e8K_1893, e8K_2774, e8K_1114, e8K_1113, e8K_1746, e8K_1896, e8K_3013, e8K_2828, e8K_2885, e8K_2927]
theorem e8ok_1902 : CheckData e8C_1902 e8K_1902 e8P_1902 e8G_1902 e8Ct_1902 e8Kt_1902 e8Q_1902 e8H_1902 := by
  decide +kernel
theorem e8ca_1902 : e8cert.CheckAt ⟨1902, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1902
def e8Ct_1903 : Fin 10 → Mat 10 := ![e8C_2776, e8C_1322, e8C_1116, e8C_1984, e8C_1911, e8C_1115, e8C_3014, e8C_3015, e8C_3016, e8C_3017]
def e8Kt_1903 : Fin 10 → Fin 10 → ℕ := ![e8K_2776, e8K_1322, e8K_1116, e8K_1984, e8K_1911, e8K_1115, e8K_3014, e8K_3015, e8K_3016, e8K_3017]
theorem e8ok_1903 : CheckData e8C_1903 e8K_1903 e8P_1903 e8G_1903 e8Ct_1903 e8Kt_1903 e8Q_1903 e8H_1903 := by
  decide +kernel
theorem e8ca_1903 : e8cert.CheckAt ⟨1903, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1903
def e8Ct_1904 : Fin 10 → Mat 10 := ![e8C_1677, e8C_1305, e8C_1117, e8C_1971, e8C_1117, e8C_3018, e8C_1115, e8C_3019, e8C_3020, e8C_1945]
def e8Kt_1904 : Fin 10 → Fin 10 → ℕ := ![e8K_1677, e8K_1305, e8K_1117, e8K_1971, e8K_1117, e8K_3018, e8K_1115, e8K_3019, e8K_3020, e8K_1945]
theorem e8ok_1904 : CheckData e8C_1904 e8K_1904 e8P_1904 e8G_1904 e8Ct_1904 e8Kt_1904 e8Q_1904 e8H_1904 := by
  decide +kernel
theorem e8ca_1904 : e8cert.CheckAt ⟨1904, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1904
def e8Ct_1905 : Fin 10 → Mat 10 := ![e8C_1678, e8C_1313, e8C_1118, e8C_1978, e8C_1118, e8C_3015, e8C_3021, e8C_1115, e8C_3022, e8C_1948]
def e8Kt_1905 : Fin 10 → Fin 10 → ℕ := ![e8K_1678, e8K_1313, e8K_1118, e8K_1978, e8K_1118, e8K_3015, e8K_3021, e8K_1115, e8K_3022, e8K_1948]
theorem e8ok_1905 : CheckData e8C_1905 e8K_1905 e8P_1905 e8G_1905 e8Ct_1905 e8Kt_1905 e8Q_1905 e8H_1905 := by
  decide +kernel
theorem e8ca_1905 : e8cert.CheckAt ⟨1905, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1905
def e8Ct_1906 : Fin 10 → Mat 10 := ![e8C_1679, e8C_1318, e8C_1119, e8C_1982, e8C_1119, e8C_3016, e8C_3020, e8C_3023, e8C_1115, e8C_1950]
def e8Kt_1906 : Fin 10 → Fin 10 → ℕ := ![e8K_1679, e8K_1318, e8K_1119, e8K_1982, e8K_1119, e8K_3016, e8K_3020, e8K_3023, e8K_1115, e8K_1950]
theorem e8ok_1906 : CheckData e8C_1906 e8K_1906 e8P_1906 e8G_1906 e8Ct_1906 e8Kt_1906 e8Q_1906 e8H_1906 := by
  decide +kernel
theorem e8ca_1906 : e8cert.CheckAt ⟨1906, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1906
def e8Ct_1907 : Fin 10 → Mat 10 := ![e8C_1116, e8C_1240, e8C_2776, e8C_1986, e8C_1150, e8C_1130, e8C_3024, e8C_3025, e8C_3026, e8C_3027]
def e8Kt_1907 : Fin 10 → Fin 10 → ℕ := ![e8K_1116, e8K_1240, e8K_2776, e8K_1986, e8K_1150, e8K_1130, e8K_3024, e8K_3025, e8K_3026, e8K_3027]
theorem e8ok_1907 : CheckData e8C_1907 e8K_1907 e8P_1907 e8G_1907 e8Ct_1907 e8Kt_1907 e8Q_1907 e8H_1907 := by
  decide +kernel
theorem e8ca_1907 : e8cert.CheckAt ⟨1907, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1907
def e8Ct_1908 : Fin 10 → Mat 10 := ![e8C_3028, e8C_1241, e8C_3014, e8C_1987, e8C_1919, e8C_1912, e8C_1116, e8C_3029, e8C_3030, e8C_3031]
def e8Kt_1908 : Fin 10 → Fin 10 → ℕ := ![e8K_3028, e8K_1241, e8K_3014, e8K_1987, e8K_1919, e8K_1912, e8K_1116, e8K_3029, e8K_3030, e8K_3031]
theorem e8ok_1908 : CheckData e8C_1908 e8K_1908 e8P_1908 e8G_1908 e8Ct_1908 e8Kt_1908 e8Q_1908 e8H_1908 := by
  decide +kernel
theorem e8ca_1908 : e8cert.CheckAt ⟨1908, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1908
def e8Ct_1909 : Fin 10 → Mat 10 := ![e8C_3025, e8C_1242, e8C_3015, e8C_1979, e8C_1920, e8C_1118, e8C_3032, e8C_1116, e8C_3033, e8C_3034]
def e8Kt_1909 : Fin 10 → Fin 10 → ℕ := ![e8K_3025, e8K_1242, e8K_3015, e8K_1979, e8K_1920, e8K_1118, e8K_3032, e8K_1116, e8K_3033, e8K_3034]
theorem e8ok_1909 : CheckData e8C_1909 e8K_1909 e8P_1909 e8G_1909 e8Ct_1909 e8Kt_1909 e8Q_1909 e8H_1909 := by
  decide +kernel
theorem e8ca_1909 : e8cert.CheckAt ⟨1909, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1909
def e8Ct_1910 : Fin 10 → Mat 10 := ![e8C_3026, e8C_1243, e8C_3016, e8C_1983, e8C_1921, e8C_1119, e8C_3030, e8C_3035, e8C_1116, e8C_3036]
def e8Kt_1910 : Fin 10 → Fin 10 → ℕ := ![e8K_3026, e8K_1243, e8K_3016, e8K_1983, e8K_1921, e8K_1119, e8K_3030, e8K_3035, e8K_1116, e8K_3036]
theorem e8ok_1910 : CheckData e8C_1910 e8K_1910 e8P_1910 e8G_1910 e8Ct_1910 e8Kt_1910 e8Q_1910 e8H_1910 := by
  decide +kernel
theorem e8ca_1910 : e8cert.CheckAt ⟨1910, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1910
def e8Ct_1911 : Fin 10 → Mat 10 := ![e8C_3027, e8C_2146, e8C_3037, e8C_1985, e8C_1918, e8C_1903, e8C_3038, e8C_3034, e8C_3036, e8C_1116]
def e8Kt_1911 : Fin 10 → Fin 10 → ℕ := ![e8K_3027, e8K_2146, e8K_3037, e8K_1985, e8K_1918, e8K_1903, e8K_3038, e8K_3034, e8K_3036, e8K_1116]
theorem e8ok_1911 : CheckData e8C_1911 e8K_1911 e8P_1911 e8G_1911 e8Ct_1911 e8Kt_1911 e8Q_1911 e8H_1911 := by
  decide +kernel
theorem e8ca_1911 : e8cert.CheckAt ⟨1911, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1911
def e8Ct_1912 : Fin 10 → Mat 10 := ![e8C_3039, e8C_1245, e8C_3018, e8C_1972, e8C_1928, e8C_1117, e8C_1908, e8C_3040, e8C_3041, e8C_3042]
def e8Kt_1912 : Fin 10 → Fin 10 → ℕ := ![e8K_3039, e8K_1245, e8K_3018, e8K_1972, e8K_1928, e8K_1117, e8K_1908, e8K_3040, e8K_3041, e8K_3042]
theorem e8ok_1912 : CheckData e8C_1912 e8K_1912 e8P_1912 e8G_1912 e8Ct_1912 e8Kt_1912 e8Q_1912 e8H_1912 := by
  decide +kernel
theorem e8ca_1912 : e8cert.CheckAt ⟨1912, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1912
def e8Ct_1913 : Fin 10 → Mat 10 := ![e8C_1943, e8C_1246, e8C_3019, e8C_1968, e8C_1125, e8C_3043, e8C_1915, e8C_1117, e8C_3044, e8C_3019]
def e8Kt_1913 : Fin 10 → Fin 10 → ℕ := ![e8K_1943, e8K_1246, e8K_3019, e8K_1968, e8K_1125, e8K_3043, e8K_1915, e8K_1117, e8K_3044, e8K_3019]
theorem e8ok_1913 : CheckData e8C_1913 e8K_1913 e8P_1913 e8G_1913 e8Ct_1913 e8Kt_1913 e8Q_1913 e8H_1913 := by
  decide +kernel
theorem e8ca_1913 : e8cert.CheckAt ⟨1913, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1913
def e8Ct_1914 : Fin 10 → Mat 10 := ![e8C_1944, e8C_1247, e8C_3020, e8C_1970, e8C_1126, e8C_3041, e8C_1119, e8C_3045, e8C_1117, e8C_3020]
def e8Kt_1914 : Fin 10 → Fin 10 → ℕ := ![e8K_1944, e8K_1247, e8K_3020, e8K_1970, e8K_1126, e8K_3041, e8K_1119, e8K_3045, e8K_1117, e8K_3020]
theorem e8ok_1914 : CheckData e8C_1914 e8K_1914 e8P_1914 e8G_1914 e8Ct_1914 e8Kt_1914 e8Q_1914 e8H_1914 := by
  decide +kernel
theorem e8ca_1914 : e8cert.CheckAt ⟨1914, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1914
def e8Ct_1915 : Fin 10 → Mat 10 := ![e8C_1946, e8C_1248, e8C_3021, e8C_1975, e8C_1127, e8C_3046, e8C_1118, e8C_1913, e8C_3047, e8C_3021]
def e8Kt_1915 : Fin 10 → Fin 10 → ℕ := ![e8K_1946, e8K_1248, e8K_3021, e8K_1975, e8K_1127, e8K_3046, e8K_1118, e8K_1913, e8K_3047, e8K_3021]
theorem e8ok_1915 : CheckData e8C_1915 e8K_1915 e8P_1915 e8G_1915 e8Ct_1915 e8Kt_1915 e8Q_1915 e8H_1915 := by
  decide +kernel
theorem e8ca_1915 : e8cert.CheckAt ⟨1915, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1915
def e8Ct_1916 : Fin 10 → Mat 10 := ![e8C_1947, e8C_1249, e8C_3022, e8C_1977, e8C_1128, e8C_3033, e8C_3048, e8C_1917, e8C_1118, e8C_3022]
def e8Kt_1916 : Fin 10 → Fin 10 → ℕ := ![e8K_1947, e8K_1249, e8K_3022, e8K_1977, e8K_1128, e8K_3033, e8K_3048, e8K_1917, e8K_1118, e8K_3022]
theorem e8ok_1916 : CheckData e8C_1916 e8K_1916 e8P_1916 e8G_1916 e8Ct_1916 e8Kt_1916 e8Q_1916 e8H_1916 := by
  decide +kernel
theorem e8ca_1916 : e8cert.CheckAt ⟨1916, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1916
def e8Ct_1917 : Fin 10 → Mat 10 := ![e8C_1949, e8C_1250, e8C_3023, e8C_1981, e8C_1129, e8C_3035, e8C_3049, e8C_1119, e8C_1916, e8C_3023]
def e8Kt_1917 : Fin 10 → Fin 10 → ℕ := ![e8K_1949, e8K_1250, e8K_3023, e8K_1981, e8K_1129, e8K_3035, e8K_3049, e8K_1119, e8K_1916, e8K_3023]
theorem e8ok_1917 : CheckData e8C_1917 e8K_1917 e8P_1917 e8G_1917 e8Ct_1917 e8Kt_1917 e8Q_1917 e8H_1917 := by
  decide +kernel
theorem e8ca_1917 : e8cert.CheckAt ⟨1917, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1917
def e8Ct_1918 : Fin 10 → Mat 10 := ![e8C_1720, e8C_1339, e8C_1120, e8C_2000, e8C_1120, e8C_1911, e8C_3050, e8C_3051, e8C_3052, e8C_1991]
def e8Kt_1918 : Fin 10 → Fin 10 → ℕ := ![e8K_1720, e8K_1339, e8K_1120, e8K_2000, e8K_1120, e8K_1911, e8K_3050, e8K_3051, e8K_3052, e8K_1991]
theorem e8ok_1918 : CheckData e8C_1918 e8K_1918 e8P_1918 e8G_1918 e8Ct_1918 e8Kt_1918 e8Q_1918 e8H_1918 := by
  decide +kernel
theorem e8ca_1918 : e8cert.CheckAt ⟨1918, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1918
def e8Ct_1919 : Fin 10 → Mat 10 := ![e8C_3053, e8C_1251, e8C_3050, e8C_2001, e8C_1922, e8C_1908, e8C_1120, e8C_3054, e8C_3055, e8C_3056]
def e8Kt_1919 : Fin 10 → Fin 10 → ℕ := ![e8K_3053, e8K_1251, e8K_3050, e8K_2001, e8K_1922, e8K_1908, e8K_1120, e8K_3054, e8K_3055, e8K_3056]
theorem e8ok_1919 : CheckData e8C_1919 e8K_1919 e8P_1919 e8G_1919 e8Ct_1919 e8Kt_1919 e8Q_1919 e8H_1919 := by
  decide +kernel
theorem e8ca_1919 : e8cert.CheckAt ⟨1919, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1919
def e8Ct_1920 : Fin 10 → Mat 10 := ![e8C_1989, e8C_1252, e8C_3051, e8C_1997, e8C_1122, e8C_1909, e8C_3057, e8C_1120, e8C_3058, e8C_3051]
def e8Kt_1920 : Fin 10 → Fin 10 → ℕ := ![e8K_1989, e8K_1252, e8K_3051, e8K_1997, e8K_1122, e8K_1909, e8K_3057, e8K_1120, e8K_3058, e8K_3051]
theorem e8ok_1920 : CheckData e8C_1920 e8K_1920 e8P_1920 e8G_1920 e8Ct_1920 e8Kt_1920 e8Q_1920 e8H_1920 := by
  decide +kernel
theorem e8ca_1920 : e8cert.CheckAt ⟨1920, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1920
def e8Ct_1921 : Fin 10 → Mat 10 := ![e8C_1990, e8C_1253, e8C_3052, e8C_1999, e8C_1123, e8C_1910, e8C_3055, e8C_3059, e8C_1120, e8C_3052]
def e8Kt_1921 : Fin 10 → Fin 10 → ℕ := ![e8K_1990, e8K_1253, e8K_3052, e8K_1999, e8K_1123, e8K_1910, e8K_3055, e8K_3059, e8K_1120, e8K_3052]
theorem e8ok_1921 : CheckData e8C_1921 e8K_1921 e8P_1921 e8G_1921 e8Ct_1921 e8Kt_1921 e8Q_1921 e8H_1921 := by
  decide +kernel
theorem e8ca_1921 : e8cert.CheckAt ⟨1921, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1921
def e8Ct_1922 : Fin 10 → Mat 10 := ![e8C_2002, e8C_1254, e8C_3060, e8C_2005, e8C_1121, e8C_1928, e8C_1919, e8C_3061, e8C_3062, e8C_3060]
def e8Kt_1922 : Fin 10 → Fin 10 → ℕ := ![e8K_2002, e8K_1254, e8K_3060, e8K_2005, e8K_1121, e8K_1928, e8K_1919, e8K_3061, e8K_3062, e8K_3060]
theorem e8ok_1922 : CheckData e8C_1922 e8K_1922 e8P_1922 e8G_1922 e8Ct_1922 e8Kt_1922 e8Q_1922 e8H_1922 := by
  decide +kernel
theorem e8ca_1922 : e8cert.CheckAt ⟨1922, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1922
def e8Ct_1923 : Fin 10 → Mat 10 := ![e8C_1156, e8C_1255, e8C_1923, e8C_1156, e8C_3063, e8C_1929, e8C_1925, e8C_1121, e8C_3064, e8C_1923]
def e8Kt_1923 : Fin 10 → Fin 10 → ℕ := ![e8K_1156, e8K_1255, e8K_1923, e8K_1156, e8K_3063, e8K_1929, e8K_1925, e8K_1121, e8K_3064, e8K_1923]
theorem e8ok_1923 : CheckData e8C_1923 e8K_1923 e8P_1923 e8G_1923 e8Ct_1923 e8Kt_1923 e8Q_1923 e8H_1923 := by
  decide +kernel
theorem e8ca_1923 : e8cert.CheckAt ⟨1923, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1923
def e8Ct_1924 : Fin 10 → Mat 10 := ![e8C_1157, e8C_1256, e8C_1924, e8C_1157, e8C_3062, e8C_1930, e8C_1123, e8C_3065, e8C_1121, e8C_1924]
def e8Kt_1924 : Fin 10 → Fin 10 → ℕ := ![e8K_1157, e8K_1256, e8K_1924, e8K_1157, e8K_3062, e8K_1930, e8K_1123, e8K_3065, e8K_1121, e8K_1924]
theorem e8ok_1924 : CheckData e8C_1924 e8K_1924 e8P_1924 e8G_1924 e8Ct_1924 e8Kt_1924 e8Q_1924 e8H_1924 := by
  decide +kernel
theorem e8ca_1924 : e8cert.CheckAt ⟨1924, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1924
def e8Ct_1925 : Fin 10 → Mat 10 := ![e8C_1158, e8C_1257, e8C_1925, e8C_1158, e8C_3066, e8C_1934, e8C_1122, e8C_1923, e8C_3067, e8C_1925]
def e8Kt_1925 : Fin 10 → Fin 10 → ℕ := ![e8K_1158, e8K_1257, e8K_1925, e8K_1158, e8K_3066, e8K_1934, e8K_1122, e8K_1923, e8K_3067, e8K_1925]
theorem e8ok_1925 : CheckData e8C_1925 e8K_1925 e8P_1925 e8G_1925 e8Ct_1925 e8Kt_1925 e8Q_1925 e8H_1925 := by
  decide +kernel
theorem e8ca_1925 : e8cert.CheckAt ⟨1925, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1925
def e8Ct_1926 : Fin 10 → Mat 10 := ![e8C_1159, e8C_1258, e8C_1926, e8C_1159, e8C_3058, e8C_1128, e8C_3068, e8C_1927, e8C_1122, e8C_1926]
def e8Kt_1926 : Fin 10 → Fin 10 → ℕ := ![e8K_1159, e8K_1258, e8K_1926, e8K_1159, e8K_3058, e8K_1128, e8K_3068, e8K_1927, e8K_1122, e8K_1926]
theorem e8ok_1926 : CheckData e8C_1926 e8K_1926 e8P_1926 e8G_1926 e8Ct_1926 e8Kt_1926 e8Q_1926 e8H_1926 := by
  decide +kernel
theorem e8ca_1926 : e8cert.CheckAt ⟨1926, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1926
def e8Ct_1927 : Fin 10 → Mat 10 := ![e8C_1160, e8C_1259, e8C_1927, e8C_1160, e8C_3059, e8C_1129, e8C_3069, e8C_1123, e8C_1926, e8C_1927]
def e8Kt_1927 : Fin 10 → Fin 10 → ℕ := ![e8K_1160, e8K_1259, e8K_1927, e8K_1160, e8K_3059, e8K_1129, e8K_3069, e8K_1123, e8K_1926, e8K_1927]
theorem e8ok_1927 : CheckData e8C_1927 e8K_1927 e8P_1927 e8G_1927 e8Ct_1927 e8Kt_1927 e8Q_1927 e8H_1927 := by
  decide +kernel
theorem e8ca_1927 : e8cert.CheckAt ⟨1927, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1927
def e8Ct_1928 : Fin 10 → Mat 10 := ![e8C_2013, e8C_1260, e8C_3070, e8C_2016, e8C_1124, e8C_1912, e8C_1922, e8C_3071, e8C_3072, e8C_3070]
def e8Kt_1928 : Fin 10 → Fin 10 → ℕ := ![e8K_2013, e8K_1260, e8K_3070, e8K_2016, e8K_1124, e8K_1912, e8K_1922, e8K_3071, e8K_3072, e8K_3070]
theorem e8ok_1928 : CheckData e8C_1928 e8K_1928 e8P_1928 e8G_1928 e8Ct_1928 e8Kt_1928 e8Q_1928 e8H_1928 := by
  decide +kernel
theorem e8ca_1928 : e8cert.CheckAt ⟨1928, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1928
def e8Ct_1929 : Fin 10 → Mat 10 := ![e8C_1162, e8C_1261, e8C_1929, e8C_1162, e8C_3073, e8C_1931, e8C_1923, e8C_1124, e8C_3074, e8C_1929]
def e8Kt_1929 : Fin 10 → Fin 10 → ℕ := ![e8K_1162, e8K_1261, e8K_1929, e8K_1162, e8K_3073, e8K_1931, e8K_1923, e8K_1124, e8K_3074, e8K_1929]
theorem e8ok_1929 : CheckData e8C_1929 e8K_1929 e8P_1929 e8G_1929 e8Ct_1929 e8Kt_1929 e8Q_1929 e8H_1929 := by
  decide +kernel
theorem e8ca_1929 : e8cert.CheckAt ⟨1929, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1929
def e8Ct_1930 : Fin 10 → Mat 10 := ![e8C_1163, e8C_1262, e8C_1930, e8C_1163, e8C_3072, e8C_1126, e8C_1924, e8C_3075, e8C_1124, e8C_1930]
def e8Kt_1930 : Fin 10 → Fin 10 → ℕ := ![e8K_1163, e8K_1262, e8K_1930, e8K_1163, e8K_3072, e8K_1126, e8K_1924, e8K_3075, e8K_1124, e8K_1930]
theorem e8ok_1930 : CheckData e8C_1930 e8K_1930 e8P_1930 e8G_1930 e8Ct_1930 e8Kt_1930 e8Q_1930 e8H_1930 := by
  decide +kernel
theorem e8ca_1930 : e8cert.CheckAt ⟨1930, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1930
def e8Ct_1931 : Fin 10 → Mat 10 := ![e8C_1164, e8C_1263, e8C_1931, e8C_1164, e8C_3076, e8C_1125, e8C_1934, e8C_1929, e8C_3077, e8C_1931]
def e8Kt_1931 : Fin 10 → Fin 10 → ℕ := ![e8K_1164, e8K_1263, e8K_1931, e8K_1164, e8K_3076, e8K_1125, e8K_1934, e8K_1929, e8K_3077, e8K_1931]
theorem e8ok_1931 : CheckData e8C_1931 e8K_1931 e8P_1931 e8G_1931 e8Ct_1931 e8Kt_1931 e8Q_1931 e8H_1931 := by
  decide +kernel
theorem e8ca_1931 : e8cert.CheckAt ⟨1931, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1931
def e8Ct_1932 : Fin 10 → Mat 10 := ![e8C_1165, e8C_1264, e8C_1932, e8C_1165, e8C_3044, e8C_3078, e8C_1935, e8C_1933, e8C_1125, e8C_1932]
def e8Kt_1932 : Fin 10 → Fin 10 → ℕ := ![e8K_1165, e8K_1264, e8K_1932, e8K_1165, e8K_3044, e8K_3078, e8K_1935, e8K_1933, e8K_1125, e8K_1932]
theorem e8ok_1932 : CheckData e8C_1932 e8K_1932 e8P_1932 e8G_1932 e8Ct_1932 e8Kt_1932 e8Q_1932 e8H_1932 := by
  decide +kernel
theorem e8ca_1932 : e8cert.CheckAt ⟨1932, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1932
def e8Ct_1933 : Fin 10 → Mat 10 := ![e8C_1166, e8C_1265, e8C_1933, e8C_1166, e8C_3045, e8C_3079, e8C_1937, e8C_1126, e8C_1932, e8C_1933]
def e8Kt_1933 : Fin 10 → Fin 10 → ℕ := ![e8K_1166, e8K_1265, e8K_1933, e8K_1166, e8K_3045, e8K_3079, e8K_1937, e8K_1126, e8K_1932, e8K_1933]
theorem e8ok_1933 : CheckData e8C_1933 e8K_1933 e8P_1933 e8G_1933 e8Ct_1933 e8Kt_1933 e8Q_1933 e8H_1933 := by
  decide +kernel
theorem e8ca_1933 : e8cert.CheckAt ⟨1933, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1933
def e8Ct_1934 : Fin 10 → Mat 10 := ![e8C_1167, e8C_1266, e8C_1934, e8C_1167, e8C_3080, e8C_1127, e8C_1925, e8C_1931, e8C_3081, e8C_1934]
def e8Kt_1934 : Fin 10 → Fin 10 → ℕ := ![e8K_1167, e8K_1266, e8K_1934, e8K_1167, e8K_3080, e8K_1127, e8K_1925, e8K_1931, e8K_3081, e8K_1934]
theorem e8ok_1934 : CheckData e8C_1934 e8K_1934 e8P_1934 e8G_1934 e8Ct_1934 e8Kt_1934 e8Q_1934 e8H_1934 := by
  decide +kernel
theorem e8ca_1934 : e8cert.CheckAt ⟨1934, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1934
def e8Ct_1935 : Fin 10 → Mat 10 := ![e8C_1168, e8C_1267, e8C_1935, e8C_1168, e8C_3047, e8C_3082, e8C_1936, e8C_1932, e8C_1127, e8C_1935]
def e8Kt_1935 : Fin 10 → Fin 10 → ℕ := ![e8K_1168, e8K_1267, e8K_1935, e8K_1168, e8K_3047, e8K_3082, e8K_1936, e8K_1932, e8K_1127, e8K_1935]
theorem e8ok_1935 : CheckData e8C_1935 e8K_1935 e8P_1935 e8G_1935 e8Ct_1935 e8Kt_1935 e8Q_1935 e8H_1935 := by
  decide +kernel
theorem e8ca_1935 : e8cert.CheckAt ⟨1935, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1935
def e8Ct_1936 : Fin 10 → Mat 10 := ![e8C_1169, e8C_1268, e8C_1936, e8C_1169, e8C_3048, e8C_3083, e8C_1128, e8C_1937, e8C_1935, e8C_1936]
def e8Kt_1936 : Fin 10 → Fin 10 → ℕ := ![e8K_1169, e8K_1268, e8K_1936, e8K_1169, e8K_3048, e8K_3083, e8K_1128, e8K_1937, e8K_1935, e8K_1936]
theorem e8ok_1936 : CheckData e8C_1936 e8K_1936 e8P_1936 e8G_1936 e8Ct_1936 e8Kt_1936 e8Q_1936 e8H_1936 := by
  decide +kernel
theorem e8ca_1936 : e8cert.CheckAt ⟨1936, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1936
def e8Ct_1937 : Fin 10 → Mat 10 := ![e8C_1170, e8C_1269, e8C_1937, e8C_1170, e8C_3049, e8C_2754, e8C_1129, e8C_1933, e8C_1936, e8C_1937]
def e8Kt_1937 : Fin 10 → Fin 10 → ℕ := ![e8K_1170, e8K_1269, e8K_1937, e8K_1170, e8K_3049, e8K_2754, e8K_1129, e8K_1933, e8K_1936, e8K_1937]
theorem e8ok_1937 : CheckData e8C_1937 e8K_1937 e8P_1937 e8G_1937 e8Ct_1937 e8Kt_1937 e8Q_1937 e8H_1937 := by
  decide +kernel
theorem e8ca_1937 : e8cert.CheckAt ⟨1937, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1937
def e8Ct_1938 : Fin 10 → Mat 10 := ![e8C_1135, e8C_1270, e8C_2777, e8C_2032, e8C_3024, e8C_1942, e8C_1130, e8C_3084, e8C_3085, e8C_3086]
def e8Kt_1938 : Fin 10 → Fin 10 → ℕ := ![e8K_1135, e8K_1270, e8K_2777, e8K_2032, e8K_3024, e8K_1942, e8K_1130, e8K_3084, e8K_3085, e8K_3086]
theorem e8ok_1938 : CheckData e8C_1938 e8K_1938 e8P_1938 e8G_1938 e8Ct_1938 e8Kt_1938 e8Q_1938 e8H_1938 := by
  decide +kernel
theorem e8ca_1938 : e8cert.CheckAt ⟨1938, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1938
def e8Ct_1939 : Fin 10 → Mat 10 := ![e8C_1136, e8C_1271, e8C_2778, e8C_2033, e8C_3025, e8C_1132, e8C_3087, e8C_1130, e8C_3088, e8C_3089]
def e8Kt_1939 : Fin 10 → Fin 10 → ℕ := ![e8K_1136, e8K_1271, e8K_2778, e8K_2033, e8K_3025, e8K_1132, e8K_3087, e8K_1130, e8K_3088, e8K_3089]
theorem e8ok_1939 : CheckData e8C_1939 e8K_1939 e8P_1939 e8G_1939 e8Ct_1939 e8Kt_1939 e8Q_1939 e8H_1939 := by
  decide +kernel
theorem e8ca_1939 : e8cert.CheckAt ⟨1939, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1939
def e8Ct_1940 : Fin 10 → Mat 10 := ![e8C_1137, e8C_1272, e8C_2779, e8C_2034, e8C_3026, e8C_1133, e8C_3085, e8C_3090, e8C_1130, e8C_3091]
def e8Kt_1940 : Fin 10 → Fin 10 → ℕ := ![e8K_1137, e8K_1272, e8K_2779, e8K_2034, e8K_3026, e8K_1133, e8K_3085, e8K_3090, e8K_1130, e8K_3091]
theorem e8ok_1940 : CheckData e8C_1940 e8K_1940 e8P_1940 e8G_1940 e8Ct_1940 e8Kt_1940 e8Q_1940 e8H_1940 := by
  decide +kernel
theorem e8ca_1940 : e8cert.CheckAt ⟨1940, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1940
def e8Ct_1941 : Fin 10 → Mat 10 := ![e8C_1961, e8C_2196, e8C_3092, e8C_2035, e8C_3093, e8C_1952, e8C_3094, e8C_3089, e8C_3091, e8C_1130]
def e8Kt_1941 : Fin 10 → Fin 10 → ℕ := ![e8K_1961, e8K_2196, e8K_3092, e8K_2035, e8K_3093, e8K_1952, e8K_3094, e8K_3089, e8K_3091, e8K_1130]
theorem e8ok_1941 : CheckData e8C_1941 e8K_1941 e8P_1941 e8G_1941 e8Ct_1941 e8Kt_1941 e8Q_1941 e8H_1941 := by
  decide +kernel
theorem e8ca_1941 : e8cert.CheckAt ⟨1941, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1941
def e8Ct_1942 : Fin 10 → Mat 10 := ![e8C_1139, e8C_1274, e8C_2781, e8C_2036, e8C_3039, e8C_1131, e8C_1938, e8C_3095, e8C_3096, e8C_3097]
def e8Kt_1942 : Fin 10 → Fin 10 → ℕ := ![e8K_1139, e8K_1274, e8K_2781, e8K_2036, e8K_3039, e8K_1131, e8K_1938, e8K_3095, e8K_3096, e8K_3097]
theorem e8ok_1942 : CheckData e8C_1942 e8K_1942 e8P_1942 e8G_1942 e8Ct_1942 e8Kt_1942 e8Q_1942 e8H_1942 := by
  decide +kernel
theorem e8ca_1942 : e8cert.CheckAt ⟨1942, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1942
def e8Ct_1943 : Fin 10 → Mat 10 := ![e8C_1140, e8C_1275, e8C_2782, e8C_2037, e8C_1913, e8C_3098, e8C_1946, e8C_1131, e8C_3099, e8C_3100]
def e8Kt_1943 : Fin 10 → Fin 10 → ℕ := ![e8K_1140, e8K_1275, e8K_2782, e8K_2037, e8K_1913, e8K_3098, e8K_1946, e8K_1131, e8K_3099, e8K_3100]
theorem e8ok_1943 : CheckData e8C_1943 e8K_1943 e8P_1943 e8G_1943 e8Ct_1943 e8Kt_1943 e8Q_1943 e8H_1943 := by
  decide +kernel
theorem e8ca_1943 : e8cert.CheckAt ⟨1943, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1943
def e8Ct_1944 : Fin 10 → Mat 10 := ![e8C_1141, e8C_1276, e8C_2783, e8C_2038, e8C_1914, e8C_3096, e8C_1133, e8C_3101, e8C_1131, e8C_3102]
def e8Kt_1944 : Fin 10 → Fin 10 → ℕ := ![e8K_1141, e8K_1276, e8K_2783, e8K_2038, e8K_1914, e8K_3096, e8K_1133, e8K_3101, e8K_1131, e8K_3102]
theorem e8ok_1944 : CheckData e8C_1944 e8K_1944 e8P_1944 e8G_1944 e8Ct_1944 e8Kt_1944 e8Q_1944 e8H_1944 := by
  decide +kernel
theorem e8ca_1944 : e8cert.CheckAt ⟨1944, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1944
def e8Ct_1945 : Fin 10 → Mat 10 := ![e8C_1971, e8C_2207, e8C_3103, e8C_2039, e8C_1904, e8C_3104, e8C_1134, e8C_3100, e8C_3102, e8C_1131]
def e8Kt_1945 : Fin 10 → Fin 10 → ℕ := ![e8K_1971, e8K_2207, e8K_3103, e8K_2039, e8K_1904, e8K_3104, e8K_1134, e8K_3100, e8K_3102, e8K_1131]
theorem e8ok_1945 : CheckData e8C_1945 e8K_1945 e8P_1945 e8G_1945 e8Ct_1945 e8Kt_1945 e8Q_1945 e8H_1945 := by
  decide +kernel
theorem e8ca_1945 : e8cert.CheckAt ⟨1945, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1945
def e8Ct_1946 : Fin 10 → Mat 10 := ![e8C_1143, e8C_1278, e8C_2784, e8C_2040, e8C_1915, e8C_3105, e8C_1132, e8C_1943, e8C_3106, e8C_3107]
def e8Kt_1946 : Fin 10 → Fin 10 → ℕ := ![e8K_1143, e8K_1278, e8K_2784, e8K_2040, e8K_1915, e8K_3105, e8K_1132, e8K_1943, e8K_3106, e8K_3107]
theorem e8ok_1946 : CheckData e8C_1946 e8K_1946 e8P_1946 e8G_1946 e8Ct_1946 e8Kt_1946 e8Q_1946 e8H_1946 := by
  decide +kernel
theorem e8ca_1946 : e8cert.CheckAt ⟨1946, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1946
def e8Ct_1947 : Fin 10 → Mat 10 := ![e8C_1144, e8C_1279, e8C_2785, e8C_2041, e8C_1916, e8C_3088, e8C_3108, e8C_1949, e8C_1132, e8C_3109]
def e8Kt_1947 : Fin 10 → Fin 10 → ℕ := ![e8K_1144, e8K_1279, e8K_2785, e8K_2041, e8K_1916, e8K_3088, e8K_3108, e8K_1949, e8K_1132, e8K_3109]
theorem e8ok_1947 : CheckData e8C_1947 e8K_1947 e8P_1947 e8G_1947 e8Ct_1947 e8Kt_1947 e8Q_1947 e8H_1947 := by
  decide +kernel
theorem e8ca_1947 : e8cert.CheckAt ⟨1947, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1947
def e8Ct_1948 : Fin 10 → Mat 10 := ![e8C_1978, e8C_2214, e8C_3110, e8C_2042, e8C_1905, e8C_3111, e8C_3107, e8C_1134, e8C_3109, e8C_1132]
def e8Kt_1948 : Fin 10 → Fin 10 → ℕ := ![e8K_1978, e8K_2214, e8K_3110, e8K_2042, e8K_1905, e8K_3111, e8K_3107, e8K_1134, e8K_3109, e8K_1132]
theorem e8ok_1948 : CheckData e8C_1948 e8K_1948 e8P_1948 e8G_1948 e8Ct_1948 e8Kt_1948 e8Q_1948 e8H_1948 := by
  decide +kernel
theorem e8ca_1948 : e8cert.CheckAt ⟨1948, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1948
def e8Ct_1949 : Fin 10 → Mat 10 := ![e8C_1146, e8C_1281, e8C_2786, e8C_2043, e8C_1917, e8C_3090, e8C_3112, e8C_1133, e8C_1947, e8C_3113]
def e8Kt_1949 : Fin 10 → Fin 10 → ℕ := ![e8K_1146, e8K_1281, e8K_2786, e8K_2043, e8K_1917, e8K_3090, e8K_3112, e8K_1133, e8K_1947, e8K_3113]
theorem e8ok_1949 : CheckData e8C_1949 e8K_1949 e8P_1949 e8G_1949 e8Ct_1949 e8Kt_1949 e8Q_1949 e8H_1949 := by
  decide +kernel
theorem e8ca_1949 : e8cert.CheckAt ⟨1949, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1949

theorem e8chunk38 : ∀ (i : ℕ) (h : i < 5739), 1900 ≤ i → i < 1950 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_1900, e8ca_1901, e8ca_1902, e8ca_1903, e8ca_1904, e8ca_1905, e8ca_1906, e8ca_1907, e8ca_1908, e8ca_1909, e8ca_1910, e8ca_1911, e8ca_1912, e8ca_1913, e8ca_1914, e8ca_1915, e8ca_1916, e8ca_1917, e8ca_1918, e8ca_1919, e8ca_1920, e8ca_1921, e8ca_1922, e8ca_1923, e8ca_1924, e8ca_1925, e8ca_1926, e8ca_1927, e8ca_1928, e8ca_1929, e8ca_1930, e8ca_1931, e8ca_1932, e8ca_1933, e8ca_1934, e8ca_1935, e8ca_1936, e8ca_1937, e8ca_1938, e8ca_1939, e8ca_1940, e8ca_1941, e8ca_1942, e8ca_1943, e8ca_1944, e8ca_1945, e8ca_1946, e8ca_1947, e8ca_1948, e8ca_1949]

end QuiverMutation.COQ3
