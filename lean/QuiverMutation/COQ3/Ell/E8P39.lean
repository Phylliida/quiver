import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 1950–1999 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_1950 : Fin 10 → Mat 10 := ![e8C_1982, e8C_2218, e8C_3114, e8C_2044, e8C_1906, e8C_3115, e8C_3102, e8C_3113, e8C_1134, e8C_1133]
def e8Kt_1950 : Fin 10 → Fin 10 → ℕ := ![e8K_1982, e8K_2218, e8K_3114, e8K_2044, e8K_1906, e8K_3115, e8K_3102, e8K_3113, e8K_1134, e8K_1133]
theorem e8ok_1950 : CheckData e8C_1950 e8K_1950 e8P_1950 e8G_1950 e8Ct_1950 e8Kt_1950 e8Q_1950 e8H_1950 := by
  decide +kernel
theorem e8ca_1950 : e8cert.CheckAt ⟨1950, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1950
def e8Ct_1951 : Fin 10 → Mat 10 := ![e8C_1320, e8C_2031, e8C_1134, e8C_2045, e8C_1148, e8C_3116, e8C_3103, e8C_3110, e8C_3114, e8C_1283]
def e8Kt_1951 : Fin 10 → Fin 10 → ℕ := ![e8K_1320, e8K_2031, e8K_1134, e8K_2045, e8K_1148, e8K_3116, e8K_3103, e8K_3110, e8K_3114, e8K_1283]
theorem e8ok_1951 : CheckData e8C_1951 e8K_1951 e8P_1951 e8G_1951 e8Ct_1951 e8Kt_1951 e8Q_1951 e8H_1951 := by
  decide +kernel
theorem e8ca_1951 : e8cert.CheckAt ⟨1951, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1951
def e8Ct_1952 : Fin 10 → Mat 10 := ![e8C_3117, e8C_3118, e8C_3116, e8C_2046, e8C_3017, e8C_1134, e8C_3119, e8C_3111, e8C_3115, e8C_1941]
def e8Kt_1952 : Fin 10 → Fin 10 → ℕ := ![e8K_3117, e8K_3118, e8K_3116, e8K_2046, e8K_3017, e8K_1134, e8K_3119, e8K_3111, e8K_3115, e8K_1941]
theorem e8ok_1952 : CheckData e8C_1952 e8K_1952 e8P_1952 e8G_1952 e8Ct_1952 e8Kt_1952 e8Q_1952 e8H_1952 := by
  decide +kernel
theorem e8ca_1952 : e8cert.CheckAt ⟨1952, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1952
def e8Ct_1953 : Fin 10 → Mat 10 := ![e8C_3084, e8C_1285, e8C_1690, e8C_1187, e8C_1992, e8C_1963, e8C_1956, e8C_1135, e8C_3120, e8C_3121]
def e8Kt_1953 : Fin 10 → Fin 10 → ℕ := ![e8K_3084, e8K_1285, e8K_1690, e8K_1187, e8K_1992, e8K_1963, e8K_1956, e8K_1135, e8K_3120, e8K_3121]
theorem e8ok_1953 : CheckData e8C_1953 e8K_1953 e8P_1953 e8G_1953 e8Ct_1953 e8Kt_1953 e8Q_1953 e8H_1953 := by
  decide +kernel
theorem e8ca_1953 : e8cert.CheckAt ⟨1953, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1953
def e8Ct_1954 : Fin 10 → Mat 10 := ![e8C_3085, e8C_1286, e8C_1691, e8C_1188, e8C_1993, e8C_1964, e8C_1137, e8C_3122, e8C_1135, e8C_3123]
def e8Kt_1954 : Fin 10 → Fin 10 → ℕ := ![e8K_3085, e8K_1286, e8K_1691, e8K_1188, e8K_1993, e8K_1964, e8K_1137, e8K_3122, e8K_1135, e8K_3123]
theorem e8ok_1954 : CheckData e8C_1954 e8K_1954 e8P_1954 e8G_1954 e8Ct_1954 e8Kt_1954 e8Q_1954 e8H_1954 := by
  decide +kernel
theorem e8ca_1954 : e8cert.CheckAt ⟨1954, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1954
def e8Ct_1955 : Fin 10 → Mat 10 := ![e8C_3124, e8C_2228, e8C_1692, e8C_2071, e8C_1994, e8C_1965, e8C_1962, e8C_3125, e8C_3123, e8C_1135]
def e8Kt_1955 : Fin 10 → Fin 10 → ℕ := ![e8K_3124, e8K_2228, e8K_1692, e8K_2071, e8K_1994, e8K_1965, e8K_1962, e8K_3125, e8K_3123, e8K_1135]
theorem e8ok_1955 : CheckData e8C_1955 e8K_1955 e8P_1955 e8G_1955 e8Ct_1955 e8Kt_1955 e8Q_1955 e8H_1955 := by
  decide +kernel
theorem e8ca_1955 : e8cert.CheckAt ⟨1955, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1955
def e8Ct_1956 : Fin 10 → Mat 10 := ![e8C_3087, e8C_1288, e8C_1693, e8C_1190, e8C_1995, e8C_1973, e8C_1136, e8C_1953, e8C_3126, e8C_3127]
def e8Kt_1956 : Fin 10 → Fin 10 → ℕ := ![e8K_3087, e8K_1288, e8K_1693, e8K_1190, e8K_1995, e8K_1973, e8K_1136, e8K_1953, e8K_3126, e8K_3127]
theorem e8ok_1956 : CheckData e8C_1956 e8K_1956 e8P_1956 e8G_1956 e8Ct_1956 e8Kt_1956 e8Q_1956 e8H_1956 := by
  decide +kernel
theorem e8ca_1956 : e8cert.CheckAt ⟨1956, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1956
def e8Ct_1957 : Fin 10 → Mat 10 := ![e8C_3088, e8C_1289, e8C_1694, e8C_1191, e8C_1996, e8C_1144, e8C_3128, e8C_1959, e8C_1136, e8C_3129]
def e8Kt_1957 : Fin 10 → Fin 10 → ℕ := ![e8K_3088, e8K_1289, e8K_1694, e8K_1191, e8K_1996, e8K_1144, e8K_3128, e8K_1959, e8K_1136, e8K_3129]
theorem e8ok_1957 : CheckData e8C_1957 e8K_1957 e8P_1957 e8G_1957 e8Ct_1957 e8Kt_1957 e8Q_1957 e8H_1957 := by
  decide +kernel
theorem e8ca_1957 : e8cert.CheckAt ⟨1957, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1957
def e8Ct_1958 : Fin 10 → Mat 10 := ![e8C_3130, e8C_2235, e8C_1695, e8C_2077, e8C_1997, e8C_1979, e8C_3131, e8C_1138, e8C_3129, e8C_1136]
def e8Kt_1958 : Fin 10 → Fin 10 → ℕ := ![e8K_3130, e8K_2235, e8K_1695, e8K_2077, e8K_1997, e8K_1979, e8K_3131, e8K_1138, e8K_3129, e8K_1136]
theorem e8ok_1958 : CheckData e8C_1958 e8K_1958 e8P_1958 e8G_1958 e8Ct_1958 e8Kt_1958 e8Q_1958 e8H_1958 := by
  decide +kernel
theorem e8ca_1958 : e8cert.CheckAt ⟨1958, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1958
def e8Ct_1959 : Fin 10 → Mat 10 := ![e8C_3090, e8C_1291, e8C_1696, e8C_1193, e8C_1998, e8C_1146, e8C_2745, e8C_1137, e8C_1957, e8C_3132]
def e8Kt_1959 : Fin 10 → Fin 10 → ℕ := ![e8K_3090, e8K_1291, e8K_1696, e8K_1193, e8K_1998, e8K_1146, e8K_2745, e8K_1137, e8K_1957, e8K_3132]
theorem e8ok_1959 : CheckData e8C_1959 e8K_1959 e8P_1959 e8G_1959 e8Ct_1959 e8Kt_1959 e8Q_1959 e8H_1959 := by
  decide +kernel
theorem e8ca_1959 : e8cert.CheckAt ⟨1959, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1959
def e8Ct_1960 : Fin 10 → Mat 10 := ![e8C_3133, e8C_2239, e8C_1697, e8C_2080, e8C_1999, e8C_1983, e8C_3134, e8C_3132, e8C_1138, e8C_1137]
def e8Kt_1960 : Fin 10 → Fin 10 → ℕ := ![e8K_3133, e8K_2239, e8K_1697, e8K_2080, e8K_1999, e8K_1983, e8K_3134, e8K_3132, e8K_1138, e8K_1137]
theorem e8ok_1960 : CheckData e8C_1960 e8K_1960 e8P_1960 e8G_1960 e8Ct_1960 e8Kt_1960 e8Q_1960 e8H_1960 := by
  decide +kernel
theorem e8ca_1960 : e8cert.CheckAt ⟨1960, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1960
def e8Ct_1961 : Fin 10 → Mat 10 := ![e8C_1138, e8C_3135, e8C_2821, e8C_2082, e8C_3136, e8C_3117, e8C_2816, e8C_3130, e8C_3133, e8C_1941]
def e8Kt_1961 : Fin 10 → Fin 10 → ℕ := ![e8K_1138, e8K_3135, e8K_2821, e8K_2082, e8K_3136, e8K_3117, e8K_2816, e8K_3130, e8K_3133, e8K_1941]
theorem e8ok_1961 : CheckData e8C_1961 e8K_1961 e8P_1961 e8G_1961 e8Ct_1961 e8Kt_1961 e8Q_1961 e8H_1961 := by
  decide +kernel
theorem e8ca_1961 : e8cert.CheckAt ⟨1961, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1961
def e8Ct_1962 : Fin 10 → Mat 10 := ![e8C_2816, e8C_3137, e8C_1699, e8C_3138, e8C_2001, e8C_1987, e8C_1138, e8C_2817, e8C_3134, e8C_1955]
def e8Kt_1962 : Fin 10 → Fin 10 → ℕ := ![e8K_2816, e8K_3137, e8K_1699, e8K_3138, e8K_2001, e8K_1987, e8K_1138, e8K_2817, e8K_3134, e8K_1955]
theorem e8ok_1962 : CheckData e8C_1962 e8K_1962 e8P_1962 e8G_1962 e8Ct_1962 e8Kt_1962 e8Q_1962 e8H_1962 := by
  decide +kernel
theorem e8ca_1962 : e8cert.CheckAt ⟨1962, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1962
def e8Ct_1963 : Fin 10 → Mat 10 := ![e8C_3095, e8C_1296, e8C_1700, e8C_1197, e8C_2014, e8C_1966, e8C_1953, e8C_1139, e8C_3139, e8C_3140]
def e8Kt_1963 : Fin 10 → Fin 10 → ℕ := ![e8K_3095, e8K_1296, e8K_1700, e8K_1197, e8K_2014, e8K_1966, e8K_1953, e8K_1139, e8K_3139, e8K_3140]
theorem e8ok_1963 : CheckData e8C_1963 e8K_1963 e8P_1963 e8G_1963 e8Ct_1963 e8Kt_1963 e8Q_1963 e8H_1963 := by
  decide +kernel
theorem e8ca_1963 : e8cert.CheckAt ⟨1963, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1963
def e8Ct_1964 : Fin 10 → Mat 10 := ![e8C_3096, e8C_1297, e8C_1701, e8C_1198, e8C_2015, e8C_1141, e8C_1954, e8C_3141, e8C_1139, e8C_3142]
def e8Kt_1964 : Fin 10 → Fin 10 → ℕ := ![e8K_3096, e8K_1297, e8K_1701, e8K_1198, e8K_2015, e8K_1141, e8K_1954, e8K_3141, e8K_1139, e8K_3142]
theorem e8ok_1964 : CheckData e8C_1964 e8K_1964 e8P_1964 e8G_1964 e8Ct_1964 e8Kt_1964 e8Q_1964 e8H_1964 := by
  decide +kernel
theorem e8ca_1964 : e8cert.CheckAt ⟨1964, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1964
def e8Ct_1965 : Fin 10 → Mat 10 := ![e8C_3143, e8C_2253, e8C_1702, e8C_2091, e8C_2016, e8C_1972, e8C_1955, e8C_3144, e8C_3142, e8C_1139]
def e8Kt_1965 : Fin 10 → Fin 10 → ℕ := ![e8K_3143, e8K_2253, e8K_1702, e8K_2091, e8K_2016, e8K_1972, e8K_1955, e8K_3144, e8K_3142, e8K_1139]
theorem e8ok_1965 : CheckData e8C_1965 e8K_1965 e8P_1965 e8G_1965 e8Ct_1965 e8Kt_1965 e8Q_1965 e8H_1965 := by
  decide +kernel
theorem e8ca_1965 : e8cert.CheckAt ⟨1965, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1965
def e8Ct_1966 : Fin 10 → Mat 10 := ![e8C_3098, e8C_1299, e8C_1703, e8C_1200, e8C_2020, e8C_1140, e8C_1973, e8C_1963, e8C_3145, e8C_3146]
def e8Kt_1966 : Fin 10 → Fin 10 → ℕ := ![e8K_3098, e8K_1299, e8K_1703, e8K_1200, e8K_2020, e8K_1140, e8K_1973, e8K_1963, e8K_3145, e8K_3146]
theorem e8ok_1966 : CheckData e8C_1966 e8K_1966 e8P_1966 e8G_1966 e8Ct_1966 e8Kt_1966 e8Q_1966 e8H_1966 := by
  decide +kernel
theorem e8ca_1966 : e8cert.CheckAt ⟨1966, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1966
def e8Ct_1967 : Fin 10 → Mat 10 := ![e8C_3099, e8C_1300, e8C_1704, e8C_1201, e8C_1165, e8C_3147, e8C_1974, e8C_1969, e8C_1140, e8C_3148]
def e8Kt_1967 : Fin 10 → Fin 10 → ℕ := ![e8K_3099, e8K_1300, e8K_1704, e8K_1201, e8K_1165, e8K_3147, e8K_1974, e8K_1969, e8K_1140, e8K_3148]
theorem e8ok_1967 : CheckData e8C_1967 e8K_1967 e8P_1967 e8G_1967 e8Ct_1967 e8Kt_1967 e8Q_1967 e8H_1967 := by
  decide +kernel
theorem e8ca_1967 : e8cert.CheckAt ⟨1967, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1967
def e8Ct_1968 : Fin 10 → Mat 10 := ![e8C_3149, e8C_2260, e8C_1705, e8C_2037, e8C_1913, e8C_3150, e8C_1975, e8C_1142, e8C_3148, e8C_1140]
def e8Kt_1968 : Fin 10 → Fin 10 → ℕ := ![e8K_3149, e8K_2260, e8K_1705, e8K_2037, e8K_1913, e8K_3150, e8K_1975, e8K_1142, e8K_3148, e8K_1140]
theorem e8ok_1968 : CheckData e8C_1968 e8K_1968 e8P_1968 e8G_1968 e8Ct_1968 e8Kt_1968 e8Q_1968 e8H_1968 := by
  decide +kernel
theorem e8ca_1968 : e8cert.CheckAt ⟨1968, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1968
def e8Ct_1969 : Fin 10 → Mat 10 := ![e8C_3101, e8C_1302, e8C_1706, e8C_1202, e8C_1166, e8C_2746, e8C_1980, e8C_1141, e8C_1967, e8C_3151]
def e8Kt_1969 : Fin 10 → Fin 10 → ℕ := ![e8K_3101, e8K_1302, e8K_1706, e8K_1202, e8K_1166, e8K_2746, e8K_1980, e8K_1141, e8K_1967, e8K_3151]
theorem e8ok_1969 : CheckData e8C_1969 e8K_1969 e8P_1969 e8G_1969 e8Ct_1969 e8Kt_1969 e8Q_1969 e8H_1969 := by
  decide +kernel
theorem e8ca_1969 : e8cert.CheckAt ⟨1969, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1969
def e8Ct_1970 : Fin 10 → Mat 10 := ![e8C_3152, e8C_2264, e8C_1707, e8C_2038, e8C_1914, e8C_3153, e8C_1147, e8C_3151, e8C_1142, e8C_1141]
def e8Kt_1970 : Fin 10 → Fin 10 → ℕ := ![e8K_3152, e8K_2264, e8K_1707, e8K_2038, e8K_1914, e8K_3153, e8K_1147, e8K_3151, e8K_1142, e8K_1141]
theorem e8ok_1970 : CheckData e8C_1970 e8K_1970 e8P_1970 e8G_1970 e8Ct_1970 e8Kt_1970 e8Q_1970 e8H_1970 := by
  decide +kernel
theorem e8ca_1970 : e8cert.CheckAt ⟨1970, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1970
def e8Ct_1971 : Fin 10 → Mat 10 := ![e8C_1142, e8C_3103, e8C_2266, e8C_2028, e8C_1904, e8C_3154, e8C_1148, e8C_3149, e8C_3152, e8C_1945]
def e8Kt_1971 : Fin 10 → Fin 10 → ℕ := ![e8K_1142, e8K_3103, e8K_2266, e8K_2028, e8K_1904, e8K_3154, e8K_1148, e8K_3149, e8K_3152, e8K_1945]
theorem e8ok_1971 : CheckData e8C_1971 e8K_1971 e8P_1971 e8G_1971 e8Ct_1971 e8Kt_1971 e8Q_1971 e8H_1971 := by
  decide +kernel
theorem e8ca_1971 : e8cert.CheckAt ⟨1971, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1971
def e8Ct_1972 : Fin 10 → Mat 10 := ![e8C_3154, e8C_3155, e8C_1708, e8C_3156, e8C_1912, e8C_1142, e8C_1987, e8C_3157, e8C_3153, e8C_1965]
def e8Kt_1972 : Fin 10 → Fin 10 → ℕ := ![e8K_3154, e8K_3155, e8K_1708, e8K_3156, e8K_1912, e8K_1142, e8K_1987, e8K_3157, e8K_3153, e8K_1965]
theorem e8ok_1972 : CheckData e8C_1972 e8K_1972 e8P_1972 e8G_1972 e8Ct_1972 e8Kt_1972 e8Q_1972 e8H_1972 := by
  decide +kernel
theorem e8ca_1972 : e8cert.CheckAt ⟨1972, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1972
def e8Ct_1973 : Fin 10 → Mat 10 := ![e8C_3105, e8C_1307, e8C_1709, e8C_1203, e8C_1673, e8C_1143, e8C_1956, e8C_1966, e8C_2770, e8C_3158]
def e8Kt_1973 : Fin 10 → Fin 10 → ℕ := ![e8K_3105, e8K_1307, e8K_1709, e8K_1203, e8K_1673, e8K_1143, e8K_1956, e8K_1966, e8K_2770, e8K_3158]
theorem e8ok_1973 : CheckData e8C_1973 e8K_1973 e8P_1973 e8G_1973 e8Ct_1973 e8Kt_1973 e8Q_1973 e8H_1973 := by
  decide +kernel
theorem e8ca_1973 : e8cert.CheckAt ⟨1973, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1973
def e8Ct_1974 : Fin 10 → Mat 10 := ![e8C_3106, e8C_1308, e8C_1710, e8C_1204, e8C_1168, e8C_3159, e8C_1976, e8C_1967, e8C_1143, e8C_3160]
def e8Kt_1974 : Fin 10 → Fin 10 → ℕ := ![e8K_3106, e8K_1308, e8K_1710, e8K_1204, e8K_1168, e8K_3159, e8K_1976, e8K_1967, e8K_1143, e8K_3160]
theorem e8ok_1974 : CheckData e8C_1974 e8K_1974 e8P_1974 e8G_1974 e8Ct_1974 e8Kt_1974 e8Q_1974 e8H_1974 := by
  decide +kernel
theorem e8ca_1974 : e8cert.CheckAt ⟨1974, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1974
def e8Ct_1975 : Fin 10 → Mat 10 := ![e8C_3161, e8C_2276, e8C_1711, e8C_2040, e8C_1915, e8C_3162, e8C_1145, e8C_1968, e8C_3160, e8C_1143]
def e8Kt_1975 : Fin 10 → Fin 10 → ℕ := ![e8K_3161, e8K_2276, e8K_1711, e8K_2040, e8K_1915, e8K_3162, e8K_1145, e8K_1968, e8K_3160, e8K_1143]
theorem e8ok_1975 : CheckData e8C_1975 e8K_1975 e8P_1975 e8G_1975 e8Ct_1975 e8Kt_1975 e8Q_1975 e8H_1975 := by
  decide +kernel
theorem e8ca_1975 : e8cert.CheckAt ⟨1975, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1975
def e8Ct_1976 : Fin 10 → Mat 10 := ![e8C_3108, e8C_1310, e8C_1712, e8C_1205, e8C_1169, e8C_2747, e8C_1144, e8C_1980, e8C_1974, e8C_3163]
def e8Kt_1976 : Fin 10 → Fin 10 → ℕ := ![e8K_3108, e8K_1310, e8K_1712, e8K_1205, e8K_1169, e8K_2747, e8K_1144, e8K_1980, e8K_1974, e8K_3163]
theorem e8ok_1976 : CheckData e8C_1976 e8K_1976 e8P_1976 e8G_1976 e8Ct_1976 e8Kt_1976 e8Q_1976 e8H_1976 := by
  decide +kernel
theorem e8ca_1976 : e8cert.CheckAt ⟨1976, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1976
def e8Ct_1977 : Fin 10 → Mat 10 := ![e8C_3164, e8C_2280, e8C_1713, e8C_2041, e8C_1916, e8C_3165, e8C_3163, e8C_1981, e8C_1145, e8C_1144]
def e8Kt_1977 : Fin 10 → Fin 10 → ℕ := ![e8K_3164, e8K_2280, e8K_1713, e8K_2041, e8K_1916, e8K_3165, e8K_3163, e8K_1981, e8K_1145, e8K_1144]
theorem e8ok_1977 : CheckData e8C_1977 e8K_1977 e8P_1977 e8G_1977 e8Ct_1977 e8Kt_1977 e8Q_1977 e8H_1977 := by
  decide +kernel
theorem e8ca_1977 : e8cert.CheckAt ⟨1977, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1977
def e8Ct_1978 : Fin 10 → Mat 10 := ![e8C_1145, e8C_3110, e8C_2282, e8C_2029, e8C_1905, e8C_3166, e8C_3161, e8C_1148, e8C_3164, e8C_1948]
def e8Kt_1978 : Fin 10 → Fin 10 → ℕ := ![e8K_1145, e8K_3110, e8K_2282, e8K_2029, e8K_1905, e8K_3166, e8K_3161, e8K_1148, e8K_3164, e8K_1948]
theorem e8ok_1978 : CheckData e8C_1978 e8K_1978 e8P_1978 e8G_1978 e8Ct_1978 e8Kt_1978 e8Q_1978 e8H_1978 := by
  decide +kernel
theorem e8ca_1978 : e8cert.CheckAt ⟨1978, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1978
def e8Ct_1979 : Fin 10 → Mat 10 := ![e8C_3166, e8C_3167, e8C_1714, e8C_3168, e8C_1909, e8C_1145, e8C_3169, e8C_1149, e8C_3165, e8C_1958]
def e8Kt_1979 : Fin 10 → Fin 10 → ℕ := ![e8K_3166, e8K_3167, e8K_1714, e8K_3168, e8K_1909, e8K_1145, e8K_3169, e8K_1149, e8K_3165, e8K_1958]
theorem e8ok_1979 : CheckData e8C_1979 e8K_1979 e8P_1979 e8G_1979 e8Ct_1979 e8Kt_1979 e8Q_1979 e8H_1979 := by
  decide +kernel
theorem e8ca_1979 : e8cert.CheckAt ⟨1979, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1979
def e8Ct_1980 : Fin 10 → Mat 10 := ![e8C_3112, e8C_1315, e8C_1715, e8C_1206, e8C_1170, e8C_1636, e8C_1146, e8C_1969, e8C_1976, e8C_3170]
def e8Kt_1980 : Fin 10 → Fin 10 → ℕ := ![e8K_3112, e8K_1315, e8K_1715, e8K_1206, e8K_1170, e8K_1636, e8K_1146, e8K_1969, e8K_1976, e8K_3170]
theorem e8ok_1980 : CheckData e8C_1980 e8K_1980 e8P_1980 e8G_1980 e8Ct_1980 e8Kt_1980 e8Q_1980 e8H_1980 := by
  decide +kernel
theorem e8ca_1980 : e8cert.CheckAt ⟨1980, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1980
def e8Ct_1981 : Fin 10 → Mat 10 := ![e8C_3171, e8C_2290, e8C_1716, e8C_2043, e8C_1917, e8C_3172, e8C_3170, e8C_1147, e8C_1977, e8C_1146]
def e8Kt_1981 : Fin 10 → Fin 10 → ℕ := ![e8K_3171, e8K_2290, e8K_1716, e8K_2043, e8K_1917, e8K_3172, e8K_3170, e8K_1147, e8K_1977, e8K_1146]
theorem e8ok_1981 : CheckData e8C_1981 e8K_1981 e8P_1981 e8G_1981 e8Ct_1981 e8Kt_1981 e8Q_1981 e8H_1981 := by
  decide +kernel
theorem e8ca_1981 : e8cert.CheckAt ⟨1981, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1981
def e8Ct_1982 : Fin 10 → Mat 10 := ![e8C_1147, e8C_3114, e8C_2292, e8C_2030, e8C_1906, e8C_3173, e8C_3152, e8C_3171, e8C_1148, e8C_1950]
def e8Kt_1982 : Fin 10 → Fin 10 → ℕ := ![e8K_1147, e8K_3114, e8K_2292, e8K_2030, e8K_1906, e8K_3173, e8K_3152, e8K_3171, e8K_1148, e8K_1950]
theorem e8ok_1982 : CheckData e8C_1982 e8K_1982 e8P_1982 e8G_1982 e8Ct_1982 e8Kt_1982 e8Q_1982 e8H_1982 := by
  decide +kernel
theorem e8ca_1982 : e8cert.CheckAt ⟨1982, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1982
def e8Ct_1983 : Fin 10 → Mat 10 := ![e8C_3173, e8C_3174, e8C_1717, e8C_3175, e8C_1910, e8C_1147, e8C_3176, e8C_3172, e8C_1149, e8C_1960]
def e8Kt_1983 : Fin 10 → Fin 10 → ℕ := ![e8K_3173, e8K_3174, e8K_1717, e8K_3175, e8K_1910, e8K_1147, e8K_3176, e8K_3172, e8K_1149, e8K_1960]
theorem e8ok_1983 : CheckData e8C_1983 e8K_1983 e8P_1983 e8G_1983 e8Ct_1983 e8Kt_1983 e8Q_1983 e8H_1983 := by
  decide +kernel
theorem e8ca_1983 : e8cert.CheckAt ⟨1983, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1983
def e8Ct_1984 : Fin 10 → Mat 10 := ![e8C_1149, e8C_3177, e8C_2298, e8C_3178, e8C_1903, e8C_1148, e8C_3179, e8C_3166, e8C_3173, e8C_3117]
def e8Kt_1984 : Fin 10 → Fin 10 → ℕ := ![e8K_1149, e8K_3177, e8K_2298, e8K_3178, e8K_1903, e8K_1148, e8K_3179, e8K_3166, e8K_3173, e8K_3117]
theorem e8ok_1984 : CheckData e8C_1984 e8K_1984 e8P_1984 e8G_1984 e8Ct_1984 e8Kt_1984 e8Q_1984 e8H_1984 := by
  decide +kernel
theorem e8ca_1984 : e8cert.CheckAt ⟨1984, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1984
def e8Ct_1985 : Fin 10 → Mat 10 := ![e8C_3180, e8C_1149, e8C_2717, e8C_3181, e8C_1911, e8C_1322, e8C_3182, e8C_3167, e8C_3174, e8C_1294]
def e8Kt_1985 : Fin 10 → Fin 10 → ℕ := ![e8K_3180, e8K_1149, e8K_2717, e8K_3181, e8K_1911, e8K_1322, e8K_3182, e8K_3167, e8K_3174, e8K_1294]
theorem e8ok_1985 : CheckData e8C_1985 e8K_1985 e8P_1985 e8G_1985 e8Ct_1985 e8Kt_1985 e8Q_1985 e8H_1985 := by
  decide +kernel
theorem e8ca_1985 : e8cert.CheckAt ⟨1985, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1985
def e8Ct_1986 : Fin 10 → Mat 10 := ![e8C_3178, e8C_3181, e8C_1372, e8C_1149, e8C_1907, e8C_1172, e8C_3183, e8C_3168, e8C_3175, e8C_1195]
def e8Kt_1986 : Fin 10 → Fin 10 → ℕ := ![e8K_3178, e8K_3181, e8K_1372, e8K_1149, e8K_1907, e8K_1172, e8K_3183, e8K_3168, e8K_3175, e8K_1195]
theorem e8ok_1986 : CheckData e8C_1986 e8K_1986 e8P_1986 e8G_1986 e8Ct_1986 e8Kt_1986 e8Q_1986 e8H_1986 := by
  decide +kernel
theorem e8ca_1986 : e8cert.CheckAt ⟨1986, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1986
def e8Ct_1987 : Fin 10 → Mat 10 := ![e8C_3179, e8C_3184, e8C_1719, e8C_3185, e8C_1908, e8C_1972, e8C_1149, e8C_3186, e8C_3176, e8C_1962]
def e8Kt_1987 : Fin 10 → Fin 10 → ℕ := ![e8K_3179, e8K_3184, e8K_1719, e8K_3185, e8K_1908, e8K_1972, e8K_1149, e8K_3186, e8K_3176, e8K_1962]
theorem e8ok_1987 : CheckData e8C_1987 e8K_1987 e8P_1987 e8G_1987 e8Ct_1987 e8Kt_1987 e8Q_1987 e8H_1987 := by
  decide +kernel
theorem e8ca_1987 : e8cert.CheckAt ⟨1987, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1987
def e8Ct_1988 : Fin 10 → Mat 10 := ![e8C_1151, e8C_1326, e8C_2856, e8C_2098, e8C_3053, e8C_3024, e8C_1150, e8C_3187, e8C_3188, e8C_3189]
def e8Kt_1988 : Fin 10 → Fin 10 → ℕ := ![e8K_1151, e8K_1326, e8K_2856, e8K_2098, e8K_3053, e8K_3024, e8K_1150, e8K_3187, e8K_3188, e8K_3189]
theorem e8ok_1988 : CheckData e8C_1988 e8K_1988 e8P_1988 e8G_1988 e8Ct_1988 e8Kt_1988 e8Q_1988 e8H_1988 := by
  decide +kernel
theorem e8ca_1988 : e8cert.CheckAt ⟨1988, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1988
def e8Ct_1989 : Fin 10 → Mat 10 := ![e8C_1152, e8C_1327, e8C_2857, e8C_2099, e8C_1920, e8C_3025, e8C_3190, e8C_1150, e8C_3191, e8C_3192]
def e8Kt_1989 : Fin 10 → Fin 10 → ℕ := ![e8K_1152, e8K_1327, e8K_2857, e8K_2099, e8K_1920, e8K_3025, e8K_3190, e8K_1150, e8K_3191, e8K_3192]
theorem e8ok_1989 : CheckData e8C_1989 e8K_1989 e8P_1989 e8G_1989 e8Ct_1989 e8Kt_1989 e8Q_1989 e8H_1989 := by
  decide +kernel
theorem e8ca_1989 : e8cert.CheckAt ⟨1989, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1989
def e8Ct_1990 : Fin 10 → Mat 10 := ![e8C_1153, e8C_1328, e8C_2858, e8C_2100, e8C_1921, e8C_3026, e8C_3188, e8C_3193, e8C_1150, e8C_3194]
def e8Kt_1990 : Fin 10 → Fin 10 → ℕ := ![e8K_1153, e8K_1328, e8K_2858, e8K_2100, e8K_1921, e8K_3026, e8K_3188, e8K_3193, e8K_1150, e8K_3194]
theorem e8ok_1990 : CheckData e8C_1990 e8K_1990 e8P_1990 e8G_1990 e8Ct_1990 e8Kt_1990 e8Q_1990 e8H_1990 := by
  decide +kernel
theorem e8ca_1990 : e8cert.CheckAt ⟨1990, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1990
def e8Ct_1991 : Fin 10 → Mat 10 := ![e8C_2000, e8C_2320, e8C_3195, e8C_2101, e8C_1918, e8C_3027, e8C_3196, e8C_3192, e8C_3194, e8C_1150]
def e8Kt_1991 : Fin 10 → Fin 10 → ℕ := ![e8K_2000, e8K_2320, e8K_3195, e8K_2101, e8K_1918, e8K_3027, e8K_3196, e8K_3192, e8K_3194, e8K_1150]
theorem e8ok_1991 : CheckData e8C_1991 e8K_1991 e8P_1991 e8G_1991 e8Ct_1991 e8Kt_1991 e8Q_1991 e8H_1991 := by
  decide +kernel
theorem e8ca_1991 : e8cert.CheckAt ⟨1991, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1991
def e8Ct_1992 : Fin 10 → Mat 10 := ![e8C_3187, e8C_1330, e8C_1724, e8C_1211, e8C_2003, e8C_1953, e8C_1995, e8C_1151, e8C_3197, e8C_3198]
def e8Kt_1992 : Fin 10 → Fin 10 → ℕ := ![e8K_3187, e8K_1330, e8K_1724, e8K_1211, e8K_2003, e8K_1953, e8K_1995, e8K_1151, e8K_3197, e8K_3198]
theorem e8ok_1992 : CheckData e8C_1992 e8K_1992 e8P_1992 e8G_1992 e8Ct_1992 e8Kt_1992 e8Q_1992 e8H_1992 := by
  decide +kernel
theorem e8ca_1992 : e8cert.CheckAt ⟨1992, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1992
def e8Ct_1993 : Fin 10 → Mat 10 := ![e8C_3188, e8C_1331, e8C_1725, e8C_1212, e8C_2004, e8C_1954, e8C_1153, e8C_3199, e8C_1151, e8C_3200]
def e8Kt_1993 : Fin 10 → Fin 10 → ℕ := ![e8K_3188, e8K_1331, e8K_1725, e8K_1212, e8K_2004, e8K_1954, e8K_1153, e8K_3199, e8K_1151, e8K_3200]
theorem e8ok_1993 : CheckData e8C_1993 e8K_1993 e8P_1993 e8G_1993 e8Ct_1993 e8Kt_1993 e8Q_1993 e8H_1993 := by
  decide +kernel
theorem e8ca_1993 : e8cert.CheckAt ⟨1993, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1993
def e8Ct_1994 : Fin 10 → Mat 10 := ![e8C_3201, e8C_2327, e8C_1726, e8C_2112, e8C_2005, e8C_1955, e8C_2001, e8C_3202, e8C_3200, e8C_1151]
def e8Kt_1994 : Fin 10 → Fin 10 → ℕ := ![e8K_3201, e8K_2327, e8K_1726, e8K_2112, e8K_2005, e8K_1955, e8K_2001, e8K_3202, e8K_3200, e8K_1151]
theorem e8ok_1994 : CheckData e8C_1994 e8K_1994 e8P_1994 e8G_1994 e8Ct_1994 e8Kt_1994 e8Q_1994 e8H_1994 := by
  decide +kernel
theorem e8ca_1994 : e8cert.CheckAt ⟨1994, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1994
def e8Ct_1995 : Fin 10 → Mat 10 := ![e8C_3190, e8C_1333, e8C_1727, e8C_1214, e8C_2009, e8C_1956, e8C_1152, e8C_1992, e8C_3203, e8C_3204]
def e8Kt_1995 : Fin 10 → Fin 10 → ℕ := ![e8K_3190, e8K_1333, e8K_1727, e8K_1214, e8K_2009, e8K_1956, e8K_1152, e8K_1992, e8K_3203, e8K_3204]
theorem e8ok_1995 : CheckData e8C_1995 e8K_1995 e8P_1995 e8G_1995 e8Ct_1995 e8Kt_1995 e8Q_1995 e8H_1995 := by
  decide +kernel
theorem e8ca_1995 : e8cert.CheckAt ⟨1995, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1995
def e8Ct_1996 : Fin 10 → Mat 10 := ![e8C_3191, e8C_1334, e8C_1728, e8C_1215, e8C_1159, e8C_1957, e8C_3205, e8C_1998, e8C_1152, e8C_3206]
def e8Kt_1996 : Fin 10 → Fin 10 → ℕ := ![e8K_3191, e8K_1334, e8K_1728, e8K_1215, e8K_1159, e8K_1957, e8K_3205, e8K_1998, e8K_1152, e8K_3206]
theorem e8ok_1996 : CheckData e8C_1996 e8K_1996 e8P_1996 e8G_1996 e8Ct_1996 e8Kt_1996 e8Q_1996 e8H_1996 := by
  decide +kernel
theorem e8ca_1996 : e8cert.CheckAt ⟨1996, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1996
def e8Ct_1997 : Fin 10 → Mat 10 := ![e8C_3207, e8C_2334, e8C_1729, e8C_2099, e8C_1920, e8C_1958, e8C_3208, e8C_1154, e8C_3206, e8C_1152]
def e8Kt_1997 : Fin 10 → Fin 10 → ℕ := ![e8K_3207, e8K_2334, e8K_1729, e8K_2099, e8K_1920, e8K_1958, e8K_3208, e8K_1154, e8K_3206, e8K_1152]
theorem e8ok_1997 : CheckData e8C_1997 e8K_1997 e8P_1997 e8G_1997 e8Ct_1997 e8Kt_1997 e8Q_1997 e8H_1997 := by
  decide +kernel
theorem e8ca_1997 : e8cert.CheckAt ⟨1997, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1997
def e8Ct_1998 : Fin 10 → Mat 10 := ![e8C_3193, e8C_1336, e8C_1730, e8C_1216, e8C_1160, e8C_1959, e8C_2748, e8C_1153, e8C_1996, e8C_3209]
def e8Kt_1998 : Fin 10 → Fin 10 → ℕ := ![e8K_3193, e8K_1336, e8K_1730, e8K_1216, e8K_1160, e8K_1959, e8K_2748, e8K_1153, e8K_1996, e8K_3209]
theorem e8ok_1998 : CheckData e8C_1998 e8K_1998 e8P_1998 e8G_1998 e8Ct_1998 e8Kt_1998 e8Q_1998 e8H_1998 := by
  decide +kernel
theorem e8ca_1998 : e8cert.CheckAt ⟨1998, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1998
def e8Ct_1999 : Fin 10 → Mat 10 := ![e8C_3210, e8C_2338, e8C_1731, e8C_2100, e8C_1921, e8C_1960, e8C_3211, e8C_3209, e8C_1154, e8C_1153]
def e8Kt_1999 : Fin 10 → Fin 10 → ℕ := ![e8K_3210, e8K_2338, e8K_1731, e8K_2100, e8K_1921, e8K_1960, e8K_3211, e8K_3209, e8K_1154, e8K_1153]
theorem e8ok_1999 : CheckData e8C_1999 e8K_1999 e8P_1999 e8G_1999 e8Ct_1999 e8Kt_1999 e8Q_1999 e8H_1999 := by
  decide +kernel
theorem e8ca_1999 : e8cert.CheckAt ⟨1999, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_1999

theorem e8chunk39 : ∀ (i : ℕ) (h : i < 5739), 1950 ≤ i → i < 2000 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_1950, e8ca_1951, e8ca_1952, e8ca_1953, e8ca_1954, e8ca_1955, e8ca_1956, e8ca_1957, e8ca_1958, e8ca_1959, e8ca_1960, e8ca_1961, e8ca_1962, e8ca_1963, e8ca_1964, e8ca_1965, e8ca_1966, e8ca_1967, e8ca_1968, e8ca_1969, e8ca_1970, e8ca_1971, e8ca_1972, e8ca_1973, e8ca_1974, e8ca_1975, e8ca_1976, e8ca_1977, e8ca_1978, e8ca_1979, e8ca_1980, e8ca_1981, e8ca_1982, e8ca_1983, e8ca_1984, e8ca_1985, e8ca_1986, e8ca_1987, e8ca_1988, e8ca_1989, e8ca_1990, e8ca_1991, e8ca_1992, e8ca_1993, e8ca_1994, e8ca_1995, e8ca_1996, e8ca_1997, e8ca_1998, e8ca_1999]

end QuiverMutation.COQ3
