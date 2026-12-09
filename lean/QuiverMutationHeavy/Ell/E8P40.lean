import QuiverMutationHeavy.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2000–2049 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2000 : Fin 10 → Mat 10 := ![e8C_1154, e8C_3195, e8C_2340, e8C_2097, e8C_1918, e8C_3136, e8C_3212, e8C_3207, e8C_3210, e8C_1991]
def e8Kt_2000 : Fin 10 → Fin 10 → ℕ := ![e8K_1154, e8K_3195, e8K_2340, e8K_2097, e8K_1918, e8K_3136, e8K_3212, e8K_3207, e8K_3210, e8K_1991]
theorem e8ok_2000 : CheckData e8C_2000 e8K_2000 e8P_2000 e8G_2000 e8Ct_2000 e8Kt_2000 e8Q_2000 e8H_2000 := by
  decide +kernel
theorem e8ca_2000 : e8cert.CheckAt ⟨2000, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2000
def e8Ct_2001 : Fin 10 → Mat 10 := ![e8C_3212, e8C_3213, e8C_1732, e8C_3214, e8C_1919, e8C_1962, e8C_1154, e8C_3215, e8C_3211, e8C_1994]
def e8Kt_2001 : Fin 10 → Fin 10 → ℕ := ![e8K_3212, e8K_3213, e8K_1732, e8K_3214, e8K_1919, e8K_1962, e8K_1154, e8K_3215, e8K_3211, e8K_1994]
theorem e8ok_2001 : CheckData e8C_2001 e8K_2001 e8P_2001 e8G_2001 e8Ct_2001 e8Kt_2001 e8Q_2001 e8H_2001 := by
  decide +kernel
theorem e8ca_2001 : e8cert.CheckAt ⟨2001, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2001
def e8Ct_2002 : Fin 10 → Mat 10 := ![e8C_1155, e8C_1341, e8C_2880, e8C_2117, e8C_1922, e8C_2013, e8C_3053, e8C_3216, e8C_3217, e8C_3218]
def e8Kt_2002 : Fin 10 → Fin 10 → ℕ := ![e8K_1155, e8K_1341, e8K_2880, e8K_2117, e8K_1922, e8K_2013, e8K_3053, e8K_3216, e8K_3217, e8K_3218]
theorem e8ok_2002 : CheckData e8C_2002 e8K_2002 e8P_2002 e8G_2002 e8Ct_2002 e8Kt_2002 e8Q_2002 e8H_2002 := by
  decide +kernel
theorem e8ca_2002 : e8cert.CheckAt ⟨2002, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2002
def e8Ct_2003 : Fin 10 → Mat 10 := ![e8C_3216, e8C_1342, e8C_1734, e8C_1218, e8C_2006, e8C_2014, e8C_1992, e8C_1155, e8C_3219, e8C_3220]
def e8Kt_2003 : Fin 10 → Fin 10 → ℕ := ![e8K_3216, e8K_1342, e8K_1734, e8K_1218, e8K_2006, e8K_2014, e8K_1992, e8K_1155, e8K_3219, e8K_3220]
theorem e8ok_2003 : CheckData e8C_2003 e8K_2003 e8P_2003 e8G_2003 e8Ct_2003 e8Kt_2003 e8Q_2003 e8H_2003 := by
  decide +kernel
theorem e8ca_2003 : e8cert.CheckAt ⟨2003, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2003
def e8Ct_2004 : Fin 10 → Mat 10 := ![e8C_3217, e8C_1343, e8C_1735, e8C_1219, e8C_1157, e8C_2015, e8C_1993, e8C_3221, e8C_1155, e8C_3222]
def e8Kt_2004 : Fin 10 → Fin 10 → ℕ := ![e8K_3217, e8K_1343, e8K_1735, e8K_1219, e8K_1157, e8K_2015, e8K_1993, e8K_3221, e8K_1155, e8K_3222]
theorem e8ok_2004 : CheckData e8C_2004 e8K_2004 e8P_2004 e8G_2004 e8Ct_2004 e8Kt_2004 e8Q_2004 e8H_2004 := by
  decide +kernel
theorem e8ca_2004 : e8cert.CheckAt ⟨2004, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2004
def e8Ct_2005 : Fin 10 → Mat 10 := ![e8C_3223, e8C_2354, e8C_1736, e8C_2117, e8C_1922, e8C_2016, e8C_1994, e8C_3224, e8C_3222, e8C_1155]
def e8Kt_2005 : Fin 10 → Fin 10 → ℕ := ![e8K_3223, e8K_2354, e8K_1736, e8K_2117, e8K_1922, e8K_2016, e8K_1994, e8K_3224, e8K_3222, e8K_1155]
theorem e8ok_2005 : CheckData e8C_2005 e8K_2005 e8P_2005 e8G_2005 e8Ct_2005 e8Kt_2005 e8Q_2005 e8H_2005 := by
  decide +kernel
theorem e8ca_2005 : e8cert.CheckAt ⟨2005, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2005
def e8Ct_2006 : Fin 10 → Mat 10 := ![e8C_3225, e8C_1345, e8C_1737, e8C_1220, e8C_1156, e8C_2017, e8C_2009, e8C_2003, e8C_3226, e8C_3227]
def e8Kt_2006 : Fin 10 → Fin 10 → ℕ := ![e8K_3225, e8K_1345, e8K_1737, e8K_1220, e8K_1156, e8K_2017, e8K_2009, e8K_2003, e8K_3226, e8K_3227]
theorem e8ok_2006 : CheckData e8C_2006 e8K_2006 e8P_2006 e8G_2006 e8Ct_2006 e8Kt_2006 e8Q_2006 e8H_2006 := by
  decide +kernel
theorem e8ca_2006 : e8cert.CheckAt ⟨2006, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2006
def e8Ct_2007 : Fin 10 → Mat 10 := ![e8C_3064, e8C_1346, e8C_1738, e8C_1221, e8C_3228, e8C_2018, e8C_2010, e8C_2008, e8C_1156, e8C_3064]
def e8Kt_2007 : Fin 10 → Fin 10 → ℕ := ![e8K_3064, e8K_1346, e8K_1738, e8K_1221, e8K_3228, e8K_2018, e8K_2010, e8K_2008, e8K_1156, e8K_3064]
theorem e8ok_2007 : CheckData e8C_2007 e8K_2007 e8P_2007 e8G_2007 e8Ct_2007 e8Kt_2007 e8Q_2007 e8H_2007 := by
  decide +kernel
theorem e8ca_2007 : e8cert.CheckAt ⟨2007, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2007
def e8Ct_2008 : Fin 10 → Mat 10 := ![e8C_3065, e8C_1347, e8C_1739, e8C_1222, e8C_2749, e8C_2019, e8C_2012, e8C_1157, e8C_2007, e8C_3065]
def e8Kt_2008 : Fin 10 → Fin 10 → ℕ := ![e8K_3065, e8K_1347, e8K_1739, e8K_1222, e8K_2749, e8K_2019, e8K_2012, e8K_1157, e8K_2007, e8K_3065]
theorem e8ok_2008 : CheckData e8C_2008 e8K_2008 e8P_2008 e8G_2008 e8Ct_2008 e8Kt_2008 e8Q_2008 e8H_2008 := by
  decide +kernel
theorem e8ca_2008 : e8cert.CheckAt ⟨2008, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2008
def e8Ct_2009 : Fin 10 → Mat 10 := ![e8C_3229, e8C_1348, e8C_1740, e8C_1223, e8C_1158, e8C_1673, e8C_1995, e8C_2006, e8C_2762, e8C_3230]
def e8Kt_2009 : Fin 10 → Fin 10 → ℕ := ![e8K_3229, e8K_1348, e8K_1740, e8K_1223, e8K_1158, e8K_1673, e8K_1995, e8K_2006, e8K_2762, e8K_3230]
theorem e8ok_2009 : CheckData e8C_2009 e8K_2009 e8P_2009 e8G_2009 e8Ct_2009 e8Kt_2009 e8Q_2009 e8H_2009 := by
  decide +kernel
theorem e8ca_2009 : e8cert.CheckAt ⟨2009, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2009
def e8Ct_2010 : Fin 10 → Mat 10 := ![e8C_3067, e8C_1349, e8C_1741, e8C_1224, e8C_3231, e8C_2024, e8C_2011, e8C_2007, e8C_1158, e8C_3067]
def e8Kt_2010 : Fin 10 → Fin 10 → ℕ := ![e8K_3067, e8K_1349, e8K_1741, e8K_1224, e8K_3231, e8K_2024, e8K_2011, e8K_2007, e8K_1158, e8K_3067]
theorem e8ok_2010 : CheckData e8C_2010 e8K_2010 e8P_2010 e8G_2010 e8Ct_2010 e8Kt_2010 e8Q_2010 e8H_2010 := by
  decide +kernel
theorem e8ca_2010 : e8cert.CheckAt ⟨2010, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2010
def e8Ct_2011 : Fin 10 → Mat 10 := ![e8C_3068, e8C_1350, e8C_1742, e8C_1225, e8C_2750, e8C_2026, e8C_1159, e8C_2012, e8C_2010, e8C_3068]
def e8Kt_2011 : Fin 10 → Fin 10 → ℕ := ![e8K_3068, e8K_1350, e8K_1742, e8K_1225, e8K_2750, e8K_2026, e8K_1159, e8K_2012, e8K_2010, e8K_3068]
theorem e8ok_2011 : CheckData e8C_2011 e8K_2011 e8P_2011 e8G_2011 e8Ct_2011 e8Kt_2011 e8Q_2011 e8H_2011 := by
  decide +kernel
theorem e8ca_2011 : e8cert.CheckAt ⟨2011, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2011
def e8Ct_2012 : Fin 10 → Mat 10 := ![e8C_3069, e8C_1351, e8C_1743, e8C_1226, e8C_1637, e8C_1640, e8C_1160, e8C_2008, e8C_2011, e8C_3069]
def e8Kt_2012 : Fin 10 → Fin 10 → ℕ := ![e8K_3069, e8K_1351, e8K_1743, e8K_1226, e8K_1637, e8K_1640, e8K_1160, e8K_2008, e8K_2011, e8K_3069]
theorem e8ok_2012 : CheckData e8C_2012 e8K_2012 e8P_2012 e8G_2012 e8Ct_2012 e8Kt_2012 e8Q_2012 e8H_2012 := by
  decide +kernel
theorem e8ca_2012 : e8cert.CheckAt ⟨2012, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2012
def e8Ct_2013 : Fin 10 → Mat 10 := ![e8C_1161, e8C_1352, e8C_2893, e8C_2127, e8C_1928, e8C_3039, e8C_2002, e8C_3232, e8C_3233, e8C_3234]
def e8Kt_2013 : Fin 10 → Fin 10 → ℕ := ![e8K_1161, e8K_1352, e8K_2893, e8K_2127, e8K_1928, e8K_3039, e8K_2002, e8K_3232, e8K_3233, e8K_3234]
theorem e8ok_2013 : CheckData e8C_2013 e8K_2013 e8P_2013 e8G_2013 e8Ct_2013 e8Kt_2013 e8Q_2013 e8H_2013 := by
  decide +kernel
theorem e8ca_2013 : e8cert.CheckAt ⟨2013, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2013
def e8Ct_2014 : Fin 10 → Mat 10 := ![e8C_3232, e8C_1353, e8C_1745, e8C_1228, e8C_2017, e8C_1963, e8C_2003, e8C_1161, e8C_2759, e8C_3235]
def e8Kt_2014 : Fin 10 → Fin 10 → ℕ := ![e8K_3232, e8K_1353, e8K_1745, e8K_1228, e8K_2017, e8K_1963, e8K_2003, e8K_1161, e8K_2759, e8K_3235]
theorem e8ok_2014 : CheckData e8C_2014 e8K_2014 e8P_2014 e8G_2014 e8Ct_2014 e8Kt_2014 e8Q_2014 e8H_2014 := by
  decide +kernel
theorem e8ca_2014 : e8cert.CheckAt ⟨2014, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2014
def e8Ct_2015 : Fin 10 → Mat 10 := ![e8C_3233, e8C_1354, e8C_1746, e8C_1229, e8C_1163, e8C_1964, e8C_2004, e8C_2774, e8C_1161, e8C_3236]
def e8Kt_2015 : Fin 10 → Fin 10 → ℕ := ![e8K_3233, e8K_1354, e8K_1746, e8K_1229, e8K_1163, e8K_1964, e8K_2004, e8K_2774, e8K_1161, e8K_3236]
theorem e8ok_2015 : CheckData e8C_2015 e8K_2015 e8P_2015 e8G_2015 e8Ct_2015 e8Kt_2015 e8Q_2015 e8H_2015 := by
  decide +kernel
theorem e8ca_2015 : e8cert.CheckAt ⟨2015, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2015
def e8Ct_2016 : Fin 10 → Mat 10 := ![e8C_3237, e8C_2369, e8C_1747, e8C_2127, e8C_1928, e8C_1965, e8C_2005, e8C_3238, e8C_3236, e8C_1161]
def e8Kt_2016 : Fin 10 → Fin 10 → ℕ := ![e8K_3237, e8K_2369, e8K_1747, e8K_2127, e8K_1928, e8K_1965, e8K_2005, e8K_3238, e8K_3236, e8K_1161]
theorem e8ok_2016 : CheckData e8C_2016 e8K_2016 e8P_2016 e8G_2016 e8Ct_2016 e8Kt_2016 e8Q_2016 e8H_2016 := by
  decide +kernel
theorem e8ca_2016 : e8cert.CheckAt ⟨2016, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2016
def e8Ct_2017 : Fin 10 → Mat 10 := ![e8C_3239, e8C_1356, e8C_1748, e8C_1230, e8C_1162, e8C_2020, e8C_2006, e8C_2014, e8C_3240, e8C_3241]
def e8Kt_2017 : Fin 10 → Fin 10 → ℕ := ![e8K_3239, e8K_1356, e8K_1748, e8K_1230, e8K_1162, e8K_2020, e8K_2006, e8K_2014, e8K_3240, e8K_3241]
theorem e8ok_2017 : CheckData e8C_2017 e8K_2017 e8P_2017 e8G_2017 e8Ct_2017 e8Kt_2017 e8Q_2017 e8H_2017 := by
  decide +kernel
theorem e8ca_2017 : e8cert.CheckAt ⟨2017, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2017
def e8Ct_2018 : Fin 10 → Mat 10 := ![e8C_3074, e8C_1357, e8C_1749, e8C_1231, e8C_3242, e8C_2021, e8C_2007, e8C_2019, e8C_1162, e8C_3074]
def e8Kt_2018 : Fin 10 → Fin 10 → ℕ := ![e8K_3074, e8K_1357, e8K_1749, e8K_1231, e8K_3242, e8K_2021, e8K_2007, e8K_2019, e8K_1162, e8K_3074]
theorem e8ok_2018 : CheckData e8C_2018 e8K_2018 e8P_2018 e8G_2018 e8Ct_2018 e8Kt_2018 e8Q_2018 e8H_2018 := by
  decide +kernel
theorem e8ca_2018 : e8cert.CheckAt ⟨2018, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2018
def e8Ct_2019 : Fin 10 → Mat 10 := ![e8C_3075, e8C_1358, e8C_1750, e8C_1232, e8C_2751, e8C_2023, e8C_2008, e8C_1163, e8C_2018, e8C_3075]
def e8Kt_2019 : Fin 10 → Fin 10 → ℕ := ![e8K_3075, e8K_1358, e8K_1750, e8K_1232, e8K_2751, e8K_2023, e8K_2008, e8K_1163, e8K_2018, e8K_3075]
theorem e8ok_2019 : CheckData e8C_2019 e8K_2019 e8P_2019 e8G_2019 e8Ct_2019 e8Kt_2019 e8Q_2019 e8H_2019 := by
  decide +kernel
theorem e8ca_2019 : e8cert.CheckAt ⟨2019, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2019
def e8Ct_2020 : Fin 10 → Mat 10 := ![e8C_3243, e8C_1359, e8C_1751, e8C_1233, e8C_1164, e8C_1966, e8C_1673, e8C_2017, e8C_2764, e8C_3244]
def e8Kt_2020 : Fin 10 → Fin 10 → ℕ := ![e8K_3243, e8K_1359, e8K_1751, e8K_1233, e8K_1164, e8K_1966, e8K_1673, e8K_2017, e8K_2764, e8K_3244]
theorem e8ok_2020 : CheckData e8C_2020 e8K_2020 e8P_2020 e8G_2020 e8Ct_2020 e8Kt_2020 e8Q_2020 e8H_2020 := by
  decide +kernel
theorem e8ca_2020 : e8cert.CheckAt ⟨2020, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2020
def e8Ct_2021 : Fin 10 → Mat 10 := ![e8C_3077, e8C_1360, e8C_1752, e8C_1234, e8C_3245, e8C_2022, e8C_2024, e8C_2018, e8C_1164, e8C_3077]
def e8Kt_2021 : Fin 10 → Fin 10 → ℕ := ![e8K_3077, e8K_1360, e8K_1752, e8K_1234, e8K_3245, e8K_2022, e8K_2024, e8K_2018, e8K_1164, e8K_3077]
theorem e8ok_2021 : CheckData e8C_2021 e8K_2021 e8P_2021 e8G_2021 e8Ct_2021 e8Kt_2021 e8Q_2021 e8H_2021 := by
  decide +kernel
theorem e8ca_2021 : e8cert.CheckAt ⟨2021, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2021
def e8Ct_2022 : Fin 10 → Mat 10 := ![e8C_3078, e8C_1361, e8C_1753, e8C_1235, e8C_2752, e8C_1165, e8C_2025, e8C_2023, e8C_2021, e8C_3078]
def e8Kt_2022 : Fin 10 → Fin 10 → ℕ := ![e8K_3078, e8K_1361, e8K_1753, e8K_1235, e8K_2752, e8K_1165, e8K_2025, e8K_2023, e8K_2021, e8K_3078]
theorem e8ok_2022 : CheckData e8C_2022 e8K_2022 e8P_2022 e8G_2022 e8Ct_2022 e8Kt_2022 e8Q_2022 e8H_2022 := by
  decide +kernel
theorem e8ca_2022 : e8cert.CheckAt ⟨2022, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2022
def e8Ct_2023 : Fin 10 → Mat 10 := ![e8C_3079, e8C_1362, e8C_1754, e8C_1236, e8C_1638, e8C_1166, e8C_1640, e8C_2019, e8C_2022, e8C_3079]
def e8Kt_2023 : Fin 10 → Fin 10 → ℕ := ![e8K_3079, e8K_1362, e8K_1754, e8K_1236, e8K_1638, e8K_1166, e8K_1640, e8K_2019, e8K_2022, e8K_3079]
theorem e8ok_2023 : CheckData e8C_2023 e8K_2023 e8P_2023 e8G_2023 e8Ct_2023 e8Kt_2023 e8Q_2023 e8H_2023 := by
  decide +kernel
theorem e8ca_2023 : e8cert.CheckAt ⟨2023, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2023
def e8Ct_2024 : Fin 10 → Mat 10 := ![e8C_3081, e8C_1363, e8C_1755, e8C_1237, e8C_2766, e8C_2025, e8C_2010, e8C_2021, e8C_1167, e8C_3081]
def e8Kt_2024 : Fin 10 → Fin 10 → ℕ := ![e8K_3081, e8K_1363, e8K_1755, e8K_1237, e8K_2766, e8K_2025, e8K_2010, e8K_2021, e8K_1167, e8K_3081]
theorem e8ok_2024 : CheckData e8C_2024 e8K_2024 e8P_2024 e8G_2024 e8Ct_2024 e8Kt_2024 e8Q_2024 e8H_2024 := by
  decide +kernel
theorem e8ca_2024 : e8cert.CheckAt ⟨2024, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2024
def e8Ct_2025 : Fin 10 → Mat 10 := ![e8C_3082, e8C_1364, e8C_1756, e8C_1238, e8C_2753, e8C_1168, e8C_2026, e8C_2022, e8C_2024, e8C_3082]
def e8Kt_2025 : Fin 10 → Fin 10 → ℕ := ![e8K_3082, e8K_1364, e8K_1756, e8K_1238, e8K_2753, e8K_1168, e8K_2026, e8K_2022, e8K_2024, e8K_3082]
theorem e8ok_2025 : CheckData e8C_2025 e8K_2025 e8P_2025 e8G_2025 e8Ct_2025 e8Kt_2025 e8Q_2025 e8H_2025 := by
  decide +kernel
theorem e8ca_2025 : e8cert.CheckAt ⟨2025, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2025
def e8Ct_2026 : Fin 10 → Mat 10 := ![e8C_3083, e8C_1365, e8C_1757, e8C_1239, e8C_1639, e8C_1169, e8C_2011, e8C_1640, e8C_2025, e8C_3083]
def e8Kt_2026 : Fin 10 → Fin 10 → ℕ := ![e8K_3083, e8K_1365, e8K_1757, e8K_1239, e8K_1639, e8K_1169, e8K_2011, e8K_1640, e8K_2025, e8K_3083]
theorem e8ok_2026 : CheckData e8C_2026 e8K_2026 e8P_2026 e8G_2026 e8Ct_2026 e8Kt_2026 e8Q_2026 e8H_2026 := by
  decide +kernel
theorem e8ca_2026 : e8cert.CheckAt ⟨2026, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2026
def e8Ct_2027 : Fin 10 → Mat 10 := ![e8C_1676, e8C_2378, e8C_1172, e8C_1488, e8C_3178, e8C_1171, e8C_3246, e8C_3247, e8C_3248, e8C_3249]
def e8Kt_2027 : Fin 10 → Fin 10 → ℕ := ![e8K_1676, e8K_2378, e8K_1172, e8K_1488, e8K_3178, e8K_1171, e8K_3246, e8K_3247, e8K_3248, e8K_3249]
theorem e8ok_2027 : CheckData e8C_2027 e8K_2027 e8P_2027 e8G_2027 e8Ct_2027 e8Kt_2027 e8Q_2027 e8H_2027 := by
  decide +kernel
theorem e8ca_2027 : e8cert.CheckAt ⟨2027, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2027
def e8Ct_2028 : Fin 10 → Mat 10 := ![e8C_1677, e8C_2379, e8C_1173, e8C_1453, e8C_1971, e8C_3250, e8C_1171, e8C_3251, e8C_3252, e8C_3253]
def e8Kt_2028 : Fin 10 → Fin 10 → ℕ := ![e8K_1677, e8K_2379, e8K_1173, e8K_1453, e8K_1971, e8K_3250, e8K_1171, e8K_3251, e8K_3252, e8K_3253]
theorem e8ok_2028 : CheckData e8C_2028 e8K_2028 e8P_2028 e8G_2028 e8Ct_2028 e8Kt_2028 e8Q_2028 e8H_2028 := by
  decide +kernel
theorem e8ca_2028 : e8cert.CheckAt ⟨2028, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2028
def e8Ct_2029 : Fin 10 → Mat 10 := ![e8C_1678, e8C_2380, e8C_1174, e8C_1469, e8C_1978, e8C_3247, e8C_3254, e8C_1171, e8C_3255, e8C_3256]
def e8Kt_2029 : Fin 10 → Fin 10 → ℕ := ![e8K_1678, e8K_2380, e8K_1174, e8K_1469, e8K_1978, e8K_3247, e8K_3254, e8K_1171, e8K_3255, e8K_3256]
theorem e8ok_2029 : CheckData e8C_2029 e8K_2029 e8P_2029 e8G_2029 e8Ct_2029 e8Kt_2029 e8Q_2029 e8H_2029 := by
  decide +kernel
theorem e8ca_2029 : e8cert.CheckAt ⟨2029, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2029
def e8Ct_2030 : Fin 10 → Mat 10 := ![e8C_1679, e8C_2381, e8C_1175, e8C_1479, e8C_1982, e8C_3248, e8C_3252, e8C_3257, e8C_1171, e8C_3258]
def e8Kt_2030 : Fin 10 → Fin 10 → ℕ := ![e8K_1679, e8K_2381, e8K_1175, e8K_1479, e8K_1982, e8K_3248, e8K_3252, e8K_3257, e8K_1171, e8K_3258]
theorem e8ok_2030 : CheckData e8C_2030 e8K_2030 e8P_2030 e8G_2030 e8Ct_2030 e8Kt_2030 e8Q_2030 e8H_2030 := by
  decide +kernel
theorem e8ca_2030 : e8cert.CheckAt ⟨2030, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2030
def e8Ct_2031 : Fin 10 → Mat 10 := ![e8C_1283, e8C_2382, e8C_2045, e8C_1487, e8C_1951, e8C_3259, e8C_3253, e8C_3256, e8C_3258, e8C_1171]
def e8Kt_2031 : Fin 10 → Fin 10 → ℕ := ![e8K_1283, e8K_2382, e8K_2045, e8K_1487, e8K_1951, e8K_3259, e8K_3253, e8K_3256, e8K_3258, e8K_1171]
theorem e8ok_2031 : CheckData e8C_2031 e8K_2031 e8P_2031 e8G_2031 e8Ct_2031 e8Kt_2031 e8Q_2031 e8H_2031 := by
  decide +kernel
theorem e8ca_2031 : e8cert.CheckAt ⟨2031, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2031
def e8Ct_2032 : Fin 10 → Mat 10 := ![e8C_1938, e8C_1373, e8C_3246, e8C_1177, e8C_3183, e8C_2036, e8C_1172, e8C_3260, e8C_3261, e8C_3262]
def e8Kt_2032 : Fin 10 → Fin 10 → ℕ := ![e8K_1938, e8K_1373, e8K_3246, e8K_1177, e8K_3183, e8K_2036, e8K_1172, e8K_3260, e8K_3261, e8K_3262]
theorem e8ok_2032 : CheckData e8C_2032 e8K_2032 e8P_2032 e8G_2032 e8Ct_2032 e8Kt_2032 e8Q_2032 e8H_2032 := by
  decide +kernel
theorem e8ca_2032 : e8cert.CheckAt ⟨2032, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2032
def e8Ct_2033 : Fin 10 → Mat 10 := ![e8C_1939, e8C_1374, e8C_3247, e8C_1178, e8C_3168, e8C_1174, e8C_3263, e8C_1172, e8C_3264, e8C_3265]
def e8Kt_2033 : Fin 10 → Fin 10 → ℕ := ![e8K_1939, e8K_1374, e8K_3247, e8K_1178, e8K_3168, e8K_1174, e8K_3263, e8K_1172, e8K_3264, e8K_3265]
theorem e8ok_2033 : CheckData e8C_2033 e8K_2033 e8P_2033 e8G_2033 e8Ct_2033 e8Kt_2033 e8Q_2033 e8H_2033 := by
  decide +kernel
theorem e8ca_2033 : e8cert.CheckAt ⟨2033, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2033
def e8Ct_2034 : Fin 10 → Mat 10 := ![e8C_1940, e8C_1375, e8C_3248, e8C_1179, e8C_3175, e8C_1175, e8C_3261, e8C_3266, e8C_1172, e8C_3267]
def e8Kt_2034 : Fin 10 → Fin 10 → ℕ := ![e8K_1940, e8K_1375, e8K_3248, e8K_1179, e8K_3175, e8K_1175, e8K_3261, e8K_3266, e8K_1172, e8K_3267]
theorem e8ok_2034 : CheckData e8C_2034 e8K_2034 e8P_2034 e8G_2034 e8Ct_2034 e8Kt_2034 e8Q_2034 e8H_2034 := by
  decide +kernel
theorem e8ca_2034 : e8cert.CheckAt ⟨2034, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2034
def e8Ct_2035 : Fin 10 → Mat 10 := ![e8C_1941, e8C_2410, e8C_3268, e8C_2055, e8C_3269, e8C_2046, e8C_3270, e8C_3265, e8C_3267, e8C_1172]
def e8Kt_2035 : Fin 10 → Fin 10 → ℕ := ![e8K_1941, e8K_2410, e8K_3268, e8K_2055, e8K_3269, e8K_2046, e8K_3270, e8K_3265, e8K_3267, e8K_1172]
theorem e8ok_2035 : CheckData e8C_2035 e8K_2035 e8P_2035 e8G_2035 e8Ct_2035 e8Kt_2035 e8Q_2035 e8H_2035 := by
  decide +kernel
theorem e8ca_2035 : e8cert.CheckAt ⟨2035, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2035
def e8Ct_2036 : Fin 10 → Mat 10 := ![e8C_1942, e8C_1377, e8C_3250, e8C_1181, e8C_3156, e8C_1173, e8C_2032, e8C_3189, e8C_3271, e8C_3272]
def e8Kt_2036 : Fin 10 → Fin 10 → ℕ := ![e8K_1942, e8K_1377, e8K_3250, e8K_1181, e8K_3156, e8K_1173, e8K_2032, e8K_3189, e8K_3271, e8K_3272]
theorem e8ok_2036 : CheckData e8C_2036 e8K_2036 e8P_2036 e8G_2036 e8Ct_2036 e8Kt_2036 e8Q_2036 e8H_2036 := by
  decide +kernel
theorem e8ca_2036 : e8cert.CheckAt ⟨2036, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2036
def e8Ct_2037 : Fin 10 → Mat 10 := ![e8C_1943, e8C_1378, e8C_3251, e8C_1182, e8C_1968, e8C_3273, e8C_2040, e8C_1173, e8C_3274, e8C_3275]
def e8Kt_2037 : Fin 10 → Fin 10 → ℕ := ![e8K_1943, e8K_1378, e8K_3251, e8K_1182, e8K_1968, e8K_3273, e8K_2040, e8K_1173, e8K_3274, e8K_3275]
theorem e8ok_2037 : CheckData e8C_2037 e8K_2037 e8P_2037 e8G_2037 e8Ct_2037 e8Kt_2037 e8Q_2037 e8H_2037 := by
  decide +kernel
theorem e8ca_2037 : e8cert.CheckAt ⟨2037, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2037
def e8Ct_2038 : Fin 10 → Mat 10 := ![e8C_1944, e8C_1379, e8C_3252, e8C_1183, e8C_1970, e8C_3271, e8C_1175, e8C_3276, e8C_1173, e8C_3277]
def e8Kt_2038 : Fin 10 → Fin 10 → ℕ := ![e8K_1944, e8K_1379, e8K_3252, e8K_1183, e8K_1970, e8K_3271, e8K_1175, e8K_3276, e8K_1173, e8K_3277]
theorem e8ok_2038 : CheckData e8C_2038 e8K_2038 e8P_2038 e8G_2038 e8Ct_2038 e8Kt_2038 e8Q_2038 e8H_2038 := by
  decide +kernel
theorem e8ca_2038 : e8cert.CheckAt ⟨2038, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2038
def e8Ct_2039 : Fin 10 → Mat 10 := ![e8C_1945, e8C_2422, e8C_3278, e8C_1453, e8C_1305, e8C_3279, e8C_1176, e8C_3275, e8C_3277, e8C_1173]
def e8Kt_2039 : Fin 10 → Fin 10 → ℕ := ![e8K_1945, e8K_2422, e8K_3278, e8K_1453, e8K_1305, e8K_3279, e8K_1176, e8K_3275, e8K_3277, e8K_1173]
theorem e8ok_2039 : CheckData e8C_2039 e8K_2039 e8P_2039 e8G_2039 e8Ct_2039 e8Kt_2039 e8Q_2039 e8H_2039 := by
  decide +kernel
theorem e8ca_2039 : e8cert.CheckAt ⟨2039, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2039
def e8Ct_2040 : Fin 10 → Mat 10 := ![e8C_1946, e8C_1381, e8C_3254, e8C_1184, e8C_1975, e8C_3280, e8C_1174, e8C_2037, e8C_3281, e8C_3282]
def e8Kt_2040 : Fin 10 → Fin 10 → ℕ := ![e8K_1946, e8K_1381, e8K_3254, e8K_1184, e8K_1975, e8K_3280, e8K_1174, e8K_2037, e8K_3281, e8K_3282]
theorem e8ok_2040 : CheckData e8C_2040 e8K_2040 e8P_2040 e8G_2040 e8Ct_2040 e8Kt_2040 e8Q_2040 e8H_2040 := by
  decide +kernel
theorem e8ca_2040 : e8cert.CheckAt ⟨2040, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2040
def e8Ct_2041 : Fin 10 → Mat 10 := ![e8C_1947, e8C_1382, e8C_3255, e8C_1185, e8C_1977, e8C_3264, e8C_3283, e8C_2043, e8C_1174, e8C_3284]
def e8Kt_2041 : Fin 10 → Fin 10 → ℕ := ![e8K_1947, e8K_1382, e8K_3255, e8K_1185, e8K_1977, e8K_3264, e8K_3283, e8K_2043, e8K_1174, e8K_3284]
theorem e8ok_2041 : CheckData e8C_2041 e8K_2041 e8P_2041 e8G_2041 e8Ct_2041 e8Kt_2041 e8Q_2041 e8H_2041 := by
  decide +kernel
theorem e8ca_2041 : e8cert.CheckAt ⟨2041, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2041
def e8Ct_2042 : Fin 10 → Mat 10 := ![e8C_1948, e8C_2429, e8C_3285, e8C_1469, e8C_1313, e8C_3286, e8C_3282, e8C_1176, e8C_3284, e8C_1174]
def e8Kt_2042 : Fin 10 → Fin 10 → ℕ := ![e8K_1948, e8K_2429, e8K_3285, e8K_1469, e8K_1313, e8K_3286, e8K_3282, e8K_1176, e8K_3284, e8K_1174]
theorem e8ok_2042 : CheckData e8C_2042 e8K_2042 e8P_2042 e8G_2042 e8Ct_2042 e8Kt_2042 e8Q_2042 e8H_2042 := by
  decide +kernel
theorem e8ca_2042 : e8cert.CheckAt ⟨2042, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2042
def e8Ct_2043 : Fin 10 → Mat 10 := ![e8C_1949, e8C_1384, e8C_3257, e8C_1186, e8C_1981, e8C_3266, e8C_3287, e8C_1175, e8C_2041, e8C_3288]
def e8Kt_2043 : Fin 10 → Fin 10 → ℕ := ![e8K_1949, e8K_1384, e8K_3257, e8K_1186, e8K_1981, e8K_3266, e8K_3287, e8K_1175, e8K_2041, e8K_3288]
theorem e8ok_2043 : CheckData e8C_2043 e8K_2043 e8P_2043 e8G_2043 e8Ct_2043 e8Kt_2043 e8Q_2043 e8H_2043 := by
  decide +kernel
theorem e8ca_2043 : e8cert.CheckAt ⟨2043, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2043
def e8Ct_2044 : Fin 10 → Mat 10 := ![e8C_1950, e8C_2433, e8C_3289, e8C_1479, e8C_1318, e8C_3290, e8C_3277, e8C_3288, e8C_1176, e8C_1175]
def e8Kt_2044 : Fin 10 → Fin 10 → ℕ := ![e8K_1950, e8K_2433, e8K_3289, e8K_1479, e8K_1318, e8K_3290, e8K_3277, e8K_3288, e8K_1176, e8K_1175]
theorem e8ok_2044 : CheckData e8C_2044 e8K_2044 e8P_2044 e8G_2044 e8Ct_2044 e8Kt_2044 e8Q_2044 e8H_2044 := by
  decide +kernel
theorem e8ca_2044 : e8cert.CheckAt ⟨2044, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2044
def e8Ct_2045 : Fin 10 → Mat 10 := ![e8C_1951, e8C_2382, e8C_1176, e8C_1486, e8C_1320, e8C_3291, e8C_3278, e8C_3285, e8C_3289, e8C_2031]
def e8Kt_2045 : Fin 10 → Fin 10 → ℕ := ![e8K_1951, e8K_2382, e8K_1176, e8K_1486, e8K_1320, e8K_3291, e8K_3278, e8K_3285, e8K_3289, e8K_2031]
theorem e8ok_2045 : CheckData e8C_2045 e8K_2045 e8P_2045 e8G_2045 e8Ct_2045 e8Kt_2045 e8Q_2045 e8H_2045 := by
  decide +kernel
theorem e8ca_2045 : e8cert.CheckAt ⟨2045, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2045
def e8Ct_2046 : Fin 10 → Mat 10 := ![e8C_1952, e8C_3292, e8C_3291, e8C_2589, e8C_2303, e8C_1176, e8C_3293, e8C_3286, e8C_3290, e8C_2035]
def e8Kt_2046 : Fin 10 → Fin 10 → ℕ := ![e8K_1952, e8K_3292, e8K_3291, e8K_2589, e8K_2303, e8K_1176, e8K_3293, e8K_3286, e8K_3290, e8K_2035]
theorem e8ok_2046 : CheckData e8C_2046 e8K_2046 e8P_2046 e8G_2046 e8Ct_2046 e8Kt_2046 e8Q_2046 e8H_2046 := by
  decide +kernel
theorem e8ca_2046 : e8cert.CheckAt ⟨2046, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2046
def e8Ct_2047 : Fin 10 → Mat 10 := ![e8C_1187, e8C_1388, e8C_2593, e8C_3260, e8C_2086, e8C_2057, e8C_2050, e8C_1177, e8C_3294, e8C_3295]
def e8Kt_2047 : Fin 10 → Fin 10 → ℕ := ![e8K_1187, e8K_1388, e8K_2593, e8K_3260, e8K_2086, e8K_2057, e8K_2050, e8K_1177, e8K_3294, e8K_3295]
theorem e8ok_2047 : CheckData e8C_2047 e8K_2047 e8P_2047 e8G_2047 e8Ct_2047 e8Kt_2047 e8Q_2047 e8H_2047 := by
  decide +kernel
theorem e8ca_2047 : e8cert.CheckAt ⟨2047, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2047
def e8Ct_2048 : Fin 10 → Mat 10 := ![e8C_1188, e8C_1389, e8C_2578, e8C_3261, e8C_2081, e8C_2058, e8C_1179, e8C_3296, e8C_1177, e8C_3297]
def e8Kt_2048 : Fin 10 → Fin 10 → ℕ := ![e8K_1188, e8K_1389, e8K_2578, e8K_3261, e8K_2081, e8K_2058, e8K_1179, e8K_3296, e8K_1177, e8K_3297]
theorem e8ok_2048 : CheckData e8C_2048 e8K_2048 e8P_2048 e8G_2048 e8Ct_2048 e8Kt_2048 e8Q_2048 e8H_2048 := by
  decide +kernel
theorem e8ca_2048 : e8cert.CheckAt ⟨2048, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2048
def e8Ct_2049 : Fin 10 → Mat 10 := ![e8C_1189, e8C_2441, e8C_2592, e8C_3298, e8C_2085, e8C_2059, e8C_2056, e8C_3299, e8C_3297, e8C_1177]
def e8Kt_2049 : Fin 10 → Fin 10 → ℕ := ![e8K_1189, e8K_2441, e8K_2592, e8K_3298, e8K_2085, e8K_2059, e8K_2056, e8K_3299, e8K_3297, e8K_1177]
theorem e8ok_2049 : CheckData e8C_2049 e8K_2049 e8P_2049 e8G_2049 e8Ct_2049 e8Kt_2049 e8Q_2049 e8H_2049 := by
  decide +kernel
theorem e8ca_2049 : e8cert.CheckAt ⟨2049, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2049

theorem e8chunk40 : ∀ (i : ℕ) (h : i < 5739), 2000 ≤ i → i < 2050 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2000, e8ca_2001, e8ca_2002, e8ca_2003, e8ca_2004, e8ca_2005, e8ca_2006, e8ca_2007, e8ca_2008, e8ca_2009, e8ca_2010, e8ca_2011, e8ca_2012, e8ca_2013, e8ca_2014, e8ca_2015, e8ca_2016, e8ca_2017, e8ca_2018, e8ca_2019, e8ca_2020, e8ca_2021, e8ca_2022, e8ca_2023, e8ca_2024, e8ca_2025, e8ca_2026, e8ca_2027, e8ca_2028, e8ca_2029, e8ca_2030, e8ca_2031, e8ca_2032, e8ca_2033, e8ca_2034, e8ca_2035, e8ca_2036, e8ca_2037, e8ca_2038, e8ca_2039, e8ca_2040, e8ca_2041, e8ca_2042, e8ca_2043, e8ca_2044, e8ca_2045, e8ca_2046, e8ca_2047, e8ca_2048, e8ca_2049]

end QuiverMutation.COQ3
