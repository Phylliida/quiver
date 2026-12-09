import QuiverMutation.COQ3.Ell.E8T

/-! Certificate checks, type `E8^(1,1)`, representatives 2600–2649 (generated). -/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ

def e8Ct_2600 : Fin 10 → Mat 10 := ![e8C_4132, e8C_4125, e8C_3754, e8C_1498, e8C_2787, e8C_2541, e8C_2566, e8C_1494, e8C_4138, e8C_3748]
def e8Kt_2600 : Fin 10 → Fin 10 → ℕ := ![e8K_4132, e8K_4125, e8K_3754, e8K_1498, e8K_2787, e8K_2541, e8K_2566, e8K_1494, e8K_4138, e8K_3748]
theorem e8ok_2600 : CheckData e8C_2600 e8K_2600 e8P_2600 e8G_2600 e8Ct_2600 e8Kt_2600 e8Q_2600 e8H_2600 := by
  decide +kernel
theorem e8ca_2600 : e8cert.CheckAt ⟨2600, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2600
def e8Ct_2601 : Fin 10 → Mat 10 := ![e8C_2408, e8C_4128, e8C_4135, e8C_1496, e8C_2917, e8C_2755, e8C_1495, e8C_3900, e8C_3906, e8C_2772]
def e8Kt_2601 : Fin 10 → Fin 10 → ℕ := ![e8K_2408, e8K_4128, e8K_4135, e8K_1496, e8K_2917, e8K_2755, e8K_1495, e8K_3900, e8K_3906, e8K_2772]
theorem e8ok_2601 : CheckData e8C_2601 e8K_2601 e8P_2601 e8G_2601 e8Ct_2601 e8Kt_2601 e8Q_2601 e8H_2601 := by
  decide +kernel
theorem e8ca_2601 : e8cert.CheckAt ⟨2601, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2601
def e8Ct_2602 : Fin 10 → Mat 10 := ![e8C_2911, e8C_4129, e8C_2599, e8C_1497, e8C_2904, e8C_2542, e8C_4135, e8C_3615, e8C_4118, e8C_3182]
def e8Kt_2602 : Fin 10 → Fin 10 → ℕ := ![e8K_2911, e8K_4129, e8K_2599, e8K_1497, e8K_2904, e8K_2542, e8K_4135, e8K_3615, e8K_4118, e8K_3182]
theorem e8ok_2602 : CheckData e8C_2602 e8K_2602 e8P_2602 e8G_2602 e8Ct_2602 e8Kt_2602 e8Q_2602 e8H_2602 := by
  decide +kernel
theorem e8ca_2602 : e8cert.CheckAt ⟨2602, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2602
def e8Ct_2603 : Fin 10 → Mat 10 := ![e8C_1761, e8C_3328, e8C_1498, e8C_3621, e8C_1759, e8C_2461, e8C_1513, e8C_2512, e8C_2477, e8C_2508]
def e8Kt_2603 : Fin 10 → Fin 10 → ℕ := ![e8K_1761, e8K_3328, e8K_1498, e8K_3621, e8K_1759, e8K_2461, e8K_1513, e8K_2512, e8K_2477, e8K_2508]
theorem e8ok_2603 : CheckData e8C_2603 e8K_2603 e8P_2603 e8G_2603 e8Ct_2603 e8Kt_2603 e8Q_2603 e8H_2603 := by
  decide +kernel
theorem e8ca_2603 : e8cert.CheckAt ⟨2603, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2603
def e8Ct_2604 : Fin 10 → Mat 10 := ![e8C_1758, e8C_3324, e8C_2509, e8C_4138, e8C_1758, e8C_2543, e8C_2568, e8C_2459, e8C_1498, e8C_2509]
def e8Kt_2604 : Fin 10 → Fin 10 → ℕ := ![e8K_1758, e8K_3324, e8K_2509, e8K_4138, e8K_1758, e8K_2543, e8K_2568, e8K_2459, e8K_1498, e8K_2509]
theorem e8ok_2604 : CheckData e8C_2604 e8K_2604 e8P_2604 e8G_2604 e8Ct_2604 e8Kt_2604 e8Q_2604 e8H_2604 := by
  decide +kernel
theorem e8ca_2604 : e8cert.CheckAt ⟨2604, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2604
def e8Ct_2605 : Fin 10 → Mat 10 := ![e8C_1609, e8C_1499, e8C_2097, e8C_2633, e8C_2340, e8C_4139, e8C_3672, e8C_3846, e8C_3865, e8C_4140]
def e8Kt_2605 : Fin 10 → Fin 10 → ℕ := ![e8K_1609, e8K_1499, e8K_2097, e8K_2633, e8K_2340, e8K_4139, e8K_3672, e8K_3846, e8K_3865, e8K_4140]
theorem e8ok_2605 : CheckData e8C_2605 e8K_2605 e8P_2605 e8G_2605 e8Ct_2605 e8Kt_2605 e8Q_2605 e8H_2605 := by
  decide +kernel
theorem e8ca_2605 : e8cert.CheckAt ⟨2605, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2605
def e8Ct_2606 : Fin 10 → Mat 10 := ![e8C_1594, e8C_4139, e8C_1772, e8C_1671, e8C_2242, e8C_1499, e8C_3673, e8C_3847, e8C_3866, e8C_3497]
def e8Kt_2606 : Fin 10 → Fin 10 → ℕ := ![e8K_1594, e8K_4139, e8K_1772, e8K_1671, e8K_2242, e8K_1499, e8K_3673, e8K_3847, e8K_3866, e8K_3497]
theorem e8ok_2606 : CheckData e8C_2606 e8K_2606 e8P_2606 e8G_2606 e8Ct_2606 e8Kt_2606 e8Q_2606 e8H_2606 := by
  decide +kernel
theorem e8ca_2606 : e8cert.CheckAt ⟨2606, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2606
def e8Ct_2607 : Fin 10 → Mat 10 := ![e8C_2159, e8C_3214, e8C_3671, e8C_1788, e8C_1500, e8C_2824, e8C_1732, e8C_3988, e8C_4044, e8C_4141]
def e8Kt_2607 : Fin 10 → Fin 10 → ℕ := ![e8K_2159, e8K_3214, e8K_3671, e8K_1788, e8K_1500, e8K_2824, e8K_1732, e8K_3988, e8K_4044, e8K_4141]
theorem e8ok_2607 : CheckData e8C_2607 e8K_2607 e8P_2607 e8G_2607 e8Ct_2607 e8Kt_2607 e8Q_2607 e8H_2607 := by
  decide +kernel
theorem e8ca_2607 : e8cert.CheckAt ⟨2607, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2607
def e8Ct_2608 : Fin 10 → Mat 10 := ![e8C_2314, e8C_4142, e8C_2277, e8C_2550, e8C_4143, e8C_2919, e8C_2615, e8C_3703, e8C_3648, e8C_1500]
def e8Kt_2608 : Fin 10 → Fin 10 → ℕ := ![e8K_2314, e8K_4142, e8K_2277, e8K_2550, e8K_4143, e8K_2919, e8K_2615, e8K_3703, e8K_3648, e8K_1500]
theorem e8ok_2608 : CheckData e8C_2608 e8K_2608 e8P_2608 e8G_2608 e8Ct_2608 e8Kt_2608 e8Q_2608 e8H_2608 := by
  decide +kernel
theorem e8ca_2608 : e8cert.CheckAt ⟨2608, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2608
def e8Ct_2609 : Fin 10 → Mat 10 := ![e8C_2315, e8C_3375, e8C_2330, e8C_1504, e8C_4144, e8C_2910, e8C_1501, e8C_2478, e8C_2617, e8C_3800]
def e8Kt_2609 : Fin 10 → Fin 10 → ℕ := ![e8K_2315, e8K_3375, e8K_2330, e8K_1504, e8K_4144, e8K_2910, e8K_1501, e8K_2478, e8K_2617, e8K_3800]
theorem e8ok_2609 : CheckData e8C_2609 e8K_2609 e8P_2609 e8G_2609 e8Ct_2609 e8Kt_2609 e8Q_2609 e8H_2609 := by
  decide +kernel
theorem e8ca_2609 : e8cert.CheckAt ⟨2609, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2609
def e8Ct_2610 : Fin 10 → Mat 10 := ![e8C_2316, e8C_3376, e8C_2358, e8C_1505, e8C_2874, e8C_2907, e8C_2643, e8C_2612, e8C_1501, e8C_2888]
def e8Kt_2610 : Fin 10 → Fin 10 → ℕ := ![e8K_2316, e8K_3376, e8K_2358, e8K_1505, e8K_2874, e8K_2907, e8K_2643, e8K_2612, e8K_1501, e8K_2888]
theorem e8ok_2610 : CheckData e8C_2610 e8K_2610 e8P_2610 e8G_2610 e8Ct_2610 e8Kt_2610 e8Q_2610 e8H_2610 := by
  decide +kernel
theorem e8ca_2610 : e8cert.CheckAt ⟨2610, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2610
def e8Ct_2611 : Fin 10 → Mat 10 := ![e8C_2317, e8C_4145, e8C_2171, e8C_1740, e8C_1861, e8C_2909, e8C_3474, e8C_1503, e8C_2888, e8C_1501]
def e8Kt_2611 : Fin 10 → Fin 10 → ℕ := ![e8K_2317, e8K_4145, e8K_2171, e8K_1740, e8K_1861, e8K_2909, e8K_3474, e8K_1503, e8K_2888, e8K_1501]
theorem e8ok_2611 : CheckData e8C_2611 e8K_2611 e8P_2611 e8G_2611 e8Ct_2611 e8Kt_2611 e8Q_2611 e8H_2611 := by
  decide +kernel
theorem e8ca_2611 : e8cert.CheckAt ⟨2611, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2611
def e8Ct_2612 : Fin 10 → Mat 10 := ![e8C_2318, e8C_3378, e8C_2373, e8C_1506, e8C_2876, e8C_2911, e8C_2542, e8C_1502, e8C_2610, e8C_2897]
def e8Kt_2612 : Fin 10 → Fin 10 → ℕ := ![e8K_2318, e8K_3378, e8K_2373, e8K_1506, e8K_2876, e8K_2911, e8K_2542, e8K_1502, e8K_2610, e8K_2897]
theorem e8ok_2612 : CheckData e8C_2612 e8K_2612 e8P_2612 e8G_2612 e8Ct_2612 e8Kt_2612 e8Q_2612 e8H_2612 := by
  decide +kernel
theorem e8ca_2612 : e8cert.CheckAt ⟨2612, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2612
def e8Ct_2613 : Fin 10 → Mat 10 := ![e8C_2319, e8C_4146, e8C_2180, e8C_1751, e8C_1862, e8C_2913, e8C_3456, e8C_2897, e8C_1503, e8C_1502]
def e8Kt_2613 : Fin 10 → Fin 10 → ℕ := ![e8K_2319, e8K_4146, e8K_2180, e8K_1751, e8K_1862, e8K_2913, e8K_3456, e8K_2897, e8K_1503, e8K_1502]
theorem e8ok_2613 : CheckData e8C_2613 e8K_2613 e8P_2613 e8G_2613 e8Ct_2613 e8Kt_2613 e8Q_2613 e8H_2613 := by
  decide +kernel
theorem e8ca_2613 : e8cert.CheckAt ⟨2613, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2613
def e8Ct_2614 : Fin 10 → Mat 10 := ![e8C_2320, e8C_1503, e8C_4140, e8C_2634, e8C_1609, e8C_2716, e8C_4147, e8C_4145, e8C_4146, e8C_2101]
def e8Kt_2614 : Fin 10 → Fin 10 → ℕ := ![e8K_2320, e8K_1503, e8K_4140, e8K_2634, e8K_1609, e8K_2716, e8K_4147, e8K_4145, e8K_4146, e8K_2101]
theorem e8ok_2614 : CheckData e8C_2614 e8K_2614 e8P_2614 e8G_2614 e8Ct_2614 e8Kt_2614 e8Q_2614 e8H_2614 := by
  decide +kernel
theorem e8ca_2614 : e8cert.CheckAt ⟨2614, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2614
def e8Ct_2615 : Fin 10 → Mat 10 := ![e8C_2321, e8C_4147, e8C_2155, e8C_2802, e8C_2991, e8C_2918, e8C_1503, e8C_3431, e8C_3456, e8C_2608]
def e8Kt_2615 : Fin 10 → Fin 10 → ℕ := ![e8K_2321, e8K_4147, e8K_2155, e8K_2802, e8K_2991, e8K_2918, e8K_1503, e8K_3431, e8K_3456, e8K_2608]
theorem e8ok_2615 : CheckData e8C_2615 e8K_2615 e8P_2615 e8G_2615 e8Ct_2615 e8Kt_2615 e8Q_2615 e8H_2615 := by
  decide +kernel
theorem e8ca_2615 : e8cert.CheckAt ⟨2615, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2615
def e8Ct_2616 : Fin 10 → Mat 10 := ![e8C_2482, e8C_1508, e8C_2114, e8C_4148, e8C_2642, e8C_2467, e8C_2105, e8C_3392, e8C_3342, e8C_2109]
def e8Kt_2616 : Fin 10 → Fin 10 → ℕ := ![e8K_2482, e8K_1508, e8K_2114, e8K_4148, e8K_2642, e8K_2467, e8K_2105, e8K_3392, e8K_3342, e8K_2109]
theorem e8ok_2616 : CheckData e8C_2616 e8K_2616 e8P_2616 e8G_2616 e8Ct_2616 e8Kt_2616 e8Q_2616 e8H_2616 := by
  decide +kernel
theorem e8ca_2616 : e8cert.CheckAt ⟨2616, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2616
def e8Ct_2617 : Fin 10 → Mat 10 := ![e8C_4000, e8C_4148, e8C_3763, e8C_1508, e8C_2643, e8C_2468, e8C_2609, e8C_3787, e8C_4037, e8C_2323]
def e8Kt_2617 : Fin 10 → Fin 10 → ℕ := ![e8K_4000, e8K_4148, e8K_3763, e8K_1508, e8K_2643, e8K_2468, e8K_2609, e8K_3787, e8K_4037, e8K_2323]
theorem e8ok_2617 : CheckData e8C_2617 e8K_2617 e8P_2617 e8G_2617 e8Ct_2617 e8Kt_2617 e8Q_2617 e8H_2617 := by
  decide +kernel
theorem e8ca_2617 : e8cert.CheckAt ⟨2617, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2617
def e8Ct_2618 : Fin 10 → Mat 10 := ![e8C_2521, e8C_1510, e8C_2122, e8C_4149, e8C_2119, e8C_2470, e8C_3321, e8C_3388, e8C_1511, e8C_2111]
def e8Kt_2618 : Fin 10 → Fin 10 → ℕ := ![e8K_2521, e8K_1510, e8K_2122, e8K_4149, e8K_2119, e8K_2470, e8K_3321, e8K_3388, e8K_1511, e8K_2111]
theorem e8ok_2618 : CheckData e8C_2618 e8K_2618 e8P_2618 e8G_2618 e8Ct_2618 e8Kt_2618 e8Q_2618 e8H_2618 := by
  decide +kernel
theorem e8ca_2618 : e8cert.CheckAt ⟨2618, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2618
def e8Ct_2619 : Fin 10 → Mat 10 := ![e8C_4052, e8C_4149, e8C_3824, e8C_1510, e8C_2640, e8C_2471, e8C_3809, e8C_3975, e8C_1512, e8C_2325]
def e8Kt_2619 : Fin 10 → Fin 10 → ℕ := ![e8K_4052, e8K_4149, e8K_3824, e8K_1510, e8K_2640, e8K_2471, e8K_3809, e8K_3975, e8K_1512, e8K_2325]
theorem e8ok_2619 : CheckData e8C_2619 e8K_2619 e8P_2619 e8G_2619 e8Ct_2619 e8Kt_2619 e8Q_2619 e8H_2619 := by
  decide +kernel
theorem e8ca_2619 : e8cert.CheckAt ⟨2619, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2619
def e8Ct_2620 : Fin 10 → Mat 10 := ![e8C_4150, e8C_1512, e8C_4151, e8C_1511, e8C_2644, e8C_2472, e8C_3889, e8C_4152, e8C_4149, e8C_3390]
def e8Kt_2620 : Fin 10 → Fin 10 → ℕ := ![e8K_4150, e8K_1512, e8K_4151, e8K_1511, e8K_2644, e8K_2472, e8K_3889, e8K_4152, e8K_4149, e8K_3390]
theorem e8ok_2620 : CheckData e8C_2620 e8K_2620 e8P_2620 e8G_2620 e8Ct_2620 e8Kt_2620 e8Q_2620 e8H_2620 := by
  decide +kernel
theorem e8ca_2620 : e8cert.CheckAt ⟨2620, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2620
def e8Ct_2621 : Fin 10 → Mat 10 := ![e8C_2562, e8C_1513, e8C_3316, e8C_4152, e8C_2090, e8C_2473, e8C_3301, e8C_1511, e8C_3328, e8C_3392]
def e8Kt_2621 : Fin 10 → Fin 10 → ℕ := ![e8K_2562, e8K_1513, e8K_3316, e8K_4152, e8K_2090, e8K_2473, e8K_3301, e8K_1511, e8K_3328, e8K_3392]
theorem e8ok_2621 : CheckData e8C_2621 e8K_2621 e8P_2621 e8G_2621 e8Ct_2621 e8Kt_2621 e8Q_2621 e8H_2621 := by
  decide +kernel
theorem e8ca_2621 : e8cert.CheckAt ⟨2621, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2621
def e8Ct_2622 : Fin 10 → Mat 10 := ![e8C_1512, e8C_4150, e8C_4078, e8C_2550, e8C_4153, e8C_3983, e8C_4154, e8C_4098, e8C_4052, e8C_2326]
def e8Kt_2622 : Fin 10 → Fin 10 → ℕ := ![e8K_1512, e8K_4150, e8K_4078, e8K_2550, e8K_4153, e8K_3983, e8K_4154, e8K_4098, e8K_4052, e8K_2326]
theorem e8ok_2622 : CheckData e8C_2622 e8K_2622 e8P_2622 e8G_2622 e8Ct_2622 e8Kt_2622 e8Q_2622 e8H_2622 := by
  decide +kernel
theorem e8ca_2622 : e8cert.CheckAt ⟨2622, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2622
def e8Ct_2623 : Fin 10 → Mat 10 := ![e8C_4078, e8C_4151, e8C_1512, e8C_1675, e8C_2364, e8C_2475, e8C_3816, e8C_4155, e8C_3824, e8C_1620]
def e8Kt_2623 : Fin 10 → Fin 10 → ℕ := ![e8K_4078, e8K_4151, e8K_1512, e8K_1675, e8K_2364, e8K_2475, e8K_3816, e8K_4155, e8K_3824, e8K_1620]
theorem e8ok_2623 : CheckData e8C_2623 e8K_2623 e8P_2623 e8G_2623 e8Ct_2623 e8Kt_2623 e8Q_2623 e8H_2623 := by
  decide +kernel
theorem e8ca_2623 : e8cert.CheckAt ⟨2623, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2623
def e8Ct_2624 : Fin 10 → Mat 10 := ![e8C_4098, e8C_4152, e8C_4156, e8C_1513, e8C_2646, e8C_2476, e8C_3818, e8C_1512, e8C_3621, e8C_3787]
def e8Kt_2624 : Fin 10 → Fin 10 → ℕ := ![e8K_4098, e8K_4152, e8K_4156, e8K_1513, e8K_2646, e8K_2476, e8K_3818, e8K_1512, e8K_3621, e8K_3787]
theorem e8ok_2624 : CheckData e8C_2624 e8K_2624 e8P_2624 e8G_2624 e8Ct_2624 e8Kt_2624 e8Q_2624 e8H_2624 := by
  decide +kernel
theorem e8ca_2624 : e8cert.CheckAt ⟨2624, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2624
def e8Ct_2625 : Fin 10 → Mat 10 := ![e8C_2890, e8C_3403, e8C_2356, e8C_1516, e8C_2863, e8C_2480, e8C_2929, e8C_2629, e8C_1518, e8C_2332]
def e8Kt_2625 : Fin 10 → Fin 10 → ℕ := ![e8K_2890, e8K_3403, e8K_2356, e8K_1516, e8K_2863, e8K_2480, e8K_2929, e8K_2629, e8K_1518, e8K_2332]
theorem e8ok_2625 : CheckData e8C_2625 e8K_2625 e8P_2625 e8G_2625 e8Ct_2625 e8Kt_2625 e8Q_2625 e8H_2625 := by
  decide +kernel
theorem e8ca_2625 : e8cert.CheckAt ⟨2625, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2625
def e8Ct_2626 : Fin 10 → Mat 10 := ![e8C_3230, e8C_1518, e8C_3229, e8C_1517, e8C_3370, e8C_2481, e8C_3395, e8C_1524, e8C_3403, e8C_3377]
def e8Kt_2626 : Fin 10 → Fin 10 → ℕ := ![e8K_3230, e8K_1518, e8K_3229, e8K_1517, e8K_3370, e8K_2481, e8K_3395, e8K_1524, e8K_3403, e8K_3377]
theorem e8ok_2626 : CheckData e8C_2626 e8K_2626 e8P_2626 e8G_2626 e8Ct_2626 e8Kt_2626 e8Q_2626 e8H_2626 := by
  decide +kernel
theorem e8ca_2626 : e8cert.CheckAt ⟨2626, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2626
def e8Ct_2627 : Fin 10 → Mat 10 := ![e8C_1518, e8C_3230, e8C_2171, e8C_1740, e8C_1861, e8C_3996, e8C_2872, e8C_1526, e8C_2890, e8C_2333]
def e8Kt_2627 : Fin 10 → Fin 10 → ℕ := ![e8K_1518, e8K_3230, e8K_2171, e8K_1740, e8K_1861, e8K_3996, e8K_2872, e8K_1526, e8K_2890, e8K_2333]
theorem e8ok_2627 : CheckData e8C_2627 e8K_2627 e8P_2627 e8G_2627 e8Ct_2627 e8Kt_2627 e8Q_2627 e8H_2627 := by
  decide +kernel
theorem e8ca_2627 : e8cert.CheckAt ⟨2627, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2627
def e8Ct_2628 : Fin 10 → Mat 10 := ![e8C_2872, e8C_3395, e8C_4144, e8C_1519, e8C_2862, e8C_2485, e8C_1518, e8C_2639, e8C_2924, e8C_3800]
def e8Kt_2628 : Fin 10 → Fin 10 → ℕ := ![e8K_2872, e8K_3395, e8K_4144, e8K_1519, e8K_2862, e8K_2485, e8K_1518, e8K_2639, e8K_2924, e8K_3800]
theorem e8ok_2628 : CheckData e8C_2628 e8K_2628 e8P_2628 e8G_2628 e8Ct_2628 e8Kt_2628 e8Q_2628 e8H_2628 := by
  decide +kernel
theorem e8ca_2628 : e8cert.CheckAt ⟨2628, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2628
def e8Ct_2629 : Fin 10 → Mat 10 := ![e8C_2899, e8C_3407, e8C_2371, e8C_1520, e8C_2864, e8C_2488, e8C_2463, e8C_1522, e8C_2625, e8C_2336]
def e8Kt_2629 : Fin 10 → Fin 10 → ℕ := ![e8K_2899, e8K_3407, e8K_2371, e8K_1520, e8K_2864, e8K_2488, e8K_2463, e8K_1522, e8K_2625, e8K_2336]
theorem e8ok_2629 : CheckData e8C_2629 e8K_2629 e8P_2629 e8G_2629 e8Ct_2629 e8Kt_2629 e8Q_2629 e8H_2629 := by
  decide +kernel
theorem e8ca_2629 : e8cert.CheckAt ⟨2629, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2629
def e8Ct_2630 : Fin 10 → Mat 10 := ![e8C_3244, e8C_1522, e8C_3243, e8C_1521, e8C_3371, e8C_2489, e8C_3368, e8C_3407, e8C_1524, e8C_3379]
def e8Kt_2630 : Fin 10 → Fin 10 → ℕ := ![e8K_3244, e8K_1522, e8K_3243, e8K_1521, e8K_3371, e8K_2489, e8K_3368, e8K_3407, e8K_1524, e8K_3379]
theorem e8ok_2630 : CheckData e8C_2630 e8K_2630 e8P_2630 e8G_2630 e8Ct_2630 e8Kt_2630 e8Q_2630 e8H_2630 := by
  decide +kernel
theorem e8ca_2630 : e8cert.CheckAt ⟨2630, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2630
def e8Ct_2631 : Fin 10 → Mat 10 := ![e8C_1522, e8C_3244, e8C_2180, e8C_1751, e8C_1862, e8C_4009, e8C_2833, e8C_2899, e8C_1526, e8C_2337]
def e8Kt_2631 : Fin 10 → Fin 10 → ℕ := ![e8K_1522, e8K_3244, e8K_2180, e8K_1751, e8K_1862, e8K_4009, e8K_2833, e8K_2899, e8K_1526, e8K_2337]
theorem e8ok_2631 : CheckData e8C_2631 e8K_2631 e8P_2631 e8G_2631 e8Ct_2631 e8Kt_2631 e8Q_2631 e8H_2631 := by
  decide +kernel
theorem e8ca_2631 : e8cert.CheckAt ⟨2631, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2631
def e8Ct_2632 : Fin 10 → Mat 10 := ![e8C_2833, e8C_3368, e8C_3931, e8C_1523, e8C_2860, e8C_2493, e8C_1522, e8C_2922, e8C_1528, e8C_3809]
def e8Kt_2632 : Fin 10 → Fin 10 → ℕ := ![e8K_2833, e8K_3368, e8K_3931, e8K_1523, e8K_2860, e8K_2493, e8K_1522, e8K_2922, e8K_1528, e8K_3809]
theorem e8ok_2632 : CheckData e8C_2632 e8K_2632 e8P_2632 e8G_2632 e8Ct_2632 e8Kt_2632 e8Q_2632 e8H_2632 := by
  decide +kernel
theorem e8ca_2632 : e8cert.CheckAt ⟨2632, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2632
def e8Ct_2633 : Fin 10 → Mat 10 := ![e8C_1524, e8C_1526, e8C_3080, e8C_1673, e8C_2605, e8C_4015, e8C_3158, e8C_3230, e8C_3244, e8C_3380]
def e8Kt_2633 : Fin 10 → Fin 10 → ℕ := ![e8K_1524, e8K_1526, e8K_3080, e8K_1673, e8K_2605, e8K_4015, e8K_3158, e8K_3230, e8K_3244, e8K_3380]
theorem e8ok_2633 : CheckData e8C_2633 e8K_2633 e8P_2633 e8G_2633 e8Ct_2633 e8Kt_2633 e8Q_2633 e8H_2633 := by
  decide +kernel
theorem e8ca_2633 : e8cert.CheckAt ⟨2633, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2633
def e8Ct_2634 : Fin 10 → Mat 10 := ![e8C_3080, e8C_1527, e8C_1524, e8C_1673, e8C_3372, e8C_2495, e8C_4157, e8C_3229, e8C_3243, e8C_2614]
def e8Kt_2634 : Fin 10 → Fin 10 → ℕ := ![e8K_3080, e8K_1527, e8K_1524, e8K_1673, e8K_3372, e8K_2495, e8K_4157, e8K_3229, e8K_3243, e8K_2614]
theorem e8ok_2634 : CheckData e8C_2634 e8K_2634 e8P_2634 e8G_2634 e8Ct_2634 e8Kt_2634 e8Q_2634 e8H_2634 := by
  decide +kernel
theorem e8ca_2634 : e8cert.CheckAt ⟨2634, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2634
def e8Ct_2635 : Fin 10 → Mat 10 := ![e8C_3158, e8C_1528, e8C_4158, e8C_1525, e8C_3369, e8C_2497, e8C_1524, e8C_3335, e8C_3368, e8C_4159]
def e8Kt_2635 : Fin 10 → Fin 10 → ℕ := ![e8K_3158, e8K_1528, e8K_4158, e8K_1525, e8K_3369, e8K_2497, e8K_1524, e8K_3335, e8K_3368, e8K_4159]
theorem e8ok_2635 : CheckData e8C_2635 e8K_2635 e8P_2635 e8G_2635 e8Ct_2635 e8Kt_2635 e8Q_2635 e8H_2635 := by
  decide +kernel
theorem e8ca_2635 : e8cert.CheckAt ⟨2635, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2635
def e8Ct_2636 : Fin 10 → Mat 10 := ![e8C_1528, e8C_3158, e8C_2843, e8C_1709, e8C_1860, e8C_4028, e8C_1526, e8C_2813, e8C_2833, e8C_3812]
def e8Kt_2636 : Fin 10 → Fin 10 → ℕ := ![e8K_1528, e8K_3158, e8K_2843, e8K_1709, e8K_1860, e8K_4028, e8K_1526, e8K_2813, e8K_2833, e8K_3812]
theorem e8ok_2636 : CheckData e8C_2636 e8K_2636 e8P_2636 e8G_2636 e8Ct_2636 e8Kt_2636 e8Q_2636 e8H_2636 := by
  decide +kernel
theorem e8ca_2636 : e8cert.CheckAt ⟨2636, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2636
def e8Ct_2637 : Fin 10 → Mat 10 := ![e8C_2155, e8C_4157, e8C_2638, e8C_2209, e8C_2321, e8C_2504, e8C_1527, e8C_3429, e8C_3454, e8C_2731]
def e8Kt_2637 : Fin 10 → Fin 10 → ℕ := ![e8K_2155, e8K_4157, e8K_2638, e8K_2209, e8K_2321, e8K_2504, e8K_1527, e8K_3429, e8K_3454, e8K_2731]
theorem e8ok_2637 : CheckData e8C_2637 e8K_2637 e8P_2637 e8G_2637 e8Ct_2637 e8Kt_2637 e8Q_2637 e8H_2637 := by
  decide +kernel
theorem e8ca_2637 : e8cert.CheckAt ⟨2637, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2637
def e8Ct_2638 : Fin 10 → Mat 10 := ![e8C_2843, e8C_4158, e8C_1528, e8C_2424, e8C_2861, e8C_2505, e8C_2637, e8C_4160, e8C_3931, e8C_4161]
def e8Kt_2638 : Fin 10 → Fin 10 → ℕ := ![e8K_2843, e8K_4158, e8K_1528, e8K_2424, e8K_2861, e8K_2505, e8K_2637, e8K_4160, e8K_3931, e8K_4161]
theorem e8ok_2638 : CheckData e8C_2638 e8K_2638 e8P_2638 e8G_2638 e8Ct_2638 e8Kt_2638 e8Q_2638 e8H_2638 := by
  decide +kernel
theorem e8ca_2638 : e8cert.CheckAt ⟨2638, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2638
def e8Ct_2639 : Fin 10 → Mat 10 := ![e8C_2813, e8C_3335, e8C_3215, e8C_1529, e8C_2859, e8C_2506, e8C_2628, e8C_1528, e8C_2902, e8C_3818]
def e8Kt_2639 : Fin 10 → Fin 10 → ℕ := ![e8K_2813, e8K_3335, e8K_3215, e8K_1529, e8K_2859, e8K_2506, e8K_2628, e8K_1528, e8K_2902, e8K_3818]
theorem e8ok_2639 : CheckData e8C_2639 e8K_2639 e8P_2639 e8G_2639 e8Ct_2639 e8Kt_2639 e8Q_2639 e8H_2639 := by
  decide +kernel
theorem e8ca_2639 : e8cert.CheckAt ⟨2639, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2639
def e8Ct_2640 : Fin 10 → Mat 10 := ![e8C_2347, e8C_3398, e8C_2352, e8C_1531, e8C_2886, e8C_1536, e8C_2925, e8C_2619, e8C_1530, e8C_2882]
def e8Kt_2640 : Fin 10 → Fin 10 → ℕ := ![e8K_2347, e8K_3398, e8K_2352, e8K_1531, e8K_2886, e8K_1536, e8K_2925, e8K_2619, e8K_1530, e8K_2882]
theorem e8ok_2640 : CheckData e8C_2640 e8K_2640 e8P_2640 e8G_2640 e8Ct_2640 e8Kt_2640 e8Q_2640 e8H_2640 := by
  decide +kernel
theorem e8ca_2640 : e8cert.CheckAt ⟨2640, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2640
def e8Ct_2641 : Fin 10 → Mat 10 := ![e8C_2348, e8C_4162, e8C_2176, e8C_1746, e8C_1874, e8C_1744, e8C_2927, e8C_3451, e8C_2882, e8C_1530]
def e8Kt_2641 : Fin 10 → Fin 10 → ℕ := ![e8K_2348, e8K_4162, e8K_2176, e8K_1746, e8K_1874, e8K_1744, e8K_2927, e8K_3451, e8K_2882, e8K_1530]
theorem e8ok_2641 : CheckData e8C_2641 e8K_2641 e8P_2641 e8G_2641 e8Ct_2641 e8Kt_2641 e8Q_2641 e8H_2641 := by
  decide +kernel
theorem e8ca_2641 : e8cert.CheckAt ⟨2641, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2641
def e8Ct_2642 : Fin 10 → Mat 10 := ![e8C_2529, e8C_1533, e8C_2116, e8C_4163, e8C_2106, e8C_2536, e8C_2616, e8C_3317, e8C_3337, e8C_2121]
def e8Kt_2642 : Fin 10 → Fin 10 → ℕ := ![e8K_2529, e8K_1533, e8K_2116, e8K_4163, e8K_2106, e8K_2536, e8K_2616, e8K_3317, e8K_3337, e8K_2121]
theorem e8ok_2642 : CheckData e8C_2642 e8K_2642 e8P_2642 e8G_2642 e8Ct_2642 e8Kt_2642 e8Q_2642 e8H_2642 := by
  decide +kernel
theorem e8ca_2642 : e8cert.CheckAt ⟨2642, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2642
def e8Ct_2643 : Fin 10 → Mat 10 := ![e8C_4061, e8C_4163, e8C_3765, e8C_1533, e8C_2610, e8C_2542, e8C_2617, e8C_3839, e8C_4118, e8C_2350]
def e8Kt_2643 : Fin 10 → Fin 10 → ℕ := ![e8K_4061, e8K_4163, e8K_3765, e8K_1533, e8K_2610, e8K_2542, e8K_2617, e8K_3839, e8K_4118, e8K_2350]
theorem e8ok_2643 : CheckData e8C_2643 e8K_2643 e8P_2643 e8G_2643 e8Ct_2643 e8Kt_2643 e8Q_2643 e8H_2643 := by
  decide +kernel
theorem e8ca_2643 : e8cert.CheckAt ⟨2643, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2643
def e8Ct_2644 : Fin 10 → Mat 10 := ![e8C_3236, e8C_1536, e8C_3233, e8C_1535, e8C_3396, e8C_2127, e8C_2620, e8C_3363, e8C_3398, e8C_3399]
def e8Kt_2644 : Fin 10 → Fin 10 → ℕ := ![e8K_3236, e8K_1536, e8K_3233, e8K_1535, e8K_3396, e8K_2127, e8K_2620, e8K_3363, e8K_3398, e8K_3399]
theorem e8ok_2644 : CheckData e8C_2644 e8K_2644 e8P_2644 e8G_2644 e8Ct_2644 e8Kt_2644 e8Q_2644 e8H_2644 := by
  decide +kernel
theorem e8ca_2644 : e8cert.CheckAt ⟨2644, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2644
def e8Ct_2645 : Fin 10 → Mat 10 := ![e8C_1536, e8C_3236, e8C_2176, e8C_1746, e8C_1874, e8C_1747, e8C_4153, e8C_2829, e8C_2886, e8C_2353]
def e8Kt_2645 : Fin 10 → Fin 10 → ℕ := ![e8K_1536, e8K_3236, e8K_2176, e8K_1746, e8K_1874, e8K_1747, e8K_4153, e8K_2829, e8K_2886, e8K_2353]
theorem e8ok_2645 : CheckData e8C_2645 e8K_2645 e8P_2645 e8G_2645 e8Ct_2645 e8Kt_2645 e8Q_2645 e8H_2645 := by
  decide +kernel
theorem e8ca_2645 : e8cert.CheckAt ⟨2645, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2645
def e8Ct_2646 : Fin 10 → Mat 10 := ![e8C_2829, e8C_3363, e8C_3922, e8C_1537, e8C_2881, e8C_1780, e8C_2624, e8C_1536, e8C_2903, e8C_3839]
def e8Kt_2646 : Fin 10 → Fin 10 → ℕ := ![e8K_2829, e8K_3363, e8K_3922, e8K_1537, e8K_2881, e8K_1780, e8K_2624, e8K_1536, e8K_2903, e8K_3839]
theorem e8ok_2646 : CheckData e8C_2646 e8K_2646 e8P_2646 e8G_2646 e8Ct_2646 e8Kt_2646 e8Q_2646 e8H_2646 := by
  decide +kernel
theorem e8ca_2646 : e8cert.CheckAt ⟨2646, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2646
def e8Ct_2647 : Fin 10 → Mat 10 := ![e8C_2777, e8C_1549, e8C_1801, e8C_3869, e8C_3739, e8C_2651, e8C_1545, e8C_4164, e8C_4165, e8C_4166]
def e8Kt_2647 : Fin 10 → Fin 10 → ℕ := ![e8K_2777, e8K_1549, e8K_1801, e8K_3869, e8K_3739, e8K_2651, e8K_1545, e8K_4164, e8K_4165, e8K_4166]
theorem e8ok_2647 : CheckData e8C_2647 e8K_2647 e8P_2647 e8G_2647 e8Ct_2647 e8Kt_2647 e8Q_2647 e8H_2647 := by
  decide +kernel
theorem e8ca_2647 : e8cert.CheckAt ⟨2647, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2647
def e8Ct_2648 : Fin 10 → Mat 10 := ![e8C_2778, e8C_1550, e8C_1802, e8C_3870, e8C_3695, e8C_1547, e8C_4167, e8C_1545, e8C_4168, e8C_4169]
def e8Kt_2648 : Fin 10 → Fin 10 → ℕ := ![e8K_2778, e8K_1550, e8K_1802, e8K_3870, e8K_3695, e8K_1547, e8K_4167, e8K_1545, e8K_4168, e8K_4169]
theorem e8ok_2648 : CheckData e8C_2648 e8K_2648 e8P_2648 e8G_2648 e8Ct_2648 e8Kt_2648 e8Q_2648 e8H_2648 := by
  decide +kernel
theorem e8ca_2648 : e8cert.CheckAt ⟨2648, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2648
def e8Ct_2649 : Fin 10 → Mat 10 := ![e8C_2779, e8C_1551, e8C_1803, e8C_3871, e8C_3717, e8C_1548, e8C_4165, e8C_4170, e8C_1545, e8C_4171]
def e8Kt_2649 : Fin 10 → Fin 10 → ℕ := ![e8K_2779, e8K_1551, e8K_1803, e8K_3871, e8K_3717, e8K_1548, e8K_4165, e8K_4170, e8K_1545, e8K_4171]
theorem e8ok_2649 : CheckData e8C_2649 e8K_2649 e8P_2649 e8G_2649 e8Ct_2649 e8Kt_2649 e8Q_2649 e8H_2649 := by
  decide +kernel
theorem e8ca_2649 : e8cert.CheckAt ⟨2649, by decide⟩ :=
  Cert.checkAt_of rfl rfl rfl rfl (fun k => by fin_cases k <;> rfl) (fun k => by fin_cases k <;> rfl) rfl rfl e8ok_2649

theorem e8chunk52 : ∀ (i : ℕ) (h : i < 5739), 2600 ≤ i → i < 2650 → e8cert.CheckAt ⟨i, h⟩ := by
  intro i h h1 h2
  interval_cases i
  exacts [e8ca_2600, e8ca_2601, e8ca_2602, e8ca_2603, e8ca_2604, e8ca_2605, e8ca_2606, e8ca_2607, e8ca_2608, e8ca_2609, e8ca_2610, e8ca_2611, e8ca_2612, e8ca_2613, e8ca_2614, e8ca_2615, e8ca_2616, e8ca_2617, e8ca_2618, e8ca_2619, e8ca_2620, e8ca_2621, e8ca_2622, e8ca_2623, e8ca_2624, e8ca_2625, e8ca_2626, e8ca_2627, e8ca_2628, e8ca_2629, e8ca_2630, e8ca_2631, e8ca_2632, e8ca_2633, e8ca_2634, e8ca_2635, e8ca_2636, e8ca_2637, e8ca_2638, e8ca_2639, e8ca_2640, e8ca_2641, e8ca_2642, e8ca_2643, e8ca_2644, e8ca_2645, e8ca_2646, e8ca_2647, e8ca_2648, e8ca_2649]

end QuiverMutation.COQ3
