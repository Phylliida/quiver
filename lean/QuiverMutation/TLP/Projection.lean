import QuiverMutation.TLP.Polytope
import QuiverMutation.ConnMut

/-!
# The exact forward update for the set of lifts of a prefix (milestone M5)

[P10-PROOF, "A bounded table for the set of lifts of a prefix"], [P10-RESULTS, item 10].

Work on a connected matrix `B` (`IsConnected`, as in the source: "work on a connected component").
After a prefix of a word, keep **all** lifts performing the requested proper moves (linear
properness may fail at other vertices). Their classes are described by a state `(g, D)`: formal
reference degrees `g` and a table `D` of exact upper bounds on `p_i - p_j`; the lifts are exactly
the orders with degrees `g + δp` for `p` in `{p | p_i - p_j ≤ D_ij}` (`Describes`).

* **Update at `k`** (`newD`): with `J` the closed neighbourhood of `k` and `l_k = 0`, `l_i = g_ik`
  (`i → k`), `l_i = -g_ki` (`k → i`), put `A_i = min_{j ∈ J} (D_ij + l_j)`,
  `H_i = min_{j ∈ J} (1 - l_j + D_ji)`; then `D'_ik = A_i`, `D'_ki = H_i`, `D'_kk = 0`,
  `D'_ij = min(D_ij, A_i + H_j)`. **Stall** (`Stall`): `A_j + 1 - l_j < 0` for some `j ∈ J`.
  `inSet_newD_iff`: for a closed table the new table describes exactly the appended heights;
  `closed_newD`: without a stall the new table is closed; a stall leaves no lift.
* **Stall criterion** (`stall_iff_cut_cut`): the letter stalls iff some `a → k → b` has both arrows
  cut in every lift.
* **Normalization** (`normG`, `normD`): shift to the reachable reference `q_i = D'_ir` (`r` the least
  label); the normalized table has nonnegative entries and contains `0`.
* **Algorithm** (`runAlg`) and **`tlp_iff_no_stall`**: `(B, o)` is TLP iff along every word the
  update never stalls and the endpoint test (feasibility of the table together with the two-path
  constraints `EndOK`, a difference system) passes.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Tables -/

/-- The closed neighbourhood `J` of `k`. -/
def Jset (B : Mat n) (k : Fin n) : Finset (Fin n) := Finset.univ.filter fun i => i = k ∨ B i k ≠ 0

lemma mem_Jset {B : Mat n} {k i : Fin n} : i ∈ Jset B k ↔ i = k ∨ B i k ≠ 0 := by simp [Jset]

lemma self_mem_Jset (B : Mat n) (k : Fin n) : k ∈ Jset B k := mem_Jset.2 (Or.inl rfl)

/-- `l_i` [P10-PROOF]: `0` at `k`, `g_ik` for `i → k`, `-g_ki` for `k → i`. -/
def lval (B : Mat n) (g : Fin n → Fin n → ℤ) (k i : Fin n) : ℤ :=
  if i = k then 0 else if 0 < B i k then g i k else -g k i

lemma lval_self (B : Mat n) (g : Fin n → Fin n → ℤ) (k : Fin n) : lval B g k k = 0 := by
  simp [lval]

/-- The constraints of the new height `y` at `k` (in the formal plus gauge). -/
def LocalOK (B : Mat n) (g : Fin n → Fin n → ℤ) (k : Fin n) (q : Fin n → ℤ) (y : ℤ) : Prop :=
  ∀ i ∈ Jset B k, q i - y ≤ lval B g k i ∧ y - q i ≤ 1 - lval B g k i

/-- The heights allowed by a table. -/
def InSet (D : Fin n → Fin n → ℤ) (q : Fin n → ℤ) : Prop := ∀ i j, q i - q j ≤ D i j

/-- A closed (tight) table: zero diagonal and the triangle inequality. -/
def Closed (D : Fin n → Fin n → ℤ) : Prop := (∀ i, D i i = 0) ∧ ∀ i j m, D i j ≤ D i m + D m j

/-- `A_i = min_{j ∈ J} (D_ij + l_j)`: the bound on `p_i - y`. -/
def Aval (B : Mat n) (g D : Fin n → Fin n → ℤ) (k i : Fin n) : ℤ :=
  (Jset B k).inf' ⟨k, self_mem_Jset B k⟩ (fun j => D i j + lval B g k j)

/-- `H_i = min_{j ∈ J} (1 - l_j + D_ji)`: the bound on `y - p_i`. -/
def Hval (B : Mat n) (g D : Fin n → Fin n → ℤ) (k i : Fin n) : ℤ :=
  (Jset B k).inf' ⟨k, self_mem_Jset B k⟩ (fun j => 1 - lval B g k j + D j i)

/-- **Stall**: `A_j + 1 - l_j < 0` for some `j ∈ J`. -/
def Stall (B : Mat n) (g D : Fin n → Fin n → ℤ) (k : Fin n) : Prop :=
  ∃ j ∈ Jset B k, Aval B g D k j + 1 - lval B g k j < 0

instance (B : Mat n) (g D : Fin n → Fin n → ℤ) (k : Fin n) : Decidable (Stall B g D k) := by
  unfold Stall; infer_instance

/-- **The updated table** (the old height at `k` replaced by the new height `y`). -/
def newD (B : Mat n) (g D : Fin n → Fin n → ℤ) (k i j : Fin n) : ℤ :=
  if i = k then (if j = k then 0 else Hval B g D k j)
  else if j = k then Aval B g D k i else min (D i j) (Aval B g D k i + Hval B g D k j)

section Algebra

variable {B : Mat n} {g D : Fin n → Fin n → ℤ} {k : Fin n}

lemma Aval_le (i : Fin n) {m : Fin n} (hm : m ∈ Jset B k) :
    Aval B g D k i ≤ D i m + lval B g k m := Finset.inf'_le _ hm

lemma Hval_le (i : Fin n) {m : Fin n} (hm : m ∈ Jset B k) :
    Hval B g D k i ≤ 1 - lval B g k m + D m i := Finset.inf'_le (fun j => 1 - lval B g k j + D j i) hm

lemma exists_Aval (i : Fin n) : ∃ m ∈ Jset B k, Aval B g D k i = D i m + lval B g k m :=
  Finset.exists_mem_eq_inf' _ _

lemma exists_Hval (i : Fin n) : ∃ m ∈ Jset B k, Hval B g D k i = 1 - lval B g k m + D m i :=
  Finset.exists_mem_eq_inf' _ (fun j => 1 - lval B g k j + D j i)

lemma Aval_tri (hD : Closed D) (i m : Fin n) : Aval B g D k i ≤ D i m + Aval B g D k m := by
  obtain ⟨j, hj, e⟩ := exists_Aval (B := B) (g := g) (D := D) (k := k) m
  have := Aval_le (B := B) (g := g) (D := D) i hj
  have := hD.2 i j m; omega

lemma Hval_tri (hD : Closed D) (j m : Fin n) : Hval B g D k j ≤ Hval B g D k m + D m j := by
  obtain ⟨r, hr, e⟩ := exists_Hval (B := B) (g := g) (D := D) (k := k) m
  have := Hval_le (B := B) (g := g) (D := D) j hr
  have := hD.2 r j m; omega

lemma AH_nonneg (hD : Closed D) (hns : ¬ Stall B g D k) (m : Fin n) :
    0 ≤ Aval B g D k m + Hval B g D k m := by
  obtain ⟨j, hj, e1⟩ := exists_Aval (B := B) (g := g) (D := D) (k := k) m
  obtain ⟨r, hr, e2⟩ := exists_Hval (B := B) (g := g) (D := D) (k := k) m
  have h1 := Aval_le (B := B) (g := g) (D := D) r hj
  have h2 := hD.2 r j m
  have h3 : ¬ (Aval B g D k r + 1 - lval B g k r < 0) := fun h => hns ⟨r, hr, h⟩
  omega

/-- The new height `y` satisfies `p_i - y ≤ A_i` and `y - p_i ≤ H_i`. -/
lemma sub_le_Aval {q : Fin n → ℤ} {y : ℤ} (hq : InSet D q) (hy : LocalOK B g k q y) (i : Fin n) :
    q i - y ≤ Aval B g D k i := by
  obtain ⟨m, hm, e⟩ := exists_Aval (B := B) (g := g) (D := D) (k := k) i
  have := hq i m; have := (hy m hm).1; omega

lemma sub_le_Hval {q : Fin n → ℤ} {y : ℤ} (hq : InSet D q) (hy : LocalOK B g k q y) (i : Fin n) :
    y - q i ≤ Hval B g D k i := by
  obtain ⟨m, hm, e⟩ := exists_Hval (B := B) (g := g) (D := D) (k := k) i
  have := hq m i; have := (hy m hm).2; omega

/-- A solution of the appended system rules out a stall. -/
lemma not_stall_of_localOK {q : Fin n → ℤ} {y : ℤ} (hq : InSet D q) (hy : LocalOK B g k q y) :
    ¬ Stall B g D k := by
  rintro ⟨j, hj, h⟩
  have := sub_le_Aval hq hy j; have := (hy j hj).2; omega

lemma newD_kk : newD B g D k k k = 0 := by simp [newD]

lemma newD_k_left {j : Fin n} (hj : j ≠ k) : newD B g D k k j = Hval B g D k j := by
  simp [newD, hj]

lemma newD_k_right {i : Fin n} (hi : i ≠ k) : newD B g D k i k = Aval B g D k i := by
  simp [newD, hi]

lemma newD_off {i j : Fin n} (hi : i ≠ k) (hj : j ≠ k) :
    newD B g D k i j = min (D i j) (Aval B g D k i + Hval B g D k j) := by
  simp [newD, hi, hj]

/-- **Exactness of the update**: for a closed table `D`, the heights allowed by the new table are
exactly the old allowed heights with the height of `k` replaced by an admissible new height `y`. -/
theorem inSet_newD_iff (hD : Closed D) (q' : Fin n → ℤ) :
    InSet (newD B g D k) q' ↔
      ∃ q y, InSet D q ∧ LocalOK B g k q y ∧ q' = Function.update q k y := by
  have hkk := hD.1 k
  have Ak := Aval_le (B := B) (g := g) (D := D) (k := k)
  have Hk := Hval_le (B := B) (g := g) (D := D) (k := k)
  have l0 := lval_self B g k
  have kJ := self_mem_Jset B k
  constructor
  · intro hnew
    set y := q' k
    set x := Finset.univ.inf' ⟨k, Finset.mem_univ k⟩ (fun j => q' j + D k j) with hx
    have hxle : ∀ j, x ≤ q' j + D k j := fun j => Finset.inf'_le _ (Finset.mem_univ j)
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
      ⟨k, Finset.mem_univ k⟩ (fun j => q' j + D k j)
    rw [← hx] at hj0
    have hxy : x ≤ y := by have := hxle k; omega
    have hlow : y - 1 ≤ x := by
      rw [hj0]
      by_cases e : j0 = k
      · rw [e]; omega
      · have := hnew k j0; rw [newD_k_left e] at this
        have := Hk j0 kJ; omega
    refine ⟨Function.update q' k x, y, fun i j => ?_, fun m hm => ?_, ?_⟩
    · by_cases ei : i = k <;> by_cases ej : j = k
      · subst i; subst j; simp [hkk]
      · subst i; simp only [Function.update_self, Function.update_of_ne ej]
        have := hxle j; omega
      · subst j; simp only [Function.update_self, Function.update_of_ne ei]
        have : q' i - q' j0 ≤ D i k + D k j0 := by
          by_cases e : j0 = k
          · rw [e]
            have := hnew i k; rw [newD_k_right ei] at this
            have := Ak i kJ; omega
          · have := hnew i j0; rw [newD_off ei e] at this
            have := hD.2 i j0 k; omega
        omega
      · simp only [Function.update_of_ne ei, Function.update_of_ne ej]
        have := hnew i j; rw [newD_off ei ej] at this; omega
    · by_cases em : m = k
      · subst m; simp only [Function.update_self]; rw [l0]; omega
      · simp only [Function.update_of_ne em]
        have hmm := hD.1 m
        have h1 := hnew m k; rw [newD_k_right em] at h1
        have h2 := hnew k m; rw [newD_k_left em] at h2
        have h3 := Ak m hm
        have h4 := Hk m hm
        constructor <;> omega
    · funext v; by_cases ev : v = k
      · subst v; simp [y]
      · simp [Function.update_of_ne ev]
  · rintro ⟨q, y, hq, hy, rfl⟩ i j
    have hA := sub_le_Aval hq hy i
    have hH := sub_le_Hval hq hy j
    by_cases ei : i = k <;> by_cases ej : j = k
    · subst i; subst j; rw [newD_kk]; simp
    · subst i; rw [newD_k_left ej, Function.update_self, Function.update_of_ne ej]; exact hH
    · subst j; rw [newD_k_right ei, Function.update_self, Function.update_of_ne ei]; exact hA
    · rw [newD_off ei ej, Function.update_of_ne ei, Function.update_of_ne ej]
      have := hq i j
      exact le_min this (by omega)

/-- **Without a stall the new table is closed.** -/
theorem closed_newD (hD : Closed D) (hns : ¬ Stall B g D k) : Closed (newD B g D k) := by
  have tA := Aval_tri (B := B) (g := g) (D := D) (k := k) hD
  have tH := Hval_tri (B := B) (g := g) (D := D) (k := k) hD
  have AH := AH_nonneg (B := B) (g := g) (D := D) (k := k) hD hns
  refine ⟨fun i => ?_, fun i j m => ?_⟩
  · by_cases ei : i = k
    · subst i; exact newD_kk
    · rw [newD_off ei ei]
      have := hD.1 i; have := AH i
      omega
  · by_cases ei : i = k <;> by_cases ej : j = k <;> by_cases em : m = k
    · subst i; subst j; subst m; rw [newD_kk]; omega
    · subst i; subst j; rw [newD_kk, newD_k_left em, newD_k_right em]
      have := AH m; omega
    · subst i; subst m; rw [newD_kk, newD_k_left ej]; omega
    · subst i; rw [newD_k_left ej, newD_k_left em, newD_off em ej]
      have := tH j m; have := AH m; omega
    · subst j; subst m; rw [newD_kk, newD_k_right ei]; omega
    · subst j; rw [newD_k_right ei, newD_off ei em, newD_k_right em]
      have := tA i m; have := AH m; omega
    · subst m; rw [newD_off ei ej, newD_k_right ei, newD_k_left ej]; omega
    · rw [newD_off ei ej, newD_off ei em, newD_off em ej]
      have := hD.2 i j m; have := tA i m; have := tH j m; have := AH m; omega

/-- A closed table allows the column of any vertex. -/
lemma Closed.inSet_col (hD : Closed D) (r : Fin n) : InSet D (fun i => D i r) := fun i j => by
  have := hD.2 i r j; simp only; omega

end Algebra

/-! ### Normalization -/

/-- The gauge shifted by heights `q₀`. -/
def normG (g : Fin n → Fin n → ℤ) (q₀ : Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => g i j + q₀ j - q₀ i

/-- The table shifted by heights `q₀`. -/
def normD (D : Fin n → Fin n → ℤ) (q₀ : Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => D i j + q₀ j - q₀ i

lemma hasDeg_normG {B : Mat n} {o : Equiv.Perm (Fin n)} {g : Fin n → Fin n → ℤ}
    {q₀ q : Fin n → ℤ} : HasDeg B o (normG g q₀) q ↔ HasDeg B o g (q + q₀) := by
  unfold HasDeg normG
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  simp only [Pi.add_apply]; constructor <;> intro h <;> rw [h] <;> ring

lemma inSet_normD {D : Fin n → Fin n → ℤ} {q₀ q : Fin n → ℤ} :
    InSet (normD D q₀) q ↔ InSet D (q + q₀) := by
  unfold InSet normD
  refine forall_congr' fun i => forall_congr' fun j => ?_
  simp only [Pi.add_apply]; constructor <;> intro h <;> linarith

lemma Closed.normD {D : Fin n → Fin n → ℤ} (hD : Closed D) (q₀ : Fin n → ℤ) :
    Closed (normD D q₀) := by
  refine ⟨fun i => by simp [TLP.normD, hD.1 i], fun i j m => ?_⟩
  simp only [TLP.normD]; have := hD.2 i j m; linarith

/-- **The normalized table has nonnegative entries** (it allows the reference, height `0`). -/
lemma normD_col_nonneg {D : Fin n → Fin n → ℤ} (hD : Closed D) (r i j : Fin n) :
    0 ≤ normD D (fun v => D v r) i j := by
  simp only [TLP.normD]; have := hD.2 i r j; linarith

/-! ### Heights of lifts -/

/-- Heights in a fixed gauge are unique up to a constant on a connected matrix. -/
lemma HasDeg.sub_const {B : Mat n} (hB : IsSkew B) (hC : IsConnected B) {o : Equiv.Perm (Fin n)}
    {g : Fin n → Fin n → ℤ} {q q' : Fin n → ℤ} (h : HasDeg B o g q) (h' : HasDeg B o g q')
    (i j : Fin n) : q' i - q i = q' j - q j := by
  have edge : ∀ a b, Adj B a b → q' a - q a = q' b - q b := by
    intro a b hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hba : 0 < B b a := by rw [hB a b]; omega
      have := h b a hba; have := h' b a hba; omega
    · have := h a b hlt; have := h' a b hlt; omega
  induction hC i j with
  | refl => rfl
  | tail _ hab ih => rw [ih, edge _ _ hab]

lemma HasDeg.add_const {B : Mat n} {o : Equiv.Perm (Fin n)} {g : Fin n → Fin n → ℤ}
    {q : Fin n → ℤ} (h : HasDeg B o g q) (c : ℤ) : HasDeg B o g (fun i => q i + c) :=
  fun i j hij => by rw [h i j hij]; ring

/-- Every order of the totally proper class has heights in a gauge of that class. -/
lemma exists_hasDeg {B : Mat n} (hB : IsSkew B) {o₁ o₂ : Equiv.Perm (Fin n)}
    {g : Fin n → Fin n → ℤ} {q₁ : Fin n → ℤ} (h₁ : TotallyProper B o₁) (hq₁ : HasDeg B o₁ g q₁)
    (h₂ : TotallyProper B o₂) : ∃ q, HasDeg B o₂ g q := by
  obtain ⟨p, hp⟩ := exists_isHeight hB (fn_thm_14_3 hB h₁ h₂)
  exact ⟨q₁ + p, fun i j hij => by rw [hp i j hij, hq₁ i j hij]; simp only [Pi.add_apply]; ring⟩

lemma InSet.add_const {D : Fin n → Fin n → ℤ} {q : Fin n → ℤ} (h : InSet D q) (c : ℤ) :
    InSet D (fun i => q i + c) := fun i j => by have := h i j; simp only; omega

lemma LocalOK.add_const {B : Mat n} {g : Fin n → Fin n → ℤ} {k : Fin n} {q : Fin n → ℤ} {y : ℤ}
    (h : LocalOK B g k q y) (c : ℤ) : LocalOK B g k (fun i => q i + c) (y + c) :=
  fun i hi => by have := h i hi; simp only; constructor <;> omega

/-- **The local constraints are the legality of a sign**: `y = p_k` (plus) with all outgoing
degrees zero, or `y = p_k + 1` (minus) with all incoming degrees zero. -/
lemma localOK_iff {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {g : Fin n → Fin n → ℤ}
    {q : Fin n → ℤ} (hd : HasDeg B o g q) (k : Fin n) (y : ℤ) :
    LocalOK B g k q y ↔ (y = q k ∧ ∀ j, 0 < B k j → cutDeg o k j = 0) ∨
      (y = q k + 1 ∧ ∀ i, 0 < B i k → cutDeg o i k = 0) := by
  have l0 := lval_self B g k
  constructor
  · intro h
    have hk := h k (self_mem_Jset B k); rw [l0] at hk
    rcases (show y = q k ∨ y = q k + 1 by omega) with rfl | rfl
    · left; refine ⟨rfl, fun j hj => ?_⟩
      have hjk : j ≠ k := (ne_of_pos hB hj).symm
      have hBj : ¬ 0 < B j k := by rw [hB k j]; omega
      have := (h j (mem_Jset.2 (Or.inr (by rw [hB k j]; omega)))).1
      simp only [lval, if_neg hjk, if_neg hBj] at this
      have e := hd k j hj; have := cutDeg_mem o k j; omega
    · right; refine ⟨rfl, fun i hi => ?_⟩
      have hik : i ≠ k := ne_of_pos hB hi
      have := (h i (mem_Jset.2 (Or.inr hi.ne'))).2
      simp only [lval, if_neg hik, if_pos hi] at this
      have e := hd i k hi; have := cutDeg_mem o i k; omega
  · intro h m hm
    by_cases emk : m = k
    · subst m; rw [l0]; rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
    · have hBm : B m k ≠ 0 := (mem_Jset.1 hm).resolve_left emk
      by_cases hin : 0 < B m k
      · simp only [lval, if_neg emk, if_pos hin]
        have e := hd m k hin; have := cutDeg_mem o m k
        rcases h with ⟨rfl, -⟩ | ⟨rfl, h2⟩
        · constructor <;> omega
        · have := h2 m hin; constructor <;> omega
      · simp only [lval, if_neg emk, if_neg hin]
        have hout : 0 < B k m := by rw [hB m k]; omega
        have e := hd k m hout; have := cutDeg_mem o k m
        rcases h with ⟨rfl, h1⟩ | ⟨rfl, -⟩
        · have := h1 m hout; constructor <;> omega
        · constructor <;> omega

/-! ### Descriptions of sets of lifts -/

/-- A state `(g, D)`. -/
abbrev State (n : ℕ) := (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)

/-- **`st = (g, D)` describes the set `L` of orders of `B`**: the table is closed, and the heights in
the gauge `g` of the orders of `L` are exactly the vectors allowed by `D`. -/
def Describes (B : Mat n) (L : Equiv.Perm (Fin n) → Prop) (st : State n) : Prop :=
  Closed st.2 ∧ ∀ q, (∃ o, L o ∧ HasDeg B o st.1 q) ↔ InSet st.2 q

/-- The lifts after one more letter. -/
def liftStep (B : Mat n) (L : Equiv.Perm (Fin n) → Prop) (k : Fin n) (o'' : Equiv.Perm (Fin n)) :
    Prop :=
  ∃ o', L o' ∧ LRun B o' [k] o''

lemma Describes.exists_mem {B : Mat n} {L : Equiv.Perm (Fin n) → Prop} {st : State n}
    (h : Describes B L st) (r : Fin n) : ∃ o, L o ∧ HasDeg B o st.1 (fun i => st.2 i r) :=
  (h.2 _).2 (h.1.inSet_col r)

lemma Describes.exists_hasDeg {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop}
    {st : State n} (h : Describes B L st) (hL : ∀ o, L o → TotallyProper B o) (r : Fin n)
    {o : Equiv.Perm (Fin n)} (ho : L o) : ∃ q, HasDeg B o st.1 q := by
  obtain ⟨o₁, h₁, hq₁⟩ := h.exists_mem r
  exact TLP.exists_hasDeg hB (hL o₁ h₁) hq₁ (hL o ho)

lemma Describes.exists_hasDeg' {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop}
    {st : State n} (h : Describes B L st) (hL : ∀ o, L o → TotallyProper B o)
    {o : Equiv.Perm (Fin n)} (ho : L o) : ∃ q, HasDeg B o st.1 q := by
  by_cases hn : 0 < n
  · exact h.exists_hasDeg hB hL ⟨0, hn⟩ ho
  · exact ⟨0, fun i => absurd i.pos hn⟩

/-- Every lift after one more letter has the heights of an admissible appended vector. -/
lemma liftStep_heights {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop} {st : State n}
    (h : Describes B L st) (hL : ∀ o, L o → TotallyProper B o) {k : Fin n}
    {o'' : Equiv.Perm (Fin n)} (ho'' : liftStep B L k o'') :
    ∃ q y, InSet st.2 q ∧ LocalOK B st.1 k q y ∧
      HasDeg (mutate k B) o'' (fstep B k st.1) (Function.update q k y) := by
  obtain ⟨o', hL', hr⟩ := ho''
  obtain ⟨q, hq⟩ := h.exists_hasDeg hB hL k hL'
  have hin : InSet st.2 q := (h.2 q).1 ⟨o', hL', hq⟩
  cases hr with
  | cons hw hs hr =>
    cases hr with
    | nil hw' =>
      have hq1 := hq.of_lwEquiv hB hw
      cases hs with
      | plus hp =>
        refine ⟨q, q k, hin, (localOK_iff hB hq1 k _).2 (Or.inl ⟨rfl, fun j hj => ?_⟩), ?_⟩
        · exact (cutDeg_eq_zero_iff (ne_of_pos hB hj)).2 (hp j hj).1
        · rw [Function.update_eq_self]
          exact (hasDeg_mutPlus hB hp hq1).of_lwEquiv (mutate_isSkew hB) hw'
      | minus hm =>
        refine ⟨q, q k + 1, hin, (localOK_iff hB hq1 k _).2 (Or.inr ⟨rfl, fun i hi => ?_⟩), ?_⟩
        · exact (cutDeg_eq_zero_iff (ne_of_pos hB hi)).2 (hm i hi).1
        · exact (hasDeg_mutMinus hB hm hq1).of_lwEquiv (mutate_isSkew hB) hw'

/-- **The lifts after one more letter are exactly the admissible appended height vectors.** -/
theorem liftStep_iff {B : Mat n} (hB : IsSkew B) (hC : IsConnected B)
    {L : Equiv.Perm (Fin n) → Prop} {st : State n} (h : Describes B L st)
    (hL : ∀ o, L o → TotallyProper B o) (k : Fin n) (q' : Fin n → ℤ) :
    (∃ o'', liftStep B L k o'' ∧ HasDeg (mutate k B) o'' (fstep B k st.1) q') ↔
      ∃ q y, InSet st.2 q ∧ LocalOK B st.1 k q y ∧ q' = Function.update q k y := by
  constructor
  · rintro ⟨o'', ho'', hq'⟩
    obtain ⟨q, y, hin, hy, hq2⟩ := liftStep_heights hB h hL ho''
    have hc := HasDeg.sub_const (mutate_isSkew hB) (isConnected_mutate hC k) hq2 hq'
    refine ⟨fun i => q i + (q' k - y), y + (q' k - y), hin.add_const _, hy.add_const _, ?_⟩
    funext v
    have := hc v k
    simp only [Function.update_self] at this
    by_cases ev : v = k
    · subst v; simp only [Function.update_self]; ring
    · simp only [Function.update_of_ne ev] at this ⊢; linarith
  · rintro ⟨q, y, hin, hy, rfl⟩
    obtain ⟨o', hL', hq⟩ := (h.2 q).2 hin
    have hΛ := fn_cor_14_10 hB (hL o' hL')
    rcases (localOK_iff hB hq k y).1 hy with ⟨rfl, hout⟩ | ⟨rfl, hin'⟩
    · obtain ⟨o₁, h1, hp⟩ := exists_plusAt hB hΛ hout
      refine ⟨mutPlus B o₁ k, ⟨o', hL', .cons h1 (.plus hp) (.nil (LWEquiv.refl _ _))⟩, ?_⟩
      rw [Function.update_eq_self]
      exact hasDeg_mutPlus hB hp (hq.of_lwEquiv hB h1)
    · obtain ⟨o₁, h1, hm⟩ := exists_minusAt hB hΛ hin'
      exact ⟨mutMinus B o₁ k, ⟨o', hL', .cons h1 (.minus hm) (.nil (LWEquiv.refl _ _))⟩,
        hasDeg_mutMinus hB hm (hq.of_lwEquiv hB h1)⟩

/-! ### The algorithm -/

/-- **One letter of the forward update**: stall, or the normalized new state (reference shifted to
the column of the least label). -/
def upd (B : Mat n) (k : Fin n) (st : State n) : Option (State n) :=
  if Stall B st.1 st.2 k then none else
    some (normG (fstep B k st.1) (fun i => newD B st.1 st.2 k i ⟨0, k.pos⟩),
      normD (newD B st.1 st.2 k) (fun i => newD B st.1 st.2 k i ⟨0, k.pos⟩))

/-- The forward update along a word (`none` after a stall). -/
def runAlg : Mat n → State n → List (Fin n) → Option (State n)
  | _, st, [] => some st
  | B, st, k :: ks =>
    match upd B k st with
    | none => none
    | some st' => runAlg (mutate k B) st' ks

/-- **Correctness of one letter**: a stall leaves no lift; otherwise the new state describes the
lifts after the letter. -/
theorem upd_spec {B : Mat n} (hB : IsSkew B) (hC : IsConnected B)
    {L : Equiv.Perm (Fin n) → Prop} {st : State n} (h : Describes B L st)
    (hL : ∀ o, L o → TotallyProper B o) (k : Fin n) :
    (upd B k st = none → ∀ o'', ¬ liftStep B L k o'') ∧
      (∀ st', upd B k st = some st' → Describes (mutate k B) (liftStep B L k) st') := by
  constructor
  · intro hu o'' ho''
    unfold upd at hu
    split_ifs at hu with hs
    obtain ⟨q, y, hin, hy, -⟩ := liftStep_heights hB h hL ho''
    exact not_stall_of_localOK hin hy hs
  · intro st' hu
    unfold upd at hu
    split_ifs at hu with hs
    cases hu
    have hcl := closed_newD h.1 hs
    refine ⟨hcl.normD _, fun q => ?_⟩
    simp only
    rw [inSet_normD, inSet_newD_iff h.1, ← liftStep_iff hB hC h hL k]
    simp only [hasDeg_normG]

lemma Describes.of_lwEquiv {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop}
    {st : State n} (h : Describes B L st) :
    Describes B (fun o'' => ∃ o', L o' ∧ LRun B o' [] o'') st := by
  refine ⟨h.1, fun q => ?_⟩
  rw [← h.2 q]
  constructor
  · rintro ⟨o'', ⟨o', hL', hr⟩, hq⟩
    cases hr with
    | nil hw => exact ⟨o', hL', hq.of_lwEquiv hB (hw.symm hB)⟩
  · rintro ⟨o', hL', hq⟩
    exact ⟨o', ⟨o', hL', .nil (LWEquiv.refl _ _)⟩, hq⟩

/-- **Correctness of the algorithm**: after a word, `none` means that the word has no lift, and a
state describes the set of all lifts. -/
theorem runAlg_spec : ∀ (ks : List (Fin n)) {B : Mat n} (_ : IsSkew B) (_ : IsConnected B)
    {L : Equiv.Perm (Fin n) → Prop} {st : State n} (_ : Describes B L st)
    (_ : ∀ o, L o → TotallyProper B o),
    (runAlg B st ks = none → ∀ o' o'', L o' → ¬ LRun B o' ks o'') ∧
      (∀ st', runAlg B st ks = some st' →
        Describes (mutateSeq ks B) (fun o'' => ∃ o', L o' ∧ LRun B o' ks o'') st')
  | [], B, hB, _, L, st, h, _ => by
    refine ⟨fun hr => by simp [runAlg] at hr, fun st' hr => ?_⟩
    simp only [runAlg, Option.some.injEq] at hr
    subst hr
    exact h.of_lwEquiv hB
  | k :: ks, B, hB, hC, L, st, h, hL => by
    have hsplit : ∀ o' o'', L o' → LRun B o' (k :: ks) o'' →
        ∃ o₂, liftStep B L k o₂ ∧ LRun (mutate k B) o₂ ks o'' := by
      intro o' o'' hL' hr
      obtain ⟨o₂, h1, h2⟩ := LRun.split [k] (ls := ks) hr
      exact ⟨o₂, ⟨o', hL', h1⟩, h2⟩
    have hL2 : ∀ o, liftStep B L k o → TotallyProper (mutate k B) o := by
      rintro o ⟨o', hL', hr⟩
      exact (hL o' hL').of_pmClass (hr.pmClass hB)
    obtain ⟨hnone, hsome⟩ := upd_spec hB hC h hL k
    cases hu : upd B k st with
    | none =>
      refine ⟨fun _ o' o'' hL' hr => ?_, fun st' hr => by simp [runAlg, hu] at hr⟩
      obtain ⟨o₂, h2, -⟩ := hsplit o' o'' hL' hr
      exact hnone hu o₂ h2
    | some st₁ =>
      have h1 := hsome st₁ hu
      obtain ⟨ih1, ih2⟩ := runAlg_spec ks (mutate_isSkew hB) (isConnected_mutate hC k) h1 hL2
      have hrun : runAlg B st (k :: ks) = runAlg (mutate k B) st₁ ks := by
        simp [runAlg, hu]
      refine ⟨fun hr o' o'' hL' hr' => ?_, fun st' hr => ?_⟩
      · rw [hrun] at hr
        obtain ⟨o₂, h2, h3⟩ := hsplit o' o'' hL' hr'
        exact ih1 hr o₂ o'' h2 h3
      · rw [hrun] at hr
        have hd := ih2 st' hr
        refine ⟨hd.1, fun q => ?_⟩
        rw [← hd.2 q]
        constructor
        · rintro ⟨o'', ⟨o', hL', hr'⟩, hq⟩
          obtain ⟨o₂, h2, h3⟩ := hsplit o' o'' hL' hr'
          exact ⟨o'', ⟨o₂, h2, h3⟩, hq⟩
        · rintro ⟨o'', ⟨o₂, ⟨o', hL', h2⟩, h3⟩, hq⟩
          exact ⟨o'', ⟨o', hL', LRun.append (ks := [k]) h2 h3⟩, hq⟩

/-- The initial state: the given order as reference, table `0`. -/
theorem describes_init {B : Mat n} (hB : IsSkew B) (hC : IsConnected B) (o : Equiv.Perm (Fin n)) :
    Describes B (fun o' => LWEquiv B o o') (cutDeg o, 0) := by
  have h0 : HasDeg B o (cutDeg o) 0 := fun i j _ => by simp
  refine ⟨⟨fun i => rfl, fun i j m => by simp⟩, fun q => ⟨?_, fun hq => ?_⟩⟩
  · rintro ⟨o', ho', hq⟩ i j
    have hq' := hq.of_lwEquiv hB (ho'.symm hB)
    have := HasDeg.sub_const hB hC h0 hq' i j
    simp only [Pi.zero_apply] at this ⊢; omega
  · refine ⟨o, LWEquiv.refl B o, fun i j hij => ?_⟩
    have h1 := hq i j; have h2 := hq j i
    simp only [Pi.zero_apply] at h1 h2
    simp only; omega

/-- Linear properness of an order of the totally proper class is the endpoint system. -/
lemma linProper_iff_endOK {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (ho : TotallyProper B o) {g : Fin n → Fin n → ℤ} {q : Fin n → ℤ} (hd : HasDeg B o g q) :
    LinProper B o ↔ EndOK B g q := by
  have := run_iff_sol [] hB ho hd
  constructor
  · intro hl; exact ((this.1 ⟨o, .nil (LWEquiv.refl B o), hl⟩).2)
  · intro he
    obtain ⟨o', hr, hl⟩ := this.2 ⟨hd.edgeOK, he⟩
    cases hr with
    | nil hw => exact hl.of_lwEquiv hB (hw.symm hB)

/-- **The endpoint test**: the table together with the two-path constraints is feasible. -/
def EndTest (B : Mat n) (st : State n) : Prop := ∃ q, InSet st.2 q ∧ EndOK B st.1 q

/-- **TLP ⇔ the forward update never stalls and the endpoint test passes, along every word**
[P10-RESULTS, item 10]. -/
theorem tlp_iff_no_stall {B : Mat n} (hB : IsSkew B) (hC : IsConnected B)
    {o : Equiv.Perm (Fin n)} (ho : TotallyProper B o) :
    TLP B o ↔ ∀ ks, ∃ st, runAlg B (cutDeg o, 0) ks = some st ∧ EndTest (mutateSeq ks B) st := by
  have hinit := describes_init hB hC o
  have hL0 : ∀ o', LWEquiv B o o' → TotallyProper B o' := fun o' h => TotallyProper.of_lwEquiv ho h
  have key : ∀ ks, (∃ o', LRun B o ks o' ∧ LinProper (mutateSeq ks B) o') ↔
      ∃ st, runAlg B (cutDeg o, 0) ks = some st ∧ EndTest (mutateSeq ks B) st := by
    intro ks
    obtain ⟨hnone, hsome⟩ := runAlg_spec ks hB hC hinit hL0
    have hBk := mutateSeq_isSkew ks hB
    have hTP : ∀ o'', (∃ o', LWEquiv B o o' ∧ LRun B o' ks o'') →
        TotallyProper (mutateSeq ks B) o'' := by
      rintro o'' ⟨o', h1, h2⟩
      exact (hL0 o' h1).of_pmClass (h2.pmClass hB)
    cases hr : runAlg B (cutDeg o, 0) ks with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, iff_false, not_exists, not_and]
      intro o'' hr' _
      exact hnone hr o o'' (LWEquiv.refl B o) hr'
    | some st =>
      have hd := hsome st hr
      simp only [Option.some.injEq, exists_eq_left']
      constructor
      · rintro ⟨o'', hr', hlp⟩
        have hmem : ∃ o', LWEquiv B o o' ∧ LRun B o' ks o'' := ⟨o, LWEquiv.refl B o, hr'⟩
        obtain ⟨q, hq⟩ := hd.exists_hasDeg' hBk hTP hmem
        exact ⟨q, (hd.2 q).1 ⟨o'', hmem, hq⟩, (linProper_iff_endOK hBk (hTP o'' hmem) hq).1 hlp⟩
      · rintro ⟨q, hq, he⟩
        obtain ⟨o'', ⟨o', h1, h2⟩, hq'⟩ := (hd.2 q).2 hq
        exact ⟨o'', LRun.of_lwEquiv h1 h2,
          (linProper_iff_endOK hBk (hTP o'' ⟨o', h1, h2⟩) hq').2 he⟩
  constructor
  · intro h ks; exact (key ks).1 (h.2 ks)
  · intro h
    refine ⟨?_, fun ks => (key ks).2 (h ks)⟩
    obtain ⟨o', hr, hl⟩ := (key []).2 (h [])
    cases hr with
    | nil hw => exact hl.of_lwEquiv hB (hw.symm hB)

/-! ### The stall criterion -/

/-- At a feasible point the quantities `p_m - l_m` (`m ∈ J`) lie in `[p_k - 1, p_k + 1]`; the value
`p_k + 1` means a cut out-arrow `k → m`, the value `p_k - 1` a cut in-arrow `m → k`. -/
lemma lval_window {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {g : Fin n → Fin n → ℤ}
    {q : Fin n → ℤ} (hd : HasDeg B o g q) {k m : Fin n} (hm : m ∈ Jset B k) :
    q k - 1 ≤ q m - lval B g k m ∧ q m - lval B g k m ≤ q k + 1 ∧
      (q m - lval B g k m = q k + 1 → 0 < B k m ∧ cutDeg o k m = 1) ∧
      (q m - lval B g k m = q k - 1 → 0 < B m k ∧ cutDeg o m k = 1) := by
  by_cases emk : m = k
  · subst m; rw [lval_self]; omega
  · have hBm : B m k ≠ 0 := (mem_Jset.1 hm).resolve_left emk
    by_cases hin : 0 < B m k
    · simp only [lval, if_neg emk, if_pos hin]
      have e := hd m k hin; have := cutDeg_mem o m k
      refine ⟨by omega, by omega, fun h => by omega, fun h => ⟨hin, by omega⟩⟩
    · simp only [lval, if_neg emk, if_neg hin]
      have hout : 0 < B k m := by rw [hB m k]; omega
      have e := hd k m hout; have := cutDeg_mem o k m
      refine ⟨by omega, by omega, fun h => ⟨hout, by omega⟩, fun h => by omega⟩

/-- **Stall criterion** [P10-PROOF]: the letter `k` stalls iff, just before it, some path
`a → k → b` has both arrows cut in every lift. -/
theorem stall_iff_cut_cut {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop}
    {st : State n} (h : Describes B L st) (hL : ∀ o, L o → TotallyProper B o) (k : Fin n) :
    Stall B st.1 st.2 k ↔ ∃ a b, 0 < B a k ∧ 0 < B k b ∧
      ∀ o, L o → cutDeg o a k = 1 ∧ cutDeg o k b = 1 := by
  constructor
  · rintro ⟨j, hj, hneg⟩
    obtain ⟨i, hi, e⟩ := exists_Aval (B := B) (g := st.1) (D := st.2) (k := k) j
    have key : ∀ o, L o → (0 < B k i ∧ cutDeg o k i = 1) ∧ (0 < B j k ∧ cutDeg o j k = 1) := by
      intro o ho
      obtain ⟨q, hq⟩ := h.exists_hasDeg' hB hL ho
      have hin : InSet st.2 q := (h.2 q).1 ⟨o, ho, hq⟩
      have w1 := lval_window hB hq hi
      have w2 := lval_window hB hq hj
      have := hin j i
      exact ⟨w1.2.2.1 (by omega), w2.2.2.2 (by omega)⟩
    obtain ⟨o₀, h₀, -⟩ := h.exists_mem k
    exact ⟨j, i, (key o₀ h₀).2.1, (key o₀ h₀).1.1,
      fun o ho => ⟨(key o ho).2.2, (key o ho).1.2⟩⟩
  · rintro ⟨a, b, ha, hb, hcut⟩
    by_contra hns
    have hcl := closed_newD h.1 hns
    obtain ⟨q, y, hin, hy, -⟩ := (inSet_newD_iff h.1 _).1 (hcl.inSet_col k)
    obtain ⟨o, ho, hq⟩ := (h.2 q).2 hin
    rcases (localOK_iff hB hq k y).1 hy with ⟨-, hout⟩ | ⟨-, hin'⟩
    · have := hout b hb; rw [(hcut o ho).2] at this; norm_num at this
    · have := hin' a ha; rw [(hcut o ho).1] at this; norm_num at this

/-! ### Bounds and canonicity of the normalized state -/

/-- Two allowed height vectors differ by at most one across each edge. -/
lemma Describes.edge_lipschitz {B : Mat n} (hB : IsSkew B) {L : Equiv.Perm (Fin n) → Prop}
    {st : State n} (h : Describes B L st) {q q' : Fin n → ℤ} (hq : InSet st.2 q)
    (hq' : InSet st.2 q') {u v : Fin n} (huv : Adj B u v) :
    (q u - q' u) - (q v - q' v) ≤ 1 := by
  obtain ⟨o, -, ho⟩ := (h.2 q).2 hq
  obtain ⟨o', -, ho'⟩ := (h.2 q').2 hq'
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · have hvu : 0 < B v u := by rw [hB u v]; omega
    have e1 := ho v u hvu; have e2 := ho' v u hvu
    have := cutDeg_mem o v u; have := cutDeg_mem o' v u; omega
  · have e1 := ho u v hlt; have e2 := ho' u v hlt
    have := cutDeg_mem o u v; have := cutDeg_mem o' u v; omega

/-- On a connected matrix, a map to `ℤ` changing by at most one along edges takes every
intermediate value. -/
lemma connected_ivt {B : Mat n} (f : Fin n → ℤ) (hf : ∀ u v, Adj B u v → f v ≤ f u + 1)
    {u w : Fin n} (huw : Relation.ReflTransGen (Adj B) u w) {t : ℤ} (h1 : f u ≤ t)
    (h2 : t ≤ f w) : ∃ v, f v = t := by
  induction huw generalizing t with
  | refl => exact ⟨u, le_antisymm h1 h2⟩
  | @tail x y _ hxy ih =>
    by_cases hx : t ≤ f x
    · exact ih h1 hx
    · have := hf x y hxy
      exact ⟨y, by omega⟩

/-- On a connected matrix with `n` vertices, a map to `ℤ` changing by at most one along edges has
spread at most `n - 1`. -/
lemma spread_le {B : Mat n} (hC : IsConnected B) (f : Fin n → ℤ)
    (hf : ∀ u v, Adj B u v → f v ≤ f u + 1) (i j : Fin n) : f i - f j ≤ n - 1 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : Finset.Icc (f j) (f i) ⊆ Finset.univ.image f := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    obtain ⟨v, hv⟩ := connected_ivt f hf (hC j i) ht.1 ht.2
    exact Finset.mem_image.2 ⟨v, Finset.mem_univ v, hv⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f)
  rw [Int.card_Icc, Finset.card_univ, Fintype.card_fin] at *
  omega

/-- **Bounds for a normalized state** [P10-PROOF]: if a state describing lifts on a connected
matrix allows the height vector `0`, its reference degrees lie in `{0, 1}` and its table entries
lie in `[0, n - 1]`. -/
theorem Describes.bounds {B : Mat n} (hB : IsSkew B) (hC : IsConnected B)
    {L : Equiv.Perm (Fin n) → Prop} {st : State n} (h : Describes B L st)
    (h0 : InSet st.2 0) :
    (∀ i j, 0 < B i j → st.1 i j = 0 ∨ st.1 i j = 1) ∧
      ∀ i j, 0 ≤ st.2 i j ∧ st.2 i j ≤ n - 1 := by
  refine ⟨fun i j hij => ?_, fun i j => ⟨by simpa using h0 i j, ?_⟩⟩
  · obtain ⟨o, -, ho⟩ := (h.2 0).2 h0
    have := ho i j hij; have := cutDeg_mem o i j
    simp only [Pi.zero_apply] at *; omega
  · have hcol := h.1.inSet_col j
    have hsp := spread_le hC (fun v => st.2 v j) (fun u v huv => by
      have := h.edge_lipschitz hB hcol h0 (show Adj B v u by
        unfold Adj at huv ⊢; rw [hB u v]; exact neg_ne_zero.2 huv)
      simp only [Pi.zero_apply] at this; beta_reduce; omega) i j
    have := h.1.1 j
    simp only at hsp; omega

/-- The normalized state produced by one letter allows the height vector `0` (its reference is
reachable). -/
lemma upd_inSet_zero {B : Mat n} {k : Fin n} {st st' : State n} (hD : Closed st.2)
    (hu : upd B k st = some st') : InSet st'.2 0 := by
  unfold upd at hu
  split_ifs at hu with hs
  cases hu
  intro i j
  have := normD_col_nonneg (closed_newD hD hs) ⟨0, k.pos⟩ i j
  simpa using this

/-- **All states of the algorithm are normalized**: along every word without a stall the state has
reference degrees in `{0,1}` and table entries in `[0, n - 1]`, so it ranges over a finite set. -/
theorem runAlg_bounds {B : Mat n} (hB : IsSkew B) (hC : IsConnected B) {o : Equiv.Perm (Fin n)}
    (ho : TotallyProper B o) (ks : List (Fin n)) {st : State n}
    (hr : runAlg B (cutDeg o, 0) ks = some st) :
    (∀ i j, 0 < mutateSeq ks B i j → st.1 i j = 0 ∨ st.1 i j = 1) ∧
      ∀ i j, 0 ≤ st.2 i j ∧ st.2 i j ≤ n - 1 := by
  have hd := (runAlg_spec ks hB hC (describes_init hB hC o)
    (fun o' h => TotallyProper.of_lwEquiv ho h)).2 st hr
  refine hd.bounds (mutateSeq_isSkew ks hB) (isConnected_mutateSeq hC ks) ?_
  -- every state of the run allows `0`
  have key : ∀ (ks : List (Fin n)) (B : Mat n) (st st' : State n), Closed st.2 →
      InSet st.2 0 → runAlg B st ks = some st' → InSet st'.2 0 := by
    intro ks
    induction ks with
    | nil => intro B st st' _ h0 hr; simp only [runAlg, Option.some.injEq] at hr; subst hr; exact h0
    | cons k ks ih =>
      intro B st st' hD h0 hr
      cases hu : upd B k st with
      | none => simp [runAlg, hu] at hr
      | some st₁ =>
        have hr' : runAlg (mutate k B) st₁ ks = some st' := by simpa [runAlg, hu] using hr
        have hD1 : Closed st₁.2 := by
          unfold upd at hu; split_ifs at hu with hs; cases hu
          exact (closed_newD hD hs).normD _
        exact ih _ _ _ hD1 (upd_inSet_zero hD hu) hr'
  exact key ks B _ st ⟨fun i => rfl, fun i j m => by simp⟩ (fun i j => by simp) hr

/-- **Canonicity** [P10-PROOF]: two sets of lifts described by the same state of the same matrix
consist of the same linear wiggle classes; hence they have the same continuations. -/
theorem Describes.same_classes {B : Mat n} (hB : IsSkew B)
    {L₁ L₂ : Equiv.Perm (Fin n) → Prop} {st : State n} (h₁ : Describes B L₁ st)
    (h₂ : Describes B L₂ st) (hL₁ : ∀ o, L₁ o → TotallyProper B o) {o : Equiv.Perm (Fin n)}
    (ho : L₁ o) : ∃ o', L₂ o' ∧ LWEquiv B o o' := by
  obtain ⟨q, hq⟩ := h₁.exists_hasDeg' hB hL₁ ho
  obtain ⟨o', ho', hq'⟩ := (h₂.2 q).2 ((h₁.2 q).1 ⟨o, ho, hq⟩)
  refine ⟨o', ho', (lwEquiv_iff_cutDeg hB).2 fun i j hij => ?_⟩
  rw [hq i j hij, hq' i j hij]

/-- **TLP recognition by the forward update, without assuming the cyclic class**: on a connected
matrix, `(B, o)` is TLP iff its cyclic closure is totally proper and along every word the update
never stalls and the endpoint test passes. (For mutation-acyclic `B`, total properness of `o` is the
condition on chordless windings, `neville_totallyProper_iff`.) -/
theorem tlp_iff_totallyProper_and_no_stall {B : Mat n} (hB : IsSkew B) (hC : IsConnected B)
    (o : Equiv.Perm (Fin n)) :
    TLP B o ↔ TotallyProper B o ∧
      ∀ ks, ∃ st, runAlg B (cutDeg o, 0) ks = some st ∧ EndTest (mutateSeq ks B) st := by
  constructor
  · intro h
    have ho := tlp_cyclic_totallyProper hB h
    exact ⟨ho, (tlp_iff_no_stall hB hC ho).1 h⟩
  · rintro ⟨ho, h⟩
    exact (tlp_iff_no_stall hB hC ho).2 h

end QuiverMutation.TLP
