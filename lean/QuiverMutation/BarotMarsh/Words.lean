import QuiverMutation.BarotMarsh.Defs

/-!
# Barot–Marsh: cycle words and cyclic symmetry ([BM, Lemma 4.1])

* `prodUp f a L = f a ⋯ f (a+L-1)`, `prodDown f a L = f (a+L-1) ⋯ f a`;
* `PCyc M d g`: `g : ℕ → Fin n` of period `d` runs around a chordless cycle `g 0 → g 1 → ⋯ → g d = g 0` of `M`
  with weight-one arrows; `isCycle1_iff_pcyc` links it with `IsCycle1`;
* `cycleWord_eq`: the cycle element in the form `x_{g 0} U x_{g (d-1)} U⁻¹`, `U = x_{g 1} ⋯ x_{g (d-2)}`;
* `rot_all` ([BM, Lemma 4.1]): given (R1), (R2), the relation `r² = e` for one rotation of a cycle implies it for
  every rotation, via `r(i_{d-1}, i_0) = s_0 s_{d-1} r(i_0, i_1) s_{d-1} s_0`.
-/

namespace QuiverMutation

namespace BarotMarsh

variable {n : ℕ}

section Prod

variable {G : Type*} [Group G]

/-- `prodUp f a L = f a * f (a+1) * ⋯ * f (a+L-1)`. -/
def prodUp (f : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | L + 1 => prodUp f a L * f (a + L)

/-- `prodDown f a L = f (a+L-1) * ⋯ * f (a+1) * f a`. -/
def prodDown (f : ℕ → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | L + 1 => f (a + L) * prodDown f a L

@[simp] lemma prodUp_zero (f : ℕ → G) (a : ℕ) : prodUp f a 0 = 1 := rfl

lemma prodUp_succ (f : ℕ → G) (a L : ℕ) : prodUp f a (L + 1) = prodUp f a L * f (a + L) := rfl

lemma prodUp_succ' (f : ℕ → G) (a L : ℕ) : prodUp f a (L + 1) = f a * prodUp f (a + 1) L := by
  induction L with
  | zero => simp [prodUp]
  | succ L ih =>
    rw [prodUp_succ, ih, prodUp_succ, mul_assoc, show a + (L + 1) = a + 1 + L by omega]

lemma prodUp_congr {f g : ℕ → G} {a b L : ℕ} (h : ∀ t < L, f (a + t) = g (b + t)) :
    prodUp f a L = prodUp g b L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [prodUp_succ, prodUp_succ, ih (fun t ht => h t (by omega)), h L (by omega)]

lemma prodDown_eq_inv {f : ℕ → G} {a L : ℕ} (h : ∀ t < L, f (a + t) * f (a + t) = 1) :
    prodDown f a L = (prodUp f a L)⁻¹ := by
  induction L with
  | zero => simp [prodDown]
  | succ L ih =>
    rw [prodDown, prodUp_succ, ih (fun t ht => h t (by omega)), _root_.mul_inv_rev,
      inv_eq_of_mul_eq_one_right (h L (by omega))]

lemma commute_prodUp {f : ℕ → G} {a L : ℕ} {c : G} (h : ∀ t < L, Commute c (f (a + t))) :
    Commute c (prodUp f a L) := by
  induction L with
  | zero => exact Commute.one_right c
  | succ L ih => rw [prodUp_succ]; exact (ih fun t ht => h t (by omega)).mul_right (h L (by omega))

lemma prodUp_conj (f : ℕ → G) (a L : ℕ) (c : G) :
    prodUp (fun t => c * f t * c⁻¹) a L = c * prodUp f a L * c⁻¹ := by
  induction L with
  | zero => simp
  | succ L ih => rw [prodUp_succ, ih, prodUp_succ]; group

lemma ofFn_prod_eq (L : ℕ) (h : Fin L → G) (f : ℕ → G) (a : ℕ) (hf : ∀ i : Fin L, h i = f (a + i)) :
    (List.ofFn h).prod = prodUp f a L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, prodUp_succ,
      ih _ (fun i => hf i.castSucc)]
    simp [hf (Fin.last L)]

lemma ofFn_reverse_prod_eq (L : ℕ) (h : Fin L → G) (f : ℕ → G) (a : ℕ)
    (hf : ∀ i : Fin L, h i = f (a + i)) : (List.ofFn h).reverse.prod = prodDown f a L := by
  induction L with
  | zero => simp [prodDown]
  | succ L ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.prod_append, prodDown,
      ← ih _ (fun i => hf i.castSucc)]
    simp [hf (Fin.last L)]

/-- The cycle element of `g 0, …, g (m+1)` through ℕ-indexed products. -/
lemma cycleWord_eq_prod (x : Fin n → G) (m : ℕ) (g : ℕ → Fin n) :
    cycleWord x (fun i : Fin (m + 2) => g i) =
      prodUp (fun t => x (g t)) 0 (m + 2) * prodDown (fun t => x (g t)) 1 m := by
  unfold cycleWord
  congr 1
  · rw [List.map_ofFn]
    exact ofFn_prod_eq _ _ _ 0 (fun i => by simp)
  · rw [List.ofFn_succ, List.tail_cons, List.ofFn_succ', List.concat_eq_append, List.dropLast_concat,
      List.map_reverse, List.map_ofFn]
    exact ofFn_reverse_prod_eq _ _ _ 1 (fun i => by simp [Nat.add_comm])

/-- **Normal form of the cycle element**: `r = x_{g 0} U x_{g (m+1)} U⁻¹` with `U = x_{g 1} ⋯ x_{g m}`, given
(R1). -/
lemma cycleWord_eq (x : Fin n → G) (h1 : ∀ i, x i * x i = 1) (m : ℕ) (g : ℕ → Fin n) :
    cycleWord x (fun i : Fin (m + 2) => g i) =
      x (g 0) * prodUp (fun t => x (g t)) 1 m * x (g (m + 1)) * (prodUp (fun t => x (g t)) 1 m)⁻¹ := by
  rw [cycleWord_eq_prod, prodDown_eq_inv (fun t _ => h1 _), prodUp_succ, prodUp_succ']
  simp

end Prod

/-! ### Coxeter relations between two generators -/

section Rel

variable {G : Type*} [Group G]

lemma inv_of_sq {a : G} (h : a * a = 1) : a⁻¹ = a := inv_eq_of_mul_eq_one_right h

/-- `(ab)² = 1` for involutions: `a, b` commute. -/
lemma comm_of_sq {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : (a * b) ^ 2 = 1) : a * b = b * a := by
  have e : a * b * (a * b) = 1 := by rw [← pow_two]; exact h
  have : a * b = (a * b)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
  rw [this, _root_.mul_inv_rev, inv_of_sq ha, inv_of_sq hb]

lemma pow_three_eq (a b : G) : (a * b) ^ 3 = a * b * a * (b * a * b) := by
  simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- `(ab)³ = 1` for involutions: the braid relation `aba = bab`. -/
lemma braid_of_cube {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : (a * b) ^ 3 = 1) :
    a * b * a = b * a * b := by
  rw [pow_three_eq] at h
  have := inv_eq_of_mul_eq_one_right h
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, inv_of_sq ha, inv_of_sq hb] at this
  rw [← this, mul_assoc]

lemma sq_of_comm {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b = b * a) : (a * b) ^ 2 = 1 := by
  rw [pow_two, mul_assoc, ← mul_assoc b, ← h, mul_assoc, ← mul_assoc, ha, one_mul, hb]

lemma cube_of_braid {a b : G} (ha : a * a = 1) (hb : b * b = 1) (h : a * b * a = b * a * b) :
    (a * b) ^ 3 = 1 := by
  rw [pow_three_eq, h]
  calc b * a * b * (b * a * b) = b * a * (b * b) * a * b := by simp only [mul_assoc]
    _ = 1 := by rw [hb, mul_one, mul_assoc b a a, ha, mul_one, hb]

/-- The key identity of [BM, Lemma 4.1] (with `a = s_0`, `b = s_{d-1}`, `c = s_{d-2}`, `P = s_1 ⋯ s_{d-3}`):
`b (aP) c (aP)⁻¹ = (ab) (a (Pc) b (Pc)⁻¹) (ab)⁻¹`. -/
lemma rot_identity {a b c P : G} (ha : a * a = 1) (hb : b * b = 1) (hc : c * c = 1) (hbP : Commute b P)
    (hbc : b * c * b = c * b * c) (hab : a * b * a = b * a * b) :
    b * (a * P) * c * (a * P)⁻¹ = (a * b) * (a * (P * c) * b * (P * c)⁻¹) * (a * b)⁻¹ := by
  have ia := inv_of_sq ha; have ib := inv_of_sq hb; have ic := inv_of_sq hc
  have hbP' : b * P⁻¹ = P⁻¹ * b := (hbP.inv_right).eq
  -- RHS = a b a P (c b c) P⁻¹ b a = a b a P b c b P⁻¹ b a
  have e1 : (a * b) * (a * (P * c) * b * (P * c)⁻¹) * (a * b)⁻¹
      = a * b * a * P * (c * b * c) * P⁻¹ * b * a := by
    simp only [_root_.mul_inv_rev, ia, ib, ic]; group
  rw [e1, ← hbc]
  have e2 : a * b * a * P * (b * c * b) * P⁻¹ * b * a = a * b * a * (P * b) * c * (b * P⁻¹) * b * a := by
    group
  rw [e2, ← hbP.eq, hbP']
  have e3 : a * b * a * (b * P) * c * (P⁻¹ * b) * b * a = (a * b * a) * b * P * c * P⁻¹ * (b * b) * a := by
    group
  rw [e3, hab, hb]
  have e4 : b * a * b * b * P * c * P⁻¹ * 1 * a = b * a * (b * b) * P * c * P⁻¹ * a := by group
  rw [e4, hb, _root_.mul_inv_rev, ia]; group

end Rel

/-! ### Periodic description of cycles -/

/-- `g` (period `d`) runs around a chordless cycle `g 0 → g 1 → ⋯ → g (d-1) → g d = g 0` of `M`, all of whose
arrows have weight one. -/
structure PCyc (M : Mat n) (d : ℕ) (g : ℕ → Fin n) : Prop where
  per : ∀ t, g (t + d) = g t
  three : 3 ≤ d
  inj : ∀ a e, 0 < e → e < d → g (a + e) ≠ g a
  fwd : ∀ t, M (g t) (g (t + 1)) = 1
  chord : ∀ a e, 2 ≤ e → e + 2 ≤ d → M (g a) (g (a + e)) = 0

namespace PCyc

variable {M : Mat n} {d : ℕ} {g : ℕ → Fin n}

lemma shift (h : PCyc M d g) (s : ℕ) : PCyc M d (fun t => g (t + s)) where
  per t := by rw [show t + d + s = t + s + d by omega]; exact h.per _
  three := h.three
  inj a e he1 he2 := by rw [show a + e + s = a + s + e by omega]; exact h.inj _ _ he1 he2
  fwd t := by rw [show t + 1 + s = t + s + 1 by omega]; exact h.fwd _
  chord a e he1 he2 := by rw [show a + e + s = a + s + e by omega]; exact h.chord _ _ he1 he2

lemma per' (h : PCyc M d g) (t c : ℕ) : g (t + c * d) = g t := by
  induction c with
  | zero => simp
  | succ c ih => rw [show t + (c + 1) * d = t + c * d + d by ring, h.per, ih]

lemma mod (h : PCyc M d g) (t : ℕ) : g (t % d) = g t := by
  conv_rhs => rw [← Nat.mod_add_div t d, mul_comm, h.per']

lemma ne (h : PCyc M d g) {a b : ℕ} (ha : a < d) (hb : b < d) (hab : a ≠ b) : g a ≠ g b := by
  rcases Nat.lt_or_gt_of_ne hab with h' | h'
  · have := h.inj a (b - a) (by omega) (by omega)
    rw [show a + (b - a) = b by omega] at this; exact this.symm
  · have := h.inj b (a - b) (by omega) (by omega)
    rwa [show b + (a - b) = a by omega] at this

lemma chord' (h : PCyc M d g) (hM : IsSkew M) {a b : ℕ} (_ha : a < d) (_hb : b < d)
    (h1 : a + 2 ≤ b ∨ b + 2 ≤ a) (h2 : b + 2 ≤ a + d) (h3 : a + 2 ≤ b + d) : M (g a) (g b) = 0 := by
  rcases h1 with h1 | h1
  · have := h.chord a (b - a) (by omega) (by omega)
    rwa [show a + (b - a) = b by omega] at this
  · have := h.chord b (a - b) (by omega) (by omega)
    rw [show b + (a - b) = a by omega] at this
    rw [hM, this, neg_zero]

lemma fwd_last (h : PCyc M d g) : M (g (d - 1)) (g 0) = 1 := by
  have := h.fwd (d - 1)
  rwa [show d - 1 + 1 = 0 + d by have := h.three; omega, h.per] at this

end PCyc

/-- The periodic extension of `w : Fin ℓ → Fin n`. -/
def ext {ℓ : ℕ} (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (t : ℕ) : Fin n := w ⟨t % ℓ, Nat.mod_lt _ hℓ⟩

lemma ext_fin {ℓ : ℕ} (w : Fin ℓ → Fin n) (hℓ : 0 < ℓ) (i : Fin ℓ) : ext w hℓ i = w i := by
  simp [ext, Nat.mod_eq_of_lt i.2]

lemma finRotate_val {ℓ : ℕ} (i : Fin ℓ) :
    (finRotate ℓ i : ℕ) = (if (i : ℕ) + 1 = ℓ then 0 else (i : ℕ) + 1 : ℕ) := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by have := i.2; omega⟩
  rw [coe_finRotate]
  by_cases h : i = Fin.last m
  · subst h; simp
  · rw [if_neg h, if_neg]; intro e; apply h; ext; simp; omega

lemma pcyc_of_isCycle1 {M : Mat n} {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsCycle1 M w) :
    PCyc M ℓ (ext w (by have := hw.1.three; omega)) := by
  have h3 := hw.1.three
  have hℓ : 0 < ℓ := by omega
  -- rotation of `⟨t % ℓ⟩` is `⟨(t+1) % ℓ⟩`
  have hrot : ∀ t, finRotate ℓ ⟨t % ℓ, Nat.mod_lt _ hℓ⟩ = ⟨(t + 1) % ℓ, Nat.mod_lt _ hℓ⟩ := by
    intro t
    ext
    rw [finRotate_val]
    show (if t % ℓ + 1 = ℓ then 0 else t % ℓ + 1) = (t + 1) % ℓ
    have := Nat.mod_lt t hℓ
    have key : (t + 1) % ℓ = if t % ℓ + 1 = ℓ then 0 else t % ℓ + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < ℓ by omega)]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    exact key.symm
  -- positions mod ℓ
  have hmodne : ∀ a e, 0 < e → e < ℓ → (a + e) % ℓ ≠ a % ℓ := by
    intro a e h1 h2 h
    have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show a + e - a = e by omega, Nat.mod_eq_of_lt h2] at this
    omega
  refine ⟨fun t => ?_, h3, fun a e h1 h2 => ?_, fun t => ?_, fun a e h1 h2 => ?_⟩
  · simp [ext, Nat.add_mod_right]
  · intro h
    exact hmodne a e h1 h2 (congrArg Fin.val (hw.1.inj h))
  · have := hw.2 ⟨t % ℓ, Nat.mod_lt _ hℓ⟩
    rwa [hrot] at this
  · apply hw.1.chordless
    · intro h; exact hmodne a e (by omega) (by omega) (congrArg Fin.val h).symm
    · intro h
      have := congrArg Fin.val h
      rw [hrot] at this
      simp only at this
      exact hmodne (a + 1) (e - 1) (by omega) (by omega) (by rw [show a + 1 + (e - 1) = a + e by omega]; exact this)
    · intro h
      have := congrArg Fin.val h
      rw [hrot] at this
      simp only at this
      have h' : (a + e + 1 + (ℓ - e - 1)) % ℓ = a % ℓ := by
        rw [show a + e + 1 + (ℓ - e - 1) = a + ℓ by omega, Nat.add_mod_right]
      exact hmodne (a + e + 1) (ℓ - e - 1) (by omega) (by omega) (by rw [h', ← this])

lemma isCycle1_of_pcyc {M : Mat n} (hM : IsSkew M) {d : ℕ} {g : ℕ → Fin n} (h : PCyc M d g) :
    IsCycle1 M (fun i : Fin d => g i) := by
  have h3 := h.three
  refine ⟨⟨h3, fun i j e => ?_, fun i => ?_, fun i j hij h1 h2 => ?_⟩, fun i => ?_⟩
  · by_contra hne
    exact h.ne i.2 j.2 (fun e' => hne (Fin.ext e')) e
  · have := h.fwd i
    show M (g i) (g (finRotate d i)) ≠ 0
    rw [finRotate_val]
    split_ifs with hi
    · rw [show (i : ℕ) + 1 = 0 + d by omega, h.per] at this; rw [this]; norm_num
    · rw [this]; norm_num
  · show M (g i) (g j) = 0
    have hi := i.2; have hj := j.2
    rw [Ne, Fin.ext_iff, finRotate_val] at h1 h2
    rw [Ne, Fin.ext_iff] at hij
    split_ifs at h1 h2 <;> exact h.chord' hM i.2 j.2 (by omega) (by omega) (by omega)
  · have := h.fwd i
    show M (g i) (g (finRotate d i)) = 1
    rw [finRotate_val]
    split_ifs with hi
    · rwa [show (i : ℕ) + 1 = 0 + d by omega, h.per] at this
    · exact this

/-! ### Cyclic symmetry [BM, Lemma 4.1] -/

section Rot

variable {G : Type*} [Group G] {M : Mat n} {x : Fin n → G}

/-- (R2) for an adjacent pair `M i j = ±1`: the braid relation. -/
lemma braid_of_adj (h1 : ∀ i, x i * x i = 1) (h2 : ∀ i j, i ≠ j → (x i * x j) ^ mB M i j = 1)
    {i j : Fin n} (hij : i ≠ j) (hM : |M i j| = 1) : x i * x j * x i = x j * x i * x j := by
  have := h2 i j hij
  rw [mB, if_neg (by intro e; rw [e] at hM; simp at hM), if_pos hM] at this
  exact braid_of_cube (h1 i) (h1 j) this

/-- (R2) for a non-adjacent pair: the generators commute. -/
lemma comm_of_nonadj (h1 : ∀ i, x i * x i = 1) (h2 : ∀ i j, i ≠ j → (x i * x j) ^ mB M i j = 1)
    {i j : Fin n} (hM : M i j = 0) : x i * x j = x j * x i := by
  by_cases hij : i = j
  · rw [hij]
  have := h2 i j hij
  rw [mB, if_pos hM] at this
  exact comm_of_sq (h1 i) (h1 j) this

/-- One step of [BM, Lemma 4.1]: the relation for the rotation starting at `g 1` gives the one starting at
`g 0`. -/
lemma rot_step (hM : IsSkew M) (h1 : ∀ i, x i * x i = 1) (h2 : ∀ i j, i ≠ j → (x i * x j) ^ mB M i j = 1)
    {d : ℕ} {g : ℕ → Fin n} (hc : PCyc M d g)
    (h : cycleWord x (fun i : Fin d => g (i + 1)) ^ 2 = 1) : cycleWord x (fun i : Fin d => g i) ^ 2 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by have := hc.three; omega⟩
  have hm : 1 ≤ m := by have := hc.three; omega
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  set F : ℕ → G := fun t => x (g t) with hF
  set a := x (g 1)
  set b := x (g 0)
  set c := x (g (k + 2))
  set P := prodUp F 2 k
  have e0 : cycleWord x (fun i : Fin (k + 1 + 2) => g i) = b * (a * P) * c * (a * P)⁻¹ := by
    rw [cycleWord_eq x h1, prodUp_succ']
  have e1 : cycleWord x (fun i : Fin (k + 1 + 2) => g (i + 1)) = a * (P * c) * b * (P * c)⁻¹ := by
    rw [cycleWord_eq x h1 (k + 1) (fun t => g (t + 1))]
    have hP : prodUp (fun t => x (g (t + 1))) 1 (k + 1) = P * c := by
      rw [prodUp_succ]
      congr 1
      · exact prodUp_congr (fun t _ => by
          show x (g (1 + t + 1)) = x (g (2 + t)); rw [show 1 + t + 1 = 2 + t by omega])
      · show x (g (1 + k + 1)) = x (g (k + 2)); rw [show 1 + k + 1 = k + 2 by omega]
    rw [hP]
    have hb : x (g (k + 1 + 1 + 1)) = b := by
      rw [show k + 1 + 1 + 1 = 0 + (k + 1 + 2) by omega, hc.per]
    simp only [zero_add, hb]
    rfl
  -- the relations used
  have hbP : Commute b P := commute_prodUp fun t ht => by
    show x (g 0) * x (g (2 + t)) = x (g (2 + t)) * x (g 0)
    exact comm_of_nonadj h1 h2 (by
      have := hc.chord 0 (2 + t) (by omega) (by omega); simpa using this)
  have hne : ∀ {u v : ℕ}, u < k + 1 + 2 → v < k + 1 + 2 → u ≠ v → g u ≠ g v := fun hu hv huv =>
    hc.ne hu hv huv
  have hbc : b * c * b = c * b * c := by
    refine braid_of_adj h1 h2 (hne (by omega) (by omega) (by omega)) ?_
    have := hc.fwd_last
    rw [show k + 1 + 2 - 1 = k + 2 by omega] at this
    rw [hM, this]; norm_num
  have hab : a * b * a = b * a * b := by
    refine braid_of_adj h1 h2 (hne (by omega) (by omega) (by omega)) ?_
    rw [hM, hc.fwd 0]; norm_num
  rw [e0, rot_identity (h1 _) (h1 _) (h1 _) hbP hbc hab, ← e1, conj_pow, h, mul_one, mul_inv_cancel]

/-- **[BM, Lemma 4.1]** Given (R1) and (R2), the cycle relation for the rotation starting at `g s` implies the
one starting at `g 0`. -/
lemma rot_all (hM : IsSkew M) (h1 : ∀ i, x i * x i = 1) (h2 : ∀ i j, i ≠ j → (x i * x j) ^ mB M i j = 1)
    {d : ℕ} {g : ℕ → Fin n} (hc : PCyc M d g) (s : ℕ)
    (h : cycleWord x (fun i : Fin d => g (i + s)) ^ 2 = 1) : cycleWord x (fun i : Fin d => g i) ^ 2 = 1 := by
  induction s generalizing g with
  | zero => simpa using h
  | succ s ih =>
    apply ih hc
    have e : (fun i : Fin d => g (i + (s + 1))) = (fun i : Fin d => (fun t => g (t + s)) (i + 1)) := by
      funext i; simp only; congr 1; omega
    rw [e] at h
    exact rot_step hM h1 h2 (hc.shift s) h

end Rot

end BarotMarsh

end QuiverMutation
