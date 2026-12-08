import QuiverMutation.Tang.Unfreeze

/-!
# Generic facts for the strong NP-hardness reduction (Tang §9)

Tang, *Undecidability of quiver mutation equivalence* (hexagon:2611.00163, arXiv-style id
2611.00158v2), §"Exact cover and strong NP-hardness". Generic lemmas on `Tang.gmutate`:

* `corr_pp`, `corr_nn`, `corr_pn`, `corr_np`: the correction term on known signs;
* `gmutate_neg`, `gmutateSeq_neg`: mutation commutes with negation (reversing all arrows);
* `Indep`, `gmutateSeq_perm`: mutations at pairwise nonadjacent indices commute (on the whole matrix);
* `RowGcd`, `rowGcd_gmutate_iff`: the common divisors of a labelled row are a mutation invariant
  (Tang §7, "use the gcd of each labelled row").
-/

namespace TangNP

open QuiverMutation Matrix Tang

/-! ### The correction term on known signs -/

lemma corr_pp {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) : corr p q = p * q := by
  simp [corr, pos_of_nonneg hp, pos_of_nonneg hq, pos_of_nonpos (neg_nonpos.2 hp)]

lemma corr_nn {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) : corr (-p) (-q) = -(p * q) := by
  rw [corr_neg_neg, corr_pp hp hq]

lemma corr_pn {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) : corr p (-q) = 0 := by
  simp [corr, pos_of_nonpos (neg_nonpos.2 hq), pos_of_nonpos (neg_nonpos.2 hp)]

lemma corr_np {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) : corr (-p) q = 0 := by
  simp [corr, pos_of_nonpos (neg_nonpos.2 hp), pos_of_nonpos (neg_nonpos.2 hq)]

/-- Two entries of the same sign: no correction across `x → k → y` when `y`'s entry is reversed. -/
lemma corr_same_sign {x y : ℤ} (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) : corr x (-y) = 0 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact corr_pn hx hy
  · have := corr_np (neg_nonneg.2 hx) (neg_nonneg.2 hy)
    simpa only [neg_neg] using this

/-- `corr` against a sign `s = ±1`. -/
lemma corr_sign {s : ℤ} (hs : s = 1 ∨ s = -1) {p q : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    corr (p * s) (q * s) = p * q * s ∧ corr (p * s) (-(q * s)) = 0 := by
  rcases hs with rfl | rfl
  · simp only [mul_one]; exact ⟨corr_pp hp hq, corr_pn hp hq⟩
  · simp only [mul_neg, mul_one, neg_neg]; exact ⟨corr_nn hp hq, corr_np hp hq⟩

section Generic

variable {ι : Type*} [DecidableEq ι]

/-! ### Negation -/

theorem gmutate_neg (k : ι) (B : Matrix ι ι ℤ) : gmutate k (-B) = -gmutate k B := by
  ext i j
  simp only [gmutate_apply, Matrix.neg_apply]
  split_ifs
  · rfl
  · rw [corr_neg_neg]; ring

theorem gmutateSeq_neg (ks : List ι) (B : Matrix ι ι ℤ) : gmutateSeq ks (-B) = -gmutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp [gmutate_neg, ih]

theorem gmutateSeq_smul_sign {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (ks : List ι) (B : Matrix ι ι ℤ) :
    gmutateSeq ks (ε • B) = ε • gmutateSeq ks B := by
  rcases hε with rfl | rfl
  · simp
  · simp [gmutateSeq_neg]

/-! ### Pairwise nonadjacent indices -/

/-- The indices satisfying `P` are pairwise nonadjacent (including `B x x = 0`). -/
def Indep (P : ι → Prop) (B : Matrix ι ι ℤ) : Prop := ∀ x y, P x → P y → B x y = 0

theorem Indep.gmutate {P : ι → Prop} {B : Matrix ι ι ℤ} (h : Indep P B) {k : ι} (hk : P k) :
    Indep P (gmutate k B) := by
  intro x y hx hy
  rw [gmutate_apply]
  split_ifs
  · rw [h x y hx hy, neg_zero]
  · rw [h x y hx hy, h x k hx hk, corr_zero_left, add_zero]

theorem Indep.gmutateSeq {P : ι → Prop} {B : Matrix ι ι ℤ} (h : Indep P B) {ks : List ι}
    (hks : ∀ x ∈ ks, P x) : Indep P (gmutateSeq ks B) := by
  induction ks generalizing B with
  | nil => exact h
  | cons k ks ih =>
    exact ih (h.gmutate (hks k (by simp))) (fun x hx => hks x (by simp [hx]))

/-- Mutations at pairwise nonadjacent indices may be reordered. -/
theorem gmutateSeq_perm {P : ι → Prop} {ks ks' : List ι} (hp : ks.Perm ks') :
    ∀ {B : Matrix ι ι ℤ}, Indep P B → (∀ x ∈ ks, P x) → gmutateSeq ks B = gmutateSeq ks' B := by
  induction hp with
  | nil => intro B _ _; rfl
  | cons x _ ih =>
    intro B hB hks
    simp only [gmutateSeq_cons]
    exact ih (hB.gmutate (hks x (by simp))) (fun y hy => hks y (by simp [hy]))
  | swap x y l =>
    intro B hB hks
    simp only [gmutateSeq_cons]
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hx : P x := hks x (by simp)
      have hy : P y := hks y (by simp)
      rw [gmutate_comm (Ne.symm hxy) (hB y x hy hx) (hB x y hx hy)]
  | trans h₁ _ ih₁ ih₂ =>
    intro B hB hks
    rw [ih₁ hB hks, ih₂ hB (fun x hx => hks x (h₁.symm.subset hx))]

/-! ### Common divisors of a row -/

/-- `g` divides every entry of row `x`. -/
def RowDvd (B : Matrix ι ι ℤ) (x : ι) (g : ℤ) : Prop := ∀ y, g ∣ B x y

theorem RowDvd.gmutate {B : Matrix ι ι ℤ} {x : ι} {g : ℤ} (h : RowDvd B x g) (k : ι) :
    RowDvd (gmutate k B) x g := by
  intro y
  rw [gmutate_apply]
  split_ifs
  · exact (h y).neg_right
  · exact dvd_add (h y) ((h k).trans (dvd_corr _ _))

/-- The common divisors of a labelled row are invariant under mutation. -/
theorem rowDvd_gmutate_iff (B : Matrix ι ι ℤ) (x : ι) (g : ℤ) (k : ι) :
    RowDvd (gmutate k B) x g ↔ RowDvd B x g :=
  ⟨fun h => by simpa using h.gmutate k, fun h => h.gmutate k⟩

theorem rowDvd_gmutateSeq_iff (ks : List ι) (B : Matrix ι ι ℤ) (x : ι) (g : ℤ) :
    RowDvd (gmutateSeq ks B) x g ↔ RowDvd B x g := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [gmutateSeq_cons, ih, rowDvd_gmutate_iff]

omit [DecidableEq ι] in
theorem rowDvd_grelabel_iff (π : Equiv.Perm ι) (B : Matrix ι ι ℤ) (x : ι) (g : ℤ) :
    RowDvd (grelabel π B) x g ↔ RowDvd B (π x) g := by
  constructor
  · intro h y
    have := h (π.symm y)
    simpa [grelabel] using this
  · intro h y
    exact h (π y)

/-- Row `x` has gcd `γ` (in divisibility form). -/
def RowGcd (B : Matrix ι ι ℤ) (x : ι) (γ : ℤ) : Prop := ∀ g, RowDvd B x g ↔ g ∣ γ

/-- A successful endpoint permutation matches row gcds. -/
theorem rowGcd_transfer {B B' : Matrix ι ι ℤ} {ks : List ι} {π : Equiv.Perm ι}
    (h : gmutateSeq ks B = grelabel π B') {x : ι} {γ γ' : ℤ} (hγ : RowGcd B x γ)
    (hγ' : RowGcd B' (π x) γ') : γ ∣ γ' ∧ γ' ∣ γ := by
  have key : ∀ g, RowDvd B x g ↔ RowDvd B' (π x) g := by
    intro g
    rw [← rowDvd_gmutateSeq_iff ks, h, rowDvd_grelabel_iff]
  exact ⟨(hγ' γ).1 ((key γ).1 ((hγ γ).2 dvd_rfl)), (hγ γ').1 ((key γ').2 ((hγ' γ').2 dvd_rfl))⟩

end Generic

end TangNP
