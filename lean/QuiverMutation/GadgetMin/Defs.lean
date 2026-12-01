import QuiverMutation.Tang.GMat

/-!
# Minimum gadget size: definitions and basic reductions (milestone GM1)

`docs/size-reduction/GADGET-MIN.md`, §1 and §7.

* `Idx n = Fin n ⊕ Fin 2` (active vertices `inl a`, frozen `f = inr 0`, `g = inr 1`), `sh01 n`,
  **`IsGadget n G w δ`** (skew, even active block, `μ_w(G) = G + δ·sh`), `FullGadget` ((G1)–(G5) of
  `PROVER-PROMPT-GADGET.md`).
* (B1)–(B3) on an arbitrary index type: `gmutateSeq_add_sh`, `gmutate_neg`, `gmutateSeq_neg`,
  `gmutate_eq_self_of_row_zero`, `corr_comm`, `even_corr`.
* Reductions of a gadget equation: `IsGadget.cancel`, `IsGadget.conj`, `IsGadget.rotate`,
  `IsGadget.neg`, `IsGadget.delta_eq_zero_of_eq`, and the invariance of skewness and evenness.
* Reduced coordinates for `n = 3`: `ev B k = B_{k+1,k+2}`, `qv B r j = B_{inr r, inl j}`, and the
  mutation formulas `ev_gmutate`, `qv_gmutate`, `fg_gmutate`.
-/

namespace GadgetMin

open QuiverMutation Tang Matrix

/-! ### Generic facts -/

section Generic

variable {ι : Type*} [DecidableEq ι]

lemma corr_comm (x y : ℤ) : corr x y = corr y x := by unfold corr; ring

lemma even_pos {x : ℤ} (h : Even x) : Even (pos x) := by
  unfold pos
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx]; exact ⟨0, by ring⟩
  · rw [max_eq_left hx]; exact h

lemma even_corr {x y : ℤ} (hx : Even x) (_hy : Even y) : Even (corr x y) := by
  unfold corr
  exact Even.sub ((even_pos hx).mul_right _) ((even_pos (Even.neg hx)).mul_right _)

lemma gmutateSeq_add_sh {f g : ι} {ks : List ι} (hks : ∀ k ∈ ks, k ≠ f ∧ k ≠ g)
    (B : Matrix ι ι ℤ) (b : ℤ) : gmutateSeq ks (B + b • sh f g) = gmutateSeq ks B + b • sh f g := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    have hk := hks k (by simp)
    rw [gmutateSeq_cons, gmutateSeq_cons, gmutate_add_sh hk.1 hk.2,
      ih (fun l hl => hks l (by simp [hl]))]

lemma gmutate_neg (k : ι) (B : Matrix ι ι ℤ) : gmutate k (-B) = -gmutate k B := by
  ext x y
  simp only [gmutate_apply, neg_apply, corr_neg_neg]
  split_ifs <;> ring

lemma gmutateSeq_neg (ks : List ι) (B : Matrix ι ι ℤ) : gmutateSeq ks (-B) = -gmutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [gmutateSeq_cons, gmutateSeq_cons, gmutate_neg, ih]

/-- Mutation at a zero row is the identity. -/
lemma gmutate_eq_self_of_row_zero {B : Matrix ι ι ℤ} (hB : GIsSkew B) {k : ι}
    (h : ∀ y, B k y = 0) : gmutate k B = B := by
  ext x y
  have hxk : B x k = 0 := by rw [hB k x, h x, neg_zero]
  rw [gmutate_apply]
  split_ifs with hc
  · rcases hc with rfl | rfl
    · rw [h y, neg_zero]
    · rw [hxk, neg_zero]
  · rw [hxk, corr_zero_left, add_zero]

lemma sh_apply_self (f g : ι) : sh f g f g = 1 := by simp [sh]

lemma sh_apply_of_ne {f g x : ι} (hf : x ≠ f) (hg : x ≠ g) (y : ι) : sh f g x y = 0 := by
  simp [sh, hf, hg]

end Generic

/-! ### Gadgets -/

/-- Active vertices `inl a`, frozen vertices `f = inr 0`, `g = inr 1`. -/
abbrev Idx (n : ℕ) := Fin n ⊕ Fin 2

/-- The skew unit matrix at `(f, g)`. -/
def sh01 (n : ℕ) : Matrix (Idx n) (Idx n) ℤ := sh (.inr 0) (.inr 1)

/-- A gadget equation with `n` active vertices: `G` skew with even active block, and the word `w`
over the active vertices restores `G` except for the shift `δ` of the entry `(f, g)`. -/
def IsGadget (n : ℕ) (G : Matrix (Idx n) (Idx n) ℤ) (w : List (Fin n)) (δ : ℤ) : Prop :=
  GIsSkew G ∧ (∀ a b, Even (G (.inl a) (.inl b))) ∧ gmutateSeq (w.map .inl) G = G + δ • sh01 n

/-- The conditions (G1)–(G5) of `PROVER-PROMPT-GADGET.md`. -/
def FullGadget (n : ℕ) (G : Matrix (Idx n) (Idx n) ℤ) (w : List (Fin n)) (δ : ℤ) : Prop :=
  IsGadget n G w δ ∧ (∀ x y, Even (G x y)) ∧ G (.inr 0) (.inr 1) = 0 ∧
    |δ| ∈ ({4, 8, 16} : Finset ℤ) ∧
    (∀ r : Fin 2, (Finset.univ.gcd fun a => G (.inr r) (.inl a)) ∈ ({2, 4} : Finset ℤ)) ∧
    (∀ a : Fin n, G (.inl a) ≠ 0 ∧ Finset.univ.gcd (G (.inl a)) ≤ 4) ∧ n ≤ 5

section Gadget

variable {n : ℕ}

lemma map_inl_ne (w : List (Fin n)) :
    ∀ k ∈ w.map (Sum.inl : Fin n → Idx n), k ≠ .inr 0 ∧ k ≠ .inr 1 := by
  intro k hk
  obtain ⟨a, _, rfl⟩ := List.mem_map.1 hk
  exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩

lemma gmutateSeq_add_sh01 (w : List (Fin n)) (B : Matrix (Idx n) (Idx n) ℤ) (b : ℤ) :
    gmutateSeq (w.map .inl) (B + b • sh01 n) = gmutateSeq (w.map .inl) B + b • sh01 n :=
  gmutateSeq_add_sh (map_inl_ne w) B b

lemma skew_gmutateSeq {B : Matrix (Idx n) (Idx n) ℤ} (hB : GIsSkew B) (ks : List (Idx n)) :
    GIsSkew (gmutateSeq ks B) := hB.gmutateSeq ks

lemma even_gmutate {B : Matrix (Idx n) (Idx n) ℤ} (hE : ∀ a b, Even (B (.inl a) (.inl b)))
    (k : Fin n) : ∀ a b, Even (gmutate (.inl k) B (.inl a) (.inl b)) := by
  intro a b
  rw [gmutate_apply]
  split_ifs
  · exact (hE a b).neg
  · exact (hE a b).add (even_corr (hE a k) (hE k b))

lemma even_gmutateSeq {B : Matrix (Idx n) (Idx n) ℤ} (hE : ∀ a b, Even (B (.inl a) (.inl b)))
    (w : List (Fin n)) : ∀ a b, Even (gmutateSeq (w.map .inl) B (.inl a) (.inl b)) := by
  induction w generalizing B with
  | nil => exact hE
  | cons k w ih => exact ih (even_gmutate hE k)

namespace IsGadget

variable {G : Matrix (Idx n) (Idx n) ℤ} {w : List (Fin n)} {δ : ℤ}

/-- If the word restores `G` exactly, the shift is `0`. -/
lemma delta_eq_zero_of_eq (h : IsGadget n G w δ) (h' : gmutateSeq (w.map .inl) G = G) : δ = 0 := by
  have e := congrFun (congrFun (h.2.2.symm.trans h') (.inr 0)) (.inr 1)
  rw [add_apply, smul_apply, sh01, sh_apply_self, smul_eq_mul, mul_one] at e
  linarith

lemma delta_eq_zero_of_nil (h : IsGadget n G [] δ) : δ = 0 := h.delta_eq_zero_of_eq rfl

/-- (cancel) -/
lemma cancel {u v : List (Fin n)} {k : Fin n} (h : IsGadget n G (u ++ k :: k :: v) δ) :
    IsGadget n G (u ++ v) δ := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2
  simp only [List.map_append, List.map_cons, gmutateSeq_append, gmutateSeq_cons,
    gmutate_gmutate] at this ⊢
  exact this

/-- (conjugate) -/
lemma conj {v : List (Fin n)} {k : Fin n} (h : IsGadget n G (k :: (v ++ [k])) δ) :
    IsGadget n (gmutate (.inl k) G) v δ := by
  refine ⟨h.1.gmutate _, even_gmutate h.2.1 k, ?_⟩
  have e := congrArg (gmutate (.inl k)) h.2.2
  simp only [List.map_cons, List.map_append, List.map_nil, gmutateSeq_cons,
    gmutateSeq_concat, gmutate_gmutate] at e
  rw [e, sh01, gmutate_add_sh Sum.inl_ne_inr Sum.inl_ne_inr]

/-- (rotate) -/
lemma rotate {u v : List (Fin n)} (h : IsGadget n G (u ++ v) δ) :
    IsGadget n (gmutateSeq (u.map .inl) G) (v ++ u) δ := by
  refine ⟨h.1.gmutateSeq _, even_gmutateSeq h.2.1 u, ?_⟩
  have e := h.2.2
  rw [List.map_append, gmutateSeq_append] at e
  rw [List.map_append, gmutateSeq_append, e, gmutateSeq_add_sh01]

/-- (negate) -/
lemma neg (h : IsGadget n G w δ) : IsGadget n (-G) w (-δ) := by
  refine ⟨fun i j => by simp [h.1 i j], fun a b => (h.2.1 a b).neg, ?_⟩
  rw [gmutateSeq_neg, h.2.2, neg_add, neg_smul]

end IsGadget

end Gadget

/-! ### Reduced coordinates for three active vertices -/

section Three

variable (B : Matrix (Idx 3) (Idx 3) ℤ)

/-- `e_k = P_{k+1, k+2}` (the active edge opposite to `k`). -/
def ev (k : Fin 3) : ℤ := B (.inl (k + 1)) (.inl (k + 2))

/-- The frozen row `r` on the active vertices. -/
def qv (r : Fin 2) (j : Fin 3) : ℤ := B (.inr r) (.inl j)

variable {B}

/-- The active block in terms of `ev`. -/
lemma act_succ (i : Fin 3) : B (.inl i) (.inl (i + 1)) = ev B (i + 2) := by
  fin_cases i <;> rfl

lemma act_succ2 (hB : GIsSkew B) (i : Fin 3) : B (.inl i) (.inl (i + 2)) = -ev B (i + 1) := by
  fin_cases i <;> exact hB _ _

lemma ev_gmutate (hB : GIsSkew B) (k j : Fin 3) :
    ev (gmutate (.inl k) B) j =
      if j = k then ev B k - corr (ev B (k + 1)) (ev B (k + 2)) else -ev B j := by
  have s01 := hB (.inl 0) (.inl 1); have s12 := hB (.inl 1) (.inl 2)
  have s20 := hB (.inl 2) (.inl 0)
  fin_cases k <;> fin_cases j <;>
    simp [ev, gmutate_apply, s01, s12, s20, corr_neg_neg, corr_comm] <;> ring

lemma qv_gmutate (hB : GIsSkew B) (k : Fin 3) (r : Fin 2) (j : Fin 3) :
    qv (gmutate (.inl k) B) r j =
      if j = k then -qv B r k
      else if j = k + 1 then qv B r j + corr (qv B r k) (ev B (k + 2))
      else qv B r j + corr (qv B r k) (-ev B (k + 1)) := by
  have s01 := hB (.inl 0) (.inl 1); have s12 := hB (.inl 1) (.inl 2)
  have s20 := hB (.inl 2) (.inl 0)
  fin_cases k <;> fin_cases j <;> simp [qv, ev, gmutate_apply, s01, s12, s20]

lemma fg_gmutate (hB : GIsSkew B) (k : Fin 3) :
    gmutate (.inl k) B (.inr 0) (.inr 1) =
      B (.inr 0) (.inr 1) + corr (qv B 0 k) (-qv B 1 k) := by
  rw [gmutate_apply_of_ne Sum.inr_ne_inl Sum.inr_ne_inl, hB (.inr 1) (.inl k)]
  rfl

end Three

end GadgetMin
