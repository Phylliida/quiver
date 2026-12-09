import QuiverMutation.McMullen.Main

/-!
# The equality case: only `E₁₀` attains Lehmer's number

**Theorem (`rho_gt_lehmer`).** If `B` is skew-symmetric, connected, with indefinite Cartan form, and not of type
`E₁₀` (its Cartan matrix is not that of `T(1,2,6)` after relabelling), then the Coxeter polynomial has a real root
`r > λ_L` (indeed `r ≥ 6/5`).

Proof. Run the pattern lemma with the constant `c' = 1/100` (all 16 rational patterns work for it):
either some set carries a `c'`-witness, or `T(1,2,6)` embeds (with edges at least as heavy). In the second case
let `S₀` be the image. If `S₀` is not everything, connectivity gives a vertex `x ∉ S₀` adjacent to some `v_a`, and
`T(1,2,6)` + pendant at `a` carries a `c'`-witness (10 certificates, the weakest at the end of the long arm,
`ρ − 2 ≈ 0.01076`). If `S₀` is everything and some entry of the Cartan matrix is below that of `T(1,2,6)`, a
certificate for `T(1,2,6)` with that entry lowered by one applies (45 certificates: 36 extra edges, 9 doubled
edges). Otherwise `B` is of type `E₁₀`. A `c'`-witness gives a root `≥ 6/5 > λ_L` by `root_ge_of_vec`
(`(6/5 + 1)² ≤ (2 + 1/100)² · 6/5`).

This is the strict form of McMullen's monotonicity (Publ. IHÉS 95 (2002), §1/§6: `β` strictly increases under
adding vertices/edges/weights to the minimal diagram `E₁₀ = Y_{2,3,7}`), combined with Thm 5.1.
-/

namespace QuiverMutation

namespace McMullen

open Matrix LPattern UGFinite UGStrategy

variable {n : ℕ}

/-- `B` is of type `E₁₀`: after relabelling, its Cartan matrix is that of `T(1,2,6)` (simple edges). -/
def IsE10 (B : Mat n) : Prop := ∃ e : Fin 10 ≃ Fin n, ∀ a b, cartan B (e a) (e b) = B_T126 a b

section Generic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Pattern lemma, disjunctive form**: a `c`-witness, or an embedded `T(1,2,6)`. -/
theorem pattern_lemma_or {A : Matrix ι ι ℤ} (hA : GCM A) {c : ℝ} (hc : c ≤ 1 / 100) (P : Finset ι)
    (hP : ¬ PSDon A P) :
    (∃ S ⊆ P, ∃ y, LWit A S y c) ∨
      ∃ v : Fin 10 → ι, Function.Injective v ∧ ∀ p ∈ E_T126, A (v p.1) (v p.2.1) ≤ p.2.2 := by
  by_cases hE : ∃ v : Fin 10 → ι, Function.Injective v ∧ ∀ p ∈ E_T126, A (v p.1) (v p.2.1) ≤ p.2.2
  · exact Or.inr hE
  · refine Or.inl (pattern_lemma_of hA hc ?_ P hP)
    intro K v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hnd h0 e0_1 e0_2 e0_4 e2_3 e4_5 e5_6 e6_7 e7_8 e8_9
    exfalso
    apply hE
    refine ⟨![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9], List.nodup_ofFn.mp hnd, ?_⟩
    simp only [E_T126, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨N_le hA e0_1, N_le hA e0_2, N_le hA e0_4, N_le hA e2_3, N_le hA e4_5, N_le hA e5_6, N_le hA e6_7,
      N_le hA e7_8, N_le hA e8_9⟩

omit [Fintype ι] in
/-- **Transfer by domination**: a rational certificate `B, w` (`100 · Σ_a w_a B_ab ≤ -w_b`) whose off-diagonal
entries dominate those of `A` along an injection gives a `1/100`-witness. -/
theorem wit_of_dom {A : Matrix ι ι ℤ} (hA : GCM A) {k : ℕ} (hk : 0 < k) {B : Matrix (Fin k) (Fin k) ℤ}
    {w : Fin k → ℤ} (hdiag : ∀ a, B a a = 2) (hwpos : ∀ a, 1 ≤ w a)
    (hcol : ∀ b, 100 * ∑ a, w a * B a b ≤ -(w b)) (f : Fin k → ι) (hf : Function.Injective f)
    (hdom : ∀ a b, a ≠ b → A (f a) (f b) ≤ B a b) : ∃ S : Finset ι, ∃ y, LWit A S y (1 / 100) := by
  set S : Finset ι := Finset.univ.image f
  set v : ι → ℝ := Function.extend f (fun a => (w a : ℝ)) 0
  have hv : ∀ a, v (f a) = w a := fun a => hf.extend_apply (fun a => (w a : ℝ)) (0 : ι → ℝ) a
  have hw0 : ∀ a, (0 : ℝ) ≤ w a := fun a => by have := hwpos a; exact_mod_cast (by omega : (0 : ℤ) ≤ w a)
  refine ⟨S, v, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hv]; exact hw0 a
  · refine ⟨f ⟨0, hk⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    rw [hv]; have := hwpos ⟨0, hk⟩; exact_mod_cast (by omega : (0 : ℤ) < w ⟨0, hk⟩)
  · intro j hj
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.sum_image (fun x _ y _ hxy => hf hxy), hv]
    have hle : ∑ a, (w a : ℝ) * (A (f a) (f b) : ℝ) ≤ ∑ a, (w a : ℝ) * (B a b : ℝ) := by
      refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw0 a)
      by_cases hab : a = b
      · subst hab; rw [hA.diag, hdiag]
      · exact_mod_cast hdom a b hab
    have h1 : (100 : ℝ) * ∑ a, (w a : ℝ) * (B a b : ℝ) ≤ -(w b : ℝ) := by exact_mod_cast hcol b
    simp only [hv]
    linarith

end Generic

/-! ### Certificates -/

/-- `T(1,2,6)` plus a pendant vertex `10` attached to `a`. -/
def pendB (a : Fin 10) : Matrix (Fin 11) (Fin 11) ℤ := fun i j =>
  if h : i.val < 10 ∧ j.val < 10 then B_T126 ⟨i.val, h.1⟩ ⟨j.val, h.2⟩
  else if i = j then 2 else if i.val = a.val ∨ j.val = a.val then -1 else 0

/-- `T(1,2,6)` with the entries `(a,b)`, `(b,a)` lowered by one. -/
def pairB (a b : Fin 10) : Matrix (Fin 10) (Fin 10) ℤ := fun i j =>
  B_T126 i j - if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

/-- Witnesses for `T(1,2,6)` plus a pendant at vertex `a` (vertex `10`). -/
def pendW : Fin 10 → Fin 11 → ℤ := ![![83, 38, 49, 22, 55, 36, 23, 15, 9, 4, 38],
  ![124, 79, 79, 39, 96, 73, 55, 39, 25, 12, 39],
  ![93, 44, 82, 39, 68, 49, 35, 24, 15, 7, 39],
  ![191, 94, 139, 91, 155, 123, 94, 69, 45, 22, 45],
  ![54, 25, 32, 15, 56, 39, 27, 18, 11, 5, 26],
  ![45, 22, 28, 13, 45, 50, 35, 24, 15, 7, 24],
  ![43, 21, 27, 13, 41, 43, 48, 33, 21, 10, 23],
  ![39, 19, 25, 12, 36, 35, 36, 39, 25, 12, 19],
  ![69, 34, 45, 22, 61, 54, 50, 47, 45, 22, 22],
  ![1635, 813, 1080, 537, 1394, 1168, 955, 752, 557, 368, 183]]

/-- Witnesses for `T(1,2,6)` with the entry `{a,b}` (`a < b`) lowered by one (dummy for `a ≥ b`). -/
def pairW : Fin 10 → Fin 10 → Fin 10 → ℤ := ![![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![193, 152, 90, 35, 94, 46, 22, 11, 5, 2], ![130, 50, 116, 44, 60, 28, 13, 6, 3, 1], ![114, 48, 82, 82, 62, 33, 18, 9, 5, 2], ![70, 26, 31, 12, 64, 29, 13, 6, 3, 1], ![49, 20, 23, 9, 37, 43, 21, 11, 5, 2], ![22, 9, 11, 5, 15, 14, 19, 10, 5, 2], ![11, 5, 6, 2, 7, 6, 6, 9, 5, 2], ![9, 4, 5, 2, 5, 4, 4, 5, 7, 3], ![12, 5, 7, 3, 8, 5, 4, 4, 5, 8]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![95, 79, 90, 39, 53, 30, 16, 9, 5, 2], ![96, 74, 74, 68, 61, 39, 25, 15, 9, 4], ![57, 48, 29, 12, 58, 32, 17, 9, 5, 2], ![25, 22, 14, 6, 22, 26, 15, 9, 5, 2], ![20, 18, 11, 5, 16, 16, 21, 12, 7, 3], ![12, 11, 7, 3, 9, 8, 9, 12, 7, 3], ![15, 13, 9, 4, 11, 9, 9, 10, 14, 6], ![28, 21, 17, 8, 21, 17, 14, 13, 14, 17]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![110, 46, 156, 131, 60, 32, 18, 9, 5, 2], ![70, 29, 70, 29, 73, 38, 19, 10, 5, 2], ![29, 12, 31, 13, 25, 31, 17, 9, 5, 2], ![14, 6, 16, 7, 11, 12, 16, 9, 5, 2], ![12, 5, 13, 6, 8, 8, 9, 13, 7, 3], ![7, 3, 7, 3, 5, 4, 4, 5, 7, 3], ![11, 5, 11, 5, 8, 6, 5, 5, 6, 8]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![61, 27, 49, 50, 65, 38, 22, 13, 7, 3], ![29, 13, 25, 26, 28, 33, 20, 12, 7, 3], ![16, 7, 14, 15, 14, 15, 19, 12, 7, 3], ![13, 6, 12, 12, 11, 10, 12, 15, 9, 4], ![9, 4, 8, 8, 7, 6, 6, 7, 9, 4], ![21, 10, 17, 14, 17, 14, 12, 11, 11, 12]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![28, 11, 13, 5, 48, 47, 23, 11, 5, 2], ![20, 8, 10, 4, 29, 24, 28, 15, 7, 3], ![14, 6, 7, 3, 19, 14, 13, 18, 9, 4], ![9, 4, 5, 2, 11, 8, 6, 7, 10, 4], ![16, 7, 9, 4, 19, 13, 10, 9, 10, 13]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![11, 4, 5, 2, 17, 33, 33, 16, 8, 3], ![9, 4, 5, 2, 14, 23, 19, 23, 12, 5], ![9, 4, 5, 2, 12, 18, 13, 13, 17, 7], ![12, 5, 7, 3, 14, 18, 13, 11, 11, 13]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 4, 5, 2, 17, 32, 62, 61, 29, 12], ![9, 4, 5, 2, 13, 21, 36, 30, 35, 15], ![12, 5, 7, 3, 14, 19, 28, 21, 19, 21]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![10, 4, 5, 2, 16, 29, 55, 107, 105, 42], ![12, 5, 7, 3, 15, 21, 33, 52, 42, 42]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![9, 4, 5, 2, 12, 18, 31, 52, 90, 78]],
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]]


theorem pend_ok : ∀ a : Fin 10, (∀ i, pendB a i i = 2) ∧ (∀ i, 1 ≤ pendW a i) ∧
    ∀ b, 100 * ∑ i, pendW a i * pendB a i b ≤ -(pendW a b) := by decide +kernel

theorem pair_ok : ∀ a b : Fin 10, a < b → (∀ i, pairB a b i i = 2) ∧ (∀ i, 1 ≤ pairW a b i) ∧
    ∀ j, 100 * ∑ i, pairW a b i * pairB a b i j ≤ -(pairW a b j) := by decide +kernel

theorem T126_edge : ∀ a b : Fin 10, a ≠ b →
    B_T126 a b = 0 ∨ (a, b, B_T126 a b) ∈ E_T126 ∨ (b, a, B_T126 a b) ∈ E_T126 := by decide

theorem T126_diag : ∀ a : Fin 10, B_T126 a a = 2 := by decide

theorem T126_symm : ∀ a b : Fin 10, B_T126 a b = B_T126 b a := by decide

end McMullen

end QuiverMutation
