import QuiverMutation.Restoring.Embed
import QuiverMutation.Restoring.SL2

/-!
# Corank two: the determinant-one part is cyclic of index ≤ 2 (RESTO, T5(a))

Prover: improved-gadget-3.txt lines 3823–3891 (Theorem 2, "virtually cyclic"); `PROVER-PROMPT-DECIDE.md` F10.
This file proves the virtually-cyclic part with an integer argument (no reals): for a strict source `(P, v)` with
`finrank ℤ (ker P) = 2`,

* `kmat_classify`: every element is trivial, or has det `1` and trace `≥ 3`, or has det `−1` and order `≤ 2`
  (Cayley–Hamilton recurrences on the positive coordinates of `R_gᵏ v`);
* `gplus_comm`: the det-one subgroup is abelian (minimum argument on `p ↦ tr(Aᵖ Y)` and `key_identity`);
* `gplus_cyclic`: it is cyclic (an element of minimal trace generates; Fricke's identity);
* **`corank_two_structure`**: `∃ H, IsCyclic H ∧ H.index ≤ 2 ∧ ∀ g ∉ H, g * g = 1`.

The wiki's "corank 2: trivial or ℤ" additionally needs that there is no element of order 2 (open here; see
`docs/formalization-survey/resto/PLAN.md` §5).
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ} {P : Mat n} {v : Vec n}

/-- A basis of the rank-two kernel lattice. -/
noncomputable def kb (hc : Module.finrank ℤ (kerLat P) = 2) : Module.Basis (Fin 2) ℤ (kerLat P) :=
  Module.finBasisOfFinrankEq ℤ (kerLat P) hc

/-- The matrix of the kernel representation. -/
noncomputable def kmat (hP : IsStrictSource P v) (hc : Module.finrank ℤ (kerLat P) = 2)
    (g : restoringGroup P) : M2 :=
  LinearMap.toMatrix (kb hc) (kb hc) (kernelRep hP.skew hP.even g).toLinearMap

section

variable (hP : IsStrictSource P v) (hc : Module.finrank ℤ (kerLat P) = 2)

lemma kmat_mul (g h : restoringGroup P) : kmat hP hc (g * h) = kmat hP hc g * kmat hP hc h := by
  unfold kmat
  rw [map_mul, ← LinearMap.toMatrix_comp]
  rfl

lemma kmat_one : kmat hP hc 1 = 1 := by
  unfold kmat
  rw [map_one]
  exact LinearMap.toMatrix_id _

lemma kmat_injective : Function.Injective (kmat hP hc) := by
  intro g h e
  apply kernelRep_injective hP
  apply LinearEquiv.toLinearMap_injective
  exact (LinearMap.toMatrix (kb hc) (kb hc)).injective e

lemma kmat_mul_inv (g : restoringGroup P) : kmat hP hc g * kmat hP hc g⁻¹ = 1 := by
  rw [← kmat_mul, mul_inv_cancel, kmat_one]

lemma det_kmat (g : restoringGroup P) : (kmat hP hc g).det = 1 ∨ (kmat hP hc g).det = -1 := by
  have h := congrArg Matrix.det (kmat_mul_inv hP hc g)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma kmat_inv {g : restoringGroup P} (hd : (kmat hP hc g).det = 1) :
    kmat hP hc g⁻¹ = (kmat hP hc g).adjugate :=
  eq_adjugate_of_mul_eq_one (kmat_mul_inv hP hc g) hd

lemma kmat_zpow_succ (g : restoringGroup P) (k : ℤ) :
    kmat hP hc (g ^ (k + 1)) = kmat hP hc g * kmat hP hc (g ^ k) := by
  rw [show g ^ (k + 1) = g * g ^ k by group, kmat_mul]

/-- `kmat g + det · kmat g⁻¹ = tr · 1`. -/
lemma kmat_add_inv (g : restoringGroup P) :
    kmat hP hc g + (kmat hP hc g).det • kmat hP hc g⁻¹ = (kmat hP hc g).trace • (1 : M2) := by
  have ch := cayley_hamilton2 (kmat hP hc g)
  have h1 := kmat_mul_inv hP hc g
  have := congrArg (· * kmat hP hc g⁻¹) ch
  simp only [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at this
  rw [eq_sub_iff_add_eq] at this
  exact this

/-- The kernel transport of `g` is the transport along a word; it is coordinatewise `≥ v`. -/
lemma kernelRep_ge (g : restoringGroup P) (i : Fin n) :
    v i ≤ (kernelRep hP.skew hP.even g ⟨v, strict_mem_kerLat hP⟩ : Vec n) i := by
  show v i ≤ tr P (word g) v i
  have h := run_ge_of_strict (act := allAct) (S := ⟨P, v⟩) hP.good (fun i _ => hP.pos i) hP.nonneg
    (fun k _ => hP.sInc k) (word g) (allAct_mem _) i
  rw [run_eq] at h
  exact h

/-- Coordinates of transported vectors. -/
noncomputable def coordSeq (g : restoringGroup P) (i : Fin n) (k : ℤ) : ℤ :=
  (kernelRep hP.skew hP.even (g ^ k) ⟨v, strict_mem_kerLat hP⟩ : Vec n) i

lemma coordSeq_pos (g : restoringGroup P) (i : Fin n) (k : ℤ) : 0 < coordSeq hP g i k :=
  lt_of_lt_of_le (hP.pos i) (kernelRep_ge hP _ i)

/-- Matrices to linear maps: a linear relation between `kmat`s holds for the kernel representation. -/
lemma rep_relation {a b c : restoringGroup P} {d t : ℤ}
    (h : kmat hP hc a + d • kmat hP hc b = t • kmat hP hc c) (x : kerLat P) :
    (kernelRep hP.skew hP.even a x : Vec n) + d • (kernelRep hP.skew hP.even b x : Vec n) =
      t • (kernelRep hP.skew hP.even c x : Vec n) := by
  have h' : (kernelRep hP.skew hP.even a).toLinearMap + d • (kernelRep hP.skew hP.even b).toLinearMap =
      t • (kernelRep hP.skew hP.even c).toLinearMap := by
    apply (LinearMap.toMatrix (kb hc) (kb hc)).injective
    simp only [map_add, map_smul]
    exact h
  have := congrArg (fun f : kerLat P →ₗ[ℤ] kerLat P => ((f x : kerLat P) : Vec n)) h'
  simpa using this

lemma coordSeq_rec (g : restoringGroup P) (i : Fin n) (k : ℤ) :
    coordSeq hP g i (k + 1) + (kmat hP hc g).det * coordSeq hP g i (k - 1) =
      (kmat hP hc g).trace * coordSeq hP g i k := by
  have hm : kmat hP hc (g ^ (k + 1)) + (kmat hP hc g).det • kmat hP hc (g ^ (k - 1)) =
      (kmat hP hc g).trace • kmat hP hc (g ^ k) := by
    have e1 : g ^ (k + 1) = g * g ^ k := by group
    have e2 : g ^ (k - 1) = g⁻¹ * g ^ k := by group
    rw [e1, e2, kmat_mul, kmat_mul, ← Matrix.smul_mul, ← Matrix.add_mul, kmat_add_inv, Matrix.smul_mul,
      Matrix.one_mul]
  have := congrFun (rep_relation hP hc hm ⟨v, strict_mem_kerLat hP⟩) i
  simpa [coordSeq] using this

include hc in
lemma exists_index : Nonempty (Fin n) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : Subsingleton (kerLat P) := by
    constructor; intro a b; apply Subtype.ext; funext i; exact h.elim i
  have := Module.finrank_zero_of_subsingleton (R := ℤ) (M := kerLat P)
  omega

/-- **Classification of elements in corank two.** -/
theorem kmat_classify (g : restoringGroup P) :
    g = 1 ∨ ((kmat hP hc g).det = 1 ∧ 3 ≤ (kmat hP hc g).trace) ∨
      ((kmat hP hc g).det = -1 ∧ g * g = 1) := by
  obtain ⟨i⟩ := exists_index hc
  have hcl := seq_classify (coordSeq hP g i) _ _ (det_kmat hP hc g) (coordSeq_pos hP g i)
    (coordSeq_rec hP hc g i)
  rcases hcl with ⟨hd, ht⟩ | ⟨hd, ht⟩
  · rcases (show (kmat hP hc g).trace = 2 ∨ 3 ≤ (kmat hP hc g).trace by omega) with h2 | h3
    · left
      apply orbit_injective hP
      refine funext fun j => ?_
      have hrec : ∀ p, coordSeq hP g j (p + 1) + coordSeq hP g j (p - 1) = 2 * coordSeq hP g j p := by
        intro p; have := coordSeq_rec hP hc g j p; rw [hd, h2, one_mul] at this; exact this
      have := seq_const _ (coordSeq_pos hP g j) hrec
      simp only [coordSeq, zpow_one, zpow_zero] at this
      exact this
    · exact Or.inr (Or.inl ⟨hd, h3⟩)
  · right; right
    refine ⟨hd, kmat_injective hP hc ?_⟩
    rw [kmat_mul, kmat_one, cayley_hamilton2, ht, hd]
    simp

/-! ### The determinant-one subgroup -/

/-- The determinant-one part of the restoring group. -/
def gplus : Subgroup (restoringGroup P) where
  carrier := {g | (kmat hP hc g).det = 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, kmat_mul, Matrix.det_mul] at *
    rw [ha, hb, one_mul]
  one_mem' := by simp [kmat_one]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    have h := congrArg Matrix.det (kmat_mul_inv hP hc a)
    rw [Matrix.det_mul, Matrix.det_one, ha, one_mul] at h
    exact h

lemma mem_gplus {g : restoringGroup P} : g ∈ gplus hP hc ↔ (kmat hP hc g).det = 1 := Iff.rfl

/-- The determinant as a homomorphism to `ℤˣ`. -/
noncomputable def detHom : restoringGroup P →* ℤˣ where
  toFun g := ⟨(kmat hP hc g).det, (kmat hP hc g⁻¹).det,
    by rw [← Matrix.det_mul, kmat_mul_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, ← kmat_mul, inv_mul_cancel, kmat_one, Matrix.det_one]⟩
  map_one' := by ext; simp [kmat_one]
  map_mul' a b := by ext; simp [kmat_mul, Matrix.det_mul]

lemma gplus_eq_ker : gplus hP hc = (detHom hP hc).ker := by
  ext g
  rw [mem_gplus, MonoidHom.mem_ker, Units.ext_iff]
  rfl

lemma gplus_index : (gplus hP hc).index ≤ 2 := by
  rw [gplus_eq_ker, Subgroup.index_ker]
  calc Nat.card (detHom hP hc).range ≤ Nat.card ℤˣ := Subgroup.card_le_card_group _
    _ = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_units_int]

lemma sq_of_not_mem_gplus {g : restoringGroup P} (hg : g ∉ gplus hP hc) : g * g = 1 := by
  rcases kmat_classify hP hc g with rfl | ⟨hd, _⟩ | ⟨_, h2⟩
  · simp
  · exact absurd hd hg
  · exact h2

lemma gplus_trace {g : restoringGroup P} (hg : g ∈ gplus hP hc) (h1 : g ≠ 1) : 3 ≤ (kmat hP hc g).trace := by
  rcases kmat_classify hP hc g with rfl | ⟨_, ht⟩ | ⟨hd, _⟩
  · exact absurd rfl h1
  · exact ht
  · rw [mem_gplus, hd] at hg; omega

lemma gplus_trace_ge {g : restoringGroup P} (hg : g ∈ gplus hP hc) : 2 ≤ (kmat hP hc g).trace := by
  by_cases h1 : g = 1
  · subst h1; simp [kmat_one, Matrix.trace_one]
  · have := gplus_trace hP hc hg h1; omega

lemma gplus_eq_one_of_trace {g : restoringGroup P} (hg : g ∈ gplus hP hc)
    (ht : (kmat hP hc g).trace ≤ 2) : g = 1 := by
  by_contra h1
  have := gplus_trace hP hc hg h1; omega

/-- Traces along `p ↦ A^p Y` satisfy the recurrence. -/
lemma trace_rec {A : restoringGroup P} (hA : A ∈ gplus hP hc) (Y : restoringGroup P) (p : ℤ) :
    (kmat hP hc (A ^ (p + 1) * Y)).trace + (kmat hP hc (A ^ (p - 1) * Y)).trace =
      (kmat hP hc A).trace * (kmat hP hc (A ^ p * Y)).trace := by
  have h := kmat_add_inv hP hc A
  rw [(mem_gplus hP hc).1 hA, one_smul] at h
  have e1 : A ^ (p + 1) * Y = A * (A ^ p * Y) := by group
  have e2 : A ^ (p - 1) * Y = A⁻¹ * (A ^ p * Y) := by group
  rw [e1, e2, kmat_mul hP hc A (A ^ p * Y), kmat_mul hP hc A⁻¹ (A ^ p * Y), ← Matrix.trace_add, ← Matrix.add_mul, h, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul]

/-- Traces along `m ↦ h A^m` satisfy the recurrence. -/
lemma trace_rec' {A : restoringGroup P} (hA : A ∈ gplus hP hc) (h : restoringGroup P) (m : ℤ) :
    (kmat hP hc (h * A ^ (m + 1))).trace + (kmat hP hc (h * A ^ (m - 1))).trace =
      (kmat hP hc A).trace * (kmat hP hc (h * A ^ m)).trace := by
  have := trace_rec hP hc hA (A ^ m * h) 0
  have e : ∀ q : ℤ, (kmat hP hc (h * A ^ q)).trace = (kmat hP hc (A ^ q * h)).trace := by
    intro q; rw [kmat_mul, kmat_mul, Matrix.trace_mul_comm]
  rw [e, e, e]
  have e1 : A ^ (m + 1) * h = A ^ ((0 : ℤ) + 1) * (A ^ m * h) := by group
  have e2 : A ^ (m - 1) * h = A ^ ((0 : ℤ) - 1) * (A ^ m * h) := by group
  have e3 : A ^ m * h = A ^ (0 : ℤ) * (A ^ m * h) := by group
  rw [e1, e2]
  conv_rhs => rw [e3]
  exact this

lemma zpow_mem_span {A : restoringGroup P} (hA : A ∈ gplus hP hc) (m : ℤ) :
    ∃ u w : ℤ, kmat hP hc (A ^ m) = u • kmat hP hc A + w • (1 : M2) := by
  have hd : (kmat hP hc A).det = 1 := hA
  induction m using Int.induction_on with
  | zero => exact ⟨0, 1, by simp [kmat_one]⟩
  | succ q ih =>
    obtain ⟨u, w, h⟩ := ih
    refine ⟨u * (kmat hP hc A).trace + w, -u, ?_⟩
    rw [zpow_add_one, kmat_mul, h, span_mul_self _ hd]
  | pred q ih =>
    obtain ⟨u, w, h⟩ := ih
    refine ⟨-w, u + w * (kmat hP hc A).trace, ?_⟩
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one, kmat_mul, h, kmat_inv hP hc hd, span_mul_adj _ hd]

/-- **The determinant-one part is abelian.** -/
theorem gplus_comm {A h : restoringGroup P} (hA : A ∈ gplus hP hc) (hh : h ∈ gplus hP hc) : A * h = h * A := by
  by_cases hA1 : A = 1
  · subst hA1; simp
  have ht := gplus_trace hP hc hA hA1
  set t := (kmat hP hc A).trace with htdef
  have hdA : (kmat hP hc A).det = 1 := hA
  have hdh : (kmat hP hc h).det = 1 := hh
  -- the commutator
  set C := A * h * A⁻¹ * h⁻¹ with hC
  have hCmem : C ∈ gplus hP hc := by
    simp only [hC]
    exact mul_mem (mul_mem (mul_mem hA hh) (inv_mem hA)) (inv_mem hh)
  have hCk : kmat hP hc C = kmat hP hc A * kmat hP hc h * (kmat hP hc A).adjugate * (kmat hP hc h).adjugate := by
    simp only [hC, kmat_mul, kmat_inv hP hc hdA, kmat_inv hP hc hdh]
  by_cases hC1 : C = 1
  · simp only [hC] at hC1
    have := congrArg (· * h * A) hC1
    simp only [one_mul] at this
    rw [← this]; group
  exfalso
  have hκ : 1 ≤ (kmat hP hc C).trace - 2 := by have := gplus_trace hP hc hCmem hC1; omega
  -- for every m, κ σ_m² ≤ t² − 4
  have hbound : ∀ m : ℤ, (kmat hP hc (h * A ^ m)).trace ≤ t := by
    intro m
    obtain ⟨u, w, huw⟩ := zpow_mem_span hP hc hA m
    have hdet : u ^ 2 + t * u * w + w ^ 2 = 1 := by
      have : (kmat hP hc (A ^ m)).det = 1 := zpow_mem hA m
      rw [huw, det_smul_add _ hdA] at this
      exact this
    set Y := h * A ^ m * h with hY
    have hYmem : Y ∈ gplus hP hc := mul_mem (mul_mem hh (zpow_mem hA m)) hh
    -- the invariant of p ↦ tr(A^p Y) is ≤ 0
    have hinv := seq_inv_nonpos (fun p => (kmat hP hc (A ^ p * Y)).trace) t
      (fun p => lt_of_lt_of_le two_pos (gplus_trace_ge hP hc (mul_mem (zpow_mem hA p) hYmem)))
      (fun p => trace_rec hP hc hA Y p)
    simp only [zpow_zero, one_mul, zpow_one] at hinv
    have hkey := key_identity (kmat hP hc A) (kmat hP hc h) u w hdA hdh hdet
    have hYk : kmat hP hc Y = kmat hP hc h * (u • kmat hP hc A + w • (1 : M2)) * kmat hP hc h := by
      simp only [hY, kmat_mul, huw]
    have hAYk : kmat hP hc (A * Y) = kmat hP hc A * (kmat hP hc h * (u • kmat hP hc A + w • (1 : M2)) *
        kmat hP hc h) := by rw [kmat_mul, hYk]
    have hσ : kmat hP hc (h * A ^ m) = kmat hP hc h * (u • kmat hP hc A + w • (1 : M2)) := by
      rw [kmat_mul, huw]
    rw [hYk, hAYk] at hinv
    rw [hkey, ← hCk, ← hσ] at hinv
    have hσpos := gplus_trace_ge hP hc (mul_mem hh (zpow_mem hA m))
    set σ := (kmat hP hc (h * A ^ m)).trace
    nlinarith
  exact seq_not_bdd (fun m => (kmat hP hc (h * A ^ m)).trace) t ht
    (fun m => lt_of_lt_of_le two_pos (gplus_trace_ge hP hc (mul_mem hh (zpow_mem hA m))))
    (fun m => trace_rec' hP hc hA h m) t hbound

/-- **The determinant-one part is cyclic.** -/
theorem gplus_cyclic : IsCyclic (gplus hP hc) := by
  by_cases htriv : ∀ g ∈ gplus hP hc, g = 1
  · refine ⟨⟨1, one_mem _⟩, fun x => ⟨0, ?_⟩⟩
    apply Subtype.ext
    simp [htriv x.1 x.2]
  push Not at htriv
  -- an element of minimal trace
  obtain ⟨t₀, ⟨A, ⟨hA, hA1⟩, hAt⟩, hmin⟩ := Int.exists_least_of_bdd
    (P := fun z => ∃ g, (g ∈ gplus hP hc ∧ g ≠ 1) ∧ (kmat hP hc g).trace = z)
    ⟨3, fun z ⟨g, ⟨hg, hg1⟩, hz⟩ => hz ▸ gplus_trace hP hc hg hg1⟩
    (let ⟨g, hg, hg1⟩ := htriv; ⟨_, g, ⟨hg, hg1⟩, rfl⟩)
  have ht₀ : 3 ≤ t₀ := hAt ▸ gplus_trace hP hc hA hA1
  have hdA : (kmat hP hc A).det = 1 := hA
  refine ⟨⟨A, hA⟩, fun x => ?_⟩
  obtain ⟨h, hh⟩ := x
  -- minimize σ_m = tr(h A^m)
  obtain ⟨m₀, hm₀⟩ := seq_exists_min (fun m => (kmat hP hc (h * A ^ m)).trace)
    (fun m => lt_of_lt_of_le two_pos (gplus_trace_ge hP hc (mul_mem hh (zpow_mem hA m))))
  set g := h * A ^ m₀ with hg
  have hgmem : g ∈ gplus hP hc := mul_mem hh (zpow_mem hA m₀)
  have hg1 : g = 1 := by
    by_contra hg1
    have hσ : t₀ ≤ (kmat hP hc g).trace := hmin _ ⟨g, ⟨hgmem, hg1⟩, rfl⟩
    have hz : (kmat hP hc g).trace ≤ (kmat hP hc (g * A)).trace := by
      have := hm₀ (m₀ + 1); rwa [zpow_add_one, ← mul_assoc] at this
    have hz' : (kmat hP hc g).trace ≤ (kmat hP hc (g * A⁻¹)).trace := by
      have := hm₀ (m₀ - 1); rwa [zpow_sub_one, ← mul_assoc] at this
    have hdg : (kmat hP hc g).det = 1 := hgmem
    have hfr := fricke (kmat hP hc g) (kmat hP hc A) hdg hdA
    have hcomm : g * A * g⁻¹ * A⁻¹ = 1 := by
      rw [gplus_comm hP hc hgmem hA]; group
    have hcomm' : kmat hP hc g * kmat hP hc A * (kmat hP hc g).adjugate * (kmat hP hc A).adjugate = 1 := by
      rw [← kmat_inv hP hc hdg, ← kmat_inv hP hc hdA, ← kmat_mul, ← kmat_mul, ← kmat_mul, hcomm, kmat_one]
    rw [hcomm', Matrix.trace_one, ← kmat_inv hP hc hdA, ← kmat_mul, ← kmat_mul] at hfr
    have hsum : (kmat hP hc (g * A)).trace + (kmat hP hc (g * A⁻¹)).trace =
        (kmat hP hc g).trace * (kmat hP hc A).trace := by
      have h := kmat_add_inv hP hc A
      rw [hdA, one_smul] at h
      rw [kmat_mul hP hc g A, kmat_mul hP hc g A⁻¹, ← Matrix.trace_add, ← Matrix.mul_add, h, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [hAt] at hfr hsum
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hfr
    set σ := (kmat hP hc g).trace
    set z := (kmat hP hc (g * A)).trace
    set z' := (kmat hP hc (g * A⁻¹)).trace
    have h1 : 0 ≤ (z - σ) * (z' - σ) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨-m₀, Subtype.ext ?_⟩
  simp only [SubgroupClass.coe_zpow]
  have : h = A ^ (-m₀) := by
    have := congrArg (· * A ^ (-m₀)) hg1
    simp only [hg, one_mul, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this
    exact this
  exact this.symm

end

/-- **Corank two ⇒ virtually cyclic** (prover Theorem 2, improved-gadget-3.txt line 3823; `PROVER-PROMPT-DECIDE.md`
F10, refined). For a strict source `(P, v)` of corank `2` (`finrank ℤ (ker P) = 2`), the restoring group has a cyclic
subgroup of index at most `2` (the elements acting with determinant `1` on `ker P`), and every element outside it has
order at most `2`. -/
theorem corank_two_structure (hP : IsStrictSource P v) (hc : Module.finrank ℤ (kerLat P) = 2) :
    ∃ H : Subgroup (restoringGroup P), IsCyclic H ∧ H.index ≤ 2 ∧ ∀ g, g ∉ H → g * g = 1 :=
  ⟨gplus hP hc, gplus_cyclic hP hc, gplus_index hP hc, fun _ hg => sq_of_not_mem_gplus hP hc hg⟩

end Restoring
