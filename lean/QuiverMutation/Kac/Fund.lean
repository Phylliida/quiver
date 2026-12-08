import QuiverMutation.Kac.BrickCount
import QuiverMutation.Kac.Tower
import QuiverMutation.Kac.Assembly

/-!
# The fundamental set (KAC-PROOF.md, Theorem 5.8) and Kac's theorem over `\bar F_p`

* `exists_D`: a brick `V` of dimension `β ∈ K` has a class `D ∉ im δ` (`dim Ext¹(V, V) = 1 − q(β) ≥ 1`).
* `phi_fund`: for `α ∈ K` and every `N` there are `N` pairwise non-isomorphic indecomposable
  representations of dimension `α` over `\bar F_p` (towers over bricks counted over `F_{p^r}`).
* `kac_omega`: Kac's theorem over `\bar F_p`.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix Kac

noncomputable section

variable {n : ℕ} {B0 : Mat n}

/-! ### A non-trivial self-extension of a brick -/

section ExtD

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {β : Fin n → ℕ}

/-- Ringel's map as a linear map. -/
def deltaLin (V : MR F B0 β) : VM F β β →ₗ[F] MR F B0 β where
  toFun h := deltaM V h
  map_add' h h' := by funext p; simp [deltaM, Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c h := by funext p; simp [deltaM, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

lemma finrank_VM : finrank F (VM F β β) = ∑ i, β i ^ 2 := by
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_matrix]; simp [sq]

lemma finrank_MR : finrank F (MR F B0 β) = repDim B0 β := by
  rw [Module.finrank_pi_fintype, repDim]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Module.finrank_matrix]; simp

/-- **A non-trivial extension class**: `D ∉ im δ`. -/
theorem exists_D (hl : LoopFree B0) (hβ : IsFund (gcm B0) (toZ β)) {V : MR F B0 β} (hb : IsBrick V) :
    ∃ D : MR F B0 β, ∀ h : VM F β β, deltaM V h ≠ D := by
  by_contra hcon
  push Not at hcon
  have htop : LinearMap.range (deltaLin V) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro D; obtain ⟨h, hh⟩ := hcon D; exact ⟨h, hh⟩
  have hker : 1 ≤ finrank F (LinearMap.ker (deltaLin V)) := by
    have hβ0 : β ≠ 0 := fun h => hβ.2.1 (by rw [h]; rfl)
    obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
      by_contra hc; push Not at hc; exact hβ0 (funext hc)
    have h1 : (fun i => (1 : Matrix (Fin (β i)) (Fin (β i)) F)) ∈ LinearMap.ker (deltaLin V) := by
      rw [LinearMap.mem_ker]
      show deltaM V (fun i => (1 : Matrix (Fin (β i)) (Fin (β i)) F)) = 0
      rw [← isHomM_iff_deltaM]; exact isHomM_one
    apply Module.finrank_pos_iff_exists_ne_zero.2
    refine ⟨⟨_, h1⟩, fun h => ?_⟩
    have := congrFun (congrFun (congrFun (congrArg Subtype.val h) i0) ⟨0, Nat.pos_of_ne_zero hi0⟩)
      ⟨0, Nat.pos_of_ne_zero hi0⟩
    simp at this
  have hrn := LinearMap.finrank_range_add_finrank_ker (deltaLin V)
  rw [htop, finrank_top, finrank_MR, finrank_VM] at hrn
  have := sum_sq_le_repDim hl hβ
  omega

/-- A brick is indecomposable. -/
lemma IsBrick.isIndec {V : MR F B0 β} (hb : IsBrick V) (hβ0 : β ≠ 0) : IsIndec (ofM V) := by
  rw [isIndec_ofM_iff]
  refine ⟨hβ0, fun e he hee => ?_⟩
  obtain ⟨c, rfl⟩ := hb e he
  obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
    by_contra hc; push Not at hc; exact hβ0 (funext hc)
  have hc : c * c = c := by
    have := congrFun (congrFun (hee i0) ⟨0, Nat.pos_of_ne_zero hi0⟩) ⟨0, Nat.pos_of_ne_zero hi0⟩
    simpa [Matrix.smul_mul, smul_smul] using this
  have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · left; funext i; simp [h]
  · right; funext i; rw [sub_eq_zero.1 h, one_smul]

end ExtD

/-! ### Descent of homomorphisms to finite subfields -/

section Descend

variable (p : ℕ) [hp : Fact p.Prime]

/-- Matrices over `Ω` with entries in a subfield `L`, as matrices over `L`. -/
def liftVM (L : Subfield (Ω p)) {α β : Fin n → ℕ} (X : VM (Ω p) α β) (h : ∀ i a b, X i a b ∈ L) :
    VM L α β := fun i => Matrix.of fun a b => ⟨X i a b, h i a b⟩

lemma map_liftVM (L : Subfield (Ω p)) {α β : Fin n → ℕ} (X : VM (Ω p) α β) (h : ∀ i a b, X i a b ∈ L) :
    VM.map L.subtype (liftVM p L X h) = X := by
  funext i; ext a b; rfl

lemma isHomM_descend {L : Subfield (Ω p)} {α β : Fin n → ℕ} {M : MR L B0 α} {M' : MR L B0 β} {X : VM L α β}
    (h : IsHomM (MR.map L.subtype M) (MR.map L.subtype M') (VM.map L.subtype X)) : IsHomM M M' X := by
  intro q
  apply Matrix.map_injective (f := L.subtype) Subtype.val_injective
  dsimp only
  rw [Matrix.map_mul, Matrix.map_mul]
  exact h q

/-- Finitely many matrices over `Ω` have entries in some `F_{p^{r t}}`. -/
lemma exists_entries {r : ℕ} {α β : Fin n → ℕ} (Xs : List (VM (Ω p) α β)) :
    ∃ t, t ≠ 0 ∧ ∀ X ∈ Xs, ∀ i a b, X i a b ∈ Fq p (r * t) := by
  classical
  obtain ⟨t, ht, hent⟩ := exists_mem_Fq_finset p
    (Xs.toFinset.biUnion fun X => Finset.univ.biUnion fun i =>
      Finset.univ.image fun ab : Fin (β i) × Fin (α i) => X i ab.1 ab.2)
  refine ⟨t, ht, fun X hX i a b => Fq_mono p (dvd_mul_left t r) (hent _ ?_)⟩
  simp only [Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset]
  exact ⟨X, hX, i, Finset.mem_univ _, (a, b), Finset.mem_univ _, rfl⟩

end Descend

/-! ### Towers over bricks, base changed to `\bar F_p` -/

section Fund

variable (p : ℕ) [hp : Fact p.Prime]

local notation "Ωp" => Ω p

theorem phi_fund (hl : LoopFree B0) {α : Fin n → ℕ} (hα : IsFund (gcm B0) (toZ α)) (N : ℕ) :
    PhiN (Ω p) B0 α N := by
  classical
  obtain ⟨m, β', hm, hβ', hprim, hαβ⟩ := exists_primitive hα
  set β : Fin n → ℕ := toN β'
  have hβz : toZ β = β' := toZ_toN hβ'.1
  rw [← hβz] at hβ' hprim hαβ
  have hαt : α = towDim m β := by
    funext i
    have := congrFun hαβ i
    simp only [toZ, Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast this
  have hβ0 : β ≠ 0 := fun h => hβ'.2.1 (by rw [h]; rfl)
  obtain ⟨i0, hi0⟩ : ∃ i, β i ≠ 0 := by
    by_contra hc; push Not at hc; exact hβ0 (funext hc)
  -- a large finite field
  set r := 2 * cBeta β + 2 * N + 2
  have hr : r ≠ 0 := by omega
  haveI : NeZero r := ⟨hr⟩
  set F := Fq p r
  have hcard : Fintype.card F = p ^ r := by rw [← Nat.card_eq_fintype_card]; exact card_Fq p hr
  have hlarge : r < Fintype.card F := by
    rw [hcard]; exact Nat.lt_pow_self hp.out.one_lt
  obtain ⟨V, hVb, hVi⟩ := exists_bricks (F := F) hl hβ' hprim N (by omega) (by omega)
  choose D hD using fun j => exists_D (F := F) hl hβ' (hVb j)
  set X : Fin N → MR (Ω p) B0 (towDim m β) := fun j => MR.map (Fq p r).subtype (towerM (V j) (D j) m)
  -- base change to a finite extension `L = F_{p^{r t}}`
  have hFL : ∀ t, t ≠ 0 →
      (∀ j, IsIndec (ofM (MR.map (Subfield.inclusion (Fq_mono p (dvd_mul_right r t)))
        (towerM (V j) (D j) m)))) ∧
      (∀ j j', Nonempty (RepIso (ofM (MR.map (Subfield.inclusion (Fq_mono p (dvd_mul_right r t)))
        (towerM (V j) (D j) m))) (ofM (MR.map (Subfield.inclusion (Fq_mono p (dvd_mul_right r t)))
        (towerM (V j') (D j') m)))) → j = j') := by
    intro t ht
    haveI : NeZero (r * t) := ⟨mul_ne_zero hr ht⟩
    set L := Fq p (r * t)
    set ι := Subfield.inclusion (Fq_mono p (dvd_mul_right r t))
    letI : Algebra F L := ι.toAlgebra
    have hbL := fun j => brick_ext (K := F) (L := L) (hVb j)
    have hDL := fun j => not_range_ext (K := F) (L := L) (hD j)
    refine ⟨fun j => ?_, fun j j' hiso => ?_⟩
    · rw [towerM_map]
      exact (tw_isIndec (hbL j) (hDL j) hm (Nat.pos_of_ne_zero hi0)).of_iso (towerIso _ _ m).symm
    · rw [towerM_map, towerM_map] at hiso
      obtain ⟨φ⟩ := hiso
      obtain ⟨ψ⟩ := iso_of_tw_iso (hbL j) (hDL j) (hbL j') (hDL j') hm (Nat.pos_of_ne_zero hi0)
        (((towerIso _ _ m).symm.trans φ).trans (towerIso _ _ m))
      have := iso_of_ext (K := F) (L := L) ((hVb j).isIndec hβ0) ⟨ψ⟩
      exact hVi j j' this
  have key : ∀ t, t ≠ 0 → ∀ j,
      MR.map (Fq p (r * t)).subtype (MR.map (Subfield.inclusion (Fq_mono p (dvd_mul_right r t)))
        (towerM (V j) (D j) m)) = X j := by
    intro t ht j; funext q; ext a b; rfl
  have hentry : ∀ (Xs : List (VM (Ω p) (towDim m β) (towDim m β))),
      ∃ t, t ≠ 0 ∧ ∀ Y ∈ Xs, ∀ i a b, Y i a b ∈ Fq p (r * t) := fun Xs => exists_entries p (r := r) Xs
  refine ⟨fun j => RepCl.mk (ofM (X j)), fun j j' hjj => ?_, fun j => ⟨?_, ?_⟩⟩
  · -- pairwise non-isomorphic
    obtain ⟨g, h, hg, hh, hhg, hgh⟩ := (iso_ofM_iff _ _).1 (RepCl.mk_eq_iff.1 hjj)
    obtain ⟨t, ht, hent⟩ := hentry [g, h]
    have hg' := hent g (by simp)
    have hh' := hent h (by simp)
    apply (hFL t ht).2 j j'
    refine (iso_ofM_iff _ _).2 ⟨liftVM p _ g hg', liftVM p _ h hh', isHomM_descend p ?_, isHomM_descend p ?_,
      fun i => ?_, fun i => ?_⟩
    · rw [key t ht, key t ht, map_liftVM]; exact hg
    · rw [key t ht, key t ht, map_liftVM]; exact hh
    · apply Matrix.map_injective (f := (Fq p (r * t)).subtype) Subtype.val_injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      have e1 := congrFun (map_liftVM p _ g hg') i
      have e2 := congrFun (map_liftVM p _ h hh') i
      simp only [VM.map] at e1 e2
      rw [e1, e2]; exact hhg i
    · apply Matrix.map_injective (f := (Fq p (r * t)).subtype) Subtype.val_injective
      dsimp only
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      have e1 := congrFun (map_liftVM p _ g hg') i
      have e2 := congrFun (map_liftVM p _ h hh') i
      simp only [VM.map] at e1 e2
      rw [e1, e2]; exact hgh i
  · -- indecomposable over `ar F_p`
    change IsIndec (ofM (X j))
    by_contra hni
    have htow0 : towDim m β ≠ 0 := by
      intro h
      have := congrFun h i0
      simp only [towDim, Pi.zero_apply, mul_eq_zero] at this
      omega
    rw [isIndec_ofM_iff] at hni
    push Not at hni
    obtain ⟨e, he, hee, hne0, hne1⟩ := hni htow0
    obtain ⟨t, ht, hent⟩ := hentry [e]
    have he' := hent e (by simp)
    have hind := (hFL t ht).1 j
    rw [isIndec_ofM_iff] at hind
    rcases hind.2 (liftVM p _ e he') (isHomM_descend p (by rw [key t ht, map_liftVM]; exact he))
        (fun i => by
          apply Matrix.map_injective (f := (Fq p (r * t)).subtype) Subtype.val_injective
          dsimp only
          rw [Matrix.map_mul]
          have e1 := congrFun (map_liftVM p _ e he') i
          simp only [VM.map] at e1
          rw [e1]; exact hee i) with h0 | h1
    · apply hne0
      rw [← map_liftVM p _ e he', h0, VM.map_zero]
    · apply hne1
      rw [← map_liftVM p _ e he', h1, VM.map_one]
  · -- dimension
    rw [RepCl.dim_mk, dimN_ofM, hαt]

end Fund

/-! ### Kac's theorem over `\bar F_p` -/

section Main

variable (p : ℕ) [hp : Fact p.Prime]

/-- **Kac's theorem over `\bar F_p`** ([Kac80, Thm. 1], [Kac83]): for a finite quiver without loops,
(a) there is an indecomposable representation of dimension `α` iff `α` is a positive root of the symmetric
generalized Cartan matrix of the underlying graph; (b) for a positive real root it is unique up to
isomorphism; for a positive imaginary root there are infinitely many (`N` pairwise non-isomorphic for
every `N`). -/
theorem kac_omega (hl : LoopFree B0) (α : Fin n → ℕ) :
    (PhiN (Ω p) B0 α 1 ↔ IsKMPosRoot (gcm B0) (toZ α)) ∧
    (IsPosRe (gcm B0) (toZ α) → PhiN (Ω p) B0 α 1 ∧ ¬ PhiN (Ω p) B0 α 2) ∧
    (IsPosIm (gcm B0) (toZ α) → ∀ N, PhiN (Ω p) B0 α N) := by
  have hK : ∀ B : Mat n, LoopFree B → gcm B = gcm B0 → ∀ β : Fin n → ℕ, IsFund (gcm B0) (toZ β) →
      ∀ N, PhiN (Ω p) B β N := by
    intro B hlB hS β hf N
    rw [← hS] at hf
    exact phi_fund p hlB hf N
  obtain ⟨him, hre⟩ := phi_of_root_of_fund p (gcm B0) hK _ B0 hl rfl α rfl
  refine ⟨⟨fun h => root_of_phi p _ B0 hl α rfl h, fun h => ?_⟩, hre, him⟩
  rcases h with h | h
  · exact (hre h).1
  · exact him h 1

end Main

end

end QuiverMutation.KacThm
