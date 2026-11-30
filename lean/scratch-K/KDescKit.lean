import QuiverMutation.Tang.Normalize
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# KDesc starter kit (scratch, BLUEPRINT-K): verified pieces from the blueprint probes.

Part 1 (general index type, active set `act`): Theorem (A) `kd_descent`, Theorem (B, state level)
`strictSource_unique_state`, from `pull_last`/`normalize_strict` (Tang/Normalize.lean).
Part 2 (`Fin n`): adjugate kernel lemmas `ker_line`, `adjugate_gmutate`, the bridge
`kerDimOne_of_adjugate` / `adjugate_ne_zero_of_kerDimOne`.
Part 3 (`Fin n`): the computable layer (`detN`, `adjEntry`, `kerCol`, `posKer`, `CSt`, `cdescend`,
`kdSource`, `kdMem`, `kdDecide`) with `detN_eq`, `adjEntry_eq`, `toSt_cdescend`.
-/

open QuiverMutation Matrix Tang
namespace KDesc

/-! ## Part 1: descent (general index type) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {act : ι → Prop}

/-- `k` is a (strict) descent of `s`. -/
def IsDesc (s : St ι) (k : ι) : Prop := budget s.B s.v k < 2 * s.v k

/-- A descent path: every letter is active and a descent when applied. -/
def DescPath (act : ι → Prop) : List ι → St ι → Prop
  | [], _ => True
  | k :: ks, s => act k ∧ IsDesc s k ∧ DescPath act ks (s.mut k)

def NoDesc (act : ι → Prop) (s : St ι) : Prop := ∀ k, act k → ¬ IsDesc s k

section
variable {S : St ι} (hS : Good act S) (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k)
include hS hnn hb

/-- Exchange lemma: a descent path from the end of a strict path shortens it. -/
theorem desc_exchange : ∀ (ds ks : List ι), StrictPath act ks S → DescPath act ds (S.run ks) →
    ∃ ks', StrictPath act ks' S ∧ S.run ks' = (S.run ks).run ds ∧ ks'.length + ds.length = ks.length
  | [], ks, hks, _ => ⟨ks, hks, rfl, by simp⟩
  | j :: ds, ks, hks, ⟨hj, hdec, hds⟩ => by
    obtain ⟨ks'', hp, hrun, hlen⟩ :=
      pull_last hS hnn (fun k hk => le_of_lt (hb k hk)) ks j hks hj hdec
    have hp'' : StrictPath act ks'' S := hp.append_left
    have hgood : Good act (S.run ks'') := hS.run hp''.nonDecPath.active
    have hback : (S.run ks).mut j = S.run ks'' := by
      rw [← hrun, St.run_concat, St.mut_mut hgood hj]
    rw [hback] at hds
    obtain ⟨ks', hp', hrun', hlen'⟩ := desc_exchange ds ks'' hp'' hds
    refine ⟨ks', hp', ?_, ?_⟩
    · rw [hrun', St.run_cons, hback]
    · simp only [List.length_cons]; omega

/-- The end of a strict path has no descent iff the path is empty. -/
theorem noDesc_iff {ks : List ι} (hks : StrictPath act ks S) : NoDesc act (S.run ks) ↔ ks = [] := by
  constructor
  · intro h
    rcases List.eq_nil_or_concat ks with rfl | ⟨ks₀, k, rfl⟩
    · rfl
    · exfalso
      rw [List.concat_eq_append] at hks h
      rw [StrictPath.append_iff, StrictPath.singleton_iff] at hks
      obtain ⟨hp₀, hk, hsinc⟩ := hks
      have hgood : Good act (S.run ks₀) := hS.run hp₀.nonDecPath.active
      apply h k hk
      unfold IsDesc; rw [St.run_concat]
      have := St.excess_mut hgood hk; unfold SInc at hsinc; linarith
  · rintro rfl k hk hdec
    have := hb k hk; unfold SInc at this; unfold IsDesc at hdec; simp only [St.run_nil] at hdec; linarith

/-- Existence of a terminating descent path. -/
theorem exists_maximal : ∀ (ks : List ι), StrictPath act ks S →
    ∃ ds, DescPath act ds (S.run ks) ∧ NoDesc act ((S.run ks).run ds) := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => intro _; exact ⟨[], trivial, (noDesc_iff hS hnn hb (ks := []) trivial).2 rfl⟩
  | append_singleton ks₀ k ih =>
    intro hks
    have hks' := hks
    rw [StrictPath.append_iff, StrictPath.singleton_iff] at hks'
    obtain ⟨hp₀, hk, hsinc⟩ := hks'
    have hgood : Good act (S.run ks₀) := hS.run hp₀.nonDecPath.active
    obtain ⟨ds, hds, hno⟩ := ih hp₀
    refine ⟨k :: ds, ⟨hk, ?_, ?_⟩, ?_⟩
    · unfold IsDesc; rw [St.run_concat]
      have := St.excess_mut hgood hk; unfold SInc at hsinc; linarith
    · rwa [St.run_concat, St.mut_mut hgood hk]
    · rwa [St.run_cons, St.run_concat, St.mut_mut hgood hk]

end

/-- **Theorem (A)**. -/
theorem kd_descent {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k) :
    ∃ L : ℕ, (∀ ds, DescPath act ds (S.run ws) → ds.length ≤ L) ∧
      (∀ ds, DescPath act ds (S.run ws) → NoDesc act ((S.run ws).run ds) →
        ds.length = L ∧ (S.run ws).run ds = S) ∧
      (∃ ds, DescPath act ds (S.run ws) ∧ NoDesc act ((S.run ws).run ds)) := by
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hS hnn hpos hb ws hws
  rw [← hrun]
  refine ⟨ks.length, fun ds hds => ?_, fun ds hds hno => ?_, exists_maximal hS hnn hb ks hks⟩
  · obtain ⟨ks', -, -, hlen⟩ := desc_exchange hS hnn hb ds ks hks hds; omega
  · obtain ⟨ks', hp', hrun', hlen⟩ := desc_exchange hS hnn hb ds ks hks hds
    rw [← hrun'] at hno ⊢
    have := (noDesc_iff hS hnn hb hp').1 hno
    subst this; simp at hlen; exact ⟨hlen, rfl⟩

/-- **Theorem (B), state level.** -/
theorem strictSource_unique_state {S : St ι} (hS : Good act S) (hpos : ∀ i, act i → 0 < S.v i)
    (hnn : ∀ i, 0 ≤ S.v i) (hb : ∀ k, act k → SInc S k) (ws : List ι) (hws : ∀ k ∈ ws, act k)
    (h : ∀ k, act k → SInc (S.run ws) k) : S.run ws = S := by
  obtain ⟨L, -, hmax, -⟩ := kd_descent hS hpos hnn hb ws hws
  have hno : NoDesc act ((S.run ws).run []) := by
    intro k hk hd; have := h k hk; unfold SInc at this; unfold IsDesc at hd; simp at hd; linarith
  exact (hmax [] trivial hno).2


section FinPart
variable {n : ℕ}

/-! ## Part 2: adjugate kernel and the bridge -/


theorem mulVec_updateRow_single {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (i j : Fin n)
    (x : Fin n → R) (r : Fin n) :
    (A.updateRow i (Pi.single j 1) *ᵥ x) r = if r = i then x j else (A *ᵥ x) r := by
  by_cases h : r = i
  · subst h; simp [mulVec, updateRow_self]
  · simp [mulVec, h]

/-- A nonzero cofactor makes `x ↦ x j` injective on `ker A`. -/
theorem eq_zero_of_adjugate_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} {i j : Fin n} (h : adjugate A j i ≠ 0)
    {x : Fin n → R} (hx : A *ᵥ x = 0) (hxj : x j = 0) : x = 0 := by
  set M := A.updateRow i (Pi.single j 1) with hM
  have hdet : M.det ≠ 0 := by rwa [adjugate_apply] at h
  have hMx : M *ᵥ x = 0 := by
    funext r; rw [hM, mulVec_updateRow_single]; split_ifs
    · exact hxj
    · rw [hx]
  have : M.det • x = 0 := by
    rw [← one_smul R x, ← smul_assoc, smul_eq_mul, mul_one, ← one_mulVec x, ← smul_mulVec,
      ← adjugate_mul, ← mulVec_mulVec, hMx, mulVec_zero]
  exact (smul_eq_zero.mp this).resolve_left hdet

/-- Kernel line: `c_j • u = u_j • c` for `c` the `i`-th column of `adj A` (when `det A = 0`). -/
theorem ker_line {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} (hdet : A.det = 0) {i j : Fin n} (h : adjugate A j i ≠ 0)
    {u : Fin n → R} (hu : A *ᵥ u = 0) :
    adjugate A j i • u = u j • (fun r => adjugate A r i) := by
  have hc : A *ᵥ (fun r => adjugate A r i) = 0 := by
    have := congrArg (fun M => M *ᵥ Pi.single i 1) (mul_adjugate A)
    simp only [hdet, zero_smul, zero_mulVec, ← mulVec_mulVec] at this
    convert this using 2; funext r; simp [mulVec, dotProduct, Pi.single_apply]
  have := eq_zero_of_adjugate_ne_zero h (x := adjugate A j i • u - u j • (fun r => adjugate A r i))
    (by rw [mulVec_sub, mulVec_smul, mulVec_smul, hu, hc]; simp) (by simp [mul_comm])
  exact sub_eq_zero.mp this

/-- `adj F = det F • F` when `F * F = 1`. -/
theorem adjugate_of_involutive {R : Type*} [CommRing R] {F : Matrix (Fin n) (Fin n) R} (hF : F * F = 1) :
    adjugate F = F.det • F := by
  calc adjugate F = adjugate F * (F * F) := by rw [hF, Matrix.mul_one]
    _ = (adjugate F * F) * F := by rw [Matrix.mul_assoc]
    _ = F.det • F := by rw [adjugate_mul, smul_mul_assoc, Matrix.one_mul]

theorem adjugate_gmutate {B : Mat n} (hB : GIsSkew B) (k : Fin n) :
    adjugate (gmutate k B) = Fmat k B * adjugate B * (Fmat k B)ᵀ := by
  have hF := Fmat_mul_self k B
  have hd : (Fmat k B).det * (Fmat k B).det = 1 := by rw [← det_mul, hF, det_one]
  rw [gmutate_eq_FT_mul_mul hB, adjugate_mul_distrib, adjugate_mul_distrib, adjugate_of_involutive hF,
    ← adjugate_transpose, adjugate_of_involutive hF, transpose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
  rw [hd, one_smul]

def KerDimOne (B : Mat n) : Prop :=
  Module.finrank ℚ (LinearMap.ker (B.map (Int.cast : ℤ → ℚ)).mulVecLin) = 1

lemma map_mulVec_cast (B : Mat n) (v : Vec n) :
    (B.map (Int.cast : ℤ → ℚ)) *ᵥ (fun i => (v i : ℚ)) = fun i => ((B *ᵥ v) i : ℚ) := by
  funext i; simp [mulVec, dotProduct]

lemma adjugate_map_cast (B : Mat n) (i j : Fin n) :
    adjugate (B.map (Int.cast : ℤ → ℚ)) i j = (adjugate B i j : ℚ) := by
  have := RingHom.map_adjugate (Int.castRingHom ℚ) B
  have h2 := congrFun (congrFun this i) j
  simpa [RingHom.mapMatrix_apply] using h2.symm

theorem kerDimOne_of_adjugate {B : Mat n} {v : Vec n} (hv : B *ᵥ v = 0) (hv0 : v ≠ 0)
    {i j : Fin n} (h : adjugate B j i ≠ 0) : KerDimOne B := by
  set Bq := B.map (Int.cast : ℤ → ℚ)
  have hq : adjugate Bq j i ≠ 0 := by rw [adjugate_map_cast]; exact_mod_cast h
  set K := LinearMap.ker Bq.mulVecLin
  -- the evaluation at `j` is injective on `K`
  let f : K →ₗ[ℚ] ℚ := (LinearMap.proj j).comp K.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hxK : Bq *ᵥ (x : Fin n → ℚ) = 0 := x.2
    exact Subtype.ext (eq_zero_of_adjugate_ne_zero hq hxK hx)
  have hle : Module.finrank ℚ K ≤ 1 := by
    simpa using LinearMap.finrank_le_finrank_of_injective hf
  have hne : K ≠ ⊥ := by
    intro hK
    have hmem : (fun i => (v i : ℚ)) ∈ K := by
      show Bq *ᵥ _ = 0; rw [map_mulVec_cast, hv]; rfl
    rw [hK, Submodule.mem_bot] at hmem
    apply hv0; funext i; simpa using congrFun hmem i
  have hge := Submodule.one_le_finrank_iff.mpr hne
  exact le_antisymm hle hge

theorem adjugate_ne_zero_of_kerDimOne {B : Mat n} (hB : IsSkew B) {v : Vec n} (hv : B *ᵥ v = 0)
    (hv0 : v ≠ 0) (hk : KerDimOne B) : ∃ i, adjugate B i i ≠ 0 := by
  set Bq := B.map (Int.cast : ℤ → ℚ)
  set vq : Fin n → ℚ := fun i => (v i : ℚ)
  have hvq : Bq *ᵥ vq = 0 := by rw [map_mulVec_cast, hv]; rfl
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (funext h)
  refine ⟨i, ?_⟩
  set K := LinearMap.ker Bq.mulVecLin
  have hvK : vq ∈ K := hvq
  have hvK0 : (⟨vq, hvK⟩ : K) ≠ 0 := by
    intro h; apply hi; have := congrArg (fun x : K => (x : Fin n → ℚ) i) h; simpa [vq] using this
  have hline := (finrank_eq_one_iff_of_nonzero' _ hvK0).mp hk
  set M := Bq.updateRow i (Pi.single i 1)
  have hdet : M.det ≠ 0 := by
    intro h0
    obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hxi : x i = 0 := by
      have := congrFun hMx i; rwa [mulVec_updateRow_single, if_pos rfl] at this
    have hrow : ∀ r, r ≠ i → (Bq *ᵥ x) r = 0 := by
      intro r hr; have := congrFun hMx r; rwa [mulVec_updateRow_single, if_neg hr] at this
    -- skewness: `vq ⬝ᵥ (Bq *ᵥ x) = 0`
    have hskew : vq ⬝ᵥ (Bq *ᵥ x) = 0 := by
      rw [dotProduct_mulVec]
      have : vq ᵥ* Bq = -(Bq *ᵥ vq) := by
        funext c; simp only [vecMul, mulVec, dotProduct, Pi.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [Bq, map_apply, vq]; rw [hB r c]; push_cast; ring
      rw [this, hvq, neg_zero, zero_dotProduct]
    have hBxi : (Bq *ᵥ x) i = 0 := by
      rw [dotProduct, Finset.sum_eq_single i (fun r _ hr => by rw [hrow r hr, mul_zero])
        (by simp)] at hskew
      exact (mul_eq_zero.mp hskew).resolve_left (by simpa [vq] using hi)
    have hBx : Bq *ᵥ x = 0 := by
      funext r; by_cases hr : r = i
      · subst hr; exact hBxi
      · exact hrow r hr
    obtain ⟨c, hc⟩ := hline ⟨x, hBx⟩
    have hc' : c • vq = x := congrArg Subtype.val hc
    have : c * vq i = 0 := by rw [← hxi, ← hc']; rfl
    have hc0 : c = 0 := (mul_eq_zero.mp this).resolve_right (by simpa [vq] using hi)
    apply hx0; rw [← hc', hc0, zero_smul]
  have : adjugate Bq i i ≠ 0 := by rwa [adjugate_apply]
  rw [adjugate_map_cast] at this; exact_mod_cast this

/-! ## Part 3: computable layer -/


def AllEven (B : Mat n) : Prop := ∀ i j, Even (B i j)
instance (B : Mat n) : Decidable (AllEven B) := by unfold AllEven; infer_instance
structure IsStrictSource (B : Mat n) (v : Vec n) : Prop where
  skew : IsSkew B
  even : AllEven B
  ker : B *ᵥ v = 0
  pos : ∀ i, 0 < v i
  strict : ∀ k, 2 * v k < budget B v k
instance (B : Mat n) (v : Vec n) : Decidable (IsStrictSource B v) :=
  decidable_of_iff (IsSkew B ∧ AllEven B ∧ B *ᵥ v = 0 ∧ (∀ i, 0 < v i) ∧ ∀ k, 2 * v k < budget B v k)
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
instance (s : St (Fin n)) (k : Fin n) : Decidable (IsDesc s k) := by unfold IsDesc; infer_instance
def firstDesc (s : St (Fin n)) : Option (Fin n) := (List.finRange n).find? (fun k => decide (IsDesc s k))
def descend : ℕ → St (Fin n) → St (Fin n)
  | 0, s => s
  | f + 1, s => match firstDesc s with
    | none => s
    | some k => descend f (s.mut k)

/-- Materialized states (data, not closures). -/
structure CSt (n : ℕ) where
  B : Vector (Vector ℤ n) n
  v : Vector ℤ n
def CSt.toSt (c : CSt n) : St (Fin n) := ⟨fun i j => (c.B.get i).get j, fun i => c.v.get i⟩
def CSt.ofSt (s : St (Fin n)) : CSt n := ⟨Vector.ofFn fun i => Vector.ofFn fun j => s.B i j, Vector.ofFn s.v⟩
@[simp] theorem CSt.toSt_ofSt (s : St (Fin n)) : (CSt.ofSt s).toSt = s := by
  cases s; simp only [CSt.toSt, CSt.ofSt, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]; rfl
def cdescend : ℕ → CSt n → CSt n
  | 0, c => c
  | f + 1, c => match firstDesc c.toSt with
    | none => c
    | some k => cdescend f (CSt.ofSt (c.toSt.mut k))
theorem toSt_cdescend : ∀ (f : ℕ) (c : CSt n), (cdescend f c).toSt = descend f c.toSt
  | 0, c => rfl
  | f + 1, c => by
    simp only [cdescend, descend]
    split <;> simp_all [toSt_cdescend f]

def detN : (m : ℕ) → Mat m → ℤ
  | 0, _ => 1
  | m + 1, A => ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * A 0 j * detN m (A.submatrix Fin.succ j.succAbove)
theorem detN_eq : ∀ (m : ℕ) (A : Mat m), detN m A = A.det
  | 0, A => by simp [detN]
  | m + 1, A => by
    rw [Matrix.det_succ_row_zero, detN]
    exact Finset.sum_congr rfl fun j _ => by rw [detN_eq m]
/-- `adjEntry B j i = adjugate B j i`. -/
def adjEntry (B : Mat n) (j i : Fin n) : ℤ := detN n (B.updateRow i (Pi.single j 1))
theorem adjEntry_eq (B : Mat n) (j i : Fin n) : adjEntry B j i = adjugate B j i := by
  rw [adjEntry, detN_eq, adjugate_apply]
def kerCol (B : Mat n) : Option (Vector ℤ n) :=
  (List.finRange n).findSome? fun i =>
    if ∃ j, adjEntry B j i ≠ 0 then some (Vector.ofFn fun j => adjEntry B j i) else none
def posKer (B : Mat n) : Option (Vec n) :=
  match kerCol B with
  | none => none
  | some c =>
    if (∀ i, 0 < c.get i) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => c.get i)
    else if (∀ i, c.get i < 0) ∧ B *ᵥ (fun i => c.get i) = 0 then some (fun i => -c.get i) else none
/-- Materialize a matrix as data (forces evaluation; see BLUEPRINT-K §8). -/
def matOf (B : Mat n) : Vector (Vector ℤ n) n := Vector.ofFn fun i => Vector.ofFn fun j => B i j
/-- Read a materialized matrix. -/
def ofVec (a : Vector (Vector ℤ n) n) : Mat n := fun i j => (a.get i).get j
@[simp] theorem ofVec_matOf (B : Mat n) : ofVec (matOf B) = B := by
  funext i j; simp only [ofVec, matOf, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]; rfl
/-- The source search on a materialized input. -/
def kdSourceV (a : Vector (Vector ℤ n) n) : Option (Mat n) :=
  let B := ofVec a
  if IsSkew B ∧ AllEven B then
    match posKer B with
    | none => none
    | some p =>
      let c := cdescend (∑ i, p i).toNat (CSt.ofSt ⟨B, p⟩)
      if IsStrictSource c.toSt.B c.toSt.v then some c.toSt.B else none
  else none
/-- Greedy kernel-vector descent from `B`: the strict source of its class, or `none`. -/
def kdSource (B : Mat n) : Option (Mat n) := kdSourceV (matOf B)
def kdMem (B : Mat n) : Bool := (kdSource B).isSome
def kdDecide (B B' : Mat n) : Bool :=
  match kdSource B, kdSource B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), relabel π S' = S)
  | _, _ => false
end FinPart
end KDesc
#print axioms KDesc.kd_descent
#print axioms KDesc.strictSource_unique_state
#print axioms KDesc.ker_line
#print axioms KDesc.adjugate_gmutate
#print axioms KDesc.kerDimOne_of_adjugate
#print axioms KDesc.adjugate_ne_zero_of_kerDimOne
#print axioms KDesc.detN_eq
#print axioms KDesc.adjEntry_eq
#print axioms KDesc.toSt_cdescend

/-! ## Examples (tests) -/
namespace KDesc
def S4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 4, 2; 6, -4, 0, -2; 0, -2, 2, 0]
def T4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 8, -2; 6, -8, 0, 2; 0, 2, -2, 0]
/-- Matrix-level uniqueness fails in kernel dimension 2: `T4 = μ₄ S4`, both strict sources, not isomorphic. -/
theorem not_unique_dim2 : IsStrictSource S4 ![5, 6, 6, 3] ∧ IsStrictSource T4 ![7, 6, 6, 3] ∧
    mutate 3 S4 = T4 ∧ ¬ ∃ π : Equiv.Perm (Fin 4), relabel π T4 = S4 := by decide
def B7 : Mat 7 := !![0, -2, 4, 0, 2, -2, -4; 2, 0, -4, 2, -4, -4, 4; -4, 4, 0, 4, -4, -2, 2; 0, -2, -4, 0, 2, 4, 2; -2, 4, 4, -2, 0, 0, 0; 2, 4, 2, -4, 0, 0, -4; 4, -4, -2, -2, 0, 4, 0]
/-- `T7 = mutateSeq [0, 3, 1, 5, 2, 6, 4, 0, 2] B7`, written out (closure-free input). -/
def T7 : Mat 7 := !![0, 322210, -4, 48, 3998, 34, 12377148; -322210, 0, 85548, -15222, -176043984, -204480, 192; 4, -85548, 0, -12, 1124, -6, -3286186; -48, 15222, 12, 0, -16534, -4, 584818; -3998, 176043984, -1124, 16534, 0, 7676, 6762521680; -34, 204480, 6, 4, -7676, 0, 7854900; -12377148, -192, 3286186, -584818, -6762521680, -7854900, 0]
end KDesc
open KDesc in
#eval (kdSource T7 == some B7,
       kdDecide (relabel (Equiv.swap 0 3) T7) B7,
       kdMem S4, kdMem (T7 + T7), kdSource (mutateSeq [0, 3, 1, 5, 2, 6, 4, 0, 2] B7) == some B7)
#print axioms KDesc.not_unique_dim2
