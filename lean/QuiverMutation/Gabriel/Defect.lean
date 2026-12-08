import QuiverMutation.Gabriel.Dynkin

/-!
# Infinite type from a positive radical vector: the defect argument (GAB, part 2)

[BGP, §2] / [Dlab–Ringel, *Indecomposable representations of graphs and algebras*, Mem. AMS 173 (1976)].
Let `B` be skew-symmetric and acyclic with a periodic admissible sink sequence, and let `δ > 0` (all
coordinates positive) be a radical vector of the Cartan form (`cartan B *ᵥ δ = 0`; e.g. the null root of a
Euclidean diagram). Then over every field there are infinitely many isomorphism classes of indecomposables:
`hasIndecSeq_of_radical`.

Proof. The Euler form `⟨x, y⟩_Q = Σ xᵢyᵢ - Σ_{a : i → j} xᵢyⱼ` satisfies `⟨s_v x, s_v y⟩_R = ⟨x, y⟩_B` for a
sink reflection (`eulerF_reflVec`), and `s_v δ = δ`, so the **defect** `∂_t(x) = ⟨δ, x⟩_{Q t}` is invariant
along the process. The simple at a sink has defect `-δ_v < 0`, the simple at a source `δ_u > 0`. Starting
with the simple at a source, `F^+` is never applied to a sink simple, so all iterates are indecomposable
(`stepPlus`). Their dimension vectors at times `≡ 0 (mod n)` are pairwise distinct: equality would propagate
back (the reflections are injective) to a time where the dimension vector is the simple at the vertex just
reflected, which `F^+`-images never are (`dimv_Sp_ne_simple`).
-/

namespace QuiverMutation.Gabriel

open Module ST Matrix

variable {n : ℕ} {k : Type} [Field k]

/-! ### Infinitely many indecomposables -/

/-- A sequence of indecomposables with pairwise distinct dimension vectors. -/
def HasIndecSeq (k : Type) [Field k] (B0 : Mat n) : Prop :=
  ∃ W : ℕ → Rep k B0, (∀ m, IsIndec (W m)) ∧ Function.Injective fun m => (W m).dimv

lemma HasIndecSeq.not_finiteType {B0 : Mat n} (h : HasIndecSeq k B0) : ¬ FiniteType k B0 := by
  obtain ⟨W, hW, hd⟩ := h
  exact not_finiteType_of_seq W hW hd

lemma HasIndecSeq.recast {B B' : Mat n} (h : ∀ i j, (B i j).toNat = (B' i j).toNat)
    (hs : HasIndecSeq k B) : HasIndecSeq k B' := by
  obtain ⟨W, hW, hd⟩ := hs
  exact ⟨fun m => (W m).recast h, fun m => (hW m).recast h, hd⟩

/-! ### The Euler form -/

/-- The Euler form `⟨x, y⟩ = Σ xᵢ yᵢ - Σ_{a : i → j} xᵢ yⱼ` of the quiver `Q`. -/
def eulerF (Q : Mat n) (x y : Vec n) : ℤ :=
  ∑ i, x i * y i - ∑ i, ∑ j, ((Q i j).toNat : ℤ) * (x i * y j)

lemma sum_split (v : Fin n) (f : Fin n → ℤ) : ∑ i, f i = f v + ∑ i ∈ Finset.univ.erase v, f i :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm

/-- **Sink reflections are isometries of the Euler forms**: `⟨s_v x, s_v y⟩_R = ⟨x, y⟩_B`. -/
theorem eulerF_reflVec {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R) (x y : Vec n) :
    eulerF R (reflVec B v x) (reflVec B v y) = eulerF B x y := by
  have hmem : ∀ i ∈ Finset.univ.erase v, i ≠ v := fun i hi => (Finset.mem_erase.1 hi).1
  have hbv : ∀ j, ((B v j).toNat : ℤ) = 0 := fun j => by rw [hr.sinkB j]; rfl
  have hrv : ∀ j, ((R v j).toNat : ℤ) = ((B j v).toNat : ℤ) := fun j => by rw [hr.outR j]
  have hrv' : ∀ i, ((R i v).toNat : ℤ) = 0 := fun i => by rw [hr.srcR i]; rfl
  have hrr : ∀ i j, i ≠ v → j ≠ v → ((R i j).toNat : ℤ) = ((B i j).toNat : ℤ) := fun i j hi hj => by
    rw [hr.same i j hi hj]
  obtain ⟨Ax, hAx⟩ : ∃ Ax, Ax = ∑ i ∈ Finset.univ.erase v, ((B i v).toNat : ℤ) * x i := ⟨_, rfl⟩
  obtain ⟨Ay, hAy⟩ : ∃ Ay, Ay = ∑ i ∈ Finset.univ.erase v, ((B i v).toNat : ℤ) * y i := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∑ i ∈ Finset.univ.erase v, x i * y i := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ i ∈ Finset.univ.erase v, ∑ j ∈ Finset.univ.erase v,
      ((B i j).toNat : ℤ) * (x i * y j) := ⟨_, rfl⟩
  have hxv : reflVec B v x v = Ax - x v := by
    rw [reflVec_self, sum_split v, hbv v, zero_mul, zero_add, hAx]
  have hyv : reflVec B v y v = Ay - y v := by
    rw [reflVec_self, sum_split v, hbv v, zero_mul, zero_add, hAy]
  have s1 : ∑ i, reflVec B v x i * reflVec B v y i = (Ax - x v) * (Ay - y v) + P := by
    rw [sum_split v, hxv, hyv, hP]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [reflVec_ne B (hmem i hi), reflVec_ne B (hmem i hi)]
  have s2 : ∑ i, ∑ j, ((R i j).toNat : ℤ) * (reflVec B v x i * reflVec B v y j) =
      (Ax - x v) * Ay + D := by
    rw [sum_split v]
    congr 1
    · rw [sum_split v, hrv' v, zero_mul, zero_add, hxv, hAy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hrv j, reflVec_ne B (hmem j hj)]; ring
    · rw [hD]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [sum_split v, hrv' i, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hrr i j (hmem i hi) (hmem j hj), reflVec_ne B (hmem i hi), reflVec_ne B (hmem j hj)]
  have s3 : ∑ i, x i * y i = x v * y v + P := by rw [sum_split v, hP]
  have s4 : ∑ i, ∑ j, ((B i j).toNat : ℤ) * (x i * y j) = Ax * y v + D := by
    rw [sum_split v, Finset.sum_eq_zero (fun j _ => by rw [hbv j, zero_mul]), zero_add, hAx, hD,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_split v]
    ring
  unfold eulerF
  rw [s1, s2, s3, s4]
  ring

/-! ### The defect -/

section DefectArg

variable {B : Mat n} (sq : SinkSeq B) (δ : Vec n) (hrad : cartan B *ᵥ δ = 0)

include hrad in
lemma reflVec_delta (t : ℕ) : reflVec (sq.Q t) (sq.ks t) δ = δ := by
  rw [sq.reflVec_eq, Kac.r_mulVec, hrad]; simp

include hrad in
/-- **The defect is invariant** along the process. -/
lemma defect_succ (t : ℕ) (x : Vec n) :
    eulerF (sq.Q (t + 1)) δ (reflVec (sq.Q t) (sq.ks t) x) = eulerF (sq.Q t) δ x := by
  conv_lhs => rw [← reflVec_delta sq δ hrad t]
  exact eulerF_reflVec (sq.step t) δ x

lemma eulerF_simple (Q : Mat n) (x : Vec n) (v : Fin n) :
    eulerF Q x (simple v) = x v - ∑ i, ((Q i v).toNat : ℤ) * x i := by
  unfold eulerF
  congr 1
  · rw [Finset.sum_eq_single v (fun b _ hb => by simp [simple, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [simple]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [simple, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ v) h)]
    simp [simple]

include hrad in
/-- The simple at the current sink has defect `-δ_v`. -/
lemma defect_sink (t : ℕ) : eulerF (sq.Q t) δ (simple (sq.ks t)) = -δ (sq.ks t) := by
  have h := congrFun (reflVec_delta sq δ hrad t) (sq.ks t)
  rw [reflVec_self] at h
  rw [eulerF_simple]
  linarith

/-- The simple at a source has defect `δ_u`. -/
lemma defect_source (Q : Mat n) (u : Fin n) (hu : ∀ i, (Q i u).toNat = 0) :
    eulerF Q δ (simple u) = δ u := by
  rw [eulerF_simple]
  simp [hu]

/-- The forward process `W, F^+ W, F^+ F^+ W, …` started at time `t0`. -/
def fwd {t0 : ℕ} (W : Rep k (sq.Q t0)) : (m : ℕ) → Rep k (sq.Q (t0 + m))
  | 0 => W
  | m + 1 => Sp (sq.step (t0 + m)) (fwd W m)

lemma ks_add_mul (t c : ℕ) : sq.ks (t + c * n) = sq.ks t := by
  induction c with
  | zero => simp
  | succ c ih => rw [show t + (c + 1) * n = (t + c * n) + n by ring, sq.period, ih]

lemma Q_add_mul (t c : ℕ) : sq.Q (t + c * n) = sq.Q t := by
  induction c with
  | zero => simp
  | succ c ih => rw [show t + (c + 1) * n = (t + c * n) + n by ring, sq.Qper, ih]

variable (hδ : ∀ i, 0 < δ i) (hn : 0 < n)

include hrad hδ hn in
/-- The forward process from the simple at the source `ks (n-1)` of `Q n` is never stopped. -/
lemma fwd_spec (m : ℕ) :
    IsIndec (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) m) ∧
      eulerF (sq.Q (n + m)) δ (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) m).dimv =
        δ (sq.ks (n - 1)) ∧
      (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) m).dimv ≠ simple (sq.ks (n + m)) := by
  induction m with
  | zero =>
    have hsrc : ∀ i, (sq.Q n i (sq.ks (n - 1))).toNat = 0 := fun i => by
      have := (sq.step (n - 1)).srcR i
      rwa [Nat.sub_add_cancel hn] at this
    have hdef : eulerF (sq.Q (n + 0)) δ (simple (sq.ks (n - 1))) = δ (sq.ks (n - 1)) :=
      defect_source δ _ _ hsrc
    refine ⟨simpleRep_isIndec _, ?_, ?_⟩
    · change eulerF (sq.Q (n + 0)) δ (simpleRep (k := k) (B0 := sq.Q n) (sq.ks (n - 1))).dimv = _
      rw [dimv_simpleRep]; exact hdef
    · intro h
      change (simpleRep (k := k) (B0 := sq.Q n) (sq.ks (n - 1))).dimv = _ at h
      rw [dimv_simpleRep] at h
      have h2 := defect_sink sq δ hrad (n + 0)
      rw [← h, hdef] at h2
      have := hδ (sq.ks (n - 1)); have := hδ (sq.ks (n + 0)); linarith
  | succ m ih =>
    obtain ⟨hI, hdef, hne⟩ := ih
    obtain ⟨hI', hd', -⟩ := stepPlus (sq.step (n + m)) hI hne
    have hdef' : eulerF (sq.Q (n + (m + 1))) δ (fwd (k := k) sq
        (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) (m + 1)).dimv = δ (sq.ks (n - 1)) := by
      change eulerF (sq.Q (n + m + 1)) δ (Sp (sq.step (n + m)) _).dimv = _
      rw [hd', defect_succ sq δ hrad, hdef]
    refine ⟨hI', hdef', fun h => ?_⟩
    have h2 := defect_sink sq δ hrad (n + (m + 1))
    rw [← h, hdef'] at h2
    have := hδ (sq.ks (n - 1)); have := hδ (sq.ks (n + (m + 1))); linarith

include hrad hδ hn in
lemma fwd_dimv_succ (m : ℕ) :
    (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) (m + 1)).dimv =
      Kac.r (cartan B) (sq.ks (n + m)) *ᵥ
        (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) m).dimv := by
  obtain ⟨hI, -, hne⟩ := fwd_spec (k := k) sq δ hrad hδ hn m
  obtain ⟨-, hd', -⟩ := stepPlus (sq.step (n + m)) hI hne
  change (Sp (sq.step (n + m)) _).dimv = _
  rw [hd', sq.reflVec_eq]

omit hn in
lemma fwd_dimv_ne (m : ℕ) :
    (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) (m + 1)).dimv ≠
      simple (sq.ks (n + m)) :=
  dimv_Sp_ne_simple (sq.step (n + m)) _

include sq hrad hδ hn in
/-- **The defect argument** [BGP, Dlab–Ringel]: a skew acyclic quiver with a positive radical vector has
infinitely many indecomposables (pairwise distinct dimension vectors), over any field. -/
theorem hasIndecSeq_of_radical : HasIndecSeq k B := by
  have hS : IsCartanLike (cartan B) := isCartanLike_cartan (sq.Q0 ▸ sq.skew 0)
  set D : ℕ → Vec n := fun m =>
    (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) m).dimv with hD
  have hDs : ∀ m, D (m + 1) = Kac.r (cartan B) (sq.ks (n + m)) *ᵥ D m := fun m =>
    fwd_dimv_succ (k := k) sq δ hrad hδ hn m
  have hQ : ∀ c, ∀ i j, (sq.Q (n + c * n) i j).toNat = (B i j).toNat := fun c i j => by
    rw [show n + c * n = 0 + (c + 1) * n by ring, Q_add_mul, sq.Q0]
  refine ⟨fun c => (fwd (k := k) sq (simpleRep (sq.ks (n - 1)) : Rep k (sq.Q n)) (c * n)).recast (hQ c),
    fun c => (fwd_spec (k := k) sq δ hrad hδ hn (c * n)).1.recast _, ?_⟩
  intro a b hab
  simp only [Rep.recast_dimv] at hab
  change D (a * n) = D (b * n) at hab
  by_contra hne
  wlog hlt : a < b generalizing a b
  · exact this hab.symm (Ne.symm hne) (by omega)
  set p := (b - a) * n with hp
  have hp1 : 1 ≤ p := by rw [hp]; exact Nat.mul_pos (by omega) hn
  -- propagate the equality back to time `0`
  have hback : ∀ j, j ≤ a * n → D (a * n - j + p) = D (a * n - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero, hp, show a * n + (b - a) * n = b * n by
        rw [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]]
      exact hab.symm
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      set m := a * n - (j + 1) with hm
      have e1 : a * n - j = m + 1 := by omega
      rw [e1, show m + 1 + p = (m + p) + 1 by ring, hDs, hDs] at h1
      have hks : sq.ks (n + (m + p)) = sq.ks (n + m) := by
        rw [show n + (m + p) = (n + m) + (b - a) * n by rw [hp]; ring, ks_add_mul]
      rw [hks] at h1
      have := congrArg (fun z => Kac.r (cartan B) (sq.ks (n + m)) *ᵥ z) h1
      simp only [Kac.r, reflSimple_reflSimple hS] at this
      exact this
  have h0 := hback (a * n) le_rfl
  rw [Nat.sub_self, zero_add] at h0
  obtain ⟨p', hp'⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  have hne' := fwd_dimv_ne (k := k) sq p'
  have hD0 : D 0 = simple (sq.ks (n - 1)) := dimv_simpleRep _
  apply hne'
  change D (p' + 1) = _
  rw [← hp', h0, hD0]
  congr 1
  rw [show n + p' = (n - 1) + (b - a) * n by omega, ks_add_mul]

end DefectArg

end QuiverMutation.Gabriel
