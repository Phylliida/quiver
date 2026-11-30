import QuiverMutation.KDesc.Main

/-!
# Kernel-vector descent with frozen rows (BLUEPRINT-K, milestone K7)

See `docs/kernel-descent/BLUEPRINT-K.md`, section K7. Index type `Fin n ⊕ Fin m`: `n` mutable indices
`Sum.inl i`, `m` frozen indices `Sum.inr f`; `XMat n m` is a full square integer matrix (as in Tang,
`Tang/MainComp.lean`). Only active mutations `gmutate (Sum.inl k)` are allowed; they change every block,
including the frozen rows and the frozen–frozen block. The active block `actBlock B` evolves on its own
(`actBlock_gmutate`, from `gmutate_submatrix`), the frozen rows ride along.

* Equivalence: `MutEquivFr` (Tang's `MutEquivFix`: active words, relabelling `π.sumCongr 1`, frozen indices
  fixed) and `MutEquivFrS` (frozen indices permuted among themselves: `π.sumCongr σ`). Both compare the
  whole matrix.
* Class: `InKDFr B` — `MutEquivFr`-equivalent to a skew `S` whose active block is a strict source with
  one-dimensional kernel (frozen rows and frozen–frozen block arbitrary).
* `strictSourceFr_unique`: uniqueness of the source **including frozen rows**, from the general-`act`
  Theorem B (`strictSource_unique_state`) applied to the extended state `⟨S, Sum.elim v 0⟩`.
* Procedure `kdSourceFr` (greedy descent on the active block, the same mutations applied to the whole
  materialized matrix), `kdMemFr`, `kdDecideFr`, `kdDecideFrS`; main theorems `kdMemFr_iff`,
  `kdDecideFr_iff`, `kdDecideFrS_iff` (unconditional).
-/

namespace KDesc

open QuiverMutation Matrix Tang

variable {n m : ℕ}

/-- Matrices on `n` mutable and `m` frozen indices. -/
abbrev XMat (n m : ℕ) := Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℤ

/-- The active (mutable) principal block. -/
def actBlock (B : XMat n m) : Mat n := B.submatrix Sum.inl Sum.inl

@[simp] lemma actBlock_apply (B : XMat n m) (i j : Fin n) :
    actBlock B i j = B (Sum.inl i) (Sum.inl j) := rfl

/-- The active set `Sum.inl`. -/
def isAct : Fin n ⊕ Fin m → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

instance (B : XMat n m) : Decidable (GIsSkew B) := by unfold GIsSkew; infer_instance

/-! ### The active block under active mutations and relabellings -/

lemma actBlock_gmutate (k : Fin n) (B : XMat n m) :
    actBlock (gmutate (Sum.inl k) B) = mutate k (actBlock B) :=
  gmutate_submatrix (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin m) B k

lemma actBlock_gmutateSeq (ks : List (Fin n)) (B : XMat n m) :
    actBlock (gmutateSeq (ks.map Sum.inl) B) = mutateSeq ks (actBlock B) := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => rw [List.map_cons, gmutateSeq_cons, ih, actBlock_gmutate, mutateSeq_cons]

lemma actBlock_grelabel (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) (B : XMat n m) :
    actBlock (grelabel (π.sumCongr σ) B) = relabel π (actBlock B) := by
  ext i j; simp

lemma GIsSkew.actBlock {B : XMat n m} (h : GIsSkew B) : IsSkew (actBlock B) :=
  fun i j => h (Sum.inl i) (Sum.inl j)

lemma GIsSkew.grelabel {ι : Type*} {B : Matrix ι ι ℤ} (h : GIsSkew B) (π : Equiv.Perm ι) :
    GIsSkew (grelabel π B) := fun i j => h (π i) (π j)

lemma map_inl_map_sumCongr (ws : List (Fin n)) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) :
    (ws.map Sum.inl).map (π.sumCongr σ) = (ws.map π).map (Sum.inl : Fin n → Fin n ⊕ Fin m) := by
  simp [List.map_map, Function.comp_def]

/-! ### Extended states -/

/-- The extended vector: `v` on active indices, `0` on frozen ones. -/
def extV (v : Vec n) : Fin n ⊕ Fin m → ℤ := Sum.elim v 0

@[simp] lemma extV_inl (v : Vec n) (i : Fin n) : (extV v : Fin n ⊕ Fin m → ℤ) (Sum.inl i) = v i := rfl
@[simp] lemma extV_inr (v : Vec n) (f : Fin m) : (extV v : Fin n ⊕ Fin m → ℤ) (Sum.inr f) = 0 := rfl

lemma budget_extV (B : XMat n m) (v : Vec n) (k : Fin n) :
    budget B (extV v) (Sum.inl k) = budget (actBlock B) v k := by
  simp [budget, Fintype.sum_sum_type]

lemma mulVec_extV_inl (B : XMat n m) (v : Vec n) (i : Fin n) :
    (B *ᵥ extV v) (Sum.inl i) = (actBlock B *ᵥ v) i := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

lemma transport_extV (B : XMat n m) (v : Vec n) (k : Fin n) :
    transport B (extV v) (Sum.inl k) = extV (transport (actBlock B) v k) := by
  funext j
  rcases j with i | f
  · by_cases hi : i = k
    · subst hi; simp [budget_extV]
    · rw [transport_apply_of_ne _ _ (by simpa using hi), extV_inl, extV_inl,
        transport_apply_of_ne _ _ hi]
  · rw [transport_apply_of_ne _ _ (by simp), extV_inr, extV_inr]

lemma mut_extV (B : XMat n m) (v : Vec n) (k : Fin n) :
    (⟨B, extV v⟩ : St (Fin n ⊕ Fin m)).mut (Sum.inl k) =
      ⟨gmutate (Sum.inl k) B, extV (transport (actBlock B) v k)⟩ := by
  ext1
  · rfl
  · exact transport_extV B v k

/-- Running an active word on an extended state runs it on the active block. -/
lemma run_extV : ∀ (ws : List (Fin n)) (B : XMat n m) (v : Vec n),
    (⟨B, extV v⟩ : St (Fin n ⊕ Fin m)).run (ws.map Sum.inl) =
      ⟨gmutateSeq (ws.map Sum.inl) B, extV ((⟨actBlock B, v⟩ : St (Fin n)).run ws).v⟩
  | [], _, _ => rfl
  | k :: ws, B, v => by
    rw [List.map_cons, St.run_cons, mut_extV, run_extV ws, gmutateSeq_cons, St.run_cons,
      actBlock_gmutate]
    rfl

lemma good_extV {B : XMat n m} {v : Vec n} (hB : GIsSkew B) (he : AllEven (actBlock B))
    (hk : actBlock B *ᵥ v = 0) : Good isAct (⟨B, extV v⟩ : St (Fin n ⊕ Fin m)) where
  skew := hB
  even := by
    intro i j hi hj
    rcases i with i | i
    · rcases j with j | j
      · exact he i j
      · exact (hj : False).elim
    · exact (hi : False).elim
  frz := by
    intro i hi
    rcases i with i | f
    · exact absurd trivial hi
    · rfl
  ker := by
    intro i hi
    rcases i with i | f
    · rw [mulVec_extV_inl, hk]; rfl
    · exact (hi : False).elim

lemma sInc_extV_iff (B : XMat n m) (v : Vec n) (k : Fin n) :
    SInc (⟨B, extV v⟩ : St (Fin n ⊕ Fin m)) (Sum.inl k) ↔ SInc (⟨actBlock B, v⟩ : St (Fin n)) k := by
  simp only [SInc, budget_extV, extV_inl]

/-! ### Equivalence with frozen indices fixed -/

/-- **Mutation equivalence of matrices with frozen rows** (Tang's `MutEquivFix`): active words and a
relabelling of the active indices; frozen indices are fixed. The whole matrix is compared. -/
def MutEquivFr (B B' : XMat n m) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
    gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr 1) B'

lemma MutEquivFr.refl (B : XMat n m) : MutEquivFr B B := ⟨[], 1, by simp⟩

lemma MutEquivFr.symm {B B' : XMat n m} (h : MutEquivFr B B') : MutEquivFr B' B := by
  obtain ⟨ws, π, h⟩ := h
  refine ⟨ws.reverse.map π, π.symm, ?_⟩
  have key : (ws.reverse.map π).map (Sum.inl : Fin n → Fin n ⊕ Fin m) =
      ((ws.map Sum.inl).reverse).map (π.sumCongr (1 : Equiv.Perm (Fin m))) := by
    simp only [List.map_reverse, map_inl_map_sumCongr]
  have hs : (π.sumCongr (1 : Equiv.Perm (Fin m))).symm = π.symm.sumCongr 1 := by
    ext x; rcases x with x | x <;> simp
  rw [key, ← grelabel_symm (π.sumCongr 1) (gmutateSeq _ B'), grelabel_gmutateSeq, ← h,
    gmutateSeq_reverse, hs]

lemma MutEquivFr.trans {B B' B'' : XMat n m} (h1 : MutEquivFr B B') (h2 : MutEquivFr B' B'') :
    MutEquivFr B B'' := by
  obtain ⟨ks, π, hks⟩ := h1
  obtain ⟨ls, τ, hls⟩ := h2
  refine ⟨ks ++ ls.map π.symm, π.trans τ, ?_⟩
  have e2 : ls.map (Sum.inl : Fin n → Fin n ⊕ Fin m) =
      ((ls.map π.symm).map Sum.inl).map (π.sumCongr (1 : Equiv.Perm (Fin m))) := by
    rw [map_inl_map_sumCongr, List.map_map]; simp [Function.comp_def]
  rw [List.map_append, gmutateSeq_append, hks, ← grelabel_gmutateSeq, ← e2, hls, grelabel_grelabel]
  congr 1
  ext x; rcases x with x | x <;> simp

/-- A skew matrix whose active block is a strict source (the frozen part is arbitrary). -/
structure IsStrictSourceFr (S : XMat n m) (v : Vec n) : Prop where
  skew : GIsSkew S
  act : IsStrictSource (actBlock S) v

/-- **The class 𝒦 with frozen rows.** -/
def InKDFr (B : XMat n m) : Prop :=
  ∃ S v, IsStrictSourceFr S v ∧ KerDimOne (actBlock S) ∧ MutEquivFr S B

lemma InKDFr.of_mutEquivFr {B B' : XMat n m} (h : InKDFr B) (h' : MutEquivFr B B') : InKDFr B' := by
  obtain ⟨S, v, hS, hk, hSB⟩ := h
  exact ⟨S, v, hS, hk, hSB.trans h'⟩

/-- Normal form of the class: no relabelling needed. -/
theorem inKDFr_normal_form {B : XMat n m} (h : InKDFr B) :
    ∃ S v, ∃ ks : List (Fin n), IsStrictSourceFr S v ∧ KerDimOne (actBlock S) ∧
      gmutateSeq (ks.map Sum.inl) S = B := by
  obtain ⟨S, v, hS, hk, ks, π, hks⟩ := h
  have hn := kerDimOne_pos hk
  set σ : Equiv.Perm (Fin n ⊕ Fin m) := π.sumCongr 1 with hσ
  have hσs : σ.symm = π.symm.sumCongr 1 := by
    ext x; rcases x with x | x <;> simp [hσ]
  have hA : actBlock (grelabel σ.symm S) = relabel π.symm (actBlock S) := by
    rw [hσs, actBlock_grelabel]
  refine ⟨grelabel σ.symm S, v ∘ π.symm, ks.map π, ⟨GIsSkew.grelabel hS.skew _, ?_⟩, ?_, ?_⟩
  · rw [hA]; exact hS.act.relabel π.symm
  · rw [hA]
    exact (kerDimOne_relabel_iff hS.act.skew hS.act.ker (hS.act.ne_zero hn) π.symm).2 hk
  · have e := grelabel_gmutateSeq σ.symm ((ks.map π).map Sum.inl) S
    have hmap : ((ks.map π).map (Sum.inl : Fin n → Fin n ⊕ Fin m)).map σ.symm = ks.map Sum.inl := by
      rw [hσs, map_inl_map_sumCongr, List.map_map]; simp [Function.comp_def]
    rw [hmap, hks, grelabel_symm] at e
    exact e.symm

/-! ### Uniqueness of the source, including frozen rows -/

/-- **Theorem B with frozen rows.** Two `MutEquivFr`-equivalent sources (skew, active block a strict
source, the first with one-dimensional active kernel) coincide up to the relabelling, **including the
frozen rows and the frozen–frozen block**. -/
theorem strictSourceFr_unique {S S' : XMat n m} {v v' : Vec n} (hS : IsStrictSourceFr S v)
    (hk : KerDimOne (actBlock S)) (hS' : IsStrictSourceFr S' v') (h : MutEquivFr S S') :
    ∃ π : Equiv.Perm (Fin n), grelabel (π.sumCongr 1) S' = S := by
  obtain ⟨ws, π, hws⟩ := h
  refine ⟨π, ?_⟩
  have hv := hS.act
  have hn := kerDimOne_pos hk
  have hTA : actBlock (grelabel (π.sumCongr 1) S') = relabel π (actBlock S') := actBlock_grelabel _ _ _
  have hTA' : actBlock (grelabel (π.sumCongr 1) S') = mutateSeq ws (actBlock S) := by
    rw [← hws, actBlock_gmutateSeq]
  have hvT : IsStrictSource (actBlock (grelabel (π.sumCongr 1) S')) (v' ∘ π) := by
    rw [hTA]; exact hS'.act.relabel π
  have hadjT : adjugate (actBlock (grelabel (π.sumCongr 1) S')) ≠ 0 := by
    rw [hTA']
    exact (adjugate_mutateSeq_ne_zero_iff hv.skew ws).2
      ((kerDimOne_iff hv.skew hv.ker (hv.ne_zero hn)).1 hk)
  have hrB : ((⟨actBlock S, v⟩ : St (Fin n)).run ws).B = mutateSeq ws (actBlock S) :=
    run_B_eq_mutateSeq _ ws
  have hw : actBlock (grelabel (π.sumCongr 1) S') *ᵥ ((⟨actBlock S, v⟩ : St (Fin n)).run ws).v = 0 := by
    rw [hTA', ← hrB]; exact run_ker hv ws
  obtain ⟨a, b, ha, hb, hab⟩ := pos_ker_proportional hadjT hw hvT.ker (run_pos hv ws) hvT.pos
  have hva : IsStrictSource (actBlock S) (a • v) := (isStrictSource_smul_iff ha).2 hv
  -- the extended source and its run
  have hgood : Good isAct (⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)) := good_extV hS.skew hva.even hva.ker
  have hpos : ∀ i, isAct i → 0 < (⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)).v i := by
    intro i hi; rcases i with i | f
    · exact hva.pos i
    · exact (hi : False).elim
  have hnn : ∀ i, 0 ≤ (⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)).v i := by
    intro i; rcases i with i | f
    · exact le_of_lt (hva.pos i)
    · exact le_rfl
  have hb' : ∀ k, isAct k → SInc (⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)) k := by
    intro k hk'; rcases k with k | f
    · exact (sInc_extV_iff _ _ k).2 (hva.strict k)
    · exact (hk' : False).elim
  have hws' : ∀ k ∈ ws.map (Sum.inl : Fin n → Fin n ⊕ Fin m), isAct k := by
    intro k hkm; obtain ⟨i, -, rfl⟩ := List.mem_map.1 hkm; trivial
  have hrunA : (⟨actBlock S, a • v⟩ : St (Fin n)).run ws = ⟨actBlock (grelabel (π.sumCongr 1) S'),
      b • (v' ∘ π)⟩ := by
    have e : (⟨actBlock S, a • v⟩ : St (Fin n)) = (⟨actBlock S, v⟩ : St (Fin n)).smul a := rfl
    rw [e, St.run_smul]
    ext1
    · simp only [St.smul_B]; rw [hrB, hTA']
    · simp only [St.smul_v]; exact hab
  have hrun : (⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)).run (ws.map Sum.inl) =
      ⟨grelabel (π.sumCongr 1) S', extV (b • (v' ∘ π))⟩ := by
    rw [run_extV, hws, hrunA]
  have hstrict : ∀ k, isAct k →
      SInc ((⟨S, extV (a • v)⟩ : St (Fin n ⊕ Fin m)).run (ws.map Sum.inl)) k := by
    rw [hrun]
    intro k hk'; rcases k with k | f
    · exact (sInc_extV_iff _ _ k).2 (((isStrictSource_smul_iff hb).2 hvT).strict k)
    · exact (hk' : False).elim
  have hfin := strictSource_unique_state hgood hpos hnn hb' _ hws' hstrict
  rw [hrun] at hfin
  exact congrArg St.B hfin

/-! ### Computable layer -/

/-- Materialize an extended matrix (reindexed by `finSumFinEquiv`). -/
def matOfX (B : XMat n m) : Vector (Vector ℤ (n + m)) (n + m) :=
  Vector.ofFn fun a => Vector.ofFn fun b => B (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)

/-- Read a materialized extended matrix. -/
def ofVecX (a : Vector (Vector ℤ (n + m)) (n + m)) : XMat n m :=
  fun i j => (a.get (finSumFinEquiv i)).get (finSumFinEquiv j)

@[simp] theorem ofVecX_matOfX (B : XMat n m) : ofVecX (matOfX B) = B := by
  funext i j; simp only [ofVecX, matOfX, vget_ofFn, Equiv.symm_apply_apply]

/-- A materialized extended state: the whole matrix and the active vector. -/
structure XCSt (n m : ℕ) where
  /-- The matrix, reindexed by `finSumFinEquiv`. -/
  B : Vector (Vector ℤ (n + m)) (n + m)
  /-- The active vector. -/
  v : Vector ℤ n

/-- The matrix of a materialized extended state. -/
def XCSt.mat (c : XCSt n m) : XMat n m := ofVecX c.B
/-- The vector of a materialized extended state. -/
def XCSt.vec (c : XCSt n m) : Vec n := fun i => c.v.get i
/-- Materialize. -/
def XCSt.mk' (B : XMat n m) (v : Vec n) : XCSt n m := ⟨matOfX B, Vector.ofFn v⟩

@[simp] lemma XCSt.mat_mk' (B : XMat n m) (v : Vec n) : (XCSt.mk' B v).mat = B := ofVecX_matOfX B
@[simp] lemma XCSt.vec_mk' (B : XMat n m) (v : Vec n) : (XCSt.mk' B v).vec = v := by
  funext i; simp [XCSt.vec, XCSt.mk', vget_ofFn]

/-- Greedy descent on the active block; every active mutation is applied to the whole materialized
matrix (the frozen rows ride along). -/
def xdescend : ℕ → XCSt n m → XCSt n m
  | 0, c => c
  | f + 1, c => match firstDesc (⟨actBlock c.mat, c.vec⟩ : St (Fin n)) with
    | none => c
    | some k => xdescend f (XCSt.mk' (gmutate (Sum.inl k) c.mat) (transport (actBlock c.mat) c.vec k))

/-- The greedy descent word (specification). -/
def descWord : ℕ → St (Fin n) → List (Fin n)
  | 0, _ => []
  | f + 1, s => match firstDesc s with
    | none => []
    | some k => k :: descWord f (s.mut k)

theorem run_descWord : ∀ (f : ℕ) (s : St (Fin n)), s.run (descWord f s) = descend f s
  | 0, _ => rfl
  | f + 1, s => by
    simp only [descWord, descend]
    cases firstDesc s with
    | none => rfl
    | some k => rw [St.run_cons]; exact run_descWord f (s.mut k)

/-- **Specification of `xdescend`.** -/
theorem xdescend_spec : ∀ (f : ℕ) (B : XMat n m) (p : Vec n),
    (xdescend f (XCSt.mk' B p)).mat = gmutateSeq ((descWord f ⟨actBlock B, p⟩).map Sum.inl) B ∧
      (xdescend f (XCSt.mk' B p)).vec = (descend f ⟨actBlock B, p⟩).v
  | 0, B, p => by simp [xdescend, descWord, descend]
  | f + 1, B, p => by
    simp only [xdescend, XCSt.mat_mk', XCSt.vec_mk', descWord, descend]
    cases firstDesc (⟨actBlock B, p⟩ : St (Fin n)) with
    | none => simp
    | some k =>
      have ih := xdescend_spec f (gmutate (Sum.inl k) B) (transport (actBlock B) p k)
      rw [actBlock_gmutate] at ih
      rw [List.map_cons, gmutateSeq_cons]
      exact ih

/-- The source search with frozen rows, on a materialized input. -/
def kdSourceFrV (a : Vector (Vector ℤ (n + m)) (n + m)) : Option (XMat n m) :=
  let B := ofVecX a
  if GIsSkew B ∧ IsSkew (actBlock B) ∧ AllEven (actBlock B) then
    (posKer (actBlock B)).bind fun p =>
      let c := xdescend (∑ i, p i).toNat (XCSt.mk' B p)
      if IsStrictSource (actBlock c.mat) c.vec then some c.mat else none
  else none

/-- **Greedy kernel-vector descent with frozen rows**: the source of the class (whole matrix), or `none`. -/
def kdSourceFr (B : XMat n m) : Option (XMat n m) := kdSourceFrV (matOfX B)

/-- Membership in the class with frozen rows. -/
def kdMemFr (B : XMat n m) : Bool := (kdSourceFr B).isSome

/-- **Decision procedure** for `MutEquivFr` (frozen indices fixed). -/
def kdDecideFr (B B' : XMat n m) : Bool :=
  match kdSourceFr B, kdSourceFr B' with
  | some S, some S' => decide (∃ π : Equiv.Perm (Fin n), grelabel (π.sumCongr 1) S' = S)
  | _, _ => false

/-- Unfolding of `kdSourceFr`. -/
theorem kdSourceFr_eq_some {B S : XMat n m} :
    kdSourceFr B = some S ↔ GIsSkew B ∧ IsSkew (actBlock B) ∧ AllEven (actBlock B) ∧
      ∃ p, posKer (actBlock B) = some p ∧
        IsStrictSource (descend (∑ i, p i).toNat ⟨actBlock B, p⟩).B
          (descend (∑ i, p i).toNat ⟨actBlock B, p⟩).v ∧
        gmutateSeq ((descWord (∑ i, p i).toNat ⟨actBlock B, p⟩).map Sum.inl) B = S := by
  have hA : ∀ p : Vec n, actBlock (gmutateSeq ((descWord (∑ i, p i).toNat ⟨actBlock B, p⟩).map Sum.inl) B)
      = (descend (∑ i, p i).toNat ⟨actBlock B, p⟩).B := by
    intro p
    rw [actBlock_gmutateSeq, ← run_descWord, run_B_eq_mutateSeq]
  simp only [kdSourceFr, kdSourceFrV, ofVecX_matOfX]
  split_ifs with h
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨p, hp, hs⟩
      obtain ⟨e1, e2⟩ := xdescend_spec (∑ i, p i).toNat B p
      rw [e1, e2, hA] at hs
      split_ifs at hs with hstrict
      cases hs
      exact ⟨h.1, h.2.1, h.2.2, p, hp, hstrict, rfl⟩
    · rintro ⟨-, -, -, p, hp, hstrict, rfl⟩
      refine ⟨p, hp, ?_⟩
      obtain ⟨e1, e2⟩ := xdescend_spec (∑ i, p i).toNat B p
      rw [e1, e2, hA, if_pos hstrict]
  · simp only [false_iff]
    rintro ⟨h1, h2, h3, -⟩
    exact h ⟨h1, h2, h3⟩

/-! ### Soundness, completeness, main theorems -/

theorem kdSourceFr_sound {B S : XMat n m} (h : kdSourceFr B = some S) :
    ∃ v, IsStrictSourceFr S v ∧ KerDimOne (actBlock S) ∧ MutEquivFr S B := by
  obtain ⟨hskew, hA, heven, p, hp, hstrict, hS⟩ := kdSourceFr_eq_some.1 h
  subst hS
  set f := (∑ i, p i).toNat
  have hAS : actBlock (gmutateSeq ((descWord f ⟨actBlock B, p⟩).map Sum.inl) B) =
      (descend f ⟨actBlock B, p⟩).B := by
    rw [actBlock_gmutateSeq, ← run_descWord, run_B_eq_mutateSeq]
  have hsrc : kdSource (actBlock B) = some (descend f ⟨actBlock B, p⟩).B :=
    kdSource_eq_some.2 ⟨hA, heven, p, hp, hstrict, rfl⟩
  obtain ⟨-, -, hk, -⟩ := kdSource_sound hsrc
  refine ⟨(descend f ⟨actBlock B, p⟩).v, ⟨Tang.GIsSkew.gmutateSeq hskew _, by rw [hAS]; exact hstrict⟩,
    by rw [hAS]; exact hk, (descWord f ⟨actBlock B, p⟩).reverse, 1, ?_⟩
  rw [List.map_reverse, gmutateSeq_reverse]
  simp

theorem kdSourceFr_complete {B : XMat n m} (h : InKDFr B) : ∃ S, kdSourceFr B = some S := by
  obtain ⟨S₁, v₁, ks, hS₁, hk₁, hB⟩ := inKDFr_normal_form h
  have hBA : mutateSeq ks (actBlock S₁) = actBlock B := by rw [← hB, actBlock_gmutateSeq]
  have hmem : InKD (actBlock B) := ⟨actBlock S₁, v₁, hS₁.act, hk₁, ks, 1, by rw [hBA]; rfl⟩
  obtain ⟨SA, hSA⟩ := kdSource_complete hmem
  obtain ⟨hA, heven, p, hp, hstrict, -⟩ := kdSource_eq_some.1 hSA
  have hskew : GIsSkew B := by rw [← hB]; exact Tang.GIsSkew.gmutateSeq hS₁.skew _
  exact ⟨_, kdSourceFr_eq_some.2 ⟨hskew, hA, heven, p, hp, hstrict, rfl⟩⟩

/-- **Main theorem (membership, frozen rows).** -/
theorem kdMemFr_iff (B : XMat n m) : kdMemFr B = true ↔ InKDFr B := by
  simp only [kdMemFr, Option.isSome_iff_exists]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨v, hv, hk, hSB⟩ := kdSourceFr_sound hS
    exact ⟨S, v, hv, hk, hSB⟩
  · exact kdSourceFr_complete

theorem kdDecideFr_eq_true_iff (B B' : XMat n m) :
    kdDecideFr B B' = true ↔ ∃ S S', kdSourceFr B = some S ∧ kdSourceFr B' = some S' ∧
      ∃ π : Equiv.Perm (Fin n), grelabel (π.sumCongr 1) S' = S := by
  unfold kdDecideFr
  split
  · rename_i S S' h1 h2
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact ⟨S, S', h1, h2, h⟩
    · rintro ⟨T, T', e1, e2, h⟩
      rw [h1] at e1; rw [h2] at e2
      cases e1; cases e2; exact h
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨S, S', e1, e2, -⟩
    exact h S S' e1 e2

/-- **Main theorem (equivalence with frozen rows fixed).** Unconditional. -/
theorem kdDecideFr_iff (B B' : XMat n m) : kdDecideFr B B' = true ↔ InKDFr B ∧ MutEquivFr B B' := by
  rw [kdDecideFr_eq_true_iff]
  constructor
  · rintro ⟨S, S', h1, h2, π, hπ⟩
    obtain ⟨v, hv, hk, hSB⟩ := kdSourceFr_sound h1
    obtain ⟨-, -, -, hS'B'⟩ := kdSourceFr_sound h2
    have hSS' : MutEquivFr S S' := ⟨[], π, by rw [← hπ]; rfl⟩
    exact ⟨⟨S, v, hv, hk, hSB⟩, hSB.symm.trans (hSS'.trans hS'B')⟩
  · rintro ⟨hB, hBB'⟩
    obtain ⟨S, h1⟩ := kdSourceFr_complete hB
    obtain ⟨S', h2⟩ := kdSourceFr_complete (hB.of_mutEquivFr hBB')
    obtain ⟨v, hv, hk, hSB⟩ := kdSourceFr_sound h1
    obtain ⟨v', hv', -, hS'B'⟩ := kdSourceFr_sound h2
    obtain ⟨π, hπ⟩ := strictSourceFr_unique hv hk hv' (hSB.trans (hBB'.trans hS'B'.symm))
    exact ⟨S, S', h1, h2, π, hπ⟩

/-! ### Frozen indices permuted among themselves -/

/-- Mutation equivalence with frozen rows, where frozen indices may be permuted among themselves. -/
def MutEquivFrS (B B' : XMat n m) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)),
    gmutateSeq (ks.map Sum.inl) B = grelabel (π.sumCongr σ) B'

/-- Permute the frozen indices. -/
def frz (σ : Equiv.Perm (Fin m)) (B : XMat n m) : XMat n m := grelabel ((1 : Equiv.Perm (Fin n)).sumCongr σ) B

lemma grelabel_frz (π : Equiv.Perm (Fin n)) (σ : Equiv.Perm (Fin m)) (B : XMat n m) :
    grelabel (π.sumCongr 1) (frz σ B) = grelabel (π.sumCongr σ) B := by
  rw [frz, grelabel_grelabel]
  congr 1; ext x; rcases x with x | x <;> simp

lemma frz_frz_symm (σ : Equiv.Perm (Fin m)) (B : XMat n m) : frz σ.symm (frz σ B) = B := by
  rw [frz, frz, grelabel_grelabel]
  convert grelabel_one B using 2
  ext x; rcases x with x | x <;> simp

lemma actBlock_frz (σ : Equiv.Perm (Fin m)) (B : XMat n m) : actBlock (frz σ B) = actBlock B := by
  rw [frz, actBlock_grelabel]; rfl

lemma gmutateSeq_frz (σ : Equiv.Perm (Fin m)) (ks : List (Fin n)) (B : XMat n m) :
    gmutateSeq (ks.map Sum.inl) (frz σ B) = frz σ (gmutateSeq (ks.map Sum.inl) B) := by
  have e := grelabel_gmutateSeq ((1 : Equiv.Perm (Fin n)).sumCongr σ) (ks.map Sum.inl) B
  rw [map_inl_map_sumCongr, Equiv.Perm.coe_one, List.map_id] at e
  exact e.symm

lemma MutEquivFr.frz {B B' : XMat n m} (h : MutEquivFr B B') (σ : Equiv.Perm (Fin m)) :
    MutEquivFr (KDesc.frz σ B) (KDesc.frz σ B') := by
  obtain ⟨ks, π, h⟩ := h
  refine ⟨ks, π, ?_⟩
  rw [gmutateSeq_frz, h, grelabel_frz, KDesc.frz, grelabel_grelabel]
  congr 1; ext x; rcases x with x | x <;> simp

lemma mutEquivFrS_iff (B B' : XMat n m) : MutEquivFrS B B' ↔ ∃ σ, MutEquivFr B (frz σ B') := by
  constructor
  · rintro ⟨ks, π, σ, h⟩; exact ⟨σ, ks, π, by rw [grelabel_frz]; exact h⟩
  · rintro ⟨σ, ks, π, h⟩; exact ⟨ks, π, σ, by rw [h, grelabel_frz]⟩

lemma IsStrictSourceFr.frz {S : XMat n m} {v : Vec n} (h : IsStrictSourceFr S v) (σ : Equiv.Perm (Fin m)) :
    IsStrictSourceFr (KDesc.frz σ S) v := ⟨GIsSkew.grelabel h.skew _, by rw [actBlock_frz]; exact h.act⟩

lemma InKDFr.frz {B : XMat n m} (h : InKDFr B) (σ : Equiv.Perm (Fin m)) : InKDFr (KDesc.frz σ B) := by
  obtain ⟨S, v, hS, hk, hSB⟩ := h
  exact ⟨KDesc.frz σ S, v, hS.frz σ, by rw [actBlock_frz]; exact hk, hSB.frz σ⟩

/-- **Decision procedure** for `MutEquivFrS` (frozen indices permuted among themselves). -/
def kdDecideFrS (B B' : XMat n m) : Bool :=
  match kdSourceFr B, kdSourceFr B' with
  | some S, some S' =>
    decide (∃ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin m), grelabel (π.sumCongr σ) S' = S)
  | _, _ => false

/-- **Main theorem (equivalence, frozen indices permuted among themselves).** Unconditional. -/
theorem kdDecideFrS_iff (B B' : XMat n m) : kdDecideFrS B B' = true ↔ InKDFr B ∧ MutEquivFrS B B' := by
  have unfold_eq : kdDecideFrS B B' = true ↔ ∃ S S', kdSourceFr B = some S ∧ kdSourceFr B' = some S' ∧
      ∃ π : Equiv.Perm (Fin n), ∃ σ : Equiv.Perm (Fin m), grelabel (π.sumCongr σ) S' = S := by
    unfold kdDecideFrS
    split
    · rename_i S S' h1 h2
      simp only [decide_eq_true_eq]
      constructor
      · intro h; exact ⟨S, S', h1, h2, h⟩
      · rintro ⟨T, T', e1, e2, h⟩
        rw [h1] at e1; rw [h2] at e2
        cases e1; cases e2; exact h
    · rename_i h
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨S, S', e1, e2, -⟩
      exact h S S' e1 e2
  rw [unfold_eq, mutEquivFrS_iff]
  constructor
  · rintro ⟨S, S', h1, h2, π, σ, hπ⟩
    obtain ⟨v, hv, hk, hSB⟩ := kdSourceFr_sound h1
    obtain ⟨-, -, -, hS'B'⟩ := kdSourceFr_sound h2
    have hSS' : MutEquivFr S (frz σ S') := ⟨[], π, by rw [grelabel_frz, ← hπ]; rfl⟩
    exact ⟨⟨S, v, hv, hk, hSB⟩, σ, hSB.symm.trans (hSS'.trans (hS'B'.frz σ))⟩
  · rintro ⟨hB, σ, hBB'⟩
    obtain ⟨S, h1⟩ := kdSourceFr_complete hB
    have hB' : InKDFr B' := by
      have := (hB.of_mutEquivFr hBB').frz σ.symm
      rwa [frz_frz_symm] at this
    obtain ⟨S', h2⟩ := kdSourceFr_complete hB'
    obtain ⟨v, hv, hk, hSB⟩ := kdSourceFr_sound h1
    obtain ⟨v', hv', -, hS'B'⟩ := kdSourceFr_sound h2
    obtain ⟨π, hπ⟩ := strictSourceFr_unique hv hk (hv'.frz σ)
      (hSB.trans (hBB'.trans (hS'B'.frz σ).symm))
    exact ⟨S, S', h1, h2, π, σ, by rw [← grelabel_frz]; exact hπ⟩

end KDesc
