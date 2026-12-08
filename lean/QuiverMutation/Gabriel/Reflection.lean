import QuiverMutation.Gabriel.Basic

/-!
# BGP reflection functors: definitions and dimension vectors (GAB, part 1)

[BGP] I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and Gabriel's theorem*,
Uspekhi Mat. Nauk 28 (1973), no. 2, 19–33 (Russian Math. Surveys 28 (1973), no. 2, 17–32), §1.

Let `v` be a sink of the quiver `B` (no arrows out of `v`) and let `R` be the quiver obtained by reversing
all arrows at `v` (`IsSinkRefl v B R`; for skew `B` this is `mutate v B`). Then `v` is a source of `R`.

* `Sp hr V : Rep k R` (`F_v^+` of [BGP]): `(Sp V)_j = V_j` for `j ≠ v`, and `(Sp V)_v = ker hIn`, where
  `hIn : ⊕_{a : i → v} V_i → V_v` is the sum of the arrows into `v`;
* `Sm hr W : Rep k B` (`F_v^-` of [BGP]): `(Sm W)_j = W_j` for `j ≠ v`, and `(Sm W)_v = coker hOut`, where
  `hOut : W_v → ⊕_{a : v → j} W_j` collects the arrows out of `v`.

To avoid type-level case distinctions, `(Sp V)_j` is the submodule `spSub` of `V_j × ⊕ V_i` cut out by a
condition that mentions `j = v` only inside a proposition, and `(Sm W)_j` is a quotient of
`W_j × ⊕ W_j` by `smSub`.

Dimension vectors: `dimv_Sp` (`hIn` onto ⇒ `dim Sp V = s_v (dim V)`) and `dimv_Sm` (`hOut` injective ⇒
`dim Sm W = s_v (dim W)`), with `s_v x = x - (x, e_v) e_v` the simple reflection of the underlying graph
(`reflVec`).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

/-- `v` is a sink of `B` and `R` is obtained from `B` by reversing the arrows at `v`. -/
structure IsSinkRefl (v : Fin n) (B R : Mat n) : Prop where
  sinkB : ∀ j, (B v j).toNat = 0
  srcR : ∀ j, (R j v).toNat = 0
  outR : ∀ j, (R v j).toNat = (B j v).toNat
  same : ∀ i j, i ≠ v → j ≠ v → (R i j).toNat = (B i j).toNat

/-- The simple reflection at a sink `v` on dimension vectors: `x_v ↦ Σ_{a : i → v} x_i - x_v`. -/
def reflVec (B : Mat n) (v : Fin n) (x : Vec n) : Vec n :=
  Function.update x v (∑ i, ((B i v).toNat : ℤ) * x i - x v)

lemma reflVec_ne (B : Mat n) {v j : Fin n} (h : j ≠ v) (x : Vec n) : reflVec B v x j = x j :=
  Function.update_of_ne h _ _

lemma reflVec_self (B : Mat n) (v : Fin n) (x : Vec n) :
    reflVec B v x v = ∑ i, ((B i v).toNat : ℤ) * x i - x v :=
  Function.update_self _ _ _

/-- `reflVec` is an involution at a sink (no loops at `v`). -/
lemma reflVec_reflVec (B : Mat n) {v : Fin n} (hv : (B v v).toNat = 0) (x : Vec n) :
    reflVec B v (reflVec B v x) = x := by
  funext j
  by_cases hj : j = v
  · subst hj
    rw [reflVec_self, reflVec_self]
    have : ∀ i, ((B i j).toNat : ℤ) * reflVec B j x i = ((B i j).toNat : ℤ) * x i := fun i => by
      by_cases hi : i = j
      · subst hi; rw [hv]; simp
      · rw [reflVec_ne B hi]
    simp only [this]
    ring
  · rw [reflVec_ne B hj, reflVec_ne B hj]

section Defs

variable {B R : Mat n} {v : Fin n}

/-- The arrows into `v`. -/
abbrev InArr (B : Mat n) (v : Fin n) := (i : Fin n) × Fin (B i v).toNat

/-- The arrows out of `v`. -/
abbrev OutArr (R : Mat n) (v : Fin n) := (j : Fin n) × Fin (R v j).toNat

variable (v) in
/-- `⊕_{a : i → v} V_i`. -/
abbrev inSp (V : Rep k B) := (q : InArr B v) → V.V q.1

variable (v) in
/-- `⊕_{a : v → j} W_j`. -/
abbrev outSp (W : Rep k R) := (q : OutArr R v) → W.V q.1

variable (v) in
/-- The sum of the arrows into `v`. -/
def hIn (V : Rep k B) : inSp v V →ₗ[k] V.V v :=
  ∑ q : InArr B v, V.arr q.1 v q.2 ∘ₗ LinearMap.proj q

lemma hIn_apply (V : Rep k B) (x : inSp v V) : hIn v V x = ∑ q : InArr B v, V.arr q.1 v q.2 (x q) := by
  simp [hIn]

variable (v) in
/-- The arrows out of `v`, collected. -/
def hOut (W : Rep k R) : W.V v →ₗ[k] outSp v W := LinearMap.pi fun q => W.arr v q.1 q.2

@[simp] lemma hOut_apply (W : Rep k R) (w : W.V v) (q : OutArr R v) :
    hOut v W w q = W.arr v q.1 q.2 w := rfl

/-! ### `F_v^+` -/

variable (v) in
/-- The vertex spaces of `Sp V`: `V_j` for `j ≠ v` and `ker hIn` at `v`, inside `V_j × ⊕ V_i`. -/
def spSub (V : Rep k B) (j : Fin n) : Submodule k (V.V j × inSp v V) where
  carrier := {p | (j = v → p.1 = 0 ∧ ∀ h : j = v, hIn v V p.2 = 0) ∧ (j ≠ v → p.2 = 0)}
  add_mem' := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only at ha ha' hb hb'
    refine ⟨fun h => ⟨?_, fun _ => ?_⟩, fun h => ?_⟩
    · simp [(ha h).1, (hb h).1]
    · simp [map_add, (ha h).2 h, (hb h).2 h]
    · simp [ha' h, hb' h]
  zero_mem' := by
    refine ⟨fun h => ⟨rfl, fun _ => ?_⟩, fun _ => rfl⟩
    simp
  smul_mem' := by
    rintro c ⟨a1, a2⟩ ⟨ha, ha'⟩
    simp only at ha ha'
    refine ⟨fun h => ⟨?_, fun _ => ?_⟩, fun h => ?_⟩
    · simp [(ha h).1]
    · simp [map_smul, (ha h).2 h]
    · simp [ha' h]

lemma mem_spSub (V : Rep k B) (j : Fin n) (p : V.V j × inSp v V) :
    p ∈ spSub v V j ↔ (j = v → p.1 = 0 ∧ ∀ h : j = v, hIn v V p.2 = 0) ∧ (j ≠ v → p.2 = 0) :=
  Iff.rfl

lemma mem_spSub_self (V : Rep k B) (p : V.V v × inSp v V) :
    p ∈ spSub v V v ↔ p.1 = 0 ∧ hIn v V p.2 = 0 := by
  rw [mem_spSub]
  exact ⟨fun h => ⟨(h.1 rfl).1, (h.1 rfl).2 rfl⟩, fun h => ⟨fun _ => ⟨h.1, fun _ => h.2⟩,
    fun h' => absurd rfl h'⟩⟩

lemma mem_spSub_ne (V : Rep k B) {j : Fin n} (hj : j ≠ v) (p : V.V j × inSp v V) :
    p ∈ spSub v V j ↔ p.2 = 0 := by
  rw [mem_spSub]
  exact ⟨fun h => h.2 hj, fun h => ⟨fun h' => absurd h' hj, fun _ => h⟩⟩

/-- The ambient maps of the arrows of `Sp V`. -/
def spArr (hr : IsSinkRefl v B R) (V : Rep k B) (i j : Fin n) (a : Fin (R i j).toNat) :
    V.V i × inSp v V →ₗ[k] V.V j × inSp v V :=
  if hi : i = v then
    if hj : j = v then 0
    else LinearMap.inl k _ _ ∘ₗ
      (LinearMap.proj (⟨j, Fin.cast (by rw [hi]; exact hr.outR j) a⟩ : InArr B v) :
        inSp v V →ₗ[k] V.V j) ∘ₗ LinearMap.snd k _ _
  else if hj : j = v then 0
  else LinearMap.inl k _ _ ∘ₗ V.arr i j (Fin.cast (hr.same i j hi hj) a) ∘ₗ LinearMap.fst k _ _

lemma spArr_mem (hr : IsSinkRefl v B R) (V : Rep k B) (i j : Fin n) (a : Fin (R i j).toNat)
    (p : V.V i × inSp v V) : spArr hr V i j a p ∈ spSub v V j := by
  unfold spArr
  split_ifs with hi hj hj
  · exact Submodule.zero_mem _
  · rw [mem_spSub_ne V hj]; rfl
  · exact Submodule.zero_mem _
  · rw [mem_spSub_ne V hj]; rfl

variable (hr : IsSinkRefl v B R)

/-- **The reflection functor `F_v^+`** on objects. -/
abbrev Sp (V : Rep k B) : Rep k R where
  V j := spSub v V j
  arr i j a := (spArr hr V i j a).restrict fun p _ => spArr_mem hr V i j a p

/-! ### `F_v^-` -/

variable (v) in
/-- The relations defining `Sm W`: at `v` the image of `hOut`, elsewhere the second factor. -/
def smSub (W : Rep k R) (j : Fin n) : Submodule k (W.V j × outSp v W) where
  carrier := {p | (j = v → p.2 ∈ LinearMap.range (hOut v W)) ∧ (j ≠ v → p.1 = 0)}
  add_mem' := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨ha, ha'⟩ ⟨hb, hb'⟩
    simp only at ha ha' hb hb'
    refine ⟨fun h => Submodule.add_mem _ (ha h) (hb h), fun h => ?_⟩
    simp [ha' h, hb' h]
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  smul_mem' := by
    rintro c ⟨a1, a2⟩ ⟨ha, ha'⟩
    simp only at ha ha'
    refine ⟨fun h => Submodule.smul_mem _ c (ha h), fun h => ?_⟩
    simp [ha' h]

lemma mem_smSub_self (W : Rep k R) (p : W.V v × outSp v W) :
    p ∈ smSub v W v ↔ p.2 ∈ LinearMap.range (hOut v W) :=
  ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩⟩

lemma mem_smSub_ne (W : Rep k R) {j : Fin n} (hj : j ≠ v) (p : W.V j × outSp v W) :
    p ∈ smSub v W j ↔ p.1 = 0 :=
  ⟨fun h => h.2 hj, fun h => ⟨fun h' => absurd h' hj, fun _ => h⟩⟩

omit hr in
lemma arrCast_in (hr : IsSinkRefl v B R) {i j : Fin n} (hj : j = v) :
    (B i j).toNat = (R v i).toNat := by rw [hj]; exact (hr.outR i).symm

/-- The ambient maps of the arrows of `Sm W`. -/
def smArr (W : Rep k R) (i j : Fin n) (a : Fin (B i j).toNat) :
    W.V i × outSp v W →ₗ[k] W.V j × outSp v W :=
  if hj : j = v then
    if hi : i = v then 0
    else LinearMap.inr k _ _ ∘ₗ
      LinearMap.single k (fun q : OutArr R v => W.V q.1) ⟨i, Fin.cast (arrCast_in hr hj) a⟩ ∘ₗ
        LinearMap.fst k _ _
  else if hi : i = v then 0
  else LinearMap.inl k _ _ ∘ₗ W.arr i j (Fin.cast (hr.same i j hi hj).symm a) ∘ₗ LinearMap.fst k _ _

lemma smArr_le (W : Rep k R) (i j : Fin n) (a : Fin (B i j).toNat) :
    smSub v W i ≤ (smSub v W j).comap (smArr hr W i j a) := by
  intro p hp
  rw [Submodule.mem_comap]
  unfold smArr
  split_ifs with hj hi hi
  · exact Submodule.zero_mem _
  · subst hj
    rw [mem_smSub_ne W hi] at hp
    rw [mem_smSub_self]
    simp [hp]
  · exact Submodule.zero_mem _
  · rw [mem_smSub_ne W hi] at hp
    rw [mem_smSub_ne W hj]
    simp [hp]

/-- **The reflection functor `F_v^-`** on objects. -/
abbrev Sm (W : Rep k R) : Rep k B where
  V j := (W.V j × outSp v W) ⧸ smSub v W j
  arr i j a := Submodule.mapQ _ _ (smArr hr W i j a) (smArr_le hr W i j a)

end Defs

/-! ### Dimension vectors -/

section Dims

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

lemma finrank_inSp (V : Rep k B) :
    (finrank k (inSp v V) : ℤ) = ∑ i, ((B i v).toNat : ℤ) * V.dimv i := by
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ _a : Fin (B i v).toNat, (finrank k (V.V i) : ℤ)
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

lemma finrank_outSp (W : Rep k R) :
    (finrank k (outSp v W) : ℤ) = ∑ j, ((R v j).toNat : ℤ) * W.dimv j := by
  rw [Module.finrank_pi_fintype, Fintype.sum_sigma]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  trans ∑ _a : Fin (R v i).toNat, (finrank k (W.V i) : ℤ)
  · rfl
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl

/-- `(Sp V)_j ≅ V_j` for `j ≠ v`. -/
def spEquivNe (V : Rep k B) {j : Fin n} (hj : j ≠ v) : (Sp hr V).V j ≃ₗ[k] V.V j where
  toFun p := (p : V.V j × inSp v V).1
  invFun x := ⟨(x, 0), (mem_spSub_ne V hj _).2 rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    rw [mem_spSub_ne V hj] at hp
    simp only at hp
    subst hp
    rfl
  right_inv _ := rfl

/-- `(Sp V)_v ≅ ker hIn`. -/
def spEquivSelf (V : Rep k B) : (Sp hr V).V v ≃ₗ[k] LinearMap.ker (hIn v V) where
  toFun p := ⟨(p : V.V v × inSp v V).2, ((mem_spSub_self V _).1 p.2).2⟩
  invFun x := ⟨(0, x), (mem_spSub_self V _).2 ⟨rfl, x.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    have := ((mem_spSub_self V _).1 hp).1
    simp only at this
    subst this
    rfl
  right_inv _ := rfl

lemma dimv_Sp_ne (V : Rep k B) {j : Fin n} (hj : j ≠ v) : (Sp hr V).dimv j = V.dimv j := by
  simp only [Rep.dimv, (spEquivNe hr V hj).finrank_eq]

lemma dimv_Sp_self (V : Rep k B) :
    (Sp hr V).dimv v + finrank k (LinearMap.range (hIn v V)) = ∑ i, ((B i v).toNat : ℤ) * V.dimv i := by
  rw [← finrank_inSp, ← LinearMap.finrank_range_add_finrank_ker (hIn v V)]
  simp only [Rep.dimv, (spEquivSelf hr V).finrank_eq]
  push_cast; ring

/-- **Dimension vector of `F_v^+ V`** when `hIn` is onto: the simple reflection `s_v`. -/
theorem dimv_Sp (V : Rep k B) (hs : Function.Surjective (hIn v V)) :
    (Sp hr V).dimv = reflVec B v V.dimv := by
  funext j
  by_cases hj : j = v
  · subst hj
    have h := dimv_Sp_self hr V
    rw [LinearMap.range_eq_top.2 hs, finrank_top] at h
    rw [reflVec_self]
    simp only [Rep.dimv] at h ⊢
    linarith
  · rw [dimv_Sp_ne hr V hj, reflVec_ne B hj]

/-- `(Sm W)_j ≅ W_j` for `j ≠ v`. -/
noncomputable def smEquivNe (W : Rep k R) {j : Fin n} (hj : j ≠ v) : (Sm hr W).V j ≃ₗ[k] W.V j :=
  (Submodule.quotEquivOfEq _ _ (by
    ext p
    rw [mem_smSub_ne W hj, LinearMap.mem_ker]
    rfl)).trans
    (LinearMap.quotKerEquivOfSurjective (LinearMap.fst k (W.V j) (outSp v W))
      fun x => ⟨(x, 0), rfl⟩)

@[simp] lemma smEquivNe_mk (W : Rep k R) {j : Fin n} (hj : j ≠ v) (p : W.V j × outSp v W) :
    smEquivNe hr W hj (Submodule.Quotient.mk p) = p.1 := rfl

/-- `(Sm W)_v ≅ coker hOut`. -/
noncomputable def smEquivSelf (W : Rep k R) :
    (Sm hr W).V v ≃ₗ[k] outSp v W ⧸ LinearMap.range (hOut v W) :=
  (Submodule.quotEquivOfEq _ _ (by
    ext p
    rw [mem_smSub_self, LinearMap.mem_ker]
    change _ ↔ Submodule.Quotient.mk p.2 = (0 : outSp v W ⧸ LinearMap.range (hOut v W))
    rw [Submodule.Quotient.mk_eq_zero])).trans
    (LinearMap.quotKerEquivOfSurjective ((LinearMap.range (hOut v W)).mkQ ∘ₗ LinearMap.snd k _ _)
      fun y => by
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ y
        exact ⟨(0, z), rfl⟩)

lemma dimv_Sm_ne (W : Rep k R) {j : Fin n} (hj : j ≠ v) : (Sm hr W).dimv j = W.dimv j := by
  simp only [Rep.dimv, (smEquivNe hr W hj).finrank_eq]

lemma dimv_Sm_self (W : Rep k R) :
    (Sm hr W).dimv v + finrank k (LinearMap.range (hOut v W)) = ∑ j, ((R v j).toNat : ℤ) * W.dimv j := by
  rw [← finrank_outSp]
  simp only [Rep.dimv, (smEquivSelf hr W).finrank_eq]
  have := Submodule.finrank_quotient_add_finrank (LinearMap.range (hOut v W))
  push_cast
  rw [← this]
  push_cast; ring

omit hr in
lemma sum_outR (hr : IsSinkRefl v B R) (x : Vec n) :
    ∑ j, ((R v j).toNat : ℤ) * x j = ∑ j, ((B j v).toNat : ℤ) * x j := by
  simp only [hr.outR]

/-- **Dimension vector of `F_v^- W`** when `hOut` is injective: the simple reflection `s_v`. -/
theorem dimv_Sm (W : Rep k R) (hi : Function.Injective (hOut v W)) :
    (Sm hr W).dimv = reflVec B v W.dimv := by
  funext j
  by_cases hj : j = v
  · subst hj
    have h := dimv_Sm_self hr W
    rw [LinearMap.finrank_range_of_inj hi, sum_outR hr] at h
    rw [reflVec_self]
    simp only [Rep.dimv] at h ⊢
    linarith
  · rw [dimv_Sm_ne hr W hj, reflVec_ne B hj]

end Dims

end QuiverMutation.Gabriel
