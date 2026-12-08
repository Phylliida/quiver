import QuiverMutation.Gabriel.ReflMorph

/-!
# `F^- F^+ ≅ id` and `F^+ F^- ≅ id` off the simple at `v` (GAB, part 1)

[BGP, Thm 1.1]. For `IsSinkRefl v B R`:
* the counit `smsp V : F^- F^+ V → V`, an isomorphism when `hIn` is onto (`smspIso`);
* the unit `spsm W : W → F^+ F^- W`, an isomorphism when `hOut` is injective (`spsmIso`);
* `hOut (F^+ V)` is always injective (`hOut_Sp_injective`), `hIn (F^- W)` always onto
  (`hIn_Sm_surjective`).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-! ### Unfolding the arrows -/

lemma spArr_v_ne (V : Rep k B) {j : Fin n} (hj : j ≠ v) (a : Fin (R v j).toNat)
    (p : V.V v × inSp v V) : spArr hr V v j a p = (p.2 ⟨j, Fin.cast (hr.outR j) a⟩, 0) := by
  unfold spArr
  rw [dif_pos rfl, dif_neg hj]
  rfl

lemma spArr_ne_ne (V : Rep k B) {i j : Fin n} (hi : i ≠ v) (hj : j ≠ v) (a : Fin (R i j).toNat)
    (p : V.V i × inSp v V) :
    spArr hr V i j a p = (V.arr i j (Fin.cast (hr.same i j hi hj) a) p.1, 0) := by
  unfold spArr
  rw [dif_neg hi, dif_neg hj]
  rfl

lemma smArr_ne_v (W : Rep k R) {i : Fin n} (hi : i ≠ v) (a : Fin (B i v).toNat)
    (p : W.V i × outSp v W) :
    smArr hr W i v a p = (0, Pi.single (arrEquiv hr ⟨i, a⟩) p.1) := by
  unfold smArr
  rw [dif_pos rfl, dif_neg hi]
  rfl

lemma smArr_ne_ne (W : Rep k R) {i j : Fin n} (hi : i ≠ v) (hj : j ≠ v) (a : Fin (B i j).toNat)
    (p : W.V i × outSp v W) :
    smArr hr W i j a p = (W.arr i j (Fin.cast (hr.same i j hi hj).symm a) p.1, 0) := by
  unfold smArr
  rw [dif_neg hj, dif_neg hi]
  rfl

lemma hIn_single (V : Rep k B) (q : InArr B v) (x : V.V q.1) :
    hIn v V (Pi.single q x) = V.arr q.1 v q.2 x := by
  rw [hIn_apply, Finset.sum_eq_single q]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero]
  · intro h; exact absurd (Finset.mem_univ q) h

/-! ### `hOut (F^+ V)` is injective, `hIn (F^- W)` is onto -/

theorem hOut_Sp_injective (V : Rep k B) : Function.Injective (hOut v (Sp hr V)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  obtain ⟨⟨x, y⟩, hzm⟩ := z
  have hx := ((mem_spSub_self V _).1 hzm).1
  simp only at hx
  subst hx
  have hy : y = 0 := by
    funext q
    have := congrArg (fun F : outSp v (Sp hr V) => (F (arrEquiv hr q)).1.1) hz
    simp only [hOut_apply, arrEquiv_fst] at this
    change (spArr hr V v q.1 _ (0, y)).1 = 0 at this
    rw [spArr_v_ne hr V (InArr.ne hr q)] at this
    exact this
  subst hy
  rfl

theorem hIn_Sm_surjective (W : Rep k R) : Function.Surjective (hIn v (Sm hr W)) := by
  intro p
  obtain ⟨⟨w, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
  refine ⟨fun q => Submodule.Quotient.mk (y (arrEquiv hr q), 0), ?_⟩
  rw [hIn_apply]
  have e1 : ∀ q : InArr B v, (Sm hr W).arr q.1 v q.2 (Submodule.Quotient.mk (y (arrEquiv hr q), 0)) =
      ((smSub v W v).mkQ ∘ₗ LinearMap.inr k _ _) (Pi.single (arrEquiv hr q) (y (arrEquiv hr q))) :=
    fun q => by
      change Submodule.Quotient.mk (smArr hr W q.1 v q.2 _) = _
      rw [smArr_ne_v hr W (InArr.ne hr q)]
      rfl
  simp only [e1]
  rw [← map_sum, Equiv.sum_comp (arrEquiv hr) (fun r => Pi.single r (y r)), Finset.univ_sum_single]
  change Submodule.Quotient.mk (0, y) = Submodule.Quotient.mk (w, y)
  rw [Submodule.Quotient.eq, mem_smSub_self]
  simp

/-! ### The counit `F^- F^+ V → V` -/

section Counit

variable (V : Rep k B)

/-- First components: `⊕_{v → i} (F^+V)_i → ⊕_{i → v} V_i`. -/
def rho : outSp v (Sp hr V) →ₗ[k] inSp v V :=
  LinearMap.pi fun q => LinearMap.fst k _ _ ∘ₗ (spSub v V q.1).subtype ∘ₗ
    (LinearMap.proj (arrEquiv hr q) : outSp v (Sp hr V) →ₗ[k] (Sp hr V).V q.1)

@[simp] lemma rho_apply (y : outSp v (Sp hr V)) (q : InArr B v) :
    rho hr V y q = (y (arrEquiv hr q)).1.1 := rfl

/-- The ambient counit map `(F^+V)_j × ⊕ (F^+V)_i → V_j`. -/
def phi (j : Fin n) : (Sp hr V).V j × outSp v (Sp hr V) →ₗ[k] V.V j :=
  LinearMap.fst k _ _ ∘ₗ (spSub v V j).subtype ∘ₗ LinearMap.fst k _ _ +
    (Pi.single (M := fun j => outSp v (Sp hr V) →ₗ[k] V.V j) v (hIn v V ∘ₗ rho hr V) j) ∘ₗ
      LinearMap.snd k _ _

lemma phi_ne {j : Fin n} (hj : j ≠ v) (p : (Sp hr V).V j × outSp v (Sp hr V)) :
    phi hr V j p = p.1.1.1 := by
  simp [phi, Pi.single_eq_of_ne hj]

lemma phi_self (p : (Sp hr V).V v × outSp v (Sp hr V)) :
    phi hr V v p = hIn v V (rho hr V p.2) := by
  have h0 := ((mem_spSub_self V _).1 p.1.2).1
  simp [phi, h0]

lemma rho_hOut (z : (Sp hr V).V v) : rho hr V (hOut v (Sp hr V) z) = z.1.2 := by
  funext q
  rw [rho_apply, hOut_apply]
  change (spArr hr V v q.1 _ z.1).1 = _
  rw [spArr_v_ne hr V (InArr.ne hr q)]
  rfl

lemma phi_le (j : Fin n) : smSub v (Sp hr V) j ≤ LinearMap.ker (phi hr V j) := by
  rintro ⟨p, y⟩ hp
  rw [LinearMap.mem_ker]
  by_cases hj : j = v
  · subst hj
    rw [mem_smSub_self] at hp
    obtain ⟨z, hz⟩ := hp
    rw [phi_self]
    simp only at hz ⊢
    rw [← hz, rho_hOut]
    exact ((mem_spSub_self V _).1 z.2).2
  · rw [mem_smSub_ne _ hj] at hp
    simp only at hp
    rw [phi_ne hr V hj, hp]
    rfl

lemma rho_single (r : OutArr R v) (p : (Sp hr V).V r.1) :
    rho hr V (Pi.single r p) = Pi.single ((arrEquiv hr).symm r) p.1.1 := by
  funext q
  rw [rho_apply]
  by_cases hq : q = (arrEquiv hr).symm r
  · subst hq
    show (Pi.single (M := fun r : OutArr R v => (Sp hr V).V r.1) r p r).1.1 =
      Pi.single (M := fun q : InArr B v => V.V q.1) ((arrEquiv hr).symm r) p.1.1 ((arrEquiv hr).symm r)
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hq' : arrEquiv hr q ≠ r := fun h => hq (by rw [← h, Equiv.symm_apply_apply])
    rw [Pi.single_eq_of_ne hq', Pi.single_eq_of_ne hq]
    rfl

/-- **The counit `F_v^- F_v^+ V → V`.** -/
def smsp : HomSp (Sm hr (Sp hr V)) V :=
  HomSp.mk' (fun j => (smSub v (Sp hr V) j).liftQ (phi hr V j) (phi_le hr V j)) fun i j a p => by
    obtain ⟨⟨p, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    change V.arr i j a (phi hr V i (p, y)) = phi hr V j (smArr hr (Sp hr V) i j a (p, y))
    by_cases hi : i = v
    · subst hi; exact (B_out_elim hr a).elim
    by_cases hj : j = v
    · subst hj
      rw [smArr_ne_v hr _ hi, phi_self, phi_ne hr V hi]
      simp only
      rw [rho_single, hIn_single]
      rfl
    · rw [smArr_ne_ne hr _ hi hj, phi_ne hr V hi, phi_ne hr V hj]
      simp only
      change _ = (spArr hr V i j _ p.1).1
      rw [spArr_ne_ne hr V hi hj]
      rfl

@[simp] lemma smsp_mk (j : Fin n) (p : (Sp hr V).V j × outSp v (Sp hr V)) :
    (smsp hr V).1 j (Submodule.Quotient.mk p) = phi hr V j p := rfl

lemma smsp_surjective (hs : Function.Surjective (hIn v V)) (j : Fin n) :
    Function.Surjective ((smsp hr V).1 j) := by
  intro x
  by_cases hj : j = v
  · subst hj
    obtain ⟨e, rfl⟩ := hs x
    let y : outSp j (Sp hr V) := fun r =>
      ⟨(e ((arrEquiv hr).symm r), 0), (mem_spSub_ne V (OutArr.ne hr r) _).2 rfl⟩
    refine ⟨Submodule.Quotient.mk (0, y), ?_⟩
    rw [smsp_mk, phi_self]
    rfl
  · refine ⟨Submodule.Quotient.mk (⟨(x, 0), (mem_spSub_ne V hj _).2 rfl⟩, 0), ?_⟩
    rw [smsp_mk, phi_ne hr V hj]

lemma dimv_smsp (hs : Function.Surjective (hIn v V)) : (Sm hr (Sp hr V)).dimv = V.dimv := by
  rw [dimv_Sm hr _ (hOut_Sp_injective hr V), dimv_Sp hr V hs,
    reflVec_reflVec B (hr.sinkB v)]

/-- A morphism that is bijective at every vertex is an isomorphism. -/
noncomputable def RepIso.ofBij {B0 : Mat n} {X Y : Rep k B0} (f : HomSp X Y)
    (hf : ∀ i, Function.Bijective (f.1 i)) : RepIso X Y where
  e i := LinearEquiv.ofBijective (f.1 i) (hf i)
  comm i j a x := HomSp.comm f i j a x

@[simp] lemma RepIso.ofBij_e {B0 : Mat n} {X Y : Rep k B0} (f : HomSp X Y) (hf) (i : Fin n)
    (x : X.V i) : (RepIso.ofBij f hf).e i x = f.1 i x := rfl

lemma bij_of_surj_dimv {B0 : Mat n} {X Y : Rep k B0} (f : HomSp X Y)
    (hf : ∀ i, Function.Surjective (f.1 i)) (hd : X.dimv = Y.dimv) (i : Fin n) :
    Function.Bijective (f.1 i) := by
  have h : finrank k (X.V i) = finrank k (Y.V i) := by
    have := congrFun hd i
    simp only [Rep.dimv, Nat.cast_inj] at this
    exact this
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).2 (hf i), hf i⟩

lemma bij_of_inj_dimv {B0 : Mat n} {X Y : Rep k B0} (f : HomSp X Y)
    (hf : ∀ i, Function.Injective (f.1 i)) (hd : X.dimv = Y.dimv) (i : Fin n) :
    Function.Bijective (f.1 i) := by
  have h : finrank k (X.V i) = finrank k (Y.V i) := by
    have := congrFun hd i
    simp only [Rep.dimv, Nat.cast_inj] at this
    exact this
  exact ⟨hf i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 (hf i)⟩

/-- **[BGP, Thm 1.1(2)]**: if `hIn` is onto, `F_v^- F_v^+ V ≅ V`. -/
noncomputable def smspIso (hs : Function.Surjective (hIn v V)) : RepIso (Sm hr (Sp hr V)) V :=
  RepIso.ofBij (smsp hr V) (bij_of_surj_dimv _ (smsp_surjective hr V hs) (dimv_smsp hr V hs))

end Counit

/-! ### The unit `W → F^+ F^- W` -/

section Unit

variable (W : Rep k R)

/-- `w ↦ ([a(w), 0])_{a : v → i}`. -/
def zeta : W.V v →ₗ[k] inSp v (Sm hr W) :=
  LinearMap.pi fun q => (smSub v W q.1).mkQ ∘ₗ LinearMap.inl k _ _ ∘ₗ
    W.arr v q.1 (arrEquiv hr q).2

@[simp] lemma zeta_apply (w : W.V v) (q : InArr B v) :
    zeta hr W w q = Submodule.Quotient.mk (W.arr v q.1 (arrEquiv hr q).2 w, 0) := rfl

/-- The ambient unit map `W_j → (F^-W)_j × ⊕ (F^-W)_i`. -/
def psi (j : Fin n) : W.V j →ₗ[k] (Sm hr W).V j × inSp v (Sm hr W) :=
  LinearMap.prod ((smSub v W j).mkQ ∘ₗ LinearMap.inl k _ _)
    (Pi.single (M := fun j => W.V j →ₗ[k] inSp v (Sm hr W)) v (zeta hr W) j)

lemma psi_ne {j : Fin n} (hj : j ≠ v) (w : W.V j) :
    psi hr W j w = (Submodule.Quotient.mk (w, 0), 0) := by
  simp [psi, Pi.single_eq_of_ne hj]

lemma psi_self (w : W.V v) : psi hr W v w = (0, zeta hr W w) := by
  refine Prod.ext ?_ ?_
  · change Submodule.Quotient.mk (w, 0) = (0 : (Sm hr W).V v)
    rw [Submodule.Quotient.mk_eq_zero, mem_smSub_self]
    exact Submodule.zero_mem _
  · change (Pi.single (M := fun j => W.V j →ₗ[k] inSp v (Sm hr W)) v (zeta hr W) v) w = _
    rw [Pi.single_eq_same]

lemma hIn_zeta (w : W.V v) : hIn v (Sm hr W) (zeta hr W w) = 0 := by
  rw [hIn_apply]
  have e1 : ∀ q : InArr B v, (Sm hr W).arr q.1 v q.2 (zeta hr W w q) =
      ((smSub v W v).mkQ ∘ₗ LinearMap.inr k _ _)
        (Pi.single (arrEquiv hr q) (hOut v W w (arrEquiv hr q))) := fun q => by
    change Submodule.Quotient.mk (smArr hr W q.1 v q.2 _) = _
    rw [smArr_ne_v hr W (InArr.ne hr q)]
    rfl
  simp only [e1]
  rw [← map_sum, Equiv.sum_comp (arrEquiv hr) (fun r => Pi.single r (hOut v W w r)),
    Finset.univ_sum_single]
  change Submodule.Quotient.mk (0, hOut v W w) = 0
  rw [Submodule.Quotient.mk_eq_zero, mem_smSub_self]
  exact LinearMap.mem_range_self _ _

lemma psi_mem (j : Fin n) (w : W.V j) : psi hr W j w ∈ spSub v (Sm hr W) j := by
  by_cases hj : j = v
  · subst hj
    rw [psi_self, mem_spSub_self]
    exact ⟨rfl, hIn_zeta hr W w⟩
  · rw [psi_ne hr W hj, mem_spSub_ne _ hj]

/-- **The unit `W → F_v^+ F_v^- W`.** -/
def spsm : HomSp W (Sp hr (Sm hr W)) :=
  HomSp.mk' (fun j => LinearMap.codRestrict _ (psi hr W j) (psi_mem hr W j)) fun i j a w => by
    apply Subtype.ext
    change spArr hr (Sm hr W) i j a (psi hr W i w) = psi hr W j (W.arr i j a w)
    by_cases hj : j = v
    · subst hj; exact (R_in_elim hr a).elim
    by_cases hi : i = v
    · subst hi
      rw [psi_self, spArr_v_ne hr _ hj, psi_ne hr W hj]
      rfl
    · rw [psi_ne hr W hi, spArr_ne_ne hr _ hi hj, psi_ne hr W hj]
      simp only
      change (Submodule.Quotient.mk (smArr hr W i j _ (w, 0)), (0 : inSp v (Sm hr W))) = _
      rw [smArr_ne_ne hr W hi hj]
      rfl

@[simp] lemma spsm_apply (j : Fin n) (w : W.V j) :
    ((spsm hr W).1 j w).1 = psi hr W j w := rfl

lemma spsm_injective (hi : Function.Injective (hOut v W)) (j : Fin n) :
    Function.Injective ((spsm hr W).1 j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hw' : psi hr W j w = 0 := congrArg Subtype.val hw
  by_cases hj : j = v
  · subst hj
    rw [psi_self] at hw'
    have hz : zeta hr W w = 0 := congrArg Prod.snd hw'
    apply hi
    rw [map_zero]
    funext r
    have := congrFun hz ((arrEquiv hr).symm r)
    rw [Pi.zero_apply, zeta_apply, Submodule.Quotient.mk_eq_zero,
      mem_smSub_ne W (InArr.ne hr ((arrEquiv hr).symm r))] at this
    simp only [Equiv.apply_symm_apply] at this
    exact this
  · rw [psi_ne hr W hj] at hw'
    have := congrArg Prod.fst hw'
    simp only [Prod.fst_zero] at this
    rw [Submodule.Quotient.mk_eq_zero, mem_smSub_ne W hj] at this
    exact this

lemma dimv_spsm (hi : Function.Injective (hOut v W)) : W.dimv = (Sp hr (Sm hr W)).dimv := by
  rw [dimv_Sp hr _ (hIn_Sm_surjective hr W), dimv_Sm hr W hi, reflVec_reflVec B (hr.sinkB v)]

/-- **[BGP, Thm 1.1(2)]**: if `hOut` is injective, `W ≅ F_v^+ F_v^- W`. -/
noncomputable def spsmIso (hi : Function.Injective (hOut v W)) : RepIso W (Sp hr (Sm hr W)) :=
  RepIso.ofBij (spsm hr W) (bij_of_inj_dimv _ (spsm_injective hr W hi) (dimv_spsm hr W hi))

end Unit

end QuiverMutation.Gabriel
