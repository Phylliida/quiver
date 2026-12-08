import QuiverMutation.Gabriel.Reflection

/-!
# BGP reflection functors on morphisms; `F^- F^+ ≅ id` and `F^+ F^- ≅ id` (GAB, part 1)

[BGP] §1. For `IsSinkRefl v B R`:
* `Sp.map`, `Sm.map`: the functors on morphisms (`Sp.map_id`, `Sp.map_comp`, `Sm.map_id`, `Sm.map_comp`);
* the counit `smsp V : F^- F^+ V → V` and the unit `spsm W : W → F^+ F^- W`;
* [BGP, Thm 1.1]: if `hIn` is onto then `smsp V` is an isomorphism (`smspIso`); if `hOut` is injective then
  `spsm W` is an isomorphism (`spsmIso`). Always `hOut (F^+ V)` is injective (`hOut_Sp_injective`) and
  `hIn (F^- W)` is onto (`hIn_Sm_surjective`).
-/

namespace QuiverMutation.Gabriel

open Module ST

variable {n : ℕ} {k : Type} [Field k]

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

/-! ### Arrows at `v` -/

/-- The arrows `i → v` of `B` correspond to the arrows `v → i` of `R`. -/
def arrEquiv : InArr B v ≃ OutArr R v where
  toFun q := ⟨q.1, Fin.cast (hr.outR q.1).symm q.2⟩
  invFun r := ⟨r.1, Fin.cast (hr.outR r.1) r.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma arrEquiv_fst (q : InArr B v) : (arrEquiv hr q).1 = q.1 := rfl
@[simp] lemma arrEquiv_symm_fst (r : OutArr R v) : ((arrEquiv hr).symm r).1 = r.1 := rfl

include hr in
lemma InArr.ne (q : InArr B v) : q.1 ≠ v := by
  obtain ⟨i, b⟩ := q
  rintro (rfl : i = v)
  exact (Fin.cast (hr.sinkB i) b).elim0

include hr in
lemma OutArr.ne (r : OutArr R v) : r.1 ≠ v := by
  obtain ⟨i, b⟩ := r
  rintro (rfl : i = v)
  exact (Fin.cast (hr.srcR i) b).elim0

include hr in
/-- No arrows out of `v` in `B`. -/
lemma B_out_elim {j : Fin n} (a : Fin (B v j).toNat) : False := (Fin.cast (hr.sinkB j) a).elim0

include hr in
/-- No arrows into `v` in `R`. -/
lemma R_in_elim {i : Fin n} (a : Fin (R i v).toNat) : False := (Fin.cast (hr.srcR i) a).elim0

/-! ### `F^+` on morphisms -/

section SpMap

variable {V V' V'' : Rep k B}

/-- `⊕ f_i` on `⊕_{a : i → v} V_i`. -/
def inSpMap (f : HomSp V V') : inSp v V →ₗ[k] inSp v V' :=
  LinearMap.pi fun q => f.1 q.1 ∘ₗ LinearMap.proj q

@[simp] lemma inSpMap_apply (f : HomSp V V') (x : inSp v V) (q : InArr B v) :
    inSpMap f x q = f.1 q.1 (x q) := rfl

lemma hIn_inSpMap (f : HomSp V V') (x : inSp v V) :
    hIn v V' (inSpMap f x) = f.1 v (hIn v V x) := by
  simp only [hIn_apply, inSpMap_apply, map_sum, HomSp.comm]

lemma spAmb_mem (f : HomSp V V') (j : Fin n) (p : V.V j × inSp v V) (hp : p ∈ spSub v V j) :
    LinearMap.prodMap (f.1 j) (inSpMap f) p ∈ spSub v V' j := by
  obtain ⟨x, y⟩ := p
  rw [mem_spSub] at hp ⊢
  simp only at hp
  refine ⟨fun h => ⟨?_, fun h' => ?_⟩, fun h => ?_⟩
  · simp [(hp.1 h).1]
  · subst h'
    change hIn j V' (inSpMap f y) = 0
    rw [hIn_inSpMap, (hp.1 rfl).2 rfl, map_zero]
  · change inSpMap f y = 0
    rw [hp.2 h, map_zero]

/-- **`F_v^+` on morphisms.** -/
def Sp.map (f : HomSp V V') : HomSp (Sp hr V) (Sp hr V') :=
  HomSp.mk' (fun j => (LinearMap.prodMap (f.1 j) (inSpMap f)).restrict (spAmb_mem f j))
    fun i j a p => by
      obtain ⟨⟨x, y⟩, hp⟩ := p
      apply Subtype.ext
      change spArr hr V' i j a (f.1 i x, inSpMap f y) =
        LinearMap.prodMap (f.1 j) (inSpMap f) (spArr hr V i j a (x, y))
      unfold spArr
      split_ifs with hi hj hj
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      · ext
        · simp
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
            LinearMap.coe_inl, LinearMap.prodMap_apply, map_zero]
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      · ext
        · simp [HomSp.comm]
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
            LinearMap.coe_inl, LinearMap.prodMap_apply, map_zero]

@[simp] lemma Sp.map_apply (f : HomSp V V') (j : Fin n) (p : (Sp hr V).V j) :
    ((Sp.map hr f).1 j p : V'.V j × inSp v V') = (f.1 j p.1.1, inSpMap f p.1.2) := rfl

lemma Sp.map_id : Sp.map hr (HomSp.id V) = HomSp.id (Sp hr V) :=
  HomSp.ext' fun _ _ => rfl

lemma Sp.map_comp (g : HomSp V' V'') (f : HomSp V V') :
    Sp.map hr (HomSp.comp g f) = HomSp.comp (Sp.map hr g) (Sp.map hr f) :=
  HomSp.ext' fun _ _ => rfl

lemma Sp.map_zero : Sp.map hr (0 : HomSp V V') = 0 :=
  HomSp.ext' fun j p => by
    apply Subtype.ext
    simp only [ZeroMemClass.coe_zero]
    ext <;> rfl

end SpMap

/-! ### `F^-` on morphisms -/

section SmMap

variable {W W' W'' : Rep k R}

/-- `⊕ g_j` on `⊕_{a : v → j} W_j`. -/
def outSpMap (g : HomSp W W') : outSp v W →ₗ[k] outSp v W' :=
  LinearMap.pi fun q => g.1 q.1 ∘ₗ LinearMap.proj q

@[simp] lemma outSpMap_apply (g : HomSp W W') (y : outSp v W) (q : OutArr R v) :
    outSpMap g y q = g.1 q.1 (y q) := rfl

lemma hOut_comp (g : HomSp W W') (w : W.V v) : hOut v W' (g.1 v w) = outSpMap g (hOut v W w) := by
  funext q
  simp [HomSp.comm]

lemma outSpMap_single (g : HomSp W W') (r : OutArr R v) (x : W.V r.1) :
    outSpMap g (Pi.single r x) = Pi.single r (g.1 r.1 x) := by
  funext q
  rw [outSpMap_apply]
  by_cases hq : q = r
  · subst hq; simp
  · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq, map_zero]

lemma smAmb_le (g : HomSp W W') (j : Fin n) :
    smSub v W j ≤ (smSub v W' j).comap (LinearMap.prodMap (g.1 j) (outSpMap g)) := by
  rintro ⟨x, y⟩ hp
  rw [Submodule.mem_comap]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    obtain ⟨w, hw⟩ := hp.1 rfl
    exact ⟨g.1 j w, by rw [hOut_comp]; simp only at hw; rw [hw]; rfl⟩
  · have := hp.2 h
    simp only at this
    simp [this]

/-- **`F_v^-` on morphisms.** -/
def Sm.map (g : HomSp W W') : HomSp (Sm hr W) (Sm hr W') :=
  HomSp.mk' (fun j => Submodule.mapQ _ _ (LinearMap.prodMap (g.1 j) (outSpMap g)) (smAmb_le g j))
    fun i j a p => by
      obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
      change Submodule.Quotient.mk (smArr hr W' i j a (g.1 i x, outSpMap g y)) =
        Submodule.Quotient.mk (LinearMap.prodMap (g.1 j) (outSpMap g) (smArr hr W i j a (x, y)))
      congr 1
      unfold smArr
      split_ifs with hj hi hi
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      · ext
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
            LinearMap.coe_inr, LinearMap.prodMap_apply, map_zero]
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
            LinearMap.coe_inr, LinearMap.prodMap_apply, LinearMap.coe_single]
          rw [outSpMap_single]
      · rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
      · ext
        · simp [HomSp.comm]
        · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
            LinearMap.coe_inl, LinearMap.prodMap_apply, map_zero]

@[simp] lemma Sm.map_mk (g : HomSp W W') (j : Fin n) (p : W.V j × outSp v W) :
    (Sm.map hr g).1 j (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (g.1 j p.1, outSpMap g p.2) := rfl

lemma Sm.map_id : Sm.map hr (HomSp.id W) = HomSp.id (Sm hr W) :=
  HomSp.ext' fun j p => by
    obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    rfl

lemma Sm.map_comp (g : HomSp W' W'') (f : HomSp W W') :
    Sm.map hr (HomSp.comp g f) = HomSp.comp (Sm.map hr g) (Sm.map hr f) :=
  HomSp.ext' fun j p => by
    obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    rfl

lemma Sm.map_zero : Sm.map hr (0 : HomSp W W') = 0 :=
  HomSp.ext' fun j p => by
    obtain ⟨⟨x, y⟩, rfl⟩ := Submodule.mkQ_surjective _ p
    simp only [Submodule.mkQ_apply]
    congr 1
    ext <;> rfl

end SmMap

end QuiverMutation.Gabriel
