import QuiverMutation.Skew.UnfoldS
import QuiverMutation.SpectralExists

/-!
# The unfolded quiver of a skew-symmetrizable matrix and its Coxeter element (SKEWP, M3)

Let `IsSymz d B`, `B` upper labelled. The unfolding (`Skew/UnfoldS.lean`) has vertex set `UV d = Σ i, Fin d_i` and
the symmetric GCM `Atil d B`. Here the vertices are listed **orbit by orbit** (`LL d`, `eL d : Fin N ≃ UV d`), and
`Bt d B` orients every unfolded edge from the orbit of the smaller vertex of `B` to the larger one. Then:

* `Bt` is skew-symmetric, upper labelled, and `cartan (Bt d B) = Atil d B` (`cartan_Bt`);
* its Coxeter element is the product of the orbit products in the order of the orbits (`coxeter_Bt_eq`), so
  * the lift `P x = (x_{orb a})_a` intertwines: `Φ̃ P = P Φ` (`coxeter_Bt_mul_Pm`);
  * the orbit sum `σ z = (Σ_{a ∈ O_i} z_a)_i` intertwines with the Coxeter element of `Aᵀ`:
    `σ Φ̃ = Φ' σ` (`Sm_mul_coxeter_Bt`), and `Φ' D = D Φ` (`coxT_mul_D`), `D = diag d`.

These are used in `SpectralS.lean` to transfer the spectral data of the (skew-symmetric) unfolding.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-! ### The vertex list -/

/-- The vertices of the unfolding, orbit by orbit. -/
def LL (d : Fin n → ℤ) : List (UV d) :=
  (List.finRange n).flatMap fun i => (List.finRange (dn d i)).map (Sigma.mk i)

lemma mem_LL (v : UV d) : v ∈ LL d := by
  obtain ⟨i, x⟩ := v
  simp only [LL, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
  exact ⟨i, x, rfl⟩

lemma LL_nodup (d : Fin n → ℤ) : (LL d).Nodup := by
  unfold LL
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange _).map sigma_mk_injective, ?_⟩
  refine (List.pairwise_lt_finRange n).imp fun {i j} hij => ?_
  simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  exact hij.ne (congrArg Sigma.fst hy).symm

lemma LL_pairwise (d : Fin n → ℤ) : (LL d).Pairwise fun v w => v.1 ≤ w.1 := by
  unfold LL
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, (List.pairwise_lt_finRange n).imp fun {i j} hij => ?_⟩
  · rw [List.pairwise_map]
    exact List.pairwise_of_forall fun _ _ => le_refl _
  · simp only [List.mem_map, List.mem_finRange, true_and]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact hij.le

/-- The number of vertices of the unfolding. -/
abbrev NL (d : Fin n → ℤ) : ℕ := (LL d).length

/-- The vertices of the unfolding, numbered orbit by orbit. -/
def eL (d : Fin n → ℤ) : Fin (NL d) ≃ UV d := (LL_nodup d).getEquivOfForallMemList _ mem_LL

lemma eL_apply (a : Fin (NL d)) : eL d a = (LL d).get a := rfl

/-- The orbit of a vertex. -/
def ob (a : Fin (NL d)) : Fin n := (eL d a).1

lemma ob_mono {a b : Fin (NL d)} (hab : a < b) : ob (d := d) a ≤ ob b := by
  simp only [ob, eL_apply]
  exact List.pairwise_iff_get.1 (LL_pairwise d) a b hab

/-! ### The unfolded quiver -/

/-- The unfolded quiver: an edge of `Atil` between different orbits points from the smaller orbit. -/
def Bt (d : Fin n → ℤ) (B : Mat n) : Mat (NL d) := fun a b =>
  if ob (d := d) a < ob b then -Atil d B (eL d a) (eL d b)
  else if ob (d := d) b < ob a then Atil d B (eL d a) (eL d b) else 0

lemma Bt_skew (h : IsSymz d B) : IsSkew (Bt d B) := by
  intro a b
  simp only [Bt]
  rcases lt_trichotomy (ob (d := d) a) (ob b) with hab | hab | hab
  · rw [if_pos hab, if_neg (not_lt.2 hab.le), if_pos hab, Atil_symm h]; simp only [neg_neg]
  · rw [if_neg hab.not_lt, if_neg hab.symm.not_lt, if_neg hab.symm.not_lt, if_neg hab.not_lt, neg_zero]
  · rw [if_neg (not_lt.2 hab.le), if_pos hab, if_neg (not_lt.2 hab.le), if_pos hab, Atil_symm h]

lemma Bt_upper : UpperLabelled (Bt d B) := by
  intro a b hab
  simp only [Bt]
  rcases (ob_mono hab).lt_or_eq with hlt | heq
  · rw [if_pos hlt]
    have hne : eL d a ≠ eL d b := fun e => hlt.ne (by simp only [ob, e])
    exact neg_nonneg.2 (Atil_off_nonpos _ _ hne)
  · rw [if_neg heq.not_lt, if_neg heq.symm.not_lt]

lemma cartan_Bt (a b : Fin (NL d)) : cartan (Bt d B) a b = Atil d B (eL d a) (eL d b) := by
  unfold cartan
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, Atil_diag]
  rw [if_neg hab]
  have hne : eL d a ≠ eL d b := fun e => hab ((eL d).injective e)
  have hnp := Atil_off_nonpos (d := d) (B := B) _ _ hne
  simp only [Bt]
  rcases lt_trichotomy (ob (d := d) a) (ob b) with h1 | h1 | h1
  · rw [if_pos h1, abs_neg, abs_of_nonpos hnp, neg_neg]
  · rw [if_neg h1.not_lt, if_neg h1.symm.not_lt, abs_zero, neg_zero, Atil_orbit _ _ hne h1]
  · rw [if_neg (not_lt.2 h1.le), if_pos h1, abs_of_nonpos hnp, neg_neg]

/-! ### Orbit blocks -/

/-- The vertices of the orbit `O_i`, as a list. -/
def blk (d : Fin n → ℤ) (i : Fin n) : List (Fin (NL d)) :=
  ((List.finRange (dn d i)).map (Sigma.mk i)).map (eL d).symm

lemma blk_nodup (i : Fin n) : (blk d i).Nodup :=
  (List.Nodup.map (f := Sigma.mk i) sigma_mk_injective (List.nodup_finRange (dn d i))).map
    (eL d).symm.injective

lemma mem_blk {i : Fin n} {a : Fin (NL d)} : a ∈ blk d i ↔ ob a = i := by
  simp only [blk, List.map_map, List.mem_map, List.mem_finRange, true_and, Function.comp_apply, ob]
  constructor
  · rintro ⟨x, rfl⟩; simp
  · intro h
    refine ⟨(h ▸ (eL d a).2 : Fin (dn d i)), ?_⟩
    apply (eL d).injective
    simp only [Equiv.apply_symm_apply]
    subst h; rfl

lemma finRange_eq_flatMap_blk (d : Fin n → ℤ) : List.finRange (NL d) = (List.finRange n).flatMap (blk d) := by
  have h1 : (LL d).map (eL d).symm = List.finRange (NL d) := by
    conv_lhs => rw [← List.map_get_finRange (LL d)]
    rw [List.map_map]
    conv_rhs => rw [← List.map_id (List.finRange (NL d))]
    congr 1
    funext a
    simp only [Function.comp_apply, id]
    exact (eL d).symm_apply_apply a
  rw [← h1, LL, List.map_flatMap]
  rfl

/-! ### Orbit products -/

lemma cartanBt_orbit {a b : Fin (NL d)} (hab : a ≠ b) (h : ob (d := d) a = ob b) :
    cartan (Bt d B) a b = 0 := by
  rw [cartan_Bt]; exact Atil_orbit _ _ (fun e => hab ((eL d).injective e)) h

/-- The product of the simple reflections of `cartan Bt` over a nodup list inside one orbit. -/
lemma prod_orbit_mulVec (i : Fin n) (z : Vec (NL d)) :
    ∀ L : List (Fin (NL d)), L.Nodup → (∀ a ∈ L, ob a = i) →
      Kac.prod (cartan (Bt d B)) L *ᵥ z = z - ∑ a ∈ L.toFinset, (cartan (Bt d B) *ᵥ z) a • simple a := by
  intro L
  induction L with
  | nil => intros; simp [Kac.prod]
  | cons a L ih =>
    intro hnd hmem
    have haL : a ∉ L := (List.nodup_cons.mp hnd).1
    have hL := ih (List.nodup_cons.mp hnd).2 (fun b hb => hmem b (List.mem_cons_of_mem a hb))
    rw [Kac.prod_cons, ← mulVec_mulVec, hL, Kac.r_mulVec, List.toFinset_cons,
      Finset.sum_insert (by simpa using haL)]
    have hpair : (cartan (Bt d B) *ᵥ (z - ∑ b ∈ L.toFinset, (cartan (Bt d B) *ᵥ z) b • simple b)) a =
        (cartan (Bt d B) *ᵥ z) a := by
      rw [mulVec_sub, Pi.sub_apply]
      have h0 : (cartan (Bt d B) *ᵥ ∑ b ∈ L.toFinset, (cartan (Bt d B) *ᵥ z) b • simple b) a = 0 := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbL : b ∈ L := List.mem_toFinset.mp hb
        have hab : a ≠ b := fun e => haL (e ▸ hbL)
        rw [mulVec_smul, Pi.smul_apply]
        have hcol : (cartan (Bt d B) *ᵥ simple b) a = cartan (Bt d B) a b := by
          simp [simple, mulVec, dotProduct, Pi.single_apply]
        rw [hcol, cartanBt_orbit hab (by rw [hmem a (by simp), hmem b (List.mem_cons_of_mem a hbL)]),
          smul_zero]
      rw [h0, sub_zero]
    rw [hpair]
    ext c; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply]
    ring

lemma kac_prod_flatMap (S : Mat (NL d)) (f : Fin n → List (Fin (NL d))) (l : List (Fin n)) :
    Kac.prod S (l.flatMap f) = (l.map fun i => Kac.prod S (f i)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, Kac.prod_append, ih, List.map_cons, List.prod_cons]

/-- **The Coxeter element of the unfolded quiver** is the product of the orbit products in the order of the
orbits. -/
lemma coxeter_Bt_eq : coxeter (Bt d B) = ((List.finRange n).map fun i => Kac.prod (cartan (Bt d B)) (blk d i)).prod := by
  rw [← kac_prod_flatMap, ← finRange_eq_flatMap_blk]
  rfl

lemma toFinset_blk (i : Fin n) : (blk d i).toFinset = Finset.univ.filter fun a => ob a = i := by
  ext a; simp [mem_blk]

/-- Sums over an orbit, reindexed. -/
lemma sum_ob_eq (f : UV d → ℤ) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), f (eL d a) = ∑ y : Fin (dn d i), f ⟨i, y⟩ := by
  rw [Finset.sum_filter]
  show (∑ a, if (eL d a).1 = i then f (eL d a) else 0) = _
  rw [Equiv.sum_comp (eL d) (fun v => if v.1 = i then f v else 0)]
  rw [Fintype.sum_sigma, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · simp

/-! ### The lift `P` -/

/-- The lift `P x = (x_{orb a})_a`. -/
def Pv (x : Vec n) : Vec (NL d) := fun a => x (ob a)

lemma cartanBt_mulVec_Pv (h : IsSymz d B) (x : Vec n) (a : Fin (NL d)) :
    (cartan (Bt d B) *ᵥ Pv x) a = (cartan B *ᵥ x) (ob a) := by
  simp only [mulVec, dotProduct, cartan_Bt, Pv, ob]
  rw [Equiv.sum_comp (eL d) (fun v => Atil d B (eL d a) v * x v.1), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ∑ y, Atil d B (eL d a) ⟨j, y⟩ * x j = _
  rw [← Finset.sum_mul, rowSum_Atil h]

lemma orbProd_Pv (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    Kac.prod (cartan (Bt d B)) (blk d i) *ᵥ Pv x = Pv (rS B i *ᵥ x) := by
  rw [prod_orbit_mulVec i _ _ (blk_nodup i) (fun a ha => mem_blk.1 ha), rS_mulVec]
  ext a
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pv]
  rw [toFinset_blk]
  have : ∀ b ∈ Finset.univ.filter (fun b => ob (d := d) b = i),
      (cartan (Bt d B) *ᵥ Pv x) b * simple b a = (cartan B *ᵥ x) i * simple b a := fun b hb => by
    rw [cartanBt_mulVec_Pv h, (Finset.mem_filter.1 hb).2]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  congr 2
  simp only [simple, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  by_cases hai : ob a = i <;> simp [hai]

/-- **`Φ̃ P = P Φ`.** -/
theorem coxeter_Bt_Pv (h : IsSymz d B) (x : Vec n) : coxeter (Bt d B) *ᵥ Pv x = Pv (coxeter B *ᵥ x) := by
  rw [coxeter_Bt_eq]
  show _ = Pv (((List.finRange n).map (rS B)).prod *ᵥ x)
  generalize List.finRange n = l
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, ih,
      orbProd_Pv h]

/-! ### The orbit sum `σ` -/

/-- The orbit sum `σ z = (Σ_{a ∈ O_i} z_a)_i`. -/
def Sv (z : Vec (NL d)) : Vec n := fun i => ∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), z a

lemma Sv_sub (z w : Vec (NL d)) : Sv (z - w) = Sv z - Sv w := by
  ext i; simp [Sv, Finset.sum_sub_distrib]

/-- The column sums of `cartan Bt` over an orbit. -/
lemma colSum_cartanBt (h : IsSymz d B) (b : Fin (NL d)) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), cartan (Bt d B) a b = cartan B (ob b) i := by
  have e : ∀ a, cartan (Bt d B) a b = Atil d B (eL d b) (eL d a) := fun a => by
    rw [cartan_Bt, Atil_symm h]
  simp only [e]
  rw [sum_ob_eq (fun v => Atil d B (eL d b) v) i, rowSum_Atil h]
  rfl

lemma orbit_sum_cartanBt (h : IsSymz d B) (z : Vec (NL d)) (i : Fin n) :
    ∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), (cartan (Bt d B) *ᵥ z) a =
      ((cartan B)ᵀ *ᵥ Sv z) i := by
  simp only [mulVec, dotProduct, transpose_apply, Sv]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, colSum_cartanBt h]
  rw [← Finset.sum_fiberwise Finset.univ (fun b => ob (d := d) b) (fun b => cartan B (ob b) i * z b)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [(Finset.mem_filter.1 hb).2]

lemma Sv_smul_simple_sum (i : Fin n) (c : Fin (NL d) → ℤ) :
    Sv (∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), c a • simple a) =
      (∑ a ∈ Finset.univ.filter (fun a => ob (d := d) a = i), c a) • simple i := by
  ext j
  simp only [Sv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
  rw [Finset.sum_comm]
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, mul_one]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [hba]) (fun hna => absurd ha hna)]
    simp
  · rw [if_neg hji, mul_zero]
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    have : b ≠ a := fun e => hji (by rw [← (Finset.mem_filter.1 hb).2, e, (Finset.mem_filter.1 ha).2])
    simp [this]

lemma orbProd_Sv (h : IsSymz d B) (i : Fin n) (z : Vec (NL d)) :
    Sv (Kac.prod (cartan (Bt d B)) (blk d i) *ᵥ z) = Kac.r (cartan B)ᵀ i *ᵥ Sv z := by
  rw [prod_orbit_mulVec i _ _ (blk_nodup i) (fun a ha => mem_blk.1 ha), Sv_sub, toFinset_blk,
    Sv_smul_simple_sum, orbit_sum_cartanBt h, Kac.r_mulVec]

/-- The Coxeter element of `Aᵀ` (same order). -/
def coxT (B : Mat n) : Mat n := ((List.finRange n).map (Kac.r (cartan B)ᵀ)).prod

/-- **`σ Φ̃ = Φ' σ`.** -/
theorem Sv_coxeter_Bt (h : IsSymz d B) (z : Vec (NL d)) : Sv (coxeter (Bt d B) *ᵥ z) = coxT B *ᵥ Sv z := by
  rw [coxeter_Bt_eq, coxT]
  generalize List.finRange n = l
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec,
      orbProd_Sv h, ih]

/-- `r_{Aᵀ, i} D = D s_i`. -/
lemma rT_diag (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    Kac.r (cartan B)ᵀ i *ᵥ (fun j => d j * x j) = fun j => d j * (rS B i *ᵥ x) j := by
  rw [Kac.r_mulVec, rS_mulVec]
  ext j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simple, Pi.single_apply]
  by_cases hji : j = i
  · subst hji
    have key : ((cartan B)ᵀ *ᵥ fun k => d k * x k) j = d j * (cartan B *ᵥ x) j := by
      simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have := symz_symm h j k
      simp only [symz] at this
      linear_combination x k * this
    rw [key]; simp; ring
  · simp [hji]

/-- **`Φ' D = D Φ`.** -/
theorem coxT_diag (h : IsSymz d B) (x : Vec n) :
    coxT B *ᵥ (fun j => d j * x j) = fun j => d j * (coxeter B *ᵥ x) j := by
  rw [coxT]
  show _ = fun j => d j * (((List.finRange n).map (rS B)).prod *ᵥ x) j
  generalize List.finRange n = l
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, ih,
      rT_diag h]

end QuiverMutation.SkewP
