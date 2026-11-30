import QuiverMutation.Tang.WordsNP

/-!
# Trim T1: eq. (membership) for the substitution `a₀ ↦ pad₀ pad₁, a_{i+1} ↦ t_i s_i`

`docs/size-reduction/TRIM.md`, §T1 and milestone 4. Built on the generic layer of
`Tang/MembershipN.lean` (any letter representation `ρ`, any list of words containing the
generators); only Tang's (2.1) for the new substitution is new here:

* **`isTrivial_iff_mem_NP`**: `u = 1` in the presented group iff `[x, substP u] ∈ N` for the set
  `𝒯 = TWP rels`. (⟹) the substituted relators are central in `F ⧸ N`; (⟸) the permutation
  representation `χᴾ` of `F` on `Bool × G` (`x ↦ swap`, `pad₀ ↦ T_{a₀}`, `pad₁ ↦ T_{a₀} a₀`,
  `t_i ↦ T_{a_{i+1}}`, `s_i ↦ T_{a_{i+1}} a_{i+1}`), built from the coset-reversing involutions
  `T_a` (the `private` lemmas of `Membership.lean` are copied, since they cannot be imported);
* **`LetterRep.isTrivial_iff_reflP`** (eq. (membership) for T1): `u = 1` iff `ρ.LTP rels u` is a
  product of the reflections in the normals `ρ.vTP rels`, for every letter representation `ρ`.
-/

namespace Tang

open Matrix
open scoped commutatorElement

variable {k : ℕ}

/-! ### Coset-reversing involutions (copies of the `private` lemmas of `Membership.lean`) -/

section PermRep

variable {G : Type*} [Group G]

/-- A representative of the class of `h` in `⟨a⟩ \ G` (proof-only, uses choice). -/
private noncomputable def crep (a h : G) : G :=
  (Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers a)) h).out

private lemma crep_spec (a h : G) : crep a h * h⁻¹ ∈ Subgroup.zpowers a := by
  have := Quotient.mk_out (s := QuotientGroup.rightRel (Subgroup.zpowers a)) h
  rw [QuotientGroup.rightRel_apply] at this
  have h2 := inv_mem this
  simpa [crep] using h2

private lemma crep_eq (a h z : G) (hz : z ∈ Subgroup.zpowers a) : crep a (z * h) = crep a h := by
  unfold crep
  congr 1
  apply Quotient.sound
  exact QuotientGroup.rightRel_apply.2 (by simpa using inv_mem hz)

/-- The coset-reversing involution `T_a h = r h⁻¹ r`, `r` the representative of `⟨a⟩ h`. -/
private noncomputable def cT (a h : G) : G := crep a h * h⁻¹ * crep a h

private lemma crep_cT (a h : G) : crep a (cT a h) = crep a h := by
  have hz := crep_spec a h
  have e1 : cT a h = (crep a h * h⁻¹) * crep a h := rfl
  have e2 : crep a h = (crep a h * h⁻¹) * h := by group
  rw [e1, crep_eq a _ _ hz]
  conv_lhs => rw [e2]
  exact crep_eq a _ _ hz

private lemma cT_cT (a h : G) : cT a (cT a h) = h := by
  have e := crep_cT a h
  unfold cT at e ⊢
  rw [e]
  group

private lemma cT_mul (a h : G) : cT a (a * cT a h) = a⁻¹ * h := by
  have hz := crep_spec a h
  have hc : crep a (a * cT a h) = crep a h := by
    have : a * cT a h = (a * (crep a h * h⁻¹)) * crep a h := by unfold cT; group
    rw [this, crep_eq a _ _ (mul_mem (Subgroup.mem_zpowers a) hz)]
    have e2 : crep a h = (crep a h * h⁻¹) * h := by group
    conv_lhs => rw [e2]
    exact crep_eq a _ _ hz
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hz
  have hcomm : (crep a h * h⁻¹)⁻¹ * a⁻¹ = a⁻¹ * (crep a h * h⁻¹)⁻¹ := by
    rw [← hn]; group
  have e : cT a (a * cT a h) = crep a h * (a * cT a h)⁻¹ * crep a h := by
    show crep a (a * cT a h) * (a * cT a h)⁻¹ * crep a (a * cT a h) = _
    rw [hc]
  rw [e]
  unfold cT
  calc crep a h * (a * (crep a h * h⁻¹ * crep a h))⁻¹ * crep a h
      = (crep a h * h⁻¹)⁻¹ * a⁻¹ * crep a h := by group
    _ = a⁻¹ * (crep a h * h⁻¹)⁻¹ * crep a h := by rw [hcomm]
    _ = a⁻¹ * h := by group

/-- `T_a` as a permutation. -/
private noncomputable def cTperm (a : G) : Equiv.Perm G :=
  ⟨cT a, cT a, cT_cT a, cT_cT a⟩

private lemma cTperm_sq (a : G) : cTperm a * cTperm a = 1 := Equiv.ext (cT_cT a)

private lemma cTL_sq (a : G) :
    (cTperm a * MulAction.toPerm a) * (cTperm a * MulAction.toPerm a) = 1 := by
  ext h
  simp only [Equiv.Perm.mul_apply, MulAction.toPerm_apply, smul_eq_mul, Equiv.Perm.one_apply]
  show cT a (a * cT a (a * h)) = h
  rw [cT_mul]; group

/-- `actHom (T_a) · actHom (T_a · a) = actHom a`. -/
private lemma actHom_cT_cTL (a : G) :
    actHom (cTperm a) * actHom (cTperm a * MulAction.toPerm a) = actHom (MulAction.toPerm a) := by
  refine Equiv.ext fun p => ?_
  rcases p with ⟨b, h⟩
  cases b
  · rfl
  · show (true, cT a (cT a (a • h))) = (true, a • h)
    rw [cT_cT]

end PermRep

/-! ### The permutation representation `χᴾ` -/

section ChiP

variable (rels : List (WordProblem.Word (k + 1)))

/-- The generator images of `χᴾ` (proof-only). -/
private noncomputable def chiGenP : Gen k → Equiv.Perm (Bool × Gp rels)
  | .x => swapB
  | .pad e => if e = 0 then actHom (cTperm (ai rels 0))
      else actHom (cTperm (ai rels 0) * MulAction.toPerm (ai rels 0))
  | .t i => actHom (cTperm (ai rels i.succ))
  | .s i => actHom (cTperm (ai rels i.succ) * MulAction.toPerm (ai rels i.succ))

/-- `χᴾ : F → Perm (Bool × G)` (proof-only). -/
private noncomputable def chiP : FreeGroup (Gen k) →* Equiv.Perm (Bool × Gp rels) :=
  FreeGroup.lift (chiGenP rels)

private lemma chiP_of (q : Gen k) : chiP rels (FreeGroup.of q) = chiGenP rels q :=
  FreeGroup.lift_apply_of

private lemma chiGenP_sq (q : Gen k) : chiGenP rels q * chiGenP rels q = 1 := by
  cases q with
  | x => exact swapB_sq
  | t i => simp only [chiGenP]; rw [← map_mul, cTperm_sq, map_one]
  | s i => simp only [chiGenP]; rw [← map_mul, cTL_sq, map_one]
  | pad e =>
    simp only [chiGenP]
    split_ifs
    · rw [← map_mul, cTperm_sq, map_one]
    · rw [← map_mul, cTL_sq, map_one]

private lemma chiP_theta (g : FreeGroup (Gen k)) : chiP rels (theta g) = chiP rels g := by
  have : (chiP rels).comp theta = chiP rels := FreeGroup.ext_hom _ _ fun q => by
    simp only [MonoidHom.comp_apply, theta_of, map_inv, chiP_of]
    exact inv_eq_of_mul_eq_one_right (chiGenP_sq rels q)
  exact DFunLike.congr_fun this g

private lemma chiP_substP (v : FreeGroup (Fin (k + 1))) :
    chiP rels (substP k v) = actHom (MulAction.toPerm (QuotientGroup.mk v : Gp rels)) := by
  have : (chiP rels).comp (substP k) =
      (actHom.comp (MulAction.toPermHom (Gp rels) (Gp rels))).comp
        (QuotientGroup.mk' (Subgroup.normalClosure (WordProblem.relSet rels))) := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [substP_of_zero, map_mul, chiP_of, chiP_of]
      simp only [chiGenP, if_neg (show (1 : Fin 2) ≠ 0 by decide)]
      exact actHom_cT_cTL _
    · rw [substP_of_succ, map_mul, chiP_of, chiP_of]
      exact actHom_cT_cTL _
  exact DFunLike.congr_fun this v

private lemma chiP_rel {r : WordProblem.Word (k + 1)} (hr : r ∈ rels) :
    chiP rels (substP k (FreeGroup.mk r)) = 1 := by
  rw [chiP_substP]
  have : (QuotientGroup.mk (FreeGroup.mk r) : Gp rels) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (WordProblem.mk_mem_relSet hr))
  have h1 : MulAction.toPerm (1 : Gp rels) = (1 : Equiv.Perm (Gp rels)) := by ext; simp
  rw [this, h1, map_one]

private lemma chiP_sq_of_mem_Tset {g : FreeGroup (Gen k)} (hg : g ∈ TsetL (TWP rels)) :
    chiP rels g * chiP rels g = 1 := by
  obtain ⟨w, hw, rfl⟩ := hg
  simp only [TWP, List.mem_append, List.mem_map, List.mem_flatMap] at hw
  rcases hw with (⟨q, _, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, _, w', ⟨r, hr, rfl⟩, rfl⟩
  · rw [show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, chiP_of]
    exact chiGenP_sq rels q
  · rw [mk_substWP, chiP_rel rels hr, one_mul]
  · rw [mk_cons, mk_substWP, map_mul, chiP_rel rels hr, mul_one,
      show FreeGroup.mk [(q, true)] = FreeGroup.of q from rfl, chiP_of]
    exact chiGenP_sq rels q

private lemma NsubLP_le_ker : NsubL (TWP rels) ≤ (chiP rels).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g, hg, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, chiP_theta]
  exact chiP_sq_of_mem_Tset rels hg

/-- The image of a substituted relator is central in `F ⧸ N`. -/
private lemma centralP_rel {r : WordProblem.Word (k + 1)} (hr : r ∈ rels) (g : FreeGroup (Gen k)) :
    (QuotientGroup.mk g : FreeGroup (Gen k) ⧸ NsubL (TWP rels)) *
        QuotientGroup.mk (substP k (FreeGroup.mk r)) =
      QuotientGroup.mk (substP k (FreeGroup.mk r)) * QuotientGroup.mk g := by
  set R := substP k (FreeGroup.mk r) with hR
  have hRT : R ∈ TsetL (TWP rels) :=
    ⟨substWP r, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)),
      mk_substWP r⟩
  have hqRT : ∀ q : Gen k, FreeGroup.of q * R ∈ TsetL (TWP rels) := by
    intro q
    refine ⟨(q, true) :: substWP r, List.mem_append_right _ ?_, ?_⟩
    · exact List.mem_flatMap.2 ⟨q, mem_allGens q, List.mem_map_of_mem (List.mem_map_of_mem hr)⟩
    · rw [mk_cons, mk_substWP]; rfl
  have h1 : (QuotientGroup.mk (theta R) : FreeGroup (Gen k) ⧸ NsubL (TWP rels)) =
      (QuotientGroup.mk R)⁻¹ := by
    rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
    have h0 : theta R * R ∈ NsubL (TWP rels) := Subgroup.subset_normalClosure ⟨R, hRT, rfl⟩
    have h0' := (inferInstance : (NsubL (TWP rels)).Normal).conj_mem _ (inv_mem h0) (theta R)⁻¹
    convert h0' using 1
    group
  have hgen : ∀ q : Gen k,
      (QuotientGroup.mk (FreeGroup.of q) : FreeGroup (Gen k) ⧸ NsubL (TWP rels)) *
        QuotientGroup.mk R = QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q) := by
    intro q
    have h2 : (QuotientGroup.mk (theta (FreeGroup.of q * R) * (FreeGroup.of q * R)) :
        FreeGroup (Gen k) ⧸ NsubL (TWP rels)) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨_, hqRT q, rfl⟩)
    rw [map_mul, theta_of, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, h1] at h2
    calc (QuotientGroup.mk (FreeGroup.of q) : FreeGroup (Gen k) ⧸ NsubL (TWP rels)) *
          QuotientGroup.mk R
        = QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q) *
          ((QuotientGroup.mk (FreeGroup.of q))⁻¹ * (QuotientGroup.mk R)⁻¹ *
            (QuotientGroup.mk (FreeGroup.of q) * QuotientGroup.mk R)) := by group
      _ = QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q) := by rw [h2, mul_one]
  induction g using FreeGroup.induction_on with
  | C1 => simp
  | of q => exact hgen q
  | inv_of q h =>
    rw [QuotientGroup.mk_inv]
    calc (QuotientGroup.mk (FreeGroup.of q))⁻¹ * QuotientGroup.mk R
        = (QuotientGroup.mk (FreeGroup.of q))⁻¹ *
            (QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q)) *
          (QuotientGroup.mk (FreeGroup.of q))⁻¹ := by group
      _ = (QuotientGroup.mk (FreeGroup.of q))⁻¹ *
            (QuotientGroup.mk (FreeGroup.of q) * QuotientGroup.mk R) *
          (QuotientGroup.mk (FreeGroup.of q))⁻¹ := by rw [h]
      _ = _ := by group
  | mul x y hx hy =>
    rw [QuotientGroup.mk_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- **`u = 1` in `G` ⟺ `[x, substP u] ∈ N`** for trim T1 (Tang's (2.1) together with the embedding
`G ↪ G₀`). -/
theorem isTrivial_iff_mem_NP (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔ wOfP u ∈ NsubL (TWP rels) := by
  constructor
  · intro hu
    let Z : Subgroup (FreeGroup (Gen k)) :=
      (Subgroup.center (FreeGroup (Gen k) ⧸ NsubL (TWP rels))).comap
        (QuotientGroup.mk' (NsubL (TWP rels)))
    have hZn : Z.Normal := Subgroup.Normal.comap inferInstance _
    have hR : {R | ∃ r ∈ rels, substP k (FreeGroup.mk r) = R} ⊆ (Z : Set (FreeGroup (Gen k))) := by
      rintro _ ⟨r, hr, rfl⟩
      show QuotientGroup.mk' (NsubL (TWP rels)) (substP k (FreeGroup.mk r)) ∈ Subgroup.center _
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (NsubL (TWP rels)) z
      exact centralP_rel rels hr g
    have hsub : Subgroup.normalClosure (WordProblem.relSet rels) ≤
        (Subgroup.normalClosure {R | ∃ r ∈ rels, substP k (FreeGroup.mk r) = R}).comap
          (substP k) := by
      haveI : ((Subgroup.normalClosure {R | ∃ r ∈ rels, substP k (FreeGroup.mk r) = R}).comap
          (substP k)).Normal := Subgroup.Normal.comap Subgroup.normalClosure_normal _
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨r, hr, rfl⟩
      exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    have h1 : substP k (FreeGroup.mk u) ∈ Z :=
      Subgroup.normalClosure_le_normal hR (hsub hu)
    have h2 : QuotientGroup.mk' (NsubL (TWP rels)) (substP k (FreeGroup.mk u)) ∈
        Subgroup.center _ := h1
    rw [Subgroup.mem_center_iff] at h2
    rw [← QuotientGroup.eq_one_iff, wOfP, commutatorElement_def]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have := h2 (QuotientGroup.mk (FreeGroup.of Gen.x))
    simp only [QuotientGroup.mk'_apply] at this
    rw [this]; group
  · intro hw
    have h1 : chiP rels (wOfP u) = 1 := NsubLP_le_ker rels hw
    rw [wOfP, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, chiP_substP,
      chiP_of] at h1
    have h2 := congrArg (fun σ : Equiv.Perm (Bool × Gp rels) => σ (false, 1)) h1
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, chiGenP] at h2
    have hinv : ∀ σ : Equiv.Perm (Gp rels), (actHom σ)⁻¹ = actHom σ⁻¹ := fun σ => (map_inv _ σ).symm
    rw [hinv, inv_eq_of_mul_eq_one_right (swapB_sq (G := Gp rels))] at h2
    simp only [actHom_apply, swapB_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, MulAction.toPerm_apply, smul_eq_mul, mul_one, Prod.mk.injEq, true_and] at h2
    have h3 : (QuotientGroup.mk (FreeGroup.mk u) : Gp rels) = 1 := h2
    exact (QuotientGroup.eq_one_iff _).1 h3

end ChiP

/-! ### Eq. (membership) for trim T1 -/

/-- **Eq. (membership) for trim T1 and any letter representation `ρ`**: `u = 1` in the presented
group iff `Λ(ρ [x, substP u], 1)` is a product of the reflections in the normals `ρ.vTP rels`. -/
theorem LetterRep.isTrivial_iff_reflP (ρ : LetterRep k) (rels : List (WordProblem.Word (k + 1)))
    (u : WordProblem.Word (k + 1)) :
    WordProblem.IsTrivial rels u ↔
      ∃ l : List (Fin (mTP rels)), (l.map fun i => refl (ρ.vTP rels i)).prod = ρ.LTP rels u := by
  rw [isTrivial_iff_mem_NP, ρ.LTP_eq]
  exact ρ.mem_NL_iff_refl (hasGens_TWP rels) (wOfP u)

end Tang

/-
Axiom check (`lean/scratch-BL/AxiomsT.lean`, 2026-11-30): `isTrivial_iff_mem_NP`, `LetterRep.isTrivial_iff_reflP` depend on
[propext, Classical.choice, Quot.sound].
-/
