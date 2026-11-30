import QuiverMutation.Tang.Lam

/-!
# A fixed reflection group with undecidable membership (Track Q, milestone Q9)

Tang, *Undecidability of quiver mutation equivalence* (arXiv 2611.00158v2), §2 (from `G` on):
eq. (commutator), eq. (fibre), the representation of `(F × F) ⋊ C₂`, and eq. (membership).
See `docs/tang-undecidability/BLUEPRINT-Q.md`, §2.8.2–2.8.4.

* `theta`, `Tset` (`𝒯`), `Nsub` (`N`), `Msub` (`M`), `wOf u = [x, subst u]`.
* `mem_N_iff_mem_M`: `w ∈ N ↔ (w, 1) ∈ M` (swap invariance of `M` and the twisted diagonal
  replace the θ-invariance of `N`).
* `isTrivial_iff_mem_N`: `u = 1` in `G` iff `[x, subst u] ∈ N`. (⟸) uses a permutation
  representation `χ` of `F` on `Bool × G` built from coset-reversing involutions `T_a`
  (proof-only, `private noncomputable`); this replaces Tang's amalgamated products (`G ↪ G₀`) and the
  free-product normal form of eq. (commutator). (⟹) uses centrality of the relators in `F ⧸ N`.
* `Lam_mul`, `Smat_mul_self`, `Smat_Lam_Smat`, `refl_vec2` (Tang's `r_g`), `faithful_A`, `faithful_B`,
  `mem_M_iff_refl`, and **`isTrivial_iff_refl`** (eq. (membership)).
* `wmat_invW`, `LT_mul_inv`, `LT_inv_mul`.

The group commutator `⁅·, ·⁆` needs `open scoped commutatorElement`.
-/

namespace Tang

open Matrix
open scoped commutatorElement

variable {k : ℕ}

/-! ### `θ`, `𝒯`, `N`, `M` -/

/-- The automorphism of `F` inverting every generator. -/
def theta : FreeGroup (Gen k) →* FreeGroup (Gen k) := FreeGroup.lift fun q => (FreeGroup.of q)⁻¹

lemma theta_of (q : Gen k) : theta (FreeGroup.of q) = (FreeGroup.of q)⁻¹ := FreeGroup.lift_apply_of

lemma theta_theta (g : FreeGroup (Gen k)) : theta (theta g) = g := by
  have : (theta (k := k)).comp theta = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun q => by simp [theta_of]
  exact DFunLike.congr_fun this g

lemma mem_allGens (q : Gen k) : q ∈ allGens k := by
  cases q with
  | x => simp [allGens]
  | t i => simp only [allGens, List.mem_append, List.mem_flatMap]; right; exact ⟨i, by simp, by simp⟩
  | s i => simp only [allGens, List.mem_append, List.mem_flatMap]; right; exact ⟨i, by simp, by simp⟩
  | pad e => fin_cases e <;> simp [allGens]

variable (rels : List (WordProblem.Word k))

/-- Tang's set `𝒯` (images of the words `TW rels`). -/
def Tset : Set (FreeGroup (Gen k)) := {g | ∃ w ∈ TW rels, FreeGroup.mk w = g}

/-- `N = ⟨⟨θ(g) g : g ∈ 𝒯⟩⟩`. -/
def Nsub : Subgroup (FreeGroup (Gen k)) :=
  Subgroup.normalClosure {h | ∃ g ∈ Tset rels, h = theta g * g}

instance : (Nsub rels).Normal := Subgroup.normalClosure_normal

/-- `M = ⟨(g, g⁻¹) : g ∈ 𝒯⟩ ≤ F × F`. -/
def Msub : Subgroup (FreeGroup (Gen k) × FreeGroup (Gen k)) :=
  Subgroup.closure {p | ∃ g ∈ Tset rels, p = (g, g⁻¹)}

/-- Tang's `w = [x, u]` (with `u` substituted). -/
def wOf (u : WordProblem.Word k) : FreeGroup (Gen k) :=
  ⁅FreeGroup.of (Gen.x : Gen k), subst k (FreeGroup.mk u)⁆

lemma of_mem_Tset (q : Gen k) : FreeGroup.of q ∈ Tset rels :=
  ⟨[(q, true)], List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_allGens q))),
    rfl⟩

lemma gen_mem_Msub {g : FreeGroup (Gen k)} (hg : g ∈ Tset rels) : (g, g⁻¹) ∈ Msub rels :=
  Subgroup.subset_closure ⟨g, hg, rfl⟩

lemma Msub_swap {p : FreeGroup (Gen k) × FreeGroup (Gen k)} (hp : p ∈ Msub rels) :
    p.swap ∈ Msub rels := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have : (g, g⁻¹).swap = (g, g⁻¹)⁻¹ := by simp
    rw [this]; exact inv_mem (gen_mem_Msub rels hg)
  | one => exact one_mem _
  | mul x y _ _ hx hy => simpa using mul_mem hx hy
  | inv x _ hx => simpa using inv_mem hx

lemma diag_mem_Msub (a : FreeGroup (Gen k)) : (a, theta a) ∈ Msub rels := by
  induction a using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact one_mem (Msub rels)
  | of q => rw [theta_of]; exact gen_mem_Msub rels (of_mem_Tset rels q)
  | inv_of q h => rw [map_inv]; simpa using inv_mem h
  | mul x y hx hy => rw [map_mul]; simpa using mul_mem hx hy

/-- `w ∈ N ↔ (w, 1) ∈ M` (Tang's eq. (fibre), in the form needed). -/
theorem mem_N_iff_mem_M (w : FreeGroup (Gen k)) : w ∈ Nsub rels ↔ (w, 1) ∈ Msub rels := by
  constructor
  · intro hw
    let Q : Subgroup (FreeGroup (Gen k)) := (Msub rels).comap (MonoidHom.inr _ _)
    have hQ : ∀ c, c ∈ Q ↔ (1, c) ∈ Msub rels := fun c => Iff.rfl
    have hQn : Q.Normal := ⟨fun c hc b => by
      rw [hQ] at hc ⊢
      have := mul_mem (mul_mem (diag_mem_Msub rels (theta b)) hc)
        (inv_mem (diag_mem_Msub rels (theta b)))
      simpa [theta_theta] using this⟩
    have hgen : {h | ∃ g ∈ Tset rels, h = theta g * g} ⊆ (Q : Set (FreeGroup (Gen k))) := by
      rintro _ ⟨g, hg, rfl⟩
      show (1, theta g * g) ∈ Msub rels
      have a1 : (g, theta g)⁻¹ * (g, g⁻¹) ∈ Msub rels :=
        mul_mem (inv_mem (diag_mem_Msub rels g)) (gen_mem_Msub rels hg)
      have a2 := mul_mem (mul_mem (diag_mem_Msub rels g) (inv_mem a1)) (inv_mem (diag_mem_Msub rels g))
      convert a2 using 1
      ext <;> simp [mul_assoc]
    have h1 : w ∈ Q := Subgroup.normalClosure_le_normal hgen hw
    rw [hQ] at h1
    simpa using Msub_swap rels h1
  · intro hw
    let f₁ : FreeGroup (Gen k) × FreeGroup (Gen k) →* FreeGroup (Gen k) ⧸ Nsub rels :=
      (QuotientGroup.mk' (Nsub rels)).comp (theta.comp (MonoidHom.fst _ _))
    let f₂ : FreeGroup (Gen k) × FreeGroup (Gen k) →* FreeGroup (Gen k) ⧸ Nsub rels :=
      (QuotientGroup.mk' (Nsub rels)).comp (MonoidHom.snd _ _)
    have hle : Msub rels ≤ MonoidHom.eqLocus f₁ f₂ := by
      rw [Msub, Subgroup.closure_le]
      rintro _ ⟨g, hg, rfl⟩
      show (QuotientGroup.mk (theta g) : FreeGroup (Gen k) ⧸ Nsub rels) = QuotientGroup.mk g⁻¹
      rw [QuotientGroup.eq]
      have h0 : theta g * g ∈ Nsub rels := Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
      have h1 := (Subgroup.normalClosure_normal).conj_mem _ h0 g
      have h2 := inv_mem h1
      convert h2 using 1
      group
    have h1 := hle (Msub_swap rels hw)
    have h2 : (QuotientGroup.mk (theta (1 : FreeGroup (Gen k))) : FreeGroup (Gen k) ⧸ Nsub rels) =
        QuotientGroup.mk w := h1
    rw [map_one, QuotientGroup.mk_one, eq_comm, QuotientGroup.eq_one_iff] at h2
    exact h2


/-! ### Permutation representations (replace `PushoutI` and free-product normal forms) -/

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

/-- Act by a permutation on the `true` component of `Bool × G`. -/
def actHom : Equiv.Perm G →* Equiv.Perm (Bool × G) where
  toFun σ :=
    { toFun := fun p => (p.1, if p.1 then σ p.2 else p.2)
      invFun := fun p => (p.1, if p.1 then σ.symm p.2 else p.2)
      left_inv := by rintro ⟨b, h⟩; cases b <;> simp
      right_inv := by rintro ⟨b, h⟩; cases b <;> simp }
  map_one' := by ext ⟨b, h⟩ <;> cases b <;> rfl
  map_mul' σ τ := by ext ⟨b, h⟩ <;> cases b <;> rfl

omit [Group G] in
@[simp] lemma actHom_apply (σ : Equiv.Perm G) (p : Bool × G) :
    actHom σ p = (p.1, if p.1 then σ p.2 else p.2) := rfl

/-- Flip the `Bool` component. -/
def swapB : Equiv.Perm (Bool × G) :=
  { toFun := fun p => (!p.1, p.2)
    invFun := fun p => (!p.1, p.2)
    left_inv := by rintro ⟨b, h⟩; simp
    right_inv := by rintro ⟨b, h⟩; simp }

omit [Group G] in
@[simp] lemma swapB_apply (p : Bool × G) : (swapB : Equiv.Perm (Bool × G)) p = (!p.1, p.2) := rfl

omit [Group G] in
lemma swapB_sq : (swapB : Equiv.Perm (Bool × G)) * swapB = 1 := by
  ext ⟨b, h⟩ <;> simp

end PermRep

section Chi

variable (rels : List (WordProblem.Word k))

/-- The presented group `G`. -/
abbrev Gp := FreeGroup (Fin k) ⧸ Subgroup.normalClosure (WordProblem.relSet rels)

/-- The image of generator `a_i` in `G`. -/
abbrev ai (i : Fin k) : Gp rels := QuotientGroup.mk (FreeGroup.of i)

/-- The generator images of `χ` (proof-only). -/
private noncomputable def chiGen : Gen k → Equiv.Perm (Bool × Gp rels)
  | .x => swapB
  | .t i => actHom (cTperm (ai rels i))
  | .s i => actHom (cTperm (ai rels i) * MulAction.toPerm (ai rels i))
  | .pad _ => 1

/-- `χ : F → Perm (Bool × G)` (proof-only). -/
private noncomputable def chi : FreeGroup (Gen k) →* Equiv.Perm (Bool × Gp rels) :=
  FreeGroup.lift (chiGen rels)

private lemma chiGen_sq (q : Gen k) : chiGen rels q * chiGen rels q = 1 := by
  cases q with
  | x => exact swapB_sq
  | t i => simp only [chiGen]; rw [← map_mul, cTperm_sq, map_one]
  | s i => simp only [chiGen]; rw [← map_mul, cTL_sq, map_one]
  | pad e => simp [chiGen]

private lemma chi_theta (g : FreeGroup (Gen k)) : chi rels (theta g) = chi rels g := by
  have : (chi rels).comp theta = chi rels := FreeGroup.ext_hom _ _ fun q => by
    simp only [MonoidHom.comp_apply, theta_of, map_inv, chi, FreeGroup.lift_apply_of]
    exact inv_eq_of_mul_eq_one_right (chiGen_sq rels q)
  exact DFunLike.congr_fun this g

private lemma chi_subst (v : FreeGroup (Fin k)) :
    chi rels (subst k v) = actHom (MulAction.toPerm (QuotientGroup.mk v : Gp rels)) := by
  have : (chi rels).comp (subst k) =
      (actHom.comp (MulAction.toPermHom (Gp rels) (Gp rels))).comp
        (QuotientGroup.mk' (Subgroup.normalClosure (WordProblem.relSet rels))) :=
    FreeGroup.ext_hom _ _ fun i => by
      simp only [MonoidHom.comp_apply, subst, FreeGroup.lift_apply_of, map_mul, chi, chiGen]
      refine Equiv.ext fun p => ?_
      rcases p with ⟨b, h⟩
      cases b
      · rfl
      · show (true, cT (ai rels i) (cT (ai rels i) (ai rels i • h))) = (true, ai rels i • h)
        rw [cT_cT]
  exact DFunLike.congr_fun this v

private lemma chi_rel {r : WordProblem.Word k} (hr : r ∈ rels) :
    chi rels (subst k (FreeGroup.mk r)) = 1 := by
  rw [chi_subst]
  have : (QuotientGroup.mk (FreeGroup.mk r) : Gp rels) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure (WordProblem.mk_mem_relSet hr))
  have h1 : MulAction.toPerm (1 : Gp rels) = (1 : Equiv.Perm (Gp rels)) := by ext; simp
  rw [this, h1, map_one]

private lemma chi_sq_of_mem_Tset {g : FreeGroup (Gen k)} (hg : g ∈ Tset rels) :
    chi rels g * chi rels g = 1 := by
  obtain ⟨w, hw, rfl⟩ := hg
  simp only [TW, List.mem_append, List.mem_map, List.mem_flatMap] at hw
  rcases hw with (⟨q, _, rfl⟩ | ⟨r, hr, rfl⟩) | ⟨q, _, w', ⟨r, hr, rfl⟩, rfl⟩
  · exact chiGen_sq rels q
  · rw [mk_substW, chi_rel rels hr, one_mul]
  · rw [mk_cons, mk_substW, map_mul, chi_rel rels hr, mul_one]
    exact chiGen_sq rels q

private lemma Nsub_le_ker : Nsub rels ≤ (chi rels).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨g, hg, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, chi_theta]
  exact chi_sq_of_mem_Tset rels hg

/-- The image of `R ∈ 𝓡` is central in `F ⧸ N`. -/
private lemma central_rel {r : WordProblem.Word k} (hr : r ∈ rels) (g : FreeGroup (Gen k)) :
    (QuotientGroup.mk g : FreeGroup (Gen k) ⧸ Nsub rels) * QuotientGroup.mk (subst k (FreeGroup.mk r)) =
      QuotientGroup.mk (subst k (FreeGroup.mk r)) * QuotientGroup.mk g := by
  set R := subst k (FreeGroup.mk r) with hR
  have hRT : R ∈ Tset rels :=
    ⟨substW r, List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)), mk_substW r⟩
  have hqRT : ∀ q : Gen k, FreeGroup.of q * R ∈ Tset rels := by
    intro q
    refine ⟨(q, true) :: substW r, List.mem_append_right _ ?_, ?_⟩
    · exact List.mem_flatMap.2 ⟨q, mem_allGens q, List.mem_map_of_mem (List.mem_map_of_mem hr)⟩
    · rw [mk_cons, mk_substW]; rfl
  have h1 : (QuotientGroup.mk (theta R) : FreeGroup (Gen k) ⧸ Nsub rels) = (QuotientGroup.mk R)⁻¹ := by
    rw [← QuotientGroup.mk_inv, QuotientGroup.eq]
    have h0 : theta R * R ∈ Nsub rels := Subgroup.subset_normalClosure ⟨R, hRT, rfl⟩
    have h0' := (inferInstance : (Nsub rels).Normal).conj_mem _ (inv_mem h0) (theta R)⁻¹
    convert h0' using 1
    group
  have hgen : ∀ q : Gen k, (QuotientGroup.mk (FreeGroup.of q) : FreeGroup (Gen k) ⧸ Nsub rels) *
      QuotientGroup.mk R = QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q) := by
    intro q
    have h2 : (QuotientGroup.mk (theta (FreeGroup.of q * R) * (FreeGroup.of q * R)) :
        FreeGroup (Gen k) ⧸ Nsub rels) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨_, hqRT q, rfl⟩)
    rw [map_mul, theta_of, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, h1] at h2
    calc (QuotientGroup.mk (FreeGroup.of q) : FreeGroup (Gen k) ⧸ Nsub rels) * QuotientGroup.mk R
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
        = (QuotientGroup.mk (FreeGroup.of q))⁻¹ * (QuotientGroup.mk R * QuotientGroup.mk (FreeGroup.of q)) *
          (QuotientGroup.mk (FreeGroup.of q))⁻¹ := by group
      _ = (QuotientGroup.mk (FreeGroup.of q))⁻¹ * (QuotientGroup.mk (FreeGroup.of q) * QuotientGroup.mk R) *
          (QuotientGroup.mk (FreeGroup.of q))⁻¹ := by rw [h]
      _ = _ := by group
  | mul x y hx hy =>
    rw [QuotientGroup.mk_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

/-- **`u = 1` in `G` ⟺ `[x, u] ∈ N`** (Tang's (2.1) together with the embedding `G ↪ G₀`). -/
theorem isTrivial_iff_mem_N (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔ wOf u ∈ Nsub rels := by
  constructor
  · intro hu
    let Z : Subgroup (FreeGroup (Gen k)) :=
      (Subgroup.center (FreeGroup (Gen k) ⧸ Nsub rels)).comap (QuotientGroup.mk' (Nsub rels))
    have hZn : Z.Normal := Subgroup.Normal.comap inferInstance _
    have hR : {R | ∃ r ∈ rels, subst k (FreeGroup.mk r) = R} ⊆ (Z : Set (FreeGroup (Gen k))) := by
      rintro _ ⟨r, hr, rfl⟩
      show QuotientGroup.mk' (Nsub rels) (subst k (FreeGroup.mk r)) ∈ Subgroup.center _
      rw [Subgroup.mem_center_iff]
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Nsub rels) z
      exact central_rel rels hr g
    have hsub : Subgroup.normalClosure (WordProblem.relSet rels) ≤
        (Subgroup.normalClosure {R | ∃ r ∈ rels, subst k (FreeGroup.mk r) = R}).comap (subst k) := by
      haveI : ((Subgroup.normalClosure {R | ∃ r ∈ rels, subst k (FreeGroup.mk r) = R}).comap
          (subst k)).Normal := Subgroup.Normal.comap Subgroup.normalClosure_normal _
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨r, hr, rfl⟩
      exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩
    have h1 : subst k (FreeGroup.mk u) ∈ Z :=
      Subgroup.normalClosure_le_normal hR (hsub hu)
    have h2 : QuotientGroup.mk' (Nsub rels) (subst k (FreeGroup.mk u)) ∈ Subgroup.center _ := h1
    rw [Subgroup.mem_center_iff] at h2
    rw [← QuotientGroup.eq_one_iff, wOf, commutatorElement_def]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    have := h2 (QuotientGroup.mk (FreeGroup.of Gen.x))
    simp only [QuotientGroup.mk'_apply] at this
    rw [this]; group
  · intro hw
    have h1 : chi rels (wOf u) = 1 := Nsub_le_ker rels hw
    rw [wOf, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, chi_subst] at h1
    have h2 := congrArg (fun σ : Equiv.Perm (Bool × Gp rels) => σ (false, 1)) h1
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, chi, FreeGroup.lift_apply_of, chiGen] at h2
    have hinv : ∀ σ : Equiv.Perm (Gp rels), (actHom σ)⁻¹ = actHom σ⁻¹ := fun σ => (map_inv _ σ).symm
    rw [hinv, inv_eq_of_mul_eq_one_right (swapB_sq (G := Gp rels))] at h2
    simp only [actHom_apply, swapB_apply, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, MulAction.toPerm_apply, smul_eq_mul, mul_one, Prod.mk.injEq, true_and] at h2
    have h3 : (QuotientGroup.mk (FreeGroup.mk u) : Gp rels) = 1 := h2
    exact (QuotientGroup.eq_one_iff _).1 h3

end Chi


/-! ### The representation of `(F × F) ⋊ C₂` on `2 × 2` matrices -/

/-- `vec X` (Tang's order `(a, b, c, d)`). -/
def vec2 (X : Matrix (Fin 2) (Fin 2) ℤ) : V4 → ℤ := fun q => X q.1 q.2

/-- The matrix of `X ↦ −adj X` (`= r_1`). -/
def Smat : Matrix V4 V4 ℤ := refl (vec2 1)

@[simp] lemma adj2_00 (a : Matrix (Fin 2) (Fin 2) ℤ) : adj2 a 0 0 = a 1 1 := rfl
@[simp] lemma adj2_01 (a : Matrix (Fin 2) (Fin 2) ℤ) : adj2 a 0 1 = -a 0 1 := rfl
@[simp] lemma adj2_10 (a : Matrix (Fin 2) (Fin 2) ℤ) : adj2 a 1 0 = -a 1 0 := rfl
@[simp] lemma adj2_11 (a : Matrix (Fin 2) (Fin 2) ℤ) : adj2 a 1 1 = a 0 0 := rfl

lemma Lam_mul (a a' b b' : Matrix (Fin 2) (Fin 2) ℤ) :
    Lam (a * a') (b * b') = Lam a b * Lam a' b' := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Lam, Matrix.mul_apply, sum_V4, Fin.sum_univ_two] <;> ring

lemma Lam_one : Lam 1 1 = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Lam]

lemma Smat_mul_self : Smat * Smat = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Smat, refl, jvec, vec2, Matrix.mul_apply, sum_V4]

lemma Smat_Lam_Smat (a b : Matrix (Fin 2) (Fin 2) ℤ) : Smat * Lam a b * Smat = Lam b a := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Smat, refl, jvec, vec2, Lam, Matrix.mul_apply, sum_V4] <;> ring

/-- Tang's `r_g = (X ↦ −g adj(X) g)`: `refl (vec g) = Lam g (adj g) · Smat` for `det g = 1`. -/
lemma refl_vec2 {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    refl (vec2 g) = Lam g (adj2 g) * Smat := by
  rw [det_fin_two] at hg
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Smat, refl, jvec, vec2, Lam, Matrix.mul_apply, sum_V4] <;>
    first | ring1 | linear_combination hg | linear_combination -hg

/-- `Λ̂ (a, b) = Lam (φ a) (φ b)`. -/
def Lhat (p : FreeGroup (Gen k) × FreeGroup (Gen k)) : Matrix V4 V4 ℤ :=
  Lam ((phi k p.1 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    ((phi k p.2 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)

lemma Lhat_mul (p q : FreeGroup (Gen k) × FreeGroup (Gen k)) : Lhat (p * q) = Lhat p * Lhat q := by
  simp only [Lhat, Prod.fst_mul, Prod.snd_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Lam_mul]

lemma Lhat_one : Lhat (1 : FreeGroup (Gen k) × FreeGroup (Gen k)) = 1 := by
  simp only [Lhat, Prod.fst_one, Prod.snd_one, map_one, Matrix.SpecialLinearGroup.coe_one, Lam_one]

lemma Smat_Lhat_Smat (p : FreeGroup (Gen k) × FreeGroup (Gen k)) : Smat * Lhat p * Smat = Lhat p.swap :=
  Smat_Lam_Smat _ _

lemma coe_phi_inv (g : FreeGroup (Gen k)) :
    ((phi k g⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      adj2 ((phi k g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, adj2_eq_adjugate]

lemma Lhat_gen (g : FreeGroup (Gen k)) :
    Lhat (g, g⁻¹) * Smat = refl (vec2 ((phi k g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [refl_vec2 (Matrix.SpecialLinearGroup.det_coe _), Lhat, coe_phi_inv]

lemma Lhat_gen' (g : FreeGroup (Gen k)) :
    Lhat (g, g⁻¹) = refl (vec2 ((phi k g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) * Smat := by
  rw [← Lhat_gen, mul_assoc, Smat_mul_self, mul_one]

lemma Lhat_gen_inv (g : FreeGroup (Gen k)) :
    Lhat (g⁻¹, g) = Smat * refl (vec2 ((phi k g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have : (g⁻¹, g) = (g, g⁻¹).swap := rfl
  rw [this, ← Smat_Lhat_Smat, Lhat_gen', mul_assoc, mul_assoc, Smat_mul_self, mul_one]

/-! ### Faithfulness -/

/-- Case `Λ(w, 1) = Λ(a, b)`: then `w = a` and `b = 1` (using `b ∈ Γ(4)`). -/
lemma faithful_A {W A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) (hB : B.det = 1)
    (hB4 : ((B 1 1 : ℤ) : ZMod 4) = 1) (h : Lam W 1 = Lam A B) : W = A ∧ B = 1 := by
  have e : ∀ i j k l : Fin 2, W i k * adj2 1 l j = A i k * adj2 B l j :=
    fun i j k l => congrFun (congrFun h (i, j)) (k, l)
  rw [det_fin_two] at hA hB
  have e1 := e 0 0 0 1; have e2 := e 1 0 0 1; have e3 := e 0 0 1 1; have e4 := e 1 0 1 1
  have f1 := e 0 1 0 0; have f2 := e 1 1 0 0; have f3 := e 0 1 1 0; have f4 := e 1 1 1 0
  have g1 := e 0 0 0 0; have g2 := e 1 0 0 0; have g3 := e 0 0 1 0; have g4 := e 1 0 1 0
  have k1 := e 0 1 0 1
  simp [adj2] at e1 e2 e3 e4 f1 f2 f3 f4 g1 g2 g3 g4 k1
  have hB10 : B 1 0 = 0 := by
    by_contra hb
    rw [e1.resolve_right hb, e2.resolve_right hb, e3.resolve_right hb, e4.resolve_right hb] at hA
    simp at hA
  have hB01 : B 0 1 = 0 := by
    by_contra hb
    rw [f1.resolve_right hb, f2.resolve_right hb, f3.resolve_right hb, f4.resolve_right hb] at hA
    simp at hA
  have hdiag : B 1 1 = B 0 0 := by
    by_contra hb
    have hb' : B 1 1 - B 0 0 ≠ 0 := sub_ne_zero.2 hb
    have a00 : A 0 0 = 0 := (mul_eq_zero.1 (show A 0 0 * (B 1 1 - B 0 0) = 0 by
      linear_combination k1 - g1)).resolve_right hb'
    have hk2 := e 1 1 0 1; have hk3 := e 0 1 1 1; have hk4 := e 1 1 1 1
    simp [adj2] at hk2 hk3 hk4
    have a10 : A 1 0 = 0 := (mul_eq_zero.1 (show A 1 0 * (B 1 1 - B 0 0) = 0 by
      linear_combination hk2 - g2)).resolve_right hb'
    have a01 : A 0 1 = 0 := (mul_eq_zero.1 (show A 0 1 * (B 1 1 - B 0 0) = 0 by
      linear_combination hk3 - g3)).resolve_right hb'
    have a11 : A 1 1 = 0 := (mul_eq_zero.1 (show A 1 1 * (B 1 1 - B 0 0) = 0 by
      linear_combination hk4 - g4)).resolve_right hb'
    rw [a00, a10, a01, a11] at hA
    simp at hA
  have hb11 : B 1 1 = 1 := by
    have hsq : (B 1 1 - 1) * (B 1 1 + 1) = 0 := by
      rw [hB10, hB01, ← hdiag] at hB; linear_combination hB
    rcases mul_eq_zero.1 hsq with h1 | h1
    · linarith
    · have : B 1 1 = -1 := by linarith
      rw [this] at hB4
      exact absurd hB4 (by decide)
  refine ⟨?_, ?_⟩
  · ext i k
    fin_cases i <;> fin_cases k <;> simp [g1, g2, g3, g4, hb11]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [hB10, hB01, hb11, ← hdiag]

/-- Case `Λ(w, 1) = Λ(a, b) · Smat` is impossible (replaces Tang's determinant argument). -/
lemma faithful_B {W A B : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det = 1) (hB : B.det = 1)
    (h : Lam W 1 = Lam A B * Smat) : False := by
  have e : ∀ i j k l : Fin 2, Lam W 1 (i, j) (k, l) = (Lam A B * Smat) (i, j) (k, l) :=
    fun i j k l => congrFun (congrFun h (i, j)) (k, l)
  rw [det_fin_two] at hA hB
  have e1 := e 0 0 0 1; have e2 := e 1 0 0 1; have e3 := e 0 0 1 1; have e4 := e 1 0 1 1
  simp [Lam, Smat, refl, jvec, vec2, Matrix.mul_apply, sum_V4, adj2] at e1 e2 e3 e4
  have hB10 : B 1 0 = 0 := by
    by_contra hb
    rw [e1.resolve_right hb, e2.resolve_right hb] at hA
    simp at hA
  have hB11 : B 1 1 = 0 := by
    by_contra hb
    rw [e3.resolve_right hb, e4.resolve_right hb] at hA
    simp at hA
  rw [hB10, hB11] at hB
  simp at hB

/-! ### Membership in the reflection group -/

section Refl

variable (rels : List (WordProblem.Word k))

lemma vT_eq_vec2 (i : Fin (mT rels)) : vT rels i = vec2 (wmat ((gList rels).get i)) := rfl

lemma refl_vT_eq (i : Fin (mT rels)) :
    ∃ g, (g, g⁻¹) ∈ Msub rels ∧ refl (vT rels i) = Lhat (g, g⁻¹) * Smat := by
  refine ⟨FreeGroup.mk ((gList rels).get i), ?_, ?_⟩
  · have hmem : (gList rels).get i ∈ gList rels := List.get_mem _ _
    rcases List.mem_cons.1 hmem with h0 | h0
    · rw [h0]; exact one_mem (Msub rels)
    · exact gen_mem_Msub rels ⟨_, h0, rfl⟩
  · rw [Lhat_gen, vT_eq_vec2, wmat_eq_phi]

lemma refl_mem_of_Tset {g : FreeGroup (Gen k)} (hg : g ∈ Tset rels) :
    refl (vec2 ((phi k g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) ∈
      Set.range fun i => refl (vT rels i) := by
  obtain ⟨w, hw, rfl⟩ := hg
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem [] hw : w ∈ gList rels)
  refine ⟨n, ?_⟩
  show refl (vec2 (wmat (([] :: TW rels).get n))) = _
  rw [hn, wmat_eq_phi]

lemma Smat_mem : Smat ∈ Set.range fun i => refl (vT rels i) := by
  refine ⟨⟨0, by have := mT_ge rels; omega⟩, ?_⟩
  show refl (vT rels ⟨0, _⟩) = Smat
  rw [(vT_small rels).1]; rfl

/-- `Ω = Λ̂(M) ∪ Λ̂(M)·Smat` contains every product of the generating reflections. -/
lemma prod_mem_Omega : ∀ l : List (Matrix V4 V4 ℤ), (∀ y ∈ l, y ∈ Set.range fun i => refl (vT rels i)) →
    ∃ m ∈ Msub rels, l.prod = Lhat m ∨ l.prod = Lhat m * Smat
  | [], _ => ⟨1, one_mem _, Or.inl (by rw [Lhat_one]; rfl)⟩
  | y :: l, hl => by
    obtain ⟨m, hm, hprod⟩ := prod_mem_Omega l (fun z hz => hl z (by simp [hz]))
    obtain ⟨i, rfl⟩ := hl y (by simp)
    obtain ⟨g, hg, hy⟩ := refl_vT_eq rels i
    have hm' : (g, g⁻¹) * m.swap ∈ Msub rels := mul_mem hg (Msub_swap rels hm)
    have key : refl (vT rels i) * Lhat m = Lhat ((g, g⁻¹) * m.swap) * Smat := by
      rw [hy, Lhat_mul, ← Smat_Lhat_Smat]
      simp only [mul_assoc, Smat_mul_self, mul_one]
    refine ⟨(g, g⁻¹) * m.swap, hm', ?_⟩
    rw [List.prod_cons]
    rcases hprod with h | h
    · right; rw [h, key]
    · left; rw [h, ← mul_assoc, key, mul_assoc, Smat_mul_self, mul_one]

/-- **`(w, 1) ∈ M ⟺ Λ(w, 1)` lies in the reflection group `K₀`** (both cases of the faithfulness). -/
theorem mem_M_iff_refl (w : FreeGroup (Gen k)) :
    (w, 1) ∈ Msub rels ↔
      Lam ((phi k w : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 ∈
        Submonoid.closure (Set.range fun i => refl (vT rels i)) := by
  have hLw : Lam ((phi k w : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 = Lhat (w, 1) := by
    simp [Lhat]
  constructor
  · intro hw
    rw [hLw]
    have key : ∀ y ∈ Msub rels, Lhat y ∈ Submonoid.closure (Set.range fun i => refl (vT rels i)) := by
      intro y hy
      induction hy using Subgroup.closure_induction_left with
      | one => rw [Lhat_one]; exact one_mem _
      | mul_left x hx y _ ih =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [Lhat_mul, Lhat_gen']
        exact mul_mem (mul_mem (Submonoid.subset_closure (refl_mem_of_Tset rels hg))
          (Submonoid.subset_closure (Smat_mem rels))) ih
      | inv_mul_cancel x hx y _ ih =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [Lhat_mul, Prod.inv_mk, inv_inv, Lhat_gen_inv]
        exact mul_mem (mul_mem (Submonoid.subset_closure (Smat_mem rels))
          (Submonoid.subset_closure (refl_mem_of_Tset rels hg))) ih
    exact key _ hw
  · intro h
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure h
    obtain ⟨m, hm, hcase⟩ := prod_mem_Omega rels l hl
    rw [hprod] at hcase
    rcases hcase with hA | hB
    · obtain ⟨h1, h2⟩ := faithful_A (Matrix.SpecialLinearGroup.det_coe _)
        (Matrix.SpecialLinearGroup.det_coe _)
        (CongruenceSubgroup.Gamma_mem.1 (phi_mem_gamma4 k m.2)).2.2.2 (by rw [hA]; rfl)
      have hw : w = m.1 := phi_injective k (Matrix.SpecialLinearGroup.ext _ _ fun i j => by rw [h1])
      have hb : m.2 = 1 := phi_injective k (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [h2, map_one]; rfl)
      have : (w, (1 : FreeGroup (Gen k))) = m := Prod.ext hw hb.symm
      rw [this]; exact hm
    · exact (faithful_B (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
        (by rw [hB]; rfl)).elim

lemma mem_closure_range_iff {M ι : Type*} [Monoid M] (f : ι → M) (x : M) :
    x ∈ Submonoid.closure (Set.range f) ↔ ∃ l : List ι, (l.map f).prod = x := by
  constructor
  · intro hx
    obtain ⟨L, hL, rfl⟩ := Submonoid.exists_list_of_mem_closure hx
    have : ∀ L : List M, (∀ y ∈ L, y ∈ Set.range f) → ∃ l : List ι, l.map f = L := by
      intro L
      induction L with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons y L ih =>
        intro h
        obtain ⟨i, hi⟩ := h y (by simp)
        obtain ⟨l, hl⟩ := ih (fun z hz => h z (by simp [hz]))
        exact ⟨i :: l, by simp [hi, hl]⟩
    obtain ⟨l, hl⟩ := this L hL
    exact ⟨l, by rw [hl]⟩
  · rintro ⟨l, rfl⟩
    exact Submonoid.list_prod_mem _ fun y hy => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
      exact Submonoid.subset_closure ⟨i, rfl⟩

lemma LT_eq (u : WordProblem.Word k) :
    LT rels u = Lam ((phi k (wOf u) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
  rw [LT, wmat_eq_phi, mk_commW]; rfl

/-- **Eq. (membership)**: `u = 1` in the presented group iff `Λ(w, 1)` is a product of the reflections
`r_{g_i}`. -/
theorem isTrivial_iff_refl (u : WordProblem.Word k) :
    WordProblem.IsTrivial rels u ↔
      ∃ l : List (Fin (mT rels)), (l.map fun i => refl (vT rels i)).prod = LT rels u := by
  rw [isTrivial_iff_mem_N, mem_N_iff_mem_M, mem_M_iff_refl, LT_eq, mem_closure_range_iff]

end Refl

/-! ### Inverses -/

theorem wmat_invW (w : GWord k) : wmat (invW w) = adj2 (wmat w) := by
  rw [wmat_eq_phi, wmat_eq_phi, mk_invW, map_inv, Matrix.SpecialLinearGroup.coe_inv, adj2_eq_adjugate]

theorem LT_mul_inv (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    LT rels u * Lam (adj2 (wmat (commW u))) 1 = 1 := by
  rw [LT, ← Lam_mul, adj2_eq_adjugate, mul_adjugate, det_wmat, one_smul, one_mul, Lam_one]

theorem LT_inv_mul (rels : List (WordProblem.Word k)) (u : WordProblem.Word k) :
    Lam (adj2 (wmat (commW u))) 1 * LT rels u = 1 := by
  rw [LT, ← Lam_mul, adj2_eq_adjugate, adjugate_mul, det_wmat, one_smul, one_mul, Lam_one]

end Tang
