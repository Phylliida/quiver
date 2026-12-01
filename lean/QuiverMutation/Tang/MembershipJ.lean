import QuiverMutation.Tang.LetterRep
import QuiverMutation.Tang.SC2Mod4

/-!
# Eq. (membership) over an arbitrary alphabet (SC-M6, rank-2 generic layer)

`docs/small-cancellation/BLUEPRINT-SC.md`, §1.1 and §5.4. A copy of the generic part of `Tang/MembershipN.lean` and
`Tang/LetterRep.lean` with the alphabet `Gen k` replaced by an arbitrary type `A` (used with `A = Fin 2`, the letters
`α, β` of the even subgroup of `C₂ * C₂ * C₂`):

* `thetaA` (every letter inverted), `TsetJ`, `NsubJ`, `MsubJ`, `HasGensJ`, `mem_NJ_iff_mem_MJ`;
* `RepJ A`: computable letter matrices of determinant `1` whose lift is injective with image in `Γ(4)` — **no
  spanning field** (with two letters the head normals `1, α, β` never span; the span is checked per instance);
* `RepJ.mem_NJ_iff_refl`: `w ∈ N ⟺ Λ(ρ w, 1)` is a product of the reflections in the normals of `[] :: TL`;
* `RepJ.frameHyp_vJ`: `FrameHyp` for the normals of any list, given the spanning condition;
* the congruences `vJ_mod4`, `lamJ_mod4` used by `refl_iff_mutEquivSC2m`.
-/

namespace Tang

open Matrix
open scoped commutatorElement

variable {A : Type}

/-- Words over the alphabet `A`. -/
abbrev AWord (A : Type) := List (A × Bool)

/-- The formal inverse of a word. -/
def invA (w : AWord A) : AWord A := (w.map fun q => (q.1, !q.2)).reverse

theorem mk_invA (w : AWord A) : FreeGroup.mk (invA w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

/-- The automorphism inverting every letter. -/
def thetaA : FreeGroup A →* FreeGroup A := FreeGroup.lift fun q => (FreeGroup.of q)⁻¹

lemma thetaA_of (q : A) : thetaA (FreeGroup.of q) = (FreeGroup.of q)⁻¹ := FreeGroup.lift_apply_of

lemma thetaA_thetaA (g : FreeGroup A) : thetaA (thetaA g) = g := by
  have : (thetaA (A := A)).comp thetaA = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun q => by simp [thetaA_of]
  exact DFunLike.congr_fun this g

/-! ### `𝒯`, `N`, `M` -/

section Generic

variable (TL : List (AWord A))

/-- The set `𝒯` of a list of words. -/
def TsetJ : Set (FreeGroup A) := {g | ∃ w ∈ TL, FreeGroup.mk w = g}

/-- `N = ⟨⟨θ(g) g : g ∈ 𝒯⟩⟩`. -/
def NsubJ : Subgroup (FreeGroup A) :=
  Subgroup.normalClosure {h | ∃ g ∈ TsetJ TL, h = thetaA g * g}

instance : (NsubJ TL).Normal := Subgroup.normalClosure_normal

/-- `M = ⟨(g, g⁻¹) : g ∈ 𝒯⟩ ≤ F × F`. -/
def MsubJ : Subgroup (FreeGroup A × FreeGroup A) :=
  Subgroup.closure {p | ∃ g ∈ TsetJ TL, p = (g, g⁻¹)}

/-- Every letter is a word of `TL`. -/
def HasGensJ : Prop := ∀ q : A, [(q, true)] ∈ TL

lemma of_mem_TsetJ {TL : List (AWord A)} (h : HasGensJ TL) (q : A) : FreeGroup.of q ∈ TsetJ TL :=
  ⟨[(q, true)], h q, rfl⟩

lemma gen_mem_MsubJ {g : FreeGroup A} (hg : g ∈ TsetJ TL) : (g, g⁻¹) ∈ MsubJ TL :=
  Subgroup.subset_closure ⟨g, hg, rfl⟩

lemma MsubJ_swap {p : FreeGroup A × FreeGroup A} (hp : p ∈ MsubJ TL) : p.swap ∈ MsubJ TL := by
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have : (g, g⁻¹).swap = (g, g⁻¹)⁻¹ := by simp
    rw [this]; exact inv_mem (gen_mem_MsubJ TL hg)
  | one => exact one_mem _
  | mul x y _ _ hx hy => simpa using mul_mem hx hy
  | inv x _ hx => simpa using inv_mem hx

variable {TL} in
lemma diag_mem_MsubJ (h : HasGensJ TL) (a : FreeGroup A) : (a, thetaA a) ∈ MsubJ TL := by
  induction a using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact one_mem (MsubJ TL)
  | of q => rw [thetaA_of]; exact gen_mem_MsubJ TL (of_mem_TsetJ h q)
  | inv_of q h => rw [map_inv]; simpa using inv_mem h
  | mul x y hx hy => rw [map_mul]; simpa using mul_mem hx hy

variable {TL} in
/-- `w ∈ N ↔ (w, 1) ∈ M`, for any `TL` containing the letters. -/
theorem mem_NJ_iff_mem_MJ (h : HasGensJ TL) (w : FreeGroup A) :
    w ∈ NsubJ TL ↔ (w, 1) ∈ MsubJ TL := by
  constructor
  · intro hw
    let Q : Subgroup (FreeGroup A) := (MsubJ TL).comap (MonoidHom.inr _ _)
    have hQ : ∀ c, c ∈ Q ↔ (1, c) ∈ MsubJ TL := fun c => Iff.rfl
    have hQn : Q.Normal := ⟨fun c hc b => by
      rw [hQ] at hc ⊢
      have := mul_mem (mul_mem (diag_mem_MsubJ h (thetaA b)) hc)
        (inv_mem (diag_mem_MsubJ h (thetaA b)))
      simpa [thetaA_thetaA] using this⟩
    have hgen : {h | ∃ g ∈ TsetJ TL, h = thetaA g * g} ⊆ (Q : Set (FreeGroup A)) := by
      rintro _ ⟨g, hg, rfl⟩
      show (1, thetaA g * g) ∈ MsubJ TL
      have a1 : (g, thetaA g)⁻¹ * (g, g⁻¹) ∈ MsubJ TL :=
        mul_mem (inv_mem (diag_mem_MsubJ h g)) (gen_mem_MsubJ TL hg)
      have a2 := mul_mem (mul_mem (diag_mem_MsubJ h g) (inv_mem a1)) (inv_mem (diag_mem_MsubJ h g))
      convert a2 using 1
      ext <;> simp [mul_assoc]
    have h1 : w ∈ Q := Subgroup.normalClosure_le_normal hgen hw
    rw [hQ] at h1
    simpa using MsubJ_swap TL h1
  · intro hw
    let f₁ : FreeGroup A × FreeGroup A →* FreeGroup A ⧸ NsubJ TL :=
      (QuotientGroup.mk' (NsubJ TL)).comp (thetaA.comp (MonoidHom.fst _ _))
    let f₂ : FreeGroup A × FreeGroup A →* FreeGroup A ⧸ NsubJ TL :=
      (QuotientGroup.mk' (NsubJ TL)).comp (MonoidHom.snd _ _)
    have hle : MsubJ TL ≤ MonoidHom.eqLocus f₁ f₂ := by
      rw [MsubJ, Subgroup.closure_le]
      rintro _ ⟨g, hg, rfl⟩
      show (QuotientGroup.mk (thetaA g) : FreeGroup A ⧸ NsubJ TL) = QuotientGroup.mk g⁻¹
      rw [QuotientGroup.eq]
      have h0 : thetaA g * g ∈ NsubJ TL := Subgroup.subset_normalClosure ⟨g, hg, rfl⟩
      have h1 := (Subgroup.normalClosure_normal).conj_mem _ h0 g
      have h2 := inv_mem h1
      convert h2 using 1
      group
    have h1 := hle (MsubJ_swap TL hw)
    have h2 : (QuotientGroup.mk (thetaA (1 : FreeGroup A)) : FreeGroup A ⧸ NsubJ TL) =
        QuotientGroup.mk w := h1
    rw [map_one, QuotientGroup.mk_one, eq_comm, QuotientGroup.eq_one_iff] at h2
    exact h2

end Generic

/-! ### Letter representations over `A` -/

/-- A faithful `Γ(4)` representation of `F(A)` with computable letter matrices. -/
structure RepJ (A : Type) where
  mat : A → Matrix (Fin 2) (Fin 2) ℤ
  det : ∀ q, (mat q).det = 1
  inj : Function.Injective (FreeGroup.lift fun q => toSL (mat q) (det q))
  gamma4 : ∀ q, toSL (mat q) (det q) ∈ CongruenceSubgroup.Gamma 4

namespace RepJ

variable (ρ : RepJ A)

def gen (q : A) : SpecialLinearGroup (Fin 2) ℤ := toSL (ρ.mat q) (ρ.det q)

def phi : FreeGroup A →* SpecialLinearGroup (Fin 2) ℤ := FreeGroup.lift ρ.gen

theorem phi_injective : Function.Injective ρ.phi := ρ.inj

theorem phi_mem_gamma4 (w : FreeGroup A) : ρ.phi w ∈ CongruenceSubgroup.Gamma 4 :=
  FreeGroup.range_lift_le (by rintro _ ⟨q, rfl⟩; exact ρ.gamma4 q) ⟨w, rfl⟩

/-- The matrix of a letter. -/
def wletter (q : A × Bool) : Matrix (Fin 2) (Fin 2) ℤ :=
  if q.2 then ρ.mat q.1 else adj2 (ρ.mat q.1)

/-- The matrix of a word. -/
def wmat (w : AWord A) : Matrix (Fin 2) (Fin 2) ℤ := (w.map ρ.wletter).prod

lemma coe_phi_mk_single (q : A × Bool) :
    ((ρ.phi (FreeGroup.mk [q]) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      ρ.wletter q := by
  rcases q with ⟨g, b⟩
  cases b
  · rw [mk_false, map_inv, phi, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_inv,
      wletter, ← adj2_eq_adjugate]
    rfl
  · rw [show FreeGroup.mk [(g, true)] = FreeGroup.of g from rfl, phi, FreeGroup.lift_apply_of]
    rfl

theorem wmat_eq_phi (w : AWord A) :
    ρ.wmat w = ((ρ.phi (FreeGroup.mk w) : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  induction w with
  | nil =>
    rw [show FreeGroup.mk ([] : AWord A) = 1 from rfl, map_one]
    rfl
  | cons q w ih =>
    rw [mk_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, coe_phi_mk_single, ← ih]
    simp [wmat]

theorem det_wmat (w : AWord A) : (ρ.wmat w).det = 1 := by
  rw [wmat_eq_phi]; exact Matrix.SpecialLinearGroup.det_coe _

lemma wmat_append (w w' : AWord A) : ρ.wmat (w ++ w') = ρ.wmat w * ρ.wmat w' := by
  simp [wmat, List.prod_append]

lemma wmat_gamma4 (w : AWord A) :
    ((ρ.wmat w 0 0 : ℤ) : ZMod 4) = 1 ∧ ((ρ.wmat w 0 1 : ℤ) : ZMod 4) = 0 ∧
      ((ρ.wmat w 1 0 : ℤ) : ZMod 4) = 0 ∧ ((ρ.wmat w 1 1 : ℤ) : ZMod 4) = 1 := by
  rw [wmat_eq_phi]
  exact CongruenceSubgroup.Gamma_mem.1 (ρ.phi_mem_gamma4 _)

theorem wmat_invA (w : AWord A) : ρ.wmat (invA w) = adj2 (ρ.wmat w) := by
  rw [wmat_eq_phi, wmat_eq_phi, mk_invA, map_inv, Matrix.SpecialLinearGroup.coe_inv,
    adj2_eq_adjugate]

/-! ### Normals -/

/-- The normals `vec (g_i)` of a list of words. -/
def vJ (G : List (AWord A)) (i : Fin G.length) : V4 → ℤ := vec2 (ρ.wmat (G.get i))

/-- `FrameHyp` for the normals of a list of length `≥ 2`, given the spanning condition. -/
theorem frameHyp_vJ {G : List (AWord A)} (h2 : 2 ≤ G.length)
    (hspan : ∀ z, (∀ i, bil z (ρ.vJ G i) = 0) → z = 0) : FrameHyp G.length (ρ.vJ G) where
  two := h2
  norm i := by
    unfold vJ vec2
    rw [bil_self_vec, det_wmat]; norm_num
  mod4 i j := by
    obtain ⟨a1, a2, a3, a4⟩ := ρ.wmat_gamma4 (G.get i)
    obtain ⟨b1, b2, b3, b4⟩ := ρ.wmat_gamma4 (G.get j)
    have h : ((bil (ρ.vJ G i) (ρ.vJ G j) : ℤ) : ZMod 4) = ((2 : ℤ) : ZMod 4) := by
      unfold bil vJ vec2
      push_cast
      rw [a1, a2, a3, a4, b1, b2, b3, b4]
      norm_num
    rw [ZMod.intCast_eq_intCast_iff'] at h
    simpa using h
  span := hspan

theorem vJ_mod4 (G : List (AWord A)) (i : Fin G.length) (q : V4) :
    ((ρ.vJ G i q : ℤ) : ZMod 4) = ((vec2 1 q : ℤ) : ZMod 4) :=
  vec2_mod4 (ρ.wmat_gamma4 _) q

theorem lamJ_mod4 (w : AWord A) : red4 (Lam (ρ.wmat w) 1) = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := ρ.wmat_gamma4 w
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [red4_apply, Lam]
  fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
    simp [adj2, h00, h01, h10, h11]

theorem lamJ_mul_inv (w : AWord A) : Lam (ρ.wmat w) 1 * Lam (adj2 (ρ.wmat w)) 1 = 1 := by
  rw [← Lam_mul, adj2_eq_adjugate, mul_adjugate, det_wmat, one_smul, one_mul, Lam_one]

theorem lamJ_inv_mul (w : AWord A) : Lam (adj2 (ρ.wmat w)) 1 * Lam (ρ.wmat w) 1 = 1 := by
  rw [← Lam_mul, adj2_eq_adjugate, adjugate_mul, det_wmat, one_smul, one_mul, Lam_one]

/-! ### `(F × F) ⋊ C₂` through `ρ` -/

def Lhat (p : FreeGroup A × FreeGroup A) : Matrix V4 V4 ℤ :=
  Lam ((ρ.phi p.1 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)
    ((ρ.phi p.2 : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)

lemma Lhat_mul (p q : FreeGroup A × FreeGroup A) : ρ.Lhat (p * q) = ρ.Lhat p * ρ.Lhat q := by
  simp only [Lhat, Prod.fst_mul, Prod.snd_mul, map_mul, Matrix.SpecialLinearGroup.coe_mul, Lam_mul]

lemma Lhat_one : ρ.Lhat (1 : FreeGroup A × FreeGroup A) = 1 := by
  simp only [Lhat, Prod.fst_one, Prod.snd_one, map_one, Matrix.SpecialLinearGroup.coe_one, Lam_one]

lemma Smat_Lhat_Smat (p : FreeGroup A × FreeGroup A) : Smat * ρ.Lhat p * Smat = ρ.Lhat p.swap :=
  Smat_Lam_Smat _ _

lemma coe_phi_inv (g : FreeGroup A) :
    ((ρ.phi g⁻¹ : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      adj2 ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, adj2_eq_adjugate]

lemma Lhat_gen (g : FreeGroup A) :
    ρ.Lhat (g, g⁻¹) * Smat =
      refl (vec2 ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  rw [refl_vec2 (Matrix.SpecialLinearGroup.det_coe _), Lhat, coe_phi_inv]

lemma Lhat_gen' (g : FreeGroup A) :
    ρ.Lhat (g, g⁻¹) =
      refl (vec2 ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) * Smat := by
  rw [← Lhat_gen, mul_assoc, Smat_mul_self, mul_one]

lemma Lhat_gen_inv (g : FreeGroup A) :
    ρ.Lhat (g⁻¹, g) =
      Smat * refl (vec2 ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  have : (g⁻¹, g) = (g, g⁻¹).swap := rfl
  rw [this, ← Smat_Lhat_Smat, Lhat_gen', mul_assoc, mul_assoc, Smat_mul_self, mul_one]

section Refl

variable (TL : List (AWord A))

lemma refl_vJ_eq (i : Fin ([] :: TL).length) :
    ∃ g, (g, g⁻¹) ∈ MsubJ TL ∧ refl (ρ.vJ ([] :: TL) i) = ρ.Lhat (g, g⁻¹) * Smat := by
  refine ⟨FreeGroup.mk (([] :: TL).get i), ?_, ?_⟩
  · have hmem : ([] :: TL).get i ∈ ([] :: TL) := List.get_mem _ _
    rcases List.mem_cons.1 hmem with h0 | h0
    · rw [h0]; exact one_mem (MsubJ TL)
    · exact gen_mem_MsubJ TL ⟨_, h0, rfl⟩
  · rw [Lhat_gen, vJ, wmat_eq_phi]

lemma refl_mem_of_TsetJ {g : FreeGroup A} (hg : g ∈ TsetJ TL) :
    refl (vec2 ((ρ.phi g : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) ∈
      Set.range fun i => refl (ρ.vJ ([] :: TL) i) := by
  obtain ⟨w, hw, rfl⟩ := hg
  obtain ⟨n, hn⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem [] hw : w ∈ [] :: TL)
  refine ⟨n, ?_⟩
  show refl (vec2 (ρ.wmat (([] :: TL).get n))) = _
  rw [hn, wmat_eq_phi]

lemma Smat_memJ : Smat ∈ Set.range fun i => refl (ρ.vJ ([] :: TL) i) :=
  ⟨⟨0, by simp⟩, by
    show refl (vec2 (ρ.wmat [])) = Smat
    rfl⟩

lemma prod_mem_OmegaJ : ∀ l : List (Matrix V4 V4 ℤ),
    (∀ y ∈ l, y ∈ Set.range fun i => refl (ρ.vJ ([] :: TL) i)) →
    ∃ m ∈ MsubJ TL, l.prod = ρ.Lhat m ∨ l.prod = ρ.Lhat m * Smat
  | [], _ => ⟨1, one_mem _, Or.inl (by rw [Lhat_one]; rfl)⟩
  | y :: l, hl => by
    obtain ⟨m, hm, hprod⟩ := prod_mem_OmegaJ l (fun z hz => hl z (by simp [hz]))
    obtain ⟨i, rfl⟩ := hl y (by simp)
    obtain ⟨g, hg, hy⟩ := ρ.refl_vJ_eq TL i
    have hm' : (g, g⁻¹) * m.swap ∈ MsubJ TL := mul_mem hg (MsubJ_swap TL hm)
    have key : refl (ρ.vJ ([] :: TL) i) * ρ.Lhat m = ρ.Lhat ((g, g⁻¹) * m.swap) * Smat := by
      rw [hy, Lhat_mul, ← Smat_Lhat_Smat]
      simp only [mul_assoc, Smat_mul_self, mul_one]
    refine ⟨(g, g⁻¹) * m.swap, hm', ?_⟩
    rw [List.prod_cons]
    rcases hprod with h | h
    · right; rw [h, key]
    · left; rw [h, ← mul_assoc, key, mul_assoc, Smat_mul_self, mul_one]

theorem mem_MJ_iff_refl (w : FreeGroup A) :
    (w, 1) ∈ MsubJ TL ↔
      Lam ((ρ.phi w : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 ∈
        Submonoid.closure (Set.range fun i => refl (ρ.vJ ([] :: TL) i)) := by
  have hLw : Lam ((ρ.phi w : SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 =
      ρ.Lhat (w, 1) := by
    simp [Lhat]
  constructor
  · intro hw
    rw [hLw]
    have key : ∀ y ∈ MsubJ TL,
        ρ.Lhat y ∈ Submonoid.closure (Set.range fun i => refl (ρ.vJ ([] :: TL) i)) := by
      intro y hy
      induction hy using Subgroup.closure_induction_left with
      | one => rw [Lhat_one]; exact one_mem _
      | mul_left x hx y _ ih =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [Lhat_mul, Lhat_gen']
        exact mul_mem (mul_mem (Submonoid.subset_closure (ρ.refl_mem_of_TsetJ TL hg))
          (Submonoid.subset_closure (ρ.Smat_memJ TL))) ih
      | inv_mul_cancel x hx y _ ih =>
        obtain ⟨g, hg, rfl⟩ := hx
        rw [Lhat_mul, Prod.inv_mk, inv_inv, Lhat_gen_inv]
        exact mul_mem (mul_mem (Submonoid.subset_closure (ρ.Smat_memJ TL))
          (Submonoid.subset_closure (ρ.refl_mem_of_TsetJ TL hg))) ih
    exact key _ hw
  · intro h
    obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure h
    obtain ⟨m, hm, hcase⟩ := ρ.prod_mem_OmegaJ TL l hl
    rw [hprod] at hcase
    rcases hcase with hA | hB
    · obtain ⟨h1, h2⟩ := faithful_A (Matrix.SpecialLinearGroup.det_coe _)
        (Matrix.SpecialLinearGroup.det_coe _)
        (CongruenceSubgroup.Gamma_mem.1 (ρ.phi_mem_gamma4 m.2)).2.2.2 (by rw [hA]; rfl)
      have hw : w = m.1 := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by rw [h1])
      have hb : m.2 = 1 := ρ.phi_injective (Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        rw [h2, map_one]; rfl)
      have : (w, (1 : FreeGroup A)) = m := Prod.ext hw hb.symm
      rw [this]; exact hm
    · exact (faithful_B (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
        (by rw [hB]; rfl)).elim

variable {TL} in
/-- **`w ∈ N ⟺ Λ(ρ w, 1)` is a product of the reflections in the normals of `[] :: TL`.** -/
theorem mem_NJ_iff_refl (h : HasGensJ TL) (w : AWord A) :
    FreeGroup.mk w ∈ NsubJ TL ↔ ∃ l : List (Fin ([] :: TL).length),
      (l.map fun i => refl (ρ.vJ ([] :: TL) i)).prod = Lam (ρ.wmat w) 1 := by
  rw [mem_NJ_iff_mem_MJ h, ρ.mem_MJ_iff_refl TL, mem_closure_range_iff, wmat_eq_phi]

end Refl

end RepJ

end Tang
