import QuiverMutation.SmallCancel.FreeProd.Main
import QuiverMutation.WordProblem.Defs

/-!
# SC-M5: the hypothesis of Theorem J, and the Tietze identification

`docs/small-cancellation/BLUEPRINT-SC.md`, §1.2. `J = C₂ * C₂ * C₂` (generators `tJ i`), `K = ⟨Fin k | rels⟩`, and
words `h j ∈ {0,1,2}*` (the images `h_g` of the generators). `subst h : F(Fin k) → J` substitutes `g_j ↦ h_j`, and
`QJ h rels = J / ⟨⟨r(h) : r ∈ rels⟩⟩`.

* **`kToQ_injective`** (Theorem J's hypothesis): under the window certificate (`WinHyp`), reducedness of the `h j`
  and nontriviality of the generators of `K`, the map `K → QJ`, `g_j ↦ h_j`, is injective.
* **`tietze`**: `QJ h rels ≃* (C₂ * C₂ * C₂ * K) / ⟨⟨h_j · g_j⁻¹⟩⟩` (no hypotheses).
* **`subst_mem_iff`**: `w(h) ∈ ⟨⟨r(h)⟩⟩_J ↔ w ∈ ⟨⟨rels⟩⟩` (the form used in Theorem J).
-/

namespace SmallCancel.Embed

open SmallCancel SmallCancel.FP Monoid WordProblem

/-- The group of order two. -/
abbrev C2 := Multiplicative (ZMod 2)

/-- `J = C₂ * C₂ * C₂`. -/
abbrev J := CoprodI fun _ : Fin 3 => C2

/-- The involution `tᵢ` of `J`. -/
def tJ (i : Fin 3) : J := CoprodI.of (i := i) (Multiplicative.ofAdd 1 : C2)

/-- The element `t_{w₀} ⋯ t_{w_{n-1}}` of `J`. -/
def hJ (w : List (Fin 3)) : J := (w.map tJ).prod

variable {k : ℕ} (h : Fin k → List (Fin 3)) (rels : List (Word k))

/-- The substitution `g_j ↦ h_j`. -/
def subst : FreeGroup (Fin k) →* J := FreeGroup.lift fun j => hJ (h j)

/-- The substituted relators `r(h)`. -/
def relJ : Set J := subst h '' relSet rels

/-- `Q = J / ⟨⟨r(h)⟩⟩`. -/
abbrev QJ := J ⧸ Subgroup.normalClosure (relJ h rels)

/-- `K = ⟨Fin k | rels⟩`. -/
abbrev KG := PresentedGroup (relSet rels)

theorem mk_relSet_eq_one {r : FreeGroup (Fin k)} (hr : r ∈ relSet rels) :
    PresentedGroup.mk (relSet rels) r = 1 :=
  PresentedGroup.one_of_mem hr

/-- The map `K → Q`, `g_j ↦ h_j`. -/
def kToQ : KG rels →* QJ h rels :=
  PresentedGroup.toGroup (f := fun j => (QuotientGroup.mk (hJ (h j)) : QJ h rels)) (by
    intro r hr
    have : FreeGroup.lift (fun j => (QuotientGroup.mk (hJ (h j)) : QJ h rels)) r =
        QuotientGroup.mk (subst h r) := by
      rw [subst, ← QuotientGroup.mk'_apply, ← MonoidHom.comp_apply]
      congr 1
      ext j; simp
    rw [this, QuotientGroup.eq_one_iff]
    exact Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

theorem kToQ_of (j : Fin k) : kToQ h rels (PresentedGroup.of j) = QuotientGroup.mk (hJ (h j)) := by
  rw [kToQ, PresentedGroup.toGroup.of]

/-! ### The free product with `K` -/

/-- The relators `h_j · g_j⁻¹` of `C₂ * C₂ * C₂ * K`. -/
def relP : Set (CoprodI (Fac (KG rels))) :=
  Set.range fun j => prodW (relW (h j) (PresentedGroup.of j : KG rels))

/-- `P = (C₂ * C₂ * C₂ * K) / ⟨⟨h_j · g_j⁻¹⟩⟩`. -/
abbrev P := CoprodI (Fac (KG rels)) ⧸ Subgroup.normalClosure (relP h rels)

/-- `J → P` on the `C₂` factors. -/
def psi₀ : J →* P h rels :=
  CoprodI.lift fun i => (QuotientGroup.mk' _).comp (CoprodI.of (M := Fac (KG rels)) (i := some i))

theorem psi₀_hJ (w : List (Fin 3)) :
    psi₀ h rels (hJ w) = QuotientGroup.mk (prodW (w.map (tS (K := KG rels)))) := by
  induction w with
  | nil => simp [hJ]
  | cons i w ih =>
    rw [hJ, List.map_cons, List.prod_cons, map_mul, ← hJ, ih, List.map_cons, prodW_cons,
      QuotientGroup.mk_mul]
    rfl

theorem mk_t_eq (j : Fin k) :
    (QuotientGroup.mk (prodW ((h j).map (tS (K := KG rels)))) : P h rels) =
      QuotientGroup.mk (ofK (PresentedGroup.of j : KG rels)) := by
  rw [QuotientGroup.eq]
  have hr : prodW (relW (h j) (PresentedGroup.of j : KG rels)) ∈ Subgroup.normalClosure (relP h rels) :=
    Subgroup.subset_normalClosure ⟨j, rfl⟩
  rw [relW, prodW_append, prodW_cons, prodW_nil, mul_one] at hr
  have e : (prodW ((h j).map (tS (K := KG rels))))⁻¹ * ofK (PresentedGroup.of j : KG rels) =
      (prodW ((h j).map tS))⁻¹ * (prodW ((h j).map tS) *
        CoprodI.of (M := Fac (KG rels)) (i := none) (PresentedGroup.of j : KG rels)⁻¹)⁻¹ *
        (prodW ((h j).map tS))⁻¹⁻¹ := by
    simp only [ofK, map_inv]; group; rfl
  rw [e]
  exact (Subgroup.normalClosure_normal).conj_mem _ (inv_mem hr) _

theorem psi₀_subst (w : FreeGroup (Fin k)) :
    psi₀ h rels (subst h w) =
      QuotientGroup.mk (ofK (PresentedGroup.mk (relSet rels) w)) := by
  have : (psi₀ h rels).comp (subst h) =
      ((QuotientGroup.mk' _).comp ofK).comp (PresentedGroup.mk (relSet rels)) := by
    ext j
    simp only [MonoidHom.comp_apply, subst, FreeGroup.lift_apply_of, psi₀_hJ, mk_t_eq]
    rfl
  exact DFunLike.congr_fun this w

/-- `Ψ : Q → P`, the identity on the `tᵢ`. -/
def psi : QJ h rels →* P h rels :=
  QuotientGroup.lift _ (psi₀ h rels) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, psi₀_subst, mk_relSet_eq_one rels hr, map_one,
      QuotientGroup.mk_one])

theorem psi_kToQ (y : KG rels) : psi h rels (kToQ h rels y) = QuotientGroup.mk (ofK y) := by
  have : (psi h rels).comp (kToQ h rels) = (QuotientGroup.mk' _).comp ofK := by
    apply PresentedGroup.ext
    intro j
    simp only [MonoidHom.comp_apply, kToQ_of, psi, QuotientGroup.lift_mk, psi₀_hJ, mk_t_eq]
    rfl
  exact DFunLike.congr_fun this y

/-- **Theorem J's hypothesis (SC-M5)**: `K` embeds in `Q = J / ⟨⟨r(h)⟩⟩` via `g_j ↦ h_j`. -/
theorem kToQ_injective {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (hg1 : ∀ j, (PresentedGroup.of j : KG rels) ≠ 1) : Function.Injective (kToQ h rels) := by
  rw [injective_iff_map_eq_one]
  intro y hy
  have h1 := congrArg (psi h rels) hy
  rw [psi_kToQ, map_one, QuotientGroup.eq_one_iff] at h1
  exact embed_K_relW hW hred hg1 h1

/-- **The form used in Theorem J**: `w(h) ∈ ⟨⟨r(h)⟩⟩_J ↔ w ∈ ⟨⟨rels⟩⟩`. -/
theorem subst_mem_iff {n L : ℕ} (hW : WinHyp h n L) (hred : ∀ j, (h j).IsChain (· ≠ ·))
    (hg1 : ∀ j, (PresentedGroup.of j : KG rels) ≠ 1) (w : FreeGroup (Fin k)) :
    subst h w ∈ Subgroup.normalClosure (relJ h rels) ↔
      w ∈ Subgroup.normalClosure (relSet rels) := by
  have hk : ∀ w, kToQ h rels (PresentedGroup.mk (relSet rels) w) = QuotientGroup.mk (subst h w) := by
    intro w
    have : (kToQ h rels).comp (PresentedGroup.mk (relSet rels)) =
        (QuotientGroup.mk' _).comp (subst h) := by
      ext j
      show kToQ h rels (PresentedGroup.of j) = _
      simp [kToQ_of, subst]
    exact DFunLike.congr_fun this w
  rw [← QuotientGroup.eq_one_iff (N := Subgroup.normalClosure (relJ h rels)), ← hk,
    ← PresentedGroup.mk_eq_one_iff]
  exact (injective_iff_map_eq_one' _).1 (kToQ_injective h rels hW hred hg1) _

/-! ### The Tietze identification -/

/-- `Φ` on the factors of `C₂ * C₂ * C₂ * K`. -/
def phiF : ∀ i, Fac (KG rels) i →* QJ h rels
  | none => kToQ h rels
  | some i => (QuotientGroup.mk' _).comp (CoprodI.of (M := fun _ : Fin 3 => C2) (i := i))

/-- `Φ₀ : C₂ * C₂ * C₂ * K → Q`. -/
def phi₀ : CoprodI (Fac (KG rels)) →* QJ h rels := CoprodI.lift (phiF h rels)

theorem phi₀_t (w : List (Fin 3)) :
    phi₀ h rels (prodW (w.map (tS (K := KG rels)))) = QuotientGroup.mk (hJ w) := by
  induction w with
  | nil => simp [hJ]
  | cons i w ih =>
    rw [List.map_cons, prodW_cons, map_mul, ih]
    show _ = QuotientGroup.mk (tJ i * hJ w)
    rw [QuotientGroup.mk_mul]
    rfl

/-- `Φ : P → Q`. -/
def phi : P h rels →* QJ h rels :=
  QuotientGroup.lift _ (phi₀ h rels) (by
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    show phi₀ h rels (prodW (relW (h j) (PresentedGroup.of j : KG rels))) = 1
    rw [relW, prodW_append, map_mul, phi₀_t, prodW_cons, prodW_nil, mul_one]
    show _ * kToQ h rels (PresentedGroup.of j)⁻¹ = 1
    rw [map_inv, kToQ_of, mul_inv_cancel])

/-- **Tietze**: `J / ⟨⟨r(h)⟩⟩ ≃* (C₂ * C₂ * C₂ * K) / ⟨⟨h_j · g_j⁻¹⟩⟩`. -/
def tietze : QJ h rels ≃* P h rels :=
  MonoidHom.toMulEquiv (psi h rels) (phi h rels)
    (by
      apply QuotientGroup.monoidHom_ext
      apply CoprodI.ext_hom
      intro i
      ext c
      rfl)
    (by
      apply QuotientGroup.monoidHom_ext
      apply CoprodI.ext_hom
      intro i
      cases i with
      | none =>
        ext y
        show psi h rels (kToQ h rels y) = _
        rw [psi_kToQ]
        rfl
      | some i => ext c; rfl)

theorem tietze_kToQ (y : KG rels) : tietze h rels (kToQ h rels y) = QuotientGroup.mk (ofK y) :=
  psi_kToQ h rels y

end SmallCancel.Embed
