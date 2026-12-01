import QuiverMutation.SmallCancel.Embed

/-!
# SC-M5: `K = G * ⟨x⟩` and the twisted generators

`K = ⟨Fin (k + 1) | liftRels rels⟩` (the relators of `G` along `Fin.castSucc`; `x` is the last generator).

The certificate needs nontrivial generators. For an arbitrary `G` we change generators: `y_j = g_j x`, and `x`. In
these generators the relators are `twistRels rels` (`g_j ↦ y_j x⁻¹`), and every generator maps to the
transposition under the constant map to `C₂`, so all of them are nontrivial. `tau` (`g_j ↦ g_j x⁻¹`) is the
automorphism of the free group that changes the variables.

**`twist_mem_iff`**: for `ψ = subst h ∘ tau` (so `ψ g_j = h_j h_x⁻¹`, `ψ x = h_x`),
`ψ w ∈ ⟨⟨ψ '' R⟩⟩_J ↔ w ∈ ⟨⟨R⟩⟩` with `R` the relators of `K` — for **every** finite presentation of `G`.
-/

namespace SmallCancel.Embed

open SmallCancel SmallCancel.FP Monoid WordProblem

variable {k : ℕ}

/-- A word of `G` as a word of `K`. -/
def liftW (r : Word k) : Word (k + 1) := r.map fun p => (Fin.castSucc p.1, p.2)

/-- The relators of `G`, as words on `Fin (k + 1)` (the extra generator `x` does not occur). -/
def liftRels (rels : List (Word k)) : List (Word (k + 1)) := rels.map liftW

/-- A generator is nontrivial if some representation of the relators detects it. -/
theorem of_ne_one_of_hom {k : ℕ} {rels : List (Word k)} {H : Type*} [Group H] (f : Fin k → H)
    (hrel : ∀ r ∈ rels, evalW f r = 1) {j : Fin k} (hj : f j ≠ 1) :
    (PresentedGroup.of j : KG rels) ≠ 1 := by
  intro h1
  have hr : ∀ r ∈ relSet rels, FreeGroup.lift f r = 1 := by
    rintro _ ⟨r, hr, rfl⟩
    rw [lift_mk_eq_evalW]; exact hrel r hr
  have := congrArg (PresentedGroup.toGroup hr) h1
  rw [PresentedGroup.toGroup.of, map_one] at this
  exact hj this

/-- `x` (the last generator) is nontrivial in `⟨S, x | rels⟩`. -/
theorem x_ne_one (rels : List (Word k)) :
    (PresentedGroup.of (Fin.last k) : KG (liftRels rels)) ≠ 1 := by
  refine of_ne_one_of_hom (fun j => if j = Fin.last k then Equiv.swap (0 : Fin 2) 1 else 1) ?_
    (by simp)
  intro r hr
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
  clear hr
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [liftW, List.map_cons, evalW_cons] at ih ⊢
    rw [ih, mul_one]
    have : Fin.castSucc p.1 ≠ Fin.last k := Fin.castSucc_ne_last p.1
    cases p.2 <;> simp [this]

/-! ### Twisted generators -/

/-- `g_j ↦ y_j x⁻¹` on letters. -/
def twistL (p : Fin k × Bool) : Word (k + 1) :=
  cond p.2 [(Fin.castSucc p.1, true), (Fin.last k, false)] [(Fin.last k, true), (Fin.castSucc p.1, false)]

def twistW (r : Word k) : Word (k + 1) := r.flatMap twistL

/-- The relators of `K` in the generators `y_j = g_j x` and `x`. -/
def twistRels (rels : List (Word k)) : List (Word (k + 1)) := rels.map twistW

/-- All generators of the twisted presentation are nontrivial. -/
theorem twist_gen_ne_one (rels : List (Word k)) (j : Fin (k + 1)) :
    (PresentedGroup.of j : KG (twistRels rels)) ≠ 1 := by
  refine of_ne_one_of_hom (fun _ => Equiv.swap (0 : Fin 2) 1) ?_ (show Equiv.swap (0 : Fin 2) 1 ≠ 1 by decide)
  intro r hr
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hr
  clear hr
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [twistW, List.flatMap_cons, evalW_append] at ih ⊢
    rw [ih, mul_one]
    cases hp : p.2 <;> simp [twistL, hp]

/-- `tau : g_j ↦ g_j x⁻¹`, `x ↦ x`. -/
def tau : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin (k + 1)) :=
  FreeGroup.lift fun j => if j = Fin.last k then FreeGroup.of j else
    FreeGroup.of j * (FreeGroup.of (Fin.last k))⁻¹

/-- The inverse change of variables `g_j ↦ g_j x`. -/
def tauInv : FreeGroup (Fin (k + 1)) →* FreeGroup (Fin (k + 1)) :=
  FreeGroup.lift fun j => if j = Fin.last k then FreeGroup.of j else
    FreeGroup.of j * FreeGroup.of (Fin.last k)

theorem tauInv_tau : (tauInv (k := k)).comp tau = MonoidHom.id _ := by
  ext j
  by_cases hj : j = Fin.last k
  · subst hj; simp [tau, tauInv]
  · simp [tau, tauInv, hj]

theorem tau_tauInv : (tau (k := k)).comp tauInv = MonoidHom.id _ := by
  ext j
  by_cases hj : j = Fin.last k
  · subst hj; simp [tau, tauInv]
  · simp [tau, tauInv, hj]

theorem tau_injective : Function.Injective (tau (k := k)) := fun a b hab => by
  have := congrArg tauInv hab
  rwa [← MonoidHom.comp_apply, tauInv_tau, MonoidHom.id_apply, ← MonoidHom.comp_apply, tauInv_tau,
    MonoidHom.id_apply] at this

theorem tau_surjective : Function.Surjective (tau (k := k)) := fun b =>
  ⟨tauInv b, by rw [← MonoidHom.comp_apply, tau_tauInv, MonoidHom.id_apply]⟩

theorem mk_eq_evalW_of {m : ℕ} (w : Word m) : FreeGroup.mk w = evalW FreeGroup.of w := by
  rw [← lift_mk_eq_evalW, FreeGroup.lift_of_eq_id, MonoidHom.id_apply]

theorem tau_mk_liftW (r : Word k) : tau (FreeGroup.mk (liftW r)) = FreeGroup.mk (twistW r) := by
  rw [tau, lift_mk_eq_evalW, mk_eq_evalW_of]
  induction r with
  | nil => rfl
  | cons p r ih =>
    simp only [liftW, twistW, List.map_cons, List.flatMap_cons, evalW_cons, evalW_append] at ih ⊢
    rw [ih]
    have : Fin.castSucc p.1 ≠ Fin.last k := Fin.castSucc_ne_last p.1
    cases hp : p.2 <;> simp [twistL, hp, this]

theorem relSet_twist (rels : List (Word k)) :
    relSet (twistRels rels) = tau '' relSet (liftRels rels) := by
  ext g
  simp only [relSet, twistRels, liftRels, List.mem_map, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, tau_mk_liftW r⟩
  · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, (tau_mk_liftW r).symm⟩

/-- **SC-M5, twisted form**: for `ψ = subst h ∘ tau`, `ψ w ∈ ⟨⟨ψ '' R⟩⟩_J ↔ w ∈ ⟨⟨R⟩⟩`, where `R` are the relators
of `K = G * ⟨x⟩`; no hypothesis on `G`. -/
theorem twist_mem_iff {n L : ℕ} (h : Fin (k + 1) → List (Fin 3)) (hW : WinHyp h n L)
    (hred : ∀ j, (h j).IsChain (· ≠ ·)) (rels : List (Word k)) (w : FreeGroup (Fin (k + 1))) :
    (subst h).comp tau w ∈ Subgroup.normalClosure ((subst h).comp tau '' relSet (liftRels rels)) ↔
      w ∈ Subgroup.normalClosure (relSet (liftRels rels)) := by
  have e1 : (subst h).comp tau '' relSet (liftRels rels) = relJ h (twistRels rels) := by
    rw [MonoidHom.coe_comp, Set.image_comp, ← relSet_twist]; rfl
  rw [e1, MonoidHom.comp_apply, subst_mem_iff h (twistRels rels) hW hred (twist_gen_ne_one rels),
    relSet_twist, ← Subgroup.map_normalClosure _ tau tau_surjective, Subgroup.mem_map_iff_mem tau_injective]

end SmallCancel.Embed
