import QuiverMutation.SmallCancel.Twist
import QuiverMutation.WordProblem.TwoGen

/-!
# The σ-symmetric explicit CEP (norm route, milestone N1, generic part)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. `J = C₂ * C₂ * C₂` (generators `s₀, s₁, s₂ = tJ 0, 1, 2`) carries the
automorphism `σJ` swapping `s₁ ↔ s₂` and fixing `s₀`. For certificate words `h : Fin (k+1) → List (Fin 3)` whose
**σ-closed** family `hh h = h ++ σ(h)` (`2(k+1)` words) satisfies the window certificate, the twisted substitution
`ψ = subst h ∘ tau` satisfies

* **`symm_twist_mem_iff`**: `ψ w ∈ ⟨⟨ψ(R) ∪ σJ(ψ(R))⟩⟩_J ↔ w ∈ ⟨⟨R⟩⟩` (`R` the relators of `K = G * ⟨x⟩`).

Proof: the doubled presentation `rels2` on `2(k+1)` generators (two copies of the twisted presentation of `K`)
has nontrivial generators, so `subst_mem_iff` applies to `hh h`; the relator images are `ψ(R) ∪ σJ(ψ(R))`, and
copy `1` sits in the doubled presentation as `K` in `K * K` (`fold`).
-/

namespace NormRoute

open SmallCancel SmallCancel.Embed SmallCancel.FP Monoid WordProblem

variable {k : ℕ}

/-! ### The swap `σ` -/

/-- `σ` on letters: `1 ↔ 2`. -/
def σL (i : Fin 3) : Fin 3 := Equiv.swap (1 : Fin 3) 2 i

theorem σL_σL (i : Fin 3) : σL (σL i) = i := Equiv.swap_apply_self _ _ _

theorem σL_injective : Function.Injective σL := (Equiv.swap (1 : Fin 3) 2).injective

/-- `σ` on `J`. -/
def σJ : J →* J := CoprodI.lift fun i => (CoprodI.of (M := fun _ : Fin 3 => C2) (i := σL i) : C2 →* J)

theorem σJ_tJ (i : Fin 3) : σJ (tJ i) = tJ (σL i) := by
  simp [σJ, tJ]

theorem σJ_hJ (w : List (Fin 3)) : σJ (hJ w) = hJ (w.map σL) := by
  induction w with
  | nil => simp [hJ]
  | cons a w ih => simp [hJ, σJ_tJ] at ih ⊢; rw [ih]

theorem subst_σ (h : Fin k → List (Fin 3)) (w : FreeGroup (Fin k)) :
    subst (fun j => (h j).map σL) w = σJ (subst h w) := by
  have : subst (fun j => (h j).map σL) = σJ.comp (subst h) := by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    simp [subst, σJ_hJ]
  rw [this, MonoidHom.comp_apply]

/-! ### The doubled family and presentation -/

/-- The σ-closed family `h ++ σ(h)`. -/
def hh (h : Fin (k + 1) → List (Fin 3)) : Fin ((k + 1) + (k + 1)) → List (Fin 3) :=
  Fin.append h fun j => (h j).map σL

/-- Copy `1`. -/
def wL (w : Word (k + 1)) : Word ((k + 1) + (k + 1)) := w.map fun p => (Fin.castAdd (k + 1) p.1, p.2)

/-- Copy `2`. -/
def wR (w : Word (k + 1)) : Word ((k + 1) + (k + 1)) := w.map fun p => (Fin.natAdd (k + 1) p.1, p.2)

/-- Two copies of the twisted presentation of `K`. -/
def rels2 (rels : List (Word k)) : List (Word ((k + 1) + (k + 1))) :=
  (twistRels rels).map wL ++ (twistRels rels).map wR

theorem evalW_map_fst {m m' : ℕ} {H : Type*} [Group H] (f : Fin m' → H) (e : Fin m → Fin m') (w : Word m) :
    evalW f (w.map fun p => (e p.1, p.2)) = evalW (f ∘ e) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [List.map_cons, evalW_cons, ih]
    rfl

theorem mk_map_fst {m m' : ℕ} (e : Fin m → Fin m') (w : Word m) :
    FreeGroup.mk (w.map fun p => (e p.1, p.2)) = FreeGroup.map e (FreeGroup.mk w) := by
  rw [FreeGroup.map.mk]

theorem subst_hh_castAdd (h : Fin (k + 1) → List (Fin 3)) :
    (subst (hh h)).comp (FreeGroup.map (Fin.castAdd (k + 1))) = subst h := by
  refine FreeGroup.ext_hom _ _ fun j => ?_
  simp only [subst, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, hh, Fin.append_left]

theorem subst_hh_natAdd (h : Fin (k + 1) → List (Fin 3)) :
    (subst (hh h)).comp (FreeGroup.map (Fin.natAdd (k + 1))) = σJ.comp (subst h) := by
  refine FreeGroup.ext_hom _ _ fun j => ?_
  simp only [subst, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, hh, Fin.append_right,
    σJ_hJ]

theorem subst_hh_wL (h : Fin (k + 1) → List (Fin 3)) (r : Word (k + 1)) :
    subst (hh h) (FreeGroup.mk (wL r)) = subst h (FreeGroup.mk r) := by
  rw [wL, mk_map_fst]
  exact DFunLike.congr_fun (subst_hh_castAdd h) (FreeGroup.mk r)

theorem subst_hh_wR (h : Fin (k + 1) → List (Fin 3)) (r : Word (k + 1)) :
    subst (hh h) (FreeGroup.mk (wR r)) = σJ (subst h (FreeGroup.mk r)) := by
  rw [wR, mk_map_fst]
  exact DFunLike.congr_fun (subst_hh_natAdd h) (FreeGroup.mk r)

theorem relJ_rels2 (h : Fin (k + 1) → List (Fin 3)) (rels : List (Word k)) :
    relJ (hh h) (rels2 rels) = relJ h (twistRels rels) ∪ σJ '' relJ h (twistRels rels) := by
  ext g
  simp only [relJ, relSet, rels2, Set.mem_image, Set.mem_setOf_eq, Set.mem_union, List.mem_append,
    List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rcases hr with ⟨r₀, hr₀, rfl⟩ | ⟨r₀, hr₀, rfl⟩
    · exact Or.inl ⟨FreeGroup.mk r₀, ⟨r₀, hr₀, rfl⟩, (subst_hh_wL h r₀).symm⟩
    · exact Or.inr ⟨subst h (FreeGroup.mk r₀), ⟨FreeGroup.mk r₀, ⟨r₀, hr₀, rfl⟩, rfl⟩, (subst_hh_wR h r₀).symm⟩
  · rintro (⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩ | ⟨_, ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩, rfl⟩)
    · exact ⟨FreeGroup.mk (wL r₀), ⟨wL r₀, Or.inl ⟨r₀, hr₀, rfl⟩, rfl⟩, subst_hh_wL h r₀⟩
    · exact ⟨FreeGroup.mk (wR r₀), ⟨wR r₀, Or.inr ⟨r₀, hr₀, rfl⟩, rfl⟩, subst_hh_wR h r₀⟩

theorem evalW_one {m : ℕ} {H : Type*} [Group H] (w : Word m) : evalW (fun _ => (1 : H)) w = 1 := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [evalW_cons, ih]; cases p.2 <;> simp

/-- All generators of the doubled presentation are nontrivial. -/
theorem rels2_gen_ne_one (rels : List (Word k)) (i : Fin ((k + 1) + (k + 1))) :
    (PresentedGroup.of i : KG (rels2 rels)) ≠ 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · let f : Fin ((k + 1) + (k + 1)) → KG (twistRels rels) :=
      Fin.append (fun j => PresentedGroup.of j) (fun _ : Fin (k + 1) => 1)
    have hL : f ∘ Fin.castAdd (k + 1) = PresentedGroup.of := funext fun j => Fin.append_left _ _ j
    have hR : f ∘ Fin.natAdd (k + 1) = fun _ => 1 := funext fun j => Fin.append_right _ _ j
    have hj : f (Fin.castAdd (k + 1) j) = PresentedGroup.of j := congrFun hL j
    refine of_ne_one_of_hom f ?_ (by rw [hj]; exact twist_gen_ne_one rels j)
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
      rw [wL, evalW_map_fst, hL, evalW_of]
      exact mk_relator_eq_one hr₀
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
      rw [wR, evalW_map_fst, hR, evalW_one]
  · let f : Fin ((k + 1) + (k + 1)) → KG (twistRels rels) :=
      Fin.append (fun _ : Fin (k + 1) => 1) (fun j => PresentedGroup.of j)
    have hL : f ∘ Fin.castAdd (k + 1) = fun _ => 1 := funext fun j => Fin.append_left _ _ j
    have hR : f ∘ Fin.natAdd (k + 1) = PresentedGroup.of := funext fun j => Fin.append_right _ _ j
    have hj : f (Fin.natAdd (k + 1) j) = PresentedGroup.of j := congrFun hR j
    refine of_ne_one_of_hom f ?_ (by rw [hj]; exact twist_gen_ne_one rels j)
    intro r hr
    rcases List.mem_append.1 hr with h | h
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
      rw [wL, evalW_map_fst, hL, evalW_one]
    · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
      rw [wR, evalW_map_fst, hR, evalW_of]
      exact mk_relator_eq_one hr₀

/-! ### Copy `1` inside the doubled presentation -/

/-- Folding the two copies. -/
def fold : FreeGroup (Fin ((k + 1) + (k + 1))) →* FreeGroup (Fin (k + 1)) :=
  FreeGroup.lift (Fin.append FreeGroup.of FreeGroup.of)

theorem fold_castAdd : (fold (k := k)).comp (FreeGroup.map (Fin.castAdd (k + 1))) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun j => ?_
  simp only [fold, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, Fin.append_left,
    MonoidHom.id_apply]

theorem fold_relSet (rels : List (Word k)) {g : FreeGroup (Fin ((k + 1) + (k + 1)))}
    (hg : g ∈ relSet (rels2 rels)) : fold g ∈ relSet (twistRels rels) := by
  obtain ⟨r, hr, rfl⟩ := hg
  rcases List.mem_append.1 hr with h | h
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
    refine ⟨r₀, hr₀, ?_⟩
    rw [wL, mk_map_fst]
    exact (DFunLike.congr_fun fold_castAdd (FreeGroup.mk r₀)).symm
  · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 h
    refine ⟨r₀, hr₀, ?_⟩
    have : (fold (k := k)).comp (FreeGroup.map (Fin.natAdd (k + 1))) = MonoidHom.id _ := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      simp only [fold, MonoidHom.comp_apply, FreeGroup.map.of, FreeGroup.lift_apply_of, Fin.append_right,
        MonoidHom.id_apply]
    rw [wR, mk_map_fst]
    exact (DFunLike.congr_fun this (FreeGroup.mk r₀)).symm

theorem normalClosure_le_comap {G H : Type*} [Group G] [Group H] (f : G →* H) {S : Set G} {T : Set H}
    (hST : ∀ s ∈ S, f s ∈ T) : Subgroup.normalClosure S ≤ (Subgroup.normalClosure T).comap f := by
  have : (Subgroup.normalClosure T).comap f |>.Normal := Subgroup.Normal.comap inferInstance f
  exact Subgroup.normalClosure_le_normal fun s hs => Subgroup.subset_normalClosure (hST s hs)

theorem castAdd_mem_iff (rels : List (Word k)) (x : FreeGroup (Fin (k + 1))) :
    FreeGroup.map (Fin.castAdd (k + 1)) x ∈ Subgroup.normalClosure (relSet (rels2 rels)) ↔
      x ∈ Subgroup.normalClosure (relSet (twistRels rels)) := by
  constructor
  · intro hx
    have := normalClosure_le_comap fold (fun g hg => fold_relSet rels hg) hx
    rw [Subgroup.mem_comap, ← MonoidHom.comp_apply, fold_castAdd, MonoidHom.id_apply] at this
    exact this
  · intro hx
    refine normalClosure_le_comap (FreeGroup.map (Fin.castAdd (k + 1))) ?_ hx
    rintro _ ⟨r₀, hr₀, rfl⟩
    exact ⟨wL r₀, List.mem_append_left _ (List.mem_map_of_mem hr₀), by rw [wL, mk_map_fst]⟩

/-! ### The σ-symmetric CEP -/

theorem hh_reduced (h : Fin (k + 1) → List (Fin 3)) (hred : ∀ j, (h j).IsChain (· ≠ ·)) :
    ∀ i, (hh h i).IsChain (· ≠ ·) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [hh] using hred j
  · simp only [hh, Fin.append_right]
    rw [List.isChain_map]
    exact (hred j).imp fun a b hab => fun he => hab (σL_injective he)

/-- **The σ-symmetric explicit CEP.** -/
theorem symm_twist_mem_iff {n L : ℕ} (h : Fin (k + 1) → List (Fin 3)) (hW : WinHyp (hh h) n L)
    (hred : ∀ j, (h j).IsChain (· ≠ ·)) (rels : List (Word k)) (w : FreeGroup (Fin (k + 1))) :
    (subst h).comp tau w ∈ Subgroup.normalClosure ((subst h).comp tau '' relSet (liftRels rels) ∪
      σJ '' ((subst h).comp tau '' relSet (liftRels rels))) ↔
      w ∈ Subgroup.normalClosure (relSet (liftRels rels)) := by
  have e1 : (subst h).comp tau '' relSet (liftRels rels) = relJ h (twistRels rels) := by
    rw [MonoidHom.coe_comp, Set.image_comp, ← relSet_twist]; rfl
  have e2 : (subst h).comp tau w = subst (hh h) (FreeGroup.map (Fin.castAdd (k + 1)) (tau w)) := by
    rw [MonoidHom.comp_apply, ← MonoidHom.comp_apply (subst (hh h)), subst_hh_castAdd]
  rw [e1, e2, ← relJ_rels2, subst_mem_iff (hh h) (rels2 rels) hW (hh_reduced h hred) (rels2_gen_ne_one rels),
    castAdd_mem_iff, relSet_twist, ← Subgroup.map_normalClosure _ tau tau_surjective,
    Subgroup.mem_map_iff_mem tau_injective]

end NormRoute
