import QuiverMutation.Wide.Reflect
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Projection

/-!
# Indecomposable representations and Fitting's lemma (Route A, Step D′)

Step D′ of `docs/lean-ug/route-a-journal.md` (the simple-system route replacing ROUTE-A §2 Step D).

* `HomSp.npow φ m`: the `m`-th power of an endomorphism (`HomSp.npow_apply`: vertexwise `(φᵢ)^m`).
* `IsIndec X`: `X ≠ 0` and every idempotent endomorphism is `0` or `id`.
* **Fitting's lemma** `IsIndec.nilpotent_or_bijective`: an endomorphism of an indecomposable
  representation is nilpotent or vertexwise bijective. (For a high power `φ^m`, `ker φ^m` and
  `im φ^m` are complementary subrepresentations at every vertex; the projection onto `im φ^m` along
  `ker φ^m` is an idempotent morphism.)
* `exists_indec_cover`: if `G` is projective in a wide `W` and `G → S` is nonzero for a `W`-simple
  `S`, then some indecomposable `W`-projective `P` has a nonzero map `P → S` (split `G` by
  idempotents, induction on the total dimension; no Krull–Schmidt).
-/

namespace QuiverMutation.ST

open Module Submodule.IsCompl

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### Powers of endomorphisms -/

/-- The `m`-th power of an endomorphism. -/
def HomSp.npow {X : Rep k B0} (φ : HomSp X X) : ℕ → HomSp X X
  | 0 => HomSp.id X
  | m + 1 => HomSp.comp φ (HomSp.npow φ m)

lemma HomSp.npow_apply {X : Rep k B0} (φ : HomSp X X) (m : ℕ) (i : Fin n) :
    (HomSp.npow φ m).1 i = (φ.1 i) ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [HomSp.npow, HomSp.comp_apply, ih, pow_succ']
    rfl

lemma HomSp.comp_npow_of_comp_eq {X Y : Rep k B0} {φ : HomSp X X} {g : HomSp X Y}
    (h : HomSp.comp g φ = g) (m : ℕ) : HomSp.comp g (HomSp.npow φ m) = g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [HomSp.npow, ← HomSp.comp_assoc, h, ih]

/-! ### Indecomposables and Fitting's lemma -/

/-- `X` is indecomposable: nonzero, and every idempotent endomorphism is `0` or `id`. -/
def IsIndec (X : Rep k B0) : Prop :=
  ¬ IsZeroRep X ∧ ∀ e : HomSp X X, HomSp.comp e e = e → e = 0 ∨ e = HomSp.id X

/-- **Fitting's lemma**: an endomorphism of an indecomposable representation is nilpotent or
vertexwise bijective. -/
theorem IsIndec.nilpotent_or_bijective {X : Rep k B0} (hX : IsIndec X) (φ : HomSp X X) :
    (∃ m, HomSp.npow φ m = 0) ∨ ∀ i, Function.Bijective (φ.1 i) := by
  have hev : ∀ᶠ m in Filter.atTop, ∀ i,
      IsCompl (LinearMap.ker ((φ.1 i) ^ m)) (LinearMap.range ((φ.1 i) ^ m)) :=
    Filter.eventually_all.2 fun i => LinearMap.eventually_isCompl_ker_pow_range_pow (φ.1 i)
  obtain ⟨m, hm, hm1⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have hc : ∀ i, IsCompl (LinearMap.range ((φ.1 i) ^ m)) (LinearMap.ker ((φ.1 i) ^ m)) :=
    fun i => (hm i).symm
  have hmor : ∀ i j (a : Fin (B0 i j).toNat) (x : X.V i),
      X.arr i j a (((φ.1 i) ^ m) x) = ((φ.1 j) ^ m) (X.arr i j a x) := by
    intro i j a x
    have := HomSp.comm (HomSp.npow φ m) i j a x
    rwa [HomSp.npow_apply, HomSp.npow_apply] at this
  have hker : ∀ i j (a : Fin (B0 i j).toNat) (x : X.V i), x ∈ LinearMap.ker ((φ.1 i) ^ m) →
      X.arr i j a x ∈ LinearMap.ker ((φ.1 j) ^ m) := by
    intro i j a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← hmor, hx, map_zero]
  have hran : ∀ i j (a : Fin (B0 i j).toNat) (x : X.V i), x ∈ LinearMap.range ((φ.1 i) ^ m) →
      X.arr i j a x ∈ LinearMap.range ((φ.1 j) ^ m) := by
    rintro i j a _ ⟨y, rfl⟩
    exact ⟨X.arr i j a y, (hmor i j a y).symm⟩
  let pr : ∀ i, X.V i →ₗ[k] X.V i := fun i => Submodule.IsCompl.projection (hc i)
  let e : HomSp X X := ⟨pr, mem_HomSp.2 fun i j a => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply]
    have h1 := projection_apply_mem (hc i) x
    have h2 : x - pr i x ∈ LinearMap.ker ((φ.1 i) ^ m) := by
      rw [← projection_eq_self_sub_projection (hc i)]
      exact projection_apply_mem (hc i).symm x
    have hx : X.arr i j a x = X.arr i j a (pr i x) + X.arr i j a (x - pr i x) := by
      rw [← map_add, add_sub_cancel]
    rw [hx, map_add, (projection_eq_self_iff (hc j) _).2 (hran i j a _ h1),
      (projection_apply_eq_zero_iff (hc j)).2 (hker i j a _ h2), add_zero]⟩
  have he : HomSp.comp e e = e := HomSp.ext' fun i x =>
    (projection_eq_self_iff (hc i) _).2 (projection_apply_mem (hc i) x)
  rcases hX.2 e he with h0 | h1
  · left
    refine ⟨m, HomSp.ext' fun i x => ?_⟩
    rw [HomSp.npow_apply, HomSp.zero_apply]
    have h0' : e.1 i (((φ.1 i) ^ m) x) = 0 := by rw [h0]; rfl
    change pr i (((φ.1 i) ^ m) x) = 0 at h0'
    rwa [(projection_eq_self_iff (hc i) _).2 (LinearMap.mem_range_self _ x)] at h0'
  · right
    intro i
    have hinj : Function.Injective (φ.1 i) := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      have hxm : x ∈ LinearMap.ker ((φ.1 i) ^ m) := by
        rw [LinearMap.mem_ker] at hx ⊢
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ, Module.End.mul_apply, hx, map_zero]
      have h0 := (projection_apply_eq_zero_iff (hc i)).2 hxm
      have hex : e.1 i x = x := by rw [h1]; rfl
      rw [Submodule.mem_bot, ← hex]
      exact h0
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- A nonzero map `g` with `g ∘ φ = g` forces `φ` to be bijective, if the source is
indecomposable. -/
theorem IsIndec.bijective_of_comp_eq {X Y : Rep k B0} (hX : IsIndec X) {φ : HomSp X X}
    {g : HomSp X Y} (hg : g ≠ 0) (h : HomSp.comp g φ = g) : ∀ i, Function.Bijective (φ.1 i) := by
  rcases IsIndec.nilpotent_or_bijective hX φ with ⟨m, hm⟩ | hb
  · exact absurd (by rw [← HomSp.comp_npow_of_comp_eq h m, hm, HomSp.comp_zero]) hg
  · exact hb

/-! ### Indecomposable projective covers exist -/

/-- If `G` is projective in `W` and maps nonzero to a `W`-simple `S`, some indecomposable
`W`-projective maps nonzero to `S`. -/
theorem exists_indec_cover {W : Rep k B0 → Prop} (hW : IsWide W) {G S : Rep k B0}
    (hG : IsWProj W G) (f : HomSp G S) (hf : f ≠ 0) :
    ∃ P : Rep k B0, IsIndec P ∧ IsWProj W P ∧ ∃ g : HomSp P S, g ≠ 0 := by
  induction h : G.tdim using Nat.strong_induction_on generalizing G with
  | _ d ih =>
  by_cases hI : IsIndec G
  · exact ⟨G, hI, hG, f, hf⟩
  have hG0 : ¬ IsZeroRep G := fun h0 => hf (HomSp.eq_zero_of_isZeroRep_left h0 f)
  obtain ⟨e, hee, he0, he1⟩ : ∃ e : HomSp G G, HomSp.comp e e = e ∧ e ≠ 0 ∧ e ≠ HomSp.id G := by
    by_contra hcon
    push Not at hcon
    refine hI ⟨hG0, fun e hee => ?_⟩
    by_cases h0 : e = 0
    · exact Or.inl h0
    · exact Or.inr (hcon e hee h0)
  have hee' : ∀ i (x : G.V i), e.1 i (e.1 i x) = e.1 i x := fun i x =>
    congrArg (fun φ : HomSp G G => φ.1 i x) hee
  have hfx : ∀ i (x : G.V i), x - e.1 i x ∈ LinearMap.ker (e.1 i) := by
    intro i x
    rw [LinearMap.mem_ker, map_sub, hee', sub_self]
  have htd := (imSESLeft e).tdim_eq
  have him0 : ¬ IsZeroRep (imRep e) := by
    intro h0
    refine he0 (HomSp.ext' fun i x => ?_)
    have := (isZeroRep_iff _).1 h0 i
    have hz : (imProj e).1 i x = 0 := Subsingleton.elim _ _
    have := congrArg Subtype.val hz
    rw [imProj_apply_coe] at this
    rw [this]
    rfl
  have hker0 : ¬ IsZeroRep (kerRep e) := by
    intro h0
    refine he1 (HomSp.ext' fun i x => ?_)
    have := (isZeroRep_iff _).1 h0 i
    have hz : (⟨x - e.1 i x, hfx i x⟩ : LinearMap.ker (e.1 i)) = 0 := Subsingleton.elim _ _
    have := congrArg Subtype.val hz
    simp only [ZeroMemClass.coe_zero, sub_eq_zero] at this
    rw [← this]
    rfl
  rw [isZeroRep_iff_tdim] at him0 hker0
  have hproj : ∀ {Y : Rep k B0} (ι : HomSp Y G), (∀ i, Function.Injective (ι.1 i)) → W Y →
      IsWProj W Y := fun ι hι hY =>
    ⟨hY, fun N hN => Nat.le_zero.1 ((extDim1_le_of_injective N ι hι).trans_eq (hG.2 N hN))⟩
  by_cases h1 : HomSp.comp f (imIncl e) = 0
  · have h2 : HomSp.comp f (kerIncl e) ≠ 0 := by
      intro h2
      refine hf (HomSp.ext' fun i x => ?_)
      have a1 : f.1 i (e.1 i x) = 0 := by
        have := congrArg (fun φ : HomSp (imRep e) S => φ.1 i ((imProj e).1 i x)) h1
        simpa using this
      have a2 : f.1 i (x - e.1 i x) = 0 := by
        have := congrArg (fun φ : HomSp (kerRep e) S => φ.1 i ⟨x - e.1 i x, hfx i x⟩) h2
        exact this
      rw [map_sub, a1, sub_zero] at a2
      rw [a2]
      rfl
    exact ih _ (by omega) (hproj _ (kerIncl_injective e) (hW.ker e hG.1 hG.1)) _ h2 rfl
  · exact ih _ (by omega) (hproj _ (imIncl_injective e) (hW.im e hG.1 hG.1)) _ h1 rfl

end QuiverMutation.ST
