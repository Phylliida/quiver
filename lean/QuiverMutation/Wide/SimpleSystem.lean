import QuiverMutation.Wide.Cover
import QuiverMutation.Wide.Lattice
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The simple system of a wide subcategory (Route A, Step D′)

Let `W` be a wide subcategory of `Rep k B0` with
* **(H1)** a projective generator `G` (`IsWProjGen W G`), and
* **(H2)** a saturated class lattice (`IsSat W`: `d • x ∈ L(W)`, `d ≠ 0` ⇒ `x ∈ L(W)`).

**Simple-system theorem** (`exists_simpleSystem`): there are `W`-simples `S 0, …, S (m-1)`
(`IsSimpleSystem W S`) such that
* every `W`-simple is isomorphic to some `S a`, and the `S a` are pairwise Hom-orthogonal;
* each `S a` is exceptional (`End = k`, `Ext¹ = 0`) and `Ext¹(S b, S a) = 0` for `a < b`;
* the classes `[S a]` are a `ℤ`-basis of `L(W)`;
* every object of `W` has a finite filtration with factors isomorphic to the `S a`
  (`Filt.dimv_eq_sum`: its class is a nonnegative integer combination of the `[S a]`).

Proof: covers (`Cover.lean`) give `χ([P_b], [S_a]) = δ_ab · dim End S_a`, hence linear independence
and finiteness; `End S_a = k` because each `(S_a)_i` is a vector space over the division ring
`End S_a` (`IsWSimple.homDim_dvd`) and `L(W)` is saturated; the order by decreasing total dimension
of the covers makes `Ext¹` acyclic (`tdim_lt_of_ext`).
-/

namespace QuiverMutation.ST

open Module

variable {n : ℕ} {k : Type} [Field k] {B0 : Mat n}

/-! ### `End S` as a division algebra; `dim End S` divides every `dim Sᵢ` -/

section EndAlg

variable (S : Rep k B0)

/-- `End S` as a `k`-subalgebra of `Π i, End_k(S_i)`. -/
def endSub : Subalgebra k ((i : Fin n) → Module.End k (S.V i)) where
  carrier := {φ | φ ∈ HomSp S S}
  mul_mem' {φ ψ} hφ hψ := (HomSp.comp ⟨φ, hφ⟩ ⟨ψ, hψ⟩).2
  one_mem' := (HomSp.id S).2
  add_mem' hφ hψ := (HomSp S S).add_mem hφ hψ
  zero_mem' := (HomSp S S).zero_mem
  algebraMap_mem' c := by
    have : algebraMap k ((i : Fin n) → Module.End k (S.V i)) c = c • (HomSp.id S).1 := by
      funext i
      ext x
      simp [Algebra.algebraMap_eq_smul_one]
    change _ ∈ HomSp S S
    rw [this]
    exact (HomSp S S).smul_mem c (HomSp.id S).2

variable {S}

lemma finrank_endSub : finrank k (endSub S) = homDim S S := by
  rw [← Subalgebra.finrank_toSubmodule]
  rfl

variable {W : Rep k B0 → Prop} (hW : IsWide W)
include hW

lemma IsWSimple.endSub_isUnit_or_eq_zero (hS : IsWSimple W S) (d : endSub S) :
    IsUnit d ∨ d = 0 := by
  by_cases h : d = 0
  · exact Or.inr h
  left
  have hd : (⟨d.1, d.2⟩ : HomSp S S) ≠ 0 := fun h0 => h (Subtype.ext (congrArg Subtype.val h0))
  obtain ⟨ψ, h1, h2⟩ := hS.isUnit_end hW _ hd
  exact ⟨⟨d, ⟨ψ.1, ψ.2⟩, Subtype.ext (congrArg Subtype.val h2),
    Subtype.ext (congrArg Subtype.val h1)⟩, rfl⟩

omit hW in
lemma IsWSimple.endSub_nontrivial (hS : IsWSimple W S) : Nontrivial (endSub S) := by
  refine nontrivial_of_ne 1 0 fun h => hS.2.1 ?_
  rw [isZeroRep_iff]
  intro i
  refine ⟨fun x y => ?_⟩
  have h' : ∀ z : S.V i, z = 0 := fun z => by
    have := congrArg (fun d : endSub S => d.1 i z) h
    exact this
  rw [h' x, h' y]

/-- **`dim End S` divides `dim Sᵢ`** for a `W`-simple `S`: `Sᵢ` is a vector space over the division
ring `End S`. -/
theorem IsWSimple.homDim_dvd (hS : IsWSimple W S) (i : Fin n) :
    homDim S S ∣ finrank k (S.V i) := by
  haveI := hS.endSub_nontrivial
  letI : DivisionRing (endSub S) := DivisionRing.ofIsUnitOrEqZero (hS.endSub_isUnit_or_eq_zero hW)
  let ev : endSub S →+* Module.End k (S.V i) :=
    (Pi.evalRingHom (fun i => Module.End k (S.V i)) i).comp (endSub S).val.toRingHom
  letI : Module (endSub S) (S.V i) := Module.compHom (S.V i) ev
  haveI : IsScalarTower k (endSub S) (S.V i) := ⟨fun _ _ _ => rfl⟩
  have h := Module.finrank_mul_finrank k (endSub S) (S.V i)
  rw [finrank_endSub] at h
  exact Dvd.intro _ h

end EndAlg

/-! ### The Euler form of `euler_general` as a linear form -/

variable (B0) in
/-- `χ(x, -)`, `χ(x, y) = Σᵢ xᵢ yᵢ - Σᵢⱼ (B0 i j)₊ xᵢ yⱼ` (the form of `euler_general`). -/
def chiG (x : Vec n) : Vec n →ₗ[ℤ] ℤ where
  toFun y := ∑ i, x i * y i - ∑ i, ∑ j, ((B0 i j).toNat : ℤ) * (x i * y j)
  map_add' y z := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma euler_chiG (X Y : Rep k B0) :
    (homDim X Y : ℤ) - extDim1 X Y = chiG B0 X.dimv Y.dimv :=
  euler_general X Y

/-! ### Simple systems -/

/-- The class lattice of `W` is saturated in `ℤⁿ`. -/
def IsSat (W : Rep k B0 → Prop) : Prop :=
  ∀ (x : Vec n) (d : ℤ), d ≠ 0 → d • x ∈ classLat W → x ∈ classLat W

/-- A **simple system** of `W`: representatives of the `W`-simples, pairwise Hom-orthogonal,
exceptional, `Ext¹`-acyclic in the given order, with classes a `ℤ`-basis of `L(W)`, such that every
object of `W` is filtered by them. -/
structure IsSimpleSystem (W : Rep k B0 → Prop) {m : ℕ} (S : Fin m → Rep k B0) : Prop where
  simple : ∀ a, IsWSimple W (S a)
  exhaust : ∀ X, IsWSimple W X → ∃ a, Nonempty (RepIso (S a) X)
  hom : ∀ a b, a ≠ b → homDim (S a) (S b) = 0
  exc : ∀ a, IsExc (S a)
  ext : ∀ a b, a < b → extDim1 (S b) (S a) = 0
  linIndep : LinearIndependent ℤ fun a => (S a).dimv
  span : Submodule.span ℤ (Set.range fun a => (S a).dimv) = classLat W
  filt : ∀ M, W M → Filt (fun X => ∃ a, Nonempty (RepIso (S a) X)) M

/-- The class of an object filtered by (isomorphic copies of) the `S a` is a nonnegative integer
combination of the `[S a]`. -/
theorem Filt.dimv_eq_sum {m : ℕ} {S : Fin m → Rep k B0} {M : Rep k B0}
    (hM : Filt (fun X => ∃ a, Nonempty (RepIso (S a) X)) M) :
    ∃ c : Fin m → ℕ, M.dimv = ∑ a, (c a : ℤ) • (S a).dimv := by
  induction hM with
  | zero h =>
    refine ⟨0, ?_⟩
    rw [show _ = (0 : Vec n) from h]
    simp
  | base h =>
    obtain ⟨a, ⟨e⟩⟩ := h
    refine ⟨fun b => if b = a then 1 else 0, ?_⟩
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact e.dimv_eq.symm
  | ext E _ _ ihA ihC =>
    obtain ⟨cA, hA⟩ := ihA
    obtain ⟨cC, hC⟩ := ihC
    refine ⟨cA + cC, ?_⟩
    rw [E.dimv_eq, hA, hC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.add_apply, Nat.cast_add, add_smul]

lemma homDim_self_ne_zero {S : Rep k B0} (hS : ¬ IsZeroRep S) : homDim S S ≠ 0 := by
  intro h
  refine hS ((isZeroRep_iff S).2 fun i => ⟨fun x y => ?_⟩)
  have h0 := homDim_eq_zero_iff.1 h (HomSp.id S)
  have hx : x = 0 := congrArg (fun φ : HomSp S S => φ.1 i x) h0
  have hy : y = 0 := congrArg (fun φ : HomSp S S => φ.1 i y) h0
  rw [hx, hy]

section SST

variable {W : Rep k B0 → Prop} (hW : IsWide W) {G : Rep k B0} (hG : IsWProjGen W G)
include hW hG

/-- Pairwise non-isomorphic `W`-simples have linearly independent classes. -/
theorem linIndep_wSimple {r : ℕ} {T : Fin r → Rep k B0} (hT : ∀ a, IsWSimple W (T a))
    (hne : ∀ a b, a ≠ b → IsEmpty (RepIso (T a) (T b))) :
    LinearIndependent ℤ fun a => (T a).dimv := by
  choose P hP hPp f hf using fun a => exists_cover hW hG (hT a)
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have key : ∀ a, chiG B0 (P b).dimv (T a).dimv =
      if a = b then (homDim (T b) (T b) : ℤ) else 0 := by
    intro a
    rw [← euler_chiG, (hPp b).2 _ (hT a).1, Nat.cast_zero, sub_zero]
    split_ifs with hab
    · subst hab
      rw [(hP a).homDim_cover_self hW (hPp a) (hT a) (f a) (hf a)]
    · rw [(hP b).homDim_cover_of_not_iso hW (hPp b) (hT b) (f b) (hf b) (hT a)
        (hne b a (Ne.symm hab)), Nat.cast_zero]
  have h1 := congrArg (chiG B0 (P b).dimv) hg
  rw [map_sum, map_zero] at h1
  simp only [map_smul, key, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  have hd : (homDim (T b) (T b) : ℤ) ≠ 0 := by exact_mod_cast homDim_self_ne_zero (hT b).2.1
  exact (mul_eq_zero.1 h1).resolve_right hd

/-- There is a finite family of representatives of the `W`-simples. -/
theorem exists_wSimple_reps : ∃ (m : ℕ) (T : Fin m → Rep k B0), (∀ a, IsWSimple W (T a)) ∧
    (∀ a b, a ≠ b → IsEmpty (RepIso (T a) (T b))) ∧
    ∀ X, IsWSimple W X → ∃ a, Nonempty (RepIso (T a) X) := by
  classical
  let Fam : ℕ → Prop := fun r => ∃ T : Fin r → Rep k B0, (∀ a, IsWSimple W (T a)) ∧
    ∀ a b, a ≠ b → IsEmpty (RepIso (T a) (T b))
  have hbound : ∀ r, Fam r → r ≤ n := by
    rintro r ⟨T, hT, hne⟩
    have := (linIndep_wSimple hW hG hT hne).fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at this
  have h0 : Fam 0 := ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0⟩
  set m := Nat.findGreatest Fam n
  obtain ⟨T, hT, hne⟩ : Fam m := Nat.findGreatest_spec (Nat.zero_le n) h0
  have hmax : ¬ Fam (m + 1) := by
    by_cases hmn : m + 1 ≤ n
    · exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) hmn
    · exact fun h => hmn (hbound _ h)
  refine ⟨m, T, hT, hne, fun X hX => ?_⟩
  by_contra hcon
  push Not at hcon
  have hiso : ∀ a, IsEmpty (RepIso (T a) X) := hcon
  refine hmax ⟨Fin.snoc (α := fun _ => Rep k B0) T X, fun a => ?_, fun a b hab => ?_⟩
  · rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl
    · simpa using hT a
    · simpa using hX
  · rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact hne a b fun e => hab (by rw [e])
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hiso a
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨fun e => (hiso b).false e.symm⟩
    · exact absurd rfl hab

variable (hsat : IsSat W)
include hsat

/-- **Simple-system theorem**: a wide subcategory with a projective generator and a saturated class
lattice has a simple system. -/
theorem exists_simpleSystem : ∃ (m : ℕ) (S : Fin m → Rep k B0), IsSimpleSystem W S := by
  classical
  obtain ⟨m, T, hT, hne, hex⟩ := exists_wSimple_reps hW hG
  choose P hP hPp f hf using fun a => exists_cover hW hG (hT a)
  let σ := Tuple.sort fun a => -((P a).tdim : ℤ)
  have hσ := Tuple.monotone_sort fun a => -((P a).tdim : ℤ)
  have hmono : ∀ a b, a ≤ b → (P (σ b)).tdim ≤ (P (σ a)).tdim := by
    intro a b hab
    have := hσ hab
    simp only [Function.comp_apply, neg_le_neg_iff, Nat.cast_le] at this
    exact this
  set S : Fin m → Rep k B0 := T ∘ σ with hSdef
  have hS : ∀ a, IsWSimple W (S a) := fun a => hT (σ a)
  have hli : LinearIndependent ℤ fun a => (S a).dimv :=
    (linIndep_wSimple hW hG hT hne).comp σ σ.injective
  have hexS : ∀ X, IsWSimple W X → ∃ a, Nonempty (RepIso (S a) X) := by
    intro X hX
    obtain ⟨b, hb⟩ := hex X hX
    exact ⟨σ.symm b, by simp only [hSdef, Function.comp_apply, Equiv.apply_symm_apply]; exact hb⟩
  have hfilt : ∀ M, W M → Filt (fun X => ∃ a, Nonempty (RepIso (S a) X)) M := fun M hM =>
    (hW.filt_wSimple hM).mono hexS
  have hspan : Submodule.span ℤ (Set.range fun a => (S a).dimv) = classLat W := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact dimv_mem_classLat (hS a).1
    · rw [classLat, Submodule.span_le]
      rintro _ ⟨M, hM, rfl⟩
      obtain ⟨c, hc⟩ := (hfilt M hM).dimv_eq_sum
      rw [hc]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hext : ∀ a b, a ≤ b → extDim1 (S b) (S a) = 0 := by
    intro a b hab
    by_contra h
    have := tdim_lt_of_ext hW (hPp (σ b)) (hT (σ b)) (f (σ b)) (hf (σ b)) (hP (σ a)) (hPp (σ a))
      (hT (σ a)) (f (σ a)) (hf (σ a)) h
    have := hmono a b hab
    omega
  have hend : ∀ a, homDim (S a) (S a) = 1 := by
    intro a
    set d := homDim (S a) (S a)
    have hd0 : d ≠ 0 := homDim_self_ne_zero (hS a).2.1
    have hdvd : ∀ i, d ∣ finrank k ((S a).V i) := fun i => (hS a).homDim_dvd hW i
    let x : Vec n := fun i => ((finrank k ((S a).V i) / d : ℕ) : ℤ)
    have hx : (d : ℤ) • x = (S a).dimv := by
      funext i
      simp only [x, Pi.smul_apply, smul_eq_mul, Rep.dimv]
      exact_mod_cast Nat.mul_div_cancel' (hdvd i)
    have hxL : x ∈ classLat W := hsat x d (by exact_mod_cast hd0)
      (by rw [hx]; exact dimv_mem_classLat (hS a).1)
    rw [← hspan] at hxL
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hxL
    have h0 : ∑ b, ((d : ℤ) * c b - if b = a then 1 else 0) • (S b).dimv = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hc, hx, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have h1 := Fintype.linearIndependent_iff.1 hli _ h0 a
    simp only [if_true] at h1
    have h2 : (d : ℤ) * c a = 1 := by linarith
    exact_mod_cast Int.eq_one_of_mul_eq_one_right (Nat.cast_nonneg d) h2
  refine ⟨m, S, ⟨hS, hexS, fun a b hab => ?_, fun a => ⟨hend a, hext a a le_rfl⟩,
    fun a b hab => hext a b hab.le, hli, hspan, hfilt⟩⟩
  exact (hS a).homDim_eq_zero_of_not_iso hW (hS b) (hne (σ a) (σ b) (σ.injective.ne hab))

end SST

end QuiverMutation.ST
