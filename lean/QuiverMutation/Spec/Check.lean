import QuiverMutation.Spec.Spec
import QuiverMutation.CK.Full
import QuiverMutation.BMR.Main
import QuiverMutation.BBH.Classify
import QuiverMutation.FNPair.Main
import QuiverMutation.McMullen.Main
import QuiverMutation.SignCoh.Facet
import QuiverMutation.Laurent.Main
import QuiverMutation.Positivity.Main
import QuiverMutation.FiniteType.Finite2b
import QuiverMutation.SignCoherence.Main
import QuiverMutation.Tang.Main
import QuiverMutation.NormRoute.InstancesN3
import QuiverMutation.Ren.QuiverN
import QuiverMutation.Ren.Collatz38
import QuiverMutation.E2E.A_XN6
import QuiverMutation.TangNP.Main
import QuiverMutation.GIUp.Final2
import QuiverMutation.FeST.MainThm
import QuiverMutation.Kac.Transfer

/-!
# Every headline of `Spec.lean` is proved by the library

For each `Spec.specX` there is a `theorem checkX : Spec.specX` below, followed by `#print axioms checkX` (only
`propext`, `Classical.choice`, `Quot.sound` may appear; `scripts/spec_gate.sh` checks this). The bridge lemmas
identify the readable definitions of `Spec.lean` with the library's definitions; they live here, not in the spec.
-/

namespace Spec.Check

open QuiverMutation Matrix

variable {n : ℕ}

/-! ## Bridges: mutation and mutation equivalence -/

lemma sign_mul_max (x y : ℤ) :
    Int.sign x * max (x * y) 0 = max x 0 * max y 0 - max (-x) 0 * max (-y) 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Int.sign_eq_neg_one_of_neg hx]; simp only [max_def]; split_ifs <;> nlinarith
  · simp
  · rw [Int.sign_eq_one_of_pos hx]; simp only [max_def]; split_ifs <;> nlinarith

lemma mutate_eq (k : Fin n) (B : Spec.Mat n) : Spec.mutate k B = QuiverMutation.mutate k B := by
  funext i j
  simp only [Spec.mutate, QuiverMutation.mutate, pos]
  split_ifs
  · rfl
  · rw [sign_mul_max]; ring

lemma mutateSeq_eq (ks : List (Fin n)) (B : Spec.Mat n) :
    Spec.mutateSeq ks B = QuiverMutation.mutateSeq ks B := by
  simp only [Spec.mutateSeq, QuiverMutation.mutateSeq, mutate_eq]

lemma relabel_eq (σ : Equiv.Perm (Fin n)) (B : Spec.Mat n) : Spec.relabel σ B = QuiverMutation.relabel σ B := rfl

lemma mutEquiv_iff {B B' : Spec.Mat n} : Spec.MutEquiv B B' ↔ QuiverMutation.MutEquiv B B' := by
  simp only [Spec.MutEquiv, QuiverMutation.MutEquiv, mutateSeq_eq, relabel_eq]

lemma isAcyclic_iff {B : Spec.Mat n} : Spec.IsAcyclic B ↔ QuiverMutation.IsAcyclic B := Iff.rfl

lemma mutationAcyclic_iff {B : Spec.Mat n} : Spec.MutationAcyclic B ↔ QuiverMutation.MutationAcyclic B := by
  simp only [Spec.MutationAcyclic, QuiverMutation.MutationAcyclic, mutateSeq_eq, isAcyclic_iff]

lemma reflEquiv_iff {B B' : Spec.Mat n} : Spec.ReflEquiv B B' ↔ QuiverMutation.ReflEquiv B B' := by
  have h : (fun C C' : Spec.Mat n => ∃ k, Spec.IsSinkOrSource C k ∧ C' = Spec.mutate k C) = ReflStep := by
    funext C C'
    simp only [ReflStep, mutate_eq]
    rfl
  simp only [Spec.ReflEquiv, QuiverMutation.ReflEquiv, h]
  rfl

/-! ## §2: structure of mutation classes -/

theorem checkCalderoKeller : Spec.specCalderoKeller :=
  fun n _ _ hs ha ha' hm => reflEquiv_iff.2 (CK.calderoKeller n hs ha ha' (mutEquiv_iff.1 hm))

theorem checkBuanMarshReiten : Spec.specBuanMarshReiten :=
  fun _ _ B e hs hma => mutationAcyclic_iff.2 (BMR.buanMarshReiten B hs (mutationAcyclic_iff.1 hma) e)

theorem checkBBH : Spec.specBBH :=
  fun B hB => (not_congr mutationAcyclic_iff).trans (BBH.bbh_mutationCyclic_iff B hB)

theorem checkCongruenceNotComplete : Spec.specCongruenceNotComplete := by
  obtain ⟨Q, Q', h1, h2, hg, hn⟩ := FNPair.congruence_not_complete
  exact ⟨Q, Q', h1, h2, hg, fun h => hn (mutEquiv_iff.1 h)⟩

/-! ## §3: McMullen -/

lemma simpleReflection_eq (A : Spec.Mat n) (i : Fin n) : Spec.simpleReflection A i = reflMat A (simple i) := by
  ext a b
  simp only [Spec.simpleReflection, reflMat, simple, Matrix.sub_apply, Matrix.one_apply, vecMulVec_apply,
    Pi.single_apply, vecMul, dotProduct]
  by_cases ha : a = i
  · subst ha; simp [Finset.sum_ite_eq']
  · simp [ha]

lemma coxeterPolynomial_eq (B : Spec.Mat n) : Spec.coxeterPolynomial B = coxPoly ℝ B := by
  simp only [Spec.coxeterPolynomial, coxPoly, coxeter, reflProd, Spec.coxeterElement]
  congr 3
  congr 1
  funext i
  exact simpleReflection_eq _ i

theorem checkMcMullen : Spec.specMcMullen := by
  refine ⟨⟨McMullen.lehmer, McMullen.one_lt_lehmer, McMullen.lehmerPoly_lehmer⟩, ?_⟩
  intro n B hB hv lam hlam hroot
  obtain rfl := McMullen.lehmer_unique hlam hroot
  obtain ⟨r, hr, hroot'⟩ := McMullen.rho_ge_lehmer hB hv
  exact ⟨r, hr, by rw [coxeterPolynomial_eq]; exact hroot'⟩

/-! ## §5: c-vectors and the cluster algebra with principal coefficients -/

lemma mutateExt_fromRows (k : Fin n) (t : QuiverMutation.Seed n) :
    Spec.mutateExt k (Matrix.fromRows t.B t.C) = Matrix.fromRows (t.mutate k).B (t.mutate k).C := by
  ext (i | i) j
  · simp only [Spec.mutateExt, Matrix.fromRows_apply_inl, QuiverMutation.Seed.mutate, QuiverMutation.mutate,
      Sum.inl.injEq, pos]
    split_ifs
    · rfl
    · rw [sign_mul_max]; ring
  · simp only [Spec.mutateExt, Matrix.fromRows_apply_inr, Matrix.fromRows_apply_inl, QuiverMutation.Seed.mutate,
      pos, reduceCtorEq, false_or]
    split_ifs
    · rfl
    · rw [sign_mul_max]; ring

lemma foldl_mutateExt (ks : List (Fin n)) (t : QuiverMutation.Seed n) :
    ks.foldl (fun B k => Spec.mutateExt k B) (Matrix.fromRows t.B t.C) =
      Matrix.fromRows (ks.foldl (fun t k => t.mutate k) t).B (ks.foldl (fun t k => t.mutate k) t).C := by
  induction ks generalizing t with
  | nil => rfl
  | cons k ks ih => simp only [List.foldl_cons]; rw [mutateExt_fromRows, ih]

lemma cVector_eq (B0 : Spec.Mat n) (ks : List (Fin n)) (j i : Fin n) :
    Spec.cVector B0 ks j i = (seedOf B0 ks).C i j := by
  have h := foldl_mutateExt ks ⟨B0, 1⟩
  simp only [Spec.cVector, Spec.principal]
  rw [show (Matrix.fromRows B0 1 : Spec.ExtMat n) = Matrix.fromRows (⟨B0, 1⟩ : QuiverMutation.Seed n).B
    (⟨B0, 1⟩ : QuiverMutation.Seed n).C from rfl, h]
  rfl

theorem checkSignCoherence : Spec.specSignCoherence := by
  intro n B0 hB0 ks j
  simp only [cVector_eq]
  exact SignCoh.rootSC_of_isSkew hB0 ks j

/-- The spec's seeds are the library's seeds (`clusOf`), with the extended matrix split into two blocks. -/
lemma seed_eq (B0 : Spec.Mat n) (ks : List (Fin n)) :
    Spec.seed B0 ks = ⟨Matrix.fromRows (clusOf B0 ks).s.B (clusOf B0 ks).s.C, (clusOf B0 ks).x⟩ := by
  have key : ∀ (ks : List (Fin n)) (t : CSeed n),
      ks.foldl (fun t k => t.mutate k) (⟨Matrix.fromRows t.s.B t.s.C, t.x⟩ : Spec.Seed n) =
        ⟨Matrix.fromRows (ks.foldl (fun t k => t.mutate k) t).s.B (ks.foldl (fun t k => t.mutate k) t).s.C,
          (ks.foldl (fun t k => t.mutate k) t).x⟩ := by
    intro ks
    induction ks with
    | nil => intro t; rfl
    | cons k ks ih =>
      intro t
      simp only [List.foldl_cons]
      rw [← ih (t.mutate k)]
      congr 1
      simp only [Spec.Seed.mutate, CSeed.mutate, mutateExt_fromRows, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, CSeed.exch, pos]
      rfl
  exact key ks ⟨⟨B0, 1⟩, xinit⟩

lemma seed_x (B0 : Spec.Mat n) (ks : List (Fin n)) : (Spec.seed B0 ks).x = (clusOf B0 ks).x := by
  rw [seed_eq]

theorem checkLaurent : Spec.specLaurent := by
  intro n B0 hB0 ks l
  obtain ⟨f, hf⟩ := Laurent.laurent_phenomenon_sum hB0 ⟨ks, l, rfl⟩
  exact ⟨f, by rw [seed_x]; exact hf⟩

theorem checkPositivityInitial : Spec.specPositivityInitial := by
  intro n B0 hB0 ks l
  obtain ⟨g, hg, hx⟩ := Positivity.positivity_initial hB0 ks l
  exact ⟨g, hg, by rw [seed_x, ← hx, Laurent.iS_eq_sum]; rfl⟩

theorem checkPositivity : Spec.specPositivity := by
  intro n B0 hB0 ks ks' l
  obtain ⟨f, hf, hx⟩ := Positivity.positivity_principal hB0 ks ks' l
  exact ⟨f, hf, by rw [seed_x, seed_x]; exact hx⟩

/-! ## §4–5: finite type -/

/-- The library's name for a Dynkin family. -/
def toLib : Spec.Dynkin → FiniteType.DynkinFamily
  | .A => .A
  | .D => .D
  | .E => .E

lemma toLib_surjective : Function.Surjective toLib := by
  intro X; cases X
  · exact ⟨.A, rfl⟩
  · exact ⟨.D, rfl⟩
  · exact ⟨.E, rfl⟩

lemma valid_iff (X : Spec.Dynkin) (m : ℕ) : X.Valid m ↔ (toLib X).Valid m := by
  cases X <;> rfl

lemma abs_quiver (X : Spec.Dynkin) (i j : Fin n) :
    |(toLib X).quiver n i j| = if X.edge n i j ∨ X.edge n j i then 1 else 0 := by
  cases X <;>
    simp only [toLib, FiniteType.DynkinFamily.quiver, FPSTData.dynA, FPSTData.dynD, FPSTData.dynE,
      FPSTData.adjD, FPSTData.adjE, Spec.Dynkin.edge] <;>
    split_ifs <;> first | rfl | omega

lemma isOrientation_iff (X : Spec.Dynkin) (Q : Spec.Mat n) :
    X.IsOrientation Q ↔ FiniteType.IsOrientationOf (toLib X) Q := by
  simp only [Spec.Dynkin.IsOrientation, FiniteType.IsOrientationOf, abs_quiver]
  rfl

lemma dynkin_iff (B : Spec.Mat n) :
    (∃ X : Spec.Dynkin, X.Valid n ∧ ∃ Q : Spec.Mat n, X.IsOrientation Q ∧ Spec.MutEquiv B Q) ↔
      ∃ X : FiniteType.DynkinFamily, X.Valid n ∧
        ∃ Q : Mat n, FiniteType.IsOrientationOf X Q ∧ QuiverMutation.MutEquiv B Q := by
  simp only [valid_iff, isOrientation_iff, mutEquiv_iff]
  exact (toLib_surjective.exists (p := fun Y => Y.Valid n ∧
    ∃ Q : Mat n, FiniteType.IsOrientationOf Y Q ∧ QuiverMutation.MutEquiv B Q)).symm

theorem checkFiniteType : Spec.specFiniteType := by
  intro n B hB hc hn
  obtain ⟨-, h2, -, h4⟩ := FiniteType.finiteType_classification hB hc hn
  have hset : {z | Spec.IsClusterVariable B z} = {z | IsClusterVar B z} := by
    ext z; simp only [Set.mem_setOf_eq, Spec.IsClusterVariable, IsClusterVar, seed_x]
  refine ⟨?_, ?_⟩
  · rw [hset, dynkin_iff, h2, h4]
  · rw [dynkin_iff, ← h4]
    simp only [FiniteType.TwoFiniteFZ, mutEquiv_iff]

/-! ## §6: Kac's theorem -/

lemma simpleReflection_fun (A : Spec.Mat n) : Spec.simpleReflection A = Kac.r A :=
  funext fun i => simpleReflection_eq A i

lemma isRealRoot_iff (A : Spec.Mat n) (v : Fin n → ℤ) : Spec.IsRealRoot A v ↔ QuiverMutation.IsRealRoot A v := by
  constructor
  · intro h
    induction h with
    | simple i => exact .simple i
    | reflect i _ ih => rw [simpleReflection_eq]; exact .reflect i ih
  · intro h
    induction h with
    | simple i => exact .simple i
    | reflect i _ ih => rw [← simpleReflection_eq]; exact .reflect i ih

lemma isPosRealRoot_iff (A : Spec.Mat n) (v : Fin n → ℤ) : Spec.IsPosRealRoot A v ↔ Gabriel.IsPosRe A v := by
  simp only [Spec.IsPosRealRoot, Gabriel.IsPosRe, isRealRoot_iff, Nonneg]

lemma isPosImagRoot_iff (A : Spec.Mat n) (v : Fin n → ℤ) : Spec.IsPosImagRoot A v ↔ Gabriel.IsPosIm A v := by
  simp only [Spec.IsPosImagRoot, Gabriel.IsPosIm, simpleReflection_fun]
  rfl

section Reps

variable {K : Type} [Field K] {B0 : Spec.Mat n}

/-- A spec representation as a library representation (same data). -/
def repToLib (X : Spec.Rep K B0) : ST.Rep K B0 := { V := X.V, arr := X.arr }

/-- A library representation as a spec representation (same data). -/
def repOfLib (X : ST.Rep K B0) : Spec.Rep K B0 := { V := X.V, arr := X.arr }

def isoToLib {X Y : Spec.Rep K B0} (e : X.Iso Y) : ST.RepIso (repToLib X) (repToLib Y) := ⟨e.e, e.comm⟩

def isoOfLib {X Y : Spec.Rep K B0} (e : ST.RepIso (repToLib X) (repToLib Y)) : X.Iso Y := ⟨e.e, e.comm⟩

lemma isZero_iff (X : Spec.Rep K B0) : X.IsZero ↔ (repToLib X).IsZero := (ST.Rep.isZero_iff (repToLib X)).symm

lemma indecomposable_iff (X : Spec.Rep K B0) : X.Indecomposable ↔ Gabriel.IsIndec (repToLib X) := by
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨fun hz => h0 ((isZero_iff X).2 hz), fun Y Z e => ?_⟩
    rcases h (repOfLib Y) (repOfLib Z) ⟨isoOfLib (Y := (repOfLib Y).sum (repOfLib Z)) e⟩ with h1 | h1
    · exact Or.inl ((isZero_iff _).1 h1)
    · exact Or.inr ((isZero_iff _).1 h1)
  · rintro ⟨h0, h⟩
    refine ⟨fun hz => h0 ((isZero_iff X).1 hz), fun Y Z ⟨e⟩ => ?_⟩
    rcases h (repToLib Y) (repToLib Z) (isoToLib e) with h1 | h1
    · exact Or.inl ((isZero_iff Y).2 h1)
    · exact Or.inr ((isZero_iff Z).2 h1)

lemma hasIndecomposables_iff (α : Fin n → ℕ) (N : ℕ) :
    Spec.HasIndecomposables K B0 α N ↔ KacThm.PhiN K B0 α N := by
  constructor
  · rintro ⟨X, hX, hinj⟩
    refine ⟨fun a => KacThm.RepCl.mk (repToLib (X a)), fun a b hab => hinj a b ?_, fun a => ⟨?_, ?_⟩⟩
    · obtain ⟨e⟩ := KacThm.RepCl.mk_eq_iff.1 hab
      exact ⟨isoOfLib e⟩
    · exact (indecomposable_iff _).1 (hX a).1
    · exact (hX a).2
  · rintro ⟨f, hinj, hf⟩
    refine ⟨fun a => repOfLib (Quotient.out (f a)), fun a => ⟨?_, ?_⟩, fun a b ⟨e⟩ => hinj ?_⟩
    · have h := (hf a).1
      rw [← KacThm.RepCl.mk_out (f a)] at h
      exact (indecomposable_iff _).2 h
    · have h := (hf a).2
      rw [← KacThm.RepCl.mk_out (f a)] at h
      exact h
    · rw [← KacThm.RepCl.mk_out (f a), ← KacThm.RepCl.mk_out (f b)]
      exact KacThm.RepCl.mk_eq_iff.2 ⟨isoToLib e⟩

end Reps

theorem checkKac : Spec.specKac := by
  intro K _ _ n B0 hl α
  obtain ⟨h1, h2, h3⟩ := KacThm.kac_theorem K B0 hl α
  simp only [hasIndecomposables_iff, isPosRealRoot_iff, isPosImagRoot_iff]
  exact ⟨h1, h2, h3⟩

/-! ## §7: Felikson–Shapiro–Tumarkin -/

/-- A library gluing as a spec gluing (same data). -/
def gluingOfLib {D : Type} (G : Surfaces.Gluing D) : Spec.Surface.Gluing D := ⟨G.σ, G.α, G.σ3, G.σne, G.α2⟩

/-- A spec gluing as a library gluing (same data). -/
def gluingToLib {D : Type} (G : Spec.Surface.Gluing D) : Surfaces.Gluing D := ⟨G.σ, G.α, G.σ3, G.σne, G.α2⟩

lemma exceptional_eq : Spec.exceptionalQuivers = FeST.exceptional := rfl

theorem checkFeST : Spec.specFeST := by
  intro n S hS hc hn
  have hfin : Spec.MutationFinite S ↔ FeST.MutFinite S := by
    simp only [Spec.MutationFinite, mutateSeq_eq]
    rfl
  rw [hfin, FeST.fest_main_theorem S hS hc hn]
  apply or_congr
  · constructor
    · rintro ⟨D, i1, i2, G, e, hG, hB⟩
      exact ⟨D, i1, i2, gluingOfLib G, e, hG, hB⟩
    · rintro ⟨D, i1, i2, G, e, hG, hB⟩
      exact ⟨D, i1, i2, gluingToLib G, e, hG, hB⟩
  · simp only [FeST.IsExceptionalType, FeST.MutEquivTo, mutEquiv_iff, exceptional_eq]

/-! ## §8: eventual sign-coherence fails -/

theorem checkEventualSignCoherenceFails : Spec.specEventualSignCoherenceFails := by
  obtain ⟨hs, hmono, -, hsign, hneg, -, -⟩ := SignCoherence.esc_counterexample
  refine ⟨SignCoherence.escB, hs, ?_⟩
  simp only [mutateSeq_eq]
  exact ⟨hmono, hsign, hneg⟩

/-! ## §9: undecidability -/

lemma mutEquiv_fun_eq {N : ℕ} (B0 : Spec.Mat N) :
    (fun B : Spec.Mat N => Spec.MutEquiv B0 B) = fun B => QuiverMutation.MutEquiv B0 B :=
  funext fun _ => propext mutEquiv_iff

theorem checkMutEquivUndecidable : Spec.specMutEquivUndecidable :=
  ⟨Tang.tangN, Tang.tangB0, Tang.tangB0_skew, by rw [mutEquiv_fun_eq]; exact Tang.mutEquiv_undecidable⟩

theorem checkUndecidable62 : Spec.specUndecidable62 := by
  obtain ⟨B0, hs, hu⟩ := NormRoute.exists_undecidable_quiver_62
  exact ⟨B0, hs, by rw [mutEquiv_fun_eq]; exact hu⟩

theorem checkUndecidable38 : Spec.specUndecidable38 := by
  obtain ⟨B0, hs, hu⟩ := NormRoute.ren_undecidable_quiver38
  exact ⟨B0, hs, by rw [mutEquiv_fun_eq]; exact hu⟩

theorem checkCollatzQuiver38 : Spec.specCollatzQuiver38 := by
  obtain ⟨src, tgt, hs, hc, h⟩ := NormRoute.collatz_quiver38
  exact ⟨src, tgt, hs, hc, fun m => (h m).trans mutEquiv_iff.symm⟩

/-! ## §10: complexity (instantiated with the library's algorithms) -/

/-- The polynomial-time decider `decidePolyN6` (`E2E/A_N6Final.lean`), as a `Spec.Costed` function. -/
def decidePolySpec {n : ℕ} (B : Spec.Mat n) : Spec.Costed Bool :=
  ⟨(decidePolyN6 B).val, (decidePolyN6 B).cost⟩

theorem checkMutationAcyclicInP : Spec.specMutationAcyclicInP decidePolySpec := by
  intro n B hB
  obtain ⟨h1, h2⟩ := mutationAcyclic_in_P_N6X B hB
  obtain ⟨-, h3⟩ := mutationAcyclic_in_P_N6X_sharp B hB
  exact ⟨h1.trans mutationAcyclic_iff.symm, h2, h3⟩

/-- A spec X3C instance as a library instance. -/
def x3cToLib (I : Spec.X3C) : TangNP.X3C := ⟨I.q, I.sets, I.card_sets⟩

/-- Tang's reduction `tangReduce` (`TangNP/Reduction.lean`). -/
def tangReduceSpec (I : Spec.X3C) : Σ N : ℕ, Spec.Mat N × Spec.Mat N := TangNP.tangReduce (x3cToLib I)

/-- Tang's reduction with its step count, `tangReduceC` (`TangNP/Cost.lean`). -/
def tangReduceCSpec (I : Spec.X3C) : Spec.Costed (List (List ℤ) × List (List ℤ)) :=
  ⟨(TangNP.tangReduceC (x3cToLib I)).val, (TangNP.tangReduceC (x3cToLib I)).cost⟩

theorem checkStrongNPHard : Spec.specStrongNPHard tangReduceSpec tangReduceCSpec := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := TangNP.tang_strong_np
  exact ⟨fun I => (h1 (x3cToLib I)).trans mutEquiv_iff.symm, fun I => h2 (x3cToLib I), fun I => h3 (x3cToLib I),
    fun I => h4 (x3cToLib I), fun I => h5 (x3cToLib I), fun I => h6 (x3cToLib I), fun I => h7 (x3cToLib I)⟩

/-- The GI-oracle algorithm `meqViaGI` (`GIUp/GadgetRed.lean`). -/
def meqViaGISpec (gi : (m : ℕ) → Spec.Mat m → Spec.Mat m → Bool) {n : ℕ} (B B' : Spec.Mat n) :
    Spec.OCosted Bool :=
  ⟨(GIUp.meqViaGI gi B B').val, (GIUp.meqViaGI gi B B').cost, (GIUp.meqViaGI gi B B').queries⟩

/-- The reduction from graph isomorphism `giToMeqC` (`GIUp/EndToEnd.lean`). -/
def giToMeqSpec {p : ℕ} (A A' : Spec.Mat p) : Spec.Costed (Σ N : ℕ, Spec.Mat N × Spec.Mat N) :=
  ⟨(GIUp.giToMeqC A A').val, (GIUp.giToMeqC A A').cost⟩

set_option exponentiation.threshold 300 in
theorem checkMutEquivGI : Spec.specMutEquivGI meqViaGISpec giToMeqSpec := by
  obtain ⟨hup, hlow⟩ := GIUp.meq_polyEquiv_GI
  refine ⟨fun gi hgi n B B' hB hB' => ?_, fun p A A' => ?_⟩
  · obtain ⟨h1, h2⟩ := hup gi hgi n B B' hB hB'
    exact ⟨h1.trans (and_congr mutationAcyclic_iff.symm mutEquiv_iff.symm), h2⟩
  · obtain ⟨h1, h2⟩ := hlow p A A'
    exact ⟨h1.trans mutEquiv_iff.symm, h2⟩

end Spec.Check

/-! ## Axioms -/

#print axioms Spec.Check.checkCalderoKeller
#print axioms Spec.Check.checkBuanMarshReiten
#print axioms Spec.Check.checkBBH
#print axioms Spec.Check.checkCongruenceNotComplete
#print axioms Spec.Check.checkMcMullen
#print axioms Spec.Check.checkSignCoherence
#print axioms Spec.Check.checkLaurent
#print axioms Spec.Check.checkPositivityInitial
#print axioms Spec.Check.checkPositivity
#print axioms Spec.Check.checkFiniteType
#print axioms Spec.Check.checkFeST
#print axioms Spec.Check.checkKac
#print axioms Spec.Check.checkEventualSignCoherenceFails
#print axioms Spec.Check.checkMutEquivUndecidable
#print axioms Spec.Check.checkUndecidable62
#print axioms Spec.Check.checkUndecidable38
#print axioms Spec.Check.checkCollatzQuiver38
#print axioms Spec.Check.checkMutationAcyclicInP
#print axioms Spec.Check.checkStrongNPHard
#print axioms Spec.Check.checkMutEquivGI
