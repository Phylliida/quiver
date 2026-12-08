import QuiverMutation.Gabriel.ReflIndec
import QuiverMutation.Gabriel.Coxeter

/-!
# Gabriel's theorem, Dynkin direction, via Coxeter functors (GAB, part 2)

[BGP, §2, Thm 2.? (Gabriel's theorem)]: let `B` be skew-symmetric and acyclic with positive definite
symmetric Cartan matrix `cartan B`. Over any field:
* `dimv_root_of_indec`: the dimension vector of every indecomposable is a positive root
  (`(x, x) = 2`, `x ≥ 0`);
* `iso_of_dimv_eq`: indecomposables with the same dimension vector are isomorphic;
* `exists_indec_of_root`: every positive root is the dimension vector of an indecomposable;
* `finiteType_of_posDef`: finite representation type.

Method [BGP]: run the forward process `V, F^+V, F^+F^+V, …` along a periodic admissible sink sequence
(`SinkSeq`). By `exists_not_nonneg` the dimension vectors would leave `ℕⁿ`, so some iterate is the simple
representation at the current sink. Induction on that exit time gives the root property and uniqueness
(`F^- F^+ ≅ id`); existence runs the vector process to its first exit (`eq_simple_of_exit`) and builds back
with `F^-`.
-/

namespace QuiverMutation.Gabriel

open Module ST Matrix

variable {n : ℕ} {k : Type} [Field k]

/-! ### Functoriality on isomorphisms -/

section MapIso

variable {B R : Mat n} {v : Fin n} (hr : IsSinkRefl v B R)

lemma RepIso.symm_comp_hom {B0 : Mat n} {X Y : Rep k B0} (φ : RepIso X Y) :
    HomSp.comp φ.symm.hom φ.hom = HomSp.id X :=
  HomSp.ext' fun i x => by simp

lemma RepIso.hom_comp_symm {B0 : Mat n} {X Y : Rep k B0} (φ : RepIso X Y) :
    HomSp.comp φ.hom φ.symm.hom = HomSp.id Y :=
  HomSp.ext' fun i x => by simp

/-- A morphism with a two-sided inverse is bijective at every vertex. -/
lemma bij_of_inverse {B0 : Mat n} {X Y : Rep k B0} (f : HomSp X Y) (g : HomSp Y X)
    (h1 : HomSp.comp g f = HomSp.id X) (h2 : HomSp.comp f g = HomSp.id Y) (i : Fin n) :
    Function.Bijective (f.1 i) := by
  refine ⟨fun a b hab => ?_, fun y => ⟨g.1 i y, ?_⟩⟩
  · have := congrArg (fun F : HomSp X X => F.1 i a) h1
    have h' := congrArg (fun F : HomSp X X => F.1 i b) h1
    simp only [HomSp.comp_apply, LinearMap.comp_apply, HomSp.id_apply, LinearMap.id_apply] at this h'
    rw [← this, ← h', hab]
  · have := congrArg (fun F : HomSp Y Y => F.1 i y) h2
    simpa using this

/-- `F_v^-` preserves isomorphisms. -/
noncomputable def Sm.mapIso {W W' : Rep k R} (φ : RepIso W W') : RepIso (Sm hr W) (Sm hr W') :=
  RepIso.ofBij (Sm.map hr φ.hom) (bij_of_inverse _ (Sm.map hr φ.symm.hom)
    (by rw [← Sm.map_comp, RepIso.symm_comp_hom, Sm.map_id])
    (by rw [← Sm.map_comp, RepIso.hom_comp_symm, Sm.map_id]))

/-- `F_v^+` preserves isomorphisms. -/
noncomputable def Sp.mapIso {V V' : Rep k B} (φ : RepIso V V') : RepIso (Sp hr V) (Sp hr V') :=
  RepIso.ofBij (Sp.map hr φ.hom) (bij_of_inverse _ (Sp.map hr φ.symm.hom)
    (by rw [← Sp.map_comp, RepIso.symm_comp_hom, Sp.map_id])
    (by rw [← Sp.map_comp, RepIso.hom_comp_symm, Sp.map_id]))

end MapIso

/-! ### The forward process along a sink sequence -/

section Process

variable {B : Mat n} (sq : SinkSeq B)

/-- The vector process started at time `t`. -/
abbrev xsAt (t : ℕ) (x : Vec n) : ℕ → Vec n := xs (cartan B) (fun u => sq.ks (t + u)) x

lemma xs_succ_shift (S : Mat n) (ks : ℕ → Fin n) (x : Vec n) :
    ∀ s, xs S ks x (s + 1) = xs S (fun u => ks (u + 1)) (Kac.r S (ks 0) *ᵥ x) s
  | 0 => rfl
  | s + 1 => by rw [xs_succ, xs_succ_shift S ks x s, xs_succ]

lemma xsAt_succ_eq (t : ℕ) (x : Vec n) (s : ℕ) :
    xsAt sq t x (s + 1) = xsAt sq (t + 1) (Kac.r (cartan B) (sq.ks t) *ᵥ x) s := by
  rw [xsAt, xs_succ_shift]
  have : (fun u => sq.ks (t + (u + 1))) = fun u => sq.ks (t + 1 + u) := by
    funext u; congr 1; omega
  rw [this]
  rfl

lemma dimv_nonneg {B0 : Mat n} (V : Rep k B0) : Nonneg V.dimv := fun i => by
  simp [Rep.dimv]

lemma dimv_ne_zero_of_indec {B0 : Mat n} {V : Rep k B0} (hV : IsIndec V) : V.dimv ≠ 0 := hV.1

/-- **Root property and uniqueness, by induction on the exit time.** -/
theorem root_and_unique (hS : IsCartanLike (cartan B)) :
    ∀ N t (V : Rep k (sq.Q t)), IsIndec V → (∃ s ≤ N, ¬ Nonneg (xsAt sq t V.dimv s)) →
      bil (cartan B) V.dimv V.dimv = 2 ∧
        ∀ W : Rep k (sq.Q t), IsIndec W → W.dimv = V.dimv → Nonempty (RepIso V W) := by
  intro N
  induction N with
  | zero =>
    intro t V hV ⟨s, hs, hns⟩
    obtain rfl : s = 0 := by omega
    exact absurd (dimv_nonneg V) hns
  | succ N ih =>
    intro t V hV ⟨s, hs, hns⟩
    have hloop : ((sq.Q t) (sq.ks t) (sq.ks t)).toNat = 0 := (sq.step t).sinkB _
    by_cases hd : V.dimv = simple (sq.ks t)
    · refine ⟨by rw [hd]; exact bil_simple_simple hS _, fun W hW hWd => ?_⟩
      obtain ⟨φ⟩ := iso_simple_of_dimv (k := k) hloop hd
      obtain ⟨ψ⟩ := iso_simple_of_dimv (k := k) hloop (hWd.trans hd)
      exact ⟨φ.trans ψ.symm⟩
    · obtain ⟨hV', hdV', ⟨ηV⟩⟩ := stepPlus (sq.step t) hV hd
      rcases Nat.eq_zero_or_pos s with rfl | hs0
      · exact absurd (dimv_nonneg V) hns
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      rw [xsAt_succ_eq] at hns
      have hdV'' : (Sp (sq.step t) V).dimv = Kac.r (cartan B) (sq.ks t) *ᵥ V.dimv := by
        rw [hdV', sq.reflVec_eq]
      obtain ⟨hroot, huniq⟩ := ih (t + 1) (Sp (sq.step t) V) hV' ⟨s', by omega, by rw [hdV'']; exact hns⟩
      refine ⟨?_, fun W hW hWd => ?_⟩
      · rw [hdV'', Kac.r, bil_reflSimple hS] at hroot
        exact hroot
      · obtain ⟨hW', hdW', ⟨ηW⟩⟩ := stepPlus (sq.step t) hW (hWd ▸ hd)
        obtain ⟨φ⟩ := huniq _ hW' (by rw [hdW', hdV', hWd])
        exact ⟨(ηV.symm.trans (Sm.mapIso (sq.step t) φ)).trans ηW⟩

variable (hpd : ∀ y : Vec n, y ≠ 0 → 0 < bil (cartan B) y y)

include hpd in
lemma exists_exit {B0 : Mat n} (V : Rep k B0) (hV : IsIndec V) :
    ∃ s, ¬ Nonneg (xsAt sq 0 V.dimv s) := by
  have hS : IsCartanLike (cartan B) := isCartanLike_cartan (sq.Q0 ▸ sq.skew 0)
  have := exists_not_nonneg hS hpd sq.ks sq.period sq.cover sq.inj V.dimv (dimv_nonneg V) hV.1
  simpa [xsAt] using this

/-- The recast between `B` and `sq.Q 0`. -/
lemma toNat_Q0 : ∀ i j, (B i j).toNat = (sq.Q 0 i j).toNat := fun i j => by rw [sq.Q0]

lemma toNat_Q0' : ∀ i j, (sq.Q 0 i j).toNat = (B i j).toNat := fun i j => by rw [sq.Q0]

/-- Isomorphisms of recast representations come from isomorphisms. -/
def RepIso.unrecast {B B' : Mat n} (h : ∀ i j, (B i j).toNat = (B' i j).toNat) {V W : Rep k B}
    (φ : RepIso (V.recast h) (W.recast h)) : RepIso V W where
  e := φ.e
  comm i j a x := by
    have := φ.comm i j (Fin.cast (h i j) a) x
    simpa [Rep.recast] using this

include sq hpd in
/-- **Gabriel–BGP: indecomposables have root dimension vectors and are determined by them.** -/
theorem root_and_unique_B {V : Rep k B} (hV : IsIndec V) :
    bil (cartan B) V.dimv V.dimv = 2 ∧
      ∀ W : Rep k B, IsIndec W → W.dimv = V.dimv → Nonempty (RepIso V W) := by
  have hS : IsCartanLike (cartan B) := isCartanLike_cartan (sq.Q0 ▸ sq.skew 0)
  obtain ⟨s, hs⟩ := exists_exit sq hpd V hV
  have hV0 : IsIndec (V.recast (toNat_Q0 sq)) := hV.recast _
  obtain ⟨hroot, huniq⟩ := root_and_unique sq hS s 0 (V.recast (toNat_Q0 sq)) hV0 ⟨s, le_rfl, hs⟩
  refine ⟨hroot, fun W hW hWd => ?_⟩
  obtain ⟨φ⟩ := huniq (W.recast (toNat_Q0 sq)) (hW.recast _) hWd
  exact ⟨RepIso.unrecast (toNat_Q0 sq) φ⟩

/-! ### Existence -/

include sq hpd in
/-- **Every positive root is the dimension vector of an indecomposable.** -/
theorem exists_indec_of_root (α : Vec n) (hα : Nonneg α) (h2 : bil (cartan B) α α = 2) :
    ∃ V : Rep k B, IsIndec V ∧ V.dimv = α := by
  have hS : IsCartanLike (cartan B) := isCartanLike_cartan (sq.Q0 ▸ sq.skew 0)
  have hoff : ∀ i j, i ≠ j → cartan B i j ≤ 0 := fun i j h => by
    simp [cartan, h]
  have hα0 : α ≠ 0 := by rintro rfl; simp [bil] at h2
  have hex := exists_not_nonneg hS hpd sq.ks sq.period sq.cover sq.inj α hα hα0
  classical
  let s0 := Nat.find hex
  have hs0 : ¬ Nonneg (xs (cartan B) sq.ks α s0) := Nat.find_spec hex
  have hmin : ∀ u < s0, Nonneg (xs (cartan B) sq.ks α u) := fun u hu => by
    have := Nat.find_min hex hu
    push Not at this
    exact this
  have hs0pos : 0 < s0 := by
    rcases Nat.eq_zero_or_pos s0 with h | h
    · exact absurd (by rw [h]; exact hα) hs0
    · exact h
  obtain ⟨s, hs⟩ : ∃ s, s0 = s + 1 := ⟨s0 - 1, by omega⟩
  have hbil : ∀ u, bil (cartan B) (xs (cartan B) sq.ks α u) (xs (cartan B) sq.ks α u) = 2 := fun u => by
    rw [bil_xs _ hS, h2]
  have hexit : xs (cartan B) sq.ks α s = simple (sq.ks s) :=
    eq_simple_of_exit hS hpd hoff _ (hmin s (by omega)) (hbil s) _ (by rw [← xs_succ, ← hs]; exact hs0)
  -- build back with `F^-`
  have build : ∀ d u, u + d = s → ∃ W : Rep k (sq.Q u), IsIndec W ∧ W.dimv = xs (cartan B) sq.ks α u := by
    intro d
    induction d with
    | zero =>
      intro u hu
      simp only [add_zero] at hu
      subst hu
      exact ⟨simpleRep (sq.ks u), simpleRep_isIndec _, by rw [dimv_simpleRep, hexit]⟩
    | succ d ih =>
      intro u hu
      obtain ⟨W', hW', hdW'⟩ := ih (u + 1) (by omega)
      have hne : W'.dimv ≠ simple (sq.ks u) := by
        intro h
        have h1 : xs (cartan B) sq.ks α u = Kac.r (cartan B) (sq.ks u) *ᵥ xs (cartan B) sq.ks α (u + 1) := by
          rw [xs_succ, Kac.r, reflSimple_reflSimple hS]
        rw [← hdW', h, Kac.r_mulVec] at h1
        have h3 : (cartan B *ᵥ simple (sq.ks u)) (sq.ks u) = 2 := by
          rw [← bil_simple_left]; exact bil_simple_simple hS _
        rw [h3] at h1
        have h2' := hmin u (by omega) (sq.ks u)
        rw [h1] at h2'
        norm_num [simple] at h2'
      obtain ⟨hW, hdW, -⟩ := stepMinus (sq.step u) hW' hne
      refine ⟨Sm (sq.step u) W', hW, ?_⟩
      rw [hdW, sq.reflVec_eq, hdW', xs_succ, Kac.r, reflSimple_reflSimple hS]
  obtain ⟨W, hW, hdW⟩ := build s 0 (by omega)
  refine ⟨W.recast (toNat_Q0' sq), hW.recast _, ?_⟩
  rw [Rep.recast_dimv, hdW]
  rfl

/-! ### Finite type -/

include sq hpd in
/-- **Finite representation type** for positive definite `cartan B`. -/
theorem finiteType_of_posDef : FiniteType k B := by
  classical
  have hS : IsCartanLike (cartan B) := isCartanLike_cartan (sq.Q0 ▸ sq.skew 0)
  set Rt : Set (Vec n) := {x | Nonneg x ∧ bil (cartan B) x x = 2} with hRt
  have hfin : Rt.Finite := by
    refine (CKFin.finite_of_posDefOn Finset.univ (cartan B) (fun i j => (hS.symm i j).symm)
      (fun z _ hz => hpd z hz) 2).subset ?_
    rintro x ⟨-, hx⟩
    exact ⟨fun i hi => absurd (Finset.mem_univ i) hi, le_of_eq hx⟩
  let F := hfin.toFinset
  let e := F.equivFin
  have hrep : ∀ x : F, ∃ V : Rep k B, IsIndec V ∧ V.dimv = x.1 := fun x => by
    have hx : x.1 ∈ Rt := hfin.mem_toFinset.1 x.2
    exact exists_indec_of_root sq hpd x.1 hx.1 hx.2
  choose L hL using hrep
  refine ⟨F.card, fun i => L (e.symm i), fun V hV => ?_⟩
  obtain ⟨hroot, huniq⟩ := root_and_unique_B sq hpd hV
  have hmem : V.dimv ∈ F := hfin.mem_toFinset.2 ⟨dimv_nonneg V, hroot⟩
  refine ⟨e ⟨V.dimv, hmem⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact huniq _ (hL _).1 (hL _).2

end Process

end QuiverMutation.Gabriel
