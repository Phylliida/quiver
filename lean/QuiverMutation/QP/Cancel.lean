import QuiverMutation.QP.Unique
import QuiverMutation.QP.SplitThm

/-!
# Cancellation of trivial summands (DWZ I, Prop. 4.9)

`GRightEquiv.cancel_trivial` (**DWZ Prop. 4.9**, graded = AO §6.3): if `(C, T)` is a trivial graded QP and
`(C ⊕ A, T + S)` is graded right-equivalent to `(C ⊕ A, T + S')` with `S'` reduced, then `(A, S)` is graded
right-equivalent to `(A, S')`.

Proof (a streamlined version of DWZ's): let `φ` be the right-equivalence, `p` the projection killing the arrows of
`C`, `ι`, `κ` the inclusions. Then `κ(c) ∈ J(T + S)` (triviality), `φ J(T + S) = J(T + S')` (Prop. 3.7, Prop. 3.3),
`p J(T + S') ⊆ J(S') ⊆ 𝔪²`; hence the linear part of `φ` is block triangular and `ψ = p φ ι` is an automorphism;
`S' ~ ψ(S) + p φ κ (T)` with `p φ κ (T) ∈ span J(S')²`; conclude by Prop. 4.10(2) based at `S'`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The graded QP with the same graded quiver as `P` and potential `S'`. -/
def GQP.repot {r : G} (P : GQP V k G r) (S' : CPA P.Q k) (h1 : S'.IsPot) (h2 : IsHomog P.d r S') :
    GQP V k G r :=
  ⟨P.Q, P.d, S', P.noLoops, h1, h2⟩

namespace CPA

variable {Q Q' : Quiv V}

/-- Cyclically equivalent potentials have the same Jacobian ideal (DWZ Prop. 3.3). -/
lemma jac_congr {S S' : CPA Q k} (h : CycEquiv S S') : jac S = jac S' := by
  unfold jac
  rw [show (fun a => cder a S) = (fun a => cder a S') from funext fun a => cder_eq_of_cycEquiv h a]

/-- A substitution sending every arrow to `0` kills `𝔪`. -/
lemma hom_eq_zero_of_x {x : SubstData Q Q' k} (hx : ∀ a, x.x a = 0) {f : CPA Q k}
    (hf : f ∈ (M 1 : Submodule k (CPA Q k))) : x.hom f = 0 := by
  rw [eq_sum_single_mul_stripL hf, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [mem_pathsEq] at hp
  obtain ⟨a, rfl⟩ := Path.eq_ofArr_of_len_one hp
  rw [map_mul, hom_single, pathImg_ofArr, hx, zero_mul]

/-- A continuous algebra map sends closed ideals back to closed ideals. -/
lemma isClosedSet_comap (x : SubstData Q Q' k) {I : TwoSidedIdeal (CPA Q' k)}
    (hI : IsClosedSet (I : Set (CPA Q' k))) :
    IsClosedSet ((TwoSidedIdeal.comap x.hom I : TwoSidedIdeal (CPA Q k)) : Set (CPA Q k)) := by
  intro f hf
  show f ∈ TwoSidedIdeal.comap x.hom I
  rw [TwoSidedIdeal.mem_comap]
  refine hI fun n => ?_
  obtain ⟨u, hu, hfu⟩ := hf n
  have hu' : u ∈ TwoSidedIdeal.comap x.hom I := hu
  rw [TwoSidedIdeal.mem_comap] at hu'
  exact ⟨x.hom u, hu', by rw [← map_sub]; exact x.hom_mem hfu⟩

/-- A substitution maps `J(S)` into a closed ideal containing the images of the cyclic derivatives. -/
lemma hom_mem_of_jac (x : SubstData Q Q' k) {S : CPA Q k} {I : TwoSidedIdeal (CPA Q' k)}
    (hI : IsClosedSet (I : Set (CPA Q' k))) (h : ∀ a, x.hom (cder a S) ∈ I) {v : CPA Q k} (hv : v ∈ jac S) :
    x.hom v ∈ I := by
  have := jac_le_of (I := TwoSidedIdeal.comap x.hom I) (isClosedSet_comap x hI)
    (fun a => by rw [TwoSidedIdeal.mem_comap]; exact h a) hv
  rwa [TwoSidedIdeal.mem_comap] at this

end CPA

section Proj

variable (Qc Q : Quiv V)

/-- The projection `R⟨⟨C ⊕ A⟩⟩ → R⟨⟨A⟩⟩` killing the arrows of `C`. -/
noncomputable def projData : SubstData (Qc.sum Q) Q k where
  x := Sum.elim (fun _ => 0) arr
  mem a := by
    cases a with
    | inl c => exact Submodule.zero_mem _
    | inr a => exact arr_mem_M_one a
  left a := by
    cases a with
    | inl c => simp
    | inr a => exact ev_mul_arr a
  right a := by
    cases a with
    | inl c => simp
    | inr a => exact arr_mul_ev a

variable {Qc Q}

lemma projData_inr (f : CPA Q k) : (projData Qc Q).hom ((inrData Qc Q).hom f) = f := by
  have : SubstData.comp (projData Qc Q) (inrData Qc Q) = SubstData.id Q k := by
    ext a : 2
    show (projData Qc Q).hom (arr (Sum.inr a)) = arr a
    rw [hom_arr]; rfl
  rw [← AlgHom.comp_apply, ← comp_hom, this, id_hom]; rfl

lemma projData_inl {f : CPA Qc k} (hf : f ∈ (M 1 : Submodule k (CPA Qc k))) :
    (projData Qc Q).hom ((inlData Qc Q).hom f) = 0 := by
  rw [← AlgHom.comp_apply, ← comp_hom]
  exact hom_eq_zero_of_x (fun c => by
    show (projData Qc Q).hom (arr (Sum.inl c)) = 0
    rw [hom_arr]; rfl) hf

lemma isGraded_projData (dc : Qc.Arr → G) (d : Q.Arr → G) :
    (projData Qc Q (k := k)).IsGraded (Sum.elim dc d) d := by
  intro a
  cases a with
  | inl c => exact isHomog_zero _
  | inr a => exact isHomog_arr a

lemma linPart_projData (a : (Qc.sum Q).Arr) (b : Q.Arr) :
    (projData Qc Q (k := k)).linPart a b = Sum.elim (fun _ => 0) (fun a' => if a' = b then 1 else 0) a := by
  cases a with
  | inl c => simp [linPart, projData]
  | inr a => simp only [linPart, projData, Sum.elim_inr, coeff_arr_ofArr]

lemma linPart_inrData (a : Q.Arr) (b : (Qc.sum Q).Arr) :
    (inrData Qc Q (k := k)).linPart a b = if Sum.inr a = b then 1 else 0 := by
  simp only [linPart, inrData]; exact coeff_arr_ofArr (Q := Qc.sum Q) _ _

lemma sum_arr_sum {β : Type*} [AddCommMonoid β] (f : (Qc.sum Q).Arr → β) :
    ∑ a, f a = ∑ c, f (Sum.inl c) + ∑ a, f (Sum.inr a) :=
  Fintype.sum_sum_type f

lemma cder_sum_inl (c : Qc.Arr) (A : CPA Qc k) (B : CPA Q k) :
    cder (Sum.inl c : (Qc.sum Q).Arr) ((inlData Qc Q).hom A + (inrData Qc Q).hom B) =
      (inlData Qc Q).hom (cder c A) := by
  rw [cder_add, inlData_eq, inrData_eq, cder_emb (Q' := Qc.sum Q) Sum.inl (fun _ => rfl) (fun _ => rfl)
    Sum.inl_injective, cder_emb_of_not_range (Q' := Qc.sum Q) Sum.inr (fun _ => rfl) (fun _ => rfl)
    (by rintro ⟨a, ha⟩; cases ha), add_zero]

lemma cder_sum_inr (a : Q.Arr) (A : CPA Qc k) (B : CPA Q k) :
    cder (Sum.inr a : (Qc.sum Q).Arr) ((inlData Qc Q).hom A + (inrData Qc Q).hom B) =
      (inrData Qc Q).hom (cder a B) := by
  rw [cder_add, inlData_eq, inrData_eq, cder_emb (Q' := Qc.sum Q) Sum.inr (fun _ => rfl) (fun _ => rfl)
    Sum.inr_injective, cder_emb_of_not_range (Q' := Qc.sum Q) Sum.inl (fun _ => rfl) (fun _ => rfl)
    (by rintro ⟨c, hc⟩; cases hc), zero_add]

end Proj

section Cancel

variable {r : G}

/-- **DWZ Prop. 4.9** (cancellation of a trivial summand; graded version = AO §6.3, used in AO Thm 6.6). Let
`(C, T)` be a trivial graded QP, `(A, S)` a graded QP and `S'` a reduced potential on the same graded quiver `A`.
If `(C ⊕ A, T + S)` is graded right-equivalent to `(C ⊕ A, T + S')`, then `(A, S)` is graded right-equivalent to
`(A, S')`. (DWZ assume both `S` and `S'` reduced; reducedness of `S` is not needed.) -/
theorem GRightEquiv.cancel_trivial {T P : GQP V k G r} (hT : T.IsTrivial) {S' : CPA P.Q k} (hS'p : S'.IsPot)
    (hS'g : IsHomog P.d r S') (hS'r : lenComp 2 S' = 0)
    (h : GRightEquiv (T.sum P) (T.sum (P.repot S' hS'p hS'g))) : GRightEquiv P (P.repot S' hS'p hS'g) := by
  obtain ⟨φ, hφ, hg, hc⟩ := h
  let φA : CPA (T.Q.sum P.Q) k →ₐ[k] CPA (T.Q.sum P.Q) k :=
    (φ : CPA (T.sum P).Q k →ₐ[k] CPA (T.sum (P.repot S' hS'p hS'g)).Q k)
  have hφ' : ∀ i, φA (ev i) = ev i := hφ
  let x := dataOf φA hφ'
  have hx : ∀ f, x.hom f = φ f := fun f => (congrArg (fun F => F f) (eq_hom _ hφ')).symm
  have hxa : ∀ a, x.x a = φ (arr a) := fun a => rfl
  have hS'3 : S' ∈ (M 3 : Submodule k (CPA P.Q k)) := by
    intro q hq
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h2 | h2
    · exact hS'p.mem_M_two P.noLoops q h2
    · have := congrArg (fun F => CPA.coeff F q) hS'r
      simpa [h2] using this
  have hT2 : T.S ∈ (M 2 : Submodule k (CPA T.Q k)) := T.isPot.mem_M_two T.noLoops
  -- (c) the arrows of `C` lie in `J(T + S)`
  have hκJ : ∀ c, (inlData T.Q P.Q).hom (arr c) ∈ jac (T.sum P).S := by
    intro c
    have hmem : arr c ∈ Submodule.span k (Set.range fun c' => cder c' T.S) := by
      rw [hT.2]; exact Submodule.subset_span ⟨c, rfl⟩
    obtain ⟨coef, hcoef⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hmem
    rw [← hcoef, map_sum]
    refine Finset.sum_induction _ (· ∈ jac (T.sum P).S) (fun _ _ => (jac _).add_mem) (jac _).zero_mem
      fun c' _ => ?_
    rw [map_smul, ← cder_sum_inl c' T.S P.S]
    exact TwoSidedIdeal.smul_mem_aux _ _ (cder_mem_jac _ _)
  have hJmap : ∀ v ∈ jac (T.sum P).S,
      φ v ∈ jac ((inlData T.Q P.Q).hom T.S + (inrData T.Q P.Q).hom S') := by
    intro v hv
    have := (mem_jac_iff_map φ hφ _ v).mp hv
    rwa [jac_congr hc] at this
  have hpJ : ∀ v ∈ jac ((inlData T.Q P.Q).hom T.S + (inrData T.Q P.Q).hom S'),
      (projData T.Q P.Q).hom v ∈ jac S' := by
    intro v hv
    refine hom_mem_of_jac _ (isClosedSet_jac S') (fun a => ?_) hv
    cases a with
    | inl c =>
      rw [cder_sum_inl, projData_inl (cder_mem_M_of (n := 1) hT2 c)]; exact (jac S').zero_mem
    | inr a => rw [cder_sum_inr, projData_inr]; exact cder_mem_jac S' a
  have hX : ∀ c, (projData T.Q P.Q).hom (x.x (Sum.inl c)) ∈ jac S' := by
    intro c
    have := hpJ _ (hJmap _ (hκJ c))
    rw [hom_arr] at this
    exact this
  -- the linear part of `φ` is block triangular
  have hL12 : ∀ c a, x.linPart (Sum.inl c) (Sum.inr a) = 0 := by
    intro c a
    have h1 : (SubstData.comp (projData T.Q P.Q) x).linPart (Sum.inl c) a = 0 := by
      show ((projData T.Q P.Q).hom (x.x (Sum.inl c))).coeff (Path.ofArr a) = 0
      exact jac_le_M (n := 2) hS'3 (hX c) _ (by simp [Path.len_ofArr])
    rw [linPart_comp, Matrix.mul_apply, sum_arr_sum] at h1
    simpa [linPart_projData] using h1
  let ψ := SubstData.comp (projData T.Q P.Q) (SubstData.comp x (inrData T.Q P.Q))
  let L' : Matrix (T.Q.Arr ⊕ P.Q.Arr) (T.Q.Arr ⊕ P.Q.Arr) k := x.linPart
  have hψlin : ψ.linPart = Matrix.toBlocks₂₂ L' := by
    ext a b
    simp only [ψ, linPart_comp, Matrix.mul_apply]
    have h1 : ∀ m, ∑ l, (inrData T.Q P.Q).linPart a l * x.linPart l m = x.linPart (Sum.inr a) m := by
      intro m
      calc ∑ l, (inrData T.Q P.Q).linPart a l * x.linPart l m
          = (inrData T.Q P.Q).linPart a (Sum.inr a) * x.linPart (Sum.inr a) m :=
            Finset.sum_eq_single _ (fun l _ hl => by
              rw [linPart_inrData]; split_ifs with h
              · exact absurd h.symm hl
              · exact zero_mul _)
              (fun h => absurd (Finset.mem_univ _) h)
        _ = _ := by rw [linPart_inrData]; split_ifs with h
                    · exact one_mul _
                    · exact absurd rfl h
    simp only [h1]
    rw [sum_arr_sum]
    simp [linPart_projData, Matrix.toBlocks₂₂, L']
  have hxb : Function.Bijective x.hom := by
    have : (x.hom : CPA (T.Q.sum P.Q) k → CPA (T.Q.sum P.Q) k) = φ := funext hx
    rw [this]; exact φ.bijective
  obtain ⟨N, hN, -⟩ := (bijective_iff x).mp hxb
  let N' : Matrix (T.Q.Arr ⊕ P.Q.Arr) (T.Q.Arr ⊕ P.Q.Arr) k := N
  have hN' : L' * N' = 1 := hN
  have hdetL : IsUnit L'.det := Matrix.isUnit_det_of_right_inverse hN'
  have hblk : L' = Matrix.fromBlocks (Matrix.toBlocks₁₁ L') 0 (Matrix.toBlocks₂₁ L') (Matrix.toBlocks₂₂ L') := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks L']
    congr 1
    ext c a; exact hL12 c a
  have hu : IsUnit (Matrix.toBlocks₂₂ L').det := by
    rw [hblk, Matrix.det_fromBlocks_zero₁₂] at hdetL
    exact isUnit_of_mul_isUnit_right hdetL
  have hψb : Function.Bijective ψ.hom :=
    (bijective_iff ψ).mpr ⟨(Matrix.toBlocks₂₂ L')⁻¹, by rw [hψlin]; exact Matrix.mul_nonsing_inv _ hu,
      by rw [hψlin]; exact Matrix.nonsing_inv_mul _ hu⟩
  -- gradings
  have hxg : x.IsGraded (Sum.elim T.d P.d) (Sum.elim T.d P.d) := isGraded_dataOf _ hφ' hg
  have hψg : ψ.IsGraded P.d P.d :=
    (isGraded_projData T.d P.d).comp (hxg.comp (isGraded_inrData T.d P.d))
  let X := SubstData.comp (projData T.Q P.Q) (SubstData.comp x (inlData T.Q P.Q))
  have hXg : X.IsGraded T.d P.d :=
    (isGraded_projData T.d P.d).comp (hxg.comp (isGraded_inlData T.d P.d))
  have hXJ : ∀ c, X.x c ∈ jac S' := by
    intro c
    show (projData T.Q P.Q).hom (x.hom (arr (Sum.inl c))) ∈ jac S'
    rw [hom_arr]; exact hX c
  -- `y = p φ κ (T)` lies in `span J(S')²`
  have hyJ : X.hom T.S ∈ Submodule.span k (sqSet (jac S')) := by
    rw [eq_sum_single_mul_stripL hT2, map_sum]
    refine Submodule.sum_mem _ fun q hq => Submodule.subset_span ?_
    rw [mem_pathsEq] at hq
    obtain ⟨c1, c2, hw⟩ := List.length_eq_two.mp hq
    rw [map_mul, hom_single]
    unfold pathImg
    rw [hw]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact ⟨ev q.hd * X.x c1, (jac S').mul_mem_left _ _ (hXJ c1), X.x c2 * X.hom (stripL q T.S),
      (jac S').mul_mem_right _ _ (hXJ c2), by simp only [mul_assoc]⟩
  -- `S' ~ ψ(S) + y`
  have hcyc1 : CycEquiv (X.hom T.S + ψ.hom P.S) S' := by
    have h1 : CycEquiv ((projData T.Q P.Q).hom (φA ((inlData T.Q P.Q).hom T.S + (inrData T.Q P.Q).hom P.S)))
        ((projData T.Q P.Q).hom ((inlData T.Q P.Q).hom T.S + (inrData T.Q P.Q).hom S')) :=
      hc.map (projData T.Q P.Q)
    have hx' : ∀ f, x.hom f = φA f := hx
    rw [map_add, map_add (projData T.Q P.Q).hom, map_add, projData_inl (M_anti (by norm_num) hT2), zero_add,
      projData_inr] at h1
    convert h1 using 2
    · simp only [X, comp_hom, AlgHom.comp_apply, hx']
    · simp only [ψ, comp_hom, AlgHom.comp_apply, hx']
  have h' : CycEquiv (ψ.hom P.S) (S' + -X.hom T.S) := by
    unfold CycEquiv at hcyc1 ⊢
    convert hcyc1 using 1; abel
  obtain ⟨Φ, hΦb, hΦg, hΦc, -⟩ := rightEquiv_of_sq (d := P.d) (r := r) hS'p hS'g hS'3 (T.isPot.map X).neg
    (hXg.hom _ _ T.homog).neg (subset_cl _ (Submodule.neg_mem _ hyJ)) h'
  let Pψ := P.repot (ψ.hom P.S) (P.isPot.map ψ) (hψg.hom _ _ P.homog)
  have e1 : GRightEquiv P Pψ := GRightEquiv.of_bijective (P' := Pψ) ψ hψb hψg (CycEquiv.refl _)
  have e2 : GRightEquiv (P.repot S' hS'p hS'g) Pψ :=
    GRightEquiv.of_bijective (P := P.repot S' hS'p hS'g) (P' := Pψ) Φ hΦb hΦg hΦc
  exact e1.trans e2.symm

end Cancel

end QuiverMutation.QP
