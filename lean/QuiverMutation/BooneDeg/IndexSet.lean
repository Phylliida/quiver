import QuiverMutation.BooneDeg.Main
import QuiverMutation.CEFam.IndexSet
import QuiverMutation.IceComp.Upper
import QuiverMutation.Ren.UniversalGroup.Computability.WordProblem

/-!
# BOONEDEG, Corollary S3: decidability of the word problem is Σ⁰₃-complete

`docs/formalization-survey/boonedeg/BLUEPRINT.md` §0, Corollary S3.

* Turing equivalence preserves decidability (`computablePred_congr`, via `RecursiveIn.partrec_of_oracle`);
* `REC = {e | W e recursive}` is Σ⁰₃-complete (`rec_sigma3Complete`; hardness from `CEFam.Aset`, which is
  uniformly c.e., and `Code.curry`);
* **`wp_sigma3Complete`**: `{e | WP(R₀ ++ [q e]) decidable}` is Σ⁰₃-complete (Boone's uniform degree theorem);
* **`ice_sigma3Complete`**: the same for the ICE-reachability problems of the skew-symmetric matrices
  `BP (R₀ ++ [q e])` (`IceComp.theoremA`);
* **`decWP_sigma3Complete`**: `DecWP = {P = (k, R) coded finite presentation | P valid ∧ WP(P) decidable}`
  is Σ⁰₃-complete (upper bound: certificates for the word problem, uniformly in `P`, from
  `Ren.UniversalGroup.RecursiveWordProblem.normalClosure_certificate`, and a free-factor lemma).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach Encodable Nat.Partrec CEFam

/-! ### Turing reductions preserve decidability -/

section Transfer

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem computablePred_iff_chi (p : α → Prop) : ComputablePred p ↔ Computable (CEFam.chi p) := by
  classical
  constructor
  · rintro ⟨_, hp⟩
    refine (Computable.option_casesOn Computable.decode (Computable.const 0)
      (Computable.cond (hp.comp Computable.snd) (Computable.const 1) (Computable.const 0)).to₂).of_eq
        fun n => ?_
    simp only [CEFam.chi]
    rcases decode (α := α) n with _ | a
    · rfl
    · by_cases h : p a <;> simp [h]
  · intro h
    refine Computable.computablePred
      ((((Primrec.eq.comp Primrec.id (Primrec.const 1)).decide.to_comp).comp
        (h.comp Computable.encode)).of_eq fun a => ?_)
    rw [CEFam.chi_encode]
    by_cases hp : p a <;> simp [hp]

theorem computablePred_of_turing {p : α → Prop} {r : β → Prop}
    (h : TuringReducible (CEFam.chiP p) (CEFam.chiP r)) (hr : ComputablePred r) : ComputablePred p := by
  rw [computablePred_iff_chi] at hr ⊢
  exact RecursiveIn.partrec_of_oracle (fun g hg => by rw [Set.mem_singleton_iff.1 hg]; exact hr) h

/-- **Turing equivalent predicates are decidable together.** -/
theorem computablePred_congr {p : α → Prop} {r : β → Prop}
    (h : TuringEquivalent (CEFam.chiP p) (CEFam.chiP r)) : ComputablePred p ↔ ComputablePred r :=
  ⟨computablePred_of_turing h.2, computablePred_of_turing h.1⟩

theorem cpAnd {p q : α → Prop} (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun a => p a ∧ q a := by
  classical
  exact Computable.computablePred ((Primrec.and.to_comp.comp hp.decide hq.decide).of_eq fun a => by simp)

theorem sigma3Complete_of_iff {p p' : α → Prop} (h : Sigma3Complete p) (H : ∀ x, p x ↔ p' x) :
    Sigma3Complete p' := by
  have : p = p' := funext fun x => propext (H x)
  exact this ▸ h

end Transfer

/-! ### Σ⁰₃ upper bound for decidability of a uniformly Σ⁰₁ family -/

theorem sigma3_computablePred {α β : Type} [Primcodable α] [Primcodable β] {Q : α → β → Prop}
    (hQ : Sig1P fun z : α × β => Q z.1 z.2) : Sigma3 fun x => ComputablePred (Q x) := by
  have hQ' : Sig1P fun z : (α × Code) × β => Q z.1.1 z.2 :=
    hQ.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hE : ∀ v, Sig1P fun z : (α × Code) × β => v ∈ z.1.2.eval (encode z.2) := fun v =>
    (sig1_eval v).comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.encode.comp Primrec.snd))
  have hin : Pi2P fun z : (α × Code) × β =>
      (Q z.1.1 z.2 ∧ 1 ∈ z.1.2.eval (encode z.2)) ∨ (¬ Q z.1.1 z.2 ∧ 0 ∈ z.1.2.eval (encode z.2)) :=
    ((hQ'.and (hE 1)).pi2).or ((hQ'.not.pi2).and (hE 0).pi2)
  exact (Sigma3.of_exists (Pi2P.forall hin)).of_iff fun x => (computablePred_iff_code (Q x)).symm

/-! ### `REC` is Σ⁰₃-complete -/

theorem sig1_W : Sig1P fun z : ℕ × ℕ => W z.1 z.2 :=
  (sig1_dom.comp (Primrec.pair ((Primrec.ofNat Code).comp Primrec.fst) Primrec.snd)).of_iff fun _ => Iff.rfl

theorem sigma3_rec : Sigma3 fun e => ComputablePred (W e) := sigma3_computablePred sig1_W

theorem rec_hard (R : ℕ × ℕ × ℕ × ℕ → Prop) (hR : PrimrecPred R) :
    ∃ h : ℕ → ℕ, Computable h ∧ ∀ e, (ComputablePred (W (h e)) ↔ ∃ a, ∀ b, ∃ c, R (e, a, b, c)) := by
  classical
  have hA := Aset_re hR
  have hF : Partrec fun n : ℕ =>
      (Part.assert (Aset R n.unpair.1 n.unpair.2) fun _ => Part.some ()).map fun _ => (0 : ℕ) :=
    Partrec.map (Partrec.comp hA Computable.unpair) (Computable.const 0).to₂
  obtain ⟨c0, hc0⟩ := Code.exists_code.1 (Partrec.nat_iff.1 hF)
  refine ⟨fun e => encode (Code.curry c0 e),
    (Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c0) Primrec.id)).to_comp, fun e => ?_⟩
  have hW : W (encode (Code.curry c0 e)) = Aset R e := by
    funext n
    apply propext
    rw [W, Denumerable.ofNat_encode, Code.eval_curry, hc0]
    simp only [Part.map_Dom]
    exact ⟨fun h => by simpa using h.1, fun h => ⟨by simpa using h, trivial⟩⟩
  rw [hW, Aset_computable_iff]

/-- **`REC = {e | W e recursive}` is Σ⁰₃-complete.** -/
theorem rec_sigma3Complete : Sigma3Complete fun e => ComputablePred (W e) := by
  refine ⟨sigma3_rec, fun q hq => ?_⟩
  obtain ⟨R, hR, hqR⟩ := hq
  obtain ⟨h, hh, H⟩ := rec_hard R hR
  exact ⟨h, hh, fun e => (hqR e).trans (H e).symm⟩

/-! ### The uniform family and its ICE version -/

theorem computablePred_wp_iff (e : ℕ) :
    ComputablePred (IsTrivial (R0 ++ [qW e])) ↔ ComputablePred (W e) :=
  computablePred_congr ⟨wp_le_W e, W_le_wp e⟩

/-- **Σ⁰₃-completeness of decidability in Boone's uniform family**: `{e | WP(⟨k | R₀ ++ [q e]⟩)
decidable}` is Σ⁰₃-complete. -/
theorem wp_sigma3Complete : Sigma3Complete fun e => ComputablePred (IsTrivial (R0 ++ [qW e])) :=
  sigma3Complete_of_iff rec_sigma3Complete fun e => (computablePred_wp_iff e).symm

/-- **ICE version**: the matrices `BP (R₀ ++ [q e])` are skew-symmetric and `{e | ICE-reachability for
BP (R₀ ++ [q e]) decidable}` is Σ⁰₃-complete. -/
theorem ice_sigma3Complete :
    (∀ e, QuiverMutation.IsSkew (IceComp.BP (R0 ++ [qW e]))) ∧
      Sigma3Complete fun e => ComputablePred
        (Tang.IceSlice.IceReach (Fin.last (8 * IceComp.mP (R0 ++ [qW e]))) (IceComp.BP (R0 ++ [qW e]))) :=
  ⟨fun e => ((IceComp.theoremA _).2.2 (R0 ++ [qW e])).1,
    sigma3Complete_of_iff wp_sigma3Complete fun e =>
      (computablePred_congr ((IceComp.theoremA _).2.2 (R0 ++ [qW e])).2).symm⟩

/-! ### Coded finite presentations -/

/-- Coded finite presentations `(k, relators)`, letters `(index, sign)`. -/
abbrev PCode := ℕ × List (List (ℕ × Bool))

/-- All letters of the relators are below `k`. -/
def ValidP (P : PCode) : Prop := ∀ r ∈ P.2, ∀ x ∈ r, x.1 < P.1

/-- Forget the bound of the letters. -/
def forgetW {k : ℕ} (w : Word k) : List (ℕ × Bool) := w.map fun x => (x.1.val, x.2)

/-- Keep the letters below `k`. -/
def boundW (k : ℕ) (w : List (ℕ × Bool)) : Word k :=
  w.flatMap fun x => (((List.finRange k)[x.1]?).map fun i => (i, x.2)).toList

/-- The relators of a coded presentation. -/
def relsOf (P : PCode) : List (Word P.1) := P.2.map (boundW P.1)

/-- **The index set**: valid coded finite presentations with decidable word problem. -/
def DecWP (P : PCode) : Prop := ValidP P ∧ ComputablePred (IsTrivial (relsOf P))

/-- The code of a presentation. -/
def codeP {k : ℕ} (R : List (Word k)) : PCode := (k, R.map forgetW)

theorem finRange_getElem? {k n : ℕ} (h : n < k) : (List.finRange k)[n]? = some ⟨n, h⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using h)]
  simp

theorem boundW_forgetW {k : ℕ} (w : Word k) : boundW k (forgetW w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [forgetW, boundW, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih, finRange_getElem? x.1.isLt]
    rfl

theorem forgetW_boundW {k : ℕ} (w : List (ℕ × Bool)) (h : ∀ x ∈ w, x.1 < k) : forgetW (boundW k w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [boundW, List.flatMap_cons, finRange_getElem? h.1] at ih ⊢
    simp only [Option.map_some, Option.toList_some, List.singleton_append, forgetW, List.map_cons] at ih ⊢
    rw [ih h.2]

theorem forgetW_lt {k : ℕ} (w : Word k) : ∀ x ∈ forgetW w, x.1 < k := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact y.1.isLt

theorem validP_codeP {k : ℕ} (R : List (Word k)) : ValidP (codeP R) := by
  intro r hr
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hr
  exact forgetW_lt w

theorem relsOf_codeP {k : ℕ} (R : List (Word k)) : relsOf (codeP R) = R := by
  simp only [relsOf, codeP, List.map_map]
  conv_rhs => rw [← List.map_id R]
  exact List.map_congr_left fun w _ => boundW_forgetW w

theorem decWP_codeP {k : ℕ} (R : List (Word k)) : DecWP (codeP R) ↔ ComputablePred (IsTrivial R) := by
  show ValidP (codeP R) ∧ ComputablePred (IsTrivial (relsOf (codeP R))) ↔ _
  rw [relsOf_codeP]
  exact ⟨fun h => h.2, fun h => ⟨validP_codeP R, h⟩⟩

/-! ### Free factors -/

/-- The retraction `F(ℕ) → F(Fin k)` killing the generators `≥ k`. -/
def retr (k : ℕ) : FreeGroup ℕ →* FreeGroup (Fin k) :=
  FreeGroup.lift fun n => if h : n < k then FreeGroup.of ⟨n, h⟩ else 1

theorem retr_map {k : ℕ} (g : FreeGroup (Fin k)) : retr k (FreeGroup.map Fin.val g) = g := by
  have : (retr k).comp (FreeGroup.map Fin.val) = MonoidHom.id _ := by
    ext i
    simp [retr, i.isLt]
  exact DFunLike.congr_fun this g

theorem mk_forgetW {k : ℕ} (w : Word k) :
    FreeGroup.mk (forgetW w) = FreeGroup.map Fin.val (FreeGroup.mk w) := by
  rw [FreeGroup.map.mk]
  rfl

/-- The relator set over `ℕ`. -/
def relN (L : List (List (ℕ × Bool))) : Set (FreeGroup ℕ) := {g | ∃ r ∈ L, FreeGroup.mk r = g}

/-- **Free-factor lemma**: for a valid coded presentation, triviality over `Fin k` is triviality of the
forgotten word over `ℕ`. -/
theorem isTrivial_relsOf_iff {P : PCode} (hP : ValidP P) (w : Word P.1) :
    IsTrivial (relsOf P) w ↔ FreeGroup.mk (forgetW w) ∈ Subgroup.normalClosure (relN P.2) := by
  have hr : ∀ r ∈ P.2, forgetW (boundW P.1 r) = r := fun r hr => forgetW_boundW r (hP r hr)
  constructor
  · intro h
    rw [mk_forgetW]
    have hle : Subgroup.normalClosure {g | ∃ r ∈ relsOf P, FreeGroup.mk r = g} ≤
        (Subgroup.normalClosure (relN P.2)).comap (FreeGroup.map Fin.val) := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨r', hr', rfl⟩
      obtain ⟨r, hrP, rfl⟩ := List.mem_map.1 hr'
      show FreeGroup.map Fin.val (FreeGroup.mk (boundW P.1 r)) ∈ Subgroup.normalClosure (relN P.2)
      refine Subgroup.subset_normalClosure ⟨r, hrP, ?_⟩
      rw [← mk_forgetW, hr r hrP]
    exact hle h
  · intro h
    have hle : Subgroup.normalClosure (relN P.2) ≤
        (Subgroup.normalClosure {g | ∃ r ∈ relsOf P, FreeGroup.mk r = g}).comap (retr P.1) := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨r, hrP, rfl⟩
      show retr P.1 (FreeGroup.mk r) ∈ Subgroup.normalClosure _
      refine Subgroup.subset_normalClosure ⟨boundW P.1 r, List.mem_map.2 ⟨r, hrP, rfl⟩, ?_⟩
      conv_rhs => rw [← hr r hrP, mk_forgetW, retr_map]
    have := hle h
    rwa [Subgroup.mem_comap, mk_forgetW, retr_map] at this

/-! ### Certificates, uniformly in the presentation -/

section Cert

open Ren.UniversalGroup Ren.UniversalGroup.RecursiveWordProblem

variable {α β : Type*} [Primcodable α] [Primcodable β]

theorem primrec_list_any {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a => (f a).any (p a) := by
  refine (Primrec.list_foldr hf (Primrec.const false)
    (Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, ih, List.any_cons]

theorem sig1_exists {M : α → β → Bool} (hM : Primrec₂ M) : Sig1P fun x => ∃ p, M x p = true := by
  refine ⟨fun z => (Option.casesOn (decode (α := β) z.2) false (M z.1) : Bool) = true,
    Primrec.eq.comp (Primrec.option_casesOn (Primrec.decode.comp Primrec.snd) (Primrec.const false)
      (hM.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂) (Primrec.const true), fun x => ?_⟩
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨encode p, by simpa [encodek] using hp⟩
  · rintro ⟨c, hc⟩
    rcases h : decode (α := β) c with _ | p
    · simp [h] at hc
    · exact ⟨p, by simpa [h] using hc⟩

theorem primrecPred_mem (L : List (List (ℕ × Bool))) : PrimrecPred fun w : List (ℕ × Bool) => w ∈ L :=
  (Primrec.eq.comp (primrec_list_any (Primrec.const L)
    (Primrec.eq.comp Primrec.snd (Primrec.fst)).decide.to₂) (Primrec.const true)).of_eq fun w => by simp

/-- The finite presentation as a recursive presentation. -/
def presOf (L : List (List (ℕ × Bool))) : RecursivePresentation ℕ :=
  ⟨{r | r ∈ L}, (primrecPred_mem L).computablePred.to_re⟩

/-- The certificate check. -/
def certOK (L : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) (ps : List (Factor ℕ)) : Bool :=
  (ps.all fun p => L.any fun r => decide (r = p.2.1)) &&
    decide (FreeGroup.reduce (certificateWord ps) = FreeGroup.reduce w)

theorem trivN_iff (L : List (List (ℕ × Bool))) (w : List (ℕ × Bool)) :
    FreeGroup.mk w ∈ Subgroup.normalClosure (relN L) ↔ ∃ ps, certOK L w ps = true := by
  have hS : (presOf L).relSet = relN L := rfl
  rw [← hS, normalClosure_certificate]
  refine exists_congr fun ps => ?_
  rw [← mk_certificateWord, certOK, Bool.and_eq_true, decide_eq_true_iff, ← FreeGroup.toWord_inj,
    FreeGroup.toWord_mk, FreeGroup.toWord_mk, List.all_eq_true]
  simp [Valid, presOf, List.any_eq_true]

theorem primrec_certOK :
    Primrec₂ fun (z : List (List (ℕ × Bool)) × List (ℕ × Bool)) (ps : List (Factor ℕ)) => certOK z.1 z.2 ps :=
  Primrec.and.comp
    (primrec_list_all Primrec.snd
      (primrec_list_any (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.eq.comp Primrec.snd
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).decide.to₂).to₂)
    (Primrec.eq.comp (primrec_reduce'.comp (certificateWord_primrec.comp Primrec.snd))
      (primrec_reduce'.comp (Primrec.snd.comp Primrec.fst))).decide
where primrec_reduce' : Primrec (FreeGroup.reduce : List (ℕ × Bool) → List (ℕ × Bool)) :=
  Ren.UniversalGroup.RecursiveWords.reduce_primrec

end Cert

/-- The word problem of a coded presentation on raw words. -/
def WPN (P : PCode) (w : List (ℕ × Bool)) : Prop :=
  (∀ x ∈ w, x.1 < P.1) ∧ FreeGroup.mk w ∈ Subgroup.normalClosure (relN P.2)

theorem primrecPred_validW : PrimrecPred fun z : ℕ × List (ℕ × Bool) => ∀ x ∈ z.2, x.1 < z.1 :=
  (Primrec.eq.comp (primrec_list_all Primrec.snd
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide.to₂)
      (Primrec.const true)).of_eq fun z => by simp

theorem primrecPred_validP : PrimrecPred ValidP :=
  (Primrec.eq.comp (primrec_list_all Primrec.snd
    (primrec_list_all Primrec.snd
      (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).decide.to₂).to₂)
      (Primrec.const true)).of_eq fun P => by simp [ValidP]

theorem sig1_WPN : Sig1P fun z : PCode × List (ℕ × Bool) => WPN z.1 z.2 :=
  (Sig1P.of_primrecPred (primrecPred_validW.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    Primrec.snd))).and
    ((sig1_exists (primrec_certOK.comp (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂).of_iff fun z => (trivN_iff z.1.2 z.2).symm)

theorem primrec_forgetW {k : ℕ} : Primrec (forgetW : Word k → List (ℕ × Bool)) :=
  Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fin_val.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂

theorem primrec_boundW (k : ℕ) : Primrec (boundW k) :=
  Primrec.list_flatMap Primrec.id (Primrec.optionToList.comp (Primrec.option_map
    (Primrec.list_getElem?.comp (Primrec.const (List.finRange k)) (Primrec.fst.comp Primrec.snd))
    (Primrec.pair Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂)).to₂

theorem computablePred_relsOf_iff {P : PCode} (hP : ValidP P) :
    ComputablePred (IsTrivial (relsOf P)) ↔ ComputablePred (WPN P) := by
  constructor
  · intro h
    have hv : ComputablePred fun w : List (ℕ × Bool) => ∀ x ∈ w, x.1 < P.1 :=
      (primrecPred_validW.comp (Primrec.pair (Primrec.const P.1) Primrec.id)).computablePred
    refine (cpAnd hv (computablePred_comp h (primrec_boundW P.1).to_comp)).of_eq fun w => ?_
    refine and_congr_right fun hw => ?_
    rw [isTrivial_relsOf_iff hP, forgetW_boundW w hw]
  · intro h
    refine (computablePred_comp h primrec_forgetW.to_comp).of_eq fun w => ?_
    rw [isTrivial_relsOf_iff hP]
    exact ⟨fun h => h.2, fun h' => ⟨forgetW_lt w, h'⟩⟩

theorem sigma3_decWP : Sigma3 DecWP :=
  (Sigma3.and_pi2 (Sig1P.of_primrecPred primrecPred_validP).pi2 (sigma3_computablePred sig1_WPN)).of_iff
    fun _ => ⟨fun h => ⟨h.1, (computablePred_relsOf_iff h.1).2 h.2⟩,
      fun h => ⟨h.1, (computablePred_relsOf_iff h.1).1 h.2⟩⟩

theorem primrec_codeP_family : Primrec fun e => codeP (R0 ++ [qW e]) :=
  Primrec.pair (Primrec.const _) (Primrec.list_map
    (Primrec.list_append.comp (Primrec.const R0) (Primrec.list_cons.comp primrec_qW (Primrec.const [])))
    (primrec_forgetW.comp Primrec.snd).to₂)

/-- **Corollary S3**: the set of (codes of) finite presentations with decidable word problem is
Σ⁰₃-complete. -/
theorem decWP_sigma3Complete : Sigma3Complete DecWP := by
  refine ⟨sigma3_decWP, fun q hq => ?_⟩
  obtain ⟨f, hf, hqf⟩ := wp_sigma3Complete.2 q hq
  exact ⟨fun e => codeP (R0 ++ [qW (f e)]), primrec_codeP_family.to_comp.comp hf,
    fun e => (hqf e).trans (decWP_codeP _).symm⟩

end BooneDeg
