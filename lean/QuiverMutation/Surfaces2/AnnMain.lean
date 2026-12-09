import QuiverMutation.Surfaces2.AnnBase
import QuiverMutation.Surfaces2.TaggedProp
import QuiverMutation.COQ2.SubCOQ

/-!
# [FN, Prop 16.10] in general (SURF2)

**Theorem (`fn_prop_16_10`).** Any quiver arising from a triangulation of a once-punctured annulus (any numbers of
marked points on the two boundary components) is not totally proper.

Here a triangulation of a once-punctured annulus is a connected gluing of genus `0` with two boundary components
and one puncture (combinatorial surface type, as in `flip_connected`); the quiver is `B(T)` with its arcs
enumerated by `Fin m`.  The tagged version (`fn_prop_16_10_tagged`) follows since `B(T) = B(T°)`
([FST, Def 9.6]).

Proof (following [FN]): every such triangulation is, after flips, isomorphic to `annP11` with ears attached
(`exists_annP11_ears`, by ear removal and induction), so its mutation class contains a quiver with `quivAnn` as a
full subquiver (`Bmat_attachEar`, `annP11_B`); total properness gives an order in `Λ` for every quiver of the
mutation class ([FN, Cor 14.10]), `Λ` restricts to full subquivers (`inLambda_sub`), and `quivAnn` has no order in
`Λ` (`COQ2.quivAnn_not_lambda`, five chordless cycles covering every arrow twice).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

/-- The once-punctured annuli: genus `0`, two boundary components, one puncture. -/
def AnnClass {D : Type*} [Fintype D] [DecidableEq D] (G : Gluing D) : Prop :=
  G.genus12 = 0 ∧ G.bcomp = 2 ∧ G.numPunct = 1

lemma AnnClass.card {D : Type*} [Fintype D] [DecidableEq D] {G : Gluing D} (h : AnnClass G) :
    (Fintype.card D : ℤ) = 3 * G.bdryCount + 6 := by
  obtain ⟨hg, hb, hp⟩ := h
  unfold genus12 euler2 at hg
  unfold numPunct at hp
  rw [hb] at hg
  push_cast at hg
  linarith

/-- **Normal form**: every once-punctured annulus is, after flips, isomorphic to a triangulation without
self-folded triangles having `quivAnn` as a full subquiver of its signed adjacency matrix. -/
theorem exists_annP11_ears : ∀ (n : ℕ) (D : Type) [Fintype D] [DecidableEq D] (G : Gluing D), G.Connected →
    AnnClass G → Fintype.card D ≤ n → ∃ (es : List D) (D' : Type) (_ : Fintype D') (_ : DecidableEq D')
      (K : Gluing D'), K.NoSF ∧ (∃ w : Fin 5 → Arc K.α, Function.Injective w ∧
        K.Bmat.submatrix w w = COQ2.quivAnn) ∧ Nonempty (Iso (G.flipSeq es) K) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro D _ _ G hc hA hn
  have hcardZ := hA.card
  by_cases hcomp : ∀ b, G.α b = b → G.bsucc b = b
  · -- base: the once-punctured annulus with one marked point on each boundary component
    obtain ⟨hg, hb, hp⟩ := hA
    have hbc : G.bdryCount = 2 := by rw [← G.bcomp_eq_bdryCount hcomp]; exact hb
    have hV : G.numV = 3 := by unfold numPunct at hp; omega
    have h12 : Fintype.card D = 12 := by rw [hbc] at hcardZ; omega
    let φ : G.Bdry ≃ annP11.Bdry := Fintype.equivOfCardEq (by
      show G.bdryCount = annP11.bdryCount; rw [hbc, annP11_bdryCount])
    let ST : SameType G annP11 :=
      { card_eq := by rw [h12]; rfl
        numV_eq := by rw [hV, annP11_numV]
        bdry := φ
        bsucc_comm := fun b => by
          have e1 : G.bsuccB b = b := Subtype.ext (hcomp b.1 b.2)
          rw [e1]
          exact (Subtype.ext (annP11_bsucc _ (φ b).2)).symm }
    obtain ⟨es1, es2, ψ, -⟩ := flip_connected hc annP11_connected ST
    obtain ⟨es', χ, -⟩ := exists_undo annP11 es2
    let A := Iso.flipSeqIso ψ.symm es'
    refine ⟨es1 ++ es'.map ψ.symm.toEquiv, Fin 12, inferInstance, inferInstance, annP11, annP11_noSF,
      ⟨annW, annW_injective, annP11_B⟩, ⟨?_⟩⟩
    refine (Iso.ofEq (flipSeq_append_list G es1 _) rfl A.symm).trans
      (Iso.ofEq (flipSeq_append_list annP11 es2 es').symm rfl χ)
  · -- step: remove an ear
    push_neg at hcomp
    obtain ⟨b1, hb1, hbs⟩ := hcomp
    obtain ⟨es1, hes1⟩ := G.exists_ear hb1 hbs
    set G1 := G.flipSeq es1 with hG1
    have hc1 : G1.Connected := hc.flipSeq es1
    have hbc1 : 1 ≤ G.bdryCount := Fintype.card_pos_iff.mpr ⟨⟨b1, hb1⟩⟩
    have hcard4 : 3 < Fintype.card D := by omega
    have ha := G1.ear_of_vsize_one hb1 hes1
    have hE : IsEar G1 b1 (earT G1 b1) :=
      ⟨hb1, ha, fun hu => by have := card_le_three_of_bdry_triangle hc1 hb1 hu ha; omega,
        fun d => mem_earT⟩
    let H := earRemove hE
    have hT1 := SameType.selfFlipSeq G es1
    obtain ⟨hg, hb, hp⟩ := hA
    have hAH : AnnClass H := by
      refine ⟨by rw [hE.genus12_remove, ← hT1.genus12_eq]; exact hg,
        by rw [hE.bcomp_remove, ← hT1.bcomp_eq]; exact hb, ?_⟩
      have e1 : H.numV + 1 = G1.numV := hE.numV_remove
      have e2 : H.bdryCount + 1 = G1.bdryCount := hE.bdryCount_remove
      have e3 : G1.numV = G.numV := numV_flipSeq G es1
      have e4 : G1.bdryCount = G.bdryCount := hT1.bdryCount_eq.symm
      unfold numPunct at hp ⊢
      omega
    have hcardH : Fintype.card {d : D // d ∉ earT G1 b1} = Fintype.card D - 3 := by
      rw [card_compl_finset, card_earT]
    obtain ⟨es', D', _, _, K, hK, ⟨w, hw, hBw⟩, ⟨χ⟩⟩ :=
      IH (Fintype.card D - 3) (by omega) _ H (hE.connected_remove hc1) hAH (by rw [hcardH])
    obtain ⟨hE', hrem⟩ := IsEar.lift_flipSeq es' G1 hE H rfl
    set L := IsEar.liftSeq b1 H es'
    let ψ0 : Iso (earRemove hE') K := Iso.ofEq hrem rfl χ
    set bK := ψ0.toEquiv ⟨(G1.flipSeq L).α ((G1.flipSeq L).σ b1), hE'.au_not_mem⟩ with hbK
    have hbKb : K.α bK = bK := by
      rw [hbK, ← ψ0.map_α, hE'.au_bdry]
    let ρ := K.earIso bK hbKb
    let ψ : Iso (earRemove hE') (earRemove (K.attachEar_isEar bK hbKb)) := ψ0.trans ρ.symm
    have hψ : (ψ.toEquiv ⟨(G1.flipSeq L).α ((G1.flipSeq L).σ b1), hE'.au_not_mem⟩).1 =
        (K.attachEar bK hbKb).α ((K.attachEar bK hbKb).σ (Sum.inr 0)) := by
      show (ρ.toEquiv.symm (ψ0.toEquiv _)).1 = _
      rw [earIso_symm_apply]
      rfl
    let iso := isoExtend hE' (K.attachEar_isEar bK hbKb) ψ hψ
    refine ⟨es1 ++ L, D' ⊕ Fin 3, inferInstance, inferInstance, K.attachEar bK hbKb, hK.attachEar hbKb,
      ⟨K.inlArc bK hbKb ∘ w, (K.inlArc_injective bK hbKb).comp hw, ?_⟩,
      ⟨Iso.ofEq (flipSeq_append_list G es1 L) rfl iso⟩⟩
    funext i j
    simp only [Matrix.submatrix_apply, Function.comp_apply]
    rw [Bmat_attachEar K bK hbKb hK]
    exact congrFun (congrFun hBw i) j

/-- `Λ` restricts to full subquivers with the induced order. -/
lemma inLambda_sub {n ℓ : ℕ} {B : Mat n} {o : Equiv.Perm (Fin n)} {v : Fin ℓ → Fin n}
    (hv : Function.Injective v) (h : InLambda B o) : InLambda (B.submatrix v v) (COQ2.indO o v hv) := by
  intro k c hc
  have hc' : IsChordlessCycle B (v ∘ c) :=
    ⟨hc.three, hv.comp hc.inj, fun i => hc.adj i, fun i j h1 h2 h3 => hc.chordless i j h1 h2 h3⟩
  have := h k (v ∘ c) hc'
  have hw : wind (B.submatrix v v) (COQ2.indO o v hv) c = wind B o (v ∘ c) := by
    unfold wind
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.submatrix_apply, COQ2.opos_indO_lt_iff, Function.comp_apply]
    congr 1 <;> exact if_congr Iff.rfl rfl rfl
  rw [hw, this]
  rfl

/-- **[FN, Prop 16.10]**: any quiver arising from a triangulation of a once-punctured annulus is not totally
proper. -/
theorem fn_prop_16_10 {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (hc : G.Connected)
    (hA : AnnClass G) {m : ℕ} (e : Fin m ≃ Arc G.α) : ¬ COQ.IsTotallyProperQuiver (G.Bmat.submatrix e e) := by
  obtain ⟨es, D', _, _, K, -, ⟨w, hw, hBw⟩, ⟨χ⟩⟩ := exists_annP11_ears _ D G hc hA le_rfl
  obtain ⟨ks, hks⟩ := G.flipSeq_Bmat es
  let f : Fin m ≃ Arc K.α := e.trans χ.arcEquiv
  have hM' : mutateSeq (ks.map e.symm) (G.Bmat.submatrix e e) = K.Bmat.submatrix f f := by
    rw [Tang.mutateSeq_eq_gmutateSeq, ← gmutateSeq_submatrix e ks G.Bmat, ← hks]
    funext i j
    exact (χ.Bmat_arcMap (e i) (e j)).symm
  rintro ⟨o, ho⟩
  have hsk : IsSkew (G.Bmat.submatrix e e) := fun i j => G.Bmat_skew (e i) (e j)
  obtain ⟨o', -, htp⟩ := COQ.TotallyProper.exists_mutateSeq hsk ho (ks.map e.symm)
  rw [hM'] at htp
  have hsk' : IsSkew (K.Bmat.submatrix f f) := fun i j => K.Bmat_skew (f i) (f j)
  have hΛ := COQ.fn_cor_14_10 hsk' htp
  have hv : Function.Injective (f.symm ∘ w) := f.symm.injective.comp hw
  have hΛ' := inLambda_sub hv hΛ
  have hsub : (K.Bmat.submatrix f f).submatrix (f.symm ∘ w) (f.symm ∘ w) = COQ2.quivAnn := by
    rw [← hBw]
    funext i j
    simp
  rw [hsub] at hΛ'
  exact COQ2.quivAnn_not_lambda _ hΛ'

/-- [FN, Prop 16.10] for tagged triangulations ([FST, Def 9.6]: `B(T) = B(T°)`). -/
theorem fn_prop_16_10_tagged {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} (T : TagTri D (Fin m))
    (hc : T.G.Connected) (hA : AnnClass T.G) : ¬ COQ.IsTotallyProperQuiver T.B :=
  fn_prop_16_10 T.G hc hA T.lab

end QuiverMutation.Surfaces
