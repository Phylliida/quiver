import QuiverMutation.CK.TheoremA
import QuiverMutation.ST.Hurwitz

/-!
# Braid orbits and transport data

The signed braid group `B_n^±` acts on sequences of vectors (`CKWild.BraidStep`); `InBraidOrbit U U'`
says that `U'` is the Gram matrix of a sequence reached from the standard basis for the form of `U`.

* `braidStep_map`: braid moves commute with isometries.
* `isTransport_of_transport_braidOrbit`: transport data from an acyclic `A` to `U`, pushed along
  `U' ∈ B_n^± · U`, give transport data from `A` to `U'` (generalizing
  `CKWild.isTransport_of_braidOrbit`, the case `U = U_A`).
* `braidOrbit_of_transport` (**Hurwitz transitivity**, `ST.hurwitz_transitive`, Igusa–Schiffler
  Thm 1.4): transport data from `A` to a unitriangular `U` put `U` in the braid orbit of `U_A`. So for
  unitriangular `U`: `U ∈ B_n^± · U_A` iff there are transport data from `A` to `U`.
* `InBraidOrbit.trans'`, `InBraidOrbit.symm_companion`: transitivity, and symmetry for orbits of acyclic
  companions with unitriangular targets.
-/

namespace QuiverMutation

namespace CK

open Matrix

variable {n : ℕ}

/-! ### Braid moves along isometries -/

section Map

variable {U U' P : Mat n} (hP : Pᵀ * U * P = U')
include hP

lemma symb_mulVec (v x : Vec n) : symb U (P *ᵥ v) (P *ᵥ x) = symb U' v x := by
  simp only [symb, bil_mulVec_mulVec, hP]

lemma reflU_mulVec (v x : Vec n) : reflU U (P *ᵥ v) (P *ᵥ x) = P *ᵥ reflU U' v x := by
  simp only [reflU, symb_mulVec hP, mulVec_sub, mulVec_smul]

lemma braidSig_map (i : ℕ) (V : Fin n → Vec n) :
    braidSig U i (fun a => P *ᵥ V a) = fun a => P *ᵥ braidSig U' i V a := by
  funext a
  unfold braidSig
  split_ifs
  · exact reflU_mulVec hP _ _
  · rfl
  · rfl

lemma braidSigInv_map (i : ℕ) (V : Fin n → Vec n) :
    CKWild.braidSigInv U i (fun a => P *ᵥ V a) = fun a => P *ᵥ CKWild.braidSigInv U' i V a := by
  funext a
  unfold CKWild.braidSigInv
  split_ifs
  · rfl
  · exact reflU_mulVec hP _ _
  · rfl

omit hP in
lemma braidRho_map (c : Fin n) (V : Fin n → Vec n) :
    braidRho c (fun a => P *ᵥ V a) = fun a => P *ᵥ braidRho c V a := by
  funext a
  unfold braidRho
  by_cases h : a = c
  · subst h; simp [mulVec_neg]
  · simp [Function.update_of_ne h]

lemma braidStep_map {V W : Fin n → Vec n} (h : CKWild.BraidStep U' V W) :
    CKWild.BraidStep U (fun a => P *ᵥ V a) (fun a => P *ᵥ W a) := by
  cases h with
  | sig i V => rw [← braidSig_map hP]; exact .sig i _
  | sigInv i V => rw [← braidSigInv_map hP]; exact .sigInv i _
  | rho c V => rw [← braidRho_map]; exact .rho c _

lemma braidReach_map {V W : Fin n → Vec n} (h : Relation.ReflTransGen (CKWild.BraidStep U') V W) :
    Relation.ReflTransGen (CKWild.BraidStep U) (fun a => P *ᵥ V a) (fun a => P *ᵥ W a) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (braidStep_map hP hs)

lemma gramSeq_map (V : Fin n → Vec n) : gramSeq U (fun a => P *ᵥ V a) = gramSeq U' V := by
  ext a b; simp only [gramSeq, bil_mulVec_mulVec, hP]

end Map

lemma colMat_gram (U : Mat n) (V : Fin n → Vec n) : (colMat V)ᵀ * U * colMat V = gramSeq U V := by
  ext a b; rw [transpose_colMat_mul_mul_apply]; rfl

/-- **Transitivity** of the orbit relation. -/
theorem InBraidOrbit.trans' {U U' U'' : Mat n} (h1 : CKWild.InBraidOrbit U U')
    (h2 : CKWild.InBraidOrbit U' U'') : CKWild.InBraidOrbit U U'' := by
  obtain ⟨V, hV, hg⟩ := h1
  obtain ⟨V', hV', hg'⟩ := h2
  have hP : (colMat V)ᵀ * U * colMat V = U' := by rw [colMat_gram, hg]
  have hpath := braidReach_map hP hV'
  have hs : (fun a => colMat V *ᵥ simple a) = V := funext fun a => colMat_mulVec_simple V a
  rw [hs] at hpath
  exact ⟨_, hV.trans hpath, by rw [gramSeq_map hP, hg']⟩

/-! ### Transport data along the orbit -/

/-- **Pushforward of transport data along the braid orbit.** -/
theorem isTransport_of_transport_braidOrbit {A U U' L : Mat n} (hskew : IsSkew A)
    (hup : UpperLabelled A) (hL : IsTransport A U L) (h : CKWild.InBraidOrbit U U') :
    ∃ L', IsTransport A U' L' := by
  obtain ⟨hgram, hroots, hgen⟩ := hL
  obtain ⟨V, hV, hgV⟩ := h
  have hpath := braidReach_map hgram hV
  have key : ∀ W, Relation.ReflTransGen (CKWild.BraidStep (companion A)) (fun a => L *ᵥ simple a) W →
      (∀ a, IsRealRoot (cartan A) (W a)) ∧
        ∀ k, IsWgen (cartan A) W (reflMat (cartan A) (simple k)) := by
    intro W hW
    induction hW with
    | refl => exact ⟨hroots, hgen⟩
    | tail _ hstep ih =>
      obtain ⟨hr, hg⟩ := ih
      exact ⟨CKWild.braidStep_roots hskew hup hstep hr,
        fun k => IsWgen.of_gens (CKWild.braidStep_gen hskew hup hstep hr) (hg k)⟩
  obtain ⟨hr, hg⟩ := key _ hpath
  set W := fun a => L *ᵥ V a with hWdef
  have hcol : (fun a => colMat W *ᵥ simple a) = W := funext fun a => colMat_mulVec_simple W a
  refine ⟨colMat W, ?_, fun a => ?_, fun k => ?_⟩
  · rw [colMat_gram, hWdef, gramSeq_map hgram, hgV]
  · rw [colMat_mulVec_simple]; exact hr a
  · rw [hcol]; exact hg k

/-! ### Hurwitz transitivity -/

lemma bil_companion_self_of_root {A : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A) {v : Vec n}
    (hv : IsRealRoot (cartan A) v) : bil (companion A) v v = 1 := by
  have h := hv.bil_self (isCartanLike_cartan hskew)
  rw [cartan_eq_companion_add hskew hup, CKWild.bil_add_transpose] at h
  omega

lemma hurwitz_true_eq {A : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A) (i : ℕ)
    (β : Fin n → Vec n) : ST.hurwitz (cartan A) (true, i) β = braidSig (companion A) i β := by
  funext a
  obtain ⟨a, hlt⟩ := a
  unfold ST.hurwitz braidSig
  by_cases hi : i + 1 < n
  · by_cases ha : a = i
    · subst ha
      simp [hi, CKWild.reflU_eq_reflMat hskew hup]
    · by_cases ha' : a = i + 1
      · subst ha'
        simp [hi]
      · simp [hi, ha, ha']
  · have : ¬ a = i + 1 := by omega
    simp [hi, this]

lemma hurwitz_false_eq {A : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A) (i : ℕ)
    (β : Fin n → Vec n) : ST.hurwitz (cartan A) (false, i) β = CKWild.braidSigInv (companion A) i β := by
  funext a
  obtain ⟨a, hlt⟩ := a
  unfold ST.hurwitz CKWild.braidSigInv
  by_cases hi : i + 1 < n
  · by_cases ha : a = i
    · subst ha
      simp [hi]
    · by_cases ha' : a = i + 1
      · subst ha'
        simp [hi, CKWild.reflU_eq_reflMat hskew hup]
      · simp [hi, ha, ha']
  · have : ¬ a = i + 1 := by omega
    simp [hi, this]

lemma hurwitzWord_reach {A : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A) :
    ∀ (w : List (Bool × ℕ)) (β : Fin n → Vec n),
      Relation.ReflTransGen (CKWild.BraidStep (companion A)) simple β →
      Relation.ReflTransGen (CKWild.BraidStep (companion A)) simple (ST.hurwitzWord (cartan A) w β)
  | [], β, h => h
  | g :: w, β, h => by
    have h1 : Relation.ReflTransGen (CKWild.BraidStep (companion A)) simple
        (ST.hurwitz (cartan A) g β) := by
      obtain ⟨b, i⟩ := g
      cases b with
      | true => rw [hurwitz_true_eq hskew hup]; exact h.tail (.sig i β)
      | false => rw [hurwitz_false_eq hskew hup]; exact h.tail (.sigInv i β)
    exact hurwitzWord_reach hskew hup w _ h1

/-- Sign changes reach any sequence that agrees up to signs. -/
lemma reach_signs {U : Mat n} {V0 v : Fin n → Vec n}
    (h0 : Relation.ReflTransGen (CKWild.BraidStep U) simple V0)
    (hs : ∀ a, V0 a = v a ∨ V0 a = -v a) :
    Relation.ReflTransGen (CKWild.BraidStep U) simple v := by
  classical
  set seq : List (Fin n) → Fin n → Vec n := fun l a => if a ∈ l ∧ V0 a ≠ v a then -V0 a else V0 a
    with hseq
  have key : ∀ l, Relation.ReflTransGen (CKWild.BraidStep U) simple (seq l) := by
    intro l
    induction l with
    | nil => simpa [seq] using h0
    | cons c l ih =>
      by_cases hc : c ∈ l ∨ V0 c = v c
      · have : seq (c :: l) = seq l := by
          funext a
          simp only [seq, List.mem_cons]
          by_cases hac : a = c
          · subst hac
            rcases hc with hc | hc
            · simp [hc]
            · simp [hc]
          · simp [hac]
        rw [this]; exact ih
      · push Not at hc
        have : seq (c :: l) = braidRho c (seq l) := by
          funext a
          unfold braidRho
          by_cases hac : a = c
          · subst hac; simp [seq, hc.1, hc.2]
          · rw [Function.update_of_ne hac]; simp [seq, hac]
        rw [this]; exact ih.tail (.rho c _)
  have hfin : seq (List.finRange n) = v := by
    funext a
    simp only [seq, List.mem_finRange, true_and]
    by_cases h : V0 a = v a
    · simp [h]
    · rw [if_pos h, (hs a).resolve_left h, neg_neg]
  rw [← hfin]; exact key _

/-- **Hurwitz transitivity, braid-orbit form** (`ST.hurwitz_transitive`; Igusa–Schiffler,
*Exceptional sequences and clusters*, Thm 1.4): transport data from an acyclic `A` to a unitriangular
`U` put `U` in the signed braid orbit of `U_A`. -/
theorem braidOrbit_of_transport {A U L : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A)
    (hU : IsUnitri U) (hL : IsTransport A U L) : CKWild.InBraidOrbit (companion A) U := by
  obtain ⟨hgram, hroots, -⟩ := hL
  set v : Fin n → Vec n := fun a => L *ᵥ simple a with hvdef
  have hcol : ST.colMat v = L := by
    ext i a; simp [ST.colMat, v, simple]
  have hW : IsUnitri ((ST.colMat v)ᵀ * companion A * ST.colMat v) := by rw [hcol, hgram]; exact hU
  have hprod := ST.reflProd_eq_coxeter_of_gram hskew hup v hW
  obtain ⟨w, hw⟩ := ST.hurwitz_transitive hskew hup v hroots hprod
  have h0 := hurwitzWord_reach hskew hup w simple .refl
  have hv := reach_signs h0 hw
  refine ⟨v, hv, ?_⟩
  have hcol' : colMat v = L := hcol
  rw [← colMat_gram, hcol', hgram]

/-- **Symmetry** for the orbit of an acyclic companion, with unitriangular target. -/
theorem InBraidOrbit.symm_companion {A U : Mat n} (hskew : IsSkew A) (hup : UpperLabelled A)
    (hU : IsUnitri U) (h : CKWild.InBraidOrbit (companion A) U) :
    CKWild.InBraidOrbit U (companion A) := by
  obtain ⟨V, hV, hg⟩ := h
  set P := colMat V
  have hP : Pᵀ * companion A * P = U := by rw [colMat_gram, hg]
  have hdet : IsUnit P.det := det_isUnit_of_gram (companion_isUnitri A) hU hP
  set M := P⁻¹
  have hPM : P * M = 1 := mul_nonsing_inv P hdet
  have hMP : M * P = 1 := nonsing_inv_mul P hdet
  have hM : Mᵀ * U * M = companion A := by
    rw [← hP]
    calc Mᵀ * (Pᵀ * companion A * P) * M = (P * M)ᵀ * companion A * (P * M) := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = companion A := by rw [hPM, transpose_one, Matrix.one_mul, Matrix.mul_one]
  -- reverse the path `simple →* V`
  have hrev : ∀ W, Relation.ReflTransGen (CKWild.BraidStep (companion A)) simple W →
      Relation.ReflTransGen (CKWild.BraidStep (companion A)) W simple := by
    intro W hW
    induction hW with
    | refl => exact .refl
    | @tail W1 W2 h1 hs ih =>
      have hr := (CKWild.braidReach_inv hskew hup h1).1
      have hn : ∀ a, bil (companion A) (W1 a) (W1 a) = 1 := fun a =>
        bil_companion_self_of_root hskew hup (hr a)
      refine Relation.ReflTransGen.head ?_ ih
      have hinv : ∀ x y : Vec n, bil (companion A) x x = 1 →
          reflU (companion A) x (reflU (companion A) x y) = y := by
        intro x y hx
        have hsx : symb (companion A) x x = 2 := by simp only [symb]; omega
        have hlin : symb (companion A) x (y - symb (companion A) x y • x) =
            symb (companion A) x y - symb (companion A) x y * symb (companion A) x x := by
          simp only [symb, bil, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
            sub_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        simp only [reflU, hlin, hsx]
        ext c; simp; ring
      have hinv' : ∀ (j : Fin n) (y : Vec n), reflU (companion A) (W1 j) (reflU (companion A) (W1 j) y) = y :=
        fun j y => hinv _ _ (hn j)
      cases hs with
      | sig i V =>
        have : CKWild.braidSigInv (companion A) i (braidSig (companion A) i W1) = W1 := by
          funext a
          obtain ⟨a, hlt⟩ := a
          unfold CKWild.braidSigInv braidSig
          by_cases hi : i + 1 < n
          · by_cases ha : a = i
            · subst ha; simp [hi]
            · by_cases ha' : a = i + 1
              · subst ha'; simp [hi, hinv']
              · simp [hi, ha, ha']
          · have : ¬ a = i + 1 := by omega
            simp [hi, this]
        conv_rhs => rw [← this]
        exact .sigInv i _
      | sigInv i V =>
        have : braidSig (companion A) i (CKWild.braidSigInv (companion A) i W1) = W1 := by
          funext a
          obtain ⟨a, hlt⟩ := a
          unfold CKWild.braidSigInv braidSig
          by_cases hi : i + 1 < n
          · by_cases ha : a = i
            · subst ha; simp [hi, hinv']
            · by_cases ha' : a = i + 1
              · subst ha'; simp [hi]
              · simp [hi, ha, ha']
          · have : ¬ a = i + 1 := by omega
            simp [hi, this]
        conv_rhs => rw [← this]
        exact .sig i _
      | rho c V =>
        have : braidRho c (braidRho c W1) = W1 := by
          funext a; unfold braidRho
          by_cases h : a = c
          · subst h; simp
          · simp [Function.update_of_ne h]
        conv_rhs => rw [← this]
        exact .rho c _
  have hpath := braidReach_map hM (hrev V hV)
  have hs : (fun a => M *ᵥ V a) = simple := by
    funext a
    rw [← colMat_mulVec_simple V a, mulVec_mulVec, hMP, one_mulVec]
  rw [hs] at hpath
  exact ⟨_, hpath, by rw [gramSeq_map hM, gramSeq_simple]⟩

end CK

end QuiverMutation
