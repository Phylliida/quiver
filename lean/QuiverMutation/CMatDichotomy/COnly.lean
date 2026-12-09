import QuiverMutation.CMatDichotomy.PathBound
import QuiverMutation.SignCoh.Facet
import QuiverMutation.FK.RootNZ

/-!
# The C-matrix dichotomy stated with C-matrices alone

`docs/formalization-survey/agents/MISC.md` (MISC2). For skew-symmetric `B₀` the C-matrix of a seed determines
the seed: sign-coherence of c-vectors (`SignCoh.rootSC_of_isSkew`, proved in Lean for every skew `B₀`) gives the
Nakanishi–Zelevinsky formula `B_t = C_tᵀ B₀ C_t` (`FK.exchange_eq'`; NZ, *On tropical dualities in cluster
algebras*, (1.11) with `G_t = (C_tᵀ)⁻¹`, eq. (3.11)). Hence:

* `IsCMat B₀ C` ("`C` is a C-matrix of `B₀`": `∃ ks, (seedOf B₀ ks).C = C`) is r.e. (`rePred_isCMat`, no
  hypothesis on `B₀`), and for skew `B₀` it is decidable iff labelled seed membership is
  (`computablePred_isCMat_iff`);
* **`cmatC_dichotomy`**: if `B₀` is skew with undecidable mutation class, C-matrix membership is r.e. but not both
  decidable and accompanied by a computable bound `f B` such that every exchange matrix `B ∼ B₀` (labelled) is
  realised as `B = Cᵀ B₀ C` by some C-matrix `C` with entries `≤ f B` (`CMatOnlyBoundedBy`); the same up to
  relabelling (`cmatC_dichotomy_upTo`);
* **C bounds B**: `inBox_exchange_of_inBox_cmat`: `|c_ij| ≤ M` on a seed forces `|b_ij| ≤ n² M² K` where `K`
  bounds `B₀`;
* **`cmatC_dichotomy_path`**: the path form with C-matrices only: C-matrices that are reached along words whose
  C-matrices stay in a computable box `g C`, plus a computable C-bound, would decide the mutation class.
-/

namespace CMatDichotomy

open QuiverMutation Tang KDesc Matrix

variable {n : ℕ}

/-! ### C-matrix membership -/

/-- **`C` is a C-matrix of `B₀`** (principal coefficients, labelled seeds). -/
def IsCMat (B₀ C : Mat n) : Prop := ∃ ks : List (Fin n), (seedOf B₀ ks).C = C

/-- **`C` is a C-matrix of `B₀` up to relabelling**: some C-matrix of `B₀` is `C` with its columns permuted
(the vertices of the principal-coefficient exchange graph, read through their C-matrices). -/
def IsCMatUpTo (B₀ C : Mat n) : Prop :=
  ∃ (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), (seedOf B₀ ks).C = relabelCols π C

/-- **C-matrix membership is r.e.** (for every `B₀`). -/
theorem rePred_isCMat (B₀ : Mat n) : REPred (IsCMat B₀) := by
  have hq : Primrec₂ fun (C : Mat n) (ks : List (Fin n)) => decide ((seedPair B₀ ks).2 = C) :=
    (PrimrecPred.decide (Primrec.eq.comp (Primrec.snd.comp ((primrec_seedPair B₀).comp Primrec.snd))
      Primrec.fst)).to₂
  refine (rePred_exists_word hq).of_eq fun C => ?_
  simp only [IsCMat, seedPair_eq, decide_eq_true_eq]

/-- **C-matrix membership up to relabelling is r.e.** -/
theorem rePred_isCMatUpTo (B₀ : Mat n) : REPred (IsCMatUpTo B₀) := by
  have hπ : ∀ π : Equiv.Perm (Fin n), Primrec fun x : Mat n × List (Fin n) =>
      decide ((seedPair B₀ x.2).2 = relabelCols π x.1) := fun π =>
    PrimrecPred.decide (Primrec.eq.comp (Primrec.snd.comp ((primrec_seedPair B₀).comp Primrec.snd))
      ((primrec_relabelCols π).comp Primrec.fst))
  have hq := primrec_exists_fintype _ hπ
  refine (rePred_exists_word hq.to₂).of_eq fun C => ?_
  simp only [IsCMatUpTo, seedPair_eq, decide_eq_true_eq]

/-! ### The C-matrix determines the seed (skew `B₀`) -/

/-- **Nakanishi–Zelevinsky formula `B_t = C_tᵀ B₀ C_t`** for every skew-symmetric `B₀` (sign-coherence from
`SignCoh.rootSC_of_isSkew`). -/
theorem exchange_eq_cmat {B₀ : Mat n} (h : IsSkew B₀) (ks : List (Fin n)) :
    (seedOf B₀ ks).B = (seedOf B₀ ks).Cᵀ * B₀ * (seedOf B₀ ks).C :=
  FK.exchange_eq' h (SignCoh.rootSC_of_isSkew h) ks

/-- For skew `B₀`, two seeds with the same C-matrix are equal. -/
theorem seedOf_eq_of_C_eq {B₀ : Mat n} (h : IsSkew B₀) {ks ks' : List (Fin n)}
    (hC : (seedOf B₀ ks).C = (seedOf B₀ ks').C) : seedOf B₀ ks = seedOf B₀ ks' := by
  have e1 := exchange_eq_cmat h ks
  have e2 := exchange_eq_cmat h ks'
  rw [hC, ← e2] at e1
  rw [show seedOf B₀ ks = ⟨(seedOf B₀ ks).B, (seedOf B₀ ks).C⟩ from rfl, e1, hC]

/-- **Seed membership through the C-matrix** (skew `B₀`): `(B; C)` is a seed of `B₀` iff `C` is a C-matrix of
`B₀` and `B = Cᵀ B₀ C`. -/
theorem isPrincipalSeed_iff {B₀ : Mat n} (h : IsSkew B₀) (B C : Mat n) :
    IsPrincipalSeed B₀ B C ↔ IsCMat B₀ C ∧ B = Cᵀ * B₀ * C := by
  constructor
  · rintro ⟨ks, hs⟩
    have e := exchange_eq_cmat h ks
    rw [hs] at e
    exact ⟨⟨ks, by rw [hs]⟩, e⟩
  · rintro ⟨⟨ks, hC⟩, hB⟩
    refine ⟨ks, ?_⟩
    have e := exchange_eq_cmat h ks
    rw [hC, ← hB] at e
    rw [← e, ← hC]

/-- Relabelling the vertices of `Cᵀ B₀ C` permutes the columns of `C`. -/
theorem relabel_conj (π : Equiv.Perm (Fin n)) (B₀ C : Mat n) :
    relabel π (Cᵀ * B₀ * C) = (relabelCols π C)ᵀ * B₀ * relabelCols π C := by
  ext i j
  simp [relabel, relabelCols, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply]

theorem relabel_injective (π : Equiv.Perm (Fin n)) : Function.Injective (relabel π : Mat n → Mat n) :=
  fun B B' e => by rw [← relabel_symm π B, e, relabel_symm]

/-- **Seed membership up to relabelling through the C-matrix** (skew `B₀`). -/
theorem isPrincipalSeedUpTo_iff {B₀ : Mat n} (h : IsSkew B₀) (B C : Mat n) :
    IsPrincipalSeedUpTo B₀ B C ↔ IsCMatUpTo B₀ C ∧ B = Cᵀ * B₀ * C := by
  constructor
  · rintro ⟨ks, π, hs⟩
    have e := exchange_eq_cmat h ks
    rw [hs] at e
    -- e : relabel π B = (relabelCols π C)ᵀ * B₀ * relabelCols π C
    rw [← relabel_conj] at e
    exact ⟨⟨ks, π, by rw [hs]⟩, relabel_injective π e⟩
  · rintro ⟨⟨ks, π, hC⟩, hB⟩
    refine ⟨ks, π, ?_⟩
    have e := exchange_eq_cmat h ks
    rw [hC, ← relabel_conj, ← hB] at e
    rw [← e, ← hC]

/-! ### Primitive recursiveness of `C ↦ Cᵀ B₀ C` -/

theorem primrec_matMul : Primrec₂ fun A B : Mat n => A * B :=
  Tang.primrec_finMatMul.of_eq fun A B => by
    funext i j
    rw [Matrix.mul_apply]

theorem primrec_transpose : Primrec fun A : Mat n => Aᵀ :=
  primrec_mat_of_entry (B := fun A : Mat n => Aᵀ)
    ((primrec_mat_entry (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst)).of_eq
      fun _ => rfl)

theorem primrec_conj (B₀ : Mat n) : Primrec fun C : Mat n => Cᵀ * B₀ * C :=
  primrec_matMul.comp (primrec_matMul.comp primrec_transpose (Primrec.const B₀)) Primrec.id

/-- Conjunction of computable predicates. -/
theorem computablePred_and {α : Type*} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∧ q a := by
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, hq⟩ := hq
  exact ⟨inferInstance, (Primrec.and.to_comp.comp hp hq).of_eq fun a => by simp⟩

/-- **For skew `B₀`, C-matrix membership is decidable iff labelled seed membership is.** -/
theorem computablePred_isCMat_iff {B₀ : Mat n} (h : IsSkew B₀) :
    ComputablePred (IsCMat B₀) ↔ ComputablePred fun p : Mat n × Mat n => IsPrincipalSeed B₀ p.1 p.2 := by
  constructor
  · intro hdec
    have h1 : ComputablePred fun p : Mat n × Mat n => IsCMat B₀ p.2 :=
      ComputablePred.computable_of_manyOneReducible ⟨fun p => p.2, Computable.snd, fun _ => Iff.rfl⟩ hdec
    have h2 : ComputablePred fun p : Mat n × Mat n => p.1 = p.2ᵀ * B₀ * p.2 :=
      PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst ((primrec_conj B₀).comp Primrec.snd))
    exact (computablePred_and h1 h2).of_eq fun p => (isPrincipalSeed_iff h p.1 p.2).symm
  · intro hdec
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun C => (Cᵀ * B₀ * C, C), Computable.pair (primrec_conj B₀).to_comp Computable.id, fun C => ?_⟩ hdec
    rw [isPrincipalSeed_iff h]
    exact ⟨fun hc => ⟨hc, rfl⟩, fun hc => hc.1⟩

/-- **For skew `B₀`, C-matrix membership up to relabelling is decidable iff seed membership up to relabelling
is.** -/
theorem computablePred_isCMatUpTo_iff {B₀ : Mat n} (h : IsSkew B₀) :
    ComputablePred (IsCMatUpTo B₀) ↔
      ComputablePred fun p : Mat n × Mat n => IsPrincipalSeedUpTo B₀ p.1 p.2 := by
  constructor
  · intro hdec
    have h1 : ComputablePred fun p : Mat n × Mat n => IsCMatUpTo B₀ p.2 :=
      ComputablePred.computable_of_manyOneReducible ⟨fun p => p.2, Computable.snd, fun _ => Iff.rfl⟩ hdec
    have h2 : ComputablePred fun p : Mat n × Mat n => p.1 = p.2ᵀ * B₀ * p.2 :=
      PrimrecPred.computablePred (Primrec.eq.comp Primrec.fst ((primrec_conj B₀).comp Primrec.snd))
    exact (computablePred_and h1 h2).of_eq fun p => (isPrincipalSeedUpTo_iff h p.1 p.2).symm
  · intro hdec
    refine ComputablePred.computable_of_manyOneReducible
      ⟨fun C => (Cᵀ * B₀ * C, C), Computable.pair (primrec_conj B₀).to_comp Computable.id, fun C => ?_⟩ hdec
    rw [isPrincipalSeedUpTo_iff h]
    exact ⟨fun hc => ⟨hc, rfl⟩, fun hc => hc.1⟩

/-! ### The dichotomy with C-matrices alone -/

/-- **The C-matrices of `B₀` are bounded by `f`** (C-matrices alone): every exchange matrix `B = mutateSeq ks B₀`
is realised as `B = Cᵀ B₀ C` by some C-matrix `C` of `B₀` with all `|c_ij| ≤ f B`. -/
def CMatOnlyBoundedBy (B₀ : Mat n) (f : Mat n → ℕ) : Prop :=
  ∀ ks : List (Fin n), ∃ C, InBox (f (mutateSeq ks B₀)) C ∧ IsCMat B₀ C ∧ Cᵀ * B₀ * C = mutateSeq ks B₀

/-- **Up to relabelling**: every `B ∼ B₀` is `Cᵀ B₀ C` for some C-matrix `C` of `B₀` up to relabelling with all
`|c_ij| ≤ f B`. -/
def CMatOnlyBoundedUpTo (B₀ : Mat n) (f : Mat n → ℕ) : Prop :=
  ∀ B, MutEquiv B₀ B → ∃ C, InBox (f B) C ∧ IsCMatUpTo B₀ C ∧ Cᵀ * B₀ * C = B

theorem cmatOnlyBoundedBy_iff {B₀ : Mat n} (h : IsSkew B₀) (f : Mat n → ℕ) :
    CMatOnlyBoundedBy B₀ f ↔ CMatBoundedBy B₀ f := by
  simp only [CMatOnlyBoundedBy, CMatBoundedBy, isPrincipalSeed_iff h, eq_comm (a := mutateSeq _ B₀)]

theorem cmatOnlyBoundedUpTo_iff {B₀ : Mat n} (h : IsSkew B₀) (f : Mat n → ℕ) :
    CMatOnlyBoundedUpTo B₀ f ↔ CMatBoundedUpTo B₀ f := by
  simp only [CMatOnlyBoundedUpTo, CMatBoundedUpTo, isPrincipalSeedUpTo_iff h]
  refine forall_congr' fun B => imp_congr_right fun _ => exists_congr fun C => ?_
  exact and_congr_right fun _ => and_congr_right fun _ => eq_comm

/-- **The C-matrix dichotomy with C-matrices alone.** Let `B₀` be skew-symmetric with undecidable mutation class.
Then "is `C` a C-matrix of `B₀`?" is r.e., but it is not both decidable and accompanied by a computable bound
`f B` on the C-matrices realising each exchange matrix `B ∼ B₀` (labelled). -/
theorem cmatC_dichotomy {B₀ : Mat n} (h : IsSkew B₀)
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    REPred (IsCMat B₀) ∧
      ¬ (ComputablePred (IsCMat B₀) ∧ ∃ f : Mat n → ℕ, Computable f ∧ CMatOnlyBoundedBy B₀ f) := by
  refine ⟨rePred_isCMat B₀, ?_⟩
  rintro ⟨hdec, f, hf, hb⟩
  exact cmat_dichotomy hund ⟨(computablePred_isCMat_iff h).1 hdec, f, hf, (cmatOnlyBoundedBy_iff h f).1 hb⟩

/-- **The C-matrix dichotomy with C-matrices alone, up to relabelling.** -/
theorem cmatC_dichotomy_upTo {B₀ : Mat n} (h : IsSkew B₀)
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    REPred (IsCMatUpTo B₀) ∧
      ¬ (ComputablePred (IsCMatUpTo B₀) ∧ ∃ f : Mat n → ℕ, Computable f ∧ CMatOnlyBoundedUpTo B₀ f) := by
  refine ⟨rePred_isCMatUpTo B₀, ?_⟩
  rintro ⟨hdec, f, hf, hb⟩
  exact cmat_dichotomy_upTo hund
    ⟨(computablePred_isCMatUpTo_iff h).1 hdec, f, hf, (cmatOnlyBoundedUpTo_iff h f).1 hb⟩

/-! ### C bounds B -/

theorem inBox_mono {M M' : ℕ} {A : Mat n} (hA : InBox M A) (hM : M ≤ M') : InBox M' A :=
  fun a b => (hA a b).trans hM

theorem exists_inBox (B : Mat n) : ∃ K, InBox K B :=
  ⟨∑ a, ∑ b, (B a b).natAbs, fun a b =>
    (Finset.single_le_sum (f := fun b => (B a b).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, (B a b).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ a))⟩

/-- `|(Cᵀ B₀ C)_ij| ≤ n² M² K` when `|c_ij| ≤ M` and `|b⁰_ij| ≤ K`. -/
theorem inBox_conj {B₀ C : Mat n} {K M : ℕ} (hB : InBox K B₀) (hC : InBox M C) :
    InBox (n * n * (M * M * K)) (Cᵀ * B₀ * C) := by
  have hB' : ∀ a b, |B₀ a b| ≤ (K : ℤ) := fun a b => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hB a b
  have hC' : ∀ a b, |C a b| ≤ (M : ℤ) := fun a b => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hC a b
  intro i j
  have key : |(Cᵀ * B₀ * C) i j| ≤ ((n * n * (M * M * K) : ℕ) : ℤ) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    calc |∑ l, (∑ m, C m i * B₀ m l) * C l j|
        ≤ ∑ l, |(∑ m, C m i * B₀ m l) * C l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin n, ((n : ℤ) * (M * K)) * M := by
          apply Finset.sum_le_sum
          intro l _
          rw [abs_mul]
          refine mul_le_mul ?_ (hC' l j) (abs_nonneg _) (by positivity)
          calc |∑ m, C m i * B₀ m l| ≤ ∑ m, |C m i * B₀ m l| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _m : Fin n, ((M : ℤ) * K) := by
                apply Finset.sum_le_sum
                intro m _
                rw [abs_mul]
                exact mul_le_mul (hC' m i) (hB' m l) (abs_nonneg _) (by positivity)
            _ = (n : ℤ) * (M * K) := by simp
      _ = ((n * n * (M * M * K) : ℕ) : ℤ) := by push_cast; simp; ring
  rw [Int.abs_eq_natAbs] at key
  exact_mod_cast key

/-- **C bounds B** (skew `B₀`): if the C-matrix of a seed has entries `≤ M` and `B₀` has entries `≤ K`, its
exchange matrix has entries `≤ n² M² K`. -/
theorem inBox_exchange_of_inBox_cmat {B₀ : Mat n} (h : IsSkew B₀) {K M : ℕ} (hK : InBox K B₀)
    {ks : List (Fin n)} (hC : InBox M (seedOf B₀ ks).C) : InBox (n * n * (M * M * K)) (seedOf B₀ ks).B := by
  rw [exchange_eq_cmat h ks]
  exact inBox_conj hK hC

/-! ### The path form with C-matrices only -/

/-- **C-matrices of `B₀` are reached inside the box `g`**: every C-matrix `C` of `B₀` is reached by some word
along which all C-matrices have entries at most `g C`. -/
def CPathBoundedBy (B₀ : Mat n) (g : Mat n → ℕ) : Prop :=
  ∀ ks : List (Fin n), ∃ ks' : List (Fin n), (seedOf B₀ ks').C = (seedOf B₀ ks).C ∧
    ∀ i ≤ ks'.length, InBox (g (seedOf B₀ ks).C) (seedOf B₀ (ks'.take i)).C

/-- The box for the whole extended matrix obtained from a box `M` for the C-matrices. -/
def extBox (n K M : ℕ) : ℕ := max M (n * n * (M * M * K))

/-- **A C-path bound is a seed-path bound** (skew `B₀`, `K` bounds `B₀`). -/
theorem seedPathBounded_of_cPathBounded {B₀ : Mat n} (h : IsSkew B₀) {K : ℕ} (hK : InBox K B₀)
    {g : Mat n → ℕ} (hb : CPathBoundedBy B₀ g) :
    SeedPathBoundedBy B₀ fun _ C => extBox n K (g C) := by
  intro ks
  obtain ⟨ks', hC, hbox⟩ := hb ks
  refine ⟨ks', seedOf_eq_of_C_eq h hC, fun i hi => ⟨?_, ?_⟩⟩
  · exact inBox_mono (inBox_exchange_of_inBox_cmat h hK (hbox i hi)) (le_max_right _ _)
  · exact inBox_mono (hbox i hi) (le_max_left _ _)

/-- **A computable C-path bound makes C-matrix membership decidable** (skew `B₀`). -/
theorem computablePred_isCMat_of_cPathBounded {B₀ : Mat n} (h : IsSkew B₀) {g : Mat n → ℕ}
    (hg : Computable g) (hb : CPathBoundedBy B₀ g) : ComputablePred (IsCMat B₀) := by
  obtain ⟨K, hK⟩ := exists_inBox B₀
  have hext : Primrec (extBox n K) := by
    have h1 : Primrec fun M : ℕ => n * n * (M * M * K) :=
      Primrec.nat_mul.comp (Primrec.const (n * n))
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp Primrec.id Primrec.id) (Primrec.const K))
    exact (Primrec.nat_max.comp Primrec.id h1).of_eq fun _ => rfl
  have hg' : Computable₂ fun (_ : Mat n) (C : Mat n) => extBox n K (g C) :=
    hext.to_comp.comp (hg.comp Computable.snd)
  exact (computablePred_isCMat_iff h).2
    (computablePred_isPrincipalSeed_of_pathBounded hg' (seedPathBounded_of_cPathBounded h hK hb))

/-- **The path form of the C-matrix dichotomy, with C-matrices only.** If `B₀` is skew with undecidable mutation
class, its C-matrices are not both reached along words whose C-matrices stay in a computable box `g C` and
accompanied by a computable bound `f B` on the C-matrices realising each exchange matrix. -/
theorem cmatC_dichotomy_path {B₀ : Mat n} (h : IsSkew B₀)
    (hund : ¬ ComputablePred fun B : Mat n => MutEquiv B₀ B) :
    ¬ ((∃ g : Mat n → ℕ, Computable g ∧ CPathBoundedBy B₀ g) ∧
      ∃ f : Mat n → ℕ, Computable f ∧ CMatOnlyBoundedBy B₀ f) := by
  rintro ⟨⟨g, hg, hpb⟩, hf⟩
  exact (cmatC_dichotomy h hund).2 ⟨computablePred_isCMat_of_cPathBounded h hg hpb, hf⟩

end CMatDichotomy
