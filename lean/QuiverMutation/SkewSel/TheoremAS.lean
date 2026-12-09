import QuiverMutation.TheoremA
import QuiverMutation.SkewSel.CertificateS

/-!
# Constructing a certificate from triangular Gram data

A triangular Euler Gram matrix `G` with nonpositive upper entries gives an upper-labelled exchange
matrix by dividing the rows of `Gᵀ - G` by the corresponding diagonal weights. Candidate `c`-vectors
whose Gram matrix is the input companion give the exchange identity. Sorting them by sign preserves
triangularity because the `StOk` test forces the crossed pairs to have zero pairing.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d0 d : Fin n → ℤ} {B G : Mat n}

/-- Conditions for a triangular Gram matrix to be the Euler form of an upper-labelled matrix. -/
structure IsAcyclicGramS (d0 : Fin n → ℤ) (G : Mat n) : Prop where
  pos : ∀ a, 0 < d0 a
  lower : ∀ a b, b < a → G a b = 0
  diag : ∀ a, G a a = d0 a
  nonpos : ∀ a b, a < b → G a b ≤ 0
  dvd : ∀ a b, d0 a ∣ G b a - G a b

/-- Recover the exchange matrix by dividing each row of `Gᵀ - G` by its weight. -/
def quiverOfGramS (d0 : Fin n → ℤ) (G : Mat n) : Mat n := fun a b => (G b a - G a b) / d0 a

theorem om_quiverOfGramS (hG : IsAcyclicGramS d0 G) : Om d0 (quiverOfGramS d0 G) = Gᵀ - G := by
  ext a b
  exact Int.mul_ediv_cancel' (hG.dvd a b)

lemma quiverOfGram_isSymzS (hG : IsAcyclicGramS d0 G) : IsSymz d0 (quiverOfGramS d0 G) := by
  apply isSymz_of_skew hG.pos
  rw [om_quiverOfGramS hG]
  intro a b
  simp only [Matrix.sub_apply, transpose_apply]
  omega

lemma quiverOfGram_upperS (hG : IsAcyclicGramS d0 G) : UpperLabelled (quiverOfGramS d0 G) := by
  intro a b hab
  rw [quiverOfGramS, hG.lower b a hab, zero_sub]
  exact Int.ediv_nonneg (neg_nonneg.2 (hG.nonpos a b hab)) (hG.pos a).le

lemma companion_quiverOfGramS (hG : IsAcyclicGramS d0 G) : companionS d0 (quiverOfGramS d0 G) = G := by
  ext a b
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [companionS, if_neg (ne_of_lt hab), if_pos hab]
    rw [← Om_apply, om_quiverOfGramS hG, Matrix.sub_apply, transpose_apply, hG.lower b a hab,
      zero_sub, neg_neg]
  · rw [companionS_diag, hG.diag]
  · rw [companionS_lower d0 _ a b hba, hG.lower a b hba]

/-- Stable partition by a predicate, so each inversion crosses a negative index with a positive one. -/
private lemma exists_signOrderS (p : Fin n → Prop) [DecidablePred p] :
    ∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → p (τ b) → p (τ a)) ∧
      (∀ a b, a < b → τ b < τ a → p (τ a) ∧ ¬ p (τ b)) := by
  let key (a : Fin n) : ℕ := if p a then a.val else n + a.val
  have hinj : Function.Injective key := by
    intro a b hab
    apply Fin.ext
    have ha' := a.isLt
    have hb' := b.isLt
    by_cases ha : p a <;> by_cases hb : p b <;> simp only [key, ha, hb, if_true, if_false] at hab <;> omega
  obtain ⟨τ, hτ⟩ := exists_perm_lt_iff_of_injective key hinj
  refine ⟨τ, ?_, ?_⟩
  · intro a b hab hb
    by_contra ha
    have hk := (hτ a b).2 hab
    have hb' := (τ b).isLt
    simp only [key, ha, hb, if_true, if_false] at hk
    omega
  · intro a b hab hflip
    have hk := (hτ a b).2 hab
    have hflip' := Fin.lt_def.1 hflip
    have hb' := (τ b).isLt
    by_cases ha : p (τ a)
    · refine ⟨ha, fun hb => ?_⟩
      simp only [key, if_pos ha, if_pos hb] at hk
      exact (not_lt_of_gt hflip') hk
    · exfalso
      by_cases hb : p (τ b) <;> simp only [key, ha, hb, if_true, if_false] at hk <;> omega

/-- **Theorem A, Gram form with real roots** (the writeup's soundness theorem). A family of real
roots whose Euler Gram matrix is the input companion gives a valid certificate when `StOk` holds. -/
theorem theoremA_coreS (hB : IsSymz d B) (σ : Equiv.Perm (Fin n)) (hG : IsAcyclicGramS d0 G)
    (r : Fin n → Vec n) (hgram : ∀ a b, bil G (r a) (r b) = companionAtS d B σ a b)
    (hroots : ∀ a, IsRealRoot (cartan (quiverOfGramS d0 G)) (r a))
    (hst : StOk (companionAtS d B σ) (fun a => if Nonneg (r a) then 1 else -1)) :
    ∃ τ : Equiv.Perm (Fin n), (CertificateS.mk (quiverOfGramS d0 G) (r ∘ τ) (τ.trans σ)).Valid d0 d B := by
  let U := companionAtS d B σ
  let B0 := quiverOfGramS d0 G
  have hsym : IsSymz d0 B0 := quiverOfGram_isSymzS hG
  have hup : UpperLabelled B0 := quiverOfGram_upperS hG
  have hUlow (a b : Fin n) (hba : b < a) : U a b = 0 := companionS_lower _ _ a b hba
  have hUdiag (a : Fin n) : U a a = d (σ a) := companionS_diag _ _ a
  have hE (a b : Fin n) : bil (companionS d0 B0) (r a) (r b) = U a b := by
    rw [companion_quiverOfGramS hG]
    exact hgram a b
  have hsymForm (a b : Fin n) : bil (symz d0 B0) (r a) (r b) = U a b + U b a := by
    rw [bil_symz_addS hsym hup, hE, hE]
  have hneSign (a : Fin n) (hn : Nonpos (r a)) : ¬ Nonneg (r a) :=
    fun hp => (realRoot_nonneg_xorS hsym (hroots a)).2 ⟨hp, hn⟩
  have hstPair {a b : Fin n} (hab : a < b) (hss : SameSign (r a) (r b)) : U a b ≤ 0 := by
    apply (hst a b hab).1
    rcases hss with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [ha, hb]
    · simp [hneSign a ha, hneSign b hb]
  have hob (a b : Fin n) (hab : a ≠ b) (hss : SameSign (r a) (r b)) :
      bil (symz d0 B0) (r a) (r b) ≤ 0 := by
    rw [hsymForm]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [hUlow b a h, add_zero]
      exact hstPair h hss
    · rw [hUlow a b h, zero_add]
      exact hstPair h (hss.imp And.symm And.symm)
  have hsσ : IsSymz (d ∘ σ) (relabel σ B) :=
    ⟨fun a => hB.pos (σ a), fun a b => hB.2 (σ a) (σ b)⟩
  have hUex : Uᵀ - U = Om (d ∘ σ) (relabel σ B) := transpose_sub_companionS hsσ
  have hex (a b : Fin n) : Om d B (σ a) (σ b) = bil (Om d0 B0) (r a) (r b) := by
    have hab := congrFun (congrFun hUex a) b
    change U b a - U a b = Om d B (σ a) (σ b) at hab
    rw [← hab, ← transpose_sub_companionS hsym]
    have hsub : bil ((companionS d0 B0)ᵀ - companionS d0 B0) (r a) (r b) =
        bil (companionS d0 B0)ᵀ (r a) (r b) - bil (companionS d0 B0) (r a) (r b) := by
      simp only [bil, sub_mulVec, dotProduct_sub]
    rw [hsub, bil_transposeS, hE, hE]
  obtain ⟨τ, hpos, hcross⟩ := exists_signOrderS (fun a => Nonneg (r a))
  refine ⟨τ, hsym, hup, fun a => hroots (τ a), fun a b hab => hob (τ a) (τ b) (τ.injective.ne hab),
    ?_, ?_, ?_, fun a b => hex (τ a) (τ b)⟩
  · rintro a b hab ⟨ha, hb⟩
    exact hneSign (τ a) ha (hpos a b hab hb)
  · intro a b hba
    change bil (companionS d0 B0) (r (τ a)) (r (τ b)) = 0
    rw [hE]
    rcases lt_trichotomy (τ b) (τ a) with h | h | h
    · exact hUlow (τ a) (τ b) h
    · exact ((ne_of_lt hba) (τ.injective h)).elim
    · obtain ⟨hp, hn⟩ := hcross b a hba h
      exact (hst (τ a) (τ b) h).2 (by simp [hn]) (by simp [hp])
  · intro a
    change bil (companionS d0 B0) (r (τ a)) (r (τ a)) = d (σ (τ a))
    rw [hE, hUdiag]

/-- Coordinates of columns of an Euler-form isometry give the Gram identity needed by
`theoremA_coreS`. In particular this applies to translates by a power of the Coxeter element. -/
theorem theoremA_from_coordinatesS (hB : IsSymz d B) (σ : Equiv.Perm (Fin n)) (P M : Mat n)
    (hM : Mᵀ * companionAtS d B σ * M = companionAtS d B σ)
    (hG : IsAcyclicGramS d0 (Pᵀ * companionAtS d B σ * P))
    (g : ℤ) (hg : g = 1 ∨ g = -1) (r : Fin n → Vec n)
    (hr : ∀ a, P *ᵥ r a = g • (M *ᵥ simple a))
    (hroots : ∀ a, IsRealRoot (cartan (quiverOfGramS d0 (Pᵀ * companionAtS d B σ * P))) (r a))
    (hst : StOk (companionAtS d B σ) (fun a => if Nonneg (r a) then 1 else -1)) :
    ∃ τ : Equiv.Perm (Fin n),
      (CertificateS.mk (quiverOfGramS d0 (Pᵀ * companionAtS d B σ * P)) (r ∘ τ) (τ.trans σ)).Valid d0 d B := by
  refine theoremA_coreS hB σ hG r (fun a b => ?_) hroots hst
  rw [← bil_mulVec_mulVec, hr a, hr b]
  have hsign (x y : Vec n) : bil (companionAtS d B σ) (g • x) (g • y) = bil (companionAtS d B σ) x y := by
    rcases hg with rfl | rfl
    · simp only [one_smul]
    · simp [bil, mulVec_neg]
  rw [hsign, bil_mulVec_mulVec, hM, Skew.bil_simple_simple]

end QuiverMutation.SkewSel
