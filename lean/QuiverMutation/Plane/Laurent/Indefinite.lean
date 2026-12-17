import QuiverMutation.Plane.Laurent.Order
/-! The direct order trial. Soundness uses only the reconstructed frame,
not the correctness of the order choice on arbitrary inputs. -/
namespace QuiverMutation.Plane.Laurent
open Matrix Dyadic Frames
variable {n m : ℕ} {Q B U L : Mat n} {σ : Equiv.Perm (Fin n)}

def anchorSigns (U : Mat n) (a i : Fin n) := sgnR U (kernelPoly U i a)

lemma anchor_spec (hq : Base Q) (sd : SpectralData Q) (ht : IsUnitri U)
    (hg : Lᵀ * companion Q * L = U) (root : ∀ i, IsRealRoot (cartan Q) (L *ᵥ simple i)) (a : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ i, anchorSigns U a i = SignType.sign (c * ev (ellP sd) (L *ᵥ simple i)) := by
  refine ⟨residue sd * ev (qF sd) (L *ᵥ simple a),
    mul_ne_zero (residue_pos hq.sk hq.up hq.co hq.wi sd).ne'
      (pq_ne_zero hq.sk hq.up hq.co hq.wi sd (root a)).2,fun i => ?_⟩
  rw [anchorSigns,sgnR_eq hq.sk hq.up sd hg ht,eval_kernelPoly,
    kernel_transport hq.sk hq.up hq.co hq.wi sd hg ht,pF,ev_neg_fun];congr 1;ring

lemma sign_back {a : ℝ} (ha : a ≠ 0) {s : Fin n → SignType} {x : Fin n → ℝ}
    (ne : ∀ i, x i ≠ 0) (e : ∀ i, s i = SignType.sign (a * x i))
    (h : E2E.A.lamTest U s = true) : ∃ g : ℤ, (g = 1 ∨ g = -1) ∧ StOk U (fun i => g * sgnZ (x i)) := by
  simp only [E2E.A.lamTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  have eq (i) : E2E.A.sgnOf (s i) = sgnZ a * sgnZ (x i) := by
    rw [E2E.A.sgnOf_eq (e i) (h.1 i),sgnZ_mul ha (ne i)]
  rcases h.2 with h|h
  · exact ⟨_,sgnZ_pm a,by simpa only [eq] using h⟩
  · exact ⟨-sgnZ a,by rcases sgnZ_pm a with e|e <;> rw [e] <;> norm_num,
      by simpa only [eq,neg_mul] using h⟩

/-- `char` has trailing zeroes, so compare coefficient by coefficient up
to the longer list's length. -/
def matchesP (f g : Poly) : Bool :=
  (List.range (max f.length g.length)).all fun i => f.getD i 0 == g.getD i 0

lemma matches_of {f g : Poly} (h : Exact.realPoly f = Exact.realPoly g) : matchesP f g = true := by
  apply List.all_eq_true.mpr;intro i _;rw [beq_iff_eq]
  have e := congrArg (fun p => Polynomial.coeff p i) h
  simp only [Exact.realPoly,Polynomial.coeff_map,LP.coeff_toPoly,Int.coe_castRingHom] at e
  exact_mod_cast e

def runOrder (B : Mat (m+1)) (o : Equiv.Perm (Fin (m+1))) (a : Fin (m+1)) : Bool :=
  let U := companionAt B o
  let J := box (m+1) (maxAbs B)
  matchesP (char B) (charL U) && rootCert U && (sgnR U (derivL (charL U)) != 0) &&
    E2E.A.lamTest U (anchorSigns U a) &&
    match reduce U (oracle U a) J (levels U a J) with
    | none => false
    | some V => isConnectedB (V+Vᵀ)

def indefinite (B : Mat (m+1)) (r a : Fin (m+1)) : Bool :=
  match orderP B r with
  | none => false
  | some o => runOrder B o a

section Positive
variable {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

theorem runOrder_sound (hb : IsSkew B) {a : Fin (m+1)} (h : runOrder B o a = true) : MutationAcyclic B := by
  simp only [runOrder,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨_,hr⟩,_⟩,hl⟩,h⟩ := h
  split at h
  · cases h
  · rename_i V hv
    have ht : IsUnitri (companionAt B o) := companion_isUnitri _
    obtain ⟨hu,hob,M,hgram,roots⟩ := reduce_sound ht hv
    let Q := quiverOfGram V
    have hs : IsSkew Q := quiverOfGram_isSkew _
    have hup : UpperLabelled Q := quiverOfGram_upper hob
    have hg : Mᵀ * companion Q * M = companionAt B o := by
      unfold Q; rw [companion_quiverOfGram' hu];exact hgram
    have hroots : ∀ i, IsRealRoot (cartan Q) (M *ᵥ simple i) := by
      unfold Q;rw [cartan_quiverOfGram hu hob];exact roots
    have hc : IsConnected Q := isConnected_of_sym hu h
    obtain ⟨t,ht1,htr⟩ := rootCert_sound hr
    have hw := isWild_of_root (det_isUnit_of_gram (companion_isUnitri Q) ht hg)
      (coxP hs hup hg ht) ht1 htr
    obtain ⟨sd⟩ := spectralData_nonempty hs hup hc hw
    obtain ⟨c,nz,sg⟩ := anchor_spec ⟨hs,hup,hc,hw⟩ sd ht hg hroots a
    obtain ⟨g,pm,st⟩ := sign_back nz (fun i => ellP_ne_zero_of_realRoot_cls hs hup hc hw sd (hroots i)) sg hl
    exact two_test_mutationAcyclic hs hup hc hw sd hb ⟨hg,hroots⟩ pm st

lemma runOrder_complete (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) {sd : SpectralData Q}
    (p : Passing B Q sd o L) (a : Fin (m+1)) : runOrder B o a = true := by
  have ht : IsUnitri (companionAt B o) := companion_isUnitri _
  have hc : matchesP (char B) (charL (companionAt B o)) = true := by
    apply matches_of;rw [characteristic hb conn p.compat,charL,realPoly_berk]
  obtain ⟨c,nz,sg⟩ := anchor_spec hq sd ht p.tr.1 p.tr.2.1 a
  have hl := lamTest_of nz (fun i => ellP_ne_zero_of_realRoot_cls hq.sk hq.up hq.co hq.wi sd (p.tr.2.1 i)) sg p.st
  have hd : sgnR (companionAt B o) (derivL (charL (companionAt B o))) ≠ 0 := by
    rw [sgnR_eq hq.sk hq.up sd p.tr.1 ht,←eval_realPoly,realPoly_derivL]
    exact sign_ne_zero.mpr (deriv_ne hq.sk hq.up sd p.tr.1 ht)
  obtain ⟨V,hr,hn⟩ := reduce_complete hb conn hq.sk hq.up hq.co hq.wi sd p.tr a
  simp only [runOrder,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨⟨hc,rootCert_pos hq.sk hq.up sd p.tr.1 ht⟩,hd⟩,hl⟩,by rw [hr];exact hn⟩

theorem indefinite_sound (hb : IsSkew B) {r a : Fin (m+1)} (h : indefinite B r a = true) : MutationAcyclic B := by
  unfold indefinite at h;split at h
  · cases h
  · exact runOrder_sound hb h

theorem indefinite_complete (hb : IsSkew B) (conn : IsConnected B) (hq : Base Q) (sd : SpectralData Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (he : mutateSeq ks Q = relabel π B)
    (r a : Fin (m+1)) : indefinite B r a = true := by
  obtain ⟨o,h,L,p⟩ := order_complete hb conn hq sd he r
  rw [indefinite,h];exact runOrder_complete hb conn hq p a
end Positive
end QuiverMutation.Plane.Laurent
