import QuiverMutation.AnyClass
import QuiverMutation.SmallSeed

/-!
# Proper cyclic orders (writeup §7: Theorem P, Corollary `Lambda`, Proposition `anyclass`)

Chordless cycles, winding numbers of linear orders [FN, Def 2.10], [Ne, (wind formula)], and
`Λ(B)`: the orders in which every chordless cycle has winding number `1` if it is forward
oriented, `-1` if backward oriented, `0` otherwise.

Two literature axioms:
* `neville_fn`: for a seed `t` of an acyclic `Q₀`, some linear order in which Neville's
  `U_t = (A_t - B_t)/2 = C_tᵀ U₀ C_t` is unitriangular lies in `Λ(B^t)` ([Ne, Lemma 5.8 and the
  proof of Thm 1.1]: the closure of such an order is totally proper; [FN, Cor 14.10]: chordless
  cycles of totally proper COQs have winding numbers `±1`/`0`);
* `fn_wiggle`: orders with equal winding numbers on all chordless cycles are related by rotations
  and exchanges of adjacent unjoined vertices ([FN, Thm 2.14], wiggle classes are determined by
  winding numbers, together with the fact that chordless cycles span `H₁`, as in [FN, proof of
  Thm 14.3]).

Proved from them: **Theorem P** (corollary form: every order making `U_t` unitriangular, in
particular every seed order, lies in `Λ(B^t)`), using that equal vertex-indexed companions give equal
winding numbers ([Ne, Lemma 4.7], proof); **Corollary `Lambda`**(1) and (2); and **Proposition
`anyclass`** for every order of `Λ(B)`.

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604.
[Ne] S. Neville, *Mutation-acyclic quivers are totally proper*, arXiv:2409.17832.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- A chordless cycle `w 0 - w 1 - ⋯ - w (ℓ-1) - w 0` (length `ℓ ≥ 3`) of the underlying graph. -/
structure IsChordlessCycle (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop where
  three : 3 ≤ ℓ
  inj : Function.Injective w
  adj : ∀ i, B (w i) (w (finRotate ℓ i)) ≠ 0
  chordless : ∀ i j, i ≠ j → j ≠ finRotate ℓ i → i ≠ finRotate ℓ j → B (w i) (w j) = 0

/-- Forward oriented: all arrows `w i → w (i+1)`. -/
def IsFwd (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop := ∀ i, 0 < B (w i) (w (finRotate ℓ i))

/-- Backward oriented: all arrows `w (i+1) → w i`. -/
def IsBwd (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Prop := ∀ i, B (w i) (w (finRotate ℓ i)) < 0

instance (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Decidable (IsFwd B w) := by
  unfold IsFwd; infer_instance

instance (B : Mat n) {ℓ : ℕ} (w : Fin ℓ → Fin n) : Decidable (IsBwd B w) := by
  unfold IsBwd; infer_instance

/-- The position of a vertex in the linear order `o` (position `a` holds vertex `o a`). -/
def opos (o : Equiv.Perm (Fin n)) (v : Fin n) : ℕ := (o.symm v).val

/-- The winding number of a cycle in a linear order [Ne, (eq:wind formula)]. -/
def wind (B : Mat n) (o : Equiv.Perm (Fin n)) {ℓ : ℕ} (w : Fin ℓ → Fin n) : ℤ :=
  ∑ i, ((if 0 < B (w i) (w (finRotate ℓ i)) ∧ opos o (w (finRotate ℓ i)) < opos o (w i) then 1 else 0) -
    (if B (w i) (w (finRotate ℓ i)) < 0 ∧ opos o (w i) < opos o (w (finRotate ℓ i)) then 1 else 0))

/-- `o ∈ Λ(B)`. -/
def InLambda (B : Mat n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    wind B o w = if IsFwd B w then 1 else if IsBwd B w then -1 else 0

/-- **Neville + Fomin–Neville** ([Ne, Lemma 5.8, proof of Thm 1.1], [FN, Cor 14.10]): for a seed
of an acyclic quiver, some order making `U_t = C_tᵀ U₀ C_t` unitriangular lies in `Λ(B^t)`. -/
axiom neville_fn {n : ℕ} (Q0 : Mat n) (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (ks : List (Fin n)) : ∃ o : Equiv.Perm (Fin n),
      (∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
        companionAt (seedOf Q0 ks).B o a b) ∧ InLambda (seedOf Q0 ks).B o

/-- **Fomin–Neville** ([FN, Thm 2.14] and `H₁` spanned by chordless cycles): linear orders with
equal winding numbers on all chordless cycles are related by rotations and exchanges of adjacent
unjoined vertices. -/
axiom fn_wiggle {m : ℕ} (B : Mat (m + 1)) (hB : IsSkew B) (o o' : Equiv.Perm (Fin (m + 1)))
    (h : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin (m + 1)), IsChordlessCycle B w → wind B o w = wind B o' w) :
    Relation.ReflTransGen OrderMove (relabel o B) (relabel o' B)

/-- Winding numbers depend only on the relative order of joined vertices. -/
lemma wind_congr {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : ∀ v w, B v w ≠ 0 → (opos o v < opos o w ↔ opos o' v < opos o' w)) {ℓ : ℕ}
    (w : Fin ℓ → Fin n) : wind B o w = wind B o' w := by
  unfold wind
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h0 : B (w i) (w (finRotate ℓ i)) = 0
  · simp only [h0, lt_irrefl, false_and, if_false]
  have hyx : B (w (finRotate ℓ i)) (w i) ≠ 0 := by rw [hB]; exact neg_ne_zero.2 h0
  simp only [h _ _ h0, h _ _ hyx]

/-- For joined vertices, `v` precedes `w` iff the vertex-indexed companion entry `u_vw` is nonzero. -/
lemma opos_lt_iff_companion {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {v w : Fin n}
    (hvw : B v w ≠ 0) : opos o v < opos o w ↔ companionAt B o (o.symm v) (o.symm w) ≠ 0 := by
  have hne : v ≠ w := by rintro rfl; have := hB v v; omega
  have hne' : o.symm v ≠ o.symm w := fun h => hne (o.symm.injective h)
  simp only [companionAt, companion, relabel_apply, Equiv.apply_symm_apply, if_neg hne', opos]
  constructor
  · intro h; rw [if_pos (Fin.lt_def.2 h)]; exact neg_ne_zero.2 hvw
  · intro h; by_contra h'
    rw [if_neg (fun h'' => h' (Fin.lt_def.1 h''))] at h; exact h rfl

/-- **[Ne, Lemma 4.7]** (winding-number form): orders with the same vertex-indexed companion have
the same winding numbers. -/
lemma wind_eq_of_companion {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (h : ∀ v w, companionAt B o (o.symm v) (o.symm w) = companionAt B o' (o'.symm v) (o'.symm w))
    {ℓ : ℕ} (w : Fin ℓ → Fin n) : wind B o w = wind B o' w := by
  refine wind_congr hB (fun v w hvw => ?_) w
  rw [opos_lt_iff_companion hB o hvw, opos_lt_iff_companion hB o' hvw, h]

/-- **Theorem P** (corollary form): every order in which `U_t = C_tᵀ U₀ C_t` is unitriangular, in
particular every seed order (Proposition `seedorder`(a)), lies in `Λ(B^t)`. -/
theorem thmP {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0) (ks : List (Fin n))
    {o : Equiv.Perm (Fin n)}
    (hgram : ∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec (o a)) ((seedOf Q0 ks).cvec (o b)) =
      companionAt (seedOf Q0 ks).B o a b) : InLambda (seedOf Q0 ks).B o := by
  obtain ⟨o', hgram', hin'⟩ := neville_fn Q0 hskew hup ks
  have hBt : IsSkew (seedOf Q0 ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
  have hv : ∀ (p : Equiv.Perm (Fin n)), (∀ a b, bil (companion Q0) ((seedOf Q0 ks).cvec (p a))
      ((seedOf Q0 ks).cvec (p b)) = companionAt (seedOf Q0 ks).B p a b) → ∀ v w,
      companionAt (seedOf Q0 ks).B p (p.symm v) (p.symm w) =
        bil (companion Q0) ((seedOf Q0 ks).cvec v) ((seedOf Q0 ks).cvec w) := by
    intro p hp v w
    have := hp (p.symm v) (p.symm w)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  intro ℓ w hw
  rw [← hin' ℓ w hw]
  exact wind_eq_of_companion hBt (fun v w => by rw [hv o hgram, hv o' hgram']) w

lemma isChordlessCycle_relabel {B : Mat n} (π : Equiv.Perm (Fin n)) {ℓ : ℕ} {w : Fin ℓ → Fin n}
    (hw : IsChordlessCycle B w) : IsChordlessCycle (relabel π B) (π.symm ∘ w) where
  three := hw.three
  inj := π.symm.injective.comp hw.inj
  adj i := by simp only [relabel_apply, Function.comp_apply, Equiv.apply_symm_apply]; exact hw.adj i
  chordless i j h1 h2 h3 := by
    simp only [relabel_apply, Function.comp_apply, Equiv.apply_symm_apply]
    exact hw.chordless i j h1 h2 h3

/-- `Λ` is compatible with relabelling. -/
lemma InLambda.of_relabel {B : Mat n} {π o : Equiv.Perm (Fin n)} (h : InLambda (relabel π B) o) :
    InLambda B (o.trans π) := by
  intro ℓ w hw
  have h1 := h ℓ (π.symm ∘ w) (isChordlessCycle_relabel π hw)
  have ew : wind B (o.trans π) w = wind (relabel π B) o (π.symm ∘ w) := by
    simp [wind, opos, relabel_apply, Equiv.symm_trans_apply]
  have ef : IsFwd (relabel π B) (π.symm ∘ w) ↔ IsFwd B w := by
    simp [IsFwd, relabel_apply]
  have eb : IsBwd (relabel π B) (π.symm ∘ w) ↔ IsBwd B w := by
    simp [IsBwd, relabel_apply]
  rw [ew, h1]
  simp only [ef, eb]

/-- **Corollary `Lambda`** (1): a mutation-acyclic quiver has `Λ(B) ≠ ∅`. -/
theorem lambda_nonempty {B : Mat n} (hB : IsSkew B) (h : MutationAcyclic B) :
    ∃ o : Equiv.Perm (Fin n), InLambda B o := by
  obtain ⟨Q0, ks, π, hQskew, hQup, hks, -⟩ := exists_acyclic_seed hB h
  obtain ⟨σ, hgram, -, -, -, -⟩ := seedOrder hQskew hQup ks
  have hP := thmP hQskew hQup ks hgram
  rw [seedOf_B, hks] at hP
  exact ⟨_, hP.of_relabel⟩

/-- **Corollary `Lambda`** (2): exchanging adjacent vertices that are not joined preserves `Λ`. -/
theorem InLambda.swap {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : InLambda B o)
    {a b : Fin n} (hab : b.val = a.val + 1) (h0 : B (o a) (o b) = 0) :
    InLambda B ((Equiv.swap a b).trans o) := by
  intro ℓ w hw
  rw [← h ℓ w hw]
  refine wind_congr hB (fun v x hvx => ?_) w
  simp only [opos, Equiv.symm_trans_apply, Equiv.symm_swap]
  have hpair : ¬ (o.symm v = a ∧ o.symm x = b) := by
    rintro ⟨h1, h2⟩; apply hvx; rw [← o.apply_symm_apply v, ← o.apply_symm_apply x, h1, h2]; exact h0
  have hpair' : ¬ (o.symm v = b ∧ o.symm x = a) := by
    rintro ⟨h1, h2⟩; apply hvx
    rw [← o.apply_symm_apply v, ← o.apply_symm_apply x, h1, h2, hB, h0, neg_zero]
  rw [← Fin.lt_def, ← Fin.lt_def]
  exact swap_lt_iff hab hpair hpair'

/-- For a seed of an acyclic `B`, every order of `Λ(B^t)` has transport data
(proof of Proposition `anyclass`). -/
theorem isTransport_of_inLambda {m : ℕ} {B : Mat (m + 1)} (hskew : IsSkew B)
    (hup : UpperLabelled B) (ks : List (Fin (m + 1))) (o : Equiv.Perm (Fin (m + 1)))
    (ho : InLambda (seedOf B ks).B o) :
    ∃ L' : Mat (m + 1), IsTransport B (companionAt (seedOf B ks).B o) L' := by
  obtain ⟨σ, hσ⟩ := isTransport_seedOrder hskew hup ks
  have hBt : IsSkew (seedOf B ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hskew
  have hgram : ∀ a b, bil (companion B) ((seedOf B ks).cvec (σ a)) ((seedOf B ks).cvec (σ b)) =
      companionAt (seedOf B ks).B σ a b := by
    intro a b
    have := congrFun (congrFun hσ.1 a) b
    rwa [transpose_colMat_mul_mul_apply] at this
  have hσP := thmP hskew hup ks hgram
  have hmoves := fn_wiggle (seedOf B ks).B hBt σ o (fun ℓ w hw => by rw [hσP ℓ w hw, ho ℓ w hw])
  exact transport_of_moves hskew hup (isSkew_relabel hBt σ) hσ hmoves

/-- Transport data for an order of `Λ(B')`, `B'` in the mutation class of an acyclic `B`. -/
theorem isTransport_of_inLambda' {m : ℕ} {B B' : Mat (m + 1)} (hskew : IsSkew B)
    (hup : UpperLabelled B) {ks : List (Fin (m + 1))} {π : Equiv.Perm (Fin (m + 1))}
    (hks : mutateSeq ks B = relabel π B') {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o) :
    ∃ L' : Mat (m + 1), IsTransport B (companionAt B' o) L' := by
  have ho1 : InLambda (seedOf B ks).B (o.trans π.symm) := by
    rw [seedOf_B, hks]
    exact InLambda.of_relabel (by rw [relabel_symm]; exact ho)
  obtain ⟨L', hL'⟩ := isTransport_of_inLambda hskew hup ks _ ho1
  refine ⟨L', ?_⟩
  have hU : companionAt (seedOf B ks).B (o.trans π.symm) = companionAt B' o := by
    rw [seedOf_B, hks]; simp only [companionAt, relabel_relabel]
    congr 2; ext x; simp
  rwa [hU] at hL'

/-- The descent at `ψ` for the companion `U` ends obtuse: it never runs forever, and every
terminal basis has a unitriangular Gram matrix with nonpositive entries above the diagonal in some
order (neither stuck nor with a zero height). -/
def DescOK {n : ℕ} (U : Mat n) (ψ : Fin n → ℝ) : Prop :=
  (∀ chain : ℕ → (Fin n → Vec n), chain 0 = (fun a => normPos ψ (simple a)) →
    ¬ ∀ k, DStep (U + Uᵀ) ψ (chain k) (chain (k + 1))) ∧
  ∀ Γ, Relation.ReflTransGen (DStep (U + Uᵀ) ψ) (fun a => normPos ψ (simple a)) Γ →
    (∀ Γ', ¬ DStep (U + Uᵀ) ψ Γ Γ') →
    ∃ σ : Equiv.Perm (Fin n), IsUnitri ((colMat (Γ ∘ σ))ᵀ * U * colMat (Γ ∘ σ)) ∧
      ∀ a b, a < b → ((colMat (Γ ∘ σ))ᵀ * U * colMat (Γ ∘ σ)) a b ≤ 0

lemma colMat_neg_comp {n : ℕ} (Γ : Fin n → Vec n) (σ : Equiv.Perm (Fin n)) :
    colMat ((fun i => -Γ i) ∘ σ) = -colMat (Γ ∘ σ) := by
  ext r c; simp [colMat]

lemma gram_neg {n : ℕ} (U C : Mat n) : (-C)ᵀ * U * (-C) = Cᵀ * U * C := by
  simp [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg]

namespace DerivedModel

variable {m : ℕ} {B : Mat (m + 1)} (D : DerivedModel B)

/-- **Proposition `anyclass`**: for a seed of a connected wild acyclic `B`, every order of
`Λ(B^t)` has transport data, so the descent there never runs forever for generic `u`. -/
theorem anyclass_lambda (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin (m + 1)) (ks : List (Fin (m + 1)))
    (o : Equiv.Perm (Fin (m + 1))) (ho : InLambda (seedOf B ks).B o) :
    ∃ L' : Mat (m + 1), IsTransport B (companionAt (seedOf B ks).B o) L' ∧
      ∀ (ψ : Fin (m + 1) → ℝ) (η u : ℝ), 0 < η → 0 < u → (∀ x, D.uT sd x ≠ u) →
        (∀ v : Vec (m + 1), ev ψ v = η * ev (phiU sd u) (L' *ᵥ v)) →
        ∀ chain : ℕ → (Fin (m + 1) → Vec (m + 1)), chain 0 = (fun a => normPos ψ (simple a)) →
          ¬ ∀ k, DStep (companionAt (seedOf B ks).B o + (companionAt (seedOf B ks).B o)ᵀ) ψ
            (chain k) (chain (k + 1)) := by
  obtain ⟨L', hL'⟩ := isTransport_of_inLambda hskew hup ks o ho
  refine ⟨L', hL', fun ψ η u hη hu hgen hψ => ?_⟩
  obtain ⟨hgram', hroots, hgenL⟩ := hL'
  exact (D.prop_descent hskew hup hconn hwild sd i0 hgram' (companion_isUnitri _) hroots hgenL
    hη hu hgen hψ).1

/-- The descent ends obtuse at a transported order, for generic `u` (both signs of `η`). -/
lemma descOK_of_transport (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin (m + 1)) {B' L : Mat (m + 1)}
    {o : Equiv.Perm (Fin (m + 1))} (hL : IsTransport B (companionAt B' o) L)
    {ψ : Fin (m + 1) → ℝ} {η u : ℝ} (hη : η ≠ 0) (hu : 0 < u)
    (hgen : ∀ x, D.uT sd x ≠ u) (hψ : ∀ v : Vec (m + 1), ev ψ v = η * ev (phiU sd u) (L *ᵥ v)) :
    DescOK (companionAt B' o) ψ := by
  obtain ⟨hgram, hroots, hgenL⟩ := hL
  have hUu : IsUnitri (companionAt B' o) := companion_isUnitri _
  set U := companionAt B' o
  rcases lt_or_gt_of_ne hη with hneg | hpos
  · have hψ' : ∀ v : Vec (m + 1), ev (-ψ) v = (-η) * ev (phiU sd u) (L *ᵥ v) := by
      intro v; rw [ev_neg_fun, hψ]; ring
    have hη' : 0 < -η := by linarith
    obtain ⟨hterm, hobt⟩ :=
      D.prop_descent hskew hup hconn hwild sd i0 hgram hUu hroots hgenL hη' hu hgen hψ'
    have hψe : ∀ a, ev ψ (simple a) ≠ 0 := by
      intro a; rw [hψ]
      exact mul_ne_zero hη (D.phiU_generic hskew hup hconn hwild sd hu i0 hgen _ (hroots a))
    have hΓ0 : (fun a => -normPos ψ (simple a)) = fun a => normPos (-ψ) (simple a) := by
      funext a
      unfold normPos
      rw [ev_neg_fun]
      rcases lt_or_gt_of_ne (hψe a) with h | h
      · rw [if_pos h, if_neg (by linarith), neg_neg]
      · rw [if_neg (by linarith), if_pos (by linarith)]
    refine ⟨fun chain h0 hchain => ?_, fun Γ hreach hΓterm => ?_⟩
    · refine hterm (fun k i => -chain k i) ?_ (fun k => dstep_neg (hchain k))
      rw [← hΓ0]; funext a; simp [h0]
    · have hreach' : Relation.ReflTransGen (DStep (U + Uᵀ) (-ψ))
          (fun a => normPos (-ψ) (simple a)) (fun i => -Γ i) := by
        rw [← hΓ0]
        clear hΓterm
        induction hreach with
        | refl => exact .refl
        | tail _ hstep ih => exact ih.tail (dstep_neg hstep)
      have hterm' : ∀ Γ', ¬ DStep (U + Uᵀ) (-ψ) (fun i => -Γ i) Γ' := by
        intro Γ' h
        have := dstep_neg h
        simp only [neg_neg] at this
        exact hΓterm _ this
      obtain ⟨σ, h1, h2, -⟩ := hobt _ hreach' hterm'
      rw [colMat_neg_comp, gram_neg] at h1 h2
      exact ⟨σ, h1, h2⟩
  · obtain ⟨hterm, hobt⟩ :=
      D.prop_descent hskew hup hconn hwild sd i0 hgram hUu hroots hgenL hpos hu hgen hψ
    refine ⟨hterm, fun Γ hreach hΓterm => ?_⟩
    obtain ⟨σ, h1, h2, -⟩ := hobt Γ hreach hΓterm
    exact ⟨σ, h1, h2⟩

end DerivedModel

open Classical in
/-- **Corollary `R2`** (one-class NO rule). Let `B'` be in the mutation class of a connected wild
acyclic `B`, and `o ∈ Λ(B')` arbitrary. Then the Coxeter matrix of `U(B', o)` has the
characteristic polynomial of `Φ_B` (so its spectral radius is `ρ`), and for eigenfunctionals `λ±`
normalized as in the algorithm, at most `n` positive values `s` make the descent at
`s λ₊ + s⁻¹ λ₋` fail to end obtuse. Contrapositive: `n + 1` bad values at one order of `Λ(B')`
show that `B'` is not mutation-acyclic. Theorem M is not used. -/
theorem corR2 {m : ℕ} {B B' : Mat (m + 1)} (hskew0 : IsSkew B) (hup0 : UpperLabelled B)
    (hconn0 : IsConnected B) (hwild0 : IsWild B) {ks : List (Fin (m + 1))}
    {π : Equiv.Perm (Fin (m + 1))} (hks : mutateSeq ks B = relabel π B')
    {o : Equiv.Perm (Fin (m + 1))} (ho : InLambda B' o) (sd0 : SpectralData B) :
    (reflProd (companionAt B' o + (companionAt B' o)ᵀ) simple).charpoly = (coxeter B).charpoly ∧
      ∀ (lp lm x0 : Fin (m + 1) → ℝ),
        (∀ x, lp ⬝ᵥ (toReal (reflProd (companionAt B' o + (companionAt B' o)ᵀ) simple) *ᵥ x) =
          sd0.ρ * (lp ⬝ᵥ x)) →
        (∀ x, lm ⬝ᵥ (toReal (reflProd (companionAt B' o + (companionAt B' o)ᵀ) simple) *ᵥ x) =
          sd0.ρ⁻¹ * (lm ⬝ᵥ x)) →
        (∀ z, (lp + lm) ⬝ᵥ z = chiR (companionAt B' o) x0 z) →
        0 < chiR (companionAt B' o) x0 x0 →
        ∀ S : Finset ℚ, (∀ s ∈ S, 0 < s) →
          (S.filter fun s : ℚ => ¬ DescOK (companionAt B' o) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm)).card
            ≤ m + 1 := by
  obtain ⟨L, hL⟩ := isTransport_of_inLambda' hskew0 hup0 hks ho
  obtain ⟨D⟩ := derivedModel_nonempty hskew0 hup0 hconn0 hwild0
  have hUunit : IsUnitri (companionAt B' o) := companion_isUnitri _
  have hgram := hL.1
  have hcox : coxeter B * L = L * reflProd (companionAt B' o + (companionAt B' o)ᵀ) simple := by
    have := coxeter_conj_of_gram (companion_isUnitri B) hUunit hgram
    show reflProd (cartan B) simple * _ = _
    rwa [cartan_eq_companion_add hskew0 hup0]
  have hdetL := det_isUnit_of_gram (companion_isUnitri _) hUunit hgram
  refine ⟨(charpoly_eq_of_conj hdetL hcox).symm, fun lp lm x0 hlp hlm hx0 hpos S hSpos => ?_⟩
  obtain ⟨κp, κm, hκ, hlp', hlm'⟩ :=
    D.transport hskew0 hup0 hconn0 hwild0 sd0 0 hgram hUunit hcox hlp hlm hx0 hpos
  have hκp : κp ≠ 0 := fun h => by rw [h, zero_mul] at hκ; exact lt_irrefl _ hκ
  set A := -κm / κp
  have hA : 0 < A := by
    simp only [A]; rw [div_pos_iff]
    rcases lt_or_gt_of_ne hκp with h | h
    · right; exact ⟨by nlinarith, h⟩
    · left; exact ⟨by nlinarith, h⟩
  have hgood : ∀ s ∈ S, (∀ x : ℤ × Fin (m + 1), D.uT sd0 x ≠ A / ((s : ℝ) ^ 2)) →
      DescOK (companionAt B' o) ((s : ℝ) • lp + (s : ℝ)⁻¹ • lm) := by
    intro s hsS hsgen
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hSpos s hsS
    obtain ⟨hu, hψ⟩ := DerivedModel.transport_axis sd0 hκ hlp' hlm' hs0
    have huA : -κm / (κp * (s : ℝ) ^ 2) = A / (s : ℝ) ^ 2 := by
      simp only [A]; field_simp
    rw [huA] at hu hψ
    refine D.descOK_of_transport hskew0 hup0 hconn0 hwild0 sd0 0 hL
      (mul_ne_zero hs0.ne' hκp) hu hsgen (fun v => ?_)
    rw [ev_eq_dotProduct, ev_eq_dotProduct, hψ, toReal_mulVec]
  classical
  refine le_trans (Finset.card_le_card ?_) (D.card_nongeneric_le hskew0 hup0 sd0 hA S hSpos)
  intro s hs
  simp only [Finset.mem_filter] at hs ⊢
  refine ⟨hs.1, ?_⟩
  by_contra hng
  push Not at hng
  exact hs.2 (hgood s hs.1 hng)

end QuiverMutation
