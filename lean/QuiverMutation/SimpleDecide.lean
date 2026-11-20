import QuiverMutation.SimpleCert
import QuiverMutation.DecideExp

/-!
# The decision procedure of `writeup/simple-decidability.tex`

`decideSimple B` searches the quivers reached from `B` inside the box `max(β, 2)` for a certificate
with entries at most `max(Xall n β, 2)`, where `Xall n β` is the maximum of the bounds `X(Q, U)` of
Proposition 5.8 (`XQUQ`, `SimpleCert.lean`) over the orders of all quivers with at most `n` vertices
and weights `≤ β`, and over the candidate acyclic quivers `Q`.

* `decideSimple_iff`: `decideSimple B = true ↔ MutationAcyclic B` (axiom: `speyerThomas`).

Differences from Algorithm 1 of the note: disconnected quivers are handled by glueing certificates
of the components (as in `decideMA'`) instead of a recursion, and the candidates `Q` are the upper
labelled skew-symmetric matrices with entries `≤ wT n β = n + n(1+β)^n` (a closed-form consequence
of the trace bound) instead of those with `∑ Q_ij² ≤ T_σ`. Neither change affects correctness.

`decideSimple` is `noncomputable`: the bound is a real number defined from the spectral data. Its
computability (Proposition 6.1 of the note: everything is an algebraic number) is not formalized.
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Axis quivers exist in every wild class -/

/-- `Q` is an axis quiver for the spectral data `sd` and the point `u`. -/
def IsAxisAt {Q : Mat n} (sd : SpectralData Q) (u : ℝ) : Prop :=
  0 < u ∧ ∀ k, 0 < ev (phiU sd u) (simple k)

/-- **Proposition 5.6 with Lemma 5.4**: a connected wild acyclic quiver is mutation equivalent to
an axis quiver. -/
theorem exists_axis {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) :
    ∃ (Q1 : Mat n) (sd1 : SpectralData Q1) (u : ℝ), IsSkew Q1 ∧ UpperLabelled Q1 ∧
      IsConnected Q1 ∧ IsWild Q1 ∧ MutEquiv Q1 Q0 ∧ IsAxisAt sd1 u := by
  obtain ⟨sd0⟩ := spectralData_nonempty hskew hup hconn hwild
  obtain ⟨Q1, sd1, hQskew, hQup, hQconn, hQwild, -, hmut, hwin⟩ :=
    slopeRef_exists' hskew hup hconn hwild sd0
  obtain ⟨u1, hu1, hgen, hlev⟩ := axis_of_window hQskew hQup sd1 hwin
  exact ⟨Q1, sd1, u1, hQskew, hQup, hQconn, hQwild, hmut, hu1,
    fun k => phi_simple_pos hQskew hQup hQconn hQwild sd1 hgen hlev k⟩

/-! ### The bound -/

open Classical in
/-- `X(Q, U)` with spectral data and an axis point chosen once and for all; `0` if `Q` is not an
axis quiver. -/
noncomputable def XQUQ (Q U : Mat n) : ℝ :=
  if h : ∃ (sd : SpectralData Q) (u : ℝ), IsAxisAt sd u then
    XQU (Classical.choose h) (Classical.choose (Classical.choose_spec h)) U
  else 0

/-- The candidate acyclic quivers: upper labelled, with weights `≤ wT n β`. -/
def candQ (n β : ℕ) : Finset (Mat n) :=
  (matBox n (wT n β)).filter fun Q => IsSkew Q ∧ UpperLabelled Q

/-- **The bound `X(B)`** for a quiver with weights `≤ β`. -/
noncomputable def Xconn (β : ℕ) (B : Mat n) : ℕ :=
  max (wT n β) (Finset.univ.sup fun σ : Equiv.Perm (Fin n) =>
    (candQ n β).sup fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊)

/-- The maximum of `X(B')` over all quivers with at most `n` vertices and weights `≤ β`. -/
noncomputable def Xall (n β : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup fun k => (matBox k β).sup fun B' => Xconn β B'

lemma Xconn_le_Xall {β : ℕ} {B : Mat n} (hβ : ∀ i j, |B i j| ≤ β) : Xconn β B ≤ Xall n β := by
  have h1 : Xconn β B ≤ (matBox n β).sup fun B' => Xconn β B' :=
    Finset.le_sup (f := fun B' => Xconn β B') (mem_matBox.2 hβ)
  exact h1.trans (Finset.le_sup (f := fun k => (matBox k β).sup fun B' => Xconn β B')
    (Finset.mem_range.2 (Nat.lt_succ_self n)))

lemma Xall_mono {k : ℕ} (h : k ≤ n) (β : ℕ) : Xall k β ≤ Xall n β :=
  Finset.sup_mono (Finset.range_subset_range.2 (by omega))

/-! ### Small seed data from the bound -/

/-- A wild component: a certificate for `B` itself with entries `≤ Xall n β`. -/
theorem smallData_wild {B Q0 : Mat n} (hB : IsSkew B) (hQskew : IsSkew Q0) (hQup : UpperLabelled Q0)
    (hQconn : IsConnected Q0) (hQwild : IsWild Q0) (hmut : MutEquiv Q0 B) {β : ℕ}
    (hβ : ∀ i j, |B i j| ≤ β) : SmallData (Xall n β) B := by
  obtain ⟨Q1, sd1, u1, hQ1skew, hQ1up, hQ1conn, hQ1wild, hmut1, hax⟩ :=
    exists_axis hQskew hQup hQconn hQwild
  have hex : ∃ (sd : SpectralData Q1) (u : ℝ), IsAxisAt sd u := ⟨sd1, u1, hax⟩
  set sd' := Classical.choose hex
  set u' := Classical.choose (Classical.choose_spec hex)
  have hax' : IsAxisAt sd' u' := Classical.choose_spec (Classical.choose_spec hex)
  obtain ⟨σ, c, hcv, hB0, hT, -, hr⟩ := small_cert_axis hQ1skew hQ1up hQ1conn hQ1wild sd' hax'.1
    hax'.2 (hmut1.trans hmut) hB hβ
  have hX : XQU sd' u' (companionAt B σ) = XQUQ Q1 (companionAt B σ) := by
    unfold XQUQ; rw [dif_pos hex]
  have hcand : Q1 ∈ candQ n β :=
    Finset.mem_filter.2 ⟨mem_matBox.2 hT, hQ1skew, hQ1up⟩
  have hceil : ⌈XQUQ Q1 (companionAt B σ)⌉₊ ≤ Xall n β := by
    have h1 : ⌈XQUQ Q1 (companionAt B σ)⌉₊ ≤
        (candQ n β).sup fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊ :=
      Finset.le_sup (f := fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊) hcand
    have h2 : ((candQ n β).sup fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊) ≤
        Finset.univ.sup fun σ : Equiv.Perm (Fin n) =>
          (candQ n β).sup fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊ :=
      Finset.le_sup (f := fun σ : Equiv.Perm (Fin n) =>
        (candQ n β).sup fun Q => ⌈XQUQ Q (companionAt B σ)⌉₊) (Finset.mem_univ σ)
    exact h1.trans (h2.trans ((le_max_right _ _).trans (Xconn_le_Xall hβ)))
  have hwT : wT n β ≤ Xall n β := (le_max_left _ _).trans (Xconn_le_Xall hβ)
  obtain ⟨ks', π', hks', hC⟩ := hcv.exists_seed_C
  refine ⟨c.B0, ks', π', hcv.skew, hcv.upper, fun i j => ?_, hks', fun i j => ?_⟩
  · rw [hB0]; exact (hT i j).trans (by exact_mod_cast hwT)
  · obtain ⟨a, ha⟩ := hC i j
    rw [ha]
    have h1 : (|c.r a i| : ℝ) ≤ ⌈XQUQ Q1 (companionAt B σ)⌉₊ :=
      (hr a i).trans (by rw [hX]; exact Nat.le_ceil _)
    have h2 : (|c.r a i| : ℝ) ≤ Xall n β := h1.trans (by exact_mod_cast hceil)
    exact_mod_cast h2

/-- **Small seeds after mutations inside the box**, with the bound of the note: finite and affine
components are mutated to acyclic quivers, wild components keep a certificate with entries
`≤ Xall n β`. -/
theorem smallSeedS (n : ℕ) (B : Mat n) (hB : IsSkew B) (h : MutationAcyclic B) (β : ℕ)
    (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ M, BoxReach (max β 2) B M ∧ SmallData (max (Xall n β) 2) M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hbox : B ∈ matBox n (max β 2) :=
    mem_matBox.2 fun i j => (hβ i j).trans (by exact_mod_cast le_max_left β 2)
  by_cases hc : IsConnected B
  · obtain ⟨Q0, ks, π, hQskew, hQup, hks, ks0, σ0, hmut⟩ := exists_acyclic_seed hB h
    have hQconn : IsConnected Q0 := isConnected_of_mutateSeq_eq hc hmut
    by_cases hpsd : IsPSD (cartan Q0)
    · -- finite or affine type: mutate to the acyclic quiver inside the box
      have hall : ∀ l : List (Fin n), mutateSeq l B ∈ matBox n (max β 2) := by
        intro l
        have hB' : B = relabel π.symm (mutateSeq ks Q0) := by rw [hks, relabel_symm]
        rw [hB', ← relabel_mutateSeq, ← mutateSeq_append]
        refine relabel_mem_matBox _ (mem_matBox.2 fun i j => ?_)
        exact (weights_le_two_of_psd hQskew hQup hpsd _ i j).trans
          (by exact_mod_cast le_max_right β 2)
      refine ⟨mutateSeq ks0 B, BoxReach.of_all hall ks0, Q0, [], σ0.symm, hQskew, hQup,
        fun i j => ?_, ?_, fun i j => ?_⟩
      · have := weights_le_two_of_psd hQskew hQup hpsd [] i j
        exact this.trans (by exact_mod_cast le_max_right (Xall n β) 2)
      · rw [hmut, relabel_symm]; rfl
      · have h1 : |(1 : Mat n) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
        exact h1.trans (by exact_mod_cast (show 1 ≤ max (Xall n β) 2 by omega))
    · -- wild: a certificate for `B` itself
      have hw : IsWild Q0 := isWild_of_not_psd Q0 hQskew hQup hQconn hpsd
      exact ⟨B, .refl hbox, smallData_mono
        (smallData_wild hB hQskew hQup hQconn hw ⟨ks, π, hks⟩ hβ) (le_max_left _ _)⟩
  · obtain ⟨k, m, hkm, hk, hm, π, hsplit⟩ := disconnected_split hc
    subst hkm
    have hB' : IsSkew (relabel π B) := isSkew_relabel hB π
    have hglue := eq_glue_of_split hB' hsplit
    set B1 : Mat k := fun a b => relabel π B (Fin.castAdd m a) (Fin.castAdd m b)
    set B2 : Mat m := fun a b => relabel π B (Fin.natAdd k a) (Fin.natAdd k b)
    have hB1 : IsSkew B1 := fun a b => hB' _ _
    have hB2 : IsSkew B2 := fun a b => hB' _ _
    have hMA := mutationAcyclic_relabel h π
    rw [hglue] at hMA
    obtain ⟨hMA1, hMA2⟩ := mutationAcyclic_glue hB1 hB2 hMA
    obtain ⟨M1, r1, d1⟩ := ih k (by omega) B1 hB1 hMA1 (fun a b => hβ _ _)
    obtain ⟨M2, r2, d2⟩ := ih m (by omega) B2 hB2 hMA2 (fun a b => hβ _ _)
    have r : BoxReach (max β 2) (relabel π B) (glue M1 M2) := by
      rw [hglue]; exact (r1.glue_left r2.start).trans (r2.glue_right r1.mem)
    refine ⟨relabel π.symm (glue M1 M2), ?_, ?_⟩
    · have := r.relabel_both π.symm
      rwa [relabel_symm] at this
    · exact smallData_relabel _ (smallData_glue
        (smallData_mono d1 (max_le_max (Xall_mono (by omega) β) le_rfl))
        (smallData_mono d2 (max_le_max (Xall_mono (by omega) β) le_rfl)))

/-! ### The decision procedure -/

/-- **The decision procedure of the note**: some quiver reached inside the box `max(β, 2)` has a
certificate with entries `≤ max(Xall n β, 2)`. -/
noncomputable def decideSimple (B : Mat n) : Bool :=
  decide (∃ M ∈ reach (max (maxAbs B) 2) B,
    certSearch (max (Xall n (maxAbs B)) 2) M = true)

/-- **Theorem 1.1 of `writeup/simple-decidability.tex` (correctness).** For skew-symmetric `B`,
`decideSimple B = true` if and only if `B` is mutation-acyclic. -/
theorem decideSimple_iff {B : Mat n} (hB : IsSkew B) :
    decideSimple B = true ↔ MutationAcyclic B := by
  simp only [decideSimple, decide_eq_true_eq]
  constructor
  · rintro ⟨M, hM, hc⟩
    obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
    obtain ⟨ks, hks⟩ := mutationAcyclic_of_certSearch hc
    exact ⟨l ++ ks, by rwa [mutateSeq_append]⟩
  · intro h
    obtain ⟨M, hr, hd⟩ := smallSeedS n B hB h (maxAbs B) (abs_le_maxAbs B)
    exact ⟨M, mem_reach hr, certSearch_of_smallData hd⟩

end QuiverMutation
