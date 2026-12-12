import QuiverMutation.CompMA.MA
import QuiverMutation.RelCert

/-!
# Mutation equivalence with a mutation-acyclic quiver is primitive recursive

Mathlib's `PrimrecPred` / `ComputablePred` on pairs `(B₁, B₂)` of `Mat n` (encoding `Primcodable.finArrow`).

The decider is `decideME` of `RelCert.lean` (`decideME_iff`, Speyer–Thomas, no Caldero–Keller), with the
certificate of `B₁` replaced by a certificate of a quiver reached from `B₁` (as in `maSearch`, `CompMA/MA.lean`),
written as a bounded search with explicit numeric bounds (`s₁ = matSize B₁`, `s₂ = matSize B₂`):

* a word `l₁` of length `≤ Rb n s₁` and a certificate `(B⁰, r₁, σ₁)` with entries `≤ Xb n s₁` of `mutateSeq l₁ B₁`;
* a word `l₂` of length `≤ Rb n s₂` such that `mutateSeq l₂ B₂` has a certificate with entries `≤ Xb n s₂`
  whose acyclic quiver is obtained from `B⁰` by at most `n²` reflections at sinks and sources (`relSearchP`, the
  proposition behind `relSearch`).

`mutationAcyclic_mutEquiv_iff_meSearch`: for skew `B₁`, `MutationAcyclic B₁ ∧ MutEquiv B₁ B₂ ↔ meSearch B₁ B₂`.
The completeness direction uses `relSeed` (`RelCert.lean`) for the acyclic quiver `B⁰`.

* **`primrecPred_mutEquiv_mutationAcyclic`**, **`computablePred_mutEquiv_mutationAcyclic`**:
  `fun p : Mat n × Mat n => IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2`.
-/

namespace CompMA

open QuiverMutation Tang KDesc CMatDichotomy Matrix

variable {n : ℕ} {α : Type*} [Primcodable α]

/-! ### Reflection paths -/

theorem primrecPred_isSinkOrSource {B : α → Mat n} (hB : Primrec B) (k : Fin n) :
    PrimrecPred fun a => IsSinkOrSource (B a) k :=
  ((primrecPred_forall_fintype fun j => primrecPred_int_le (Primrec.const 0) (primrec_entry hB k j)).or
    (primrecPred_forall_fintype fun j => primrecPred_int_le (primrec_entry hB k j) (Primrec.const 0))).of_eq
      fun _ => Iff.rfl

theorem primrec_reflPathOK (ks : List (Fin n)) :
    ∀ {B : α → Mat n}, Primrec B → Primrec fun a => reflPathOK (B a) ks := by
  induction ks with
  | nil => intro B _; exact (Primrec.const true).of_eq fun _ => rfl
  | cons k ks ih =>
    intro B hB
    exact (Primrec.and.comp (primrecPred_isSinkOrSource hB k).decide
      (ih ((primrec_mutate n).comp (Primrec.const k) hB))).of_eq fun _ => rfl

/-! ### The relative certificate search -/

/-- The proposition decided by `relSearch`, with the box given as the list `boxList n X`. -/
def relSearchP (X L : ℕ) (Q M : Mat n) : Prop :=
  ∃ k : Fin (L + 1), ∃ f : Fin k.val → Fin n, ∃ π : Equiv.Perm (Fin n),
    reflPathOK Q (List.ofFn f) = true ∧ ∃ r ∈ boxList n X, ∃ σ : Equiv.Perm (Fin n),
      (Certificate.mk (relabel π (mutateSeq (List.ofFn f) Q)) r σ).check M = true

lemma relSearch_iff {X L : ℕ} {Q M : Mat n} : relSearch X L Q M = true ↔ relSearchP X L Q M := by
  simp only [relSearch, decide_eq_true_eq, relSearchP]
  refine exists_congr fun k => exists_congr fun f => exists_congr fun π => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨r, hr, h⟩; exact ⟨r, mem_matBox_iff_mem_boxList.1 hr, h⟩
  · rintro ⟨r, hr, h⟩; exact ⟨r, mem_matBox_iff_mem_boxList.2 hr, h⟩

lemma relSearchP_mono {X X' L : ℕ} {Q M : Mat n} (h : relSearchP X L Q M) (hX : X ≤ X') :
    relSearchP X' L Q M := by
  obtain ⟨k, f, π, hok, r, hr, σ, hc⟩ := h
  exact ⟨k, f, π, hok, r, mem_boxList_mono hr hX, σ, hc⟩

theorem primrecPred_relSearchP (L : ℕ) {X : α → ℕ} {Q M : α → Mat n} (hX : Primrec X) (hQ : Primrec Q)
    (hM : Primrec M) : PrimrecPred fun a => relSearchP (X a) L (Q a) (M a) := by
  refine primrecPred_exists_fintype fun k => primrecPred_exists_fintype fun f =>
    primrecPred_exists_fintype fun π => (primrecPred_bool (primrec_reflPathOK _ hQ)).and ?_
  refine primrecPred_exists_mem (primrec_boxList.comp hX) ?_
  exact primrecPred_exists_fintype fun σ => primrecPred_bool (primrec_check σ
    ((primrec_relabel π).comp ((primrec_mutateSeq n).comp (Primrec.const _) (hQ.comp Primrec.fst)))
    Primrec.snd (hM.comp Primrec.fst))

/-! ### The bounded search -/

/-- **The bounded search for mutation equivalence with a mutation-acyclic `B₁`.** -/
def meSearch (B1 B2 : Mat n) : Prop :=
  ∃ l1 ∈ wordsUpTo n (Rb n (matSize B1)), ∃ B01 ∈ boxList n (Xb n (matSize B1)),
    ∃ r1 ∈ boxList n (Xb n (matSize B1)), ∃ σ1 : Equiv.Perm (Fin n),
      (Certificate.mk B01 r1 σ1).check (mutateSeq l1 B1) = true ∧
      ∃ l2 ∈ wordsUpTo n (Rb n (matSize B2)),
        relSearchP (Xb n (matSize B2)) (n * n) B01 (mutateSeq l2 B2)

lemma mutEquiv_mutateSeq (l : List (Fin n)) (B : Mat n) : MutEquiv B (mutateSeq l B) :=
  ⟨l, 1, (relabel_one _).symm⟩

lemma isSkew_of_mutEquiv {B B' : Mat n} (hB : IsSkew B) (h : MutEquiv B B') : IsSkew B' := by
  obtain ⟨ks, π, hks⟩ := h
  have h1 : IsSkew (relabel π B') := hks ▸ mutateSeq_isSkew ks hB
  have h2 := isSkew_relabel h1 π.symm
  rwa [relabel_symm] at h2

/-- **Mutation equivalence with a mutation-acyclic quiver is the bounded search** (for skew `B₁`). -/
theorem mutationAcyclic_mutEquiv_iff_meSearch {B1 B2 : Mat n} (hB1 : IsSkew B1) :
    MutationAcyclic B1 ∧ MutEquiv B1 B2 ↔ meSearch B1 B2 := by
  constructor
  · rintro ⟨hMA, hME⟩
    obtain ⟨l1, hl1, B01, hB01, r1, hr1, σ1, hch⟩ := (mutationAcyclic_iff_maSearch hB1).1 hMA
    have hv := Certificate.check_sound hch
    obtain ⟨ks, π, hks⟩ := hv.exists_seed
    have hQ : MutEquiv B01 B2 :=
      MutEquiv.trans (MutEquiv.trans (⟨ks, π, hks⟩ : MutEquiv B01 (mutateSeq l1 B1))
        (mutEquiv_mutateSeq l1 B1).symm) hME
    have hB2 := isSkew_of_mutEquiv hB1 hME
    obtain ⟨M, hreach, hdata⟩ := relSeed n B01 hv.skew hv.upper.isAcyclic B2 hB2 hQ (maxAbs B2)
      (abs_le_maxAbs B2)
    obtain ⟨l2, hl2, rfl⟩ := exists_short_seq_of_mem_reach (mem_reach hreach)
    have hs := maxAbs_le_matSize B2
    refine ⟨l1, hl1, B01, hB01, r1, hr1, σ1, hch, l2,
      mem_wordsUpTo.2 (hl2.trans (reach_len_le_Rb hs)), ?_⟩
    exact relSearchP_mono (relSearch_iff.1 (relSearch_of_relData hdata)) (certBound'_le_Xb hs)
  · rintro ⟨l1, -, B01, -, r1, -, σ1, hch, l2, -, hrel⟩
    obtain ⟨ks, hks⟩ := Certificate.mutationAcyclic_of_check hch
    refine ⟨⟨l1 ++ ks, by rwa [mutateSeq_append]⟩, ?_⟩
    obtain ⟨ks1, π1, h1⟩ := (Certificate.check_sound hch).exists_seed
    have e1 : MutEquiv B01 B1 :=
      MutEquiv.trans (⟨ks1, π1, h1⟩ : MutEquiv B01 (mutateSeq l1 B1)) (mutEquiv_mutateSeq l1 B1).symm
    exact (e1.symm.trans (relSearch_sound (relSearch_iff.2 hrel))).trans (mutEquiv_mutateSeq l2 B2).symm

/-! ### Primitive recursiveness -/

lemma primrec_boxXb (n : ℕ) : Primrec fun B : Mat n => boxList n (Xb n (matSize B)) :=
  primrec_boxList.comp ((primrec_Xb n).comp primrec_matSize)

lemma primrec_wordsRb (n : ℕ) : Primrec fun B : Mat n => wordsUpTo n (Rb n (matSize B)) :=
  primrec_wordsUpTo.comp ((primrec_Rb n).comp primrec_matSize)

/-- The second half of `meSearch`, at `((B₁, B₂), B⁰)`. -/
def meHalf (q : (Mat n × Mat n) × Mat n) : Prop :=
  ∃ l2 ∈ wordsUpTo n (Rb n (matSize q.1.2)), relSearchP (Xb n (matSize q.1.2)) (n * n) q.2 (mutateSeq l2 q.1.2)

lemma primrecPred_meHalf (n : ℕ) : PrimrecPred (meHalf : (Mat n × Mat n) × Mat n → Prop) := by
  have hL2 : PrimrecPred fun q : ((Mat n × Mat n) × Mat n) × List (Fin n) =>
      relSearchP (Xb n (matSize q.1.1.2)) (n * n) q.1.2 (mutateSeq q.2 q.1.1.2) :=
    primrecPred_relSearchP (n * n) ((primrec_Xb n).comp (primrec_matSize.comp
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) (Primrec.snd.comp Primrec.fst)
      ((primrec_mutateSeq n).comp Primrec.snd (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  exact primrecPred_exists_mem ((primrec_wordsRb n).comp (Primrec.snd.comp Primrec.fst)) hL2

/-- The certificate part of `meSearch`, at `(((B₁, B₂), l₁), B⁰), r₁)`. -/
def meCert (q : (((Mat n × Mat n) × List (Fin n)) × Mat n) × Mat n) : Prop :=
  ∃ σ1 : Equiv.Perm (Fin n), (Certificate.mk q.1.2 q.2 σ1).check (mutateSeq q.1.1.2 q.1.1.1.1) = true ∧
    meHalf (q.1.1.1, q.1.2)

lemma primrecPred_meCert (n : ℕ) :
    PrimrecPred (meCert : (((Mat n × Mat n) × List (Fin n)) × Mat n) × Mat n → Prop) := by
  have hB1 : Primrec fun q : (((Mat n × Mat n) × List (Fin n)) × Mat n) × Mat n =>
      mutateSeq q.1.1.2 q.1.1.1.1 :=
    (primrec_mutateSeq n).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hH : PrimrecPred fun q : (((Mat n × Mat n) × List (Fin n)) × Mat n) × Mat n =>
      meHalf (q.1.1.1, q.1.2) :=
    (primrecPred_meHalf n).comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst))
  exact primrecPred_exists_fintype fun σ1 =>
    (primrecPred_bool (primrec_check σ1 (Primrec.snd.comp Primrec.fst) Primrec.snd hB1)).and hH

lemma meSearch_eq (B1 B2 : Mat n) : meSearch B1 B2 ↔
    ∃ l1 ∈ wordsUpTo n (Rb n (matSize B1)), ∃ B01 ∈ boxList n (Xb n (matSize B1)),
      ∃ r1 ∈ boxList n (Xb n (matSize B1)), meCert ((((B1, B2), l1), B01), r1) := Iff.rfl

theorem primrecPred_meSearch (n : ℕ) : PrimrecPred fun p : Mat n × Mat n => meSearch p.1 p.2 := by
  have hR : PrimrecPred fun q : ((Mat n × Mat n) × List (Fin n)) × Mat n =>
      ∃ r1 ∈ boxList n (Xb n (matSize q.1.1.1)), meCert (q, r1) :=
    primrecPred_exists_mem ((primrec_boxXb n).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (primrecPred_meCert n)
  have hB : PrimrecPred fun q : (Mat n × Mat n) × List (Fin n) =>
      ∃ B01 ∈ boxList n (Xb n (matSize q.1.1)), ∃ r1 ∈ boxList n (Xb n (matSize q.1.1)),
        meCert ((q, B01), r1) :=
    primrecPred_exists_mem ((primrec_boxXb n).comp (Primrec.fst.comp Primrec.fst)) hR
  exact (primrecPred_exists_mem ((primrec_wordsRb n).comp Primrec.fst) hB).of_eq fun p =>
    (meSearch_eq p.1 p.2).symm

/-- **Mutation equivalence with a mutation-acyclic quiver is primitive recursive** (Mathlib's
`PrimrecPred`). -/
theorem primrecPred_mutEquiv_mutationAcyclic (n : ℕ) :
    PrimrecPred fun p : Mat n × Mat n => IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2 :=
  ((primrecPred_isSkew Primrec.fst).and (primrecPred_meSearch n)).of_eq fun _ =>
    ⟨fun h => ⟨h.1, (mutationAcyclic_mutEquiv_iff_meSearch h.1).2 h.2⟩,
      fun h => ⟨h.1, (mutationAcyclic_mutEquiv_iff_meSearch h.1).1 h.2⟩⟩

/-- **Mutation equivalence with a mutation-acyclic quiver is decidable** (Mathlib's `ComputablePred`). -/
theorem computablePred_mutEquiv_mutationAcyclic (n : ℕ) :
    ComputablePred fun p : Mat n × Mat n => IsSkew p.1 ∧ MutationAcyclic p.1 ∧ MutEquiv p.1 p.2 :=
  (primrecPred_mutEquiv_mutationAcyclic n).computablePred

end CompMA
