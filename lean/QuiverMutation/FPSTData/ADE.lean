import QuiverMutation.FPSTData.DTree
import QuiverMutation.FPSTData.EInstances

/-!
# The FPST Main Conjecture for the simple (ADE) plane curve singularities

FPST (Fomin–Pylyavskyy–Shustin–Thurston, arXiv:1711.10598), Conjecture 5.5: two real morsifications of isolated
plane curve singularities have mutation equivalent quivers (up to simultaneous reversal of all arrows, FPST
Def. 4.1) iff the singularities have the same complex topological type. FPST prove it for simple singularities
(Thm 18.3, via the finite-type classification of cluster algebras). Here is a proof of the combinatorial core
that does not use that classification:

* `IsSimpleDivideQuiver t B`: `B` is (a relabelling of) the quiver of one of the divides of a simple singularity
  of type `t` listed in FPST Prop. 18.7 (Callahan, Chislenko): `A_n`: the alternating path `pathAlt n`
  (divides (i), (iii)) or its reversal (divide (ii)); `D_n`: `dq n c` (line through a region, every position
  `c`) or `dtails n` (line through the two tails); `E_6, E_7, E_8`: the 2 + 2 + 3 quivers of `EInstances.lean`.
  (That these matrices are the quivers `Q(D)` of the divides is the computation of
  `docs/formalization-survey/fpst/DECIDABILITY-NOTE.md`, Lemmas A, D, E, checked by `divides.py`.)
* `fpst_main_simple` (both directions): for two such quivers of the same size,
  `FPSTEquiv B₁ B₂ ↔ t₁ = t₂`, where `FPSTEquiv B B' := MutEquiv B B' ∨ MutEquiv B (-B')`.

(⇒) explicit: every quiver of type `t` is mutation equivalent to the Dynkin quiver of type `t` (`DTree.lean`,
`EInstances.lean`; for `A_n` the quivers are already orientations of the path). (⇐) by the mutation invariant
`det (cartan Q)` of acyclic quivers (`CartanInv.lean`): `A_n ↦ n+1`, `D_n ↦ 4`, `E_n ↦ 9-n` (`Dynkin.lean`).
-/

namespace QuiverMutation.FPSTData

open Matrix

variable {n : ℕ}

/-! ### Mutation equivalence up to global reversal -/

/-- FPST's mutation equivalence: quivers are considered up to simultaneous reversal of all arrows. -/
def FPSTEquiv (B B' : Mat n) : Prop := MutEquiv B B' ∨ MutEquiv B (-B')

lemma mutate_neg (k : Fin n) (B : Mat n) : mutate k (-B) = -mutate k B := by
  ext i j; simp only [mutate, neg_apply, neg_neg]; split_ifs <;> simp [pos] <;> ring_nf <;>
    first | rfl | (rcases le_total (B i k) 0 with h | h <;> rcases le_total (B k j) 0 with h' | h' <;>
      simp [max_def, h, h'] <;> nlinarith)

lemma mutateSeq_neg (ks : List (Fin n)) (B : Mat n) : mutateSeq ks (-B) = -mutateSeq ks B := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih => simp only [mutateSeq, List.foldl_cons] at *; rw [mutate_neg, ih]

lemma relabel_neg (σ : Equiv.Perm (Fin n)) (B : Mat n) : relabel σ (-B) = -relabel σ B := by
  ext i j; simp [relabel]

lemma MutEquiv.neg {B B' : Mat n} (h : MutEquiv B B') : MutEquiv (-B) (-B') := by
  obtain ⟨ks, π, h⟩ := h
  exact ⟨ks, π, by rw [mutateSeq_neg, h, relabel_neg]⟩

lemma MutEquiv.refl' (B : Mat n) : MutEquiv B B := ⟨[], 1, by rw [mutateSeq_nil, relabel_one]⟩

lemma MutEquiv.of_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) : MutEquiv B (relabel σ.symm B) :=
  ⟨[], σ, by
    rw [mutateSeq_nil]; have := relabel_symm σ.symm B; rw [Equiv.symm_symm] at this; exact this.symm⟩

lemma mutEquiv_relabel_left {B X : Mat n} (σ : Equiv.Perm (Fin n)) (h : MutEquiv B X) :
    MutEquiv (relabel σ B) X :=
  MutEquiv.trans (⟨[], σ, by rw [mutateSeq_nil]⟩ : MutEquiv (relabel σ B) B) h

lemma FPSTEquiv.symm {B B' : Mat n} (h : FPSTEquiv B B') : FPSTEquiv B' B := by
  rcases h with h | h
  · exact Or.inl h.symm
  · right; have := MutEquiv.neg h.symm; rwa [neg_neg] at this

lemma FPSTEquiv.trans {B B' B'' : Mat n} (h1 : FPSTEquiv B B') (h2 : FPSTEquiv B' B'') : FPSTEquiv B B'' := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (h1.trans h2)
  · exact Or.inr (h1.trans h2)
  · right; exact h1.trans (MutEquiv.neg h2)
  · left; have := h1.trans (MutEquiv.neg h2); rwa [neg_neg] at this

lemma cartan_neg (B : Mat n) : cartan (-B) = cartan B := by ext i j; simp [cartan]

lemma isAcyclic_neg {B : Mat n} (hB : IsSkew B) (h : IsAcyclic B) : IsAcyclic (-B) :=
  FK.isAcyclic_neg_of_isAcyclic hB h

/-! ### The `A_n` divide quivers -/

/-- The alternating path: `i → i+1` for `i` even, `i+1 → i` for `i` odd (nodes at even positions). -/
def pathAlt (n : ℕ) : Mat n := fun i j =>
  if (j : ℕ) = i + 1 then (if (i : ℕ) % 2 = 0 then 1 else -1)
  else if (i : ℕ) = j + 1 then (if (j : ℕ) % 2 = 0 then -1 else 1) else 0

lemma pathAlt_isSkew (n : ℕ) : IsSkew (pathAlt n) := fun i j => by
  unfold pathAlt; split_ifs <;> omega

lemma pathAlt_isAcyclic (n : ℕ) : IsAcyclic (pathAlt n) :=
  CKFin.Ranked.isAcyclic (pathAlt_isSkew n)
    ⟨fun i => if (i : ℕ) % 2 = 0 then (i : ℕ) else n + i, fun a b hab => by
      have h1 := a.isLt; have h2 := b.isLt
      apply Fin.ext
      simp only at hab
      split_ifs at hab <;> omega,
     fun i j hij => by
      show (if (i : ℕ) % 2 = 0 then (i : ℕ) else n + i) < (if (j : ℕ) % 2 = 0 then (j : ℕ) else n + j)
      simp only [pathAlt] at hij
      have h1 := i.isLt; have h2 := j.isLt
      split_ifs at hij ⊢ <;> omega⟩

lemma cartan_pathAlt (n : ℕ) : cartan (pathAlt n) = cartan (dynA n) := by
  ext i j; simp only [cartan, pathAlt, dynA]; split_ifs <;> (try simp) <;> omega

/-! ### The divide quivers of the simple singularities -/

/-- ADE types. -/
inductive ADE
  | A (k : ℕ)
  | D (k : ℕ)
  | E (k : ℕ)
  deriving DecidableEq

/-- The quiver of a `D_n` divide whose line cuts a region, on `n` vertices. -/
def dqN (n c : ℕ) : Mat n := fun i j => dl (n - 2) c i j

/-- A matrix on natural-number labels, restricted to `Fin n`. -/
def ofLabels (f : ℕ → ℕ → ℤ) : Mat n := fun i j => f i j

/-- A concrete matrix as a function on natural-number labels. -/
def labels {k : ℕ} (M : Mat k) : ℕ → ℕ → ℤ := fun x y => if h : x < k ∧ y < k then M ⟨x, h.1⟩ ⟨y, h.2⟩ else 0

lemma ofLabels_labels {k : ℕ} (M : Mat k) : (ofLabels (labels M) : Mat k) = M := by
  ext i j; simp [ofLabels, labels, i.isLt, j.isLt]

/-- **The quivers of the divides of the simple singularities** (FPST Prop. 18.7), up to relabelling. -/
def IsSimpleDivideQuiver : ADE → Mat n → Prop
  | .A k, B => n = k ∧ 1 ≤ k ∧ ∃ σ : Equiv.Perm (Fin n), B = relabel σ (pathAlt n) ∨ B = relabel σ (-pathAlt n)
  | .D k, B => n = k ∧ 4 ≤ k ∧ ∃ σ : Equiv.Perm (Fin n),
      (∃ c, c + 4 ≤ n ∧ B = relabel σ (dqN n c)) ∨ B = relabel σ (dtails n)
  | .E k, B => n = k ∧ ∃ σ : Equiv.Perm (Fin n),
      (k = 6 ∧ (B = relabel σ (ofLabels (labels e6div1)) ∨ B = relabel σ (ofLabels (labels e6div2)))) ∨
      (k = 7 ∧ (B = relabel σ (ofLabels (labels e7div1)) ∨ B = relabel σ (ofLabels (labels e7div2)))) ∨
      (k = 8 ∧ (B = relabel σ (ofLabels (labels e8div1)) ∨ B = relabel σ (ofLabels (labels e8div2)) ∨
        B = relabel σ (ofLabels (labels e8div3))))

/-- The Dynkin representative of each type (for `A_n` the alternating orientation `pathAlt n`). -/
def ADE.rep : ADE → (n : ℕ) → Mat n
  | .A _, n => pathAlt n
  | .D _, n => dynD n
  | .E _, n => dynE n

/-- The Cartan determinant of each type on `n` vertices. -/
def ADE.det : ADE → ℕ → ℤ
  | .A _, n => n + 1
  | .D _, _ => 4
  | .E _, n => 9 - n

/-- **(⇒) Every divide quiver of a simple singularity of type `t` is mutation equivalent (up to reversal) to
the Dynkin representative of `t`.** -/
theorem simple_rep {t : ADE} {B : Mat n} (h : IsSimpleDivideQuiver t B) : FPSTEquiv B (t.rep n) := by
  cases t with
  | A k =>
    obtain ⟨rfl, -, σ, hB | hB⟩ := h <;> rw [hB]
    · exact Or.inl (mutEquiv_relabel_left σ (MutEquiv.refl' _))
    · exact Or.inr (mutEquiv_relabel_left σ (MutEquiv.refl' _))
  | D k =>
    obtain ⟨rfl, hk, σ, ⟨c, hc, hB⟩ | hB⟩ := h <;> rw [hB] <;> refine Or.inl (mutEquiv_relabel_left σ ?_)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have : dqN (m + 2) c = dq m c := by ext i j; simp [dqN, dq]
      rw [this]; exact dq_mutEquiv_dynD m c (by omega)
    · exact dtails_mutEquiv_dynD n hk
  | E k =>
    obtain ⟨rfl, σ, ⟨rfl, hB | hB⟩ | ⟨rfl, hB | hB⟩ | ⟨rfl, hB | hB | hB⟩⟩ := h <;>
    rw [hB, ofLabels_labels] <;> refine Or.inl (mutEquiv_relabel_left σ ?_)
    · exact e6div1_mutEquiv
    · exact e6div2_mutEquiv
    · exact e7div1_mutEquiv
    · exact e7div2_mutEquiv
    · exact e8div1_mutEquiv
    · exact e8div2_mutEquiv
    · exact e8div3_mutEquiv

lemma rep_props {t : ADE} {B : Mat n} (h : IsSimpleDivideQuiver t B) :
    IsSkew (t.rep n) ∧ IsAcyclic (t.rep n) ∧ (cartan (t.rep n)).det = t.det n := by
  cases t with
  | A k =>
    exact ⟨pathAlt_isSkew n, pathAlt_isAcyclic n, by
      simp only [ADE.rep, ADE.det]; rw [cartan_pathAlt, det_cartan_dynA]⟩
  | D k =>
    obtain ⟨hn, hk, -⟩ := h
    exact ⟨dynD_isSkew n, (dynD_upper n).isAcyclic, by
      simp only [ADE.rep, ADE.det]; rw [det_cartan_dynD n (by omega)]⟩
  | E k =>
    obtain ⟨rfl, σ, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h <;>
    exact ⟨dynE_isSkew _, (dynE_upper _).isAcyclic, by
      simp only [ADE.rep, ADE.det]; rw [det_cartan_dynE _ (by norm_num)]⟩

lemma isSimple_size {t : ADE} {B : Mat n} (h : IsSimpleDivideQuiver t B) :
    (∃ k, t = .A k ∧ n = k ∧ 1 ≤ k) ∨ (∃ k, t = .D k ∧ n = k ∧ 4 ≤ k) ∨
      (∃ k, t = .E k ∧ n = k ∧ (k = 6 ∨ k = 7 ∨ k = 8)) := by
  cases t with
  | A k => exact Or.inl ⟨k, rfl, h.1, h.2.1⟩
  | D k => exact Or.inr (Or.inl ⟨k, rfl, h.1, h.2.1⟩)
  | E k =>
    obtain ⟨hn, σ, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
    · exact Or.inr (Or.inr ⟨6, rfl, hn, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨7, rfl, hn, Or.inr (Or.inl rfl)⟩)
    · exact Or.inr (Or.inr ⟨8, rfl, hn, Or.inr (Or.inr rfl)⟩)

/-- **The FPST Main Conjecture for simple singularities** (FPST Conj. 5.5 restricted to the divides of FPST
Prop. 18.7; cf. FPST Thm 18.3 and Cor. 18.6, proved there via the cluster finite-type classification): two quivers
of divides of real morsifications of simple plane curve singularities, of types `t₁`, `t₂` and of the same size
(= Milnor number), are mutation equivalent up to reversal iff the types agree. Proof: explicit mutation sequences
(⇒) and the Cartan-determinant invariant `cartan_det_eq_of_mutEquiv` (⇐). -/
theorem fpst_main_simple {t1 t2 : ADE} {B1 B2 : Mat n} (h1 : IsSimpleDivideQuiver t1 B1)
    (h2 : IsSimpleDivideQuiver t2 B2) : FPSTEquiv B1 B2 ↔ t1 = t2 := by
  constructor
  · intro h
    have e : FPSTEquiv (t1.rep n) (t2.rep n) := ((simple_rep h1).symm.trans h).trans (simple_rep h2)
    obtain ⟨s1, a1, d1⟩ := rep_props h1
    obtain ⟨s2, a2, d2⟩ := rep_props h2
    have hdet : t1.det n = t2.det n := by
      rcases e with e | e
      · rw [← d1, ← d2]; exact cartan_det_eq_of_mutEquiv s1 a1 s2 a2 e
      · have s2' : IsSkew (-t2.rep n) := fun i j => by simp only [neg_apply]; rw [s2 i j]
        rw [← d1, ← d2, ← cartan_neg (t2.rep n)]
        exact cartan_det_eq_of_mutEquiv s1 a1 s2' (isAcyclic_neg s2 a2) e
    rcases isSimple_size h1 with ⟨k1, rfl, rfl, hk1⟩ | ⟨k1, rfl, rfl, hk1⟩ | ⟨k1, rfl, rfl, hk1⟩ <;>
    rcases isSimple_size h2 with ⟨k2, rfl, hk2, hk2'⟩ | ⟨k2, rfl, hk2, hk2'⟩ | ⟨k2, rfl, hk2, hk2'⟩ <;>
    simp only [ADE.det] at hdet <;> first | (subst hk2; rfl) | (exfalso; omega)
  · rintro rfl
    exact (simple_rep h1).trans (simple_rep h2).symm

/-- **Decidability on this family.** For quivers of divides of simple singularities, FPST-mutation equivalence
is decided by the pair (size, Cartan determinant of the type), i.e. by `t.det n`. -/
theorem fpst_simple_decide {t1 t2 : ADE} {B1 B2 : Mat n} (h1 : IsSimpleDivideQuiver t1 B1)
    (h2 : IsSimpleDivideQuiver t2 B2) : FPSTEquiv B1 B2 ↔ t1.det n = t2.det n := by
  rw [fpst_main_simple h1 h2]
  constructor
  · rintro rfl; rfl
  · intro hdet
    rcases isSimple_size h1 with ⟨k1, rfl, rfl, hk1⟩ | ⟨k1, rfl, rfl, hk1⟩ | ⟨k1, rfl, rfl, hk1⟩ <;>
    rcases isSimple_size h2 with ⟨k2, rfl, hk2, hk2'⟩ | ⟨k2, rfl, hk2, hk2'⟩ | ⟨k2, rfl, hk2, hk2'⟩ <;>
    simp only [ADE.det] at hdet <;> first | (subst hk2; rfl) | (exfalso; omega)

/-- **The ADE divide quivers are mutation-acyclic.** -/
theorem simple_mutationAcyclic {t : ADE} {B : Mat n} (h : IsSimpleDivideQuiver t B) : MutationAcyclic B := by
  obtain ⟨s, a, -⟩ := rep_props h
  rcases simple_rep h with ⟨ks, π, e⟩ | ⟨ks, π, e⟩
  · exact ⟨ks, by rw [e]; exact (isAcyclic_relabel_iff π _).2 a⟩
  · exact ⟨ks, by rw [e]; exact (isAcyclic_relabel_iff π _).2 (isAcyclic_neg s a)⟩

end QuiverMutation.FPSTData
