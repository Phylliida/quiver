import QuiverMutation.ST.OnlyIf
import QuiverMutation.Gabriel.Dynkin
import QuiverMutation.Gabriel.KrullSchmidt
import QuiverMutation.FiniteType.DynkinPD

/-!
# A green potential for positive definite quivers (FZFT, acyclicity input)

**`exists_green_potential`**: for a skew-symmetric upper labelled `Q` with positive definite Cartan
form there is a column-permutation invariant `Φ : Mat n → ℕ` that strictly decreases along every green
mutation (`c`-vector `c_k` nonnegative) of the seeds `seedOf Q ks`.

Proof (over `ℚ`). Along `ks` the family `ncPath Q ks = ks.foldl ST.ncMut baseNC` is noncrossing with
classes the `c`-vectors (Speyer–Thomas, `ST/OnlyIf.lean`). By Gabriel–BGP (`Gabriel/Dynkin.lean`)
indecomposables are determined by their dimension vectors; `indecOf Q γ` picks one. Then
`Φ C = #{β root : Hom(X_j, M_β) = 0 for all nonpositive columns j}` is the size of the torsion-free class
`⊥(negative terms)` restricted to indecomposables. A green step at `k` moves `X_k` to the negative side and
replaces each negative term `X_j` it passes by a cokernel of `X_k^h ↪ X_j` (or a kernel of `X_k^h ↠ X_j`),
so the class shrinks (`negHom_of_ncMut`), and strictly: `X_k` leaves it.
-/

namespace QuiverMutation.FiniteType

open Module ST

variable {n : ℕ}

/-! ### Exceptional representations are indecomposable -/

section Exc

variable {k : Type} [Field k] {B0 : Mat n}

/-- An exceptional representation (`End X = k`, `Ext¹(X, X) = 0`) is indecomposable. -/
theorem isIndec_of_isExc {X : Rep k B0} (hX : IsExc X) : Gabriel.IsIndec X := by
  have hid := HomSp.id_ne_zero hX.1
  refine Gabriel.isIndec_of_idem (fun h0 => hid ?_) fun e he => ?_
  · exact HomSp.ext' fun i x => by
      rw [h0.eq_zero i x]; simp
  · obtain ⟨c, rfl⟩ := HomSp.eq_smul_id hX.1 e
    rw [HomSp.smul_comp, HomSp.comp_smul, HomSp.id_comp, smul_smul] at he
    have hc : c * c = c := smul_left_injective k hid he
    have h2 : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hc, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · left; simp [h]
    · right; simp [sub_eq_zero.1 h]

end Exc

/-! ### Choosing an indecomposable of each dimension vector -/

section Choice

open Classical in
/-- An indecomposable representation of `Q` over `ℚ` with dimension vector `γ` if one exists, else the
zero representation. -/
noncomputable def indecOf (Q : Mat n) (γ : Vec n) : Rep ℚ Q :=
  if h : ∃ V : Rep ℚ Q, Gabriel.IsIndec V ∧ V.dimv = γ then h.choose else Gabriel.zeroRep ℚ Q

/-- An upper labelled matrix is acyclic (relabel by the identity). -/
lemma isAcyclic_of_upper {B : Mat n} (h : UpperLabelled B) : IsAcyclic B :=
  ⟨1, by rwa [relabel_one]⟩

/-- **Gabriel–BGP uniqueness**: every indecomposable `X` is isomorphic to `indecOf Q X.dimv`. -/
theorem indecOf_iso {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : PosDef (cartan Q)) (hn : 0 < n) {X : Rep ℚ Q} (hX : Gabriel.IsIndec X) :
    Nonempty (RepIso (indecOf Q X.dimv) X) := by
  obtain ⟨sq⟩ := Gabriel.exists_sinkSeq hQ (isAcyclic_of_upper hup) hn
  have h : ∃ V : Rep ℚ Q, Gabriel.IsIndec V ∧ V.dimv = X.dimv := ⟨X, hX, rfl⟩
  have e : indecOf Q X.dimv = h.choose := by simp only [indecOf, dif_pos h]
  rw [e]
  exact (Gabriel.root_and_unique_B sq hpd h.choose_spec.1).2 X hX h.choose_spec.2.symm

end Choice

/-! ### The noncrossing family along a path -/

section Path

open Matrix

variable {k : Type} [Field k]

/-- The noncrossing family along the mutation sequence `ks` (`baseNC` mutated by `ST.ncMut`). -/
noncomputable def ncPath (k : Type) [Field k] (Q : Mat n) (ks : List (Fin n)) : Fin n → SRep k Q :=
  ks.foldl ST.ncMut baseNC

lemma ncPath_append (Q : Mat n) (ks : List (Fin n)) (i : Fin n) :
    ncPath k Q (ks ++ [i]) = ST.ncMut (ncPath k Q ks) i := by
  simp [ncPath, List.foldl_append]

/-- The induction of `exists_noncrossing_of_seed` for the explicit family `ncPath`. -/
theorem ncPath_spec {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (ks : List (Fin n)) :
    IsNoncrossing (ncPath k Q ks) ∧ (∀ a, IsRealRoot (cartan Q) (ncPath k Q ks a).cls) ∧
      (seedOf Q ks).B = (seedOf Q ks).Cᵀ * Q * (seedOf Q ks).C ∧
      ∀ a, (seedOf Q ks).cvec a = (ncPath k Q ks a).cls := by
  induction ks using List.reverseRecOn with
  | nil =>
    refine ⟨isNoncrossing_baseNC hQ hup, fun a => ?_, by simp, fun a => ?_⟩
    · change IsRealRoot _ (baseNC a).cls
      rw [baseNC_cls]; exact IsRealRoot.simple a
    · change _ = (baseNC a).cls
      rw [baseNC_cls]; ext r
      simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply, eq_comm]
  | append_singleton ks i ih =>
    obtain ⟨hV, hroot, hB, hc⟩ := ih
    have htB : IsSkew (seedOf Q ks).B := by rw [seedOf_B]; exact mutateSeq_isSkew ks hQ
    rw [seedOf_append_singleton, ncPath_append]
    exact hV.seed_mutate hQ hup hroot htB hB hc i

end Path

/-! ### Green mutation shrinks `⊥(negative terms)` -/

section Shrink

variable {k : Type} [Field k] {B0 : Mat n}

/-- **The torsion-free class shrinks**: if `V i` is positive and `M` has no morphisms from the
negative terms of `ncMut V i`, then `M` has no morphisms from the negative terms of `V`. A negative term
`X_j` passed by `X_i` sits in `0 → X_i^h → X_j → coker → 0` (with `coker` negative after mutation) or
receives the epimorphism `X_i^h ↠ X_j` (Riedtmann–Schofield); `X_i` itself is negative after mutation. -/
theorem negHom_of_ncMut {V : Fin n → SRep k B0} (hV : IsNoncrossing V) {i : Fin n}
    (hi : (V i).s = 0) (M : Rep k B0)
    (h : ∀ j, (ST.ncMut V i j).s = -1 → homDim (ST.ncMut V i j).X M = 0) :
    ∀ j, (V j).s = -1 → homDim (V j).X M = 0 := by
  have hi0 : homDim (V i).X M = 0 := by
    have := h i (by rw [ncMut_self_of_pos hi]; simp [hi])
    rwa [ncMut_self_of_pos hi] at this
  intro j hj
  have hji : j ≠ i := fun e => by rw [e, hi] at hj; norm_num at hj
  by_cases hp : j ∈ passSet V i
  · have hh : homDim (V i).X (V j).X ≠ 0 := (mem_passSet_pos_neg hi hj).1 hp
    have hm := ncMut_of_mem_pos hi hp
    have hpow : homDim ((V i).X.pow (homDim (V i).X (V j).X)) M = 0 := by
      rw [homDim_pow_left, hi0, mul_zero]
    by_cases hmono : ∀ x, Function.Injective ((univMapIn (V i).X (V j).X).1 x)
    · rw [lmutD_of_mono hh hmono] at hm
      have hc := h j (by rw [hm]; exact hj)
      rw [hm] at hc
      have := (cokerSES _ hmono).homDim_pre_B M
      dsimp only at hc
      omega
    · have hYX : extDim1 (V j).X (V i).X = 0 := by
        have := (hV.2.2 j i hji).1
        rwa [SRep.ext_eq_extDim1 (by rw [hj, hi]; norm_num)] at this
      have hepi := (univMapIn_mono_or_epi_of (hV.isExc i).1 (hV.isExc j).1 hYX).resolve_left hmono
      have := homDim_le_of_surjective M _ hepi
      omega
  · have := h j (by rw [ncMut_of_not_mem hji hp]; exact hj)
    rwa [ncMut_of_not_mem hji hp] at this

end Shrink

/-! ### The potential -/

section Pot

open Classical in
/-- The positive roots `{β ≥ 0 : (β, β) = 2}` of `cartan Q` as a `Finset` (empty if infinite; finite for
positive definite `cartan Q`, `rootSet_finite`). -/
noncomputable def rootSet (Q : Mat n) : Finset (Vec n) :=
  if h : {x : Vec n | Nonneg x ∧ bil (cartan Q) x x = 2}.Finite then h.toFinset else ∅

lemma rootSet_finite {Q : Mat n} (hQ : IsSkew Q) (hpd : PosDef (cartan Q)) :
    {x : Vec n | Nonneg x ∧ bil (cartan Q) x x = 2}.Finite := by
  have hS : IsCartanLike (cartan Q) := isCartanLike_cartan hQ
  refine (CKFin.finite_of_posDefOn Finset.univ (cartan Q) (fun i j => (hS.symm i j).symm)
    (fun z _ hz => hpd z hz) 2).subset ?_
  rintro x ⟨-, hx⟩
  exact ⟨fun i hi => absurd (Finset.mem_univ i) hi, le_of_eq hx⟩

lemma mem_rootSet {Q : Mat n} (hQ : IsSkew Q) (hpd : PosDef (cartan Q)) {x : Vec n} :
    x ∈ rootSet Q ↔ Nonneg x ∧ bil (cartan Q) x x = 2 := by
  rw [rootSet, dif_pos (rootSet_finite hQ hpd), Set.Finite.mem_toFinset]
  rfl

open Classical in
/-- **The green potential**: the number of positive roots `β` with `Hom(M_{-c_j}, M_β) = 0` for every
nonpositive column `c_j` of `C`, where `M_γ = indecOf Q γ` is the indecomposable of dimension `γ`. -/
noncomputable def greenPot (Q : Mat n) (C : Mat n) : ℕ :=
  ((rootSet Q).filter fun β => ∀ j, (∀ i, C i j ≤ 0) →
    homDim (indecOf Q fun i => -C i j) (indecOf Q β) = 0).card

/-- `greenPot` only depends on the set of columns. -/
theorem greenPot_perm (Q C : Mat n) (σ : Equiv.Perm (Fin n)) :
    greenPot Q (fun i j => C i (σ j)) = greenPot Q C := by
  unfold greenPot
  congr 1
  refine Finset.filter_congr fun β _ => ⟨fun h j hj => ?_, fun h j hj => h (σ j) hj⟩
  simpa using h (σ.symm j) (by simpa using hj)

/-- `M` has no morphisms from the negative terms of `V`. -/
def NegFree {k : Type} [Field k] {B0 : Mat n} (V : Fin n → SRep k B0) (M : Rep k B0) : Prop :=
  ∀ j, (V j).s = -1 → homDim (V j).X M = 0

variable {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : PosDef (cartan Q))

include hQ hup hpd in
/-- One column: the condition of `greenPot` at column `j` is `Hom(X_j, M) = 0` for negative `X_j`. -/
lemma col_cond_iff (hn : 0 < n) {V : Fin n → SRep ℚ Q} (hV : IsNoncrossing V) {t : Seed n}
    (hc : ∀ a, t.cvec a = (V a).cls) (j : Fin n) (M : Rep ℚ Q) :
    ((∀ i, t.C i j ≤ 0) → homDim (indecOf Q fun i => -t.C i j) M = 0) ↔
      ((V j).s = -1 → homDim (V j).X M = 0) := by
  have hcol : ∀ i, t.C i j = (V j).cls i := fun i => congrFun (hc j) i
  have hne := (hV.isExc j).dimv_ne_zero
  rcases hV.s_eq j with h0 | h1
  · have hnot : ¬ ∀ i, t.C i j ≤ 0 := by
      intro hle
      apply hne
      funext i
      have h2 := hle i
      rw [hcol, SRep.cls_of_s_eq_zero h0] at h2
      have h3 := Gabriel.dimv_nonneg (V j).X i
      simp only [Pi.zero_apply]
      omega
    have h0' : (V j).s ≠ -1 := by rw [h0]; norm_num
    exact ⟨fun _ h => absurd h h0', fun _ h => absurd h hnot⟩
  · have hcol' : (fun i => -t.C i j) = (V j).X.dimv := by
      funext i; rw [hcol, SRep.cls_of_s_eq_neg_one h1]; simp
    have hle : ∀ i, t.C i j ≤ 0 := fun i => by
      rw [hcol, SRep.cls_of_s_eq_neg_one h1]
      have h3 := Gabriel.dimv_nonneg (V j).X i
      simp only [Pi.neg_apply]
      omega
    obtain ⟨e⟩ := indecOf_iso hQ hup hpd hn (isIndec_of_isExc (hV.isExc j))
    rw [hcol', homDim_congr e (RepIso.refl M)]
    exact ⟨fun h _ => h hle, fun h _ => h h1⟩

open Classical in
include hQ hup hpd in
/-- `greenPot` at a seed, in terms of a noncrossing family realising its `c`-vectors. -/
lemma greenPot_eq_card (hn : 0 < n) {V : Fin n → SRep ℚ Q} (hV : IsNoncrossing V) {t : Seed n}
    (hc : ∀ a, t.cvec a = (V a).cls) :
    greenPot Q t.C = ((rootSet Q).filter fun β => NegFree V (indecOf Q β)).card := by
  classical
  unfold greenPot
  congr 1
  exact Finset.filter_congr fun β _ =>
    forall_congr' fun j => col_cond_iff hQ hup hpd hn hV hc j (indecOf Q β)

include hQ hup hpd in
/-- **A green mutation strictly decreases `greenPot`.** -/
theorem greenPot_lt (ks : List (Fin n)) (k : Fin n) (hgreen : ∀ i, 0 ≤ (seedOf Q ks).C i k) :
    greenPot Q (seedOf Q (ks ++ [k])).C < greenPot Q (seedOf Q ks).C := by
  classical
  have hn : 0 < n := k.pos
  obtain ⟨hV, -, -, hc⟩ := ncPath_spec (k := ℚ) hQ hup ks
  obtain ⟨hV', -, -, hc'⟩ := ncPath_spec (k := ℚ) hQ hup (ks ++ [k])
  rw [ncPath_append] at hV' hc'
  set V := ncPath ℚ Q ks with hVdef
  rw [greenPot_eq_card hQ hup hpd hn hV hc, greenPot_eq_card hQ hup hpd hn hV' hc']
  have hk : (V k).s = 0 := by
    rcases hV.s_eq k with h | h
    · exact h
    exfalso
    apply (hV.isExc k).dimv_ne_zero
    funext i
    have h1 := hgreen i
    rw [show (seedOf Q ks).C i k = (V k).cls i from congrFun (hc k) i,
      SRep.cls_of_s_eq_neg_one h] at h1
    have h3 := Gabriel.dimv_nonneg (V k).X i
    simp only [Pi.neg_apply] at h1
    simp only [Pi.zero_apply]
    omega
  have hkI : Gabriel.IsIndec (V k).X := isIndec_of_isExc (hV.isExc k)
  obtain ⟨e⟩ := indecOf_iso hQ hup hpd hn hkI
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(V k).X.dimv, ?_, ?_⟩
    · rw [Finset.mem_filter, mem_rootSet hQ hpd]
      obtain ⟨sq⟩ := Gabriel.exists_sinkSeq hQ (isAcyclic_of_upper hup) hn
      refine ⟨⟨Gabriel.dimv_nonneg _, (Gabriel.root_and_unique_B sq hpd hkI).1⟩, fun j hj => ?_⟩
      have hjk : j ≠ k := fun h => by rw [h, hk] at hj; norm_num at hj
      rw [homDim_congr (RepIso.refl _) e]
      have := (hV.2.2 j k hjk).2
      rwa [SRep.ext_eq_homDim (by rw [hj, hk]; norm_num)] at this
    · rw [Finset.mem_filter]
      rintro ⟨-, h⟩
      have h2 := h k (by rw [ncMut_self_of_pos hk]; simp [hk])
      rw [ncMut_self_of_pos hk, SRep.shift_X, homDim_congr (RepIso.refl _) e,
        (hV.isExc k).1] at h2
      exact one_ne_zero h2
  · intro β
    simp only [Finset.mem_filter]
    rintro ⟨hR, hβ⟩
    exact ⟨hR, negHom_of_ncMut hV hk _ hβ⟩

end Pot

/-- **Green mutations strictly shrink a torsion-free class** (FZFT acyclicity input): for skew-symmetric
upper labelled `Q` with positive definite Cartan form, there is a potential `Φ : Mat n → ℕ`, invariant
under permuting columns, that strictly decreases along every green mutation (`c_k ≥ 0`) of the seeds
`seedOf Q ks` with initial exchange matrix `Q` and principal coefficients. -/
theorem exists_green_potential {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : PosDef (cartan Q)) :
    ∃ Φ : Mat n → ℕ, (∀ (C : Mat n) (σ : Equiv.Perm (Fin n)), Φ (fun i j => C i (σ j)) = Φ C) ∧
      ∀ (ks : List (Fin n)) (k : Fin n), (∀ i, 0 ≤ (seedOf Q ks).C i k) →
        Φ (seedOf Q (ks ++ [k])).C < Φ (seedOf Q ks).C :=
  ⟨greenPot Q, greenPot_perm Q, greenPot_lt hQ hup hpd⟩

end QuiverMutation.FiniteType
