import QuiverMutation.Decide

/-!
# Mutation-acyclicity by an exponential search (writeup Theorem D, Algorithm 4′ in search form)

`decideMA'` decides mutation-acyclicity as Algorithm 4′ of the writeup does: a breadth-first
search over the quivers obtained from `B` by mutations through matrices with entries
`≤ K = max(β, 2)` (at most `(2K+1)^{n²} + 1` of them, `card_reach_le`), and for each of them a
search over certificates with entries `≤ certBound' n β`, which is single exponential in `n` and
`log β` (`certBound'_le`). Finite and affine components need no certificate bound: inside the box
they are mutated to acyclic quivers, whose certificates are trivial. Wild components keep their
small certificates (`wild_small`, with the least window).

* `decideMA'_iff`: `decideMA' B = true ↔ MutationAcyclic B` (same literature axioms as
  `decideMA_iff`).
* `decideMA'_search_le`: at most `(n + β + 2)^{12(n+3)⁶}` pairs of a quiver and a candidate
  certificate are examined (no axioms).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Reachability inside a box -/

lemma relabel_mem_matBox {K : ℕ} {M : Mat n} (σ : Equiv.Perm (Fin n)) (h : M ∈ matBox n K) :
    relabel σ M ∈ matBox n K :=
  mem_matBox.2 fun i j => mem_matBox.1 h (σ i) (σ j)

lemma glue_mem_matBox {k m K : ℕ} {M1 : Mat k} {M2 : Mat m} (h1 : M1 ∈ matBox k K)
    (h2 : M2 ∈ matBox m K) : glue M1 M2 ∈ matBox (k + m) K :=
  mem_matBox.2 (abs_glue_le (Nat.cast_nonneg K) (mem_matBox.1 h1) (mem_matBox.1 h2))

/-- `M` is reached from `B` by mutations through matrices with entries `≤ K`. -/
inductive BoxReach (K : ℕ) (B : Mat n) : Mat n → Prop
  | refl : B ∈ matBox n K → BoxReach K B B
  | step {M : Mat n} (k : Fin n) : BoxReach K B M → mutate k M ∈ matBox n K →
      BoxReach K B (mutate k M)

namespace BoxReach

variable {K : ℕ}

lemma mem {B M : Mat n} (h : BoxReach K B M) : M ∈ matBox n K := by
  cases h with
  | refl h => exact h
  | step _ _ h => exact h

lemma start {B M : Mat n} (h : BoxReach K B M) : B ∈ matBox n K := by
  induction h with
  | refl h => exact h
  | step _ _ _ ih => exact ih

lemma trans {B M M' : Mat n} (h1 : BoxReach K B M) (h2 : BoxReach K M M') : BoxReach K B M' := by
  induction h2 with
  | refl _ => exact h1
  | step k _ hk ih => exact .step k ih hk

lemma exists_seq {B M : Mat n} (h : BoxReach K B M) : ∃ l : List (Fin n), mutateSeq l B = M := by
  induction h with
  | refl _ => exact ⟨[], rfl⟩
  | step k _ _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [k], by rw [mutateSeq_append, hl]; rfl⟩

lemma relabel_both {B M : Mat n} (σ : Equiv.Perm (Fin n)) (h : BoxReach K B M) :
    BoxReach K (relabel σ B) (relabel σ M) := by
  induction h with
  | refl h => exact .refl (relabel_mem_matBox σ h)
  | @step M k _ hk ih =>
    have e : relabel σ (mutate k M) = mutate (σ.symm k) (relabel σ M) := by
      rw [← relabel_mutate σ (σ.symm k) M, Equiv.apply_symm_apply]
    rw [e]
    exact .step _ ih (by rw [← e]; exact relabel_mem_matBox σ hk)

lemma glue_left {k m : ℕ} {B1 M1 : Mat k} {B2 : Mat m} (h : BoxReach K B1 M1)
    (h2 : B2 ∈ matBox m K) : BoxReach K (glue B1 B2) (glue M1 B2) := by
  induction h with
  | refl h => exact .refl (glue_mem_matBox h h2)
  | @step M a _ ha ih =>
    rw [← mutate_glue_left]
    exact .step _ ih (by rw [mutate_glue_left]; exact glue_mem_matBox ha h2)

lemma glue_right {k m : ℕ} {M1 : Mat k} {B2 M2 : Mat m} (h : BoxReach K B2 M2)
    (h1 : M1 ∈ matBox k K) : BoxReach K (glue M1 B2) (glue M1 M2) := by
  induction h with
  | refl h => exact .refl (glue_mem_matBox h1 h)
  | @step M b _ hb ih =>
    rw [← mutate_glue_right]
    exact .step _ ih (by rw [mutate_glue_right]; exact glue_mem_matBox h1 hb)

lemma of_all {B : Mat n} (h : ∀ l : List (Fin n), mutateSeq l B ∈ matBox n K)
    (l : List (Fin n)) : BoxReach K B (mutateSeq l B) := by
  induction l using List.reverseRecOn with
  | nil => exact .refl (h [])
  | append_singleton l k ih =>
    have e : mutateSeq (l ++ [k]) B = mutate k (mutateSeq l B) := by rw [mutateSeq_append]; rfl
    rw [e]; exact .step k ih (by rw [← e]; exact h _)

end BoxReach

/-! ### Small seed data -/

/-- Small seed data for `B`: `B` is, up to relabelling, the exchange matrix of a seed of an upper
labelled acyclic quiver, with the quiver and the `C`-matrix bounded by `X`. -/
def SmallData (X : ℕ) (B : Mat n) : Prop :=
  ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)),
    IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, |B0 i j| ≤ X) ∧
      mutateSeq ks B0 = relabel π B ∧ ∀ i j, |(seedOf B0 ks).C i j| ≤ X

lemma smallData_mono {X Y : ℕ} {B : Mat n} (h : SmallData X B) (hXY : X ≤ Y) : SmallData Y B := by
  obtain ⟨B0, ks, π, h1, h2, h3, h4, h5⟩ := h
  have hXY' : (X : ℤ) ≤ Y := by exact_mod_cast hXY
  exact ⟨B0, ks, π, h1, h2, fun i j => (h3 i j).trans hXY', h4, fun i j => (h5 i j).trans hXY'⟩

lemma smallData_relabel {X : ℕ} {B : Mat n} (σ : Equiv.Perm (Fin n)) (h : SmallData X B) :
    SmallData X (relabel σ B) := by
  obtain ⟨B0, ks, π, h1, h2, h3, h4, h5⟩ := h
  refine ⟨B0, ks, π.trans σ.symm, h1, h2, h3, ?_, h5⟩
  rw [h4, relabel_relabel, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

lemma smallData_glue {k m X : ℕ} {M1 : Mat k} {M2 : Mat m} (h1 : SmallData X M1)
    (h2 : SmallData X M2) : SmallData X (glue M1 M2) := by
  obtain ⟨B01, ks1, π1, s1, u1, b1, e1, c1⟩ := h1
  obtain ⟨B02, ks2, π2, s2, u2, b2, e2, c2⟩ := h2
  have hX : (0 : ℤ) ≤ X := Nat.cast_nonneg _
  have hseed := seedOf_glue B01 B02 ks1 ks2
  refine ⟨glue B01 B02, ks1.map (Fin.castAdd m) ++ ks2.map (Fin.natAdd k), glueπ π1 π2,
    isSkew_glue s1 s2, upper_glue u1 u2, abs_glue_le hX b1 b2, ?_, ?_⟩
  · rw [← seedOf_B, hseed]
    show glue (seedOf B01 ks1).B (seedOf B02 ks2).B = _
    rw [seedOf_B, seedOf_B, e1, e2, ← relabel_glue]
  · intro i j; rw [hseed]; exact abs_glue_le hX c1 c2 i j

/-- Small seed data give a certificate in the box. -/
theorem certSearch_of_smallData {X : ℕ} {B : Mat n} (h : SmallData X B) :
    certSearch X B = true := by
  obtain ⟨B0, ks, π, hskew, hup, hB0, hks, hC⟩ := h
  set t := seedOf B0 ks
  obtain ⟨hroots, hob, τ, hpos, hcox⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun a => rfl⟩
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  have hc : Certificate.Valid ⟨B0, t.cvec ∘ τ, τ.trans π⟩ B := by
    refine ⟨hskew, hup, fun a => hroots (τ a), ?_, hpos, hcox, ?_⟩
    · intro a b hab
      exact hob (τ a) (τ b) (τ.injective.ne hab)
    · intro a b
      have := congrFun (congrFun hNZ (τ a)) (τ b)
      rw [transpose_mul_mul_apply] at this
      change B (π (τ a)) (π (τ b)) = _
      rw [← relabel_apply π B, ← hks, ← seedOf_B]
      exact this
  simp only [certSearch, decide_eq_true_eq]
  exact ⟨B0, mem_matBox.2 hB0, t.cvec ∘ τ, mem_matBox.2 fun i j => hC j (τ i), τ.trans π,
    Certificate.check_complete hc⟩

/-! ### The certificate bound without the finite/affine term -/

/-- The bound in the connected case. -/
def certG' (n β : ℕ) : ℕ := wT n β + 2 + wRN n β

/-- **The certificate bound**, monotone in `n`. -/
def certBound' (n β : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), certG' j β

lemma certG'_le_certBound' (n β : ℕ) : certG' n β ≤ certBound' n β :=
  Finset.single_le_sum (f := fun j => certG' j β) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_self n))

lemma certBound'_mono {k n : ℕ} (h : k ≤ n) (β : ℕ) : certBound' k β ≤ certBound' n β :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

/-- **Small seeds after mutations inside the box.** A mutation-acyclic quiver reaches, through
quivers with entries `≤ max(β, 2)`, a quiver with small seed data: finite and affine components
are mutated to acyclic quivers, wild components are left as they are. -/
theorem smallSeed' (n : ℕ) (B : Mat n) (hB : IsSkew B) (h : MutationAcyclic B) (β : ℕ)
    (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ M, BoxReach (max β 2) B M ∧ SmallData (certBound' n β) M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hbox : B ∈ matBox n (max β 2) :=
    mem_matBox.2 fun i j => (hβ i j).trans (by exact_mod_cast le_max_left β 2)
  have hG := certG'_le_certBound' n β
  unfold certG' at hG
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
        exact this.trans (by exact_mod_cast (show 2 ≤ certBound' n β by omega))
      · rw [hmut, relabel_symm]; rfl
      · have h1 : |(1 : Mat n) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
        exact h1.trans (by exact_mod_cast (show 1 ≤ certBound' n β by omega))
    · -- wild: the small certificate of `wild_small`
      have hw : IsWild Q0 := isWild_of_not_psd Q0 hQskew hQup hQconn hpsd
      obtain ⟨sd0⟩ := spectralData_nonempty hQskew hQup hQconn hw
      obtain ⟨D⟩ := derivedModel_nonempty hQskew hQup hQconn hw
      obtain ⟨c, hcv, hB0, hr⟩ := D.wild_small hQskew hQup hQconn hw hks sd0 hB hβ
      obtain ⟨ks', π', hks', hC⟩ := hcv.exists_seed_C
      have hwR := wR_le n β
      refine ⟨B, .refl hbox, c.B0, ks', π', hcv.skew, hcv.upper, fun i j => ?_, hks', fun i j => ?_⟩
      · exact (hB0 i j).trans (by exact_mod_cast (show wT n β ≤ certBound' n β by omega))
      · obtain ⟨a, ha⟩ := hC i j
        rw [ha]
        have : (|c.r a i| : ℝ) ≤ certBound' n β :=
          (hr a i).trans (hwR.trans (by exact_mod_cast (show wRN n β ≤ certBound' n β by omega)))
        exact_mod_cast this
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
        (smallData_mono d1 (certBound'_mono (by omega) β))
        (smallData_mono d2 (certBound'_mono (by omega) β)))

/-! ### The bounded breadth-first search -/

/-- One round of the bounded breadth-first search. -/
def bfsStep (K : ℕ) (S : Finset (Mat n)) : Finset (Mat n) :=
  S ∪ ((S ×ˢ (Finset.univ : Finset (Fin n))).image fun p => mutate p.2 p.1).filter
    (· ∈ matBox n K)

/-- The bounded breadth-first search from `B`, with `(2K+1)^{n²} + 1` rounds. -/
def reach (K : ℕ) (B : Mat n) : Finset (Mat n) := (bfsStep K)^[(2 * K + 1) ^ (n * n) + 1] {B}

lemma sub_bfsStep (K : ℕ) (S : Finset (Mat n)) : S ⊆ bfsStep K S := Finset.subset_union_left

lemma mem_bfsStep {K : ℕ} {S : Finset (Mat n)} {M : Mat n} (hM : M ∈ S) (k : Fin n)
    (hk : mutate k M ∈ matBox n K) : mutate k M ∈ bfsStep K S := by
  unfold bfsStep
  refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(M, k), ?_, rfl⟩, hk⟩)
  exact Finset.mem_product.2 ⟨hM, Finset.mem_univ _⟩

lemma iter_sub (K : ℕ) (B : Mat n) (j : ℕ) : (bfsStep K)^[j] {B} ⊆ insert B (matBox n K) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    intro M hM
    unfold bfsStep at hM
    rcases Finset.mem_union.1 hM with h | h
    · exact ih h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.1 h).2

lemma card_insert_matBox_le (K : ℕ) (B : Mat n) :
    (insert B (matBox n K) : Finset (Mat n)).card ≤ (2 * K + 1) ^ (n * n) + 1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (card_matBox_le n K) 1)

lemma iter_mono (K : ℕ) (B : Mat n) {j j' : ℕ} (h : j ≤ j') :
    (bfsStep K)^[j] {B} ⊆ (bfsStep K)^[j'] {B} := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (by rw [Function.iterate_succ_apply']; exact sub_bfsStep K _)

/-- The search stabilizes within `(2K+1)^{n²} + 1` rounds. -/
lemma exists_fixed (K : ℕ) (B : Mat n) :
    ∃ j < (2 * K + 1) ^ (n * n) + 1, (bfsStep K)^[j + 1] {B} = (bfsStep K)^[j] {B} := by
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ j ≤ (2 * K + 1) ^ (n * n) + 1, j + 1 ≤ ((bfsStep K)^[j] {B}).card := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (by omega)
      have hsub : (bfsStep K)^[j] {B} ⊆ (bfsStep K)^[j + 1] {B} := iter_mono K B (by omega)
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.2 ⟨hsub, Ne.symm (hcon j (by omega))⟩)
      omega
  have h1 := hgrow _ le_rfl
  have h2 := Finset.card_le_card (iter_sub K B ((2 * K + 1) ^ (n * n) + 1))
  have h3 := card_insert_matBox_le K B
  omega

/-- The search is closed under mutations inside the box. -/
lemma bfsStep_reach (K : ℕ) (B : Mat n) : bfsStep K (reach K B) = reach K B := by
  obtain ⟨j, hj, hfix⟩ := exists_fixed K B
  have hstab : ∀ i, j ≤ i → (bfsStep K)^[i] {B} = (bfsStep K)^[j] {B} := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' (f := bfsStep K)]
      exact hfix
  unfold reach
  set N := (2 * K + 1) ^ (n * n) + 1
  rw [← Function.iterate_succ_apply' (f := bfsStep K), hstab N.succ (by omega), hstab N (by omega)]

lemma mem_reach {K : ℕ} {B M : Mat n} (h : BoxReach K B M) : M ∈ reach K B := by
  induction h with
  | refl _ =>
    unfold reach
    exact iter_mono K B (Nat.zero_le _) (by simp)
  | step k _ hk ih =>
    rw [← bfsStep_reach]; exact mem_bfsStep ih k hk

lemma exists_seq_of_mem_reach {K : ℕ} {B M : Mat n} (h : M ∈ reach K B) :
    ∃ l : List (Fin n), mutateSeq l B = M := by
  suffices hj : ∀ j, ∀ M ∈ (bfsStep K)^[j] {B}, ∃ l : List (Fin n), mutateSeq l B = M from
    hj _ M h
  intro j
  induction j with
  | zero =>
    intro M hM
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hM
    exact ⟨[], by rw [hM]; rfl⟩
  | succ j ih =>
    intro M hM
    rw [Function.iterate_succ_apply'] at hM
    unfold bfsStep at hM
    rcases Finset.mem_union.1 hM with h | h
    · exact ih M h
    · obtain ⟨⟨M', k⟩, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_filter.1 h).1
      obtain ⟨l, hl⟩ := ih M' (Finset.mem_product.1 hp).1
      exact ⟨l ++ [k], by rw [mutateSeq_append, hl]; rfl⟩

/-- The search visits at most `(2K+1)^{n²} + 1` quivers. -/
lemma card_reach_le (K : ℕ) (B : Mat n) : (reach K B).card ≤ (2 * K + 1) ^ (n * n) + 1 :=
  (Finset.card_le_card (iter_sub K B _)).trans (card_insert_matBox_le K B)

/-! ### The size of the search

With `q = n + β + 2`: every constant of the wild bound is at most `q^{O(n³)}` (`P = (n+3)³`);
evaluated at the slice weight `T = wT n β ≤ q^{n+2}` it is at most `q^{O(n⁴)}`. So
`certBound' n β ≤ q^{5(n+3)⁴}` (`certBound'_le`), and the whole search examines at most
`q^{12(n+3)⁶}` pairs of a quiver and a certificate (`searchSize_le`). -/

section Size

private lemma szMul {q x y a c : ℕ} (hx : x ≤ q ^ a) (hy : y ≤ q ^ c) : x * y ≤ q ^ (a + c) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

private lemma szPow {q x a : ℕ} (hx : x ≤ q ^ a) (k : ℕ) : x ^ k ≤ q ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

private lemma szOne {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : 1 ≤ q ^ a := Nat.one_le_pow _ _ (by omega)

private lemma szMono {q a c x : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) (h : a ≤ c) : x ≤ q ^ c :=
  hx.trans (Nat.pow_le_pow_right (by omega) h)

private lemma szAdd {q x y a : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) (hy : y ≤ q ^ a) :
    x + y ≤ q ^ (a + 1) := by
  rw [pow_succ]
  calc x + y ≤ q ^ a + q ^ a := Nat.add_le_add hx hy
    _ = q ^ a * 2 := by ring
    _ ≤ q ^ a * q := Nat.mul_le_mul_left _ hq

private lemma szAdd1 {q x a : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) : 1 + x ≤ q ^ (a + 1) :=
  szAdd hq (szOne hq a) hx

private lemma szPowPred {q x a : ℕ} (hq : 2 ≤ q) (hx : x ≤ q ^ a) (k : ℕ) :
    x ^ (k - 1) ≤ q ^ (a * k) :=
  (szPow hx (k - 1)).trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.sub_le k 1)))

variable (n b : ℕ)

private lemma szN : n ≤ (n + b + 2) ^ 1 := by rw [pow_one]; omega
private lemma szB : 1 + b ≤ (n + b + 2) ^ 1 := by rw [pow_one]; omega
private lemma szPB : (1 + b) ^ n ≤ (n + b + 2) ^ n := Nat.pow_le_pow_left (by omega) n
private lemma szNPB : n * (1 + b) ^ n ≤ (n + b + 2) ^ (1 + n) := szMul (szN n b) (szPB n b)

lemma cBN_le_pow : cBN n b ≤ (n + b + 2) ^ (n + 3) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have h2 : (1 + b) ^ n ≤ (n + b + 2) ^ (1 + n) := szMono hq (szPB n b) (by omega)
  unfold cBN
  exact szMono hq (szAdd hq (szAdd hq (szNPB n b) h2) (szOne hq _)) (by omega)

lemma cCN_le_pow : cCN n b ≤ (n + b + 2) ^ (n + (n + 3) * n) := by
  have hfac : n.factorial ≤ (n + b + 2) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  unfold cCN
  exact szMul hfac (szPow (cBN_le_pow n b) n)

lemma KcN_le_pow : KcN n b ≤ (n + b + 2) ^ ((n + 3) ^ 3) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have hc := cCN_le_pow n b
  have h1 := szMul (szN n b) hc
  have h2 := szPowPred hq (szAdd1 hq h1) n
  unfold KcN
  exact szMono hq (szMul (szMul (szMul (szN n b) (szB n b)) hc) h2) (by nlinarith)

lemma KgInvN_le_pow : KgInvN n b ≤ (n + b + 2) ^ ((n + 3) ^ 3) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have hc := cCN_le_pow n b
  have h1 := szPowPred hq (szAdd1 hq (szMul (szMul (szN n b) (szB n b)) hc)) n
  unfold KgInvN
  exact szMono hq (szMul h1 (szMul (szN n b) hc)) (by nlinarith)

lemma wBN_le_pow : wBN n b ≤ (n + b + 2) ^ (4 * n + 6) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have h1 : (1 + b) ^ (2 * n) ≤ (n + b + 2) ^ (2 * n) := Nat.pow_le_pow_left (by omega) _
  unfold wBN
  exact szMono hq (szMul (szMul (szPow (szN n b) 3) (szB n b)) (szPow (szMul (szN n b) h1) 2))
    (by omega)

lemma etaInvN_le_pow : etaInvN n b ≤ (n + b + 2) ^ (2 * (n + 3) ^ 3) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have hc := cCN_le_pow n b
  have hw := wBN_le_pow n b
  have h2 : 2 ≤ (n + b + 2) ^ 1 := by rw [pow_one]; omega
  have hA := szPowPred hq (szAdd1 hq (szMul (szMul h2 hw) hc)) n
  have hB := szMul (szN n b) hc
  have hC := szMul (szMul hw hc) (szPowPred hq (szAdd1 hq hB) n)
  unfold etaInvN
  exact szMono hq (szMul (szMul hA hB) hC) (by nlinarith)

lemma wT_le_pow : wT n b ≤ (n + b + 2) ^ (n + 2) := by
  have hq : 2 ≤ n + b + 2 := by omega
  unfold wT
  exact szMono hq (szAdd hq (szMono hq (szN n b) (by omega)) (szNPB n b)) (by omega)

private lemma szQT : n + wT n b + 2 ≤ (n + b + 2) ^ (n + 3) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have h1 : n + 2 ≤ (n + b + 2) ^ (n + 2) := szMono hq (by rw [pow_one]; omega) (by omega)
  have := szAdd hq h1 (wT_le_pow n b)
  calc n + wT n b + 2 = n + 2 + wT n b := by ring
    _ ≤ _ := this

/-- Transfer of a bound at `(n, T)`, `T = wT n b`, to the base `n + b + 2`. -/
private lemma szAtT {x E : ℕ} (hx : x ≤ (n + wT n b + 2) ^ E) :
    x ≤ (n + b + 2) ^ ((n + 3) * E) :=
  hx.trans ((Nat.pow_le_pow_left (szQT n b) E).trans (by rw [← pow_mul]))

/-- The exponent of the connected bound. -/
def EG (n : ℕ) : ℕ := 3 * n + 10 + (3 * n + 12) * (n + 3) ^ 3

lemma certG'_le_pow : certG' n b ≤ (n + b + 2) ^ EG n := by
  have hq : 2 ≤ n + b + 2 := by omega
  set P := (n + 3) ^ 3
  have hη := szAtT n b (etaInvN_le_pow n (wT n b))
  have hg := szAtT n b (KgInvN_le_pow n (wT n b))
  have hKc := KcN_le_pow n b
  have hKg := KgInvN_le_pow n b
  -- `R1N`
  have a1 : n * (1 + b) ^ n + 1 ≤ (n + b + 2) ^ (1 + n + 1) := szAdd hq (szNPB n b) (szOne hq _)
  have a2 : 2 * etaInvN n (wT n b) + 2 ≤ (n + b + 2) ^ (1 + ((n + 3) * (2 * P) + 1)) := by
    have h2 : 2 ≤ (n + b + 2) ^ 1 := by rw [pow_one]; omega
    calc 2 * etaInvN n (wT n b) + 2 = 2 * (etaInvN n (wT n b) + 1) := by ring
      _ ≤ _ := szMul h2 (szAdd hq hη (szOne hq _))
  have a3 : KcN n b * KgInvN n (wT n b) + 1 ≤ (n + b + 2) ^ (P + (n + 3) * P + 1) :=
    szAdd hq (szMul hKc hg) (szOne hq _)
  have hR : R1N n b ≤ _ := szMul (szMul a1 a2) a3
  -- `wRN`
  have b1 : (n * (1 + b) ^ n) ^ 2 ≤ (n + b + 2) ^ ((1 + n) * 2) := szPow (szNPB n b) 2
  have b2 : KcN n b * KgInvN n b + 1 ≤ (n + b + 2) ^ (P + P + 1) :=
    szAdd hq (szMul hKc hKg) (szOne hq _)
  have hW : wRN n b ≤ _ := szMul (szMul b1 b2) hR
  -- `certG'`
  set E := (1 + n) * 2 + (P + P + 1) +
    (1 + n + 1 + (1 + ((n + 3) * (2 * P) + 1)) + (P + (n + 3) * P + 1))
  have hE1 : n + 2 ≤ E := by simp only [E]; omega
  have hT : wT n b + 2 ≤ (n + b + 2) ^ (E + 1) :=
    szAdd hq (szMono hq (wT_le_pow n b) hE1) (szMono hq (by rw [pow_one]; omega) (by omega))
  have hW' : wRN n b ≤ (n + b + 2) ^ (E + 1) := szMono hq hW (by omega)
  unfold certG'
  refine szMono hq (szAdd hq hT hW') ?_
  simp only [E, EG, P]
  nlinarith

lemma EG_mono {j n : ℕ} (h : j ≤ n) : EG j ≤ EG n := by
  unfold EG
  have := Nat.mul_le_mul (show 3 * j + 12 ≤ 3 * n + 12 by omega)
    (Nat.pow_le_pow_left (show j + 3 ≤ n + 3 by omega) 3)
  omega

/-- **The certificate bound is single exponential**: `certBound' n β ≤ (n + β + 2)^{5(n+3)⁴}`. -/
theorem certBound'_le : certBound' n b ≤ (n + b + 2) ^ (5 * (n + 3) ^ 4) := by
  have hq : 2 ≤ n + b + 2 := by omega
  have hterm : ∀ j ∈ Finset.range (n + 1), certG' j b ≤ (n + b + 2) ^ EG n := by
    intro j hj
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact (certG'_le_pow j b).trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (EG_mono hj')))
  calc certBound' n b ≤ ∑ _j ∈ Finset.range (n + 1), (n + b + 2) ^ EG n := Finset.sum_le_sum hterm
    _ = (n + 1) * (n + b + 2) ^ EG n := by simp
    _ ≤ (n + b + 2) ^ 1 * (n + b + 2) ^ EG n := Nat.mul_le_mul_right _ (by rw [pow_one]; omega)
    _ = (n + b + 2) ^ (1 + EG n) := by rw [pow_add]
    _ ≤ (n + b + 2) ^ (5 * (n + 3) ^ 4) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have hy : 27 ≤ (n + 3) ^ 3 := by
          have := Nat.pow_le_pow_left (show 3 ≤ n + 3 by omega) 3; simpa using this
        have e : (n + 3) ^ 4 = (n + 3) * (n + 3) ^ 3 := by ring
        unfold EG; rw [e]; nlinarith [hy]

end Size

/-! ### The decision procedure -/

/-- **The exponential search**: some quiver reached inside the box `max(β, 2)` has a certificate
with entries `≤ certBound' n β`. -/
def decideMA' (B : Mat n) : Bool :=
  decide (∃ M ∈ reach (max (maxAbs B) 2) B, certSearch (certBound' n (maxAbs B)) M = true)

/-- **Theorem D, exponential form.** For skew-symmetric `B`, `decideMA' B = true` if and only if
`B` is mutation-acyclic. -/
theorem decideMA'_iff {B : Mat n} (hB : IsSkew B) : decideMA' B = true ↔ MutationAcyclic B := by
  simp only [decideMA', decide_eq_true_eq]
  constructor
  · rintro ⟨M, hM, hc⟩
    obtain ⟨l, rfl⟩ := exists_seq_of_mem_reach hM
    obtain ⟨ks, hks⟩ := mutationAcyclic_of_certSearch hc
    exact ⟨l ++ ks, by rwa [mutateSeq_append]⟩
  · intro h
    obtain ⟨M, hr, hd⟩ := smallSeed' n B hB h (maxAbs B) (abs_le_maxAbs B)
    exact ⟨M, mem_reach hr, certSearch_of_smallData hd⟩


/-- **The search is exponential**: `decideMA'` examines at most `(n + β + 2)^{12(n+3)⁶}` pairs of a
quiver (from the breadth-first search) and a candidate certificate (two matrices with entries
`≤ certBound' n β` and a permutation), `β = max |b_ij|`. A check (`Certificate.check`) is a product
of `n` reflections and a root test by descent, of length at most the height of a row
(`≤ n · certBound' n β`), so it is also single exponential; this operation count is not
formalized (no cost model). -/
theorem decideMA'_search_le (B : Mat n) :
    (reach (max (maxAbs B) 2) B).card *
      ((matBox n (certBound' n (maxAbs B))).card ^ 2 * Fintype.card (Equiv.Perm (Fin n))) ≤
    (n + maxAbs B + 2) ^ (12 * (n + 3) ^ 6) := by
  set β := maxAbs B
  set q := n + β + 2 with hqd
  have hq : 2 ≤ q := by omega
  have h4 : 4 ≤ q ^ 2 := by nlinarith
  have hK : 2 * max β 2 + 1 ≤ q ^ 3 := by
    have h1 : 2 * max β 2 + 1 ≤ 2 * β + 5 := by omega
    have h3 : q ^ 3 = q * q ^ 2 := by ring
    have h5 : q * 4 ≤ q * q ^ 2 := Nat.mul_le_mul_left q h4
    rw [h3]; omega
  have hR : (reach (max β 2) B).card ≤ q ^ (3 * (n * n) + 1) :=
    (card_reach_le _ B).trans (szAdd hq (szPow hK (n * n)) (szOne hq _))
  have hX2 : 2 * certBound' n β + 1 ≤ q ^ (2 + 5 * (n + 3) ^ 4) := by
    have hX : certBound' n β ≤ q ^ (5 * (n + 3) ^ 4) := certBound'_le n β
    have h1 : 1 ≤ q ^ (5 * (n + 3) ^ 4) := szOne hq _
    have h5 : 4 * q ^ (5 * (n + 3) ^ 4) ≤ q ^ 2 * q ^ (5 * (n + 3) ^ 4) := Nat.mul_le_mul_right _ h4
    rw [pow_add]; omega
  have hM := (card_matBox_le n (certBound' n β)).trans (szPow hX2 (n * n))
  have hP : Fintype.card (Equiv.Perm (Fin n)) ≤ q ^ n := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)
  refine szMono hq (szMul hR (szMul (szPow hM 2) hP)) ?_
  have hw : n * n ≤ (n + 3) ^ 2 := by nlinarith
  have hz : 81 ≤ (n + 3) ^ 4 := by
    have := Nat.pow_le_pow_left (show 3 ≤ n + 3 by omega) 4; simpa using this
  have e6 : (n + 3) ^ 6 = (n + 3) ^ 2 * (n + 3) ^ 4 := by ring
  have hwz := Nat.mul_le_mul hw (le_refl ((n + 3) ^ 4))
  have hw9 : 9 ≤ (n + 3) ^ 2 := by nlinarith
  rw [e6]
  nlinarith

end QuiverMutation
