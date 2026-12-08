import QuiverMutation.GIUp.Canon
import QuiverMutation.GIUp.HME
import QuiverMutation.GIUp.Greedy
import QuiverMutation.CK.Full

/-!
# Comparing two connected acyclic quivers with the oracle

`testT iso x y` (for `x = ⟨m, R⟩`, `y = ⟨m', R'⟩`): if the sizes differ, NO; otherwise compute the canonical form
`C = canonC R 0` and, for each vertex `v'` of `R'`, ask the oracle whether `canonC R' v'` is a relabelling of `C`.

**`testT_iff`**: for connected acyclic skew `R`, `R'` and a correct oracle, `testT` accepts iff `R` and `R'` are
mutation equivalent. (⇐) By Caldero–Keller (`CK.mutEquiv_iff_reflEquiv`) `R` reflects to `relabel π R'`; then
`canonC R 0` and `relabel π (canonC R' (π 0))` are reflection equivalent and have `0` as only possible source, so
they are equal by uniqueness of the rooted normal form (`eq_of_tw`). (⇒) Canonical forms are reflections of their inputs.

At most `m'` oracle calls, each on two canonical forms, whose entries are those of `R`, `R'` up to sign.
-/

namespace QuiverMutation

namespace GIUp

open Matrix CKFin OCosted

variable {β : Type}

/-- Some element of `l` passes the test (tests run in order until one passes). -/
def anyO (l : List β) (t : β → OCosted Bool) : OCosted Bool := findO t l >>= fun o => pure o.isSome

lemma val_anyO (l : List β) (t : β → OCosted Bool) :
    (anyO l t).val = true ↔ ∃ b ∈ l, (t b).val = true := by
  simp only [anyO, val_bind, val_pure, val_findO, List.find?_isSome]

/-- **The oracle test for two connected acyclic quivers.** -/
def testT (iso : (m : ℕ) → Mat m → Mat m → Bool) (x y : Σ m, Mat m) : OCosted Bool :=
  if h : x.1 = y.1 then
    if hm : 0 < x.1 then
      liftC (canonC x.2 ⟨0, hm⟩) >>= fun C =>
      anyO (List.finRange y.1) fun v' =>
        liftC (canonC y.2 v') >>= fun C' => ask iso y.1 (reidx (finCongr h).symm C) C'
    else pure true
  else pure false

lemma reidx_finCongr_rfl {m : ℕ} (A : Mat m) : reidx (finCongr (rfl : m = m)).symm A = A := by
  ext a b; simp

lemma isSource_relabel {m : ℕ} {M : Mat m} (π : Equiv.Perm (Fin m)) {u : Fin m} (h : IsSource (relabel π M) u) :
    IsSource M (π u) := by
  intro j
  have := h (π.symm j)
  simpa using this

/-- **Correctness of the test.** -/
theorem testT_iff {iso : (m : ℕ) → Mat m → Mat m → Bool} (hiso : IsoOracle iso) {x y : Σ m, Mat m}
    (hx : IsSkew x.2) (hy : IsSkew y.2) (hxa : IsAcyclic x.2) (hya : IsAcyclic y.2)
    (hxc : IsConnected x.2) (hyc : IsConnected y.2) :
    (testT iso x y).val = true ↔ HME x y := by
  obtain ⟨m, R⟩ := x
  obtain ⟨m', R'⟩ := y
  simp only at hx hy hxa hya hxc hyc
  by_cases h : m = m'
  · subst h
    rw [hme_iff_mutEquiv]
    by_cases hm : 0 < m
    · unfold testT
      rw [dif_pos rfl, dif_pos hm, val_bind, val_anyO]
      simp only [val_bind, val_liftC, val_ask, reidx_finCongr_rfl, List.mem_finRange, true_and]
      set C := (canonC R ⟨0, hm⟩).val
      have hC : IsSkew C := canonC_isSkew hx _
      constructor
      · rintro ⟨v', hv'⟩
        obtain ⟨π, hπ⟩ := (hiso m C _ hC (canonC_isSkew hy v')).1 hv'
        have h1 : MutEquiv R C := mutEquiv_of_reflEquiv (reflEquiv_of_reflTransGen (canonC_refl R _))
        have h2 : MutEquiv C (canonC R' v').val := ⟨[], π.symm, by rw [← hπ, relabel_symm]; rfl⟩
        have h3 : MutEquiv R' (canonC R' v').val :=
          mutEquiv_of_reflEquiv (reflEquiv_of_reflTransGen (canonC_refl R' v'))
        exact (h1.trans h2).trans h3.symm
      · intro hme
        obtain ⟨π, hπ⟩ := (CK.mutEquiv_iff_reflEquiv hx hxa hya).1 hme
        refine ⟨π ⟨0, hm⟩, ?_⟩
        set C' := (canonC R' (π ⟨0, hm⟩)).val
        have hchain : Relation.ReflTransGen ReflStep C (relabel π C') :=
          (reflTransGen_symm (canonC_refl R _)).trans (hπ.trans (reflTransGen_relabel π (canonC_refl R' _)))
        obtain ⟨p, hp⟩ := tw_of_reflTransGen hC hchain
        have hR : Ranked C := canonC_ranked hx (ranked_of_isAcyclic hx hxa) _
        have heq : C = relabel π C' :=
          eq_of_tw hC (isSkew_relabel (canonC_isSkew hy _) π) hR hp (canonC_sources hx hxc _)
            (fun u hu => π.injective (canonC_sources hy hyc _ _ (isSource_relabel π hu)))
        rw [hiso m C C' hC (canonC_isSkew hy _)]
        exact ⟨π.symm, by rw [heq, relabel_symm]⟩
    · have hm0 : m = 0 := by omega
      subst hm0
      unfold testT
      rw [dif_pos rfl, dif_neg hm, val_pure]
      have : R = R' := by ext a; exact a.elim0
      rw [this]; exact iff_of_true rfl ⟨[], 1, rfl⟩
  · simp only [testT, dif_neg h, val_pure, Bool.false_eq_true, false_iff]
    exact fun hme => h hme.size_eq

/-! ### Steps and queries -/

/-- The steps of a canonical form on `m` vertices. -/
def cCanon (m : ℕ) : ℕ := m * m * cPush m

lemma cost_testT_le (iso : (m : ℕ) → Mat m → Mat m → Bool) (x y : Σ m, Mat m) :
    (testT iso x y).cost ≤ cCanon x.1 + y.1 * (cCanon y.1 + 2 * y.1 * y.1) := by
  unfold testT
  split_ifs with h hm
  · simp only [anyO, cost_bind, cost_liftC, cost_pure, add_zero, val_liftC]
    have h1 := cost_canonC_le x.2 ⟨0, hm⟩
    have h2 := cost_findO_le (fun v' => liftC (canonC y.2 v') >>= fun C' =>
      ask iso y.1 (reidx (finCongr h).symm (canonC x.2 ⟨0, hm⟩).val) C') (cCanon y.1 + 2 * y.1 * y.1)
      (List.finRange y.1) (fun v' _ => by
        simp only [cost_bind, cost_liftC, cost_ask]
        have := cost_canonC_le y.2 v'
        unfold cCanon; omega)
    simp only [List.length_finRange] at h2
    unfold cCanon at *; omega
  · simp
  · simp

lemma queries_testT_length (iso : (m : ℕ) → Mat m → Mat m → Bool) (x y : Σ m, Mat m) :
    (testT iso x y).queries.length ≤ y.1 := by
  unfold testT
  split_ifs with h hm
  · simp only [anyO, queries_bind, queries_liftC, queries_pure, List.nil_append, List.append_nil]
    have := queries_findO_length (fun v' => liftC (canonC y.2 v') >>= fun C' =>
      ask iso y.1 (reidx (finCongr h).symm (canonC x.2 ⟨0, hm⟩).val) C') 1 (List.finRange y.1)
      (fun v' _ => by simp)
    simpa using this
  · simp
  · simp

/-- Every query is on `y.1` vertices, with entries bounded by those of the inputs. -/
lemma queries_testT_mem (iso : (m : ℕ) → Mat m → Mat m → Bool) {x y : Σ m, Mat m} (hx : IsSkew x.2)
    (hy : IsSkew y.2) {X : ℤ} (hxX : ∀ i j, |x.2 i j| ≤ X) (hyX : ∀ i j, |y.2 i j| ≤ X) :
    ∀ q ∈ (testT iso x y).queries, q.1 = y.1 ∧ (∀ i j, |q.2.1 i j| ≤ X) ∧ (∀ i j, |q.2.2 i j| ≤ X) := by
  intro q hq
  unfold testT at hq
  split_ifs at hq with h hm
  · simp only [anyO, queries_bind, queries_liftC, queries_pure, List.nil_append, List.append_nil,
      val_liftC] at hq
    obtain ⟨v', -, hv'⟩ := queries_findO_mem _ _ q hq
    simp only [queries_bind, queries_liftC, queries_ask, List.nil_append, List.mem_singleton] at hv'
    subst hv'
    refine ⟨rfl, fun i j => ?_, fun i j => ?_⟩
    · simp only [reidx_apply]
      rw [canonC_abs hx]; exact hxX _ _
    · show |(canonC y.2 v').val i j| ≤ X
      rw [canonC_abs hy]; exact hyX _ _
  · simp at hq
  · simp at hq

end GIUp

end QuiverMutation
