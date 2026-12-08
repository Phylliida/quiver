import QuiverMutation.FiniteType.Covering
import QuiverMutation.FiniteType.BGZBase
import QuiverMutation.FK.Transport
import QuiverMutation.CKFin.Finite

/-!
# Theorem 2b, assembly (FZFT): 2-finite ⇒ finitely many cluster variables

The joint system: a state is a pair (seed with cluster of the principal-coefficient pattern at `B⁰`,
seed `(B; C)` of the pattern at an acyclic `Q` with positive definite Cartan form), mutated simultaneously.
The shadow is the second component. `Covering.lean` (Newman's lemma + lifting of green normal-form paths)
shows that reachable states are determined by their shadows, and there are finitely many shadows
(`c`-vectors are roots of the positive definite form). The rank-2 relations and the potential are the
inputs `Rank2Facts` and the potential hypothesis, discharged in `Finite2b.lean`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- The rank-2 relations (`Rank2.lean`). -/
structure Rank2Facts (n : ℕ) : Prop where
  sq : ∀ (t : Seed n), IsSkew t.B → ∀ k l, k ≠ l → t.B k l = 0 → (t.mutate k).mutate l = (t.mutate l).mutate k
  pent : ∀ (t : Seed n), IsSkew t.B → ∀ k l, k ≠ l → |t.B k l| = 1 →
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l)
  csq : ∀ (t : CSeed n), IsSkew t.s.B → ∀ k l, k ≠ l → t.s.B k l = 0 →
    (t.mutate k).mutate l = (t.mutate l).mutate k
  cpent : ∀ (t : CSeed n), IsSkew t.s.B → ∀ k l, k ≠ l → |t.s.B k l| = 1 → (∀ i, t.x i ≠ 0) →
    (t.mutate k).x k ≠ 0 → (t.mutate l).x l ≠ 0 → ((t.mutate k).mutate l).x l ≠ 0 →
    ((t.mutate l).mutate k).x k ≠ 0 →
    ((t.mutate k).mutate l).mutate k = ((t.mutate l).mutate k).perm (Equiv.swap k l)

/-! ### The joint system -/

/-- Joint states. -/
abbrev JS (n : ℕ) := CSeed n × Seed n

/-- Simultaneous mutation. -/
noncomputable def jmu (k : Fin n) (s : JS n) : JS n := (s.1.mutate k, s.2.mutate k)

/-- Simultaneous relabelling. -/
noncomputable def jact (σ : Equiv.Perm (Fin n)) (s : JS n) : JS n := (s.1.perm σ, s.2.perm σ)

/-- The invariant: equal exchange matrices; the components are relabelled seeds of the two patterns. -/
def JInv (B0 Q : Mat n) (s : JS n) : Prop :=
  s.1.s.B = s.2.B ∧ (∃ (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)), s.1 = (clusOf B0 ks).perm σ) ∧
    ∃ (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)), s.2 = (seedOf Q ks).perm σ

section Joint

variable {B0 Q : Mat n}

lemma clusOf_perm_mutate (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ((clusOf B0 ks).perm σ).mutate k = (clusOf B0 (ks ++ [σ k])).perm σ := by
  rw [CSeed.mutate_perm, clusOf_append_singleton]

lemma seedOf_perm_mutate (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)) (k : Fin n) :
    ((seedOf Q ks).perm σ).mutate k = (seedOf Q (ks ++ [σ k])).perm σ := by
  rw [Seed.mutate_perm, seedOf_append_singleton]

lemma jInv_mu {s : JS n} (h : JInv B0 Q s) (k : Fin n) : JInv B0 Q (jmu k s) := by
  obtain ⟨hB, ⟨ks, σ, h1⟩, ⟨ks', σ', h2⟩⟩ := h
  refine ⟨?_, ⟨ks ++ [σ k], σ, ?_⟩, ⟨ks' ++ [σ' k], σ', ?_⟩⟩
  · simp only [jmu, CSeed.mutate, Seed.mutate, hB]
  · simp only [jmu, h1, clusOf_perm_mutate]
  · simp only [jmu, h2, seedOf_perm_mutate]

lemma jInv_act {s : JS n} (h : JInv B0 Q s) (τ : Equiv.Perm (Fin n)) : JInv B0 Q (jact τ s) := by
  obtain ⟨hB, ⟨ks, σ, h1⟩, ⟨ks', σ', h2⟩⟩ := h
  refine ⟨?_, ⟨ks, σ * τ, ?_⟩, ⟨ks', σ' * τ, ?_⟩⟩
  · simp only [jact, CSeed.perm_s, Seed.perm_B, hB]
  · simp only [jact, h1, CSeed.perm_perm]
  · simp only [jact, h2, Seed.perm_perm]

/-- Cluster variables of reachable states are nonzero. -/
lemma jInv_x_ne_zero (hB0 : IsSkew B0) {s : JS n} (h : JInv B0 Q s) (i : Fin n) : s.1.x i ≠ 0 := by
  obtain ⟨-, ⟨ks, σ, h1⟩, -⟩ := h
  rw [h1, CSeed.perm_x]; exact FK.clusOf_x_ne_zero hB0 ks _

lemma jInv_skew (hB0 : IsSkew B0) {s : JS n} (h : JInv B0 Q s) : IsSkew s.1.s.B := by
  obtain ⟨-, ⟨ks, σ, h1⟩, -⟩ := h
  rw [h1]
  have := mutateSeq_isSkew ks hB0
  intro i j; simp only [CSeed.perm_s, Seed.perm_B, relabel_apply, clusOf_s, seedOf_B]; exact this _ _

lemma seed_mutate_C_self (t : Seed n) (k i : Fin n) : (t.mutate k).C i k = -t.C i k := by
  simp [Seed.mutate]

lemma seed_mutate_C_ne (t : Seed n) {k j : Fin n} (h : j ≠ k) (i : Fin n) :
    (t.mutate k).C i j = t.C i j + pos (t.C i k) * pos (t.B k j) - pos (-t.C i k) * pos (-t.B k j) := by
  simp [Seed.mutate, h]

lemma seed_mutate_B (t : Seed n) (k : Fin n) : (t.mutate k).B = mutate k t.B := rfl

section Hyp

variable (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)

include hB0 in
lemma jmumu {s : JS n} (h : JInv B0 Q s) (k : Fin n) : jmu k (jmu k s) = s := by
  obtain ⟨-, ⟨ks, σ, h1⟩, -⟩ := h
  obtain ⟨a, b⟩ := s
  simp only [jmu] at h1 ⊢
  refine Prod.ext ?_ (Seed.mutate_mutate b k)
  subst h1
  rw [CSeed.mutate_perm, CSeed.mutate_perm, CSeed.mutate_mutate _ _ ?_ (FK.clusOf_x_ne_zero hB0 ks _)
    (FK.clusOf_exch_ne_zero hB0 ks _)]
  have := mutateSeq_isSkew ks hB0 (σ k) (σ k)
  simp only [clusOf_s, seedOf_B]; omega

include hQ hup in
lemma jsign {s : JS n} (h : JInv B0 Q s) (k : Fin n) :
    (∀ i, 0 ≤ s.2.C i k) ∨ (∀ i, s.2.C i k ≤ 0) := by
  obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
  rw [h2]
  rcases cvec_signCoherent hQ hup ks (σ k) with h | h
  · exact Or.inl fun i => h i
  · exact Or.inr fun i => h i

include hQ hup in
lemma jinj {s : JS n} (h : JInv B0 Q s) : Function.Injective fun j i => s.2.C i j := by
  obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
  intro j1 j2 hj
  by_contra hne
  have hne' : σ j1 ≠ σ j2 := fun e => hne (σ.injective e)
  have hcol : (seedOf Q ks).cvec (σ j1) = (seedOf Q ks).cvec (σ j2) := by
    funext i; have := congrFun hj i; simp only [h2, Seed.perm_C] at this; exact this
  have hx := cvec_indep hQ hup ks (Pi.single (σ j1) 1 - Pi.single (σ j2) 1) (by
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hcol, sub_self])
  have := congrFun hx (σ j1)
  simp [Pi.single_apply, hne'] at this

end Hyp

lemma pos_of_nonneg' {x : ℤ} (h : 0 ≤ x) : pos x = x := by unfold pos; omega
lemma pos_of_nonpos' {x : ℤ} (h : x ≤ 0) : pos x = 0 := by unfold pos; omega

lemma jInv_skew2 (hQ : IsSkew Q) {s : JS n} (h : JInv B0 Q s) : IsSkew s.2.B := by
  obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
  rw [h2]; intro i j; simp only [Seed.perm_B, relabel_apply, seedOf_B]
  exact mutateSeq_isSkew ks hQ _ _

/-- Local confluence when `b_kl = 0`. -/
lemma conf_zero (R : Rank2Facts n) (hB0 : IsSkew B0) (hQ : IsSkew Q) {s : JS n} (h : JInv B0 Q s)
    {k l : Fin n} (hkl : k ≠ l) (h0 : s.2.B k l = 0) (hk : GreenAt Prod.snd s k)
    (hl : GreenAt Prod.snd s l) :
    GreenPath jmu Prod.snd s [k, l] ∧ GreenPath jmu Prod.snd s [l, k] ∧
      runS jmu s [k, l] = jact 1 (runS jmu s [l, k]) := by
  have hs2 := jInv_skew2 hQ h
  have h0' : s.2.B l k = 0 := by rw [hs2 k l, h0, neg_zero]
  refine ⟨⟨hk, fun i => ?_, trivial⟩, ⟨hl, fun i => ?_, trivial⟩, ?_⟩
  · show 0 ≤ (s.2.mutate k).C i l
    rw [seed_mutate_C_ne _ (Ne.symm hkl), h0]; simp only [pos, max_self, neg_zero, mul_zero, sub_zero,
      add_zero]; exact hl i
  · show 0 ≤ (s.2.mutate l).C i k
    rw [seed_mutate_C_ne _ hkl, h0']; simp only [pos, max_self, neg_zero, mul_zero, sub_zero,
      add_zero]; exact hk i
  · have e1 : s.1.s.B k l = 0 := by rw [h.1, h0]
    simp only [runS_cons, runS_nil, jmu, jact, CSeed.perm_one, Seed.perm_one]
    rw [R.csq s.1 (jInv_skew hB0 h) k l hkl e1, R.sq s.2 hs2 k l hkl h0]

/-- Local confluence when `b_kl = 1`: green paths `k, l, k` and `l, k`. -/
lemma conf_one (R : Rank2Facts n) (hB0 : IsSkew B0) (hQ : IsSkew Q) {s : JS n} (h : JInv B0 Q s)
    {k l : Fin n} (hkl : k ≠ l) (h1 : s.2.B k l = 1) (hk : GreenAt Prod.snd s k)
    (hl : GreenAt Prod.snd s l) :
    GreenPath jmu Prod.snd s [k, l, k] ∧ GreenPath jmu Prod.snd s [l, k] ∧
      runS jmu s [k, l, k] = jact (Equiv.swap k l) (runS jmu s [l, k]) := by
  have hs2 := jInv_skew2 hQ h
  have h1' : s.2.B l k = -1 := by rw [hs2 k l, h1]
  have hc : ∀ i, (s.2.mutate k).C i l = s.2.C i l + s.2.C i k := fun i => by
    have e1 : pos (s.2.C i k) = s.2.C i k := pos_of_nonneg' (hk i)
    have e2 : pos (-s.2.C i k) = 0 := pos_of_nonpos' (by linarith [hk i])
    rw [seed_mutate_C_ne _ (Ne.symm hkl), h1, e1, e2]; simp [pos]
  have gl : ∀ i, 0 ≤ (s.2.mutate k).C i l := fun i => by rw [hc]; linarith [hk i, hl i]
  refine ⟨⟨hk, gl, fun i => ?_, trivial⟩, ⟨hl, fun i => ?_, trivial⟩, ?_⟩
  · show 0 ≤ ((s.2.mutate k).mutate l).C i k
    have e3 : pos ((s.2.mutate k).C i l) = (s.2.mutate k).C i l := pos_of_nonneg' (gl i)
    have e4 : pos (-(s.2.mutate k).C i l) = 0 := pos_of_nonpos' (by linarith [gl i])
    rw [seed_mutate_C_ne _ hkl, seed_mutate_C_self, seed_mutate_B, mutate_apply_k_right, h1', e3, e4, hc]
    simp [pos]; linarith [hl i]
  · show 0 ≤ (s.2.mutate l).C i k
    have e1 : pos (s.2.C i l) = s.2.C i l := pos_of_nonneg' (hl i)
    have e2 : pos (-s.2.C i l) = 0 := pos_of_nonpos' (by linarith [hl i])
    rw [seed_mutate_C_ne _ hkl, h1', e1, e2]
    simp [pos]; exact hk i
  · have e1 : |s.1.s.B k l| = 1 := by rw [h.1, h1]; rfl
    have hx := jInv_x_ne_zero hB0 h
    have hI1 := jInv_mu h k
    have hI2 := jInv_mu h l
    simp only [runS_cons, runS_nil, jmu, jact]
    rw [R.cpent s.1 (jInv_skew hB0 h) k l hkl e1 hx (jInv_x_ne_zero hB0 hI1 k) (jInv_x_ne_zero hB0 hI2 l)
      (jInv_x_ne_zero hB0 (jInv_mu hI1 l) l) (jInv_x_ne_zero hB0 (jInv_mu hI2 k) k),
      R.pent s.2 hs2 k l hkl (by rw [h1]; rfl)]

/-- Local confluence of green mutations in the joint system. -/
lemma jconf (R : Rank2Facts n) (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : PosDef (cartan Q)) {s : JS n} (h : JInv B0 Q s) {k l : Fin n} (hkl : k ≠ l)
    (hk : GreenAt Prod.snd s k) (hl : GreenAt Prod.snd s l) :
    ∃ (p q : List (Fin n)) (σ : Equiv.Perm (Fin n)), GreenPath jmu Prod.snd s (k :: p) ∧
      GreenPath jmu Prod.snd s (l :: q) ∧ runS jmu s (k :: p) = jact σ (runS jmu s (l :: q)) := by
  have hb : ∀ a b, |s.2.B a b| ≤ 1 := by
    obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
    intro a b; rw [h2]; simp only [Seed.perm_B, relabel_apply, seedOf_B]
    exact twoFinite_of_posDef hQ hup hpd ks _ _
  have hs2 := jInv_skew2 hQ h
  have hkl' := hb k l
  rw [abs_le] at hkl'
  rcases (show s.2.B k l = 0 ∨ s.2.B k l = 1 ∨ s.2.B k l = -1 by omega) with h0 | h1 | h1
  · obtain ⟨g1, g2, e⟩ := conf_zero R hB0 hQ h hkl h0 hk hl
    exact ⟨[l], [k], 1, g1, g2, e⟩
  · obtain ⟨g1, g2, e⟩ := conf_one R hB0 hQ h hkl h1 hk hl
    exact ⟨[l, k], [k], Equiv.swap k l, g1, g2, e⟩
  · have h1' : s.2.B l k = 1 := by rw [hs2 k l, h1, neg_neg]
    obtain ⟨g1, g2, e⟩ := conf_one R hB0 hQ h (Ne.symm hkl) h1' hl hk
    refine ⟨[l], [k, l], Equiv.swap l k, g2, g1, ?_⟩
    rw [e]; simp only [jact, CSeed.perm_perm, Seed.perm_perm, Equiv.swap_mul_self, CSeed.perm_one,
      Seed.perm_one]

/-- Finitely many shadows. -/
lemma shadows_finite (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : PosDef (cartan Q)) :
    {t : Seed n | ∃ (ks : List (Fin n)) (σ : Equiv.Perm (Fin n)), t = (seedOf Q ks).perm σ}.Finite := by
  classical
  have hF : {x : Vec n | CKFin.SuppIn Finset.univ x ∧ bil (cartan Q) x x ≤ 2}.Finite :=
    CKFin.finite_of_posDefOn Finset.univ (cartan Q) (cartan_symm hQ) (fun x _ hx => hpd x hx) 2
  set F := {x : Vec n | CKFin.SuppIn Finset.univ x ∧ bil (cartan Q) x x ≤ 2}
  set T : Set ℤ := Set.Icc (-1) 1
  have hT : T.Finite := Set.finite_Icc _ _
  have hBset : (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n => T).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => hT
  have hCset : (Set.pi Set.univ fun _ : Fin n => F).Finite := Set.Finite.pi fun _ => hF
  refine ((hBset.prod hCset).image fun p => (⟨p.1, fun i j => p.2 j i⟩ : Seed n)).subset ?_
  rintro t ⟨ks, σ, rfl⟩
  refine ⟨⟨(relabel σ (mutateSeq ks Q) : Mat n), fun j i => (seedOf Q ks).C i (σ j)⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i _ j _
    simp only [T, Set.mem_Icc, relabel_apply]
    have := twoFinite_of_posDef hQ hup hpd ks (σ i) (σ j)
    rw [abs_le] at this; exact this
  · intro j _
    refine ⟨fun i hi => absurd (Finset.mem_univ i) hi, ?_⟩
    obtain ⟨hdiag, -, -⟩ := cGram_admissible hQ hup ks
    have := hdiag (σ j)
    simp only [cGram] at this
    exact le_of_eq this
  · simp only [Seed.perm, seedOf_B]

lemma runS_fst (s : JS n) (ks : List (Fin n)) :
    (runS jmu s ks).1 = ks.foldl (fun t k => t.mutate k) s.1 := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (jmu k s)

/-- **Theorem 2b, core (finitely many seeds)**: with the rank-2 relations and a green potential, a skew `B⁰`
mutation equivalent to an acyclic upper labelled `Q` with positive definite Cartan form has finitely many
seeds (principal coefficients, labelled seeds). -/
theorem finite_seeds_core (R : Rank2Facts n) (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : PosDef (cartan Q)) (hm : MutEquiv B0 Q) {Φ : Mat n → ℕ}
    (hΦperm : ∀ (C : Mat n) (σ : Equiv.Perm (Fin n)), Φ (fun i j => C i (σ j)) = Φ C)
    (hΦ : ∀ (ks : List (Fin n)) (k : Fin n), (∀ i, 0 ≤ (seedOf Q ks).C i k) →
      Φ (seedOf Q (ks ++ [k])).C < Φ (seedOf Q ks).C) :
    (Set.range (clusOf B0)).Finite := by
  obtain ⟨ks1, π, hks1⟩ := hm
  set b0 : Seed n := (seedOf Q (ks1.reverse.map π)).perm π with hb0
  have hb0B : b0.B = B0 := by
    rw [hb0, Seed.perm_B, seedOf_B, relabel_mutateSeq, ← hks1, mutateSeq_reverse]
  set s0 : JS n := (clusOf B0 [], b0) with hs0
  have h0 : JInv B0 Q s0 := ⟨by rw [hs0, hb0B]; rfl, ⟨[], 1, rfl⟩, ⟨_, π, rfl⟩⟩
  have H : CovHyp jmu jact Prod.snd (JInv B0 Q) Φ :=
    { mu_I := fun s k h => jInv_mu h k
      act_I := fun s σ h => jInv_act h σ
      mumu := fun s k h => jmumu hB0 h k
      act_one := fun s => rfl
      act_mul := fun s σ τ => rfl
      mu_act := fun s σ k _ => by simp only [jmu, jact, CSeed.mutate_perm, Seed.mutate_perm]
      sh_mu := fun s k _ => rfl
      sh_act := fun s σ => rfl
      sign := fun s k h => jsign hQ hup h k
      pot_perm := hΦperm
      pot := fun s k h hk => by
        obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
        have hk' : ∀ i, 0 ≤ (seedOf Q ks).C i (σ k) := fun i => by
          have := hk i; simp only [h2, Seed.perm_C] at this; exact this
        have e : (jmu k s).2 = (seedOf Q (ks ++ [σ k])).perm σ := by
          simp only [jmu, h2, seedOf_perm_mutate]
        rw [e, h2]
        show Φ (fun i j => (seedOf Q (ks ++ [σ k])).C i (σ j)) < Φ (fun i j => (seedOf Q ks).C i (σ j))
        rw [hΦperm, hΦperm]; exact hΦ ks (σ k) hk'
      conf := fun s k l h hkl hk hl => jconf R hB0 hQ hup hpd h hkl hk hl
      inj := fun s h => jinj hQ hup h }
  -- reachable states are finite
  set Reach := {s : JS n | ∃ ks, s = runS jmu s0 ks} with hReach
  have hfin : Reach.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.snd) ((shadows_finite hQ hup hpd).subset ?_) ?_
    · rintro t ⟨s, ⟨ks, rfl⟩, rfl⟩
      exact (H.runS_I h0 ks).2.2
    · rintro s ⟨ks1', rfl⟩ s' ⟨ks2', rfl⟩ he
      exact H.sh_injective h0 ks1' ks2' he
  refine (hfin.image Prod.fst).subset ?_
  rintro t ⟨ks, rfl⟩
  exact ⟨runS jmu s0 ks, ⟨ks, rfl⟩, by rw [runS_fst]; rfl⟩

/-- **Theorem 2b, core (finitely many cluster variables)**. -/
theorem finite_clusterVar_core (R : Rank2Facts n) (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : PosDef (cartan Q)) (hm : MutEquiv B0 Q) {Φ : Mat n → ℕ}
    (hΦperm : ∀ (C : Mat n) (σ : Equiv.Perm (Fin n)), Φ (fun i j => C i (σ j)) = Φ C)
    (hΦ : ∀ (ks : List (Fin n)) (k : Fin n), (∀ i, 0 ≤ (seedOf Q ks).C i k) →
      Φ (seedOf Q (ks ++ [k])).C < Φ (seedOf Q ks).C) :
    {z | IsClusterVar B0 z}.Finite := by
  refine ((finite_seeds_core R hB0 hQ hup hpd hm hΦperm hΦ).biUnion fun t _ =>
    Set.finite_range t.x).subset ?_
  rintro z ⟨ks, l, rfl⟩
  exact Set.mem_biUnion (x := clusOf B0 ks) ⟨ks, rfl⟩ ⟨l, rfl⟩

end Joint

end FiniteType

end QuiverMutation
