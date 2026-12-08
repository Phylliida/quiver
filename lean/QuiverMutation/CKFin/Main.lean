import QuiverMutation.CKFin.Atilde
import QuiverMutation.CKFin.Frame
import QuiverMutation.CKFin.Graph
import QuiverMutation.CKFin.BGP
import QuiverMutation.ConnMut
import QuiverMutation.Axioms.FiniteType

/-!
# The Caldero–Keller theorem for quivers of finite and affine type (CKFin)

**`calderoKeller_psd`**: two acyclic quivers `Q`, `Q'` that are mutation equivalent are reflection
equivalent (related by reflections at sinks and sources, up to relabelling), provided `cartan Q` is
positive semidefinite (finite or affine type, possibly disconnected). This is [CK, Thm 4] (P. Caldero,
B. Keller, *From triangulated categories to cluster algebras II*, Ann. Sci. ENS 39 (2006); arXiv:
math/0510251) restricted to positive semidefinite Cartan forms.

Proof (no classification of Dynkin or affine diagrams):
* components: a disconnected quiver splits into two blocks (`disconnected_split`), mutation acts on
  the blocks separately (`mutateSeq_glue`), and reflection equivalence glues (`reflEquiv_glue`);
* connected: transport data `L` (`exists_transport`, Fomin–Neville proper orders; a topological order of
  `Q'` lies in `Λ`) and Deodhar–Dyer (`same_graph`) give the same weighted graph;
* if the graph is a forest, BGP (`bgp`) finishes; otherwise the graph is one `n`-cycle with weights `1`
  (`cycle_of_not_forest`), and the Coxeter polynomial at `2` (`chi2`) fixes `{p, q}` (`atilde_mutEquiv`),
  which determines the reflection class (`atilde_reflEquiv_iff`).
-/

namespace QuiverMutation

namespace CKFin

open Matrix

variable {n : ℕ}

/-! ### Relabelling -/

lemma cartan_relabel (σ : Equiv.Perm (Fin n)) (B : Mat n) :
    cartan (relabel σ B) = relabel σ (cartan B) := by
  ext a b; simp [cartan, σ.injective.eq_iff]

lemma bil_relabel_self (σ : Equiv.Perm (Fin n)) (S : Mat n) (x : Vec n) :
    bil (relabel σ S) x x = bil S (fun i => x (σ.symm i)) (fun i => x (σ.symm i)) := by
  rw [bil_eq_sum, bil_eq_sum]
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp

lemma psd_relabel {B : Mat n} (h : ∀ x : Vec n, 0 ≤ bil (cartan B) x x) (σ : Equiv.Perm (Fin n)) :
    ∀ x : Vec n, 0 ≤ bil (cartan (relabel σ B)) x x := by
  intro x; rw [cartan_relabel, bil_relabel_self]; exact h _

lemma mutEquiv_relabel_left {Q Q' : Mat n} (h : MutEquiv Q Q') (σ : Equiv.Perm (Fin n)) :
    MutEquiv (relabel σ Q) Q' := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks.map σ.symm, σ.trans π, ?_⟩
  have := relabel_mutateSeq σ (ks.map σ.symm) Q
  rw [List.map_map] at this
  have hid : (σ ∘ σ.symm) = id := by funext x; simp
  rw [hid, List.map_id] at this
  rw [← this, hks, relabel_relabel]

lemma mutEquiv_relabel_right {Q Q' : Mat n} (h : MutEquiv Q Q') (τ : Equiv.Perm (Fin n)) :
    MutEquiv Q (relabel τ Q') := by
  obtain ⟨ks, π, hks⟩ := h
  refine ⟨ks, π.trans τ.symm, ?_⟩
  rw [hks, relabel_relabel]
  congr 1; ext x; simp

/-! ### Gluing -/

section Glue

variable {k m : ℕ}

lemma cartan_glue (A1 : Mat k) (A2 : Mat m) : cartan (glue A1 A2) = glue (cartan A1) (cartan A2) := by
  ext i j
  induction i using Fin.addCases with
  | left i => induction j using Fin.addCases with
    | left j => simp [cartan, Fin.castAdd_inj]
    | right j => simp [cartan, castAdd_ne_natAdd]
  | right i => induction j using Fin.addCases with
    | left j => simp [cartan, natAdd_ne_castAdd]
    | right j => simp [cartan, Fin.natAdd_inj]

lemma bil_glue_append_left (S1 : Mat k) (S2 : Mat m) (x : Vec k) :
    bil (glue S1 S2) (Fin.append x 0) (Fin.append x 0) = bil S1 x x := by
  rw [bil_eq_sum, bil_eq_sum, Fin.sum_univ_add]
  simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma bil_glue_append_right (S1 : Mat k) (S2 : Mat m) (x : Vec m) :
    bil (glue S1 S2) (Fin.append 0 x) (Fin.append 0 x) = bil S2 x x := by
  rw [bil_eq_sum, bil_eq_sum, Fin.sum_univ_add]
  simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma reflStep_glue_left {A A' : Mat k} (B : Mat m) (h : ReflStep A A') :
    ReflStep (glue A B) (glue A' B) := by
  obtain ⟨a, ha, rfl⟩ := h
  refine ⟨Fin.castAdd m a, ?_, (mutate_glue_left A B a).symm⟩
  rcases ha with ha | ha
  · left; intro j
    induction j using Fin.addCases with
    | left j => simpa using ha j
    | right j => simp
  · right; intro j
    induction j using Fin.addCases with
    | left j => simpa using ha j
    | right j => simp

lemma reflStep_glue_right (A : Mat k) {B B' : Mat m} (h : ReflStep B B') :
    ReflStep (glue A B) (glue A B') := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨Fin.natAdd k b, ?_, (mutate_glue_right A B b).symm⟩
  rcases hb with hb | hb
  · left; intro j
    induction j using Fin.addCases with
    | left j => simp
    | right j => simpa using hb j
  · right; intro j
    induction j using Fin.addCases with
    | left j => simp
    | right j => simpa using hb j

lemma reflTransGen_glue {A A' : Mat k} {B B' : Mat m} (hA : Relation.ReflTransGen ReflStep A A')
    (hB : Relation.ReflTransGen ReflStep B B') :
    Relation.ReflTransGen ReflStep (glue A B) (glue A' B') := by
  have h1 : Relation.ReflTransGen ReflStep (glue A B) (glue A' B) := by
    induction hA with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (reflStep_glue_left B hs)
  have h2 : Relation.ReflTransGen ReflStep (glue A' B) (glue A' B') := by
    induction hB with
    | refl => exact .refl
    | tail _ hs ih => exact ih.tail (reflStep_glue_right A' hs)
  exact h1.trans h2

lemma reflEquiv_glue {A1 M1 : Mat k} {A2 M2 : Mat m} (h1 : ReflEquiv A1 M1) (h2 : ReflEquiv A2 M2) :
    ReflEquiv (glue A1 A2) (glue M1 M2) := by
  obtain ⟨π1, hπ1⟩ := h1
  obtain ⟨π2, hπ2⟩ := h2
  refine ⟨glueπ π1 π2, ?_⟩
  rw [relabel_glue]
  exact reflTransGen_glue hπ1 hπ2

end Glue

/-! ### The theorem -/

lemma abs_eq_of_cartan {Q0 Q1 : Mat n} (h0 : IsSkew Q0) (h1 : IsSkew Q1) {π : Equiv.Perm (Fin n)}
    (h : ∀ a b, cartan Q1 a b = cartan Q0 (π a) (π b)) :
    ∀ a b, |relabel π.symm Q1 a b| = |Q0 a b| := by
  intro a b
  simp only [relabel_apply]
  by_cases hab : a = b
  · subst hab; have e1 := h0 a a; have e2 := h1 (π.symm a) (π.symm a)
    rw [show Q0 a a = 0 by omega, show Q1 (π.symm a) (π.symm a) = 0 by omega]
  · have := h (π.symm a) (π.symm b)
    have hne : π.symm a ≠ π.symm b := fun e => hab (π.symm.injective e)
    simp only [cartan, if_neg hne, Equiv.apply_symm_apply, if_neg hab, neg_inj] at this
    exact this

/-- The connected case. -/
theorem ck_connected {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q) (ha' : IsAcyclic Q')
    (hm : MutEquiv Q Q') (hpsd : ∀ x : Vec n, 0 ≤ bil (cartan Q) x x) (hconn : IsConnected Q) :
    ReflEquiv Q Q' := by
  rcases n with _ | m
  · have : Q = Q' := by ext i; exact isEmptyElim i
    rw [this]; exact reflEquiv_refl _
  obtain ⟨σ, hσ⟩ := ha
  obtain ⟨o, ho⟩ := ha'
  set Q0 := relabel σ Q with hQ0def
  have hQ0 : IsSkew Q0 := isSkew_relabel' hQ σ
  obtain ⟨ks, π, hks⟩ := mutEquiv_relabel_left hm σ
  obtain ⟨L, hL⟩ := exists_transport hQ0 hσ hks ho
  have hQ'skew : IsSkew Q' := by
    have h := isSkew_relabel' (mutateSeq_isSkew ks hQ0) π.symm
    rwa [hks, relabel_symm] at h
  set Q1 := relabel o Q' with hQ1def
  have hQ1 : IsSkew Q1 := isSkew_relabel' hQ'skew o
  have hc0 : IsConnected Q0 := isConnected_relabel hconn σ
  have hc1 : IsConnected Q1 := isConnected_relabel (isConnected_of_mutateSeq_eq hc0 hks) o
  have hpsd0 := psd_relabel hpsd σ
  obtain ⟨π', hπ'⟩ := same_graph hQ0 hσ hc0 hpsd0 hQ1 ho hc1 hL
  set Q2 := relabel π'.symm Q1 with hQ2def
  have hQ2 : IsSkew Q2 := isSkew_relabel' hQ1 _
  have habs : ∀ a b, |Q2 a b| = |Q0 a b| := abs_eq_of_cartan hQ0 hQ1 hπ'
  have hA0 : IsAcyclic Q0 := hσ.isAcyclic
  have hA2 : IsAcyclic Q2 := by
    rw [hQ2def, isAcyclic_relabel_iff, hQ1def, isAcyclic_relabel_iff]; exact ⟨o, ho⟩
  -- reduce to `Q0 ~ Q2`
  suffices h : ReflEquiv Q0 Q2 by
    rw [hQ0def, reflEquiv_relabel_left] at h
    rw [hQ2def, reflEquiv_relabel_right, hQ1def, reflEquiv_relabel_right] at h
    exact h
  by_cases hf : (ugraph Q0).IsAcyclic
  · exact reflEquiv_of_reflTransGen (bgp hQ0 hA0 hf hQ2 habs)
  · obtain ⟨hn3, τ, s, hτ⟩ := cycle_of_not_forest hQ0 hc0 hpsd0 hf
    have habs' : ∀ i j, |relabel τ Q2 i j| = |cycQ (m + 1) s i j| := by
      intro i j; rw [← hτ]; simp only [relabel_apply]; exact habs _ _
    have hτ2 := eq_cycQ_of_abs hn3 (isSkew_relabel' hQ2 τ) habs'
    set s' := fun k => decide (0 < relabel τ Q2 k (finRotate (m + 1) k))
    have hC0 : IsCycleQ Q0 (pcount s) := ⟨hn3, τ.symm, s, by rw [← hτ, relabel_symm], rfl⟩
    have hC2 : IsCycleQ Q2 (pcount s') := ⟨hn3, τ.symm, s', by rw [← hτ2, relabel_symm], rfl⟩
    have hm02 : MutEquiv Q0 Q2 := by
      have := mutEquiv_relabel_right (mutEquiv_relabel_right (mutEquiv_relabel_left hm σ) o) π'.symm
      exact this
    exact (atilde_reflEquiv_iff hC0 hC2 hA0 hA2).2 (atilde_mutEquiv hC0 hC2 hA0 hA2 hm02)

/-- **Caldero–Keller for positive semidefinite Cartan forms**, with the semidefiniteness stated on
integer vectors. -/
theorem ck_psd : ∀ (n : ℕ) {Q Q' : Mat n}, IsSkew Q → IsAcyclic Q → IsAcyclic Q' → MutEquiv Q Q' →
    (∀ x : Vec n, 0 ≤ bil (cartan Q) x x) → ReflEquiv Q Q' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Q Q' hQ ha ha' hm hpsd
  by_cases hconn : IsConnected Q
  · exact ck_connected hQ ha ha' hm hpsd hconn
  obtain ⟨k, m, hkm, hk, hm0, π, hsplit⟩ := disconnected_split hconn
  subst hkm
  set Qt := relabel π Q with hQtdef
  have hQt : IsSkew Qt := isSkew_relabel' hQ π
  have hglue := eq_glue_of_split hQt hsplit
  set A1 : Mat k := fun a b => Qt (Fin.castAdd m a) (Fin.castAdd m b)
  set A2 : Mat m := fun a b => Qt (Fin.natAdd k a) (Fin.natAdd k b)
  have hA1 : IsSkew A1 := fun a b => hQt _ _
  have hA2 : IsSkew A2 := fun a b => hQt _ _
  have haQt : IsAcyclic (glue A1 A2) := by
    rw [← hglue, hQtdef, isAcyclic_relabel_iff]; exact ha
  have hpsdQt : ∀ x, 0 ≤ bil (cartan (glue A1 A2)) x x := by rw [← hglue]; exact psd_relabel hpsd π
  have hpsd1 : ∀ x : Vec k, 0 ≤ bil (cartan A1) x x := by
    intro x
    have := hpsdQt (Fin.append x 0)
    rwa [cartan_glue, bil_glue_append_left] at this
  have hpsd2 : ∀ x : Vec m, 0 ≤ bil (cartan A2) x x := by
    intro x
    have := hpsdQt (Fin.append 0 x)
    rwa [cartan_glue, bil_glue_append_right] at this
  obtain ⟨ks, ρ, hks⟩ := mutEquiv_relabel_left hm π
  rw [← hQtdef, hglue, mutateSeq_glue] at hks
  set M1 := mutateSeq (ks.filterMap projL) A1
  set M2 := mutateSeq (ks.filterMap projR) A2
  have hM1 : IsSkew M1 := mutateSeq_isSkew _ hA1
  have hM2 : IsSkew M2 := mutateSeq_isSkew _ hA2
  have haM : IsAcyclic (glue M1 M2) := by rw [hks, isAcyclic_relabel_iff]; exact ha'
  have h1 : ReflEquiv A1 M1 :=
    ih k (by omega) hA1 (isAcyclic_glue_left hA1 hA2 haQt) (isAcyclic_glue_left hM1 hM2 haM)
      ⟨ks.filterMap projL, 1, by simp [M1]⟩ hpsd1
  have h2 : ReflEquiv A2 M2 :=
    ih m (by omega) hA2 (isAcyclic_glue_right hA1 hA2 haQt) (isAcyclic_glue_right hM1 hM2 haM)
      ⟨ks.filterMap projR, 1, by simp [M2]⟩ hpsd2
  have h12 := reflEquiv_glue h1 h2
  rw [← hglue, hks, hQtdef, reflEquiv_relabel_left, reflEquiv_relabel_right] at h12
  exact h12

/-- **The Caldero–Keller theorem for quivers of finite and affine type** ([CK, Thm 4]; P. Caldero,
B. Keller, *From triangulated categories to cluster algebras II*, Ann. Sci. ENS 39 (2006);
arXiv:math/0510251): if `Q` and `Q'` are acyclic and mutation equivalent and the symmetric Cartan
form of `Q` is positive semidefinite (Dynkin or affine components, possibly disconnected), then `Q`
and `Q'` are related by reflections at sinks and sources, up to relabelling. `cartan Q` does not
depend on a labelling. -/
theorem calderoKeller_psd {n : ℕ} {Q Q' : Mat n} (hQ : IsSkew Q) (ha : IsAcyclic Q)
    (ha' : IsAcyclic Q') (hm : MutEquiv Q Q') (hpsd : IsPSD (cartan Q)) : ReflEquiv Q Q' :=
  ck_psd n hQ ha ha' hm hpsd

end CKFin

end QuiverMutation
