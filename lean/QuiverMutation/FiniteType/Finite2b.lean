import QuiverMutation.FiniteType.Finite2bCore
import QuiverMutation.FiniteType.Potential
import QuiverMutation.FiniteType.Rank2
import QuiverMutation.FiniteType.Theorem1
import QuiverMutation.FiniteType.RankTwo
import QuiverMutation.FiniteType.BGZ

/-!
# The finite type classification (FZFT, Theorems 2 and 3)

[FZII] S. Fomin, A. Zelevinsky, *Cluster algebras II: Finite type classification*, Invent. Math. 154 (2003),
arXiv:math/0208229, Theorems 1.4, 1.5 and 1.8; [BGZ] M. Barot, C. Geiss, A. Zelevinsky, *Cluster algebras of
finite type and positive symmetrizable matrices*, J. LMS 73 (2006), arXiv:math/0411341, Theorem 1.2.
Skew-symmetric exchange matrices (quivers), for the cluster algebra with principal coefficients
(`IsClusterVar`) and for the coefficient-free one (`Laurent.IsCFClusterVar`):

* `finite_clusterVar_of_twoFinite` (Theorem 2b): 2-finite ⇒ finitely many cluster variables. Proof: the
  covering argument of `Finite2bCore.lean` with the rank-2 relations (`Rank2.lean`) and the green potential
  (`Potential.lean`: green mutations strictly shrink a torsion-free class of representations of an acyclic
  quiver in the mutation class; Speyer–Thomas noncrossing families and Gabriel's theorem).
* `finite_clusterVar_iff_twoFinite`, `finite_cfClusterVar_iff_twoFinite` ([FZII, Thm 1.8], (ii) ⇔ (iii)).
* `finiteType_classification` ([FZII, Thm 1.4/1.8], connected quivers): finite type ⇔ 2-finite ⇔ mutation
  equivalent to an orientation of a Dynkin diagram `A_n, D_n, E_6, E_7, E_8`.
* `finite_clusterVar_of_dynkin` ([FZII, Thm 1.5]).
* `bgz_criterion` ([BGZ, Thm 1.2]): finite type ⇔ chordless cycles cyclically oriented and a positive
  quasi-Cartan companion exists.
-/

namespace QuiverMutation

namespace FiniteType

open Laurent

variable {n : ℕ}

/-- The rank-2 relations, bundled. -/
theorem rank2Facts (n : ℕ) : Rank2Facts n where
  sq := fun _ hB _ _ hkl h0 => seed_square hB hkl h0
  pent := fun _ hB _ _ hkl h1 => seed_pentagon hB hkl h1
  csq := fun _ hB _ _ hkl h0 => cseed_square hB hkl h0
  cpent := fun _ hB _ _ hkl h1 hx hxk hxl hxkl hxlk => cseed_pentagon hB hkl h1 hx hxk hxl hxkl hxlk

/-- **Theorem 2b** ([FZII, Thm 1.8, (iii) ⇒ (ii)], principal coefficients): a 2-finite quiver has finitely
many cluster variables. -/
theorem finite_clusterVar_of_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) (h2 : TwoFinite B0) :
    {z | IsClusterVar B0 z}.Finite := by
  obtain ⟨Q, hQ, hup, hpd, hm⟩ := (twoFinite_iff_acyclicPD hB0).1 h2
  obtain ⟨Φ, hperm, hΦ⟩ := exists_green_potential hQ hup hpd
  exact finite_clusterVar_core (rank2Facts n) hB0 hQ hup hpd hm hperm hΦ

/-- **Finitely many seeds** ([FZII, Thm 1.8, (iii) ⇒ (i)], principal coefficients): a 2-finite quiver has
finitely many (labelled) seeds `clusOf B⁰ ks`. -/
theorem finite_seeds_of_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) (h2 : TwoFinite B0) :
    (Set.range (clusOf B0)).Finite := by
  obtain ⟨Q, hQ, hup, hpd, hm⟩ := (twoFinite_iff_acyclicPD hB0).1 h2
  obtain ⟨Φ, hperm, hΦ⟩ := exists_green_potential hQ hup hpd
  exact finite_seeds_core (rank2Facts n) hB0 hQ hup hpd hm hperm hΦ

/-- Coefficient-free cluster variables are specialisations of principal ones (`Laurent.cf_specialise`). -/
theorem finite_cf_of_finite_prin {B0 : Mat n} (hB0 : IsSkew B0) (h : {z | IsClusterVar B0 z}.Finite) :
    {z | IsCFClusterVar B0 z}.Finite := by
  classical
  let F : Amb n → Amb n := fun w => if hw : ∃ g : SZ n, iS g = w then iX (rho hw.choose) else 0
  refine (h.image F).subset ?_
  rintro z ⟨ks, l, rfl⟩
  obtain ⟨g, hg, hz, -⟩ := cf_specialise hB0 ks l
  refine ⟨(clusOf B0 ks).x l, ⟨ks, l, rfl⟩, ?_⟩
  have hw : ∃ g : SZ n, iS g = (clusOf B0 ks).x l := ⟨g, hg⟩
  simp only [F, dif_pos hw]
  rw [show hw.choose = g from iS_injective (hw.choose_spec.trans hg.symm), hz]

/-- **Theorem 2b**, coefficient-free pattern. -/
theorem finite_cfClusterVar_of_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) (h2 : TwoFinite B0) :
    {z | IsCFClusterVar B0 z}.Finite :=
  finite_cf_of_finite_prin hB0 (finite_clusterVar_of_twoFinite hB0 h2)

/-- **[FZII, Thm 1.8], (ii) ⇔ (iii)**, principal coefficients: finitely many cluster variables iff 2-finite. -/
theorem finite_clusterVar_iff_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) :
    {z | IsClusterVar B0 z}.Finite ↔ TwoFinite B0 :=
  ⟨twoFinite_of_finite_prin hB0, finite_clusterVar_of_twoFinite hB0⟩

/-- **[FZII, Thm 1.8], (i) ⇔ (iii)**, principal coefficients: finitely many seeds iff 2-finite. -/
theorem finite_seeds_iff_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) :
    (Set.range (clusOf B0)).Finite ↔ TwoFinite B0 := by
  refine ⟨fun h => twoFinite_of_finite_prin hB0 ((h.biUnion fun t _ => Set.finite_range t.x).subset ?_),
    finite_seeds_of_twoFinite hB0⟩
  rintro z ⟨ks, l, rfl⟩
  exact Set.mem_biUnion (x := clusOf B0 ks) ⟨ks, rfl⟩ ⟨l, rfl⟩

/-- **[FZII, Thm 1.8], (ii) ⇔ (iii)**, coefficient-free. -/
theorem finite_cfClusterVar_iff_twoFinite {B0 : Mat n} (hB0 : IsSkew B0) :
    {z | IsCFClusterVar B0 z}.Finite ↔ TwoFinite B0 :=
  ⟨twoFinite_of_finite_cf hB0, finite_cfClusterVar_of_twoFinite hB0⟩

/-- **Dynkin ⇒ finite type** ([FZII, Thm 1.5]): a quiver mutation equivalent to an orientation of a Dynkin
diagram has finitely many cluster variables (principal coefficients and coefficient-free). -/
theorem finite_clusterVar_of_dynkin {B0 : Mat n} (hB0 : IsSkew B0) {X : DynkinFamily} (hX : X.Valid n)
    {Q : Mat n} (hQ : IsOrientationOf X Q) (hm : MutEquiv B0 Q) :
    {z | IsClusterVar B0 z}.Finite ∧ {z | IsCFClusterVar B0 z}.Finite := by
  have h2 : TwoFinite B0 :=
    (X.twoFinite hX).of_mutEquiv ((hm.trans (hQ.mutEquiv_quiver hX)).symm)
  exact ⟨finite_clusterVar_of_twoFinite hB0 h2, finite_cfClusterVar_of_twoFinite hB0 h2⟩

/-- **Finite type classification** ([FZII, Thms 1.4, 1.8], skew-symmetric, connected): for a connected
quiver `B` on `n ≥ 1` vertices, the cluster algebra with principal coefficients has finitely many seeds iff it
has finitely many cluster variables iff the coefficient-free one has finitely many cluster variables iff `B` is 2-finite iff `B` is mutation equivalent to an orientation of a
Dynkin diagram of type `A_n`, `D_n` or `E_6, E_7, E_8`. -/
theorem finiteType_classification {B : Mat n} (hB : IsSkew B) (hconn : IsConnected B) (hn : 0 < n) :
    ((Set.range (clusOf B)).Finite ↔ TwoFiniteFZ B) ∧ ({z | IsClusterVar B z}.Finite ↔ TwoFiniteFZ B) ∧
      ({z | IsCFClusterVar B z}.Finite ↔ TwoFiniteFZ B) ∧
      (TwoFiniteFZ B ↔ ∃ X : DynkinFamily, X.Valid n ∧ ∃ Q : Mat n, IsOrientationOf X Q ∧ MutEquiv B Q) := by
  rw [twoFiniteFZ_iff hB]
  refine ⟨finite_seeds_iff_twoFinite hB, finite_clusterVar_iff_twoFinite hB, finite_cfClusterVar_iff_twoFinite hB, ?_⟩
  rw [← twoFiniteFZ_iff hB]; exact twoFinite_iff_dynkin hB hconn hn

/-- A quiver whose Cartan counterpart is positive definite is 2-finite: `cartan B` is a positive
quasi-Cartan companion without positive entries, so `B` has no chordless cycle (`PosComp.odd_pos`), and the
BGZ criterion applies. -/
theorem twoFinite_of_posDef_cartan {B : Mat n} (hB : IsSkew B) (hpd : PosDef (cartan B)) : TwoFinite B := by
  have hA : PosComp (cartan B) B := by
    refine ⟨⟨fun i j => ?_, fun i => by simp [cartan], fun i j hij => ?_⟩, hpd⟩
    · by_cases h : i = j
      · subst h; rfl
      · simp only [cartan, if_neg h, if_neg (Ne.symm h)]
        rw [hB i j, abs_neg]
    · simp [cartan, hij]
  refine twoFinite_of_bgz hB (fun ℓ w hw => ?_) hA
  exfalso
  have hodd := hA.odd_pos hB hw
  have hzero : (Finset.univ.filter fun i => 0 < cartan B (w i) (w (finRotate ℓ i))).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    simp only [cartan]
    split_ifs
    · rename_i h; exact absurd (hw.inj h).symm (finRotate_ne_self (by have := hw.three; omega) i)
    · simp
  rw [hzero] at hodd
  exact absurd hodd (by decide)

/-- **[FZII, Thm 1.4]** (skew-symmetric case): the cluster algebra of a quiver `B` (principal coefficients)
is of finite type iff the Cartan counterpart of some seed `B'` (mutation equivalent to `B`) is a Cartan
matrix of finite type, i.e. positive definite. -/
theorem finite_clusterVar_iff_exists_posDef {B : Mat n} (hB : IsSkew B) :
    {z | IsClusterVar B z}.Finite ↔ ∃ B' : Mat n, MutEquiv B B' ∧ PosDef (cartan B') := by
  rw [finite_clusterVar_iff_twoFinite hB]
  constructor
  · intro h2
    obtain ⟨Q, -, -, hpd, hm⟩ := (twoFinite_iff_acyclicPD hB).1 h2
    exact ⟨Q, hm, hpd⟩
  · rintro ⟨B', hm, hpd⟩
    have hB' : IsSkew B' := by
      obtain ⟨ks, π, h⟩ := hm
      have := mutateSeq_isSkew ks hB
      rw [h] at this
      intro i j; have := this (π.symm i) (π.symm j); simpa [relabel_apply] using this
    exact (twoFinite_of_posDef_cartan hB' hpd).of_mutEquiv hm.symm

/-- **Barot–Geiss–Zelevinsky criterion** ([BGZ, Thm 1.2], skew-symmetric case): the cluster algebra of a
quiver `B` (principal coefficients) is of finite type iff every chordless cycle of `B` is cyclically oriented
and `B` has a positive (definite) quasi-Cartan companion. -/
theorem bgz_criterion {B : Mat n} (hB : IsSkew B) :
    {z | IsClusterVar B z}.Finite ↔
      CyclesOriented B ∧ ∃ A : Mat n, IsQuasiCartanCompanion A B ∧ PosDef A := by
  rw [finite_clusterVar_iff_twoFinite hB]; exact bgz_criterion_twoFinite hB

/-- [BGZ, Thm 1.2], coefficient-free cluster algebra. -/
theorem bgz_criterion_cf {B : Mat n} (hB : IsSkew B) :
    {z | IsCFClusterVar B z}.Finite ↔
      CyclesOriented B ∧ ∃ A : Mat n, IsQuasiCartanCompanion A B ∧ PosDef A := by
  rw [finite_cfClusterVar_iff_twoFinite hB]; exact bgz_criterion_twoFinite hB

end FiniteType

end QuiverMutation
