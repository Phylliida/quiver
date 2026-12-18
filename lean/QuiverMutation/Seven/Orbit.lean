import QuiverMutation.Seven.Persistence
import QuiverMutation.UnitAlgoComplete
import QuiverMutation.AffClass.Converse

/-! # Seven's class criterion via the source game

The input promises only existence of a companion at each matrix. There is
no implicit choice of a consistent seed pattern. `system_of_orbit` proves
compatibility for the game from *any* choices. -/
namespace QuiverMutation.Seven
open FiniteType AffClass
variable {n : ℕ} {B Q S : Mat n}

/-- An acyclic representative of extended Dynkin type. Requiring topological
labels excludes the cyclic orientation of a polygon. -/
def AffineClass (B : Mat n) : Prop :=
  ∃ Q : Mat n, IsSkew Q ∧ UpperLabelled Q ∧ IsAffOrient Q ∧ MutEquiv B Q

/-- No relabelling coherence, mutation rule or functoriality is assumed. -/
def Everywhere (B : Mat n) : Prop :=
  ∀ M : Mat n, MutEquiv B M → ∃ S, Thin M S

/-- The orbit promise can be weakened to mutation words (no permutations)
for the construction of the extension game. -/
theorem system_of_choices (sk : IsSkew B) (A : List (Fin n) → Mat n)
    (h : ∀ ms, Thin (mutateSeq ms B) (A ms)) : Nonempty (CompSys B) := by
  refine ⟨⟨A,fun ms => (h ms).adm,fun ms => (h ms).sym,fun ms => (h ms).psd,
    ?_,?_,(h []).regular⟩⟩
  · intro ms k v kv hr
    have t := h (ms ++ [k])
    rw [mutateSeq_append] at t
    exact (radAt_iff_of_word (mutateSeq_isSkew ms sk) (h ms).adm (h ms).sym (h ms).psd
      (v := v) (ks := [k]) (by simpa) t.adm t.sym t.psd).mp hr
  · intro ms p k kp src pos form
    have t := h (ms ++ [k])
    rw [mutateSeq_append] at t ⊢
    exact dform_step (mutateSeq_isSkew ms sk) kp src pos (h ms).adm form t

theorem system_of_orbit (sk : IsSkew B) (h : Everywhere B) : Nonempty (CompSys B) := by
  choose A good using fun ms => h (mutateSeq ms B) ⟨ms,1,rfl⟩
  exact system_of_choices sk A good

theorem acyclic_of_orbit (sk : IsSkew B) (h : Everywhere B) : MutationAcyclic B := by
  obtain ⟨c⟩ := system_of_orbit sk h
  exact decideUnitC_sound B sk (decideUnitC_complete B sk c)

lemma conn_of_class (conn : IsConnected B) (hm : MutEquiv B Q) : IsConnected Q := by
  obtain ⟨_,_,e⟩ := hm; exact isConnected_of_mutateSeq_eq conn e

lemma skew_of_class (sk : IsSkew B) (hm : MutEquiv B Q) : IsSkew Q := by
  obtain ⟨ks,π,e⟩ := hm
  have s := isSkew_relabel (mutateSeq_isSkew ks sk) π.symm
  rwa [e,relabel_symm] at s

lemma adm_cartan (sk : IsSkew Q) (up : UpperLabelled Q) : Admissible (cartan Q) Q := by
  have a := cartan_restrict_admissible sk (I := Finset.univ) (fun i => i.val) (by
    intro i j _ _ e
    by_contra! h
    rcases lt_or_eq_of_le h with l|l
    · have hji := up j i (Fin.lt_def.mpr l);rw [sk i j] at hji;omega
    · obtain rfl : j = i := Fin.ext l;have := sk j j;omega)
  have eq : restrictM Q Finset.univ = Q := by funext i j; simp [restrictM]
  rwa [eq] at a

/-- At an upper-labelled point in the class any admissible PSD signing
forces the ordinary Cartan form to be PSD. -/
lemma psd_cartan (sk : IsSkew Q) (up : UpperLabelled Q) (h : Thin Q S) : IsPSD (cartan Q) := by
  obtain ⟨e,he,eq⟩ := admissible_unique sk h.adm (adm_cartan sk up) h.sym (cartan_symm sk)
  intro x
  let y : Vec n := fun i => e i * x i
  have z : bil (cartan Q) x x = bil S y y := by
    rw [bil_eq_sum,bil_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [eq];dsimp [y];ring
  rw [z];exact h.psd _

/-- The all-mutants version allowing either corank zero or one. -/
theorem everywhere_iff (sk : IsSkew B) (conn : IsConnected B) (hn : 0 < n) :
    Everywhere B ↔ ∃ Q : Mat n, IsSkew Q ∧ UpperLabelled Q ∧ IsPSD (cartan Q) ∧ MutEquiv B Q := by
  constructor
  · intro h
    obtain ⟨Q,_,_,sq,up,_,hm⟩ := exists_acyclic_seed sk (acyclic_of_orbit sk h)
    obtain ⟨S,t⟩ := h Q hm
    exact ⟨Q,sq,up,psd_cartan sq up t,hm⟩
  · rintro ⟨Q,sq,up,ps,hm⟩ M g
    obtain ⟨ks,π,e⟩ := hm.symm.trans g
    obtain ⟨C⟩ := compSys_of sq up (conn_of_class conn hm) ps hn e
    exact ⟨C.S [],C.adm [],C.sym [],C.psd [],C.base⟩

/-- Singularity can instead be imposed at a single point of the mutation class. -/
theorem affine_iff_everywhere (sk : IsSkew B) (conn : IsConnected B) (hn : 0 < n) :
    AffineClass B ↔ Everywhere B ∧ ¬ TwoFinite B := by
  constructor
  · rintro ⟨Q,sq,up,aff,hm⟩
    refine ⟨(everywhere_iff sk conn hn).mpr ⟨Q,sq,up,psd_of_isAffOrient aff,hm⟩,?_⟩
    intro fin
    exact not_posDef_of_isAffOrient aff
      ((positive_iff_twoFinite sq (adm_cartan sq up) (cartan_symm sq)).mpr (fin.of_mutEquiv hm))
  · rintro ⟨h,nf⟩
    obtain ⟨Q,sq,up,ps,hm⟩ := (everywhere_iff sk conn hn).mp h
    refine ⟨Q,sq,up,(psd_not_posDef_iff sq (conn_of_class conn hm)).mp ⟨ps,?_⟩,hm⟩
    intro pd
    exact nf ((twoFinite_of_posDef sq up pd).of_mutEquiv hm.symm)

/-- Seven 3.3, using an integral witness of corank at most one and non-PD.
See `theorem_3_3` for the statement in terms of rational kernel dimension. -/
theorem affine_iff_thin_singular (sk : IsSkew B) (conn : IsConnected B) (hn : 0 < n) :
    AffineClass B ↔ ∀ M : Mat n, MutEquiv B M → ∃ S, Thin M S ∧ ¬ PosDef S := by
  rw [affine_iff_everywhere sk conn hn]
  constructor
  · rintro ⟨h,nf⟩ M hm
    obtain ⟨S,t⟩ := h M hm
    exact ⟨S,t,fun hp => nf (((positive_iff_twoFinite (skew_of_class sk hm) t.adm t.sym).mp hp).of_mutEquiv hm.symm)⟩
  · intro h
    refine ⟨fun M hm => by obtain ⟨S,t,_⟩ := h M hm; exact ⟨S,t⟩, ?_⟩
    obtain ⟨S,t,np⟩ := h B ⟨[],1,rfl⟩
    exact fun f => np ((positive_iff_twoFinite sk t.adm t.sym).mpr f)
end QuiverMutation.Seven
