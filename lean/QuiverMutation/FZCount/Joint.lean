import QuiverMutation.FZCount.Tau
import QuiverMutation.FiniteType.Finite2b

/-!
# FZCOUNT, transfer to an arbitrary seed `B⁰` of the mutation class (joint states)

`B⁰` skew-symmetric, mutation equivalent to `Q` (skew, upper labelled, positive definite):
`mutateSeq ks₁ B⁰ = relabel π₀ Q`. The joint states of `Finite2bCore.lean` (principal-coefficient seed of
`B⁰`, matrix seed of `Q`) are determined by their `Q`-shadow (`CovHyp.sh_injective`); we add the relabelled
version `sh_inj_perm`.

* `jstate`: the joint state along a `B⁰`-path `ks`; its components are `clusOf B⁰ ks` and
  `(seedOf Q (pfx ++ ks.map π₀)).perm π₀`, `pfx = ks₁ʳ.map π₀`.
* `dQ ks l`: the `Q`-side `d`-vector of the pair `(ks, l)`.
* **`clusterVar_eq_of_dQ`**: two `B⁰`-pairs with the same `Q`-side `d`-vector carry the same cluster
  variable (the star theorem `star_connect` on the `Q`-side, lifted by `sh_inj_perm`).
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType

/-! ### The covering argument with relabellings -/

section Generic

variable {n : ℕ} {S : Type*} {mu : Fin n → S → S} {act : Equiv.Perm (Fin n) → S → S} {sh : S → Seed n}
  {I : S → Prop} {Φ : Mat n → ℕ}

/-- **Shadows determine reachable states up to relabelling.** -/
theorem sh_inj_perm (H : CovHyp mu act sh I Φ) {s₀ : S} (h₀ : I s₀) (ks₁ ks₂ : List (Fin n))
    (σ : Equiv.Perm (Fin n)) (hsh : sh (runS mu s₀ ks₁) = (sh (runS mu s₀ ks₂)).perm σ) :
    runS mu s₀ ks₁ = act σ (runS mu s₀ ks₂) := by
  have hI₁ := H.runS_I h₀ ks₁
  have hI₂ := H.runS_I h₀ ks₂
  have hI₂' := H.act_I _ σ hI₂
  obtain ⟨p₀, hp₀, hp₀'⟩ := H.exists_nf h₀
  obtain ⟨p, hp, hp'⟩ := H.exists_nf hI₁
  have hsh' : sh (runS mu s₀ ks₁) = sh (act σ (runS mu s₀ ks₂)) := by rw [H.sh_act]; exact hsh
  obtain ⟨f1, f2⟩ := H.follow hI₁ hI₂' hsh' p
  have hp2 := f1 hp
  have hs2 : SinkAt sh (runS mu (act σ (runS mu s₀ ks₂)) p) := by
    intro k hk; exact hp' k (by unfold GreenAt at hk ⊢; rwa [f2])
  obtain ⟨hr1, hr2⟩ := H.runS_act hI₂ σ p
  rw [hr1, H.sinkAt_act] at hs2
  rw [hr2] at hp2
  obtain ⟨ρ, hρ⟩ := H.eqv_trans (H.nf_reach h₀ hp₀ hp₀' ks₁ p hp hp')
    (H.eqv_symm (H.nf_reach h₀ hp₀ hp₀' ks₂ (p.map σ) hp2 hs2))
  set X := runS mu (runS mu s₀ ks₂) (p.map σ)
  have hX : I X := H.runS_I hI₂ _
  have hρσ : ρ = σ := by
    have e : sh (act ρ X) = sh (act σ X) := by rw [← hρ, f2, hr1]
    rw [H.sh_act, H.sh_act] at e
    ext j
    have := H.inj X hX (a₁ := ρ j) (a₂ := σ j) (funext fun i => by
      have := congrArg (fun t : Seed n => t.C i j) e
      simpa only [Seed.perm_C] using this)
    rw [this]
  rw [hρσ, ← hr1] at hρ
  rw [← H.runS_reverse hI₁ p, hρ, H.runS_reverse hI₂' p]

end Generic

/-! ### The joint system for `B⁰ ∼ Q` -/

section Joint

variable {m : ℕ} {B0 Q : Mat (m + 1)}

/-- The covering hypotheses for the joint system (as in `finite_seeds_core`). -/
theorem jointCovHyp (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q)
    (hpd : FiniteType.PosDef (cartan Q)) : CovHyp jmu jact Prod.snd (JInv B0 Q) (greenPot Q) :=
  { mu_I := fun s k h => jInv_mu h k
    act_I := fun s σ h => jInv_act h σ
    mumu := fun s k h => jmumu hB0 h k
    act_one := fun s => rfl
    act_mul := fun s σ τ => rfl
    mu_act := fun s σ k _ => by simp only [jmu, jact, CSeed.mutate_perm, Seed.mutate_perm]
    sh_mu := fun s k _ => rfl
    sh_act := fun s σ => rfl
    sign := fun s k h => jsign hQ hup h k
    pot_perm := greenPot_perm Q
    pot := fun s k h hk => by
      obtain ⟨-, -, ⟨ks, σ, h2⟩⟩ := h
      have hk' : ∀ i, 0 ≤ (seedOf Q ks).C i (σ k) := fun i => by
        have := hk i; simp only [h2, Seed.perm_C] at this; exact this
      have e : (jmu k s).2 = (seedOf Q (ks ++ [σ k])).perm σ := by
        simp only [jmu, h2, seedOf_perm_mutate]
      rw [e, h2]
      show greenPot Q (fun i j => (seedOf Q (ks ++ [σ k])).C i (σ j)) <
        greenPot Q (fun i j => (seedOf Q ks).C i (σ j))
      rw [greenPot_perm, greenPot_perm]; exact greenPot_lt hQ hup hpd ks (σ k) hk'
    conf := fun s k l h hkl hk hl => jconf (rank2Facts (m + 1)) hB0 hQ hup hpd h hkl hk hl
    inj := fun s h => jinj hQ hup h }

/-- The data of a mutation equivalence `mutateSeq ks₁ B⁰ = relabel π₀ Q`. -/
structure MEq (B0 Q : Mat (m + 1)) where
  ks1 : List (Fin (m + 1))
  π0 : Equiv.Perm (Fin (m + 1))
  h : mutateSeq ks1 B0 = relabel π0 Q

variable (E : MEq B0 Q)

/-- The `Q`-path prefix. -/
def MEq.pfx : List (Fin (m + 1)) := E.ks1.reverse.map E.π0

/-- The `Q`-path of the `B⁰`-path `ks`. -/
def MEq.qpath (ks : List (Fin (m + 1))) : List (Fin (m + 1)) := E.pfx ++ ks.map E.π0

/-- The initial joint state. -/
noncomputable def MEq.s0 : JS (m + 1) := (clusOf B0 [], (seedOf Q E.pfx).perm E.π0)

/-- The joint state along a `B⁰`-path. -/
noncomputable def MEq.jstate (ks : List (Fin (m + 1))) : JS (m + 1) := runS jmu E.s0 ks

/-- The `Q`-side `d`-vector of the `B⁰`-pair `(ks, l)`. -/
noncomputable def MEq.dQ (ks : List (Fin (m + 1))) (l : Fin (m + 1)) : Vec (m + 1) :=
  dvec Q (E.qpath ks) (E.π0 l)

lemma MEq.s0_inv : JInv B0 Q E.s0 := by
  refine ⟨?_, ⟨[], 1, rfl⟩, ⟨_, E.π0, rfl⟩⟩
  show B0 = ((seedOf Q E.pfx).perm E.π0).B
  rw [Seed.perm_B, seedOf_B, MEq.pfx, relabel_mutateSeq, ← E.h, mutateSeq_reverse]

lemma MEq.jstate_fst (ks : List (Fin (m + 1))) : (E.jstate ks).1 = clusOf B0 ks := by
  rw [MEq.jstate, runS_fst]; rfl

lemma MEq.jstate_snd (ks : List (Fin (m + 1))) :
    (E.jstate ks).2 = (seedOf Q (E.qpath ks)).perm E.π0 := by
  induction ks using List.reverseRecOn with
  | nil => simp [MEq.jstate, MEq.qpath, MEq.s0]
  | append_singleton ks k ih =>
    rw [MEq.jstate, CovHyp.runS_snoc, ← MEq.jstate]
    show (E.jstate ks).2.mutate k = _
    rw [ih, seedOf_perm_mutate, MEq.qpath, MEq.qpath, List.map_append, List.map_singleton,
      List.append_assoc]

lemma MEq.qpath_of (P : List (Fin (m + 1))) :
    seedOf Q (E.qpath ((E.pfx.reverse ++ P).map E.π0.symm)) = seedOf Q P := by
  rw [MEq.qpath, List.map_map]
  have e : (E.π0 ∘ E.π0.symm) = id := by funext a; simp
  rw [e, List.map_id, ← List.append_assoc, seedOf_append_reverse_append]

/-- Every realized `Q`-`d`-vector is a `Q`-side `d`-vector of a `B⁰`-pair. -/
lemma MEq.exists_dQ (hQ : IsSkew Q) (hup : UpperLabelled Q) (P : List (Fin (m + 1))) (a : Fin (m + 1)) :
    ∃ ks l, E.dQ ks l = dvec Q P a :=
  ⟨(E.pfx.reverse ++ P).map E.π0.symm, E.π0.symm a, by
    rw [MEq.dQ, Equiv.apply_symm_apply]
    exact congrFun (dvec_eq_of_seedOf_eq hQ hup (E.qpath_of P)) a⟩

lemma clusOf_x_avoid (ks w : List (Fin (m + 1))) {l : Fin (m + 1)} (hw : ∀ x ∈ w, x ≠ l) :
    (clusOf B0 (ks ++ w)).x l = (clusOf B0 ks).x l := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w k ih =>
    rw [← List.append_assoc, clusOf_append_singleton]
    simp only [CSeed.mutate]
    rw [Function.update_of_ne (fun e => hw k (by simp) e.symm), ih fun x hx => hw x (by simp [hx])]

/-- A `B⁰`-path whose joint state is the `Q`-seed `seedOf Q T` (relabelled by `π₀`). -/
lemma MEq.jstate_T (T : List (Fin (m + 1))) :
    (E.jstate ((E.pfx.reverse ++ T).map E.π0.symm)).2 = (seedOf Q T).perm E.π0 := by
  rw [MEq.jstate_snd, E.qpath_of]

variable (hB0 : IsSkew B0) (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
include hB0 hQ hup hpd

/-- Joint states with relabelled `Q`-shadows are relabelled. -/
lemma MEq.jstate_eq_of_snd {ks ks' : List (Fin (m + 1))} {σ : Equiv.Perm (Fin (m + 1))}
    (h : (E.jstate ks).2 = ((E.jstate ks').2).perm σ) : E.jstate ks = jact σ (E.jstate ks') :=
  sh_inj_perm (jointCovHyp hB0 hQ hup hpd) E.s0_inv ks ks' σ h

/-- **Equal `Q`-side `d`-vectors give equal cluster variables.** -/
theorem MEq.clusterVar_eq_of_dQ {ks ks' : List (Fin (m + 1))} {l l' : Fin (m + 1)}
    (h : E.dQ ks l = E.dQ ks' l') : (clusOf B0 ks).x l = (clusOf B0 ks').x l' := by
  obtain ⟨T, i, w, w', π, π', hw, hw', hT, hT', hπ, hπ'⟩ := star_connect hQ hup hpd h
  set kT := (E.pfx.reverse ++ T).map E.π0.symm
  -- the `B⁰`-paths of `w`, `w'`
  have key : ∀ (ks : List (Fin (m + 1))) (l : Fin (m + 1)) (w : List (Fin (m + 1)))
      (π : Equiv.Perm (Fin (m + 1))), (∀ x ∈ w, x ≠ E.π0 l) →
      seedOf Q (E.qpath ks ++ w) = (seedOf Q T).perm π →
      (clusOf B0 ks).x l = (clusOf B0 kT).x (E.π0.symm (π (E.π0 l))) := by
    intro ks l w π hw hT
    set v := w.map E.π0.symm
    have hv : ∀ x ∈ v, x ≠ l := by
      intro x hx; rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      intro e; apply hw y hy; rw [← e, Equiv.apply_symm_apply]
    have hsnd : (E.jstate (ks ++ v)).2 = ((E.jstate kT).2).perm (E.π0.symm * π * E.π0) := by
      rw [MEq.jstate_T, MEq.jstate_snd, Seed.perm_perm]
      have e1 : E.qpath (ks ++ v) = E.qpath ks ++ w := by
        rw [MEq.qpath, MEq.qpath, List.map_append, List.map_map, List.append_assoc]
        congr 2
        have e : (E.π0 ∘ E.π0.symm) = id := by funext a; simp
        rw [e, List.map_id]
      rw [e1, hT, Seed.perm_perm]
      congr 1
      ext a; simp [Equiv.Perm.mul_apply]
    have hj := E.jstate_eq_of_snd hB0 hQ hup hpd hsnd
    have hx := congrArg (fun s : JS (m + 1) => s.1.x l) hj
    simp only [jact, CSeed.perm, MEq.jstate_fst] at hx
    rw [← clusOf_x_avoid ks v hv, hx]
    simp [Equiv.Perm.mul_apply]
  rw [key ks l w π hw hT, key ks' l' w' π' hw' hT', hπ, hπ']

end Joint

end QuiverMutation.FZCount
