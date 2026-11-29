import QuiverMutation.AccelPoly
import QuiverMutation.UGRel

/-!
# Reductions by any legal run of the UG strategy

`red_rel`: a reduction of `y` modulo `S` is carried out by a sequence of states `G t`. The state changes only
at `y`, by the firing formula at the node `jj t`. Its strategy data (the pairings of `y` with `S`, the
height of `y`, the set `PP t` and the mode `mm t`) form a legal run of the UG strategy (`UGRel.Step`), ending
at a T-position. Then the run is a chain of at most `ubd |S| B` PSD macros. This is the form in which a
computable REDUCE, with any choice rule and any firing order inside affine macros, discharges the reductions
of `sysUG`.
-/

namespace QuiverMutation

open Matrix Kac

variable {n : ℕ}

namespace Accel

variable {B : Mat n} {φ : Fin n → ℝ}

/-- The strategy configuration of a reduction state. -/
def cfgOf (Γ : St B φ) (S : Finset (Fin n)) (y : Fin n) (P : Finset S) (mac : Bool) :
    UGStrategy.Cfg S :=
  ⟨fun σ => bil (cartan B) (Γ.1 y) (Γ.1 σ), ev φ (Γ.1 y), P, mac⟩

open Classical UGStrategy in
/-- **Reductions by legal runs.** -/
theorem red_rel (hB : IsSkew B) {hmin : ℝ} (hm : 0 < hmin) (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β)
    (S : Finset (Fin n)) (y : Fin n) (hyS : y ∉ S) {L : ℕ} (G : ℕ → St B φ) (jj : ℕ → S)
    (PP : ℕ → Finset S) (mm : ℕ → Bool)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (cartan B) ((G 0).1 σ) ((G 0).1 τ) ≤ 0)
    (hP0 : PP 0 = ∅)
    (hstep : ∀ t < L, UGRel.Step (gram (G 0) S) (hgt (G 0) S) (cfgOf (G t) S y (PP t) (mm t)) (jj t)
      (cfgOf (G (t + 1)) S y (PP (t + 1)) (mm (t + 1))))
    (hfire : ∀ t < L, (G (t + 1)).1 = Function.update (G t).1 y
      ((G t).1 y - bil (cartan B) ((G t).1 y) ((G t).1 (jj t)) • (G t).1 (jj t)))
    (hend : TPos B φ S y (G L)) {Bn : ℕ} (hBn : ev φ ((G 0).1 y) ≤ hmin * Bn) :
    Steps (MacroUG S y) ((Finset.range L).filter fun t => isSel (cfgOf (G t) S y (PP t) (mm t))).card
        (G 0) (G L) ∧
      ((Finset.range L).filter fun t => isSel (cfgOf (G t) S y (PP t) (mm t))).card ≤ ubd S.card Bn := by
  classical
  have hSc := isCartanLike_cartan hB
  have hσy : ∀ σ : S, (σ : Fin n) ≠ y := fun σ h => hyS (h ▸ σ.2)
  set c : ℕ → Cfg S := fun t => cfgOf (G t) S y (PP t) (mm t) with hc
  set A := gram (G 0) S with hAdef
  set hα := hgt (G 0) S with hαdef
  -- the vectors of `S` do not move
  have hfr : ∀ t ≤ L, ∀ σ : S, (G t).1 σ = (G 0).1 σ := by
    intro t
    induction t with
    | zero => intro _ _; rfl
    | succ t ih =>
      intro ht σ
      rw [hfire t (by omega), Function.update_of_ne (hσy σ), ih (by omega)]
  have hgram : ∀ t ≤ L, gram (G t) S = A := fun t ht => by
    funext σ τ; simp only [gram, hfr t ht, hAdef]
  have hA : UGFinite.GCM A :=
    ⟨fun σ => ((G 0).2.pos σ).1.bil_self hSc,
     fun σ τ hστ => hS σ σ.2 τ τ.2 (fun h => hστ (Subtype.ext h)),
     fun σ τ => bil_comm hSc _ _⟩
  have hdiag := hA.diag
  have hrun : UGRel.Run A hα c jj L := hstep
  -- the strategy data in terms of the states
  have hpair : ∀ t, ∀ σ : S, (c t).p σ = bil (cartan B) ((G t).1 y) ((G t).1 σ) := fun _ _ => rfl
  have hev : ∀ t, (c t).h = ev φ ((G t).1 y) := fun _ => rfl
  have hαt : ∀ t ≤ L, ∀ σ : S, hα σ = ev φ ((G t).1 σ) := fun t ht σ => by
    simp only [hαdef, hgt, hfr t ht]
  have hfireJ : ∀ t < L, ∀ J : Finset (Fin n), ((jj t : S) : Fin n) ∈ J →
      Fire B φ J y (G t) (G (t + 1)) := by
    intro t ht J hJ
    have hs := hstep t ht
    refine ⟨jj t, hJ, hs.pos, ?_, hfire t ht⟩
    have := hs.allowed
    rw [hαt t ht.le] at this
    exact this
  have htpos : ∀ t ≤ L, (TPos B φ S y (G t) ↔ UGStrategy.TPos hα (c t).p (c t).h) := by
    intro t ht
    unfold TPos UGStrategy.TPos
    constructor
    · rintro (h | ⟨σ, hσ, h1, h2⟩)
      · exact Or.inl fun σ => (hpair t σ) ▸ h σ σ.2
      · refine Or.inr ⟨⟨σ, hσ⟩, ?_, ?_⟩
        · rw [hpair]; exact h1
        · rw [hev, hαt t ht, hpair]; exact h2
    · rintro (h | ⟨σ, h1, h2⟩)
      · exact Or.inl fun σ hσ => (hpair t ⟨σ, hσ⟩) ▸ h ⟨σ, hσ⟩
      · refine Or.inr ⟨σ, σ.2, ?_, ?_⟩
        · rw [← hpair]; exact h1
        · rw [hαt t ht σ, hpair] at h2; rw [← hev]; exact h2
  -- the count
  have hcount := UGRel.ug_rel hrun hA hm (fun σ => hmle _ ((G 0).2.pos σ)) hP0 ((G 0).2.pos y).2 hBn
  refine ⟨?_, by simpa [ubd, Fintype.card_coe] using hcount⟩
  -- grouping into PSD macros
  refine group_steps G (fun t => isSel (c t)) L (fun _ => by
    show isSel (c 0); simp [isSel, hc, cfgOf, hP0]) ?_
  intro s t hst htL hs hnone hendt
  have hss := hstep s (by omega)
  have hTs := hss.nt
  by_cases hp : PSDon A (insert (jj s) (c s).P)
  · -- a selection into a PSD set, followed by a macro block inside it
    set P' := insert (jj s) (c s).P with hP'
    have hblk : ∀ u, s < u → u ≤ t → (c u).P = P' ∧ (c u).mac = true := by
      intro u hu1 hu2
      induction u, hu1 using Nat.le_induction with
      | base => exact (hss.sel hs).1 hp
      | succ u hu ih =>
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hns : ¬ isSel (c u) := hnone u (by omega) (by omega)
        obtain ⟨-, h1, h2⟩ := (hstep u (by omega)).mac hns
        exact ⟨h1.trans ih1, h2⟩
    have hmem : ∀ u, s ≤ u → u < t → jj u ∈ P' := by
      intro u hu1 hu2
      rcases Nat.eq_or_lt_of_le hu1 with rfl | hlt
      · exact Finset.mem_insert_self _ _
      · rw [← (hblk u hlt hu2.le).1]
        exact ((hstep u (by omega)).mac (hnone u hlt hu2)).1
    refine ⟨P', by rw [hgram s (by omega)]; exact hp, ?_, ?_⟩
    · have key := play_tg (R := FireNT S (P'.map (Function.Embedding.subtype _)) y)
        (g := fun k => G (s + k)) (t - s) (by omega) (fun k hk => by
          refine ⟨fun h => (hstep (s + k) (by omega)).nt ((htpos (s + k) (by omega)).1 h), ?_⟩
          refine hfireJ (s + k) (by omega) _ ?_
          simp only [Finset.mem_map, Function.Embedding.coe_subtype]
          exact ⟨_, hmem (s + k) (by omega) (by omega), rfl⟩)
      simpa [show s + (t - s) = t by omega] using key
    · rcases hendt with rfl | hsel_t
      · exact Or.inl hend
      · right
        intro σ hσ
        obtain ⟨hPt, hmac⟩ := hblk t hst le_rfl
        rw [← hpair t σ]
        have hsel_t' : isSel (c t) := hsel_t
        unfold isSel at hsel_t'
        push Not at hsel_t'
        exact hsel_t' hmac σ (hPt ▸ hσ)
  · -- a reset: one firing, against `{jj s}`
    obtain ⟨hP1, hm1⟩ := (hss.sel hs).2 hp
    have ht1 : t = s + 1 := by
      by_contra hne
      have hsel1 : isSel (c (s + 1)) := by
        unfold isSel; rw [hm1]; simp
      exact hnone (s + 1) (by omega) (by omega) hsel1
    subst ht1
    refine ⟨{jj s}, by rw [hgram s (by omega)]; exact psdOn_single hdiag _, ?_, ?_⟩
    · exact .single ⟨fun h => hTs ((htpos s (by omega)).1 h), hfireJ s (by omega) _ (by simp)⟩
    · right
      intro σ hσ
      rw [Finset.mem_singleton] at hσ
      subst hσ
      rw [← hpair (s + 1), hss.p']
      show (c s).p (jj s) - A (jj s) (jj s) * (c s).p (jj s) ≤ 0
      rw [hdiag]
      have := hss.pos
      linarith

end Accel

end QuiverMutation
