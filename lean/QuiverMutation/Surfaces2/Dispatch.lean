import QuiverMutation.Surfaces2.CutStep

/-!
# Flip-connectivity for all triangulated surfaces (SURF2, milestone M5 complete)

`connUpTo_all`: strong induction on the number of darts plus glued darts, dispatching to
* `base_card3` (at most one triangle), `base_S3'` (the thrice-punctured sphere);
* `ear_step` (a boundary component with at least two marked points), `e1_step` (an enclosed puncture),
* `e3_step` (a one-segment boundary component of a surface without punctures; closing it creates the only
  puncture),
* `e4_step` (closed surfaces with a single marked point: cut along a non-separating arc).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type} [Fintype D] [DecidableEq D]

/-- A gluing with at most eight darts, one-segment boundary components and an enclosed puncture is the
thrice-punctured sphere with two triangles (six darts, closed). -/
lemma small_struct (H : Gluing D) (hc : H.Connected) (h4 : 4 ≤ Fintype.card D) (h8 : Fintype.card D ≤ 8)
    (hcomp : ∀ b, H.α b = b → H.bsucc b = b) {q : D} (hq : H.α q = H.σ (H.σ q)) (hqa : H.α q ≠ q) :
    Fintype.card D = 6 ∧ ∀ x, H.α x ≠ x := by
  classical
  have hαa : H.α (H.σ (H.σ q)) = q := by rw [← hq, H.α2]
  have hσq : H.α (H.σ q) ≠ H.σ q := by
    intro h
    have := H.card_le_of_closed hc {q, H.σ q, H.σ (H.σ q)} q (by simp) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · simp [hq]
      · simp [h]
      · simp [hαa, H.σ3])
    have h3 : ({q, H.σ q, H.σ (H.σ q)} : Finset D).card ≤ 3 := Finset.card_le_three
    omega
  set r := H.α (H.σ q) with hr
  have hαr : H.α r = H.σ q := H.α2 _
  have a2 : r ≠ q := fun h => H.σ_ne_σσ q ((H.α2 _).symm.trans ((congrArg H.α h).trans hq))
  have a3 : r ≠ H.σ q := hσq
  have a4 : r ≠ H.σ (H.σ q) := fun h => H.σne q (H.α_injective (by rw [hq, ← h]))
  have hinj := H.two_tri_injective q r a2 a3 a4
  set p : Fin 6 → D := ![q, H.σ q, H.σ (H.σ q), r, H.σ r, H.σ (H.σ r)] with hp
  have hS : (Finset.univ.image p).card = 6 := by
    rw [Finset.card_image_of_injective _ hinj]; simp
  have hcl : ∀ x, x ∈ Finset.univ.image p → H.σ x ∈ Finset.univ.image p := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, by simp [hp, H.σ3]⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨3, by simp [hp, H.σ3]⟩
  have hall : ∀ x, x ∈ Finset.univ.image p := by
    intro x
    by_contra hx
    have hx1 : H.σ x ∉ Finset.univ.image p := fun h => hx (by
      have := hcl _ (hcl _ h); rwa [H.σ3] at this)
    have hx2 : H.σ (H.σ x) ∉ Finset.univ.image p := fun h => hx (by
      have := hcl _ h; rwa [H.σ3] at this)
    have hdisj : Disjoint (Finset.univ.image p) {x, H.σ x, H.σ (H.σ x)} := by
      rw [Finset.disjoint_left]
      intro y hy hy'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
      rcases hy' with rfl | rfl | rfl
      · exact hx hy
      · exact hx1 hy
      · exact hx2 hy
    have h3 : ({x, H.σ x, H.σ (H.σ x)} : Finset D).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; exact H.σ_ne_σσ x
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm (H.σne x), Ne.symm (H.σσ_ne x)⟩
    have := Finset.card_le_univ (Finset.univ.image p ∪ {x, H.σ x, H.σ (H.σ x)})
    rw [Finset.card_union_of_disjoint hdisj, hS, h3] at this
    omega
  have hcard6 : Fintype.card D = 6 := by
    rw [← Finset.card_univ, ← Finset.eq_univ_of_forall hall, hS]
  -- the six darts and their gluing
  have key : ∀ x, ∃ i, p i = x := fun x => by simpa using hall x
  have ne : ∀ i j, i ≠ j → p i ≠ p j := fun i j h e => h (hinj e)
  have hu_cases : H.α (H.σ r) = H.σ (H.σ r) := by
    obtain ⟨i, hi⟩ := key (H.α (H.σ r))
    have hu : H.α (p i) = H.σ r := by rw [hi, H.α2]
    fin_cases i
    · exact absurd (show p 4 = p 2 from (show H.α q = H.σ r from hu).symm.trans hq) (ne 4 2 (by decide))
    · exact absurd (show p 4 = p 3 from (show H.α (H.σ q) = H.σ r from hu).symm) (ne 4 3 (by decide))
    · exact absurd (show p 4 = p 0 from (show H.α (H.σ (H.σ q)) = H.σ r from hu).symm.trans hαa)
        (ne 4 0 (by decide))
    · exact absurd (show p 4 = p 1 from (show H.α r = H.σ r from hu).symm.trans hαr) (ne 4 1 (by decide))
    · -- `σ r` is a boundary segment; then so is `σ² r`, contradicting one-segment components
      exfalso
      have hb : H.α (H.σ r) = H.σ r := hi.symm
      obtain ⟨j, hj⟩ := key (H.α (H.σ (H.σ r)))
      have hv0 : H.α (p j) = H.σ (H.σ r) := by rw [hj, H.α2]
      have hv : H.α (H.σ (H.σ r)) = H.σ (H.σ r) := by
        fin_cases j
        · exact absurd (show p 5 = p 2 from (show H.α q = _ from hv0).symm.trans hq) (ne 5 2 (by decide))
        · exact absurd (show p 5 = p 3 from (show H.α (H.σ q) = _ from hv0).symm) (ne 5 3 (by decide))
        · exact absurd (show p 5 = p 0 from (show H.α (H.σ (H.σ q)) = _ from hv0).symm.trans hαa)
            (ne 5 0 (by decide))
        · exact absurd (show p 5 = p 1 from (show H.α r = _ from hv0).symm.trans hαr) (ne 5 1 (by decide))
        · exact absurd (show p 5 = p 4 from (show H.α (H.σ r) = _ from hv0).symm.trans hb)
            (ne 5 4 (by decide))
        · exact hj.symm
      have hbs : H.bsucc (H.σ r) = H.σ (H.σ r) := (H.bsucc_eq_iff hb hv).mpr rfl
      rw [hcomp _ hb] at hbs
      exact H.σ_ne_σσ r hbs
    · exact hi.symm
  have hv' : H.α (H.σ (H.σ r)) = H.σ r := by rw [← hu_cases, H.α2]
  refine ⟨hcard6, fun x => ?_⟩
  obtain ⟨i, rfl⟩ := key x
  fin_cases i
  · exact hqa
  · exact hσq
  · show H.α (H.σ (H.σ q)) ≠ H.σ (H.σ q); rw [hαa]; exact Ne.symm (H.σσ_ne q)
  · show H.α r ≠ r; rw [hαr]; exact Ne.symm a3
  · show H.α (H.σ r) ≠ H.σ r; rw [hu_cases]; exact Ne.symm (H.σ_ne_σσ r)
  · show H.α (H.σ (H.σ r)) ≠ H.σ (H.σ r); rw [hv']; exact H.σ_ne_σσ r

end Gluing

/-- The thrice-punctured sphere (variant of `base_S3` with `2 ≤ numV`). -/
theorem base_S3' {D1 D2 : Type} [Fintype D1] [DecidableEq D1] [Fintype D2] [DecidableEq D2]
    {G1 : Gluing D1} {G2 : Gluing D2} (hc1 : G1.Connected) (hc2 : G2.Connected) (T : SameType G1 G2)
    (hcard : Fintype.card D1 = 6) (hbc : G1.bdryCount = 0) (hV : 2 ≤ G1.numV) :
    FlipIso G1 G2 T.bdry := by
  classical
  have hcard2 : Fintype.card D2 = 6 := T.card_eq ▸ hcard
  have hcl1 : ∀ x, G1.α x ≠ x := G1.closed_of_bdryCount hbc
  have hcl2 : ∀ x, G2.α x ≠ x := G2.closed_of_bdryCount (T.bdryCount_eq ▸ hbc)
  have hV2 : 2 ≤ G2.numV := T.numV_eq ▸ hV
  have hne1 : Nonempty D1 := Fintype.card_pos_iff.mp (by omega)
  have hne2 : Nonempty D2 := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d1⟩ := hne1
  obtain ⟨d2⟩ := hne2
  obtain ⟨es1, q1, -, hq1⟩ := G1.exists_enclosed hc1 (p := d1) (fun d _ => hcl1 d) hV
  obtain ⟨es2, q2, -, hq2⟩ := G2.exists_enclosed hc2 (p := d2) (fun d _ => hcl2 d) hV2
  refine FlipIso.of_flipSeq es1 es2 ?_
  obtain ⟨a1, a2, a3, a4, a5⟩ := (G1.flipSeq es1).S3_struct hcard hcl1 hq1
  obtain ⟨b1, b2, b3, b4, b5⟩ := (G2.flipSeq es2).S3_struct hcard2 hcl2 hq2
  have p1inj := (G1.flipSeq es1).two_tri_injective q1 _ a2 a3 a4
  have p2inj := (G2.flipSeq es2).two_tri_injective q2 _ b2 b3 b4
  have hσ6 : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (u v : D) (i : Fin 6),
      G.σ ((![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] : Fin 6 → D) i) =
        ![u, G.σ u, G.σ (G.σ u), v, G.σ v, G.σ (G.σ v)] (![1, 2, 0, 4, 5, 3] i) := by
    intro D _ _ G u v i; fin_cases i <;> simp [G.σ3]
  have hαt : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (q : D),
      G.α q = G.σ (G.σ q) → G.α (G.σ (G.α (G.σ q))) = G.σ (G.σ (G.α (G.σ q))) → ∀ i,
      G.α ((![q, G.σ q, G.σ (G.σ q), G.α (G.σ q), G.σ (G.α (G.σ q)), G.σ (G.σ (G.α (G.σ q)))] : Fin 6 → D) i)
        = ![q, G.σ q, G.σ (G.σ q), G.α (G.σ q), G.σ (G.α (G.σ q)), G.σ (G.σ (G.α (G.σ q)))]
          (![2, 3, 0, 1, 5, 4] i) := by
    intro D _ _ G q hq hu i
    have hαa : G.α (G.σ (G.σ q)) = q := by rw [← hq, G.α2]
    fin_cases i <;> simp [hq, hu, hαa, G.α2, G.α_eq_of_α_eq hu]
  let ψ := isoOfPos (G1 := G1.flipSeq es1) (G2 := G2.flipSeq es2) _ _ p1inj p2inj hcard hcard2 _ _
    (hσ6 _ _ _) (hαt _ q1 a1 a5) (hσ6 _ _ _) (hαt _ q2 b1 b5)
  exact ⟨[], [], Iso.ofEq (flipSeq_nil _) (flipSeq_nil _).symm ψ, fun b => absurd b.2 (hcl1 b.1)⟩

/-- **Flip-connectivity modulo isomorphism for all triangulated surfaces**, by strong induction on the
measure. -/
theorem connUpTo_all : ∀ n, ConnUpTo allClass n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro D1 D2 _ _ _ _ G1 G2 hc1 hc2 T hP hmeas
  have hPflip : ∀ {D : Type} [Fintype D] [DecidableEq D] (G : Gluing D) (es : List D),
      allClass G → allClass (G.flipSeq es) := fun _ _ _ => trivial
  have hPear : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} {T : Finset D}
      (hE : Gluing.IsEar H s T), allClass H → allClass (earRemove hE) := fun _ _ => trivial
  have hPrem : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {q : D} (hP : Gluing.PData H q),
      allClass H → allClass (removeP hP) := fun _ _ => trivial
  have hPremH : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} {s : D} (hH : Gluing.HData H s),
      allClass H → allClass (removeH hH) := fun _ _ => trivial
  have hPcut : ∀ {D : Type} [Fintype D] [DecidableEq D] {H : Gluing D} (d : D),
      allClass H → allClass (H.cutG d) := fun _ _ => trivial
  by_cases h3 : Fintype.card D1 ≤ 3
  · exact base_card3 T h3
  by_cases hb : ∃ b : G1.Bdry, G1.bsucc b.1 ≠ b.1
  · obtain ⟨b, hb⟩ := hb
    exact ear_step hPflip hPear (IH (Fintype.card D1 + G1.gluedCount - 5) (by omega)) hc1 hc2 T hP b hb
      (by omega) (by omega)
  push_neg at hb
  have hcomp : ∀ b, G1.α b = b → G1.bsucc b = b := fun b hb' => hb ⟨b, hb'⟩
  have hd : Nonempty D1 := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d⟩ := hd
  have hV1 := G1.numV_pos d
  have hcV := G1.bdryCount_le_numV
  by_cases hpunct : ∃ p : D1, ∀ d, (⟦d⟧ : G1.Vtx) = ⟦p⟧ → G1.α d ≠ d
  · obtain ⟨p, hp⟩ := hpunct
    by_cases hV : 2 ≤ G1.numV
    · by_cases h9 : 9 ≤ Fintype.card D1
      · exact e1_step hPflip hPrem (IH (Fintype.card D1 + G1.gluedCount - 12) (by omega)) hc1 hc2 T hP hp hV
          hcomp h9 (by omega)
      · -- the thrice-punctured sphere
        push_neg at h9
        obtain ⟨es, q, hpq, hq1⟩ := G1.exists_enclosed hc1 hp hV
        have hqa : (G1.flipSeq es).α q ≠ q := hpq q rfl
        have hq : (G1.flipSeq es).α q = (G1.flipSeq es).σ ((G1.flipSeq es).σ q) := by
          have e := (G1.flipSeq es).eq_of_vsize_one hq1 (vtx_step (G1.flipSeq es) hqa).symm
          calc (G1.flipSeq es).α q
              = (G1.flipSeq es).σ ((G1.flipSeq es).σ ((G1.flipSeq es).σ ((G1.flipSeq es).α q))) :=
                ((G1.flipSeq es).σ3 _).symm
            _ = _ := by rw [e]
        have hcompH : ∀ b, (G1.flipSeq es).α b = b → (G1.flipSeq es).bsucc b = b := fun b hb => by
          rw [bsucc_flipSeq G1 es hb]; exact hcomp b hb
        obtain ⟨h6, hclH⟩ := (G1.flipSeq es).small_struct (hc1.flipSeq es) (by omega) (by omega) hcompH hq hqa
        exact base_S3' hc1 hc2 T h6 (G1.bdryCount_of_closed hclH) hV
    · -- one marked point: a closed surface
      have hV1' : G1.numV = 1 := by omega
      have hlt := G1.bdryCount_lt_of_puncture hp
      have hcl : ∀ x, G1.α x ≠ x := G1.closed_of_bdryCount (by omega)
      have hglued : G1.gluedCount = Fintype.card D1 := by
        unfold gluedCount
        exact Fintype.card_congr (Equiv.subtypeUnivEquiv hcl)
      exact e4_step hPcut (IH (Fintype.card D1 + G1.gluedCount - 2) (by omega)) hc1 hc2 T hP hcl hV1' d
        (by omega)
  · -- no punctures: close a one-segment boundary component
    push_neg at hpunct
    have hle : G1.numV ≤ G1.bdryCount := by
      by_contra h; push_neg at h
      obtain ⟨p, hp⟩ := G1.exists_puncture_of_lt h
      obtain ⟨d', hd', hd''⟩ := hpunct p
      exact hp d' hd' hd''
    have hnp : G1.numV = G1.bdryCount := by omega
    have hbpos : 0 < Fintype.card G1.Bdry := by
      have : 0 < G1.bdryCount := by omega
      exact this
    obtain ⟨⟨s, hs⟩⟩ := Fintype.card_pos_iff.mp hbpos
    exact e3_step hPremH (IH (Fintype.card D1 + G1.gluedCount - 5) (by omega)) hc1 hc2 T hP hs (hcomp s hs)
      hnp (by omega) (by omega)

end QuiverMutation.Surfaces
