import QuiverMutation.Surfaces2.Tagged

/-!
# Connectivity of tagged triangulations (SURF2; [FST, Prop 7.10] modulo the mapping class group)

* `TagTri.TReach`: related by a sequence of tagged flips; `TagTri.TFlipIso`: both related by tagged flips to
  tagged triangulations that are isomorphic as (unlabelled) tagged triangulations, i.e. by an isomorphism of the
  ideal triangulations `T°` extending the boundary correspondence and respecting the signs at all punctures that
  are not enclosed by self-folded triangles (at enclosed punctures the sign does not change the tagged
  triangulation, [FST, Lemma 9.3]).
* `prop_7_10` — **[FST, Prop 7.10] modulo the mapping class group**: unless the surface is closed with exactly one
  puncture, any two tagged triangulations of the same surface type are related by tagged flips and an
  isomorphism; `prop_7_10_closed`: for closed surfaces with one puncture, this happens iff the two tagged
  triangulations have the same tag at the puncture (two components: all ends plain / all ends notched).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.Surfaces

open Relation FlipLocal Gluing

namespace Gluing

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma flippable_alpha (G : Gluing D) {e : D} (h : G.Flippable e) : G.Flippable (G.α e) :=
  ⟨by rw [G.α2]; exact fun h2 => h.1 h2.symm, fun hf => h.2 ((Fold_alpha G e).mp hf)⟩

/-- The flip of an arc does not depend on the dart chosen. -/
lemma flip_alpha (G : Gluing D) (e : D) : G.flip (G.α e) = G.flip e := by
  by_cases h : G.Flippable e
  · have h' := G.flippable_alpha h
    have hs : ∀ u, G.sixPos (G.α e) u = G.sixPos e (![3, 4, 5, 0, 1, 2] u) := by
      intro u; fin_cases u <;> simp [sixPos, G.α2]
    refine Gluing.ext' ?_ rfl
    rw [flipCore_σ h', flipCore_σ h]
    funext x
    by_cases hx : ∃ u, G.sixPos e u = x
    · obtain ⟨u, rfl⟩ := hx
      have hu : G.sixPos e u = G.sixPos (G.α e) (![3, 4, 5, 0, 1, 2] u) := by
        rw [hs]; fin_cases u <;> rfl
      rw [flipσ_sixPos h]
      conv_lhs => rw [hu]
      rw [flipσ_sixPos h', hs]
      congr 1
      fin_cases u <;> rfl
    · push_neg at hx
      have hx' : ∀ u, G.sixPos (G.α e) u ≠ x := by intro u; rw [hs]; exact hx _
      rw [flipσ_out hx, flipσ_out hx']
  · have h' : ¬ G.Flippable (G.α e) := fun h' => h (by
      have := G.flippable_alpha h'; rwa [G.α2] at this)
    rw [flip_of_not h, flip_of_not h']

/-- A puncture enclosed by a self-folded triangle. -/
def Enc (G : Gluing D) (d : D) : Prop := ∃ q, (⟦q⟧ : G.Vtx) = ⟦d⟧ ∧ G.α q = G.σ (G.σ q)

lemma foldQ_eq (G : Gluing D) {q : D} {c : Arc G.α} (hc : arcOf G.α q = some c) (hq : G.α q = G.σ (G.σ q)) :
    G.foldQ c = q := by
  classical
  unfold foldQ
  rcases eq_or_eq_alpha_of_arcOf hc (arcOf_rep c) with h | h
  · rw [h, if_pos hq]
  · rw [h, G.α2, if_neg]
    rw [hq, G.σ3]
    exact fun h' => G.σne q h'.symm

lemma fold_rep_of (G : Gluing D) {q : D} {c : Arc G.α} (hc : arcOf G.α q = some c)
    (hq : G.α q = G.σ (G.σ q)) : G.Fold (rep c) := by
  rcases eq_or_eq_alpha_of_arcOf hc (arcOf_rep c) with h | h
  · rw [h]; exact Or.inr hq
  · rw [h, Fold_alpha]; exact Or.inr hq

end Gluing

namespace TagTri

variable {D : Type*} [Fintype D] [DecidableEq D] {L : Type*} [DecidableEq L]

/-- Related by a sequence of tagged flips. -/
def TReach (T T' : TagTri D L) : Prop := ReflTransGen (fun A B : TagTri D L => ∃ k, B = A.tflip k) T T'

lemma flipSeq_one (H : Gluing D) (x : D) : H.flipSeq [x] = H.flip x := by
  rw [show [x] = [] ++ [x] from rfl, flipSeq_append, flipSeq_nil]

lemma tflip_G (T : TagTri D L) (k : L) : ∃ es : List D, (T.tflip k).G = T.G.flipSeq es := by
  unfold tflip
  split_ifs with hf hp
  · refine ⟨[], ?_⟩
    rw [flipSeq_nil]; rfl
  · refine ⟨[rep ((T.G.piA (T.lab k)).get (Option.isSome_iff_ne_none.mpr hp))], ?_⟩
    rw [flipSeq_one]; rfl
  · refine ⟨[rep (T.lab k)], ?_⟩
    rw [flipSeq_one]; rfl

lemma TReach_G {T T' : TagTri D L} (h : TReach T T') : ∃ es : List D, T'.G = T.G.flipSeq es := by
  induction h with
  | refl => exact ⟨[], by rw [flipSeq_nil]⟩
  | tail _ hbc ih =>
    rename_i b c _
    obtain ⟨es, hes⟩ := ih
    obtain ⟨k, rfl⟩ := hbc
    obtain ⟨es', hes'⟩ := tflip_G b k
    refine ⟨es ++ es', ?_⟩
    rw [hes', hes, flipSeq_append_list]

lemma TReach.trans {T1 T2 T3 : TagTri D L} (h1 : TReach T1 T2) (h2 : TReach T2 T3) : TReach T1 T3 :=
  ReflTransGen.trans h1 h2

lemma TReach.single (T : TagTri D L) (k : L) : TReach T (T.tflip k) := ReflTransGen.single ⟨k, rfl⟩

/-- The label of the arc of a glued dart. -/
noncomputable def kOf (T : TagTri D L) (e : D) (he : T.G.α e ≠ e) : L :=
  T.lab.symm (arcOf_some_of_ne he).choose

lemma lab_kOf (T : TagTri D L) (e : D) (he : T.G.α e ≠ e) :
    arcOf T.G.α e = some (T.lab (T.kOf e he)) := by
  unfold kOf; rw [Equiv.apply_symm_apply]; exact (arcOf_some_of_ne he).choose_spec

lemma rep_kOf (T : TagTri D L) (e : D) (he : T.G.α e ≠ e) :
    rep (T.lab (T.kOf e he)) = e ∨ rep (T.lab (T.kOf e he)) = T.G.α e :=
  eq_or_eq_alpha_of_arcOf (T.lab_kOf e he) (arcOf_rep _)

/-- A tagged flip at a flippable arc of `T°` is the ordinary flip. -/
lemma tflip_kOf_G (T : TagTri D L) {e : D} (h : T.G.Flippable e) : (T.tflip (T.kOf e h.1)).G = T.G.flip e := by
  have hnf : ¬ T.G.Fold (rep (T.lab (T.kOf e h.1))) := by
    rcases T.rep_kOf e h.1 with hr | hr <;> rw [hr]
    · exact h.2
    · rw [Fold_alpha]; exact h.2
  rw [tflip_of_not hnf]
  show T.G.flip (rep (T.lab (T.kOf e h.1))) = _
  rcases T.rep_kOf e h.1 with hr | hr <;> rw [hr]
  exact T.G.flip_alpha e

lemma tflip_kOf_ε (T : TagTri D L) {e : D} (h : T.G.Flippable e) {d : D} (h1 : d ≠ e) (h2 : d ≠ T.G.α e) :
    (T.tflip (T.kOf e h.1)).ε d = T.ε d := by
  have hnf : ¬ T.G.Fold (rep (T.lab (T.kOf e h.1))) := by
    rcases T.rep_kOf e h.1 with hr | hr <;> rw [hr]
    · exact h.2
    · rw [Fold_alpha]; exact h.2
  rw [tflip_of_not hnf]
  show T.G.epsFlip _ T.ε T.ε_const d = T.ε d
  rcases T.rep_kOf e h.1 with hr | hr <;> rw [hr]
  · exact T.G.epsFlip_of_ne _ _ h1 h2
  · exact T.G.epsFlip_of_ne _ _ h2 (by rw [T.G.α2]; exact h1)

/-- An ordinary flip keeps constant signs. -/
lemma flipOrd_ε_const (T : TagTri D L) (e : D) (h : T.G.Flippable e) {c : Bool} (hc : ∀ d, T.ε d = c) (d : D) :
    (T.flipOrd e h).ε d = c := by
  show T.G.εV T.ε T.ε_const (T.G.flipLabel e d) = c
  induction T.G.flipLabel e d using Quotient.inductionOn with
  | h x => exact hc x

/-! ### Counting notched punctures -/

/-- The number of marked points with switched sign. -/
noncomputable def N (T : TagTri D L) : ℕ :=
  by classical exact Fintype.card {v : T.G.Vtx // T.G.εV T.ε T.ε_const v = true}

lemma N_flipOrd (T : TagTri D L) (e : D) (h : T.G.Flippable e) : (T.flipOrd e h).N = T.N := by
  classical
  unfold N
  have hbij : Function.Bijective (flipVtxMap h) := ⟨flipVtxMap_injective h, flipVtxMap_surjective h⟩
  refine Fintype.card_congr ((Equiv.ofBijective _ hbij).subtypeEquiv (fun v => ?_))
  induction v using Quotient.inductionOn with
  | h d => rfl

lemma N_toggle (T : TagTri D L) (q : D) (hq : T.G.α q = T.G.σ (T.G.σ q)) (lab' : L ≃ Arc T.G.α)
    (hεq : T.ε q = true) : (T.toggle q hq lab').N + 1 = T.N := by
  classical
  have key : ∀ v : T.G.Vtx, (T.toggle q hq lab').G.εV (T.toggle q hq lab').ε (T.toggle q hq lab').ε_const v = true
      ↔ (T.G.εV T.ε T.ε_const v = true ∧ v ≠ ⟦q⟧) := by
    intro v
    induction v using Quotient.inductionOn with
    | h d =>
      show T.G.epsTog q T.ε d = true ↔ T.ε d = true ∧ _
      unfold epsTog
      by_cases hd : (⟦d⟧ : T.G.Vtx) = ⟦q⟧
      · rw [if_pos hd, T.ε_const d q hd, hεq]; simp [hd]
      · rw [if_neg hd]; simp [hd]
  have hq' : T.G.εV T.ε T.ε_const ⟦q⟧ = true := hεq
  let a : {v : T.G.Vtx // T.G.εV T.ε T.ε_const v = true} := ⟨⟦q⟧, hq'⟩
  let e1 : {v : T.G.Vtx // (T.toggle q hq lab').G.εV (T.toggle q hq lab').ε (T.toggle q hq lab').ε_const v = true}
      ≃ {b : {v : T.G.Vtx // T.G.εV T.ε T.ε_const v = true} // b ≠ a} :=
    { toFun := fun v => ⟨⟨v.1, ((key v.1).mp v.2).1⟩, fun h => ((key v.1).mp v.2).2 (congrArg Subtype.val h)⟩
      invFun := fun b => ⟨b.1.1, (key b.1.1).mpr ⟨b.1.2, fun h => b.2 (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 := Fintype.card_congr e1
  have h2 := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at h2
  unfold N
  convert (congrArg (· + 1) h1).trans h2 using 1

lemma N_eq_zero (T : TagTri D L) (h : T.N = 0) (d : D) : T.ε d = false := by
  classical
  unfold N at h
  rw [Fintype.card_eq_zero_iff] at h
  by_contra hd
  exact h.false ⟨⟦d⟧, by simpa using hd⟩

/-! ### Enclosing a notched puncture -/

lemma punct_of_ε (T : TagTri D L) {p : D} (hp : T.ε p = true) :
    ∀ d, (⟦d⟧ : T.G.Vtx) = ⟦p⟧ → T.G.α d ≠ d := by
  intro d hd hb
  have := T.bdry_plain d hb
  rw [T.ε_const d p hd, hp] at this
  exact Bool.noConfusion this

/-- **Enclosing a notched puncture by tagged (ordinary) flips**, keeping track of the puncture. -/
theorem exists_encl_tagged : ∀ (n : ℕ) (T : TagTri D L) (p : D), T.G.Connected → 2 ≤ T.G.numV →
    T.ε p = true → T.G.vsize ⟦p⟧ ≤ n →
    ∃ T' : TagTri D L, TReach T T' ∧ T'.N = T.N ∧ ∃ q, T'.G.α q = T'.G.σ (T'.G.σ q) ∧ T'.ε q = true := by
  intro n
  induction n with
  | zero => intro T p _ _ _ h0; have := T.G.one_le_vsize p; omega
  | succ n ih =>
    intro T p hc hV hp hle
    have hpunct := T.punct_of_ε hp
    by_cases h1 : T.G.vsize ⟦p⟧ = 1
    · refine ⟨T, ReflTransGen.refl, rfl, p, ?_, hp⟩
      have hpa := hpunct p rfl
      have e := T.G.eq_of_vsize_one h1 (vtx_step T.G hpa).symm
      calc T.G.α p = T.G.σ (T.G.σ (T.G.σ (T.G.α p))) := (T.G.σ3 _).symm
        _ = T.G.σ (T.G.σ p) := by rw [e]
    · obtain ⟨e, q, hf, hqe, hqae, hqp, hlt⟩ :=
        T.G.exists_flip_lower_puncture hc hpunct (by have := T.G.one_le_vsize p; omega) hV
      set T1 := T.tflip (T.kOf e hf.1) with hT1
      have hG1 : T1.G = T.G.flip e := T.tflip_kOf_G hf
      have hq1 : T1.ε q = true := by
        rw [hT1, T.tflip_kOf_ε hf hqe hqae, T.ε_const q p hqp, hp]
      have hN1 : T1.N = T.N := by
        have hnf : ¬ T.G.Fold (rep (T.lab (T.kOf e hf.1))) := by
          rcases T.rep_kOf e hf.1 with hr | hr <;> rw [hr]
          · exact hf.2
          · rw [Fold_alpha]; exact hf.2
        rw [hT1, tflip_of_not hnf, N_flipOrd]
      have hc1 : T1.G.Connected := by rw [hG1]; exact hc.flip e
      have hV1 : 2 ≤ T1.G.numV := by rw [hG1, numV_flip]; exact hV
      have hle1 : T1.G.vsize ⟦q⟧ ≤ n := by
        have : T1.G.vsize ⟦q⟧ = (T.G.flip e).vsize ⟦q⟧ := by rw [hG1]
        omega
      obtain ⟨T', hR, hN, q', hq'⟩ := ih T1 q hc1 hV1 hq1 hle1
      exact ⟨T', (TReach.single T _).trans hR, hN.trans hN1, q', hq'⟩

/-- Unless the surface is closed with one puncture, every tagged triangulation can be flipped to one with all
tags plain. -/
theorem exists_plain : ∀ (n : ℕ) (T : TagTri D L), T.N ≤ n → T.G.Connected →
    ¬ (T.G.bdryCount = 0 ∧ T.G.numV = 1) → ∃ T' : TagTri D L, TReach T T' ∧ ∀ d, T'.ε d = false := by
  intro n
  induction n with
  | zero => intro T hN _ _; exact ⟨T, ReflTransGen.refl, T.N_eq_zero (by omega)⟩
  | succ n ih =>
    intro T hN hc hex
    by_cases h0 : T.N = 0
    · exact ⟨T, ReflTransGen.refl, T.N_eq_zero h0⟩
    obtain ⟨p, hp⟩ : ∃ p, T.ε p = true := by
      by_contra hcon
      push_neg at hcon
      exact h0 (by
        classical
        unfold N
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun v => ?_⟩
        obtain ⟨v, hv⟩ := v
        induction v using Quotient.inductionOn with
        | h d => have := hcon d; simp_all [εV])
    have hpunct := T.punct_of_ε hp
    have hV : 2 ≤ T.G.numV := by
      by_contra hV
      apply hex
      have hV1 : T.G.numV = 1 := by have := T.G.numV_pos p; omega
      refine ⟨?_, hV1⟩
      unfold bdryCount
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun b => ?_⟩
      have hsub : Subsingleton T.G.Vtx :=
        Fintype.card_le_one_iff_subsingleton.mp (by unfold numV at hV1; omega)
      exact hpunct b.1 (Subsingleton.elim _ _) b.2
    obtain ⟨T1, hR1, hN1, q, hq, hεq⟩ := exists_encl_tagged _ T p hc hV hp le_rfl
    have hqa : T1.G.α q ≠ q := by rw [hq]; exact T1.G.σσ_ne q
    set k := T1.kOf q hqa with hk
    have hck := T1.lab_kOf q hqa
    have hf : T1.G.Fold (rep (T1.lab k)) := T1.G.fold_rep_of hck hq
    have hfq : T1.G.foldQ (T1.lab k) = q := T1.G.foldQ_eq hck hq
    set T2 := T1.tflip k with hT2
    have hN2 : T2.N + 1 = T1.N := by
      rw [hT2]
      unfold tflip
      rw [dif_pos hf]
      split_ifs with hp'
      · have := T1.N_toggle _ (T1.G.foldQ_spec hf) T1.lab (by rw [hfq]; exact hεq)
        exact this
      · rw [N_flipOrd]
        exact T1.N_toggle _ (T1.G.foldQ_spec hf) _ (by rw [hfq]; exact hεq)
    have hR2 : TReach T T2 := hR1.trans (TReach.single T1 k)
    obtain ⟨es, hes⟩ := TReach_G hR2
    have hc2 : T2.G.Connected := by rw [hes]; exact hc.flipSeq es
    have hex2 : ¬ (T2.G.bdryCount = 0 ∧ T2.G.numV = 1) := by
      rw [hes, numV_flipSeq]
      exact hex
    obtain ⟨T', hR', hT'⟩ := ih T2 (by omega) hc2 hex2
    exact ⟨T', hR2.trans hR', hT'⟩

/-- Ordinary flip sequences lift to tagged flips, keeping constant signs. -/
theorem lift_flipSeq : ∀ (es : List D) (T : TagTri D L) (c : Bool), (∀ d, T.ε d = c) →
    ∃ T' : TagTri D L, TReach T T' ∧ T'.G = T.G.flipSeq es ∧ ∀ d, T'.ε d = c
  | [], T, c, hc => ⟨T, ReflTransGen.refl, by rw [flipSeq_nil], hc⟩
  | e :: es, T, c, hc => by
    by_cases hf : T.G.Flippable e
    · have hnf : ¬ T.G.Fold (rep (T.lab (T.kOf e hf.1))) := by
        rcases T.rep_kOf e hf.1 with hr | hr <;> rw [hr]
        · exact hf.2
        · rw [Fold_alpha]; exact hf.2
      have hc1 : ∀ d, (T.tflip (T.kOf e hf.1)).ε d = c := by
        rw [tflip_of_not hnf]; exact T.flipOrd_ε_const _ _ hc
      obtain ⟨T', hR, hG, hε⟩ := lift_flipSeq es (T.tflip (T.kOf e hf.1)) c hc1
      refine ⟨T', (TReach.single T _).trans hR, ?_, hε⟩
      rw [hG, T.tflip_kOf_G hf]
      rfl
    · obtain ⟨T', hR, hG, hε⟩ := lift_flipSeq es T c hc
      refine ⟨T', hR, ?_, hε⟩
      rw [hG, flipSeq_cons, flip_of_not hf]

end TagTri

end QuiverMutation.Surfaces
