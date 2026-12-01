import QuiverMutation.SmallCancel.Band.Region
import QuiverMutation.SmallCancel.Corridor.Pinch

/-!
# The band count, part 5: the region loop

`docs/collatz/BAND-BLUEPRINT.md`, §8. A region is a reduced word `ω` with a derivation by the `c`-free relators
(`FaceR`) and the invariant `SegOK (Cert R) β ω`. One round builds a diagram (`bouquet_tok`, `fold_reduce_tok`),
pinches off an innermost `t,s`-corridor inside the part after the first segment (`pinch_linear`), certifies the new
side (`cert_side`) and continues with the outer part. Each round removes two stable letters and pays the corridor
length out of the `t,s`-face count. At the end, `β ∈ KC (Cert (R + N))` (`region_bound`).
-/

namespace SmallCancel.Band

open SmallCancel.Diagram Collatz Collatz.Tern WordProblem Multiplicative

/-! ### Faces of the `c`-free relators -/

/-- Face boundaries of the `c`-free relators. -/
def FaceR (l : Word 6) : Prop :=
  ∃ r ∈ ternRels, isCRel r = false ∧ (l.IsRotated r ∨ l.IsRotated (rinv finv r))

theorem cfree_rels : ∀ r ∈ ternRels, isCRel r = false → (∀ p ∈ r, p.1 ≠ 4) ∧ r ≠ [] ∧
    (r.countP stTS = 0 ∨ r.countP stTS = 2) ∧ (r.countP stTS ≠ 0 → r ∈ tsRels) := by
  decide +kernel

theorem evalW_rinv {Q : Type*} [Group Q] (f : Fin 6 → Q) (w : Word 6) :
    evalW f (rinv finv w) = (evalW f w)⁻¹ := by
  induction w with
  | nil => simp [rinv]
  | cons q w ih =>
    rw [show rinv finv (q :: w) = rinv finv w ++ [finv q] by simp [rinv], evalW_append, ih, evalW_cons]
    rcases q with ⟨j, b⟩
    cases b <;> simp [finv]

theorem evalW_rot_eq_one {Q : Type*} [Group Q] (f : Fin 6 → Q) {l r : Word 6} (h : l.IsRotated r)
    (hr : evalW f r = 1) : evalW f l = 1 := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, evalW_append] at hr
  rw [← List.take_append_drop (n % l.length) l, evalW_append]
  rw [mul_eq_one_iff_eq_inv] at hr ⊢
  rw [hr, inv_inv]

theorem FaceR.flip {l : Word 6} (h : FaceR l) : FaceR (rinv finv l) := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · exact ⟨r, hr, hc, Or.inr (IsRotated.rinv h)⟩
  · refine ⟨r, hr, hc, Or.inl ?_⟩
    have := IsRotated.rinv (inv := finv) h
    rwa [rinv_rinv finv_finv] at this

theorem FaceR.rot {l l' : Word 6} (h : FaceR l') (hl : l.IsRotated l') : FaceR l := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · exact ⟨r, hr, hc, Or.inl (hl.trans h)⟩
  · exact ⟨r, hr, hc, Or.inr (hl.trans h)⟩

theorem FaceR.countP {l : Word 6} (h : FaceR l) : l.countP stTS = 0 ∨ l.countP stTS = 2 := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · rw [countP_rotated h]; exact (cfree_rels r hr hc).2.2.1
  · rw [countP_rotated h, countP_rinv stTS_finv]; exact (cfree_rels r hr hc).2.2.1

theorem FaceR.ts {l : Word 6} (h : FaceR l) (h0 : l.countP stTS ≠ 0) :
    ∃ r ∈ tsRels, l.IsRotated r ∨ l.IsRotated (rinv finv r) := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · exact ⟨r, (cfree_rels r hr hc).2.2.2 (by rwa [countP_rotated h] at h0), Or.inl h⟩
  · exact ⟨r, (cfree_rels r hr hc).2.2.2 (by rwa [countP_rotated h, countP_rinv stTS_finv] at h0), Or.inr h⟩

theorem FaceR.cfree {l : Word 6} (h : FaceR l) : ∀ p ∈ l, p.1 ≠ 4 := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · intro p hp; exact (cfree_rels r hr hc).1 p (h.mem_iff.1 hp)
  · intro p hp
    have hp' := h.mem_iff.1 hp
    simp only [SmallCancel.Diagram.rinv, List.mem_reverse, List.mem_map] at hp'
    obtain ⟨p', hp', rfl⟩ := hp'
    exact (cfree_rels r hr hc).1 p' hp'

theorem FaceR.ne_nil {l : Word 6} (h : FaceR l) : l ≠ [] := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · intro hl; subst hl
    exact (cfree_rels r hr hc).2.1 (List.isRotated_nil_iff.1 h.symm)
  · intro hl; subst hl
    have := List.isRotated_nil_iff.1 h.symm
    simp [SmallCancel.Diagram.rinv] at this
    exact (cfree_rels r hr hc).2.1 this

theorem FaceR.gT6 {l : Word 6} (h : FaceR l) : evalW gT6 l = 1 := by
  obtain ⟨r, hr, hc, h | h⟩ := h
  · exact evalW_rot_eq_one _ h (evalW_gT6_rel hr (cfree_rels r hr hc).1)
  · refine evalW_rot_eq_one _ h ?_
    rw [evalW_rinv, evalW_gT6_rel hr (cfree_rels r hr hc).1, inv_one]

theorem FaceR.wtL {l : Word 6} (h : FaceR l) (h0 : l.countP stTS ≠ 0) : wtL l = 1 := by
  simp [SmallCancel.Band.wtL, h0]

/-- Valid lollipop lists. -/
def ValidL (L : List (Word 6 × Word 6)) : Prop := ∀ q ∈ L, FaceR q.2

theorem FaceR.of_fcU {L : List (Word 6 × Word 6)} (hL : ValidL L) {i : ℕ} {l : Word 6} (h : FcU finv L i l) :
    FaceR l := by
  obtain ⟨hi, h | h⟩ := h
  · exact (hL _ (List.getElem_mem hi)).flip.rot h
  · exact (hL _ (List.getElem_mem hi)).rot h

theorem wtL_of_fcU {L : List (Word 6 × Word 6)} {i : ℕ} {l : Word 6} (h : FcU finv L i l) :
    wtL l = wtL (L.getD i ([], [])).2 := by
  obtain ⟨hi, h | h⟩ := h
  · rw [wtL_rot h, wtL_rinv, List.getD_eq_getElem _ _ hi]
  · rw [wtL_rot h, List.getD_eq_getElem _ _ hi]

/-! ### `gT6` kills derivations -/

theorem lift_cval {out : List (FreeGroup (Fin 6) × Word 6 × ℕ)} (h : ∀ e ∈ out, FaceR e.2.1) :
    FreeGroup.lift gT6 (cval out) = 1 := by
  rw [cval, map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply, map_mul, map_inv, lift_mk_eq_evalW, (h e he).gT6, inv_one, mul_one,
    mul_inv_cancel]

theorem lift_lolWord {L : List (Word 6 × Word 6)} (hL : ValidL L) :
    FreeGroup.lift gT6 (FreeGroup.mk (lolWord finv L)) = 1 := by
  rw [mk_lolWord, map_list_prod, List.map_map]
  apply List.prod_eq_one
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply, map_mul, map_inv, lift_mk_eq_evalW, (hL q hq).gT6, mul_one,
    mul_inv_cancel]

theorem isBase_of {w : Word 6} (hc : ∀ p ∈ w, p.1 ≠ 4) (hs : w.countP stTS = 0) : IsBase w := by
  intro p hp
  have h1 := hc p hp
  have h2 : stTS p = false := by simpa using List.countP_eq_zero.1 hs p hp
  rcases p with ⟨j, b⟩
  simp only [stTS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h2
  simp only at h1 ⊢
  fin_cases j <;> simp_all

/-! ### Cost accounting -/

theorem sum_le_costL (L : List (Word 6 × Word 6)) (I : List ℕ) (hI : I.Nodup) (hlt : ∀ i ∈ I, i < L.length) :
    (I.map fun i => wtL (L.getD i ([], [])).2).sum ≤ costL L := by
  set g : ℕ → ℕ := fun i => wtL (L.getD i ([], [])).2
  have hc : costL L = ((List.range L.length).map g).sum := by
    rw [costL]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, g]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]
  rw [hc]
  obtain ⟨l, hp, hs⟩ := List.subperm_of_subset hI (fun i hi => List.mem_range.2 (hlt i hi))
  rw [← (hp.map g).sum_eq]
  exact (hs.map g).sum_le_sum (fun _ _ => Nat.zero_le _)

/-! ### Corridors in a region -/

theorem chain_ts : ∀ (sides : List (Side (Fin 6))) (a b : Fin 6 × Bool), SChain a sides b → stTS a = true →
    (∀ q ∈ sides, FaceR (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP stTS = 0 ∧
      q.2.2.2.1.countP stTS = 0) →
    ∀ q ∈ sides, ∃ r ∈ tsRels, (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)).IsRotated r ∨
      (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)).IsRotated (rinv finv r)
  | [], _, _, _, _, _ => by simp
  | q :: l, a, b, h, ha, hF => by
    obtain ⟨hq, hl⟩ := h
    obtain ⟨hf, h1, h2⟩ := hF q List.mem_cons_self
    have hσ : stTS q.1 = true := by rw [hq]; exact ha
    have h0 : (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)).countP stTS ≠ 0 := by
      simp [List.countP_cons, hσ]
    have hts := hf.ts h0
    obtain ⟨r, hr, hrot⟩ := hts
    obtain ⟨hσ', -⟩ := face_struct hr hrot hσ h1 h2
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact ⟨r, hr, hrot⟩
    · refine chain_ts l _ b hl ?_ (fun q'' h'' => hF q'' (List.mem_cons_of_mem _ h'')) q' hq'
      rw [hσ', stTS_finv, stTS_finv, hσ]

theorem segOK_mid {C : Set Γ} {β : B3} {X u τ₂ : Word 6} {x x' : Fin 6 × Bool} (hx : stTS x = true)
    (hx' : stTS x' = true) (hu : u.countP stTS = 0) (h : SegOK C β (X ++ x :: (u ++ x' :: τ₂))) :
    valB u ∈ KC C := by
  unfold SegOK at h
  rw [segs_append_st hx, segs_append_st hx', segs_free hu] at h
  obtain ⟨X₀, Xs, hX⟩ : ∃ X₀ Xs, segs X = X₀ :: Xs := by
    cases h' : segs X with
    | nil => exact absurd h' (segs_ne_nil X)
    | cons X₀ Xs => exact ⟨X₀, Xs, rfl⟩
  obtain ⟨B, t, hB⟩ : ∃ B t, segs τ₂ = B ++ [t] := by
    rcases List.eq_nil_or_concat (segs τ₂) with h' | ⟨B, t, h'⟩
    · exact absurd h' (segs_ne_nil τ₂)
    · exact ⟨B, t, by rw [h', List.concat_eq_append]⟩
  rw [hX, hB] at h
  refine (h.2 (valB X₀) (valB t) (Xs.map valB ++ valB u :: B.map valB) (by simp)).2 _ (by simp)

theorem mem_sideA {sides : List (Side (Fin 6))} {p : Fin 6 × Bool} (h : p ∈ sideA sides) :
    ∃ q ∈ sides, p ∈ q.2.1 := by
  simp only [sideA, List.mem_flatten, List.mem_map] at h
  obtain ⟨_, ⟨q, hq, rfl⟩, hp⟩ := h
  exact ⟨q, hq, hp⟩

theorem mem_sideB {sides : List (Side (Fin 6))} {p : Fin 6 × Bool} (h : p ∈ sideB sides) :
    ∃ q ∈ sides, p ∈ q.2.2.2.1 := by
  simp only [sideB, List.mem_flatten, List.mem_map, List.mem_reverse] at h
  obtain ⟨_, ⟨q, hq, rfl⟩, hp⟩ := h
  exact ⟨q, hq, hp⟩

/-- **The region bound.** -/
theorem region_bound (β : B3) : ∀ (k : ℕ) (ω : Word 6) (L : List (Word 6 × Word 6)) (R N : ℕ),
    ω.countP stTS ≤ k → costL L ≤ N → ValidL L → FreeGroup.mk ω = FreeGroup.mk (lolWord finv L) →
    (∀ q ∈ ω, q.1 ≠ 4) → SegOK (Cert R) β ω → β ∈ KC (Cert (R + N)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ω L R N hk hN hL hmk hc hS
  set ω₀ := FreeGroup.reduce ω with hω₀
  have hred : FreeGroup.Red ω ω₀ := FreeGroup.reduce.red
  have hsub : ω₀.Sublist ω := FreeGroup.Red.sublist hred
  have hS₀ : SegOK (Cert R) β ω₀ := segOK_red hred hS
  have hc₀ : ∀ q ∈ ω₀, q.1 ≠ 4 := fun q hq => hc q (hsub.subset hq)
  have hmk₀ : FreeGroup.mk ω₀ = FreeGroup.mk (lolWord finv L) := by rw [FreeGroup.reduce.self, hmk]
  have hk₀ : ω₀.countP stTS ≤ ω.countP stTS := hsub.countP_le
  by_cases h0 : ω₀.countP stTS = 0
  · -- the end: no stable letters
    have hv : valB ω₀ = 1 :=
      valB_eq_one (isBase_of hc₀ h0) (by rw [← lift_mk_eq_evalW, hmk₀, lift_lolWord hL])
    obtain ⟨x, g, h, hg, hh, e⟩ := hS₀.1 (valB ω₀) (by rw [segs_free h0]; rfl)
    rw [hv] at e
    have e' : g * β * h = 1 := by
      have := congrArg (fun z => x⁻¹ * z * x) e
      simpa [mul_assoc] using this.symm
    have hβ : β = g⁻¹ * h⁻¹ := by
      calc β = g⁻¹ * (g * β * h) * h⁻¹ := by group
        _ = g⁻¹ * h⁻¹ := by rw [e']; group
    rw [hβ]
    exact KC_mono (Cert_mono (Nat.le_add_right R N)) (mul_mem_KC (inv_mem_KC hg) (inv_mem_KC hh))
  · have hpos : 0 < ω₀.countP stTS := Nat.pos_of_ne_zero h0
    have hne : ω₀ ≠ [] := by rintro h'; rw [h'] at hpos; simp at hpos
    have hIR : FreeGroup.IsReduced ω₀ := FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
    -- the diagram
    obtain ⟨D, Ω, tok, hI, hcyc, hlab, hT⟩ :=
      bouquet_tok finv finv_finv L (fun q hq => (hL q hq).ne_nil) ((0 : Fin 6), true)
    have hmkD : FreeGroup.mk ((D.o :: Ω).map D.lab) = FreeGroup.mk ω₀ := by
      have e2 : FreeGroup.mk [((0 : Fin 6), true), finv ((0 : Fin 6), true)] = 1 := mk_cons_finv _ []
      rw [hlab, ← FreeGroup.mul_mk, e2, mul_one, hmk₀]
    obtain ⟨D', Ω', tok', -, hI', hT', hcyc', hlab', -⟩ :=
      fold_reduce_tok (Fc := FcU finv L) hIR hne Ω.length D Ω tok rfl hI hT hcyc hmkD
    have hTD : TD D' finv tok' (FcU finv L) := ⟨hI'.1, hI'.2.1, hT'⟩
    -- the first segment and the rest
    set s := ω₀.takeWhile (fun q => !stTS q) with hs
    set τ := ω₀.dropWhile (fun q => !stTS q) with hτ
    have hsτ : s ++ τ = ω₀ := List.takeWhile_append_dropWhile
    have hs0 : s.countP stTS = 0 := List.countP_eq_zero.2 fun a ha => by
      have := List.mem_takeWhile_imp ha
      simpa using this
    have hτk : τ.countP stTS = ω₀.countP stTS := by
      rw [← hsτ, List.countP_append, hs0, zero_add]
    have hF2 : ∀ i l, FcU finv L i l → l.countP stTS = 0 ∨ l.countP stTS = 2 :=
      fun i l h => (FaceR.of_fcU hL h).countP
    obtain ⟨τ₁, u, τ₂, x, x', sides, oU, oR, hτeq, hu0, hxst, hch, hsides, hmkU, hmkR, hPT⟩ :=
      pinch_linear stTS stTS_finv hF2 (ω₀.countP stTS) D' Ω' tok' s τ hτk hpos hs0 hTD hcyc'
        (by rw [hlab', hsτ])
    -- the corridor
    have hsidesF : ∀ q ∈ sides, FaceR (q.1 :: (q.2.1 ++ q.2.2.1 :: q.2.2.2.1)) ∧ q.2.1.countP stTS = 0 ∧
        q.2.2.2.1.countP stTS = 0 := fun q hq => ⟨FaceR.of_fcU hL (hsides q hq).1, (hsides q hq).2⟩
    have hts := chain_ts sides (finv x) x' hch (by rw [stTS_finv]; exact hxst) hsidesF
    obtain ⟨hx', w, hwlen, hA, hB⟩ := corridor_sides hxst sides hch (fun q hq => ⟨hts q hq, (hsides q hq).2⟩)
    have hω : ω₀ = (s ++ τ₁) ++ x :: (u ++ x' :: τ₂) := by rw [← hsτ, hτeq, List.append_assoc]
    have hx'st : stTS x' = true := by rw [hx', stTS_finv]; exact hxst
    have hS₁ : SegOK (Cert R) β ((s ++ τ₁) ++ x :: (u ++ x' :: τ₂)) := hω ▸ hS₀
    have hu_mem : valB u ∈ KC (Cert R) := segOK_mid hxst hx'st hu0 hS₁
    have hsideA0 : (sideA sides).countP stTS = 0 := List.countP_eq_zero.2 fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_sideA hp
      exact List.countP_eq_zero.1 (hsides q hq).2.1 p hpq
    have hsideB0 : (sideB sides).countP stTS = 0 := List.countP_eq_zero.2 fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_sideB hp
      exact List.countP_eq_zero.1 (hsides q hq).2.2 p hpq
    have hcA : ∀ p ∈ sideA sides, p.1 ≠ 4 := fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_sideA hp
      exact (hsidesF q hq).1.cfree p (by simp [hpq])
    have hcB : ∀ p ∈ sideB sides, p.1 ≠ 4 := fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_sideB hp
      exact (hsidesF q hq).1.cfree p (by simp [hpq])
    have hcu : ∀ p ∈ u, p.1 ≠ 4 := fun p hp => hc₀ p (by rw [hω]; simp [hp])
    -- the value of the pinched arc
    have hvU : valB (sideB sides ++ u) = 1 := by
      refine valB_eq_one (isBase_of ?_ ?_) ?_
      · intro p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact hcB p hp
        · exact hcu p hp
      · rw [List.countP_append, hsideB0, hu0]
      · rw [← lift_mk_eq_evalW, hmkU]
        exact lift_cval fun e he => FaceR.of_fcU hL (hPT.2.1 e (List.mem_append_left _ he)).1
    have hvu : valB u = evalW (sideGen ((dat (finv x)).2.2.1 : ℤ) ((dat (finv x)).2.2.2 : ℤ)) w := by
      rw [valB_append, hB] at hvU
      exact (inv_mul_eq_one.1 hvU).symm
    have hcert := cert_side (σ := finv x) (by rw [stTS_finv]; exact hxst) w R (hvu ▸ hu_mem)
    rw [hwlen, ← hA] at hcert
    -- the new region
    have hS' : SegOK (Cert (R + sides.length)) β ((s ++ τ₁) ++ (sideA sides ++ τ₂)) :=
      segOK_replace (Cert_mono (Nat.le_add_right _ _)) hxst hx'st hu0 hsideA0 hcert hS₁
    have hmk' : FreeGroup.mk ((s ++ τ₁) ++ (sideA sides ++ τ₂)) = FreeGroup.mk (lolWord finv (toLol oR)) := by
      rw [mk_lolWord_toLol, ← hmkR]
      simp only [List.append_assoc]
    have hL' : ValidL (toLol oR) := fun q hq => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact (FaceR.of_fcU hL (hPT.2.1 e (List.mem_append_right _ he)).1).flip
    have hc' : ∀ q ∈ (s ++ τ₁) ++ (sideA sides ++ τ₂), q.1 ≠ 4 := by
      intro q hq
      simp only [List.mem_append] at hq
      rcases hq with (hq | hq) | hq | hq
      · exact hc₀ q (by rw [hω]; simp [hq])
      · exact hc₀ q (by rw [hω]; simp [hq])
      · exact hcA q hq
      · exact hc₀ q (by rw [hω]; simp [hq])
    have hk' : ((s ++ τ₁) ++ (sideA sides ++ τ₂)).countP stTS < k := by
      have e1 : ω₀.countP stTS = s.countP stTS + τ₁.countP stTS + 1 + u.countP stTS + 1 + τ₂.countP stTS := by
        rw [hω]
        simp only [List.countP_append, List.countP_cons, hxst, hx'st]
        simp
        omega
      simp only [List.countP_append, hsideA0]
      omega
    -- the cost
    have hcost : costL (toLol oR) + sides.length ≤ costL L := by
      rw [costL_toLol]
      have hnd : ((oR.map fun e => e.2.2) ++ sides.map fun q => q.2.2.2.2).Nodup := by
        refine hPT.1.sublist ?_
        rw [List.map_append]
        exact (List.sublist_append_right _ _).append_right _
      have hlt : ∀ i ∈ (oR.map fun e => e.2.2) ++ sides.map fun q => q.2.2.2.2, i < L.length := by
        intro i hi
        rcases List.mem_append.1 hi with hi | hi
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hi
          exact (hPT.2.1 e (List.mem_append_right _ he)).1.1
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hi
          exact (hsides q hq).1.1
      have := sum_le_costL L _ hnd hlt
      rw [List.map_append, List.sum_append, List.map_map, List.map_map] at this
      have e1 : (oR.map fun e => wtL e.2.1) =
          oR.map ((fun i => wtL (L.getD i ([], [])).2) ∘ fun e => e.2.2) :=
        List.map_congr_left fun e he => wtL_of_fcU (hPT.2.1 e (List.mem_append_right _ he)).1
      have e2 : (sides.map ((fun i => wtL (L.getD i ([], [])).2) ∘ fun q => q.2.2.2.2)) =
          sides.map fun _ => 1 := by
        apply List.map_congr_left
        intro q hq
        simp only [Function.comp_apply]
        rw [← wtL_of_fcU (hsides q hq).1]
        refine (hsidesF q hq).1.wtL ?_
        obtain ⟨r, hr, hrot | hrot⟩ := hts q hq
        · rw [countP_rotated hrot, tsRels_count r hr]; decide
        · rw [countP_rotated hrot, countP_rinv stTS_finv, tsRels_count r hr]; decide
      rw [e2] at this
      rw [e1]
      simpa using this
    have := ih _ (by omega) ((s ++ τ₁) ++ (sideA sides ++ τ₂)) (toLol oR) (R + sides.length)
      (N - sides.length) le_rfl (by omega) hL' hmk' hc' hS'
    rwa [show R + sides.length + (N - sides.length) = R + N by omega] at this

end SmallCancel.Band
