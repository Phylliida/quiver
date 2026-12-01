import QuiverMutation.SmallCancel.Corridor.Tok
import QuiverMutation.SmallCancel.Diagram.VanKampen

/-!
# Van Kampen with face tokens (corridor layer, part 4)

`docs/collatz/BAND-BLUEPRINT.md`, §8. The bouquet of lollipops of `Diagram/VanKampen.lean` is run on the tagged
alphabet `A × Option (ℕ × ℕ)`: letter `p` of the loop of entry `i` is tagged `(i, p)`, conjugator letters are untagged.
A dart count (each tag occurs once on the outer face, tag classes are closed under `rev` and therefore even, and the
inner darts number exactly `Σ |ρ_i|`) shows that every tag occurs on exactly one inner dart. Hence inner faces
correspond to entries (`vanKampen_tok`).
-/

namespace SmallCancel.Diagram

open Equiv

variable {A : Type*}

/-- The tagged alphabet. -/
abbrev TA (A : Type*) := A × Option (ℕ × ℕ)

/-- Inversion keeps the tag. -/
def tinv (inv : A → A) (x : TA A) : TA A := (inv x.1, x.2)

/-- The loop of entry `i`, letter `p` tagged `(i, p)`. -/
def tagLoop (i : ℕ) (ρ : List A) : List (TA A) := (ρ.zip (List.range ρ.length)).map fun q => (q.1, some (i, q.2))

/-- Untagged letters. -/
def untagW (c : List A) : List (TA A) := c.map fun x => (x, none)

/-- The tagged entries, numbered from `k`. -/
def tagLFrom : ℕ → List (List A × List A) → List (List (TA A) × List (TA A))
  | _, [] => []
  | k, q :: L => (untagW q.1, tagLoop k q.2) :: tagLFrom (k + 1) L

theorem map_fst_tagLoop (i : ℕ) (ρ : List A) : (tagLoop i ρ).map Prod.fst = ρ := by
  rw [tagLoop, List.map_map]
  have : (Prod.fst ∘ fun q : A × ℕ => (q.1, (some (i, q.2) : Option (ℕ × ℕ)))) = Prod.fst := rfl
  rw [this]; exact List.map_fst_zip (by simp)

theorem length_tagLoop (i : ℕ) (ρ : List A) : (tagLoop i ρ).length = ρ.length := by
  simp [tagLoop]

theorem map_fst_untagW (c : List A) : (untagW c).map Prod.fst = c := by
  simp [untagW, Function.comp_def]

theorem map_fst_rinv (inv : A → A) (l : List (TA A)) :
    (rinv (tinv inv) l).map Prod.fst = rinv inv (l.map Prod.fst) := by
  simp [rinv, tinv, List.map_reverse]

theorem countP_tagLoop (i : ℕ) (ρ : List A) (τ : ℕ × ℕ) :
    (tagLoop i ρ).countP (fun x => x.2 = some τ) = if τ.1 = i ∧ τ.2 < ρ.length then 1 else 0 := by
  rw [tagLoop, List.countP_map]
  have hsnd : (ρ.zip (List.range ρ.length)).map Prod.snd = List.range ρ.length :=
    List.map_snd_zip (by simp)
  have e : (ρ.zip (List.range ρ.length)).countP
      ((fun x : TA A => decide (x.2 = some τ)) ∘ fun q => (q.1, some (i, q.2))) =
      (List.range ρ.length).countP (fun p => decide ((i, p) = τ)) := by
    conv_rhs => rw [← hsnd]
    rw [List.countP_map]; congr 1; funext q; simp [Function.comp_def]
  rw [e]
  by_cases h1 : τ.1 = i
  · have e2 : (fun p => decide ((i, p) = τ)) = fun p => decide (p = τ.2) := by
      funext p; obtain ⟨t1, t2⟩ := τ; simp at h1; subst h1; simp
    have e3 : (fun p => decide (p = τ.2)) = fun p => p == τ.2 := by
      funext p; exact (beq_eq_decide p τ.2).symm
    rw [e2, e3]
    show List.count τ.2 (List.range ρ.length) = _
    rw [List.nodup_range.count]
    simp [h1, List.mem_range]
  · have e2 : (fun p => decide ((i, p) = τ)) = fun _ => false := by
      funext p; obtain ⟨t1, t2⟩ := τ; simp only at h1; simp [Ne.symm h1]
    rw [e2]; simp [h1]

theorem mem_tagLoop {i : ℕ} {ρ : List A} {x : TA A} (hx : x ∈ tagLoop i ρ) :
    ∃ p, p < ρ.length ∧ x.2 = some (i, p) := by
  simp only [tagLoop, List.mem_map] at hx
  obtain ⟨⟨y, p⟩, hm, rfl⟩ := hx
  exact ⟨p, List.mem_range.1 (List.of_mem_zip hm).2, rfl⟩

theorem mem_tagLoop_of_lt {i p : ℕ} {ρ : List A} (hp : p < ρ.length) :
    ∃ x ∈ tagLoop i ρ, x.2 = some (i, p) := by
  refine ⟨(ρ[p], some (i, p)), ?_, rfl⟩
  simp only [tagLoop, List.mem_map]
  refine ⟨(ρ[p], p), ?_, rfl⟩
  rw [List.mem_iff_getElem]
  exact ⟨p, by simp [hp], by simp⟩

theorem mem_rinv_tinv {inv : A → A} {l : List (TA A)} {x : TA A} (hx : x ∈ rinv (tinv inv) l) :
    ∃ y ∈ l, x.2 = y.2 := by
  simp only [rinv, List.mem_reverse, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, rfl⟩

variable (inv : A → A)

theorem lolWord_cons (q : List (TA A) × List (TA A)) (L : List (List (TA A) × List (TA A))) :
    lolWord (tinv inv) (q :: L) = q.1 ++ q.2 ++ rinv (tinv inv) q.1 ++ lolWord (tinv inv) L := by
  simp [lolWord]

theorem lolWord_tag_fst : ∀ (k : ℕ) (L : List (List A × List A)),
    (lolWord (tinv inv) (tagLFrom k L)).map Prod.fst = lolWord inv L
  | _, [] => rfl
  | k, q :: L => by
    rw [tagLFrom, lolWord_cons]
    simp only [List.map_append, map_fst_untagW, map_fst_tagLoop, map_fst_rinv, lolWord_tag_fst (k + 1) L]
    simp [lolWord]

theorem tag_ge : ∀ (k : ℕ) (L : List (List A × List A)), ∀ x ∈ lolWord (tinv inv) (tagLFrom k L),
    ∀ τ, x.2 = some τ → k ≤ τ.1
  | _, [] => by simp [tagLFrom, lolWord]
  | k, q :: L => by
    intro x hx τ hτ
    rw [tagLFrom, lolWord_cons] at hx
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    · simp [untagW] at hx; obtain ⟨y, -, rfl⟩ := hx; simp at hτ
    · obtain ⟨p, -, hp⟩ := mem_tagLoop hx; rw [hp] at hτ; cases hτ; exact le_rfl
    · obtain ⟨y, hy, hxy⟩ := mem_rinv_tinv hx
      simp [untagW] at hy; obtain ⟨z, -, rfl⟩ := hy; rw [hxy] at hτ; simp at hτ
    · have := tag_ge (k + 1) L x hx τ hτ; omega

theorem countP_none_untag (c : List A) : (untagW c).countP (fun x => x.2 = none) = c.length := by
  simp [untagW, List.countP_map, Function.comp_def]

theorem countP_some_untag (c : List A) (τ : ℕ × ℕ) : (untagW c).countP (fun x => x.2 = some τ) = 0 := by
  simp [untagW, List.countP_map, Function.comp_def]

theorem countP_rinv_tinv (l : List (TA A)) (P : Option (ℕ × ℕ) → Prop) [DecidablePred P] :
    (rinv (tinv inv) l).countP (fun x => P x.2) = l.countP (fun x => P x.2) := by
  simp only [rinv, tinv, List.countP_map, List.countP_reverse, Function.comp_def]
  exact List.countP_congr fun x _ => by simp

theorem countP_tag_le : ∀ (k : ℕ) (L : List (List A × List A)) (τ : ℕ × ℕ),
    (lolWord (tinv inv) (tagLFrom k L)).countP (fun x => x.2 = some τ) ≤ 1
  | _, [], _ => by simp [tagLFrom, lolWord]
  | k, q :: L, τ => by
    rw [tagLFrom, lolWord_cons]
    simp only [List.countP_append]
    rw [countP_some_untag, countP_rinv_tinv inv _ (fun t => t = some τ), countP_some_untag,
      countP_tagLoop]
    by_cases h : τ.1 = k
    · have h0 : (lolWord (tinv inv) (tagLFrom (k + 1) L)).countP (fun x => x.2 = some τ) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx hτ
        have := tag_ge inv (k + 1) L x hx τ (by simpa using hτ)
        omega
      rw [h0]; split_ifs <;> simp
    · have := countP_tag_le (k + 1) L τ
      rw [if_neg (fun h' => h h'.1)]; omega

theorem countP_none_lolWord : ∀ (k : ℕ) (L : List (List A × List A)),
    (lolWord (tinv inv) (tagLFrom k L)).countP (fun x => x.2 = none) = 2 * (L.map fun q => q.1.length).sum
  | _, [] => by simp [tagLFrom, lolWord]
  | k, q :: L => by
    rw [tagLFrom, lolWord_cons]
    simp only [List.countP_append]
    rw [countP_none_untag, countP_rinv_tinv inv _ (fun t => t = none), countP_none_untag,
      countP_none_lolWord (k + 1) L]
    have : (tagLoop k q.2).countP (fun x => x.2 = none) = 0 := by
      rw [List.countP_eq_zero]; intro x hx; obtain ⟨p, -, hp⟩ := mem_tagLoop hx; simp [hp]
    rw [this]; simp; ring

theorem length_lolWord_tag : ∀ (k : ℕ) (L : List (List A × List A)),
    (lolWord (tinv inv) (tagLFrom k L)).length =
      2 * (L.map fun q => q.1.length).sum + (L.map fun q => q.2.length).sum
  | _, [] => by simp [tagLFrom, lolWord]
  | k, q :: L => by
    rw [tagLFrom, lolWord_cons]
    simp only [List.length_append, untagW, List.length_map, length_tagLoop, rinv, List.length_reverse,
      length_lolWord_tag (k + 1) L]
    simp; ring

theorem lolSize_tag : ∀ (k : ℕ) (L : List (List A × List A)), lolSize (tagLFrom k L) = lolSize L
  | _, [] => rfl
  | k, q :: L => by
    simp only [tagLFrom, lolSize, List.map_cons, List.sum_cons] at *
    have := lolSize_tag (k + 1) L
    simp only [lolSize] at this
    rw [this, untagW, List.length_map, length_tagLoop]

theorem mem_tagLFrom : ∀ (k : ℕ) (L : List (List A × List A)) (i : ℕ) (hi : i < L.length),
    (untagW L[i].1, tagLoop (k + i) L[i].2) ∈ tagLFrom k L
  | _, [], _, hi => absurd hi (by simp)
  | k, q :: L, 0, _ => by simp [tagLFrom]
  | k, q :: L, i + 1, hi => by
    rw [tagLFrom]
    refine List.mem_cons_of_mem _ ?_
    have := mem_tagLFrom (k + 1) L i (by simpa using hi)
    rw [show k + (i + 1) = k + 1 + i by ring]
    simpa using this

theorem subset_lolWord {k : ℕ} {L : List (List A × List A)} {q : List (TA A) × List (TA A)}
    (hq : q ∈ tagLFrom k L) : ∀ x ∈ q.2, x ∈ lolWord (tinv inv) (tagLFrom k L) := by
  intro x hx
  simp only [lolWord, List.mem_flatten, List.mem_map]
  exact ⟨_, ⟨q, hq, rfl⟩, by simp [hx]⟩

/-! ### Counting darts by tag -/

section Count

variable {E : Type*} [Fintype E] [DecidableEq E]

open Classical in
theorem card_even_of_rev_closed (T : Finset (E × Bool)) (h : ∀ d, d ∈ T ↔ rev d ∈ T) : Even T.card := by
  have e : T = (T.image Prod.fst) ×ˢ Finset.univ := by
    ext ⟨e, b⟩
    simp only [Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true]
    constructor
    · intro hd; exact ⟨(e, b), hd, rfl⟩
    · rintro ⟨⟨e', b'⟩, hd, rfl⟩
      by_cases hb : b' = b
      · subst hb; exact hd
      · have := (h (e', b')).1 hd
        rw [rev_apply] at this
        have hb' : (!b') = b := by cases b <;> cases b' <;> simp_all
        rwa [hb'] at this
  rw [e, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  exact even_two_mul _

/-- The good tagged faces. -/
def GoodT (inv : A → A) (L : List (List A × List A)) (l : List (TA A)) : Prop :=
  ∃ i, ∃ h : i < L.length, l.IsRotated (rinv (tinv inv) (tagLoop i L[i].2)) ∨ l.IsRotated (tagLoop i L[i].2)

theorem goodT_tag {L : List (List A × List A)} {l : List (TA A)} (hl : GoodT inv L l) {x : TA A}
    (hx : x ∈ l) : ∃ i, ∃ h : i < L.length, ∃ p, p < L[i].2.length ∧ x.2 = some (i, p) := by
  obtain ⟨i, hi, hr | hr⟩ := hl
  · obtain ⟨y, hy, hxy⟩ := mem_rinv_tinv (hr.mem_iff.1 hx)
    obtain ⟨p, hp, hp'⟩ := mem_tagLoop hy
    exact ⟨i, hi, p, hp, hxy.trans hp'⟩
  · obtain ⟨p, hp, hp'⟩ := mem_tagLoop (hr.mem_iff.1 hx)
    exact ⟨i, hi, p, hp, hp'⟩

open Classical in
/-- **Inner darts carry distinct tags.** -/
theorem tag_count {L : List (List A × List A)} {D : Diag E (TA A)} {Ω : List (E × Bool)}
    (hI : Inv (tinv inv) (GoodT inv L) D D.o) (hc : Cyc D.φ D.o Ω) {ℓ : List (TA A)}
    (hmap : (D.o :: Ω).map D.lab = ℓ) (h1 : ∀ τ, ℓ.countP (fun x => x.2 = some τ) ≤ 1)
    (h3 : ∀ i (hi : i < L.length) p, p < L[i].2.length → 1 ≤ ℓ.countP (fun x => x.2 = some (i, p)))
    (hcard : Fintype.card (E × Bool) ≤ ℓ.length + ℓ.countP (fun x => x.2 ≠ none)) :
    ∀ z w, Inner D D.o z → Inner D D.o w → (D.lab z).2 = (D.lab w).2 → z = w := by
  have hnd := hc.nodup
  set Out : Finset (E × Bool) := (D.o :: Ω).toFinset with hOut
  have hmemOut : ∀ d, d ∈ Out ↔ D.φ.SameCycle D.o d := fun d => by
    rw [hOut, List.mem_toFinset]; exact (hc.sameCycle_iff).symm
  set tg : E × Bool → Option (ℕ × ℕ) := fun d => (D.lab d).2 with htg
  have htg_rev : ∀ d, tg (rev d) = tg d := fun d => by simp [tg, hI.2.1 d, tinv]
  have hcountOut : ∀ P : Option (ℕ × ℕ) → Prop, ∀ [DecidablePred P],
      (Out.filter (fun d => P (tg d))).card = ℓ.countP (fun x => P x.2) := by
    intro P _
    have e : Out.filter (fun d => P (tg d)) = ((D.o :: Ω).filter (fun d => decide (P (tg d)))).toFinset := by
      ext d; simp [hOut]
    rw [e, List.toFinset_card_of_nodup (hnd.filter _), ← hmap, List.countP_map, List.countP_eq_length_filter]
    rfl
  have hOutc : Out.card = ℓ.length := by
    rw [hOut, List.toFinset_card_of_nodup hnd, ← hmap, List.length_map]
  set Inn : Finset (E × Bool) := Finset.univ.filter fun z => ¬ ghost D.φ z ∧ ¬ D.φ.SameCycle D.o z with hInn
  have hmemInn : ∀ z, Inner D D.o z ↔ z ∈ Inn := fun z => by
    simp [Inner, Inn]
  -- tags of outer darts
  set OT : Finset (Option (ℕ × ℕ)) := (Out.filter fun d => tg d ≠ none).image tg with hOT
  have hOTc : OT.card = ℓ.countP (fun x => x.2 ≠ none) := by
    rw [hOT, Finset.card_image_of_injOn, hcountOut (fun t => t ≠ none)]
    intro d hd e he hde
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hd he
    by_contra hne
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.1 hd.2
    have h2 : 2 ≤ (Out.filter fun x => tg x = some τ).card := by
      rw [← Finset.card_pair hne]
      refine Finset.card_le_card fun x hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · simp [hd.1, hτ]
      · simp [he.1, ← hde, hτ]
    have := h1 τ
    rw [← hcountOut (fun t => t = some τ)] at this
    omega
  have hOT1 : ∀ τ ∈ OT, ℓ.countP (fun x => x.2 = τ) = 1 := by
    intro τ hτ
    simp only [hOT, Finset.mem_image, Finset.mem_filter] at hτ
    obtain ⟨d, ⟨hdO, hdn⟩, rfl⟩ := hτ
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hdn
    rw [ht]
    refine le_antisymm (h1 t) ?_
    rw [← hcountOut (fun x => x = some t)]
    exact Finset.card_pos.2 ⟨d, by simp [hdO, ht]⟩
  -- every inner tag is an outer tag
  have hinOT : ∀ z ∈ Inn, tg z ∈ OT := by
    intro z hz
    rw [← hmemInn] at hz
    obtain ⟨C, hC⟩ := exists_cyc D.φ z
    have hg := hI.2.2 z C hC hz.1 hz.2.1 hz.2.1
    obtain ⟨i, hi, p, hp, hzp⟩ := goodT_tag inv hg (List.mem_map_of_mem List.mem_cons_self)
    have := h3 i hi p hp
    rw [← hcountOut (fun x => x = some (i, p))] at this
    obtain ⟨d, hd⟩ := Finset.card_pos.1 this
    simp only [Finset.mem_filter] at hd
    simp only [hOT, Finset.mem_image, Finset.mem_filter]
    exact ⟨d, ⟨hd.1, by rw [hd.2]; simp⟩, by rw [hd.2]; exact hzp.symm⟩
  -- each fibre over an outer tag is odd
  have hodd : ∀ τ ∈ OT, Odd (Inn.filter fun z => tg z = τ).card := by
    intro τ hτ
    set S : Finset (E × Bool) := Finset.univ.filter fun z => tg z = τ
    have hSe : Even S.card := card_even_of_rev_closed S fun d => by simp [S, htg_rev]
    set G : Finset (E × Bool) := Finset.univ.filter fun z => ghost D.φ z ∧ ¬ D.φ.SameCycle D.o z
    have hGe : Even (S.filter fun z => z ∈ G).card := by
      refine card_even_of_rev_closed _ fun d => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, G, htg_rev]
      constructor
      · rintro ⟨h0, hg, ho⟩
        refine ⟨h0, hg.rev_ghost, fun h' => ho (h'.trans ?_)⟩
        exact (hg.sameCycle_iff).2 (Or.inr rfl) |>.symm
      · rintro ⟨h0, hg, ho⟩
        have hg' := hg.rev_ghost; rw [rev_rev] at hg'
        refine ⟨h0, hg', fun h' => ho (h'.trans ?_)⟩
        exact (hg'.sameCycle_iff).2 (Or.inr rfl)
    have hSO : (S.filter fun z => z ∈ Out).card = 1 := by
      rw [← hOT1 τ hτ, ← hcountOut (fun x => x = τ)]
      congr 1; ext z; simp [S, and_comm]
    have hsplit1 := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (fun z => z ∈ Out)
    have hsplit2 := Finset.filter_card_add_filter_neg_card_eq_card
      (s := S.filter fun z => z ∉ Out) (fun z => z ∈ G)
    have hG' : ((S.filter fun z => z ∉ Out).filter fun z => z ∈ G) = S.filter fun z => z ∈ G := by
      ext z; simp only [Finset.mem_filter, G, Finset.mem_univ, true_and, hmemOut]; tauto
    have hI' : ((S.filter fun z => z ∉ Out).filter fun z => z ∉ G) = Inn.filter fun z => tg z = τ := by
      ext z; simp only [Finset.mem_filter, G, Finset.mem_univ, true_and, hmemOut, S, Inn]; tauto
    rw [hG', hI'] at hsplit2
    rw [hSO] at hsplit1
    obtain ⟨a, ha⟩ := hSe
    obtain ⟨b, hb⟩ := hGe
    refine ⟨a - b - 1, by omega⟩
  -- the fibres
  have hfib := Finset.card_eq_sum_card_fiberwise hinOT
  have hInnle : Inn.card + Out.card ≤ Fintype.card (E × Bool) := by
    rw [← Finset.card_union_of_disjoint]
    · exact Finset.card_le_univ _
    · rw [Finset.disjoint_left]
      intro z hz hzO
      simp only [Inn, Finset.mem_filter] at hz
      exact hz.2.2 ((hmemOut z).1 hzO)
  have hone : ∀ τ ∈ OT, (Inn.filter fun z => tg z = τ).card = 1 := by
    have hle : ∀ τ ∈ OT, (fun _ => 1) τ ≤ (Inn.filter fun z => tg z = τ).card := fun τ hτ =>
      (hodd τ hτ).pos
    have hsum : ∑ τ ∈ OT, (Inn.filter fun z => tg z = τ).card ≤ ∑ τ ∈ OT, (fun _ => 1) τ := by
      rw [← hfib]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; omega
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) hsum)
    exact fun τ hτ => (heq τ hτ).symm
  intro z w hz hw hzw
  rw [hmemInn] at hz hw
  have h1' := hone (tg z) (hinOT z hz)
  exact Finset.card_le_one.1 h1'.le z (by simp [hz]) w (by simp [hw, tg]; exact hzw.symm)


end Count

/-! ### The tokens of the bouquet -/

/-- The face condition for entry `i`: a rotation of the loop or of its inverse. -/
def FcU (L : List (List A × List A)) (i : ℕ) (l : List A) : Prop :=
  ∃ h : i < L.length, l.IsRotated (rinv inv L[i].2) ∨ l.IsRotated L[i].2

theorem mem_tagLFrom_iff : ∀ {k : ℕ} {L : List (List A × List A)} {q : List (TA A) × List (TA A)},
    q ∈ tagLFrom k L → ∃ i, ∃ hi : i < L.length, q = (untagW L[i].1, tagLoop (k + i) L[i].2)
  | _, [], _, hq => by simp [tagLFrom] at hq
  | k, p :: L, q, hq => by
    rw [tagLFrom, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := mem_tagLFrom_iff hq
      exact ⟨i + 1, by simpa using hi, by simp [show k + 1 + i = k + (i + 1) by ring]⟩

theorem goodT_rot {L : List (List A × List A)} {l l' : List (TA A)} (hr : l.IsRotated l')
    (hl : GoodT inv L l) : GoodT inv L l' := by
  obtain ⟨i, hi, h | h⟩ := hl
  · exact ⟨i, hi, Or.inl (hr.symm.trans h)⟩
  · exact ⟨i, hi, Or.inr (hr.symm.trans h)⟩

/-- Every good tagged face has a letter tagged `(i, 0)`, where `i` is its index. -/
theorem goodT_has_zero {L : List (List A × List A)} (hL : ∀ q ∈ L, q.2 ≠ []) {l : List (TA A)} {i : ℕ}
    {hi : i < L.length} (h : l.IsRotated (rinv (tinv inv) (tagLoop i L[i].2)) ∨ l.IsRotated (tagLoop i L[i].2)) :
    ∃ x ∈ l, x.2 = some (i, 0) := by
  have hpos : 0 < L[i].2.length := List.length_pos_of_ne_nil (hL _ (List.getElem_mem hi))
  obtain ⟨x, hx, hx0⟩ := mem_tagLoop_of_lt (i := i) hpos
  rcases h with h | h
  · refine ⟨tinv inv x, h.mem_iff.2 ?_, hx0⟩
    simp only [rinv, List.mem_reverse, List.mem_map]; exact ⟨x, hx, rfl⟩
  · exact ⟨x, h.mem_iff.2 hx, hx0⟩

theorem goodT_tag' {l : List (TA A)} {i : ℕ} {ρ : List A}
    (h : l.IsRotated (rinv (tinv inv) (tagLoop i ρ)) ∨ l.IsRotated (tagLoop i ρ)) :
    ∀ x ∈ l, ∃ p, x.2 = some (i, p) := by
  intro x hx
  rcases h with h | h
  · obtain ⟨y, hy, hxy⟩ := mem_rinv_tinv (h.mem_iff.1 hx)
    obtain ⟨p, -, hp⟩ := mem_tagLoop hy
    exact ⟨p, hxy.trans hp⟩
  · obtain ⟨p, -, hp⟩ := mem_tagLoop (h.mem_iff.1 hx)
    exact ⟨p, hp⟩

/-- **Van Kampen with tokens.** -/
theorem bouquet_tok (hinv : ∀ a, inv (inv a) = a) (L : List (List A × List A)) (hL : ∀ q ∈ L, q.2 ≠ [])
    (y₀ : A) :
    ∃ (D : Diag (Fin (lolSize L + 1)) A) (Ω : List (Fin (lolSize L + 1) × Bool))
      (tok : Fin (lolSize L + 1) × Bool → ℕ),
      Inv inv (fun l => ∃ i, FcU inv L i l) D D.o ∧ Cyc D.φ D.o Ω ∧
      (D.o :: Ω).map D.lab = lolWord inv L ++ [y₀, inv y₀] ∧ TokInv D D.o tok (FcU inv L) := by
  set K := lolSize L
  have hinv' : ∀ a : TA A, tinv inv (tinv inv a) = a := fun a => by simp [tinv, hinv]
  set L' := tagLFrom 0 L
  have hGood : ∀ l l', l.IsRotated l' → GoodT inv L l → GoodT inv L l' := fun l l' hr hl =>
    goodT_rot inv hr hl
  have hL' : ∀ q ∈ L', q.2 ≠ [] ∧ GoodT inv L (rinv (tinv inv) q.2) := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := mem_tagLFrom_iff hq
    refine ⟨?_, i, hi, Or.inl (by simp only [Nat.zero_add]; exact List.IsRotated.refl _)⟩
    intro h
    have := congrArg List.length h
    rw [length_tagLoop] at this
    exact hL _ (List.getElem_mem hi) (List.length_eq_zero_iff.1 this)
  set D₀ := initDiag (tinv inv) K (y₀, none)
  have hc₀ : Cyc D₀.φ D₀.o [rev D₀.o] := (ghost_rev _).cyc
  obtain ⟨Dt, fr, b, Ω, -, hI, -, -, hc, hob, hmap⟩ :=
    bouquet hinv' hGood L' hL' D₀ _ D₀.o [rev D₀.o] (initDiag_inv hinv' K _) (initDiag_fresh K _) hc₀
      (Perm.SameCycle.refl _ _) (by simp [K, L', lolSize_tag])
  set D : Diag (Fin (K + 1)) (TA A) := ⟨Dt.φ, Dt.lab, b⟩
  have hID : Inv (tinv inv) (GoodT inv L) D D.o := inv_change_o hI hob
  have hcD : Cyc D.φ D.o Ω := hc
  set ℓ := lolWord (tinv inv) L' ++ [((y₀, none) : TA A), (inv y₀, none)]
  have hmapD : (D.o :: Ω).map D.lab = ℓ := by
    show (b :: Ω).map Dt.lab = _
    rw [hmap]
    simp [D₀, initDiag, rev_apply, tinv, ℓ]
  -- the counting hypotheses
  have h1 : ∀ τ, ℓ.countP (fun x => x.2 = some τ) ≤ 1 := by
    intro τ
    have := countP_tag_le inv 0 L τ
    simp only [ℓ, List.countP_append]
    simp; omega
  have h3 : ∀ i (hi : i < L.length) p, p < L[i].2.length → 1 ≤ ℓ.countP (fun x => x.2 = some (i, p)) := by
    intro i hi p hp
    obtain ⟨x, hx, hx2⟩ := mem_tagLoop_of_lt (i := i) hp
    have hmem := subset_lolWord inv (mem_tagLFrom 0 L i hi) x (by simpa using hx)
    exact List.countP_pos_iff.2 ⟨x, List.mem_append_left _ hmem, by simp [hx2]⟩
  have hcard : Fintype.card (Fin (K + 1) × Bool) ≤ ℓ.length + ℓ.countP (fun x => x.2 ≠ none) := by
    have hlen : (lolWord (tinv inv) L').length =
        2 * (L.map fun q => q.1.length).sum + (L.map fun q => q.2.length).sum := length_lolWord_tag inv 0 L
    have hnone : (lolWord (tinv inv) L').countP (fun x => x.2 = none) =
        2 * (L.map fun q => q.1.length).sum := countP_none_lolWord inv 0 L
    have hsplit := List.length_eq_countP_add_countP (l := lolWord (tinv inv) L') (fun x : TA A => x.2 = none)
    beta_reduce at hsplit
    have hK : K = (L.map fun q => q.1.length).sum + (L.map fun q => q.2.length).sum := by
      simp only [K, lolSize]; rw [← List.sum_map_add]
    have hne : (lolWord (tinv inv) L').countP (fun x => x.2 ≠ none) =
        (lolWord (tinv inv) L').countP (fun a : TA A => decide ¬decide (a.2 = none) = true) :=
      List.countP_congr fun x _ => by simp
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ℓ, List.length_append,
      List.countP_append, List.length_cons, List.length_nil]
    have h0 : [((y₀, none) : TA A), (inv y₀, none)].countP (fun x => x.2 ≠ none) = 0 := by simp
    rw [h0, hne]
    omega
  have hdist := tag_count inv hID hcD hmapD h1 h3 hcard
  -- untag
  set Du : Diag (Fin (K + 1)) A := ⟨D.φ, fun d => (D.lab d).1, D.o⟩
  set tok : Fin (K + 1) × Bool → ℕ := fun d => ((D.lab d).2.map Prod.fst).getD 0
  have hmapfst : ∀ l : List (Fin (K + 1) × Bool), l.map Du.lab = (l.map D.lab).map Prod.fst := fun l => by
    simp [Du, List.map_map, Function.comp_def]
  have htok : ∀ d i p, (D.lab d).2 = some (i, p) → tok d = i := fun d i p h => by simp [tok, h]
  have hInner : ∀ z, Inner Du Du.o z ↔ Inner D D.o z := fun z => Iff.rfl
  refine ⟨Du, Ω, tok, ⟨hID.1, fun d => by simp [Du, hID.2.1 d, tinv], ?_⟩, hcD, ?_, ?_⟩
  · intro z C hz hzg hzo hm
    obtain ⟨i, hi, h⟩ := hID.2.2 z C hz hzg hzo hm
    refine ⟨i, hi, ?_⟩
    rw [hmapfst]
    rcases h with h | h
    · left; have := h.map Prod.fst; rwa [map_fst_rinv, map_fst_tagLoop] at this
    · right; have := h.map Prod.fst; rwa [map_fst_tagLoop] at this
  · rw [hmapfst, hmapD]; simp [ℓ, lolWord_tag_fst, L']
  · have hface : ∀ z C, Cyc D.φ z C → Inner D D.o z → ∃ i, ∃ hi : i < L.length,
        (((z :: C).map D.lab).IsRotated (rinv (tinv inv) (tagLoop i L[i].2)) ∨
          ((z :: C).map D.lab).IsRotated (tagLoop i L[i].2)) ∧ ∀ w ∈ z :: C, tok w = i := by
      intro z C hz hin
      obtain ⟨i, hi, h⟩ := hID.2.2 z C hz hin.1 hin.2.1 hin.2.1
      refine ⟨i, hi, h, fun w hw => ?_⟩
      obtain ⟨p, hp⟩ := goodT_tag' inv h _ (List.mem_map_of_mem hw)
      exact htok w i p hp
    refine ⟨fun z w hz hzw => ?_, fun z C hz hin => ?_, fun z z' hz hz' hzz => ?_⟩
    · obtain ⟨C, hC⟩ := exists_cyc D.φ z
      obtain ⟨i, -, -, ht⟩ := hface z C hC hz
      rw [ht w ((hC.sameCycle_iff).1 hzw), ht z List.mem_cons_self]
    · obtain ⟨i, hi, h, ht⟩ := hface z C hz hin
      rw [ht z List.mem_cons_self]
      refine ⟨hi, ?_⟩
      show ((z :: C).map Du.lab).IsRotated _ ∨ _
      rw [hmapfst]
      rcases h with h | h
      · left; have := h.map Prod.fst; rwa [map_fst_rinv, map_fst_tagLoop] at this
      · right; have := h.map Prod.fst; rwa [map_fst_tagLoop] at this
    · obtain ⟨C, hC⟩ := exists_cyc D.φ z
      obtain ⟨C', hC'⟩ := exists_cyc D.φ z'
      obtain ⟨i, hi, h, ht⟩ := hface z C hC hz
      obtain ⟨i', hi', h', ht'⟩ := hface z' C' hC' hz'
      have hii : i = i' := by rw [← ht z List.mem_cons_self, ← ht' z' List.mem_cons_self]; exact hzz
      subst hii
      obtain ⟨x, hx, hx0⟩ := goodT_has_zero inv hL h
      obtain ⟨x', hx', hx0'⟩ := goodT_has_zero inv hL h'
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hx'
      have hzu : D.φ.SameCycle z u := (hC.sameCycle_iff).2 hu
      have hzu' : D.φ.SameCycle z' u' := (hC'.sameCycle_iff).2 hu'
      have huu := hdist u u' (hz.of_sameCycle hzu) (hz'.of_sameCycle hzu') (hx0.trans hx0'.symm)
      subst huu
      exact hzu.trans hzu'.symm


end SmallCancel.Diagram
