import QuiverMutation.DyadicDescent.Sound

/-!
# Termination with an explicit fuel bound, on every input (`DESCENT-PROOF.md` §4)

* `HInv`: `0 ≤ e < h` and symmetric contacts (every input);
* `cross_mono`, `sweepLoop_mono`, `sweepD_mono`: heights never increase; a sweep without bit loss keeps every
  bit length; a sweep with bit loss lowers `bitsum = Σ bitLen h` (Lemma 2.1, `cross_table`);
* `card_prio_lt`, `length_le_of_prio`: a duplicate-free list of pairs with increasing priority has length
  `≤ n(n-1)/2`;
* **`reduceD_terminates : TerminatesStmt`**: the potential `(bitsum - n)(K+1) + (K - |completed|)` with
  `K = n(n-1)/2` drops at every iteration, so `fuelD w` iterations suffice.
-/

namespace QuiverMutation.DyadicDescent

open Matrix

variable {n : ℕ}

/-- The every-input invariant. -/
structure HInv (st : FState n) : Prop where
  e : ∀ i, 0 ≤ st.e i ∧ st.e i < st.h i
  symm : ∀ i j, st.G i j = st.G j i

/-- The total bit length of the heights. -/
def bitsum (st : FState n) : ℕ := ∑ i, bitLen (st.h i)

lemma crossG_symm {G : Fin n → Fin n → ℤ} (hG : ∀ i j, G i j = G j i) {x y : Fin n} (hxy : x ≠ y)
    (p q r s ct : ℤ) : ∀ u v, crossG G x y p q r s ct u v = crossG G x y p q r s ct v u := by
  intro u v
  unfold crossG
  by_cases huv : u = v
  · subst huv; rfl
  have hp' : ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by tauto
  by_cases hp : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
  · simp only [if_neg huv, if_neg (Ne.symm huv), if_pos hp, if_pos (hp'.1 hp)]
  simp only [if_neg huv, if_neg (Ne.symm huv), if_neg hp, if_neg (mt hp'.2 hp)]
  by_cases hux : u = x
  · have hvx : v ≠ x := fun h => huv (hux.trans h.symm)
    have hvy : v ≠ y := fun h => hp (Or.inl ⟨hux, h⟩)
    simp only [if_pos hux, if_neg hvx, if_neg hvy]
  by_cases huy : u = y
  · have hvx : v ≠ x := fun h => hp (Or.inr ⟨huy, h⟩)
    have hvy : v ≠ y := fun h => huv (huy.trans h.symm)
    simp only [if_neg hux, if_pos huy, if_neg hvx, if_neg hvy]
  by_cases hvx : v = x
  · simp only [if_neg hux, if_neg huy, if_pos hvx]
  by_cases hvy : v = y
  · simp only [if_neg hux, if_neg huy, if_neg hvx, if_pos hvy]
  simp only [if_neg hux, if_neg huy, if_neg hvx, if_neg hvy]
  exact hG u v

lemma HInv.init {U : Mat n} {w : Fin n → ℤ} {err : ℕ} {st : FState n} (h : initD U w err = .ok st) :
    HInv st := by
  obtain ⟨-, hh, he, hG, hpos⟩ := initD_ok h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [he, hh]; exact ⟨by positivity, hpos i⟩
  · rw [hG]; simp only; ring

lemma HInv.swap {st : FState n} (hH : HInv st) (σ : Equiv.Perm (Fin n)) :
    HInv { st with order := σ } := ⟨hH.e, hH.symm⟩

/-- **One crossing**: invariant kept, heights do not increase, bit lengths are kept iff the flag is `false`. -/
theorem cross_mono {st : FState n} (hH : HInv st) {i j : Fin n} (hij : i ≠ j) (hc : 0 < st.G i j)
    {b : Bool} {st2 : FState n} (h : crossD st i j = .ok (b, st2)) :
    HInv st2 ∧ st2.order = st.order ∧ (∀ l, st2.h l ≤ st.h l) ∧
      (b = false → ∀ l, bitLen (st2.h l) = bitLen (st.h l)) ∧
      (b = true → bitsum st2 < bitsum st) := by
  obtain ⟨x, y, hs, hcc⟩ := crossD_ok h
  obtain ⟨hxy, hgap1, hgap⟩ := shorterD_ok hs
  obtain ⟨p, q, r, s, ct, hco, hx, hy, hb, ho, hh, he, hG⟩ := crossCore_ok hcc
  have hxy' : x ≠ y := by rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hij, hij.symm]
  have hcxy : 0 < st.G x y := by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hc, by rw [hH.symm]; exact hc]
  have hex := hH.e x
  have hey := hH.e y
  obtain ⟨tx, ty, -⟩ := cross_table hex.1 hey.1 (by omega) hex.2 hcxy hgap hco hx hy
  have hpe : 0 ≤ |p| * st.e x + |q| * st.e y :=
    add_nonneg (mul_nonneg (abs_nonneg _) hex.1) (mul_nonneg (abs_nonneg _) hey.1)
  have hre : 0 ≤ |r| * st.e x + |s| * st.e y :=
    add_nonneg (mul_nonneg (abs_nonneg _) hex.1) (mul_nonneg (abs_nonneg _) hey.1)
  have hx0 : 0 ≤ p * st.h x + q * st.h y := le_of_lt (lt_of_le_of_lt hpe hx)
  have hy0 : 0 ≤ r * st.h x + s * st.h y := le_of_lt (lt_of_le_of_lt hre hy)
  have hval : ∀ l, st2.h l = if l = y then r * st.h x + s * st.h y
      else if l = x then p * st.h x + q * st.h y else st.h l := by
    intro l; rw [hh]
    by_cases hly : l = y
    · subst hly; simp
    · by_cases hlx : l = x
      · subst hlx; simp [hly]
      · simp [hly, hlx]
  have hle : ∀ l, st2.h l ≤ st.h l := by
    intro l; rw [hval]; split_ifs with h1 h2
    · subst h1; omega
    · subst h2; exact tx
    · exact le_refl _
  have hH2 : HInv st2 := by
    refine ⟨fun l => ?_, ?_⟩
    · rw [he, hval]
      by_cases hly : l = y
      · subst hly; simp only [Function.update_self, if_pos rfl]; exact ⟨hre, hy⟩
      by_cases hlx : l = x
      · subst hlx
        simp only [Function.update_of_ne hly, Function.update_self, if_neg hly, if_pos rfl]
        exact ⟨hpe, hx⟩
      · simp only [Function.update_of_ne hly, Function.update_of_ne hlx, if_neg hly, if_neg hlx]
        exact hH.e l
    · rw [hG]; exact crossG_symm hH.symm hxy' p q r s ct
  refine ⟨hH2, ho, hle, fun hb0 l => ?_, fun hb1 => ?_⟩
  · rw [hb0] at hb
    have hn := (decide_eq_false_iff_not).1 hb.symm
    push Not at hn
    rw [hval]
    split_ifs with h1 h2
    · subst h1; exact le_antisymm (bitLen_mono hy0 (by omega)) hn.2
    · subst h2; exact le_antisymm (bitLen_mono hx0 tx) hn.1
    · rfl
  · rw [hb1] at hb
    have hn := (decide_eq_true_iff).1 hb.symm
    have hmono : ∀ l ∈ Finset.univ, bitLen (st2.h l) ≤ bitLen (st.h l) := fun l _ =>
      bitLen_mono (le_of_lt (lt_of_le_of_lt (hH2.e l).1 (hH2.e l).2)) (hle l)
    rcases hn with hn | hn
    · exact Finset.sum_lt_sum hmono ⟨x, Finset.mem_univ _, by
        rw [hval, if_neg hxy', if_pos rfl]; exact hn⟩
    · exact Finset.sum_lt_sum hmono ⟨y, Finset.mem_univ _, by rw [hval, if_pos rfl]; exact hn⟩

lemma bitsum_eq_of {st st' : FState n} (h : ∀ l, bitLen (st'.h l) = bitLen (st.h l)) :
    bitsum st' = bitsum st := Finset.sum_congr rfl fun l _ => h l

lemma bitsum_le_of {st st' : FState n} (hH' : HInv st') (h : ∀ l, st'.h l ≤ st.h l) :
    bitsum st' ≤ bitsum st :=
  Finset.sum_le_sum fun l _ => bitLen_mono (le_of_lt (lt_of_le_of_lt (hH'.e l).1 (hH'.e l).2)) (h l)

/-- **The sweep loop**: monotone heights; no bit loss keeps all bit lengths; bit loss lowers `bitsum`. -/
theorem sweepLoop_mono (t : Fin n) (right : Bool) :
    ∀ (k : ℕ) (st : FState n) (b : Bool) (st' : FState n), HInv st →
      sweepLoop t right k st = .ok (b, st') →
      HInv st' ∧ (∀ l, st'.h l ≤ st.h l) ∧ (b = false → ∀ l, bitLen (st'.h l) = bitLen (st.h l)) ∧
        (b = true → bitsum st' < bitsum st) := by
  intro k
  induction k with
  | zero =>
    intro st b st' hH h
    simp only [sweepLoop, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hH, fun l => le_refl _, fun _ _ => rfl, fun h => absurd h (by simp)⟩
  | succ k ih =>
    intro st b st' hH h
    simp only [sweepLoop] at h
    cases hq : nbSlot (st.order.symm t) right with
    | none =>
      rw [hq] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hH, fun l => le_refl _, fun _ _ => rfl, fun h => absurd h (by simp)⟩
    | some q =>
      rw [hq] at h
      simp only at h
      have hqne : q ≠ st.order.symm t := by
        rcases nbSlot_adj hq with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact fun h => by rw [h] at h1; omega
      have htz : t ≠ st.order q := fun h => hqne (by rw [h, Equiv.symm_apply_apply])
      split_ifs at h with hneg hpos
      · cases hcr : crossD { st with order := (Equiv.swap (st.order.symm t) q).trans st.order } t
            (st.order q) with
        | error ex => rw [hcr] at h; cases h
        | ok res =>
          obtain ⟨b2, st2⟩ := res
          rw [hcr] at h
          cases b2 with
          | true =>
            obtain ⟨hH2, -, hle2, -, ht2⟩ :=
              cross_mono (hH.swap ((Equiv.swap (st.order.symm t) q).trans st.order)) htz hpos hcr
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hH2, hle2, fun h => absurd h (by simp), fun _ => ht2 rfl⟩
          | false =>
            obtain ⟨hH2, -, hle2, hf2, -⟩ :=
              cross_mono (hH.swap ((Equiv.swap (st.order.symm t) q).trans st.order)) htz hpos hcr
            obtain ⟨hH', hle', hf', ht'⟩ := ih st2 b st' hH2 h
            refine ⟨hH', fun l => le_trans (hle' l) (hle2 l), fun hb l => ?_, fun hb => ?_⟩
            · rw [hf' hb l, hf2 rfl l]
            · exact (ht' hb).trans_eq (bitsum_eq_of (hf2 rfl))
      · exact ih { st with order := (Equiv.swap (st.order.symm t) q).trans st.order } b st'
          (hH.swap ((Equiv.swap (st.order.symm t) q).trans st.order)) h

theorem sweepD_mono {st : FState n} (hH : HInv st) {x y : Fin n} {b : Bool} {st' : FState n}
    (h : sweepD st x y = .ok (b, st')) :
    HInv st' ∧ (∀ l, st'.h l ≤ st.h l) ∧ (b = false → ∀ l, bitLen (st'.h l) = bitLen (st.h l)) ∧
      (b = true → bitsum st' < bitsum st) := by
  unfold sweepD at h
  cases hs : shorterD st x y with
  | error ex => rw [hs] at h; cases h
  | ok tg =>
    obtain ⟨t, g⟩ := tg
    rw [hs] at h
    exact sweepLoop_mono t _ _ st b st' hH h

/-! ### Counting pairs of increasing priority -/

theorem card_prio_lt (f : Fin n → ℕ) (hf : Function.Injective f) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter fun p => f p.1 < f p.2).card = n * (n - 1) / 2 := by
  set A := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => f p.1 < f p.2
  set B := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => f p.2 < f p.1
  have hAB : B = A.map (Equiv.prodComm (Fin n) (Fin n)).toEmbedding := by
    ext ⟨a, b⟩; simp [A, B]
  have hcardAB : B.card = A.card := by rw [hAB, Finset.card_map]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
  have hunion : A ∪ B = (Finset.univ : Finset (Fin n)).offDiag := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    constructor
    · rintro (h | h) rfl <;> omega
    · intro hab
      rcases lt_or_gt_of_ne (fun h => hab (hf h)) with h | h
      · exact Or.inl h
      · exact Or.inr h
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    hcardAB] at hcard
  have h1 : n * n - n = n * (n - 1) := by rw [Nat.mul_sub_one]
  have h2 : 2 * (n * (n - 1) / 2) = n * (n - 1) := Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)
  omega

theorem length_le_of_prio (f : Fin n → ℕ) (hf : Function.Injective f) (l : List (Fin n × Fin n))
    (hnd : l.Nodup) (hl : ∀ p ∈ l, f p.1 < f p.2) : l.length ≤ n * (n - 1) / 2 := by
  rw [← List.toFinset_card_of_nodup hnd, ← card_prio_lt f hf]
  apply Finset.card_le_card
  intro p hp
  simp only [List.mem_toFinset] at hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hl p hp

/-! ### The fuel bound -/

lemma nextPairD_some {st : FState n} {x y : Fin n} (h : nextPairD st = some (x, y)) :
    x ∈ partners st y ∧ y ∈ (List.finRange n).filter (fun y => !(partners st y).isEmpty) ∧
      ((List.finRange n).filter fun y => !(partners st y).isEmpty).argmin (prio st) = some y ∧
      (partners st y).argmin (fun x => toLex (slotDist st x y, prio st x)) = some x := by
  unfold nextPairD at h
  cases hy : ((List.finRange n).filter fun y => !(partners st y).isEmpty).argmin (prio st) with
  | none => rw [hy] at h; cases h
  | some y' =>
    rw [hy] at h
    simp only at h
    cases hx : (partners st y').argmin (fun x => toLex (slotDist st x y', prio st x)) with
    | none => rw [hx] at h; cases h
    | some x' =>
      rw [hx] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨List.argmin_mem hx, List.argmin_mem hy, by first | rfl | exact hy, by first | rfl | exact hx⟩

lemma mem_partners {st : FState n} {x y : Fin n} :
    x ∈ partners st y ↔ prio st x < prio st y ∧ 0 < st.G x y := by
  simp [partners]

lemma bitsum_ge {st : FState n} (hH : HInv st) : n ≤ bitsum st := by
  have : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ bitLen (st.h i) := fun i _ =>
    bitLen_pos (lt_of_le_of_lt (hH.e i).1 (hH.e i).2)
  have := Finset.card_nsmul_le_sum _ _ 1 this
  simpa [bitsum] using this

lemma prio_eq_of {st st' : FState n} (h : ∀ l, bitLen (st'.h l) = bitLen (st.h l)) :
    prio st' = prio st := by
  funext l; simp [prio, h l]

theorem reduceLoop_ne_none :
    ∀ (fuel : ℕ) (st : FState n) (comp : List (Fin n × Fin n)), HInv st → comp.Nodup →
      (∀ p ∈ comp, prio st p.1 < prio st p.2) →
      (bitsum st - n) * (n * (n - 1) / 2 + 1) + (n * (n - 1) / 2 - comp.length) + 1 ≤ fuel →
      reduceLoop fuel st comp ≠ none := by
  intro fuel
  induction fuel with
  | zero => intro st comp _ _ _ h; omega
  | succ f ih =>
    intro st comp hH hnd hpr hfuel
    set K := n * (n - 1) / 2
    have hlen : comp.length ≤ K := length_le_of_prio _ (prio_injective st) comp hnd hpr
    simp only [reduceLoop]
    cases hp : nextPairD st with
    | none => simp
    | some xy =>
      obtain ⟨x, y⟩ := xy
      simp only
      have hxy := (mem_partners.1 (nextPairD_some hp).1)
      cases hs : sweepD st x y with
      | error ex => simp
      | ok res =>
        obtain ⟨b, st2⟩ := res
        obtain ⟨hH2, -, hf2, ht2⟩ := sweepD_mono hH hs
        have hge2 := bitsum_ge hH2
        cases b with
        | true =>
          simp only
          apply ih st2 [] hH2 List.nodup_nil (by simp)
          have hlt := ht2 rfl
          have h1 : (bitsum st2 - n) + 1 ≤ bitsum st - n := by omega
          have h2 := Nat.mul_le_mul_right (K + 1) h1
          simp only [List.length_nil, Nat.sub_zero]
          nlinarith
        | false =>
          simp only
          split_ifs with hmem
          · simp
          · have hpe := prio_eq_of (hf2 rfl)
            have hbs := bitsum_eq_of (hf2 rfl)
            have hnd' : ((x, y) :: comp).Nodup := List.nodup_cons.2 ⟨hmem, hnd⟩
            have hpr' : ∀ p ∈ (x, y) :: comp, prio st2 p.1 < prio st2 p.2 := by
              rw [hpe]; intro p hp'
              rcases List.mem_cons.1 hp' with rfl | hp'
              · exact hxy.1
              · exact hpr p hp'
            have hlen' := length_le_of_prio _ (prio_injective st2) _ hnd' hpr'
            apply ih st2 _ hH2 hnd' hpr'
            rw [hbs]
            simp only [List.length_cons] at hlen' ⊢
            omega

/-- **Termination** (`DESCENT-PROOF.md` Theorem 4.2): the fuel `fuelD w` never runs out. -/
theorem reduceD_terminates : TerminatesStmt := by
  intro n U w err st h
  apply reduceLoop_ne_none _ st [] (HInv.init h) List.nodup_nil (by simp)
  obtain ⟨-, hh, -, -, -⟩ := initD_ok h
  have hb : bitsum st = ∑ i, bitLen (w i) := by
    simp only [bitsum, hh, bitLen, Int.natAbs_abs]
  unfold fuelD
  rw [hb]
  simp only [List.length_nil, Nat.sub_zero]
  set S := ∑ i, bitLen (w i)
  set K := n * (n - 1) / 2
  have h1 : (S - n) * (K + 1) ≤ S * (K + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : (1 + S) * (K + 1) = S * (K + 1) + (K + 1) := by ring
  omega

end QuiverMutation.DyadicDescent
