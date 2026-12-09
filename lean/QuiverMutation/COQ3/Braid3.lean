import QuiverMutation.COQ2.Braid2
import QuiverMutation.COQ2.Complete
import QuiverMutation.COQ.Extras
import QuiverMutation.GenSection

/-!
# Signed braid orbits of 3-vertex COQs ([FN, Thm 19.8])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

**`fn_thm_19_8`** ([FN, Thm 19.8]): two proper 3-vertex COQs are proper mutation equivalent iff they
lie in the same signed braid group orbit. The direction (i) ⇒ (ii) is [FN, Thm 19.1]
(`COQ.fn_thm_19_1`). For (ii) ⇒ (i), [FN, Cor 19.3] (`COQ2.fn_cor_19_3`) turns the orbit into a
sequence of proper mutations, wiggles and reversals, and we follow the proof of [FN] through
reversal orbits `ρ(Q, τ)` ([FN, Def 19.9], here `RevRel`): every reversal orbit of a 3-vertex COQ
contains a proper COQ, any two proper COQs of one reversal orbit are proper mutation equivalent
(through sink/source mutations; [FN, Lemma 19.11]), and a proper mutation or wiggle relates proper
COQs of the two reversal orbits involved ([FN, Lemma 19.13]).
-/

namespace QuiverMutation.COQ3

open QuiverMutation QuiverMutation.COQ QuiverMutation.COQ2

variable {n : ℕ}

/-! ### General facts -/

/-- Wiggle equivalence only depends on which entries vanish. -/
lemma wEquiv_congr_zero {B B' : Mat n} (hz : ∀ i j, B i j = 0 ↔ B' i j = 0)
    {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') : WEquiv B' o o' := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    rcases hs with hr | ⟨a, b, hab, h0, he⟩
    · exact Or.inl hr
    · exact Or.inr ⟨a, b, hab, (hz _ _).1 h0, he⟩

lemma revAt_zero_iff (v : Fin n) (B : Mat n) (i j : Fin n) : revAt v B i j = 0 ↔ B i j = 0 := by
  unfold revAt; split_ifs <;> simp

/-- Properness of a COQ is invariant under wiggles. -/
lemma isProperCOQ_of_wEquiv {B : Mat n} (hB : IsSkew B) {o o' : Equiv.Perm (Fin n)}
    (hp : IsProperCOQ B o) (h : WEquiv B o o') : IsProperCOQ B o' := fun j => by
  obtain ⟨o'', h'', hj⟩ := hp j
  exact ⟨o'', (h.symm hB).trans h'', hj⟩

/-- A sink or source `k` that is linearly proper: moving it to the end is a wiggle equivalence. -/
lemma wEquiv_moveLast_sinkSource {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {k : Fin n}
    (hk : IsLinProperAt B o k) (hss : IsSinkOrSource B k) : WEquiv B o (moveLast o k) := by
  rw [wEquiv_iff_pot hB]
  -- relative positions in `moveLast o k`
  have hne : ∀ v w, v ≠ k → w ≠ k →
      (opos (moveLast o k) v < opos (moveLast o k) w ↔ opos o v < opos o w) :=
    fun v w hv hw => moveLast_lt_iff_of_ne o hv hw
  have hlast : ∀ v, v ≠ k → opos (moveLast o k) v < opos (moveLast o k) k :=
    fun v hv => moveLast_lt_k o hv
  rcases hss with hsrc | hsnk
  · -- source: every neighbour lies after `k` in `o`, before `k` in `moveLast o k`
    refine ⟨fun v => if v = k then 1 else 0, fun v w hvw => ?_⟩
    have key : ∀ w, B k w ≠ 0 → eta B (moveLast o k) k w - eta B o k w = 1 := by
      intro w hw
      have hpos : 0 < B k w := lt_of_le_of_ne (hsrc w) (Ne.symm hw)
      have hwk : w ≠ k := by intro h; rw [h] at hw; exact hw (by have := hB k k; omega)
      have h1 := hk.2 w hpos
      have h2 := hlast w hwk
      unfold eta; simp only [hpos, true_and, show ¬ B k w < 0 by omega, false_and, if_false]
      rw [if_pos h2, if_neg (by omega)]; norm_num
    by_cases hv : v = k
    · rw [hv] at hvw ⊢
      have hwk : w ≠ k := by intro h; rw [h] at hvw; exact hvw (by have := hB k k; omega)
      rw [key w hvw]; simp [hwk]
    · by_cases hw : w = k
      · rw [hw] at hvw ⊢
        have := key v (by rw [hB v k]; exact neg_ne_zero.2 hvw)
        rw [eta_anti hB (moveLast o k) k v, eta_anti hB o k v]; simp [hv]; linarith
      · unfold eta
        simp only [hne v w hv hw, hne w v hw hv]; simp [hv, hw]
  · -- sink: every neighbour lies before `k` in both orders
    refine ⟨fun _ => 0, fun v w hvw => ?_⟩
    have key : ∀ w, B k w ≠ 0 → eta B (moveLast o k) k w - eta B o k w = 0 := by
      intro w hw
      have hneg : B k w < 0 := lt_of_le_of_ne (hsnk w) hw
      have hwk : w ≠ k := by intro h; rw [h] at hw; exact hw (by have := hB k k; omega)
      have h1 := hk.1 w (by rw [hB k w]; omega)
      have h2 := hlast w hwk
      unfold eta; simp only [hneg, show ¬ 0 < B k w by omega, false_and, if_false, true_and]
      rw [if_neg (by omega), if_neg (by omega)]; norm_num
    by_cases hv : v = k
    · rw [hv] at hvw ⊢; rw [key w hvw]; simp
    · by_cases hw : w = k
      · rw [hw] at hvw ⊢
        have := key v (by rw [hB v k]; exact neg_ne_zero.2 hvw)
        rw [eta_anti hB (moveLast o k) k v, eta_anti hB o k v]; simp; linarith
      · unfold eta
        simp only [hne v w hv hw, hne w v hw hv]; simp

/-- Mutation at a sink or source is a proper mutation (up to wiggles): `(B, o)` and `(B', o)`, `B'` the
quiver with the arrows at `k` reversed, are proper mutation equivalent. -/
lemma pmClass_revAt {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {k : Fin n}
    (hss : IsSinkOrSource B k) : PMClass (B, o) (revAt k B, o) := by
  have hpa : IsProperAt B o k := by
    intro i j hi hj
    rcases hss with h | h
    · have := h i; rw [hB i k] at this; omega
    · have := h j; omega
  obtain ⟨o1, h1, hl⟩ := exists_linProper_of_properInClass hB ⟨o, WEquiv.refl B o, hpa⟩
  have hmut : mutate k B = revAt k B := by
    rw [mutate_sinkSource hB hss]
    ext a b; unfold revAt
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]
    have := hB k k; omega
  have hw : WEquiv B o (moveLast o1 k) := h1.trans (wEquiv_moveLast_sinkSource hB hl hss)
  have hw' : WEquiv (revAt k B) (moveLast o1 k) o :=
    wEquiv_congr_zero (fun i j => (revAt_zero_iff k B i j).symm) (hw.symm hB)
  refine (PMClass.of_wEquiv h1).trans ?_
  refine Relation.ReflTransGen.head (PMStep.mutation B o1 k hl) ?_
  rw [hmut]
  exact PMClass.of_wEquiv hw'

/-! ### Reversal orbits -/

/-- `B'` is obtained from `B` by reversals at vertices ([FN, Def 18.5, 19.9]). -/
def RevRel (B B' : Mat n) : Prop := Relation.ReflTransGen (fun X Y => ∃ v, Y = revAt v X) B B'

lemma RevRel.symm {B B' : Mat n} (h : RevRel B B') : RevRel B' B := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨v, rfl⟩ := hs
    exact Relation.ReflTransGen.head ⟨v, (revAt_revAt v _).symm⟩ ih

lemma RevRel.of_revAt {B B' : Mat n} (h : RevRel B B') (v : Fin n) : RevRel (revAt v B) B' :=
  Relation.ReflTransGen.head ⟨v, (revAt_revAt v B).symm⟩ h

lemma RevRel.isSkew {B B' : Mat n} (hB : IsSkew B) (h : RevRel B B') : IsSkew B' := by
  induction h with
  | refl => exact hB
  | tail _ hs ih => obtain ⟨v, rfl⟩ := hs; exact revAt_isSkew ih v

lemma RevRel.zero_iff {B B' : Mat n} (h : RevRel B B') (i j : Fin n) : B i j = 0 ↔ B' i j = 0 := by
  induction h with
  | refl => rfl
  | tail _ hs ih => obtain ⟨v, rfl⟩ := hs; rw [ih, revAt_zero_iff]

/-! ### Three vertices -/

lemma fin3_cover : ∀ a b c u : Fin 3, a ≠ b → b ≠ c → a ≠ c → a = u ∨ b = u ∨ c = u := by decide

lemma opos_apply (o : Equiv.Perm (Fin n)) (p : Fin n) : opos o (o p) = p.val := by simp [opos]

/-- The properness conditions at the three vertices `a, b, c` (positions `0, 1, 2`). -/
def Prop3 (B : Mat 3) (a b c : Fin 3) : Prop :=
  ¬ (B a b < 0 ∧ 0 < B a c) ∧ ¬ (B a b < 0 ∧ B b c < 0) ∧ ¬ (B b c < 0 ∧ 0 < B a c)

/-- A 3-vertex COQ with vertices `a, b, c` in positions `0, 1, 2` is proper at every vertex iff the
conditions `Prop3` hold: `a` is proper unless `b → a → c`, `b` unless `c → b → a`, `c` unless
`a → c → b`. -/
lemma allProper3_iff {B : Mat 3} (hB : IsSkew B) {o : Equiv.Perm (Fin 3)} {a b c : Fin 3}
    (ha : opos o a = 0) (hb : opos o b = 1) (hc : opos o c = 2) :
    (∀ j, IsProperAt B o j) ↔ Prop3 B a b c := by
  have hab : a ≠ b := fun e => by rw [e] at ha; omega
  have hbc : b ≠ c := fun e => by rw [e] at hb; omega
  have hac : a ≠ c := fun e => by rw [e] at ha; omega
  have s1 := hB a b; have s2 := hB b c; have s3 := hB a c
  have d1 := hB a a; have d2 := hB b b; have d3 := hB c c
  constructor
  · intro h
    refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · have := h a b c (by omega) h2
      simp only [CycOrd, ha, hb, hc] at this; omega
    · have := h b c a (by omega) (by omega)
      simp only [CycOrd, ha, hb, hc] at this; omega
    · have := h c a b h2 (by omega)
      simp only [CycOrd, ha, hb, hc] at this; omega
  · rintro ⟨h1, h2, h3⟩ j i k hi hk
    rcases fin3_cover a b c j hab hbc hac with rfl | rfl | rfl <;>
    rcases fin3_cover a b c i hab hbc hac with rfl | rfl | rfl <;>
    rcases fin3_cover a b c k hab hbc hac with rfl | rfl | rfl <;>
    simp only [CycOrd, ha, hb, hc] <;> omega

/-- The underlying graph of a non-complete 3-vertex quiver has no cycle. -/
lemma isForest3 {B : Mat 3} (hB : IsSkew B) (hnc : ¬ IsComplete B) : IsForest B := by
  intro ℓ w hw
  have hℓ : ℓ ≤ 3 := by simpa using Fintype.card_le_of_injective w hw.inj
  have h3 := hw.three
  obtain rfl : ℓ = 3 := by omega
  apply hnc
  intro u v huv
  have hbij : Function.Bijective w := (Fintype.bijective_iff_injective_and_card w).2 ⟨hw.inj, rfl⟩
  obtain ⟨p, rfl⟩ := hbij.2 u
  obtain ⟨q, rfl⟩ := hbij.2 v
  have hpq : p ≠ q := fun h => huv (by rw [h])
  have key : ∀ p q : Fin 3, p ≠ q → q = finRotate 3 p ∨ p = finRotate 3 q := by decide
  rcases key p q hpq with h | h
  · rw [h]; exact hw.adj p
  · rw [h, hB]; exact neg_ne_zero.2 (hw.adj q)

/-- A 3-vertex COQ is proper iff the quiver is not complete or the conditions `Prop3` hold. -/
lemma isProperCOQ3_iff {B : Mat 3} (hB : IsSkew B) (o : Equiv.Perm (Fin 3)) :
    IsProperCOQ B o ↔ ¬ IsComplete B ∨ Prop3 B (o 0) (o 1) (o 2) := by
  have hpos := allProper3_iff hB (o := o) (opos_apply o 0) (opos_apply o 1) (opos_apply o 2)
  constructor
  · intro h
    by_cases hc : IsComplete B
    · exact Or.inr (hpos.1 (isProperAt_of_isProperCOQ_complete hB hc h))
    · exact Or.inl hc
  · rintro (hc | hp)
    · exact forest_isProperCOQ hB (isForest3 hB hc) o
    · exact fun j => ⟨o, WEquiv.refl B o, hpos.2 hp j⟩

/-- `revAt v` multiplies the entry `(x, y)` by `±1`. -/
def sgV (v x y : Fin 3) : ℤ := if (x = v ↔ y = v) then 1 else -1

lemma revAt_eq_sgV (v : Fin 3) (B : Mat 3) (x y : Fin 3) : revAt v B x y = sgV v x y * B x y := by
  unfold revAt sgV; split_ifs <;> simp

lemma sgV_mul : ∀ u v w x y : Fin 3, u ≠ v → w ≠ u → w ≠ v → x ≠ y →
    sgV u x y * sgV v x y = sgV w x y := by decide

/-- Two reversals at distinct vertices of a 3-vertex quiver amount to the reversal at the third. -/
lemma revAt_revAt_ne {B : Mat 3} (hB : IsSkew B) {u v w : Fin 3} (huv : u ≠ v) (hwu : w ≠ u)
    (hwv : w ≠ v) : revAt u (revAt v B) = revAt w B := by
  ext x y
  rw [revAt_eq_sgV, revAt_eq_sgV, revAt_eq_sgV]
  by_cases hxy : x = y
  · subst hxy; have := hB x x; have : B x x = 0 := by omega
    simp [this]
  · rw [← mul_assoc, sgV_mul u v w x y huv hwu hwv hxy]

lemma third3 : ∀ u v : Fin 3, ∃ w, w ≠ u ∧ w ≠ v := by decide

/-- Reversal orbits of 3-vertex quivers: `B' ∈ {B, revAt v B}`. -/
lemma RevRel.nf3 {B B' : Mat 3} (hB : IsSkew B) (h : RevRel B B') :
    B' = B ∨ ∃ v, B' = revAt v B := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    obtain ⟨u, rfl⟩ := hs
    rcases ih with rfl | ⟨v, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
    · by_cases huv : u = v
      · subst huv; exact Or.inl (revAt_revAt u B)
      · obtain ⟨w, hwu, hwv⟩ := third3 u v
        exact Or.inr ⟨w, revAt_revAt_ne hB huv hwu hwv⟩

/-- Complete 3-vertex quivers: if `(B, o)` and `(revAt v B, o)` are both proper, then `v` is a sink or a
source of `B` ([FN, Lemma 19.11]: the proper quivers of a reversal orbit are related by sink/source
mutations). -/
lemma sinkSource3 {B : Mat 3} (hB : IsSkew B) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c)
    (hac : a ≠ c) (hC : IsComplete B) (h1 : Prop3 B a b c) {v : Fin 3}
    (h2 : Prop3 (revAt v B) a b c) : IsSinkOrSource B v := by
  have s1 := hB a b; have s2 := hB b c; have s3 := hB a c
  have d1 := hB a a; have d2 := hB b b; have d3 := hB c c
  have hx := hC a b hab; have hy := hC b c hbc; have hz := hC a c hac
  unfold Prop3 at h1 h2
  rcases fin3_cover a b c v hab hbc hac with rfl | rfl | rfl <;>
    simp only [revAt_eq_sgV, sgV, hab, hbc, hac, hab.symm, hbc.symm, hac.symm, iff_true, iff_false,
      true_iff, false_iff, not_true_eq_false, not_false_eq_true, if_true, if_false, one_mul,
      neg_one_mul, Ne, not_false_iff] at h2 <;>
    unfold IsSinkOrSource <;>
    rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    rcases lt_or_gt_of_ne hz with hz' | hz' <;>
    first
    | (left; intro j; rcases fin3_cover a b c j hab hbc hac with rfl | rfl | rfl <;> omega)
    | (right; intro j; rcases fin3_cover a b c j hab hbc hac with rfl | rfl | rfl <;> omega)
    | (exfalso; omega)

/-- [FN, Lemma 19.11] Every reversal orbit of a 3-vertex COQ contains a proper COQ. -/
lemma claimA {B : Mat 3} (hB : IsSkew B) (o : Equiv.Perm (Fin 3)) :
    ∃ B1, RevRel B B1 ∧ IsProperCOQ B1 o := by
  by_cases hC : IsComplete B
  swap
  · exact ⟨B, Relation.ReflTransGen.refl, (isProperCOQ3_iff hB o).2 (Or.inl hC)⟩
  have hab : o 0 ≠ o 1 := o.injective.ne (by decide)
  have hbc : o 1 ≠ o 2 := o.injective.ne (by decide)
  have hac : o 0 ≠ o 2 := o.injective.ne (by decide)
  have key : ∀ v, Prop3 (revAt v B) (o 0) (o 1) (o 2) → ∃ B1, RevRel B B1 ∧ IsProperCOQ B1 o :=
    fun v h => ⟨revAt v B, Relation.ReflTransGen.single ⟨v, rfl⟩,
      (isProperCOQ3_iff (revAt_isSkew hB v) o).2 (Or.inr h)⟩
  have key0 : Prop3 B (o 0) (o 1) (o 2) → ∃ B1, RevRel B B1 ∧ IsProperCOQ B1 o :=
    fun h => ⟨B, Relation.ReflTransGen.refl, (isProperCOQ3_iff hB o).2 (Or.inr h)⟩
  have hx := hC _ _ hab; have hy := hC _ _ hbc; have hz := hC _ _ hac
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
  rcases lt_or_gt_of_ne hy with hy' | hy' <;>
  rcases lt_or_gt_of_ne hz with hz' | hz' <;>
  first
  | exact key0 (by unfold Prop3; omega)
  | exact key (o 0) (by
      unfold Prop3
      simp only [revAt_eq_sgV, sgV, hab, hbc, hac, hab.symm, hbc.symm, hac.symm, iff_true,
        iff_false, true_iff, false_iff, if_true, if_false, one_mul, neg_one_mul, eq_self_iff_true,
        not_true_eq_false, not_false_eq_true]
      omega)
  | exact key (o 1) (by
      unfold Prop3
      simp only [revAt_eq_sgV, sgV, hab, hbc, hac, hab.symm, hbc.symm, hac.symm, iff_true,
        iff_false, true_iff, false_iff, if_true, if_false, one_mul, neg_one_mul, eq_self_iff_true,
        not_true_eq_false, not_false_eq_true]
      omega)
  | exact key (o 2) (by
      unfold Prop3
      simp only [revAt_eq_sgV, sgV, hab, hbc, hac, hab.symm, hbc.symm, hac.symm, iff_true,
        iff_false, true_iff, false_iff, if_true, if_false, one_mul, neg_one_mul, eq_self_iff_true,
        not_true_eq_false, not_false_eq_true]
      omega)

/-- Non-complete 3-vertex quivers: a reversal at any vertex is a composition of sink/source
mutations, so it stays in the proper mutation class. -/
lemma pmClass_revAt_nc {X : Mat 3} (hX : IsSkew X) (hnc : ¬ IsComplete X) (o : Equiv.Perm (Fin 3))
    (v : Fin 3) : PMClass (X, o) (revAt v X, o) := by
  by_cases hss : IsSinkOrSource X v
  · exact pmClass_revAt hX o hss
  unfold IsSinkOrSource at hss
  simp only [not_or, not_forall, not_le] at hss
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hss
  have hvv := hX v v
  have hiv : v ≠ i := fun e => by rw [← e] at hi; omega
  have hjv : v ≠ j := fun e => by rw [← e] at hj; omega
  have hij : i ≠ j := fun e => by rw [e] at hi; omega
  have s1 := hX v i; have s2 := hX v j; have s3 := hX i j
  have hii := hX i i; have hjj := hX j j
  have h0 : X i j = 0 := by
    by_contra h0
    apply hnc
    intro p q hpq
    rcases fin3_cover i v j p (Ne.symm hiv) hjv hij with rfl | rfl | rfl <;>
    rcases fin3_cover i v j q (Ne.symm hiv) hjv hij with rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | omega
  -- `j` is a sink of `X`, `i` a source of `revAt j X`
  have hsj : IsSinkOrSource X j := Or.inr fun w => by
    rcases fin3_cover i v j w (Ne.symm hiv) hjv hij with rfl | rfl | rfl <;> omega
  have hsi : IsSinkOrSource (revAt j X) i := Or.inl fun w => by
    rw [revAt_eq_sgV]
    rcases fin3_cover i v j w (Ne.symm hiv) hjv hij with rfl | rfl | rfl <;>
      simp [sgV, hij, hjv, hiv, hij.symm, hjv.symm, hiv.symm] <;> omega
  have e : revAt i (revAt j X) = revAt v X := revAt_revAt_ne hX hij hiv hjv
  have := (pmClass_revAt hX o hsj).trans (pmClass_revAt (revAt_isSkew hX j) o hsi)
  rwa [e] at this

/-- [FN, Lemma 19.11] Two proper COQs in one reversal orbit of a 3-vertex quiver are proper mutation
equivalent. -/
lemma claimB {B B' : Mat 3} (hB : IsSkew B) (hR : RevRel B B') (o : Equiv.Perm (Fin 3))
    (hp : IsProperCOQ B o) (hp' : IsProperCOQ B' o) : PMClass (B, o) (B', o) := by
  by_cases hC : IsComplete B
  · rcases hR.nf3 hB with rfl | ⟨v, rfl⟩
    · exact Relation.ReflTransGen.refl
    · have hC' : IsComplete (revAt v B) := fun i j hij => by
        rw [Ne, revAt_zero_iff]; exact hC i j hij
      have h1 := ((isProperCOQ3_iff hB o).1 hp).resolve_left (not_not.2 hC)
      have h2 := ((isProperCOQ3_iff (revAt_isSkew hB v) o).1 hp').resolve_left (not_not.2 hC')
      exact pmClass_revAt hB o (sinkSource3 hB (o.injective.ne (by decide))
        (o.injective.ne (by decide)) (o.injective.ne (by decide)) hC h1 h2)
  · clear hp'
    induction hR with
    | refl => exact Relation.ReflTransGen.refl
    | tail hBX hs ih =>
      rename_i X Y
      obtain ⟨u, rfl⟩ := hs
      have hX : IsSkew X := RevRel.isSkew hB hBX
      have hncX : ¬ IsComplete X := fun hc => hC fun i j hij => by
        rw [Ne, RevRel.zero_iff hBX]; exact hc i j hij
      exact ih.trans (pmClass_revAt_nc hX hncX o u)

/-- A linearly proper vertex `k` with an incoming and an outgoing arrow in a 3-vertex COQ: the COQ and
its proper mutation at `k` are both proper. -/
lemma proper_mid {B : Mat 3} (hB : IsSkew B) {o : Equiv.Perm (Fin 3)} {k i j : Fin 3}
    (hi : 0 < B i k) (hj : 0 < B k j) (hk : IsLinProperAt B o k) :
    IsProperCOQ B o ∧ IsProperCOQ (mutate k B) (moveLast o k) := by
  have h1 := hk.1 i hi
  have h2 := hk.2 j hj
  have l1 := opos_lt o i; have l2 := opos_lt o k; have l3 := opos_lt o j
  have hik : i ≠ k := fun e => by rw [e] at h1; omega
  have hjk : j ≠ k := fun e => by rw [e] at h2; omega
  have hij : i ≠ j := fun e => by rw [e] at h1; omega
  constructor
  · have hp := (allProper3_iff hB (o := o) (a := i) (b := k) (c := j) (by omega) (by omega)
      (by omega)).2 (by unfold Prop3; omega)
    exact fun v => ⟨o, WEquiv.refl B o, hp v⟩
  · set o' := moveLast o k
    have m1 : opos o' i < opos o' j := (moveLast_lt_iff_of_ne o hik hjk).2 (by omega)
    have m2 : opos o' i < opos o' k := moveLast_lt_k o hik
    have m3 : opos o' j < opos o' k := moveLast_lt_k o hjk
    have l4 := opos_lt o' k
    have hB' : IsSkew (mutate k B) := mutate_isSkew hB
    have e1 : mutate k B i k = -B i k := by simp [mutate]
    have e2 : mutate k B j k = -B j k := by simp [mutate]
    have s := hB j k
    have hp := (allProper3_iff hB' (o := o') (a := i) (b := j) (c := k) (by omega) (by omega)
      (by omega)).2 (by unfold Prop3; rw [e1, e2]; omega)
    exact fun v => ⟨o', WEquiv.refl _ o', hp v⟩

/-- `r` is a proper COQ in the reversal orbit of `p`. -/
def Good (p r : Mat 3 × Equiv.Perm (Fin 3)) : Prop :=
  RevRel p.1 r.1 ∧ r.2 = p.2 ∧ IsProperCOQ r.1 r.2

lemma good_pmClass {p r r' : Mat 3 × Equiv.Perm (Fin 3)} (hp : IsSkew p.1) (h : Good p r)
    (h' : Good p r') : PMClass r r' := by
  obtain ⟨hR, ho, hP⟩ := h
  obtain ⟨hR', ho', hP'⟩ := h'
  obtain ⟨B, o⟩ := r
  obtain ⟨B', o'⟩ := r'
  simp only at ho ho' hR hR' hP hP'
  subst ho ho'
  exact claimB (hR.isSkew hp) (hR.symm.trans hR') p.2 hP hP'

/-- [FN, Lemma 19.13] Each step (proper mutation, wiggle, reversal) relates proper COQs of the two
reversal orbits by proper mutations and wiggles. -/
lemma claimC {p q : Mat 3 × Equiv.Perm (Fin 3)} (hp : IsSkew p.1) (h : RMStep p q) :
    ∃ p' q', Good p p' ∧ Good q q' ∧ PMClass p' q' := by
  cases h with
  | pm hpm =>
    cases hpm with
    | mutation B o k hk =>
      change IsSkew B at hp
      by_cases hss : IsSinkOrSource B k
      · obtain ⟨B1, hR, hP⟩ := claimA hp o
        have hw1 : WEquiv B1 o (moveLast o k) :=
          wEquiv_congr_zero (hR.zero_iff) (wEquiv_moveLast_sinkSource hp hk hss)
        have hmut : mutate k B = revAt k B := by
          rw [mutate_sinkSource hp hss]
          ext a b; unfold revAt
          by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]
          have := hp k k; omega
        refine ⟨(B1, o), (B1, moveLast o k), ⟨hR, rfl, hP⟩, ⟨?_, rfl,
          isProperCOQ_of_wEquiv (hR.isSkew hp) hP hw1⟩, PMClass.of_wEquiv hw1⟩
        show RevRel (mutate k B) B1
        rw [hmut]; exact hR.of_revAt k
      · unfold IsSinkOrSource at hss
        simp only [not_or, not_forall, not_le] at hss
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hss
        have hi' : 0 < B i k := by rw [hp k i]; omega
        obtain ⟨hP, hQ⟩ := proper_mid hp hi' hj hk
        exact ⟨(B, o), (mutate k B, moveLast o k), ⟨Relation.ReflTransGen.refl, rfl, hP⟩,
          ⟨Relation.ReflTransGen.refl, rfl, hQ⟩,
          Relation.ReflTransGen.single (PMStep.mutation B o k hk)⟩
    | wig B o o' hw =>
      change IsSkew B at hp
      obtain ⟨B1, hR, hP⟩ := claimA hp o
      have hw1 : WEquiv B1 o o' := wEquiv_congr_zero hR.zero_iff (Relation.ReflTransGen.single hw)
      exact ⟨(B1, o), (B1, o'), ⟨hR, rfl, hP⟩,
        ⟨hR, rfl, isProperCOQ_of_wEquiv (hR.isSkew hp) hP hw1⟩, PMClass.of_wEquiv hw1⟩
  | rev B o v =>
    change IsSkew B at hp
    obtain ⟨B1, hR, hP⟩ := claimA hp o
    exact ⟨(B1, o), (B1, o), ⟨hR, rfl, hP⟩, ⟨hR.of_revAt v, rfl, hP⟩, Relation.ReflTransGen.refl⟩

lemma chain {p q : Mat 3 × Equiv.Perm (Fin 3)} (hp : IsSkew p.1) (h : RMClass p q) :
    ∀ p' q', Good p p' → Good q q' → PMClass p' q' := by
  induction h with
  | refl => exact fun p' q' h1 h2 => good_pmClass hp h1 h2
  | tail hpr hrq ih =>
    rename_i r q
    intro p' q' h1 h2
    have hr : IsSkew r.1 := RMClass.isSkew hp hpr
    obtain ⟨r'', q'', g1, g2, hpm⟩ := claimC hr hrq
    have hq : IsSkew q.1 := rmStep_isSkew hr hrq
    exact ((ih p' r'' h1 g1).trans hpm).trans (good_pmClass hq g2 h2)

/-- **[FN, Thm 19.8]** Let `Q = (B, o)` and `Q' = (B', o')` be proper (hence totally proper) 3-vertex
COQs. Then `Q` and `Q'` are proper mutation equivalent iff they lie in the same signed braid group
orbit (the orbit of the linearly ordered quivers `(U_Q, o)`, `(U_{Q'}, o')`, [FN, Def 18.2]). -/
theorem fn_thm_19_8 {B B' : Mat 3} (hB : IsSkew B) (hB' : IsSkew B') (o o' : Equiv.Perm (Fin 3))
    (hp : IsProperCOQ B o) (hp' : IsProperCOQ B' o') :
    PMClass (B, o) (B', o') ↔ LOQOrbit (companionAt B o, o) (companionAt B' o', o') := by
  refine ⟨fun h => fn_thm_19_1 hB h, fun h => ?_⟩
  have hRM := (fn_cor_19_3 hB hB' o o').1 h
  exact chain hB hRM (B, o) (B', o') ⟨Relation.ReflTransGen.refl, rfl, hp⟩
    ⟨Relation.ReflTransGen.refl, rfl, hp'⟩

end QuiverMutation.COQ3
