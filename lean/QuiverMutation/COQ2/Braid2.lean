import QuiverMutation.COQ.Braid
import QuiverMutation.COQ.Placement

/-!
# Braid orbits via proper mutations and reversals ([FN, Prop 19.5, Cor 19.3])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

* `revAt v B` [FN, Def 18.5]: all arrows incident to `v` reversed (a reversal `ρ_i` of a linearly
  ordered quiver reverses the arrows at its `i`-th vertex); `RMStep`/`RMClass`: proper mutations,
  wiggles (and rotations) and reversals of COQs.
* `sigmaM_rhoS`: the commutation relations [FN, (17.2)–(17.4)] in matrix form.
* `sigma_revMut`: the computation [FN, (19.1)] behind [FN, Prop 19.5]: if `In(c) = {a}` for consecutive
  `a = τ_k`, `c = τ_{k+1}`, then `σ_k` maps `ρ_c μ_c (Q, τ s_k)` to `(Q, τ)`.
* **`fn_prop_19_5`**, **`fn_cor_19_3`**.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- **[FN, Def 18.5]** The quiver with all arrows incident to `v` reversed. -/
def revAt (v : Fin n) (B : Mat n) : Mat n :=
  fun x y => if (x = v ↔ y = v) then B x y else -B x y

/-- Reversal at all vertices of `S` (arrows between `S` and its complement reversed). -/
def revSet (S : Finset (Fin n)) (B : Mat n) : Mat n :=
  fun x y => if (x ∈ S ↔ y ∈ S) then B x y else -B x y

/-- Signed conjugation `D W D`, `D = diag(ε)`. -/
def rhoS (ε : Fin n → ℤ) (W : Mat n) : Mat n := fun a b => ε a * ε b * W a b

lemma revAt_isSkew {B : Mat n} (hB : IsSkew B) (v : Fin n) : IsSkew (revAt v B) := by
  intro x y; unfold revAt; rw [hB x y]; split_ifs <;> simp_all <;> tauto

lemma revSet_isSkew {B : Mat n} (hB : IsSkew B) (S : Finset (Fin n)) : IsSkew (revSet S B) := by
  intro x y; unfold revSet; rw [hB x y]; split_ifs <;> simp_all <;> tauto

lemma revAt_revAt (v : Fin n) (B : Mat n) : revAt v (revAt v B) = B := by
  ext x y; unfold revAt; split_ifs <;> simp

lemma revSet_revSet (S : Finset (Fin n)) (B : Mat n) : revSet S (revSet S B) = B := by
  ext x y; unfold revSet; split_ifs <;> simp

lemma revSet_insert {S : Finset (Fin n)} {v : Fin n} (hv : v ∉ S) (B : Mat n) :
    revSet (insert v S) B = revAt v (revSet S B) := by
  ext x y
  unfold revSet revAt
  simp only [Finset.mem_insert]
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; simp
  · subst hx; simp only [true_or, true_iff, hy, false_or, iff_false]
    by_cases h : y ∈ S <;> simp [h, hv]
  · subst hy; simp only [true_or, iff_true, hx, false_or, false_iff]
    by_cases h : x ∈ S <;> simp [h, hv]
  · simp [hx, hy]

lemma companionAt_revSet (S : Finset (Fin n)) (B : Mat n) (o : Equiv.Perm (Fin n)) :
    companionAt (revSet S B) o = rhoS (fun p => if o p ∈ S then -1 else 1) (companionAt B o) := by
  ext a b
  simp only [companionAt, companion, relabel_apply, rhoS, revSet]
  by_cases hab : a = b
  · subst hab; split_ifs <;> simp_all
  · simp only [hab, if_false]
    split_ifs <;> simp_all <;> tauto

/-- **The commutation relations** [FN, (17.2)–(17.4)]: `σ_k (D W D) = D' σ_k(W) D'` with
`D' = diag(ε ∘ s_k)`. -/
lemma sigmaM_rhoS (W : Mat n) {ε : Fin n → ℤ} (hε : ∀ a, ε a = 1 ∨ ε a = -1) (k k1 : Fin n) :
    sigmaM (rhoS ε W) k k1 = rhoS (fun a => ε (Equiv.swap k k1 a)) (sigmaM W k k1) := by
  ext a b
  simp only [sigmaM_apply, rhoS]
  rcases hε k with h1 | h1 <;> rcases hε k1 with h2 | h2 <;>
    by_cases ha : a = k <;> by_cases hb : b = k <;>
    simp [ha, hb, h1, h2, Equiv.swap_apply_left] <;> ring

lemma companionAt_apply (B : Mat n) (o : Equiv.Perm (Fin n)) (x y : Fin n) :
    companionAt B o x y = if x = y then 1 else if x < y then -B (o x) (o y) else 0 := by
  simp [companionAt, companion, relabel_apply]

/-- `companionAt · o` is injective on skew-symmetric matrices. -/
lemma companionAt_inj {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') (o : Equiv.Perm (Fin n))
    (h : companionAt B o = companionAt B' o) : B = B' := by
  ext x y
  have key : ∀ a b : Fin n, a < b → B (o a) (o b) = B' (o a) (o b) := fun a b hab => by
    have := congrFun (congrFun h a) b
    rw [companionAt_apply, companionAt_apply, if_neg hab.ne, if_pos hab, if_neg hab.ne,
      if_pos hab] at this
    linarith
  rcases lt_trichotomy (o.symm x) (o.symm y) with hxy | hxy | hxy
  · have := key _ _ hxy; simpa using this
  · have : x = y := o.symm.injective hxy
    subst this; have := hB x x; have := hB' x x; omega
  · have := key _ _ hxy; simp only [Equiv.apply_symm_apply] at this
    have e1 := hB y x; have e2 := hB' y x; linarith

section RevMut

variable {Q : Mat n} (hQ : IsSkew Q) (τ : Equiv.Perm (Fin n)) {k k1 : Fin n}
  (hk : k1.val = k.val + 1) (hac : 0 < Q (τ k) (τ k1)) (hin : ∀ j, j ≠ τ k → Q j (τ k1) ≤ 0)
include hQ hk hac hin

/-- **[FN, (19.1)]** (the case needed for [FN, Prop 19.5]): if `c = τ_{k+1}` has `In(c) = {a}` with
`a = τ_k`, then `σ_k` maps `ρ_c μ_c(Q)`, with `a` and `c` exchanged in the linear order, to `(Q, τ)`. -/
lemma sigma_revMut :
    sigmaM (companionAt (revAt (τ k1) (mutate (τ k1) Q)) ((Equiv.swap k k1).trans τ)) k k1 =
      companionAt Q τ := by
  set a := τ k; set c := τ k1
  set b := Q a c
  set Q' := revAt c (mutate c Q)
  set o := (Equiv.swap k k1).trans τ
  have hkk1 : k < k1 := Fin.lt_def.2 (by omega)
  have hne : k ≠ k1 := hkk1.ne
  have hac' : a ≠ c := fun e => by have := τ.injective e; exact hne this
  have sk := fun x y : Fin n => hQ x y
  have hcy : ∀ y, y ≠ a → 0 ≤ Q c y := fun y hy => by have := hin y hy; have := sk y c; omega
  -- values of `Q'`
  have hQcc : Q c c = 0 := by have := sk c c; omega
  have q_cy : ∀ y, y ≠ c → Q' c y = Q c y := fun y hy => by
    simp only [Q', revAt, true_iff, hy, iff_false, not_true_eq_false, if_false, mutate_apply_k_left,
      neg_neg]
  have q_xc : ∀ x, x ≠ c → Q' x c = Q x c := fun x hx => by
    simp only [Q', revAt, hx, false_iff, not_true_eq_false, if_false, mutate_apply_k_right, neg_neg]
  have hmut : ∀ x y, x ≠ c → y ≠ c →
      mutate c Q x y = Q x y + pos (Q x c) * pos (Q c y) - pos (-Q x c) * pos (-Q c y) :=
    fun x y hx hy => by simp [mutate, hx, hy]
  have q_xy : ∀ x y, x ≠ c → y ≠ c → Q' x y = mutate c Q x y := fun x y hx hy => by
    simp [Q', revAt, hx, hy]
  have q_ay : ∀ y, y ≠ a → y ≠ c → Q' a y = Q a y + b * Q c y := fun y hya hyc => by
    rw [q_xy a y hac' hyc, hmut a y hac' hyc]
    rw [pos, max_eq_left hac.le, pos, max_eq_left (hcy y hya), pos, max_eq_right (by linarith)]
    ring
  have q_xa : ∀ x, x ≠ a → x ≠ c → Q' x a = Q x a + b * Q x c := fun x hxa hxc => by
    rw [q_xy x a hxc hac', hmut x a hxc hac']
    have h1 : Q x c ≤ 0 := hin x hxa
    have h2 : Q c a = -b := by rw [sk a c]
    rw [pos, max_eq_right h1, pos, h2, max_eq_right (by linarith), pos, max_eq_left (by linarith),
      pos, max_eq_left (by linarith)]
    ring
  have q_oth : ∀ x y, x ≠ a → x ≠ c → y ≠ a → y ≠ c → Q' x y = Q x y := fun x y hxa hxc hya hyc => by
    rw [q_xy x y hxc hyc, hmut x y hxc hyc, pos, max_eq_right (hin x hxa)]
    have : pos (-Q c y) = 0 := by rw [pos]; exact max_eq_right (by linarith [hcy y hya])
    rw [this]; ring
  -- positions
  have ho : ∀ p, o p = τ (Equiv.swap k k1 p) := fun p => rfl
  have hW : ∀ x y, companionAt Q' o x y = if x = y then 1 else if x < y then -Q' (o x) (o y) else 0 :=
    fun x y => companionAt_apply Q' o x y
  have hWkk1 : companionAt Q' o k k1 = b := by
    rw [hW, if_neg hne, if_pos hkk1, ho, ho, Equiv.swap_apply_left, Equiv.swap_apply_right,
      q_cy a hac', sk a c]; simp [b]
  ext p q
  rw [sigmaM_apply, hWkk1, companionAt_apply Q τ p q]
  have tA : ∀ x, x ≠ k → τ x ≠ a := fun x hx e => hx (τ.injective e)
  have tC : ∀ x, x ≠ k1 → τ x ≠ c := fun x hx e => hx (τ.injective e)
  have oth : ∀ x, x ≠ k → x ≠ k1 → (x < k ↔ x < k1) ∧ (k < x ↔ k1 < x) := fun x h1 h2 => by
    have : x.val ≠ k.val := fun e => h1 (Fin.ext e)
    have : x.val ≠ k1.val := fun e => h2 (Fin.ext e)
    simp only [Fin.lt_def]; omega
  have hk1k : ¬ k1 < k := fun h => absurd hkk1 (not_lt.2 h.le)
  have sw : ∀ x, x ≠ k → x ≠ k1 → Equiv.swap k k1 x = x := fun x h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  have W11 : companionAt Q' o k1 k1 = 1 := by rw [hW, if_pos rfl]
  have Wkk : companionAt Q' o k k = 1 := by rw [hW, if_pos rfl]
  have W10 : companionAt Q' o k1 k = 0 := by rw [hW, if_neg (Ne.symm hne), if_neg hk1k]
  have hb' : Q' (τ k1) (τ k) = -b := by rw [q_cy a hac', sk a c]
  rcases (show k = p ∨ k1 = p ∨ (p ≠ k ∧ p ≠ k1) by tauto) with hp | hp | ⟨hp1, hp2⟩ <;>
    rcases (show k = q ∨ k1 = q ∨ (q ≠ k ∧ q ≠ k1) by tauto) with hq | hq | ⟨hq1, hq2⟩
  · subst hp; subst hq
    simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, hne, Ne.symm hne, hkk1, hk1k,
      if_true, if_false, and_self, hb']; ring
  · subst hp; subst hq
    simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, hne, Ne.symm hne, hkk1, hk1k,
      if_true, if_false, and_self, and_false, hb']; simp only [b, sub_zero, zero_sub, add_zero,
      mul_one]; rfl
  · subst hp
    by_cases hkq : k < q
    · have h1 : k1 < q := (oth q hq1 hq2).2.1 hkq
      simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, sw q hq1 hq2, hq1, hq2,
        Ne.symm hq1, Ne.symm hq2, hkq, h1, if_true, if_false, and_false]
      rw [q_ay (τ q) (tA q hq1) (tC q hq2), q_cy (τ q) (tC q hq2)]; ring
    · have h1 : ¬ k1 < q := fun h => hkq ((oth q hq1 hq2).2.2 h)
      simp only [hW, ho, Equiv.swap_apply_left, sw q hq1 hq2, hq1, hq2, Ne.symm hq1, Ne.symm hq2,
        hkq, h1, if_true, if_false, and_false]; ring
  · subst hp; subst hq
    simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, hne, Ne.symm hne, hkk1, hk1k,
      if_true, if_false, and_self, and_false, hb']; simp [b]
  · subst hp; subst hq
    simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, hne, Ne.symm hne, hkk1, hk1k,
      if_true, if_false, and_self, and_false]; ring
  · subst hp
    by_cases hkq : k < q
    · have h1 : k1 < q := (oth q hq1 hq2).2.1 hkq
      simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, sw q hq1 hq2, hq1, hq2,
        Ne.symm hq1, Ne.symm hq2, hkq, h1, Ne.symm hne, if_true, if_false, and_false]
      rw [q_cy (τ q) (tC q hq2)]; ring
    · have h1 : ¬ k1 < q := fun h => hkq ((oth q hq1 hq2).2.2 h)
      simp only [hW, ho, Equiv.swap_apply_right, sw q hq1 hq2, hq1, hq2, Ne.symm hq1, Ne.symm hq2,
        hkq, h1, Ne.symm hne, if_true, if_false, and_false]; ring
  · subst hq
    by_cases hpk : p < k
    · have h1 : p < k1 := (oth p hp1 hp2).1.1 hpk
      simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, sw p hp1 hp2, hp1, hp2,
        Ne.symm hp1, Ne.symm hp2, hpk, h1, if_true, if_false, and_true, and_false]
      rw [q_xa (τ p) (tA p hp1) (tC p hp2), q_xc (τ p) (tC p hp2)]; ring
    · have h1 : ¬ p < k1 := fun h => hpk ((oth p hp1 hp2).1.2 h)
      simp only [hW, ho, Equiv.swap_apply_left, sw p hp1 hp2, hp1, hp2, Ne.symm hp1, Ne.symm hp2,
        hpk, h1, if_true, if_false, and_true, and_false]; ring
  · subst hq
    by_cases hpk : p < k
    · have h1 : p < k1 := (oth p hp1 hp2).1.1 hpk
      simp only [hW, ho, Equiv.swap_apply_left, Equiv.swap_apply_right, sw p hp1 hp2, hp1, hp2,
        Ne.symm hp1, Ne.symm hp2, hpk, h1, Ne.symm hne, if_true, if_false, and_false]
      rw [q_xc (τ p) (tC p hp2)]; ring
    · have h1 : ¬ p < k1 := fun h => hpk ((oth p hp1 hp2).1.2 h)
      simp only [hW, ho, Equiv.swap_apply_right, sw p hp1 hp2, hp1, hp2, Ne.symm hp1, Ne.symm hp2,
        hpk, h1, Ne.symm hne, if_true, if_false, and_false]; ring
  · simp only [hW, ho, sw p hp1 hp2, sw q hq1 hq2, hp1, hq1, if_false, and_false, sub_zero,
      add_zero]
    by_cases hpq : p = q
    · simp [hpq]
    · by_cases hlt : p < q
      · simp only [hpq, hlt, if_true, if_false]
        rw [q_oth (τ p) (τ q) (tA p hp1) (tC p hp2) (tA q hq1) (tC q hq2)]
      · simp [hpq, hlt]

end RevMut

/-- A wiggle is `σ_k` [FN, proof of Thm 19.1]: if `τ_k`, `τ_{k+1}` are not adjacent, `σ_k(Q, τ)` is `Q`
with `τ_k`, `τ_{k+1}` exchanged. -/
lemma sigma_wiggle {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) {k k1 : Fin n}
    (hk : k1.val = k.val + 1) (h0 : B (o k) (o k1) = 0) :
    sigmaM (companionAt B o) k k1 = companionAt B ((Equiv.swap k k1).trans o) := by
  have hkk1 : k < k1 := Fin.lt_def.2 (by omega)
  have hne : k ≠ k1 := hkk1.ne
  have hk1k : ¬ k1 < k := fun h => absurd hkk1 (not_lt.2 h.le)
  have h0' : B (o k1) (o k) = 0 := by rw [hB]; simp [h0]
  have hW0 : companionAt B o k k1 = 0 := by rw [companionAt_apply, if_neg hne, if_pos hkk1, h0, neg_zero]
  have hW : ∀ x y, companionAt B o x y = if x = y then 1 else if x < y then -B (o x) (o y) else 0 :=
    fun x y => companionAt_apply B o x y
  have ho : ∀ x, ((Equiv.swap k k1).trans o) x = o (Equiv.swap k k1 x) := fun x => rfl
  have oth : ∀ x, x ≠ k → x ≠ k1 → (x < k ↔ x < k1) ∧ (k < x ↔ k1 < x) := fun x h1 h2 => by
    have : x.val ≠ k.val := fun e => h1 (Fin.ext e)
    have : x.val ≠ k1.val := fun e => h2 (Fin.ext e)
    simp only [Fin.lt_def]; omega
  have sw : ∀ x, x ≠ k → x ≠ k1 → Equiv.swap k k1 x = x := fun x h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne h1 h2
  ext p q
  rw [sigmaM_apply, hW0, companionAt_apply B ((Equiv.swap k k1).trans o) p q]
  simp only [zero_mul, ite_self, sub_zero, add_zero, mul_zero, ho]
  rcases (show k = p ∨ k1 = p ∨ (p ≠ k ∧ p ≠ k1) by tauto) with hp | hp | ⟨hp1, hp2⟩ <;>
    rcases (show k = q ∨ k1 = q ∨ (q ≠ k ∧ q ≠ k1) by tauto) with hq | hq | ⟨hq1, hq2⟩
  · subst hp; subst hq; simp [hW]
  · subst hp; subst hq; simp [hW, hne, Ne.symm hne, hk1k, hkk1, h0']
  · subst hp
    by_cases hkq : k < q
    · have h1 : k1 < q := (oth q hq1 hq2).2.1 hkq
      simp [hW, sw q hq1 hq2, hkq, h1, Ne.symm hq1, Ne.symm hq2]
    · have h1 : ¬ k1 < q := fun h => hkq ((oth q hq1 hq2).2.2 h)
      simp [hW, sw q hq1 hq2, hkq, h1, Ne.symm hq1, Ne.symm hq2]
  · subst hp; subst hq; simp [hW, hne, Ne.symm hne, hk1k, hkk1, h0]
  · subst hp; subst hq; simp [hW]
  · subst hp
    by_cases hkq : k < q
    · have h1 : k1 < q := (oth q hq1 hq2).2.1 hkq
      simp [hW, sw q hq1 hq2, hkq, h1, Ne.symm hq1, Ne.symm hq2]
    · have h1 : ¬ k1 < q := fun h => hkq ((oth q hq1 hq2).2.2 h)
      simp [hW, sw q hq1 hq2, hkq, h1, Ne.symm hq1, Ne.symm hq2]
  · subst hq
    by_cases hpk : p < k
    · have h1 : p < k1 := (oth p hp1 hp2).1.1 hpk
      simp [hW, sw p hp1 hp2, hpk, h1, hp1, hp2]
    · have h1 : ¬ p < k1 := fun h => hpk ((oth p hp1 hp2).1.2 h)
      simp [hW, sw p hp1 hp2, hpk, h1, hp1, hp2]
  · subst hq
    by_cases hpk : p < k
    · have h1 : p < k1 := (oth p hp1 hp2).1.1 hpk
      simp [hW, sw p hp1 hp2, hpk, h1, hp1, hp2]
    · have h1 : ¬ p < k1 := fun h => hpk ((oth p hp1 hp2).1.2 h)
      simp [hW, sw p hp1 hp2, hpk, h1, hp1, hp2]
  · simp [hW, sw p hp1 hp2, sw q hq1 hq2]

/-! ### Proper mutations, wiggles and reversals -/

/-- One step: a proper mutation, wiggle or rotation (`PMStep`), or a reversal at a vertex. -/
inductive RMStep : Mat n × Equiv.Perm (Fin n) → Mat n × Equiv.Perm (Fin n) → Prop
  | pm {p q : Mat n × Equiv.Perm (Fin n)} (h : PMStep p q) : RMStep p q
  | rev (B : Mat n) (o : Equiv.Perm (Fin n)) (v : Fin n) : RMStep (B, o) (revAt v B, o)

/-- COQs obtained by repeated proper mutations, reversals and wiggles [FN, Cor 19.3]. -/
def RMClass (p q : Mat n × Equiv.Perm (Fin n)) : Prop := Relation.ReflTransGen RMStep p q

lemma RMClass.of_pmClass {p q : Mat n × Equiv.Perm (Fin n)} (h : PMClass p q) : RMClass p q :=
  h.mono fun _ _ h => RMStep.pm h

lemma rmStep_isSkew {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : RMStep p q) :
    IsSkew q.1 := by
  cases h with
  | pm h => exact pmStep_isSkew hp h
  | rev B o v => exact revAt_isSkew hp v

lemma RMClass.isSkew {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : RMClass p q) :
    IsSkew q.1 := by
  induction h with
  | refl => exact hp
  | tail _ hs ih => exact rmStep_isSkew ih hs

lemma RMClass.symm {p q : Mat n × Equiv.Perm (Fin n)} (hp : IsSkew p.1) (h : RMClass p q) :
    RMClass q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hpq hs ih =>
    have hsk := RMClass.isSkew hp hpq
    refine Relation.ReflTransGen.trans ?_ ih
    cases hs with
    | pm h => exact RMClass.of_pmClass (PMClass.symm hsk (Relation.ReflTransGen.single h))
    | rev B o v =>
      have := RMStep.rev (revAt v B) o v
      rw [revAt_revAt] at this
      exact Relation.ReflTransGen.single this

lemma rmClass_revSet (B : Mat n) (o : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    RMClass (B, o) (revSet S B, o) := by
  induction S using Finset.induction_on with
  | empty =>
    have : revSet ∅ B = B := by ext x y; simp [revSet]
    rw [this]; exact Relation.ReflTransGen.refl
  | insert v S hv ih =>
    rw [revSet_insert hv]
    exact ih.tail (RMStep.rev _ o v)

lemma swap_trans_swap_trans (k k1 : Fin n) (o : Equiv.Perm (Fin n)) :
    (Equiv.swap k k1).trans ((Equiv.swap k k1).trans o) = o := by
  ext x; simp [Equiv.swap_apply_self]

/-- **[FN, Prop 19.5]** Let `(Q', τ') = σ_k(Q, τ)` (as linearly ordered quivers, [FN, Def 18.2]).
Then `(Q', τ')` is obtained from `(Q, τ)`, and `(Q, τ)` from `(Q', τ')` (i.e. also for `σ_k^{-1}`), by
proper mutations, reversals, cyclic shifts and wiggles. -/
theorem fn_prop_19_5 {B B'' : Mat n} (hB : IsSkew B) (hB'' : IsSkew B'') (o : Equiv.Perm (Fin n))
    {k k1 : Fin n} (hk : k1.val = k.val + 1)
    (h : sigmaM (companionAt B o) k k1 = companionAt B'' ((Equiv.swap k k1).trans o)) :
    RMClass (B, o) (B'', (Equiv.swap k k1).trans o) ∧ RMClass (B'', (Equiv.swap k k1).trans o) (B, o) := by
  suffices h1 : RMClass (B, o) (B'', (Equiv.swap k k1).trans o) from ⟨h1, h1.symm hB⟩
  set o'' := (Equiv.swap k k1).trans o with ho''
  have hkk1 : k < k1 := Fin.lt_def.2 (by omega)
  have hne : k ≠ k1 := hkk1.ne
  by_cases h0 : B (o k) (o k1) = 0
  · rw [sigma_wiggle hB o hk h0] at h
    have := companionAt_inj hB hB'' o'' h
    subst this
    exact Relation.ReflTransGen.single (RMStep.pm (PMStep.wig B o o'' (Or.inr ⟨k, k1, hk, h0, rfl⟩)))
  set c := o k with hc
  set a := o k1 with ha
  have hac : a ≠ c := fun e => hne (o.injective e).symm
  have sk := fun x y : Fin n => hB x y
  have hBac : B a c ≠ 0 := by intro e; apply h0; rw [sk a c, e, neg_zero]
  set S : Finset (Fin n) := Finset.univ.filter
    (fun j => j ≠ c ∧ ((j = a ∧ B a c < 0) ∨ (j ≠ a ∧ 0 < B j c))) with hS
  have hcS : c ∉ S := by simp [hS]
  set BS := revSet S B with hBSdef
  have hBSs : IsSkew BS := revSet_isSkew hB S
  have hBS : ∀ j, BS j c = if j ∈ S then -B j c else B j c := fun j => by
    rw [hBSdef]; unfold revSet
    by_cases hj : j ∈ S
    · rw [if_neg (by tauto), if_pos hj]
    · rw [if_pos (by tauto), if_neg hj]
  have hBSa : 0 < BS a c := by
    rw [hBS]
    by_cases hneg : B a c < 0
    · rw [if_pos (by simp [hS, hac, hneg])]; linarith
    · rw [if_neg (by simp [hS, hac, hneg])]; omega
  have hBSj : ∀ j, j ≠ a → BS j c ≤ 0 := fun j hj => by
    rw [hBS]
    by_cases hjc : j = c
    · rw [hjc, if_neg hcS]; have := sk c c; omega
    by_cases hpos : 0 < B j c
    · rw [if_pos (by simp [hS, hjc, hj, hpos])]; linarith
    · rw [if_neg (by simp [hS, hjc, hj, hpos])]; omega
  -- the quiver `Q = μ_c ρ_c(B_S)`
  set Q := mutate c (revAt c BS) with hQdef
  have hQs : IsSkew Q := mutate_isSkew (revAt_isSkew hBSs c)
  have hQc : ∀ j, j ≠ c → Q j c = BS j c := fun j hj => by
    simp only [hQdef, mutate_apply_k_right, revAt, hj, false_iff, not_true_eq_false, if_false, neg_neg]
  have hok : o'' k = a := by show o (Equiv.swap k k1 k) = o k1; rw [Equiv.swap_apply_left]
  have hok1 : o'' k1 = c := by show o (Equiv.swap k k1 k1) = o k; rw [Equiv.swap_apply_right]
  have hI := sigma_revMut hQs o'' hk (by rw [hok, hok1, hQc a hac]; exact hBSa)
    (fun j hj => by
      rw [hok] at hj; rw [hok1]
      by_cases hjc : j = c
      · rw [hjc]; have := hQs c c; omega
      · rw [hQc j hjc]; exact hBSj j hj)
  rw [hok1, hQdef, mutate_mutate, revAt_revAt, ho'', swap_trans_swap_trans] at hI
  -- the same matrix computed through the commutation relations
  have hε : ∀ p : Fin n, (fun p => if o p ∈ S then (-1 : ℤ) else 1) p = 1 ∨
      (fun p => if o p ∈ S then (-1 : ℤ) else 1) p = -1 := fun p => by
    by_cases hp : o p ∈ S <;> simp [hp]
  have hcomm : sigmaM (companionAt BS o) k k1 = companionAt (revSet S B'') o'' := by
    rw [hBSdef, companionAt_revSet, sigmaM_rhoS _ hε, h, companionAt_revSet]; rfl
  rw [hcomm] at hI
  change companionAt (revSet S B'') o'' = companionAt Q o'' at hI
  have hB''Q : revSet S B'' = Q := companionAt_inj (revSet_isSkew hB'' S) hQs o'' hI
  have hB''eq : B'' = revSet S Q := by rw [← hB''Q, revSet_revSet]
  -- the chain of moves
  have r1 : RMClass (B, o) (BS, o) := rmClass_revSet B o S
  have r2 : RMClass (BS, o) (revAt c BS, o) := Relation.ReflTransGen.single (RMStep.rev BS o c)
  -- the proper mutation at `c`
  set B1 := revAt c BS with hB1
  have hB1s : IsSkew B1 := revAt_isSkew hBSs c
  have hkn : k.val + 2 ≤ n := by have := k1.isLt; omega
  set orr := rot^[k.val + 2] o with horr
  have hP : ∀ v, opos orr v = if k.val + 2 ≤ opos o v then opos o v - (k.val + 2)
      else opos o v + n - (k.val + 2) := fun v => opos_rot_iter o v hkn
  have hPc : opos o c = k.val := by simp [hc, opos]
  have hPa : opos o a = k.val + 1 := by simp [ha, opos, hk]
  have hPo : ∀ v, v ≠ c → v ≠ a → opos o v ≠ k.val ∧ opos o v ≠ k.val + 1 := fun v h1 h2 =>
    ⟨fun e => h1 (opos_injective o (e.trans hPc.symm)), fun e => h2 (opos_injective o (e.trans hPa.symm))⟩
  have hlt := opos_lt o
  have hlin : IsLinProperAt B1 orr c := by
    constructor
    · intro x hx
      have hxc : x ≠ c := fun e => by rw [e] at hx; have := hB1s c c; omega
      have hB1x : B1 x c = -BS x c := by simp [hB1, revAt, hxc]
      have hxa : x ≠ a := fun e => by subst e; rw [hB1x] at hx; linarith
      rw [hP, hP, hPc]
      have := hPo x hxc hxa; have := hlt x
      split_ifs <;> omega
    · intro y hy
      have hyc : y ≠ c := fun e => by rw [e] at hy; have := hB1s c c; omega
      have hB1y : B1 c y = -BS c y := by simp [hB1, revAt, hyc, Ne.symm hyc]
      have hya : y = a := by
        by_contra hya
        have := hBSj y hya; have := hBSs c y
        rw [hB1y] at hy; linarith
      subst hya
      rw [hP, hP, hPc, hPa]
      split_ifs <;> omega
  have hstep : PMStep (B1, orr) (mutate c B1, moveLast orr c) := PMStep.mutation B1 orr c hlin
  have hmQ : mutate c B1 = Q := rfl
  have hML : moveLast orr c = rot^[k.val + 2] o'' := by
    apply eq_of_opos_iff
    intro v w
    rw [moveLast_lt_iff]
    have hR : ∀ u, opos (rot^[k.val + 2] o'') u = if k.val + 2 ≤ opos o'' u then
        opos o'' u - (k.val + 2) else opos o'' u + n - (k.val + 2) := fun u => opos_rot_iter o'' u hkn
    have hP'' : ∀ u, opos o'' u = if u = c then k.val + 1 else if u = a then k.val else opos o u := by
      intro u
      simp only [opos, ho'', Equiv.symm_trans_apply, Equiv.symm_swap]
      by_cases h1 : u = c
      · rw [if_pos h1, h1, hc, Equiv.symm_apply_apply, Equiv.swap_apply_left, hk]
      · by_cases h2 : u = a
        · rw [if_neg h1, if_pos h2, h2, ha, Equiv.symm_apply_apply, Equiv.swap_apply_right]
        · have e1 : o.symm u ≠ k := fun e => h1 (by rw [← Equiv.apply_symm_apply o u, e])
          have e2 : o.symm u ≠ k1 := fun e => h2 (by rw [← Equiv.apply_symm_apply o u, e])
          simp [h1, h2, Equiv.swap_apply_of_ne_of_ne e1 e2]
    rw [hR, hR, hP'', hP'']
    simp only [moveLastKey, hP]
    have hv := hlt v; have hw := hlt w
    rcases (show v = c ∨ v = a ∨ (v ≠ c ∧ v ≠ a) by tauto) with hv1 | hv1 | ⟨hv1, hv2⟩ <;>
      rcases (show w = c ∨ w = a ∨ (w ≠ c ∧ w ≠ a) by tauto) with hw1 | hw1 | ⟨hw1, hw2⟩
    · rw [hv1, hw1]; simp
    · rw [hv1, hw1]; simp only [if_true, if_neg hac, hPa]; split_ifs <;> omega
    · rw [hv1]; have := hPo w hw1 hw2
      simp only [if_true, if_neg hw1, if_neg hw2]; split_ifs <;> omega
    · rw [hv1, hw1]; simp only [if_true, if_neg hac, hPa]; split_ifs <;> omega
    · rw [hv1, hw1]; simp
    · rw [hv1]; have := hPo w hw1 hw2
      simp only [if_neg hac, if_true, if_neg hw1, if_neg hw2, hPa]; split_ifs <;> omega
    · rw [hw1]; have := hPo v hv1 hv2
      simp only [if_true, if_neg hv1, if_neg hv2]; split_ifs <;> omega
    · rw [hw1]; have := hPo v hv1 hv2
      simp only [if_neg hac, if_true, if_neg hv1, if_neg hv2, hPa]; split_ifs <;> omega
    · have := hPo v hv1 hv2; have := hPo w hw1 hw2
      simp only [if_neg hv1, if_neg hv2, if_neg hw1, if_neg hw2]
  have r3 : PMClass (B1, o) (Q, o'') := by
    refine (PMClass.of_wEquiv (wEquiv_rot_iter B1 o (k.val + 2))).trans ?_
    refine (Relation.ReflTransGen.single hstep).trans ?_
    rw [hmQ, hML]
    exact PMClass.of_wEquiv ((wEquiv_rot_iter Q o'' (k.val + 2)).symm hQs)
  rw [hB''eq]
  exact r1.trans (r2.trans ((RMClass.of_pmClass r3).trans (rmClass_revSet Q o'' S)))

/-! ### [FN, Cor 19.3] -/

/-- The quiver of a unipotent upper triangular matrix (inverse of `companion`). -/
def gramQuiver (W : Mat n) : Mat n := fun a b => if a < b then -W a b else if b < a then W b a else 0

lemma gramQuiver_isSkew (W : Mat n) : IsSkew (gramQuiver W) := by
  intro a b; unfold gramQuiver
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, not_lt.2 h.le]
  · simp
  · simp [h, not_lt.2 h.le]

lemma companion_gramQuiver {W : Mat n} (hW : IsUnitri W) : companion (gramQuiver W) = W := by
  ext a b; unfold companion gramQuiver
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.ne]
  · simp [hW.diag]
  · simp [h.ne', not_lt.2 h.le, hW.lower a b h]

lemma gramQuiver_companion {M : Mat n} (hM : IsSkew M) : gramQuiver (companion M) = M := by
  ext a b; unfold companion gramQuiver
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h, h.ne]
  · simp; have := hM a a; omega
  · have := hM a b; simp [not_lt.2 h.le, h, h.ne, this]

/-- The quiver of the linearly ordered quiver `(W, o)`. -/
def quiverOfLOQ (p : Mat n × Equiv.Perm (Fin n)) : Mat n := relabel p.2.symm (gramQuiver p.1)

lemma quiverOfLOQ_isSkew (p : Mat n × Equiv.Perm (Fin n)) : IsSkew (quiverOfLOQ p) :=
  fun a b => gramQuiver_isSkew p.1 _ _

lemma companionAt_quiverOfLOQ {p : Mat n × Equiv.Perm (Fin n)} (hW : IsUnitri p.1) :
    companionAt (quiverOfLOQ p) p.2 = p.1 := by
  have : relabel p.2 (relabel p.2.symm (gramQuiver p.1)) = gramQuiver p.1 := by
    have := relabel_symm p.2.symm (gramQuiver p.1); simpa using this
  simp only [companionAt, quiverOfLOQ, this, companion_gramQuiver hW]

lemma quiverOfLOQ_companionAt {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    quiverOfLOQ (companionAt B o, o) = B := by
  simp only [quiverOfLOQ, companionAt]
  rw [gramQuiver_companion (show IsSkew (relabel o B) from fun a b => hB _ _), relabel_symm]

lemma rhoM_companionAt (B : Mat n) (o : Equiv.Perm (Fin n)) (v : Fin n) :
    rhoM (companionAt B o) (o.symm v) = companionAt (revAt v B) o := by
  have : revAt v B = revSet {v} B := by ext x y; simp [revAt, revSet]
  rw [this, companionAt_revSet]
  ext a b
  simp only [rhoM_apply, rhoS, Finset.mem_singleton]
  have e : ∀ x, (x = o.symm v) ↔ (o x = v) := fun x => by
    constructor
    · rintro rfl; simp
    · rintro rfl; simp
  simp only [e]

/-- **[FN, Cor 19.3]** The `B_n^±`-orbit of a COQ `(Q, σ)` consists of all COQs that can be obtained from
`(Q, σ)` by a sequence of proper mutations, reversals and wiggles: for COQs `(B, o)`, `(B', o')`, the
linearly ordered quivers `(U, o)`, `(U', o')` (unipotent companions) lie in one `B_n^±`-orbit iff
`(B', o')` is obtained from `(B, o)` by proper mutations, reversals, wiggles and cyclic shifts.
(Every element of an orbit is of this form: `loqOrbit_isUnitri`, `companionAt_quiverOfLOQ`.) -/
theorem fn_cor_19_3 {B B' : Mat n} (hB : IsSkew B) (hB' : IsSkew B') (o o' : Equiv.Perm (Fin n)) :
    LOQOrbit (companionAt B o, o) (companionAt B' o', o') ↔ RMClass (B, o) (B', o') := by
  constructor
  · intro h
    -- generalize to arbitrary endpoints; unitriangularity propagates along the orbit
    suffices key : ∀ p q : Mat n × Equiv.Perm (Fin n), Relation.EqvGen LOQStep p q →
        (IsUnitri p.1 ↔ IsUnitri q.1) ∧
        (IsUnitri p.1 → RMClass (quiverOfLOQ p, p.2) (quiverOfLOQ q, q.2)) by
      have := (key _ _ h).2 (companion_isUnitri _)
      rwa [quiverOfLOQ_companionAt hB, quiverOfLOQ_companionAt hB'] at this
    intro p q hpq
    induction hpq with
    | rel p q hs =>
      cases hs with
      | sigma W o k k1 hW hk =>
        have hW' := isUnitri_sigmaM hW hk
        refine ⟨⟨fun _ => hW', fun _ => hW⟩, fun _ => ?_⟩
        refine (fn_prop_19_5 (quiverOfLOQ_isSkew _) (quiverOfLOQ_isSkew _) o hk ?_).1
        rw [companionAt_quiverOfLOQ (p := (W, o)) hW,
          companionAt_quiverOfLOQ (p := (sigmaM W k k1, (Equiv.swap k k1).trans o)) hW']
      | rho W o i hW =>
        have hW' := isUnitri_rhoM hW i
        refine ⟨⟨fun _ => hW', fun _ => hW⟩, fun _ => ?_⟩
        have e : quiverOfLOQ (rhoM W i, o) = revAt (o i) (quiverOfLOQ (W, o)) := by
          apply companionAt_inj (quiverOfLOQ_isSkew _) (revAt_isSkew (quiverOfLOQ_isSkew _) _) o
          rw [companionAt_quiverOfLOQ (p := (rhoM W i, o)) hW', ← rhoM_companionAt,
            companionAt_quiverOfLOQ (p := (W, o)) hW]
          simp
        rw [e]
        exact Relation.ReflTransGen.single (RMStep.rev _ o _)
    | refl p => exact ⟨Iff.rfl, fun _ => Relation.ReflTransGen.refl⟩
    | symm p q _ ih =>
      refine ⟨ih.1.symm, fun hq => ?_⟩
      exact (ih.2 (ih.1.2 hq)).symm (quiverOfLOQ_isSkew _)
    | trans p q r _ _ ih1 ih2 =>
      refine ⟨ih1.1.trans ih2.1, fun hp => ?_⟩
      exact (ih1.2 hp).trans (ih2.2 (ih1.1.1 hp))
  · intro h
    suffices key : ∀ q, RMClass (B, o) q → LOQOrbit (companionAt B o, o) (companionAt q.1 q.2, q.2) from
      key _ h
    intro q hq
    induction hq with
    | refl => exact LOQOrbit.refl _
    | tail hpq hs ih =>
      refine ih.trans ?_
      cases hs with
      | pm hs => exact fn_thm_19_1 (RMClass.isSkew hB hpq) (Relation.ReflTransGen.single hs)
      | rev B1 o1 v =>
        have := LOQStep.rho (companionAt B1 o1) o1 (o1.symm v) (companion_isUnitri _)
        rw [rhoM_companionAt] at this
        exact LOQOrbit.of_step this

/-- Unipotent upper triangularity is preserved along `B_n^±`-orbits. -/
lemma loqOrbit_isUnitri {p q : Mat n × Equiv.Perm (Fin n)} (h : LOQOrbit p q) (hp : IsUnitri p.1) :
    IsUnitri q.1 := by
  have key : ∀ p q : Mat n × Equiv.Perm (Fin n), Relation.EqvGen LOQStep p q →
      (IsUnitri p.1 ↔ IsUnitri q.1) := by
    intro p q hpq
    induction hpq with
    | rel p q hs =>
      cases hs with
      | sigma W o k k1 hW hk => exact ⟨fun _ => isUnitri_sigmaM hW hk, fun _ => hW⟩
      | rho W o i hW => exact ⟨fun _ => isUnitri_rhoM hW i, fun _ => hW⟩
    | refl p => exact Iff.rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih1 ih2 => exact ih1.trans ih2
  exact (key p q h).1 hp

end QuiverMutation.COQ2
