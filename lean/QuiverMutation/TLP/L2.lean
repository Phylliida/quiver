import QuiverMutation.TLP.Cyclic

/-!
# Simultaneous properness: Theorem L2 (milestone M3)

[P10-PROOF, "Simultaneous properness (L2)"]. Let `e` be an antisymmetric cochain on the joined pairs
(the signed cut degrees `η` of an order, or of a degree assignment) whose sums around chordless
cycles are the prescribed windings `1, -1, 0` (forward, backward, neither) — `PrescribedWind`.

* **Winding inequality** (`one_le_wsum_wval`): for every nonempty closed walk `C` in the underlying
  simple graph, `2 w(C) + b(C) ≥ 1`, where `w(C)` is the sum of `e` along `C` and `b(C)` counts the
  edges traversed against their arrows. Backtracks have value one; chordless cycles have values
  `2, ℓ - 2, b(C) ≥ 1`; splitting at a repeated vertex adds values, splitting along a chord adds
  values minus one.
* **Acyclic comparison graph** (`extRel_acyclic`): the orientation of the degrees, enlarged by
  `z ≺ x` for every two-path `x → y → z` (with `y` in a chosen set) of total degree one, is acyclic:
  a cycle expands to a closed walk with `2w + b ≤ 0`.
* **Theorem L2** (`tlp_L2`): every TLP order is linearly wiggle equivalent to a tearing of a
  vertex-proper cyclic ordering, lying in the totally proper cyclic class. With M2
  (`tlp_cyclic_totallyProper`) this needs no further hypothesis; `tlp_L2_mutationAcyclic` adds the
  identification of the class for mutation-acyclic `B` ([Ne, Thm 1.1], [FN, Thm 14.3]).
* General forms: `exists_vertexProper` (any order with the prescribed windings and no two successive
  cut arrows), `exists_order_of_prescribed` (a `{0,1}`-degree assignment with the prescribed
  windings comes from an order), `exists_properAt_of_prescribed` (one vertex `k` without two
  successive cut arrows can be made proper by linear wiggles).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### The winding inequality -/

/-- A cochain `e` has the prescribed winding numbers on chordless cycles. -/
def PrescribedWind (B : Mat n) (e : Fin n → Fin n → ℤ) : Prop :=
  ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
    ∑ i, e (w i) (w (finRotate ℓ i)) = if IsFwd B w then 1 else if IsBwd B w then -1 else 0

lemma prescribedWind_eta {B : Mat n} {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o) :
    PrescribedWind B (eta B o) := fun ℓ w hw => hΛ ℓ w hw

/-- The value of one step of a walk: `2 e(v, w) + [the edge is traversed against its arrow]`. -/
def wval (B : Mat n) (e : Fin n → Fin n → ℤ) (v w : Fin n) : ℤ :=
  2 * e v w + if B v w < 0 then 1 else 0

lemma wval_add {B : Mat n} (hB : IsSkew B) {e : Fin n → Fin n → ℤ} (he : ∀ v w, e w v = -e v w)
    {v w : Fin n} (h : B v w ≠ 0) : wval B e v w + wval B e w v = 1 := by
  have e1 := he v w; have s := hB v w
  unfold wval; rw [e1, s]
  split_ifs <;> omega

lemma one_le_sum_wval_chordless {B : Mat n} {e : Fin n → Fin n → ℤ} (hcyc : PrescribedWind B e)
    {ℓ : ℕ} {w : Fin ℓ → Fin n} (hw : IsChordlessCycle B w) :
    1 ≤ ∑ i, wval B e (w i) (w (finRotate ℓ i)) := by
  have hsum : ∑ i, wval B e (w i) (w (finRotate ℓ i)) =
      2 * (∑ i, e (w i) (w (finRotate ℓ i))) +
        ∑ i, (if B (w i) (w (finRotate ℓ i)) < 0 then (1:ℤ) else 0) := by
    unfold wval; rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, hcyc ℓ w hw]
  by_cases hf : IsFwd B w
  · rw [if_pos hf]
    have : ∑ i, (if B (w i) (w (finRotate ℓ i)) < 0 then (1:ℤ) else 0) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [if_neg (by have := hf i; omega)])
    rw [this]; norm_num
  · rw [if_neg hf]
    by_cases hb : IsBwd B w
    · rw [if_pos hb]
      have : ∑ i, (if B (w i) (w (finRotate ℓ i)) < 0 then (1:ℤ) else 0) = ℓ := by
        rw [Finset.sum_congr rfl (fun i _ => if_pos (hb i))]; simp
      rw [this]; have := hw.three; omega
    · rw [if_neg hb]
      obtain ⟨i, hi⟩ : ∃ i, ¬ 0 < B (w i) (w (finRotate ℓ i)) := by
        by_contra hc; push Not at hc; exact hf hc
      have hneg : B (w i) (w (finRotate ℓ i)) < 0 := by have := hw.adj i; omega
      have : (1:ℤ) ≤ ∑ j, (if B (w j) (w (finRotate ℓ j)) < 0 then (1:ℤ) else 0) := by
        calc (1:ℤ) = (if B (w i) (w (finRotate ℓ i)) < 0 then (1:ℤ) else 0) := by rw [if_pos hneg]
          _ ≤ _ := Finset.single_le_sum
              (f := fun j => if B (w j) (w (finRotate ℓ j)) < 0 then (1:ℤ) else 0)
              (fun j _ => by beta_reduce; split_ifs <;> norm_num) (Finset.mem_univ i)
      omega

/-- **Winding inequality** [P10-PROOF, L2]: `2 w(C) + b(C) ≥ 1` for every nonempty closed walk `C`
(`v0 → T → v0`, consecutive vertices joined). -/
theorem one_le_wsum_wval {B : Mat n} (hB : IsSkew B) {e : Fin n → Fin n → ℤ}
    (he : ∀ v w, e w v = -e v w) (hcyc : PrescribedWind B e) :
    ∀ (T : List (Fin n)) (v0 : Fin n), T ≠ [] → (v0 :: T).IsChain (fun a b => B a b ≠ 0) →
      T.getLast? = some v0 → 1 ≤ wsum (wval B e) (v0 :: T) := by
  intro T
  induction hT : T.length using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro v0 hne hch hl
  have hpair : ∀ a b, B a b ≠ 0 → wval B e a b + wval B e b a = 1 :=
    fun a b h => wval_add hB he h
  rcases T with _ | ⟨t, T⟩
  · exact absurd rfl hne
  have hlast : (t :: T).getLast (List.cons_ne_nil _ _) = v0 := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl; exact Option.some.inj hl
  obtain ⟨hlink, hchC⟩ := List.isChain_cons_cons.1 hch
  simp only [List.length_cons] at hT
  by_cases hnd : (t :: T).Nodup
  · rcases T with _ | ⟨u, T⟩
    · simp only [List.getLast_singleton] at hlast; subst hlast
      exfalso; exact hlink (by have := hB t t; omega)
    rcases T with _ | ⟨u2, T⟩
    · simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
      have := hpair u t hlink; simp only [wsum_cons_cons, wsum_single]; linarith
    by_cases hchord : ∃ A M Z : List (Fin n), ∃ a b : Fin n,
        t :: u :: u2 :: T = A ++ a :: (M ++ b :: Z) ∧ M ≠ [] ∧ (A ≠ [] ∨ Z ≠ []) ∧ B a b ≠ 0
    · obtain ⟨A, M, Z, a, b, hC, hM, hAZ, hab⟩ := hchord
      have hlen := congrArg List.length hC
      simp only [List.length_cons, List.length_append] at hlen hT
      have hMpos : 1 ≤ M.length := List.length_pos_iff.2 hM
      have hAZpos : 1 ≤ A.length + Z.length := by
        rcases hAZ with h | h
        · have := List.length_pos_iff.2 h; omega
        · have := List.length_pos_iff.2 h; omega
      rw [hC] at hch hl ⊢
      have hch' : ((v0 :: A) ++ a :: ((a :: M).tail ++ b :: Z)).IsChain
          (fun a b => B a b ≠ 0) := hch
      rw [List.isChain_split] at hch'
      obtain ⟨hcA, hcM⟩ := hch'
      have hcM' : ((a :: M) ++ b :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
      rw [List.isChain_split] at hcM'
      obtain ⟨hcM1, hcZ⟩ := hcM'
      have hba : B b a ≠ 0 := by rw [hB]; exact neg_ne_zero.2 hab
      have h1 : 1 ≤ wsum (wval B e) (a :: (M ++ [b, a])) := by
        refine ih (M ++ [b, a]).length (by simp; omega) (M ++ [b, a]) rfl a (by simp) ?_
          (by simp)
        have : ((a :: M) ++ b :: [a]).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcM1, List.isChain_pair.2 hba⟩
        exact this
      have h2 : 1 ≤ wsum (wval B e) (v0 :: (A ++ a :: b :: Z)) := by
        refine ih (A ++ a :: b :: Z).length (by simp; omega) (A ++ a :: b :: Z) rfl v0 (by simp)
          ?_ ?_
        · have : ((v0 :: A) ++ a :: b :: Z).IsChain (fun a b => B a b ≠ 0) := by
            rw [List.isChain_split, List.isChain_cons_cons]; exact ⟨hcA, hab, hcZ⟩
          exact this
        · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, List.getLast?_cons_cons,
            ← List.cons_append, List.getLast?_append_cons]
      have e1 : wsum (wval B e) (v0 :: (A ++ a :: (M ++ b :: Z))) =
          wsum (wval B e) ((v0 :: A) ++ [a]) + wsum (wval B e) ((a :: M) ++ [b]) +
            wsum (wval B e) (b :: Z) := by
        rw [show v0 :: (A ++ a :: (M ++ b :: Z)) = (v0 :: A) ++ a :: (M ++ b :: Z) from rfl,
          wsum_split (wval B e) (v0 :: A) a (M ++ b :: Z),
          show a :: (M ++ b :: Z) = (a :: M) ++ b :: Z from rfl,
          wsum_split (wval B e) (a :: M) b Z]; ring
      have e2 : wsum (wval B e) (a :: (M ++ [b, a])) =
          wsum (wval B e) ((a :: M) ++ [b]) + wval B e b a := by
        rw [show a :: (M ++ [b, a]) = (a :: M) ++ b :: [a] from rfl,
          wsum_split (wval B e) (a :: M) b [a]]
        simp
      have e3 : wsum (wval B e) (v0 :: (A ++ a :: b :: Z)) =
          wsum (wval B e) ((v0 :: A) ++ [a]) + wval B e a b + wsum (wval B e) (b :: Z) := by
        rw [show v0 :: (A ++ a :: b :: Z) = (v0 :: A) ++ a :: b :: Z from rfl,
          wsum_split (wval B e) (v0 :: A) a (b :: Z), wsum_cons_cons]; ring
      rw [e1]; rw [e2] at h1; rw [e3] at h2; have := hpair a b hab; linarith
    · have hcc := chordless_of_list hB hnd (by simp) hchC (by rw [hlast]; exact hlink) hchord
      have := one_le_sum_wval_chordless hcyc hcc
      rw [cyc_sum, hlast] at this
      rw [wsum_cons_cons]; linarith
  · obtain ⟨A, M, Z, x, hC⟩ := dup_decomp hnd
    have hlen := congrArg List.length hC
    simp only [List.length_cons, List.length_append] at hlen
    rw [hC] at hch hl ⊢
    have hch' : ((v0 :: A) ++ x :: (M ++ x :: Z)).IsChain (fun a b => B a b ≠ 0) := hch
    rw [List.isChain_split] at hch'
    obtain ⟨hcA, hcM⟩ := hch'
    have hcM' : ((x :: M) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
    rw [List.isChain_split] at hcM'
    obtain ⟨hcM1, hcZ⟩ := hcM'
    have h1 : 1 ≤ wsum (wval B e) (x :: (M ++ [x])) :=
      ih (M ++ [x]).length (by simp; omega) (M ++ [x]) rfl x (by simp) hcM1 (by simp)
    have h2 : 1 ≤ wsum (wval B e) (v0 :: (A ++ x :: Z)) := by
      refine ih (A ++ x :: Z).length (by simp; omega) (A ++ x :: Z) rfl v0 (by simp) ?_ ?_
      · have : ((v0 :: A) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcA, hcZ⟩
        exact this
      · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, ← List.cons_append,
          List.getLast?_append_cons]
    have e1 : wsum (wval B e) (v0 :: (A ++ x :: (M ++ x :: Z))) =
        wsum (wval B e) ((v0 :: A) ++ [x]) + wsum (wval B e) ((x :: M) ++ [x]) +
          wsum (wval B e) (x :: Z) := by
      rw [show v0 :: (A ++ x :: (M ++ x :: Z)) = (v0 :: A) ++ x :: (M ++ x :: Z) from rfl,
        wsum_split (wval B e) (v0 :: A) x (M ++ x :: Z),
        show x :: (M ++ x :: Z) = (x :: M) ++ x :: Z from rfl, wsum_split (wval B e) (x :: M) x Z]
      ring
    have e3 : wsum (wval B e) (v0 :: (A ++ x :: Z)) =
        wsum (wval B e) ((v0 :: A) ++ [x]) + wsum (wval B e) (x :: Z) := by
      rw [show v0 :: (A ++ x :: Z) = (v0 :: A) ++ x :: Z from rfl,
        wsum_split (wval B e) (v0 :: A) x Z]
    rw [e1]; rw [e3] at h2
    have : wsum (wval B e) (x :: (M ++ [x])) = wsum (wval B e) ((x :: M) ++ [x]) := rfl
    linarith

/-! ### The enlarged comparison graph -/

/-- Comparisons added for two-paths `x → y → z` through `y ∈ P` of total degree one: `z ≺ x`. -/
def addCmp (B : Mat n) (e : Fin n → Fin n → ℤ) (P : Fin n → Prop) (u v : Fin n) : Prop :=
  ∃ y, P y ∧ 0 < B v y ∧ 0 < B y u ∧ e v y + e y u = 1

/-- The orientation of the degrees `e`, enlarged by `addCmp`. -/
def extRel (B : Mat n) (e : Fin n → Fin n → ℤ) (P : Fin n → Prop) (u v : Fin n) : Prop :=
  degOrient B e u v ∨ addCmp B e P u v

lemma walk_snoc {B : Mat n} {f : Fin n → Fin n → ℤ} {u v w : Fin n} {Y : List (Fin n)}
    (hl : (u :: Y).getLast (List.cons_ne_nil _ _) = v)
    (hc : (u :: Y).IsChain (fun a b => B a b ≠ 0)) (hvw : B v w ≠ 0) :
    (u :: (Y ++ [w])).getLast (List.cons_ne_nil _ _) = w ∧
      (u :: (Y ++ [w])).IsChain (fun a b => B a b ≠ 0) ∧
      wsum f (u :: (Y ++ [w])) = wsum f (u :: Y) + f v w := by
  have e0 : u :: (Y ++ [w]) = (u :: Y) ++ [w] := rfl
  refine ⟨by simp, ?_, ?_⟩
  · rw [e0, List.isChain_append]
    refine ⟨hc, List.isChain_singleton _, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), hl, Option.mem_some_iff] at hx
    simp only [List.head?_cons, Option.mem_some_iff] at hy
    rw [← hx, ← hy]; exact hvw
  · rw [e0, wsum_append_single f w (u :: Y) (List.cons_ne_nil _ _), hl]

/-- A path of the enlarged comparison graph expands to a walk with `2w + b ≤ 0`. -/
lemma walk_of_transGen {B : Mat n} (hB : IsSkew B) {e : Fin n → Fin n → ℤ}
    (he : ∀ v w, e w v = -e v w) {P : Fin n → Prop} {u : Fin n} :
    ∀ {v}, Relation.TransGen (extRel B e P) u v → ∃ Y : List (Fin n), Y ≠ [] ∧
      (u :: Y).getLast (List.cons_ne_nil _ _) = v ∧ (u :: Y).IsChain (fun a b => B a b ≠ 0) ∧
      wsum (wval B e) (u :: Y) ≤ 0 := by
  -- one step from the end `v` of a walk
  have step : ∀ {v w : Fin n} {Y : List (Fin n)},
      (u :: Y).getLast (List.cons_ne_nil _ _) = v → (u :: Y).IsChain (fun a b => B a b ≠ 0) →
      extRel B e P v w → ∃ Y' : List (Fin n), Y' ≠ [] ∧
        (u :: Y').getLast (List.cons_ne_nil _ _) = w ∧
        (u :: Y').IsChain (fun a b => B a b ≠ 0) ∧
        wsum (wval B e) (u :: Y') ≤ wsum (wval B e) (u :: Y) := by
    intro v w Y hl hc hr
    rcases hr with (⟨hp, h0⟩ | ⟨hp, h1⟩) | ⟨y, -, hwy, hyv, hsum⟩
    · obtain ⟨a1, a2, a3⟩ := walk_snoc (f := wval B e) hl hc hp.ne'
      have hv : wval B e v w = 0 := by unfold wval; rw [h0, if_neg (by omega)]; ring
      exact ⟨Y ++ [w], by simp, a1, a2, by rw [a3, hv]; omega⟩
    · have s := hB w v
      have hvw : B v w ≠ 0 := by omega
      obtain ⟨a1, a2, a3⟩ := walk_snoc (f := wval B e) hl hc hvw
      have hv : wval B e v w = -1 := by
        unfold wval; rw [he w v, h1, if_pos (by omega)]; ring
      exact ⟨Y ++ [w], by simp, a1, a2, by rw [a3, hv]; omega⟩
    · have s1 := hB y v; have s2 := hB w y
      have hvy' : B v y ≠ 0 := by omega
      have hyw' : B y w ≠ 0 := by omega
      obtain ⟨a1, a2, a3⟩ := walk_snoc (f := wval B e) hl hc hvy'
      obtain ⟨b1, b2, b3⟩ := walk_snoc (f := wval B e) a1 a2 hyw'
      have hv1 : wval B e v y = -2 * e y v + 1 := by
        unfold wval; rw [he y v, if_pos (by omega)]; ring
      have hv2 : wval B e y w = -2 * e w y + 1 := by
        unfold wval; rw [he w y, if_pos (by omega)]; ring
      exact ⟨Y ++ [y] ++ [w], by simp, b1, b2, by rw [b3, a3, hv1, hv2]; linarith⟩
  intro v h
  induction h with
  | single hr =>
    obtain ⟨Y', h1, h2, h3, h4⟩ := step (Y := []) rfl (List.isChain_singleton u) hr
    exact ⟨Y', h1, h2, h3, by simpa using h4⟩
  | tail _ hr ih =>
    obtain ⟨Y, h1, h2, h3, h4⟩ := ih
    obtain ⟨Y', h1', h2', h3', h4'⟩ := step h2 h3 hr
    exact ⟨Y', h1', h2', h3', le_trans h4' h4⟩

/-- **The enlarged comparison graph is acyclic** [P10-PROOF, L2]. -/
theorem extRel_acyclic {B : Mat n} (hB : IsSkew B) {e : Fin n → Fin n → ℤ}
    (he : ∀ v w, e w v = -e v w) (hcyc : PrescribedWind B e) (P : Fin n → Prop) (u : Fin n) :
    ¬ Relation.TransGen (extRel B e P) u u := by
  intro h
  obtain ⟨Y, hY, hl, hc, hs⟩ := walk_of_transGen hB he h
  rw [List.getLast_cons hY] at hl
  have := one_le_wsum_wval hB he hcyc Y u hY hc
    (by rw [List.getLast?_eq_some_getLast hY, hl])
  omega

/-! ### Consequences -/

/-- In an order, the orientation of its own degrees is the orientation of the order. -/
lemma degOrient_eta_of_lt {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} {a b : Fin n}
    (hab : B a b ≠ 0) (hlt : opos o a < opos o b) : degOrient B (eta B o) a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hba : 0 < B b a := by rw [hB a b]; omega
    right; refine ⟨hba, ?_⟩
    rw [eta_eq_cutDeg hba, cutDeg_eq_one_iff]; exact hlt
  · left; refine ⟨h, ?_⟩
    rw [eta_eq_cutDeg h, cutDeg_eq_zero_iff (ne_of_pos hB h)]; exact hlt

/-- **Simultaneous properness** [P10-PROOF, L2, last paragraph]: an order with the prescribed
windings in which no vertex of `P` has two successive cut arrows `x → y → z` is linearly wiggle
equivalent to an order in which every vertex of `P` is proper (no wiggles needed). -/
theorem exists_properOn {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    (P : Fin n → Prop)
    (hcut : ∀ x y z, P y → 0 < B x y → 0 < B y z → ¬ (cutDeg o x y = 1 ∧ cutDeg o y z = 1)) :
    ∃ o', LWEquiv B o o' ∧ ∀ k, P k → IsProperAt B o' k := by
  obtain ⟨o', ho'⟩ := exists_linExt
    (extRel_acyclic hB (fun v w => eta_anti hB o v w) (prescribedWind_eta hΛ) P)
  have key : ∀ a b, B a b ≠ 0 → opos o a < opos o b → opos o' a < opos o' b :=
    fun a b hab hlt => ho' a b (Or.inl (degOrient_eta_of_lt hB hab hlt))
  refine ⟨o', ?_, fun y hy x z hx hz => ?_⟩
  · rw [lwEquiv_iff_sameOr hB]
    intro v w hvw
    have hne := ne_of_joined hB hvw
    have e1 := opos_injective' o hne; have e2 := opos_injective' o' hne
    have hwv : B w v ≠ 0 := by rw [hB v w]; exact neg_ne_zero.2 hvw
    constructor
    · exact key v w hvw
    · intro h; by_contra hc; have := key w v hwv (by omega); omega
  · -- `x → y → z`
    have hxy : B x y ≠ 0 := hx.ne'
    have hyz : B y z ≠ 0 := hz.ne'
    have hyx : B y x ≠ 0 := by rw [hB x y]; exact neg_ne_zero.2 hxy
    have hzy : B z y ≠ 0 := by rw [hB y z]; exact neg_ne_zero.2 hyz
    have hnc := hcut x y z hy hx hz
    have d1 := cutDeg_mem o x y; have d2 := cutDeg_mem o y z
    have add : cutDeg o x y + cutDeg o y z = 1 → opos o' z < opos o' x := fun h1 =>
      ho' z x (Or.inr ⟨y, hy, hx, hz, by rw [eta_eq_cutDeg hx, eta_eq_cutDeg hz]; exact h1⟩)
    unfold CycOrd
    rcases d1 with d1 | d1 <;> rcases d2 with d2 | d2
    · have a1 := key x y hxy ((cutDeg_eq_zero_iff (ne_of_pos hB hx)).1 d1)
      have a2 := key y z hyz ((cutDeg_eq_zero_iff (ne_of_pos hB hz)).1 d2)
      left; exact ⟨a1, a2⟩
    · have a1 := key x y hxy ((cutDeg_eq_zero_iff (ne_of_pos hB hx)).1 d1)
      have a2 := key z y hzy (cutDeg_eq_one_iff.1 d2)
      have a3 := add (by rw [d1, d2]; norm_num)
      right; right; exact ⟨a3, a1⟩
    · have a1 := key y x hyx (cutDeg_eq_one_iff.1 d1)
      have a2 := key y z hyz ((cutDeg_eq_zero_iff (ne_of_pos hB hz)).1 d2)
      have a3 := add (by rw [d1, d2]; norm_num)
      right; left; exact ⟨a2, a3⟩
    · exact absurd ⟨d1, d2⟩ hnc

/-- An order with the prescribed windings is vertex-proper after linear wiggles iff it has no two
successive cut arrows ([P10-PROOF, L2]). -/
theorem exists_vertexProper {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o)
    (hcut : ∀ x y z, 0 < B x y → 0 < B y z → ¬ (cutDeg o x y = 1 ∧ cutDeg o y z = 1)) :
    ∃ o', LWEquiv B o o' ∧ ∀ k, IsProperAt B o' k := by
  obtain ⟨o', h1, h2⟩ := exists_properOn hB hΛ (fun _ => True)
    (fun x y z _ hx hz => hcut x y z hx hz)
  exact ⟨o', h1, fun k => h2 k trivial⟩

/-- **Linear properness in the totally proper class** [P10-PROOF, difference-inequality section]:
for an order with the prescribed windings, `k` can be made proper by linear wiggles iff no path
`a → k → b` has both arrows cut. -/
theorem properAt_iff_not_cut_cut {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o) (k : Fin n) :
    (∃ o', LWEquiv B o o' ∧ IsProperAt B o' k) ↔
      ∀ a b, 0 < B a k → 0 < B k b → ¬ (cutDeg o a k = 1 ∧ cutDeg o k b = 1) := by
  constructor
  · rintro ⟨o', ho', hp⟩ a b ha hb ⟨h1, h2⟩
    have hd := (lwEquiv_iff_cutDeg hB).1 ho'
    rw [hd a k ha, cutDeg_eq_one_iff] at h1
    rw [hd k b hb, cutDeg_eq_one_iff] at h2
    rcases (isProperAt_iff_plusAt_or_minusAt hB o' k).1 hp with hp | hp
    · exact absurd (hp b hb).1 (by omega)
    · exact absurd (hp a ha).1 (by omega)
  · intro h
    obtain ⟨o', h1, h2⟩ := exists_properOn hB hΛ (· = k)
      (fun x y z hy hx hz => by subst hy; exact h x z hx hz)
    exact ⟨o', h1, h2 k rfl⟩

/-- For an order with the prescribed windings, linear properness is the absence of two successive
cut arrows. -/
theorem linProper_iff_not_cut_cut {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hΛ : InLambda B o) :
    LinProper B o ↔
      ∀ x y z, 0 < B x y → 0 < B y z → ¬ (cutDeg o x y = 1 ∧ cutDeg o y z = 1) := by
  constructor
  · intro h x y z hx hz; exact h.not_cut_cut hB y hx hz
  · intro h k; exact (properAt_iff_not_cut_cut hB hΛ k).2 (fun a b ha hb => h a k b ha hb)

/-- The signed cochain of a degree assignment `d` on the arrows. -/
def sdeg (B : Mat n) (d : Fin n → Fin n → ℤ) (v w : Fin n) : ℤ :=
  if 0 < B v w then d v w else if B v w < 0 then -d w v else 0

lemma sdeg_anti {B : Mat n} (hB : IsSkew B) (d : Fin n → Fin n → ℤ) (v w : Fin n) :
    sdeg B d w v = -sdeg B d v w := by
  have s := hB v w
  unfold sdeg; rw [s]; split_ifs <;> omega

lemma sdeg_of_pos {B : Mat n} {d : Fin n → Fin n → ℤ} {v w : Fin n} (h : 0 < B v w) :
    sdeg B d v w = d v w := by
  unfold sdeg; rw [if_pos h]

/-- The signed cochain of the cut degrees of an order is its wrap cochain `η`. -/
lemma sdeg_cutDeg {B : Mat n} (hB : IsSkew B) (o : Equiv.Perm (Fin n)) :
    sdeg B (cutDeg o) = eta B o := by
  funext v w
  unfold sdeg eta cutDeg
  have s := hB v w
  split_ifs <;> omega

/-- **Realizability** [P10-PROOF, difference-inequality section]: a `{0,1}`-degree assignment on
the arrows with the prescribed chordless windings is the cut degree assignment of a linear order
(its comparison graph is acyclic by the winding inequality). -/
theorem exists_order_of_prescribed {B : Mat n} (hB : IsSkew B) (d : Fin n → Fin n → ℤ)
    (hd : ∀ i j, 0 < B i j → d i j = 0 ∨ d i j = 1) (hcyc : PrescribedWind B (sdeg B d)) :
    ∃ o : Equiv.Perm (Fin n), ∀ i j, 0 < B i j → cutDeg o i j = d i j := by
  refine exists_order_of_cutDeg d hd (fun i h => ?_)
  apply extRel_acyclic hB (sdeg_anti hB d) hcyc (fun _ => False) i
  refine h.mono (fun u v huv => Or.inl ?_)
  rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨h1, by rw [sdeg_of_pos h1]; exact h2⟩
  · right; exact ⟨h1, by rw [sdeg_of_pos h1]; exact h2⟩

/-! ### Theorem L2 -/

/-- **Theorem L2** [P10-TLP-ORDERS §3; P10-PROOF, "Simultaneous properness"]: every TLP order is
linearly wiggle equivalent to an order `o'` that is a tearing of a vertex-proper cyclic ordering
(every vertex is proper in `o'` itself, without wiggles) lying in the totally proper cyclic class. -/
theorem tlp_L2 {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (h : TLP B o) :
    ∃ o', LWEquiv B o o' ∧ (∀ k, IsProperAt B o' k) ∧ TotallyProper B o' := by
  obtain ⟨o', h1, h2⟩ := exists_vertexProper hB (tlp_inLambda hB h)
    (fun x y z hx hz => h.1.not_cut_cut hB y hx hz)
  exact ⟨o', h1, h2, tlp_cyclic_totallyProper hB ((tlp_congr hB h1).1 h)⟩

/-- **Theorem L2 for mutation-acyclic matrices** [P10-TLP-ORDERS §3], with the totally proper
cyclic class named: `B` has a totally proper cyclic ordering `σ` ([Ne, Thm 1.1]), and every TLP
class contains a tearing of a vertex-proper cyclic ordering wiggle equivalent to `σ`. -/
theorem tlp_L2_mutationAcyclic {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {o : Equiv.Perm (Fin n)} (h : TLP B o) :
    ∃ σ, TotallyProper B σ ∧
      ∃ o', LWEquiv B o o' ∧ (∀ k, IsProperAt B o' k) ∧ WEquiv B o' σ := by
  obtain ⟨σ, hσ⟩ := neville_thm_1_1 hB hMA
  obtain ⟨o', h1, h2, h3⟩ := tlp_L2 hB h
  exact ⟨σ, hσ, o', h1, h2, fn_thm_14_3 hB h3 hσ⟩

end QuiverMutation.TLP
