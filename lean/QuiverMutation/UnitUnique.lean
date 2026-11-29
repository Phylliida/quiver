import QuiverMutation.SelectLambda
import QuiverMutation.UnitAdmissible

/-!
# Admissible companions are unique up to simultaneous sign changes

* `wsum_even_of_chordless`: a symmetric integer cochain whose sum along every chordless cycle is even has even sum
  along every closed walk (split at repeated vertices and chords, as in `SelectLambda.wsum_eta_cwTgt`).
* `coboundary_mod2`: such a cochain is a coboundary mod 2 (potential along walks from the least vertex of each component).
* `admissible_unique`: two admissible companions `S`, `S'` of `B` satisfy `S' = ε S ε` for some
  `ε : Fin n → {±1}` (Seven's uniqueness, used by the pivot of the one-vertex extension algorithm).
-/

namespace QuiverMutation

open Matrix Sel

variable {n : ℕ}

/-- **Even sums on chordless cycles give even sums on closed walks.** -/
theorem wsum_even_of_chordless {B : Mat n} (hB : IsSkew B) (r : Fin n → Fin n → ℤ)
    (hr : ∀ u v, r u v = r v u)
    (hcyc : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → Even (∑ i, r (w i) (w (finRotate ℓ i)))) :
    ∀ (T : List (Fin n)) (v0 : Fin n), (v0 :: T).IsChain (fun a b => B a b ≠ 0) →
      (T = [] ∨ T.getLast? = some v0) → Even (wsum r (v0 :: T)) := by
  intro T
  induction hT : T.length using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro v0 hch hcl
  rcases T with _ | ⟨t, T⟩
  · simp
  have hl : (t :: T).getLast? = some v0 := by
    rcases hcl with h | h
    · exact absurd h (List.cons_ne_nil _ _)
    · exact h
  have hlast : (t :: T).getLast (List.cons_ne_nil _ _) = v0 := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hl; exact Option.some.inj hl
  obtain ⟨hlink, hchC⟩ := List.isChain_cons_cons.1 hch
  simp only [List.length_cons] at hT
  rcases hd : findDup (t :: T) with _ | ⟨A, M, Z, x⟩
  swap
  · -- a repeated vertex
    have hC := findDup_some hd
    have hlen := congrArg List.length hC
    simp only [List.length_cons, List.length_append] at hlen
    rw [hC] at hch hl ⊢
    have hch' : ((v0 :: A) ++ x :: (M ++ x :: Z)).IsChain (fun a b => B a b ≠ 0) := hch
    rw [List.isChain_split] at hch'
    obtain ⟨hcA, hcM⟩ := hch'
    have hcM' : ((x :: M) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := hcM
    rw [List.isChain_split] at hcM'
    obtain ⟨hcM1, hcZ⟩ := hcM'
    have h1 : Even (wsum r (x :: (M ++ [x]))) :=
      ih (M ++ [x]).length (by simp; omega) (M ++ [x]) rfl x hcM1 (Or.inr (by simp))
    have h2 : Even (wsum r (v0 :: (A ++ x :: Z))) := by
      refine ih (A ++ x :: Z).length (by simp; omega) (A ++ x :: Z) rfl v0 ?_ (Or.inr ?_)
      · have : ((v0 :: A) ++ x :: Z).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcA, hcZ⟩
        exact this
      · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, ← List.cons_append,
          List.getLast?_append_cons]
    have e1 : wsum r (v0 :: (A ++ x :: (M ++ x :: Z))) =
        wsum r ((v0 :: A) ++ [x]) + wsum r ((x :: M) ++ [x]) + wsum r (x :: Z) := by
      rw [show v0 :: (A ++ x :: (M ++ x :: Z)) = (v0 :: A) ++ x :: (M ++ x :: Z) from rfl,
        wsum_split r (v0 :: A) x (M ++ x :: Z),
        show x :: (M ++ x :: Z) = (x :: M) ++ x :: Z from rfl, wsum_split r (x :: M) x Z]; ring
    have e3 : wsum r (v0 :: (A ++ x :: Z)) = wsum r ((v0 :: A) ++ [x]) + wsum r (x :: Z) := by
      rw [show v0 :: (A ++ x :: Z) = (v0 :: A) ++ x :: Z from rfl, wsum_split r (v0 :: A) x Z]
    have e4 : wsum r (x :: (M ++ [x])) = wsum r ((x :: M) ++ [x]) := rfl
    rw [e1]
    rw [e4] at h1; rw [e3] at h2
    have := h1.add h2
    convert this using 1; ring
  · -- no repeated vertex
    have hnd := findDup_none hd
    by_cases hT2 : T.length < 2
    · rcases T with _ | ⟨u, T⟩
      · simp only [List.getLast_singleton] at hlast; subst hlast
        have := hB t t
        exact absurd (show B t t = 0 by omega) hlink
      rcases T with _ | ⟨u2, T⟩
      · simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast; subst hlast
        simp only [wsum_cons_cons, wsum_single, add_zero]
        rw [hr t u]; exact ⟨r u t, by ring⟩
      · simp at hT2
    rcases hc : findChord B (t :: T) with _ | ⟨A, M, Z, a, b⟩
    swap
    · -- a chord
      obtain ⟨hC, hM, hAZ, hab⟩ := findChord_some hc
      have hlen := congrArg List.length hC
      simp only [List.length_cons, List.length_append] at hlen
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
      have h1 : Even (wsum r (a :: (M ++ [b, a]))) := by
        refine ih (M ++ [b, a]).length (by simp; omega) (M ++ [b, a]) rfl a ?_ (Or.inr (by simp))
        have : ((a :: M) ++ b :: [a]).IsChain (fun a b => B a b ≠ 0) := by
          rw [List.isChain_split]; exact ⟨hcM1, List.isChain_pair.2 hba⟩
        exact this
      have h2 : Even (wsum r (v0 :: (A ++ a :: b :: Z))) := by
        refine ih (A ++ a :: b :: Z).length (by simp; omega) (A ++ a :: b :: Z) rfl v0 ?_ (Or.inr ?_)
        · have : ((v0 :: A) ++ a :: b :: Z).IsChain (fun a b => B a b ≠ 0) := by
            rw [List.isChain_split, List.isChain_cons_cons]; exact ⟨hcA, hab, hcZ⟩
          exact this
        · rw [← hl, List.getLast?_append_cons, List.getLast?_append_cons, List.getLast?_cons_cons,
            ← List.cons_append, List.getLast?_append_cons]
      have e1 : wsum r (v0 :: (A ++ a :: (M ++ b :: Z))) =
          wsum r ((v0 :: A) ++ [a]) + wsum r ((a :: M) ++ [b]) + wsum r (b :: Z) := by
        rw [show v0 :: (A ++ a :: (M ++ b :: Z)) = (v0 :: A) ++ a :: (M ++ b :: Z) from rfl,
          wsum_split r (v0 :: A) a (M ++ b :: Z),
          show a :: (M ++ b :: Z) = (a :: M) ++ b :: Z from rfl, wsum_split r (a :: M) b Z]; ring
      have e2 : wsum r (a :: (M ++ [b, a])) = wsum r ((a :: M) ++ [b]) + r b a := by
        rw [show a :: (M ++ [b, a]) = (a :: M) ++ b :: [a] from rfl, wsum_split r (a :: M) b [a]]
        simp
      have e3 : wsum r (v0 :: (A ++ a :: b :: Z)) =
          wsum r ((v0 :: A) ++ [a]) + r a b + wsum r (b :: Z) := by
        rw [show v0 :: (A ++ a :: b :: Z) = (v0 :: A) ++ a :: b :: Z from rfl,
          wsum_split r (v0 :: A) a (b :: Z), wsum_cons_cons]; ring
      rw [e1]
      rw [e2] at h1; rw [e3] at h2
      have h12 := h1.add h2
      have hev : Even (2 * r a b) := even_two_mul _
      have := Int.even_sub.2 (iff_of_true h12 hev)
      convert this using 1; rw [hr b a]; ring
    · -- a chordless cycle
      have hcc := chordless_of_list hB hnd (by omega) hchC (by rw [hlast]; exact hlink)
        (findChord_none hc)
      have hw := hcyc _ _ hcc
      rw [cyc_sum, hlast] at hw
      rw [wsum_cons_cons]
      convert hw using 1; ring

lemma wsum_reverse_symm (f : Fin n → Fin n → ℤ) (hf : ∀ v w, f w v = f v w) :
    ∀ L : List (Fin n), wsum f L.reverse = wsum f L
  | [] => by simp
  | [a] => by simp
  | a :: b :: L => by
    rw [List.reverse_cons, wsum_append_single f a _ (by simp), wsum_reverse_symm f hf (b :: L),
      List.getLast_reverse, List.head_cons, wsum_cons_cons, hf]
    ring

/-- **A coboundary mod 2.** A symmetric cochain with even sums on chordless cycles is `φ u + φ v` mod 2 on every
edge. (`φ v` is the sum along a walk to `v` from the least vertex of its component.) -/
theorem coboundary_mod2 {B : Mat n} (hB : IsSkew B) (r : Fin n → Fin n → ℤ)
    (hr : ∀ u v, r u v = r v u)
    (hcyc : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w → Even (∑ i, r (w i) (w (finRotate ℓ i)))) :
    ∃ φ : Fin n → ℤ, ∀ u v, B u v ≠ 0 → Even (r u v + φ u + φ v) := by
  classical
  set R : Fin n → Fin n → Prop := fun a b => B a b ≠ 0 with hRdef
  have hRs : ∀ a b, B a b ≠ 0 → B b a ≠ 0 := fun a b h => by rw [hB]; exact neg_ne_zero.2 h
  have hne : ∀ u, (Finset.univ.filter fun w => Relation.ReflTransGen R w u).Nonempty :=
    fun u => ⟨u, by simp [Relation.ReflTransGen.refl]⟩
  set root : Fin n → Fin n := fun u => (Finset.univ.filter fun w => Relation.ReflTransGen R w u).min' (hne u)
  have hroot : ∀ u, Relation.ReflTransGen R (root u) u := fun u =>
    (Finset.mem_filter.1 (Finset.min'_mem _ (hne u))).2
  have hmin_congr : ∀ (s t : Finset (Fin n)) (hs : s.Nonempty) (ht : t.Nonempty), s = t → s.min' hs = t.min' ht := by
    rintro s t hs ht rfl; rfl
  have hroot_eq : ∀ u v, B u v ≠ 0 → root v = root u := fun u v huv => by
    refine hmin_congr _ _ _ _ ?_
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.tail (hRs u v huv), fun h => h.tail huv⟩
  have hwalk : ∀ u, ∃ l, (root u :: l).IsChain R ∧ (root u :: l).getLast (List.cons_ne_nil _ _) = u :=
    fun u => List.exists_isChain_cons_of_relationReflTransGen (hroot u)
  choose lw hlw using hwalk
  refine ⟨fun v => wsum r (root v :: lw v), fun u v huv => ?_⟩
  obtain ⟨hcu, hlu⟩ := hlw u
  obtain ⟨hcv, hlv⟩ := hlw v
  have e := hroot_eq u v huv
  show Even (r u v + wsum r (root u :: lw u) + wsum r (root v :: lw v))
  rw [e] at hcv hlv ⊢
  set r0 := root u
  set Pu := r0 :: lw u with hPu
  set Pv := r0 :: lw v with hPv
  have hPvne : Pv ≠ [] := List.cons_ne_nil _ _
  have hrev : Pv.reverse = v :: Pv.dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hPvne]
    rw [List.reverse_append, hlv]; rfl
  -- the closed walk `Pu ++ Pv.reverse` from `r0` back to `r0`
  have hW : Even (wsum r (Pu ++ Pv.reverse)) := by
    have hcons : Pu ++ Pv.reverse = r0 :: (lw u ++ Pv.reverse) := rfl
    rw [hcons]
    refine wsum_even_of_chordless hB r hr hcyc _ r0 ?_ (Or.inr ?_)
    · rw [← hcons, List.isChain_append]
      refine ⟨hcu, ?_, ?_⟩
      · rw [List.isChain_reverse]; exact hcv.imp fun a b h => hRs a b h
      · intro x hx y hy
        rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hx
        rw [hrev, List.head?_cons] at hy
        simp only [Option.mem_def, Option.some.injEq] at hx hy
        rw [← hx, ← hy, hlu]; exact huv
    · have hne : Pv.reverse ≠ [] := by simp [hPv]
      rw [List.getLast?_append_of_ne_nil _ hne, List.getLast?_reverse, hPv, List.head?_cons]
  have hsplit : wsum r (Pu ++ Pv.reverse) = wsum r Pu + r u v + wsum r Pv := by
    rw [hrev, wsum_split, wsum_append_single r v Pu (List.cons_ne_nil _ _), hlu, ← hrev,
      wsum_reverse_symm r (fun a b => hr b a)]
  rw [hsplit] at hW
  rw [show r u v + wsum r Pu + wsum r Pv = wsum r Pu + r u v + wsum r Pv by ring]
  exact hW

/-- The sign-difference cochain of two companions. -/
def sgnDiff (S S' : Mat n) (u v : Fin n) : ℤ :=
  if 0 < S u v then (if 0 < S' u v then 0 else 1) else (if 0 < S' u v then 1 else 0)

lemma sgnDiff_eq (S S' : Mat n) (u v : Fin n) :
    sgnDiff S S' u v = (if 0 < S u v then 1 else 0) + (if 0 < S' u v then 1 else 0) -
      2 * (if 0 < S u v ∧ 0 < S' u v then 1 else 0) := by
  unfold sgnDiff; split_ifs <;> simp_all

/-- **Admissible companions are unique up to simultaneous sign changes.** -/
theorem admissible_unique {S S' B : Mat n} (hB : IsSkew B)
    (hS : Admissible S B) (hS' : Admissible S' B) (hsym : ∀ i j, S i j = S j i)
    (hsym' : ∀ i j, S' i j = S' j i) :
    ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, S' i j = ε i * ε j * S i j := by
  classical
  obtain ⟨hd, habs, hcyc⟩ := hS
  obtain ⟨hd', habs', hcyc'⟩ := hS'
  set r := sgnDiff S S'
  have hr : ∀ u v, r u v = r v u := fun u v => by simp only [r, sgnDiff, hsym u v, hsym' u v]
  have hcycr : ∀ (ℓ : ℕ) (w : Fin ℓ → Fin n), IsChordlessCycle B w →
      Even (∑ i, r (w i) (w (finRotate ℓ i))) := by
    intro ℓ w hw
    set P := Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i))
    set P' := Finset.univ.filter fun i => 0 < S' (w i) (w (finRotate ℓ i))
    set Q := Finset.univ.filter fun i => 0 < S (w i) (w (finRotate ℓ i)) ∧ 0 < S' (w i) (w (finRotate ℓ i))
    have hsum : ∑ i, r (w i) (w (finRotate ℓ i)) = (P.card : ℤ) + P'.card - 2 * Q.card := by
      simp only [r, sgnDiff_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_boole, P, P', Q]
    have hpar : (Odd P.card ↔ Odd P'.card) := by
      rw [hcyc ℓ w hw, hcyc' ℓ w hw]
    rw [hsum]
    have h2 : Even ((2 : ℤ) * Q.card) := even_two_mul _
    refine Int.even_sub.2 (iff_of_true ?_ h2)
    rcases Nat.even_or_odd P.card with he | ho
    · have he' : Even P'.card := by
        rw [← Nat.not_odd_iff_even] at he ⊢; exact fun h => he (hpar.2 h)
      exact (Int.even_coe_nat _ |>.2 he).add (Int.even_coe_nat _ |>.2 he')
    · have ho' : Odd P'.card := hpar.1 ho
      exact (Int.odd_coe_nat _ |>.2 ho).add_odd (Int.odd_coe_nat _ |>.2 ho')
  obtain ⟨φ, hφ⟩ := coboundary_mod2 hB r hr hcycr
  refine ⟨fun i => if Even (φ i) then 1 else -1, fun i => by dsimp only; split_ifs <;> simp, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij; rw [hd, hd']; dsimp only; split_ifs <;> norm_num
  by_cases hB0 : B i j = 0
  · have h1 := habs i j hij; have h2 := habs' i j hij
    rw [hB0, abs_zero] at h1 h2
    rw [abs_eq_zero.1 h1, abs_eq_zero.1 h2]; ring
  -- an edge
  have h1 := habs i j hij; have h2 := habs' i j hij
  have hS0 : S i j ≠ 0 := fun h => hB0 (by rw [h, abs_zero] at h1; exact abs_eq_zero.1 h1.symm)
  have hS0' : S' i j ≠ 0 := fun h => hB0 (by rw [h, abs_zero] at h2; exact abs_eq_zero.1 h2.symm)
  have heq : |S' i j| = |S i j| := by rw [h1, h2]
  have hev := hφ i j hB0
  dsimp only
  have hF1 : ∀ a b : ℤ, (if Even a then (1 : ℤ) else -1) * (if Even b then 1 else -1) =
      if Even (a + b) then 1 else -1 := by
    intro a b
    by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Int.even_add]
  have hodd : ∀ c : ℤ, Even (1 + c) → ¬ Even c := fun c h1 h2 => by
    have := Int.even_sub.2 (iff_of_true h1 h2)
    rw [show 1 + c - c = 1 by ring] at this
    exact Int.not_even_one this
  rw [hF1]
  simp only [r, sgnDiff] at hev
  rcases lt_or_gt_of_ne hS0 with hs | hs <;> rcases lt_or_gt_of_ne hS0' with hs' | hs'
  · rw [if_neg (not_lt.2 hs.le), if_neg (not_lt.2 hs'.le), zero_add] at hev
    rw [if_pos hev]; rw [abs_of_neg hs, abs_of_neg hs'] at heq; linarith
  · rw [if_neg (not_lt.2 hs.le), if_pos hs', add_assoc] at hev
    rw [if_neg (hodd _ hev)]; rw [abs_of_neg hs, abs_of_pos hs'] at heq; linarith
  · rw [if_pos hs, if_neg (not_lt.2 hs'.le), add_assoc] at hev
    rw [if_neg (hodd _ hev)]; rw [abs_of_pos hs, abs_of_neg hs'] at heq; linarith
  · rw [if_pos hs, if_pos hs', zero_add] at hev
    rw [if_pos hev]; rw [abs_of_pos hs, abs_of_pos hs'] at heq; linarith

end QuiverMutation
