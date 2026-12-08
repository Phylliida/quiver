import QuiverMutation.FiniteType.DynkinPD
import QuiverMutation.FiniteType.Graph
import QuiverMutation.FiniteType.Connect
import QuiverMutation.UnitGlue

/-!
# The source game makes a 2-finite quiver acyclic (FZFT, milestone M5)

Setting: `B` skew-symmetric and 2-finite, `v` a vertex, `H` the other vertices, `B` acyclic on `H` (a
ranking `r`) with positive definite Cartan form on `H`. Write `z_i = b_vi`.

**Round.** Take `p ∈ H` with `z_p > 0` of minimal rank. Its strict `H`-ancestors have `z ≤ 0`, hence `z = 0`
(otherwise `UnitBlockCycle.ancestor_cycle` produces a non-oriented chordless cycle, impossible in a 2-finite
quiver, `TwoFinite.chordless_oriented`). Mutate them one at a time, always at an ancestor of minimal rank (a
source of `H`); this does not change `z` and the ancestors only shrink (`anc_of_mutate_source`). Then `p` is a
source of `H`; mutate it. All moves are legal moves of the library's source game (`UnitAlgo.ValidRun`), and
exactly one has `z > 0`.

**Termination.** `UnitAlgo.posCount_le`: a legal run has at most `n³` moves with `z > 0` when `cartan` is
positive definite on `H`. So after finitely many rounds no `z_i` is positive: `v` is a sink and the quiver is
acyclic (`source_game`). Source mutations keep the weights `|b_ij|` on `H` (`mutate_source_abs`).
-/

namespace QuiverMutation

namespace FiniteType

open Matrix UnitAlgo

variable {n : ℕ}

/-! ### Strict ancestors -/

/-- `q` is a strict `H`-ancestor of `p`: a directed path of positive length inside `H` from `q` to `p`. -/
def IsAnc (M : Mat n) (H : Fin n → Prop) (q p : Fin n) : Prop :=
  ∃ k f, IsPathIn M H f k ∧ 0 < k ∧ f 0 = q ∧ f k = p

/-- Mutation at a source `k` of `H`: entries between other vertices of `H` are unchanged. -/
lemma mutate_source_H {M : Mat n} (hM : IsSkew M) {H : Fin n → Prop} {k : Fin n} (hsrc : ∀ j, H j → 0 ≤ M k j)
    {x y : Fin n} (hx : H x) (hy : H y) (hxk : x ≠ k) (hyk : y ≠ k) : mutate k M x y = M x y := by
  apply mutate_apply_of_same hM hxk hyk
  exact Or.inl ⟨hsrc x hx, hsrc y hy⟩

/-- **Ancestors shrink** under a mutation at a source `k ≠ p` of `H`. -/
lemma anc_of_mutate_source {M : Mat n} (hM : IsSkew M) {H : Fin n → Prop} {k : Fin n}
    (hsrc : ∀ j, H j → 0 ≤ M k j) {q p : Fin n} (hpk : p ≠ k) (h : IsAnc (mutate k M) H q p) :
    IsAnc M H q p ∧ q ≠ k := by
  obtain ⟨K, f, hf, hK, hf0, hfK⟩ := h
  -- the path never visits `k`
  have havoid : ∀ i ≤ K, f i ≠ k := by
    intro i hi he
    rcases lt_or_eq_of_le hi with hlt | heq
    · have h1 := hf.2 i hlt
      rw [he, mutate_apply_k_left] at h1
      have := hsrc (f (i + 1)) (hf.1 (i + 1) (by omega))
      omega
    · rw [heq, hfK] at he; exact hpk he
  refine ⟨⟨K, f, ⟨hf.1, fun i hi => ?_⟩, hK, hf0, hfK⟩, fun e => havoid 0 (by omega) (hf0.trans e)⟩
  have := hf.2 i hi
  rwa [mutate_source_H hM hsrc (hf.1 i (by omega)) (hf.1 (i + 1) (by omega)) (havoid i (by omega))
    (havoid (i + 1) (by omega))] at this

/-- In a 2-finite quiver, strict ancestors of a vertex `p` with `z_p > 0` have `z = 0` once they have
`z ≤ 0`. -/
lemma anc_zero {M : Mat n} (hM : IsSkew M) (h2 : TwoFinite M) {H : Fin n → Prop} {v p : Fin n} (hv : ¬ H v)
    {r : Fin n → ℕ} (hr : RankOn M H r) (hzp : 0 < M v p) {q : Fin n} (hq : IsAnc M H q p) : M v q = 0 := by
  by_contra hne
  obtain ⟨K, f, hf, hK, hf0, hfK⟩ := hq
  obtain ⟨ℓ, w, hw, hno, -⟩ := ancestor_cycle hM hv r hr hzp ⟨K, f, hf, hK, hfK, by rw [hf0]; exact hne⟩
  exact hno (h2.chordless_oriented hM hw)

/-! ### One round -/

section Round

variable {B : Mat n} (hB : IsSkew B) (h2 : TwoFinite B) {H : Finset (Fin n)} {v : Fin n} (hvH : v ∉ H)
include hB h2 hvH

omit hB h2 hvH in
lemma isAnc_mem {M : Mat n} {q p : Fin n} (h : IsAnc M (· ∈ H) q p) : q ∈ H := by
  obtain ⟨K, f, hf, -, hf0, -⟩ := h; rw [← hf0]; exact hf.1 0 (Nat.zero_le _)

omit h2 in
open Classical in
/-- **Clearing the ancestors of `p`, then firing `p`.** -/
lemma clear_round : ∀ (N : ℕ) (ms : List (Fin n)), ValidRun H v B ms →
    ∀ (r : Fin n → ℕ), RankOn (mutateSeq ms B) (· ∈ H) r → ∀ (p : Fin n), p ∈ H →
    0 < mutateSeq ms B v p → (∀ q, IsAnc (mutateSeq ms B) (· ∈ H) q p → mutateSeq ms B v q = 0) →
    (Finset.univ.filter fun q => IsAnc (mutateSeq ms B) (· ∈ H) q p).card ≤ N →
    ∃ ms', ValidRun H v B (ms ++ ms') ∧ posCount v B (ms ++ ms') = posCount v B ms + 1 ∧
      ∃ r', RankOn (mutateSeq (ms ++ ms') B) (· ∈ H) r' := by
  classical
  intro N
  induction N with
  | zero =>
    intro ms hms r hr p hp hzp hanc hcard
    set M := mutateSeq ms B with hMdef
    have hMs : IsSkew M := mutateSeq_isSkew ms hB
    have hempty : ∀ q, ¬ IsAnc M (· ∈ H) q p := fun q hq => by
      have : q ∈ Finset.univ.filter fun q => IsAnc M (· ∈ H) q p := by simp [hq]
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)] at this; simp at this
    -- `p` is a source of `H`
    have hsrc : ∀ j ∈ H, 0 ≤ M p j := fun j hj => by
      by_contra hneg; push Not at hneg
      apply hempty j
      refine ⟨1, fun i => if i = 0 then j else p, ⟨fun i hi => ?_, fun i hi => ?_⟩, one_pos, rfl, rfl⟩
      · by_cases h0 : i = 0
        · simp [h0, hj]
        · simp [h0, hp]
      · have : i = 0 := by omega
        subst this; simp; rw [hMs]; omega
    have hok : StepOK H v M p := ⟨hp, hsrc, hzp.le⟩
    refine ⟨[p], validRun_snoc hms hok, by rw [posCount_snoc, if_pos hzp], ?_⟩
    obtain ⟨r', hr'⟩ := rank_mutate_source hMs hr (k := p) (fun j hj => by
      have := hsrc j hj; rw [hMs]; omega)
    exact ⟨r', by rw [mutateSeq_append]; exact hr'⟩
  | succ N ih =>
    intro ms hms r hr p hp hzp hanc hcard
    set M := mutateSeq ms B with hMdef
    have hMs : IsSkew M := mutateSeq_isSkew ms hB
    by_cases hne : (Finset.univ.filter fun q => IsAnc M (· ∈ H) q p).Nonempty
    swap
    · exact ih ms hms r hr p hp hzp hanc (by rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp)
    -- an ancestor `q` of minimal rank is a source of `H`
    obtain ⟨q, hqA, hqmin⟩ := Finset.exists_min_image _ r hne
    have hq : IsAnc M (· ∈ H) q p := (Finset.mem_filter.1 hqA).2
    have hqH : q ∈ H := isAnc_mem hq
    have hqp : q ≠ p := by
      intro e
      obtain ⟨K, f, hf, hK, hf0, hfK⟩ := hq
      have := hf.rank_lt (r := r) (fun a b ha hb hab => hr a b ha hb hab) hK le_rfl
      rw [hf0, hfK, e] at this; omega
    have hsrc : ∀ j ∈ H, 0 ≤ M q j := fun j hj => by
      by_contra hneg; push Not at hneg
      have hjq : 0 < M j q := by rw [hMs]; omega
      obtain ⟨K, f, hf, hK, hf0, hfK⟩ := hq
      have hjA : IsAnc M (· ∈ H) j p := by
        refine ⟨K + 1, fun i => if i = 0 then j else f (i - 1), ⟨fun i hi => ?_, fun i hi => ?_⟩,
          by omega, rfl, by simp [hfK]⟩
        · by_cases h0 : i = 0
          · simp [h0, hj]
          · simp only [h0, if_false]; exact hf.1 _ (by omega)
        · by_cases h0 : i = 0
          · subst h0; simp only [if_true, show (0 + 1 = 0) = False by simp, if_false, Nat.sub_self]
            rw [hf0]; exact hjq
          · simp only [h0, if_false, show (i + 1 = 0) = False by simp, show i + 1 - 1 = i - 1 + 1 by omega]
            exact hf.2 _ (by omega)
      have := hqmin j (by simp [hjA])
      have := hr j q hj hqH hjq
      omega
    have hzq : M v q = 0 := hanc q hq
    have hok : StepOK H v M q := ⟨hqH, hsrc, hzq.ge⟩
    have hms' : ValidRun H v B (ms ++ [q]) := validRun_snoc hms hok
    set M' := mutateSeq (ms ++ [q]) B with hM'def
    have hM' : M' = mutate q M := by rw [hM'def, mutateSeq_append]; rfl
    have hsrc' : ∀ j, j ∈ H → 0 ≤ M q j := hsrc
    -- `z` does not change
    have hvq : v ≠ q := fun e => hvH (e ▸ hqH)
    have hz : ∀ j, M' v j = M v j := fun j => by
      rw [hM']
      by_cases hjq : j = q
      · subst hjq; rw [mutate_apply_k_right, hzq, neg_zero]
      · unfold mutate; rw [if_neg (by rintro (h | h) <;> contradiction), hzq]; simp [pos]
    obtain ⟨r', hr'⟩ := rank_mutate_source hMs hr (k := q) (fun j hj => by
      have := hsrc j hj; rw [hMs]; omega)
    have hrM : RankOn M' (· ∈ H) r' := by rw [hM']; exact hr'
    have hanc' : ∀ q', IsAnc M' (· ∈ H) q' p → IsAnc M (· ∈ H) q' p ∧ q' ≠ q := fun q' h => by
      rw [hM'] at h; exact anc_of_mutate_source hMs hsrc' (fun e => hqp e.symm) h
    have hsub : (Finset.univ.filter fun q' => IsAnc M' (· ∈ H) q' p) ⊆
        (Finset.univ.filter fun q' => IsAnc M (· ∈ H) q' p).erase q := fun q' hq' => by
      have := hanc' q' (Finset.mem_filter.1 hq').2
      exact Finset.mem_erase.2 ⟨this.2, Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1⟩⟩
    have hcard' : (Finset.univ.filter fun q' => IsAnc M' (· ∈ H) q' p).card ≤ N := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hqA] at this
      omega
    obtain ⟨ms₂, hv₂, hc₂, hr₂⟩ := ih (ms ++ [q]) hms' r' hrM p hp
      (by rw [show mutateSeq (ms ++ [q]) B v p = M' v p from rfl, hz]; exact hzp)
      (fun q' h => by rw [show mutateSeq (ms ++ [q]) B v q' = M' v q' from rfl, hz]; exact hanc q' (hanc' q' h).1)
      hcard'
    refine ⟨q :: ms₂, by simpa using hv₂, ?_, by simpa using hr₂⟩
    rw [show ms ++ q :: ms₂ = ms ++ [q] ++ ms₂ by simp, hc₂, posCount_snoc, if_neg (by
      rw [show mutateSeq ms B v q = M v q from rfl, hzq]; exact lt_irrefl 0)]

open Classical in
/-- **The game loop**: rounds until no `z_i` is positive; the number of rounds is bounded by
`UnitAlgo.posCount_le`. -/
lemma game_loop (hpd : UGFinite.PosDefZ (cartanOff (restrictM B (insert v H)) v)) :
    ∀ (c : ℕ) (ms : List (Fin n)), posCount v B ms + c = n ^ 3 + 1 → ValidRun H v B ms →
    ∀ (r : Fin n → ℕ), RankOn (mutateSeq ms B) (· ∈ H) r →
    ∃ ms', ValidRun H v B (ms ++ ms') ∧ (∀ i ∈ H, mutateSeq (ms ++ ms') B v i ≤ 0) ∧
      ∃ r', RankOn (mutateSeq (ms ++ ms') B) (· ∈ H) r' := by
  intro c
  induction c with
  | zero =>
    intro ms hc hms
    have := posCount_le hvH hB hpd hms
    omega
  | succ c ih =>
    intro ms hc hms r hr
    set M := mutateSeq ms B with hMdef
    have hMs : IsSkew M := mutateSeq_isSkew ms hB
    by_cases hpos : ∃ i ∈ H, 0 < M v i
    swap
    · push Not at hpos
      exact ⟨[], by simpa using hms, by simpa using hpos, r, by simpa using hr⟩
    obtain ⟨p, hp, hzp⟩ := hpos
    have hvH' : ¬ (v ∈ H) := hvH
    have hanc : ∀ q, IsAnc M (· ∈ H) q p → M v q = 0 := fun q hq =>
      anc_zero hMs (h2.mutateSeq ms) hvH' hr hzp hq
    obtain ⟨ms₁, hv₁, hc₁, r₁, hr₁⟩ := clear_round hB hvH _ ms hms r hr p hp hzp hanc le_rfl
    obtain ⟨ms₂, hv₂, hz₂, hr₂⟩ := ih (ms ++ ms₁) (by omega) hv₁ r₁ hr₁
    exact ⟨ms₁ ++ ms₂, by simpa using hv₂, by simpa using hz₂, by simpa using hr₂⟩

end Round

/-! ### The game on `Fin (m + 1)` with `v = last` -/

section Last

variable {m : ℕ}

/-- The vertices other than the last one. -/
def hLast (m : ℕ) : Finset (Fin (m + 1)) := Finset.univ.erase (Fin.last m)

lemma mem_hLast {x : Fin (m + 1)} : x ∈ hLast m ↔ x ≠ Fin.last m := by simp [hLast]

/-- Positive definiteness of the Cartan form off the last vertex, in the library's form. -/
lemma posDefZ_of_dropLast {B : Mat (m + 1)} (hpd : PosDef (cartan (dropLast B))) :
    UGFinite.PosDefZ (cartanOff (restrictM B (insert (Fin.last m) (hLast m))) (Fin.last m)) := by
  classical
  have hins : insert (Fin.last m) (hLast m) = Finset.univ := by
    ext x; by_cases hx : x = Fin.last m <;> simp [hLast, hx]
  rw [hins]
  have hres : restrictM B Finset.univ = B := by ext i j; simp [restrictM]
  rw [hres]
  intro x hx
  -- transport to `Fin m`
  let e : Fin m ≃ {j : Fin (m + 1) // j ≠ Fin.last m} :=
    { toFun := fun a => ⟨Fin.castSucc a, (Fin.castSucc_lt_last a).ne⟩
      invFun := fun j => j.1.castPred j.2
      left_inv := fun a => by simp
      right_inv := fun j => by simp }
  set y : Vec m := fun a => x (e a) with hy
  have hy0 : y ≠ 0 := by
    intro h0; apply hx; funext j
    have := congrFun h0 (e.symm j); simp only [hy, Equiv.apply_symm_apply] at this; exact this
  have hQ : UGFinite.Q (cartanOff B (Fin.last m)) x x = bil (cartan (dropLast B)) y y := by
    rw [bil_eq_sum']
    unfold UGFinite.Q
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [hy, cartanOff, cartan, dropLast, submatrix_apply, e, Equiv.coe_fn_mk,
      Fin.castSucc_inj]
  rw [hQ]; exact hpd y hy0

/-- Legal runs keep the weights between vertices of `H`. -/
lemma abs_of_validRun {n : ℕ} {B : Mat n} (hB : IsSkew B) {H : Finset (Fin n)} {v : Fin n}
    (hH : ∀ x, x ∈ H ↔ x ≠ v) {ms : List (Fin n)} (hms : ValidRun H v B ms) :
    ∀ i j, i ∈ H → j ∈ H → |mutateSeq ms B i j| = |B i j| := by
  have key : ∀ t ≤ ms.length, ∀ i j, i ∈ H → j ∈ H → |mutateSeq (ms.take t) B i j| = |B i j| := by
    intro t
    induction t with
    | zero => intro _ i j _ _; rfl
    | succ t ih =>
      intro ht i j hi hj
      have hok := hms t (by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, mutateSeq_append]
      rw [List.getD_eq_getElem _ _ (by omega)] at hok
      simp only [mutateSeq_cons, mutateSeq_nil]
      rw [mutate_source_abs (mutateSeq_isSkew _ hB) (v := v) (fun j hj => hok.2.1 j ((hH j).2 hj)) i j
        ((hH i).1 hi) ((hH j).1 hj)]
      exact ih (by omega) i j hi hj
  have := key ms.length le_rfl
  simpa using this

/-- **The source game.** A 2-finite quiver which is acyclic off its last vertex, with positive definite
Cartan form there, is mutation equivalent (by mutations off the last vertex) to an acyclic quiver with the
same weights off the last vertex. -/
theorem source_game {B : Mat (m + 1)} (hB : IsSkew B) (h2 : TwoFinite B) (hpd : PosDef (cartan (dropLast B)))
    {r : Fin (m + 1) → ℕ} (hr : RankOn B (· ∈ hLast m) r) :
    ∃ ms : List (Fin (m + 1)), IsAcyclic (mutateSeq ms B) ∧
      ∀ a b, |dropLast (mutateSeq ms B) a b| = |dropLast B a b| := by
  have hvH : Fin.last m ∉ hLast m := by simp [hLast]
  obtain ⟨ms, hms, hz, r', hr'⟩ := game_loop hB h2 hvH (posDefZ_of_dropLast hpd) ((m + 1) ^ 3 + 1) [] (by simp)
    (validRun_nil) r (by simpa using hr)
  simp only [List.nil_append] at hms hz hr'
  set M := mutateSeq ms B
  have hMs : IsSkew M := mutateSeq_isSkew ms hB
  refine ⟨ms, ?_, fun a b => ?_⟩
  · obtain ⟨r'', hr''⟩ := rank_insert_sink hMs hr' (d := Fin.last m) (fun i hi => hz i hi)
    refine isAcyclic_of_height hMs (fun x => r'' x * (m + 2) + x.val) (fun x y hxy => ?_) (fun i j hij => ?_)
    · simp only at hxy
      have hx := x.isLt; have hy := y.isLt
      have : r'' x = r'' y ∧ x.val = y.val := by
        constructor
        · by_contra hne
          rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
        · by_contra hne
          have h1 : r'' x = r'' y := by
            by_contra hne'
            rcases lt_or_gt_of_ne hne' with h | h <;> nlinarith
          rw [h1] at hxy; omega
      exact Fin.ext this.2
    · have hall : ∀ x, x = Fin.last m ∨ x ∈ hLast m := fun x => by
        by_cases hx : x = Fin.last m
        · exact Or.inl hx
        · exact Or.inr (mem_hLast.2 hx)
      have := hr'' i j (hall i) (hall j) hij
      have hi := i.isLt; have hj := j.isLt
      nlinarith
  · simp only [dropLast, submatrix_apply]
    exact abs_of_validRun hB (fun x => mem_hLast) hms _ _ (mem_hLast.2 (Fin.castSucc_lt_last a).ne)
      (mem_hLast.2 (Fin.castSucc_lt_last b).ne)

end Last

end FiniteType

end QuiverMutation
