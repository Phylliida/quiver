import QuiverMutation.SimpleDesc.EvictIncItems
import QuiverMutation.SimpleDesc.EvictIncLarge
import QuiverMutation.SimpleDesc.PhaseCorr
import QuiverMutation.SimpleDesc.PhaseFold

/-!
# LEVICT §7, Lemma 7.2 on the run: a large continuing fold subtracts more than `64 m L` at every label

For a fold of a call (component `C` of the entrant, marks `d`, PHASE's mark-1 node `o = node1`, pairings `p` after
the entrant's firing, total `t = W' − W₁`):
* `fold_aff`: `AffData (GJ c C) d`, `o ∈ C`, `d_o = 1` (as in PHASE's `fold_corr_bound`);
* `cnorm_coords`: the coordinates `y` (`y_o = 0`, `(G y)_a = p_a` for `a ≠ o`) have `yᵀGy = cnorm` (the solver
  `gsolve` of `cnorm` solves the deleted system, which is injective since `G_FF` is positive definite);
* `regG_nonneg`: a positive play fires a nonnegative total;
* **`fold_large`** (Lemma 7.2): at a large continuing fold, `t_a > 64·|C|·L` for every `a ∈ C`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGFinite Affine EvictInc

variable {n : ℕ}

set_option linter.unusedSectionVars false

/-- A positive play fires a nonnegative total. -/
lemma regG_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} :
    ∀ (w : List ι) (q : ι → ℤ), PosPlay A q w → ∀ i, 0 ≤ regG A q w i
  | [], _, _, i => by simp [regG]
  | k :: w, q, h, i => by
    rw [regG, Pi.add_apply]
    have h1 := regG_nonneg w (fireG A q k) h.2 i
    have h2 : 0 ≤ (Pi.single k (q k) : ι → ℤ) i := by
      simp only [Pi.single_apply]; split_ifs with he
      · subst he; exact h.1.le
      · exact le_rfl
    omega

section Coords

variable {c : Ctx n}

/-- **The coordinates of the pairings** on an affine component: `cnorm` is `yᵀGy`. -/
theorem cnorm_coords {C : Finset (Fin n)} {d : Vec n} (hAD : AffData (GJ c C) (fun a => d a))
    (ho : c.node1 C d ∈ C) (W : Vec n) :
    ∃ y : C → ℝ, y ⟨c.node1 C d, ho⟩ = 0 ∧
      (∀ a : C, (a : Fin n) ≠ c.node1 C d → ax (GJ c C) y a = c.p W a) ∧
      qf (GJ c C) y = (cnorm c C d W : ℝ) := by
  classical
  set o := c.node1 C d with hodef
  set F := c.delList C d with hFdef
  have hFnd : F.Nodup := delList_nodup
  have hmemF : ∀ l, l ∈ F ↔ l ∈ C ∧ l ≠ o := fun l => mem_delList
  set k := F.length
  set Mq : Fin k → Fin k → ℚ := fun a b => (c.G (F.get a) (F.get b) : ℚ)
  set r : Fin k → ℚ := fun a => (c.p W (F.get a) : ℚ)
  set w := Affine.gsolve k Mq r
  have hinj : Inj Mq := by
    intro x hx
    set D : ℕ := ∏ j, (x j).den with hD
    have hDpos : 0 < D := Finset.prod_pos fun j _ => (x j).den_pos
    have hint : ∀ j, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * x j := by
      intro j
      have hd : (x j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      obtain ⟨c', hc'⟩ := hd
      refine ⟨(x j).num * c', ?_⟩
      rw [hc']; push_cast
      rw [show ((x j).den : ℚ) * c' * x j = c' * ((x j).den * x j) by ring, Rat.den_mul_eq_num]; ring
    choose y hy using hint
    have hrow : ∀ a, ∑ b : Fin k, c.G (F.get a) (F.get b) * y b = 0 := fun a => by
      have h1 := hx a
      have h2 : ((∑ b : Fin k, c.G (F.get a) (F.get b) * y b : ℤ) : ℚ) = (D : ℚ) * ∑ b, Mq a b * x b := by
        push_cast; rw [Finset.mul_sum]
        exact sum_congr rfl fun b _ => by rw [hy b]; simp only [Mq]; ring
      rw [h1, mul_zero] at h2
      exact_mod_cast h2
    set X : Vec n := fun l => ∑ a : Fin k, if F.get a = l then y a else 0
    have hXget : ∀ a, X (F.get a) = y a := fun a => push_get F hFnd y a
    have hXout : ∀ l, l ∉ F → X l = 0 := fun l hl => push_out F y hl
    have hQ0 : Q c.G X X = 0 := by
      unfold Q
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      refine sum_eq_zero fun a _ => ?_
      rw [sum_get_eq F hFnd _ (fun l hl => by rw [hXout l hl]; simp)]
      simp only [hXget, mul_assoc, ← Finset.mul_sum]
      rw [hrow a, mul_zero]
    set x' : C → ℤ := fun a => X a
    have hext : extC C x' = X := funext fun l => by
      by_cases hl : l ∈ C
      · simp [extC, hl, x']
      · simp only [extC, hl, dite_false]
        exact (hXout l (fun h => hl ((hmemF l).1 h).1)).symm
    have hQ' : Q (GJ c C) x' x' = 0 := by rw [Q_GJ, hext, hQ0]
    have hx'0 : x' = 0 := by
      by_contra hne
      have := hAD.proper x' hne ⟨⟨o, ho⟩, hXout o (fun h => ((hmemF o).1 h).2 rfl)⟩
      omega
    funext b
    have h1 : X (F.get b) = 0 := by
      have := congrFun hx'0 ⟨F.get b, ((hmemF _).1 (List.get_mem F b)).1⟩
      simpa [x'] using this
    rw [hXget] at h1
    have := hy b
    rw [h1] at this
    have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
    simp only [Int.cast_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hD0
  have hw : ∀ a, ∑ b, Mq a b * w b = r a := gsolve_spec k Mq r hinj
  -- the coordinate vector on `Fin n`
  set Y : Fin n → ℚ := fun l => ∑ a : Fin k, if F.get a = l then w a else 0
  have hYget : ∀ a, Y (F.get a) = w a := fun a => push_get F hFnd w a
  have hYout : ∀ l, l ∉ F → Y l = 0 := fun l hl => push_out F w hl
  refine ⟨fun a => (Y a : ℝ), ?_, ?_, ?_⟩
  · simp only; rw [hYout o (fun h => ((hmemF o).1 h).2 rfl)]; simp
  · intro a hao
    have haF : (a : Fin n) ∈ F := (hmemF a).2 ⟨a.2, hao⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 haF
    have e1 : ax (GJ c C) (fun a => (Y a : ℝ)) a = ∑ l, (c.G a l : ℝ) * (Y l : ℝ) := by
      unfold ax GJ
      exact (sum_coe_sub C (fun l => (c.G a l : ℝ) * (Y l : ℝ)) (fun l hl => by
        simp only; rw [hYout l (fun h => hl ((hmemF l).1 h).1)]; simp)).symm
    rw [e1, sum_get_eq F hFnd (fun l => (c.G a l : ℝ) * (Y l : ℝ)) (fun l hl => by
      simp only; rw [hYout l hl]; simp)]
    simp only [hYget]
    have := hw i
    simp only [Mq, r] at this
    rw [← hi]
    exact_mod_cast this
  · have e1 : qf (GJ c C) (fun a => (Y a : ℝ)) = ∑ l, ∑ m, (c.G l m : ℝ) * (Y l : ℝ) * (Y m : ℝ) := by
      symm
      rw [sum_coe_sub C (fun l => ∑ m, (c.G l m : ℝ) * (Y l : ℝ) * (Y m : ℝ)) (fun l hl => by
        simp only; rw [hYout l (fun h => hl ((hmemF l).1 h).1)]; simp)]
      unfold qf GJ
      refine sum_congr rfl fun a _ => ?_
      exact sum_coe_sub C (fun m => (c.G a m : ℝ) * (Y a : ℝ) * (Y m : ℝ)) (fun m hm => by
        simp only; rw [hYout m (fun h => hm ((hmemF m).1 h).1)]; simp)
    rw [e1, sum_get_eq F hFnd (fun l => ∑ m, (c.G l m : ℝ) * (Y l : ℝ) * (Y m : ℝ)) (fun l hl => by
      simp only; rw [hYout l hl]; simp)]
    unfold cnorm
    simp only
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [sum_get_eq F hFnd (fun m => (c.G (F.get i) m : ℝ) * (Y (F.get i) : ℝ) * (Y m : ℝ)) (fun m hm => by
      simp only; rw [hYout m hm]; simp)]
    simp only [hYget]
    have := hw i
    simp only [Mq, r] at this
    have e2 : ∑ j : Fin k, (c.G (F.get i) (F.get j) : ℝ) * (w i : ℝ) * (w j : ℝ) =
        (w i : ℝ) * ((∑ j, (c.G (F.get i) (F.get j) : ℚ) * w j : ℚ) : ℝ) := by
      push_cast; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e2, this]; push_cast; ring

end Coords

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- The affine data of a sorted affine component. -/
theorem fold_aff {A : Finset (Fin n)} {b : Vec n} {j : Fin n} (hgi : GI c A b) (hj : j ∈ A)
    (haff : ∀ l ∈ Phase.comp c.G A j, gb c.G b l = 0) :
    AffData (GJ c (Phase.comp c.G A j)) (fun a => Ctx.marks (Phase.comp c.G A j) b a) ∧
      c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) ∈ Phase.comp c.G A j ∧
      Ctx.marks (Phase.comp c.G A j) b (c.node1 (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b)) = 1 := by
  have hcO := ctxOK_of_frame hU hF hc
  have hCA : Phase.comp c.G A j ⊆ A := Phase.comp_subset _ _ hj
  have hAS := hgi.ok.inS
  have hob := hcO.obtA hAS
  have hM := gcm_gcmOn c.gsym (fun l _ => hcO.diag l) hob
  have hAB : AffB (gcmOn c.G A) (Phase.comp c.G A j) (Ctx.marks (Phase.comp c.G A j) b) :=
    affine_marks c.gsym hcO.diag hob hgi.below hgi.ok.pos hgi.ok.zero hgi.stab hj haff
  have hAD := affData_of_affB hcO hCA hAS hAB
  have hCne : (Phase.comp c.G A j).Nonempty := ⟨j, Phase.self_mem_comp _ _ _⟩
  obtain ⟨ho, hdo⟩ := node1_spec (c := c) (exists_mark_one hM hAB hCne)
  exact ⟨hAD, ho, hdo⟩

/-- **Lemma 7.2 on the run**: at a large continuing fold, the fold total exceeds `64·|C|·L` at every label of the
component. -/
theorem fold_large {F : EvFuel} {s : St n} (hI : CI U Mt c s) {A : Finset (Fin n)} {b W' : Vec n}
    (hf : IsFold c F s A b W') :
    ∀ a ∈ fC c s A, 64 * ((fC c s A).card : ℝ) *
        (c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) : ℝ) < (W' a - fW1 c s a : ℤ) := by
  classical
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨evs, hp⟩ := hf.pr
  have hxS : c.inS (entOf c s) := (entrant_spec c s.A (snapOf c s) (srvOf s) s.W hf.ex).1
  have hgi : GI c (insert (entOf c s) A) b := (prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp).2
  have hj : entOf c s ∈ insert (entOf c s) A := mem_insert_self _ _
  obtain ⟨hAD, ho, hdo⟩ := fold_aff hU hF hc hgi hj hf.aff
  obtain ⟨hET, -⟩ := fold_endTot hU hF hc hgi.ok hj hf.aff hf.lev hf.corr
  obtain ⟨w, ⟨hpp, hsort⟩, hreg⟩ := hET
  change AffData (GJ c (fC c s A)) (fun a => Ctx.marks (fC c s A) b a) at hAD
  change c.node1 (fC c s A) (Ctx.marks (fC c s A) b) ∈ fC c s A at ho
  change Ctx.marks (fC c s A) b (c.node1 (fC c s A) (Ctx.marks (fC c s A) b)) = 1 at hdo
  change regG (GJ c (fC c s A)) (qW c (fC c s A) (fW1 c s)) w = (fun a : fC c s A => W' a - fW1 c s a) at hreg
  change PosPlay (GJ c (fC c s A)) (qW c (fC c s A) (fW1 c s)) w at hpp
  change ∀ j, playG (GJ c (fC c s A)) (qW c (fC c s A) (fW1 c s)) w j ≤ 0 at hsort
  obtain ⟨y, hyo, hy, hqf⟩ := cnorm_coords (c := c) hAD ho (fW1 c s)
  have hG := hAD.gcm
  have ht0 : ∀ i, 0 ≤ (fun a : fC c s A => W' a - fW1 c s a) i := fun i => by
    rw [← hreg]; exact regG_nonneg w _ hpp i
  have hq : ∀ i, qW c (fC c s A) (fW1 c s) i -
      ∑ j, GJ c (fC c s A) i j * (fun a : fC c s A => W' a - fW1 c s a) j ≤ 0 := fun i => by
    have := hsort i
    rw [playG_eq hG, hreg] at this; exact this
  have hnorm : Q (GJ c (fC c s A)) (fun a : fC c s A => W' a - fW1 c s a) (fun a : fC c s A => W' a - fW1 c s a) =
      2 * ∑ i, qW c (fC c s A) (fW1 c s) i * (fun a : fC c s A => W' a - fW1 c s a) i := by
    rw [← hreg]; exact Q_regG hG w _
  have hlevC : -∑ i, (fun a : fC c s A => Ctx.marks (fC c s A) b a) i * qW c (fC c s A) (fW1 c s) i =
      c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) := by
    unfold Ctx.lev qW
    rw [← Finset.sum_coe_sort (fC c s A)]
  have hL : 0 < -∑ i, (fun a : fC c s A => Ctx.marks (fC c s A) b a) i * qW c (fC c s A) (fW1 c s) i := by
    rw [hlevC]; exact hf.lev
  have hlarge := hf.large
  unfold IsLarge at hlarge
  have hnum : 256 * ((fC c s A).card : ℝ) * ((c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) : ℤ) : ℝ) ^ 2 <
      ((cnorm c (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) : ℚ) : ℝ) := by
    have : ((256 * ((fC c s A).card : ℚ) * ((c.lev (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) : ℤ) : ℚ) ^ 2 : ℚ) :
        ℝ) < ((cnorm c (fC c s A) (Ctx.marks (fC c s A) b) (fW1 c s) : ℚ) : ℝ) := by
      exact_mod_cast hlarge
    push_cast at this; exact this
  have hlarge' : 256 * (Fintype.card (fC c s A) : ℝ) *
      ((-∑ i, (fun a : fC c s A => Ctx.marks (fC c s A) b a) i * qW c (fC c s A) (fW1 c s) i : ℤ) : ℝ) ^ 2 <
      qf (GJ c (fC c s A)) y := by
    rw [hlevC, hqf, Fintype.card_coe]; exact hnum
  have key := large_tot hAD hdo ht0 hq hnorm hL hyo (fun a ha => hy a (fun h => ha (Subtype.ext h))) hlarge'
  intro a ha
  have := key ⟨a, ha⟩
  rw [hlevC, Fintype.card_coe] at this
  exact this

end Frame

end QuiverMutation.SimpleDesc.Evict
