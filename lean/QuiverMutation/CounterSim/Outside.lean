import QuiverMutation.CounterSim.Labels
import QuiverMutation.CounterSim.NormLen

/-!
# Lemma 7, letters: reduction to active letters (P6 proof, §4.2)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.2, second and third paragraphs of the proof of
Lemma 7.

Lemma 6 (`normalize_len`) with all vertices allowed and the column `v0` (one on both active copies)
gives a nondecreasing word `ks'` with the same endpoint and `|ks'| ≤ |ks|`. At the endpoint the guard
row is `2 g` on the outside vertices (the permutation fixes them), so the kernel equation forces all
outside coordinates to vanish, throughout. A first outside letter would then have a positive budget
(`OutInv`: its row is nonzero on the active columns, the guard is detached from the active vertices),
a contradiction (`out_free`).
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-! ### Generalities on the state matrix -/

/-- The initial column: one on both active copies, zero outside. -/
def v0 : Vtx m s → ℤ
  | .inl _ => 1
  | .inr _ => 0

/-- A site in a different block. -/
def other : Site m s → Site m s
  | .inl _ => .inr (.inr none)
  | .inr _ => .inl ((none, false), .inl (0, 0))

lemma blk_other (a : Site m s) : blkS (other a) ≠ blkS a := by
  rcases a with ⟨i, x⟩ | c <;> simp [other, blkS]

lemma sum_vtx (F : Vtx m s → ℤ) : ∑ j, F j =
    ∑ c : Bool, ∑ a : Site m s, (F (.inl ((c, a), false)) + F (.inl ((c, a), true))) +
      ∑ o : Option (Row m s), F (.inr o) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Fintype.sum_bool, add_comm]

lemma Rl_even (same part : Bool) (x y : LSite) : (2 : ℤ) ∣ Rl same part x y := by
  have : Rl same part x y % 2 = 0 := by revert same part x y; decide
  omega

variable (M : Machine m s)

lemma Esite_even (a b : Site m s) : (2 : ℤ) ∣ Esite M a b := by
  have hH : (2 : ℤ) ∣ H := ⟨512, rfl⟩
  have hL : ∀ (i j : Gate (Br s)) (x y : LSite), (2 : ℤ) ∣ Lmag i j x y := fun i j x y =>
    dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hH _) _) (Rl_even _ _ _ _)
  rcases a with ⟨i, x⟩ | c <;> rcases b with ⟨j, y⟩ | d
  · simp only [Esite, Egg]
    split_ifs
    · exact dvd_zero 2
    · exact dvd_mul_of_dvd_right (hL _ _ _ _) _
    · exact (dvd_mul_of_dvd_right (hL _ _ _ _) _).neg_right
  · simp only [Esite]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hH _) _
  · simp only [Esite]; exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hH _) _).neg_right
  · simp [Esite]

lemma Bst_skew (z : Coord m s → ℤ) (u : ℤ) (N : Finset (Gate (Br s))) : GIsSkew (Bst M z u N) :=
  Msite_skew (dblE_skew (Esite_skew M)) Wg_skew _ _ _

lemma Bst_even (z : Coord m s → ℤ) (i j : Vtx m s) : Even (Bst M z 0 ∅ i j) := by
  rw [even_iff_two_dvd]
  have hg : ∀ o : Option (Row m s), ∀ a, (2 : ℤ) ∣ Xs ∅ o a ∧ (2 : ℤ) ∣ Ys M z 0 o a := by
    intro o a
    rcases o with _ | o
    · simp [Xs, Ys]
    · exact ⟨dvd_mul_of_dvd_left ⟨_, rfl⟩ _, dvd_mul_of_dvd_left ⟨_, rfl⟩ _⟩
  rcases i with ⟨⟨c, a⟩, γ⟩ | o <;> rcases j with ⟨⟨c', b⟩, ν⟩ | o'
  · rw [Bst_aa]
    split_ifs
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (Esite_even M a b) _) _
    · simp
  · rw [Bst_ao]
    exact (dvd_add (dvd_mul_of_dvd_right (hg o' a).1 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hg o' a).2 _) _)).neg_right
  · rw [Bst_oa]
    exact dvd_add (dvd_mul_of_dvd_right (hg o b).1 _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hg o b).2 _) _)
  · rw [Bst_oo]
    rcases o with _ | o <;> rcases o' with _ | o' <;> simp only [Wg]
    · exact dvd_zero 2
    · exact dvd_mul_right 2 _
    · exact (dvd_mul_right 2 _).neg_right
    · exact dvd_zero 2

/-- The kernel equation for `v0` (opposite members, opposite copies). -/
lemma Bst_ker (z : Coord m s → ℤ) (i : Vtx m s) : (Bst M z 0 ∅ *ᵥ v0) i = 0 := by
  simp only [mulVec, dotProduct]
  rw [sum_vtx]
  simp only [v0, mul_one, mul_zero, Finset.sum_const_zero, add_zero]
  rcases i with ⟨⟨c, a⟩, γ⟩ | o
  · refine Finset.sum_eq_zero (fun c' _ => Finset.sum_eq_zero (fun b _ => ?_))
    rw [Bst_aa, Bst_aa]; simp only [sg_false, sg_true]; ring
  · rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [Bst_oa, Bst_oa, Bst_oa, Bst_oa]; simp only [sg_false, sg_true]; ring

/-- Budgets at an active vertex for a column that is one on both members of a site of its copy. -/
lemma budget_act_ge (z : Coord m s → ℤ) (v : Vtx m s → ℤ) (hnn : ∀ j, 0 ≤ v j) (c γ : Bool)
    (a : Site m s) (hv : ∀ ν, v (.inl ((c, other a), ν)) = 1) :
    1002 ≤ budget (Bst M z 0 ∅) v (.inl ((c, a), γ)) := by
  set k : Vtx m s := .inl ((c, a), γ)
  set j1 : Vtx m s := .inl ((c, other a), false)
  set j2 : Vtx m s := .inl ((c, other a), true)
  have hj : j1 ≠ j2 := by simp [j1, j2]
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => pos (Bst M z 0 ∅ k j) * v j)
    (Finset.subset_univ {j1, j2})
    (fun j _ _ => mul_nonneg (pos_nonneg _) (hnn j))
  rw [Finset.sum_pair hj] at hsub
  have e1 : Bst M z 0 ∅ k j1 = sg γ * (sg c * Esite M a (other a)) := by
    simp only [k, j1]; rw [Bst_aa, if_pos rfl, sg_false]; ring
  have e2 : Bst M z 0 ∅ k j2 = -(sg γ * (sg c * Esite M a (other a))) := by
    simp only [k, j2]; rw [Bst_aa, if_pos rfl]; simp only [sg_true]; ring
  have hv1 : v j1 = 1 := hv false
  have hv2 : v j2 = 1 := hv true
  rw [e1, e2, hv1, hv2, mul_one, mul_one, pos_add_pos_neg, abs_mul, abs_mul, abs_sg, abs_sg,
    one_mul, one_mul] at hsub
  have hbig := big_absE M (blk_other a).symm
  unfold absE at hbig
  exact hbig.trans hsub

/-! ### The invariant before a first outside letter -/

/-- Guard detached from the active vertices, outside rows nonzero on active columns, guard
coordinate zero. -/
structure OutInv (σ : St (Vtx m s)) : Prop where
  g0 : ∀ x, σ.B (.inr none) (.inl x) = 0
  rows : ∀ o, ∃ x, σ.B (.inr (some o)) (.inl x) ≠ 0
  gv : σ.v (.inr none) = 0

lemma outInv_mut {σ : St (Vtx m s)} (hI : OutInv σ) (hskew : GIsSkew σ.B)
    (hv : ∀ o, σ.v (.inr (some o)) = 0) (k : Vtx m s) (hk : ∀ o, k ≠ .inr (some o)) :
    OutInv (σ.mut k) := by
  rcases k with y | _ | o
  · refine ⟨fun x => ?_, fun o => ?_, ?_⟩
    · simp only [St.mut_B]
      by_cases hxy : x = y
      · subst hxy; rw [gmutate_apply, if_pos (Or.inr rfl), hI.g0, neg_zero]
      · rw [gmutate_apply, if_neg (by simp [hxy]), hI.g0 x, hI.g0 y, corr_zero_left, add_zero]
    · obtain ⟨x, hx⟩ := hI.rows o
      by_cases hy : σ.B (.inr (some o)) (.inl y) = 0
      · refine ⟨x, ?_⟩
        have hxy : x ≠ y := fun h => hx (h ▸ hy)
        simp only [St.mut_B]
        rw [gmutate_apply, if_neg (by simp [hxy]), hy, corr_zero_left, add_zero]
        exact hx
      · refine ⟨y, ?_⟩
        simp only [St.mut_B]
        rw [gmutate_apply, if_pos (Or.inr rfl)]
        exact neg_ne_zero.2 hy
    · simp only [St.mut_v]
      rw [transport_apply_of_ne _ _ (by simp)]
      exact hI.gv
  · refine ⟨fun x => ?_, fun o => ?_, ?_⟩
    · simp only [St.mut_B]
      rw [gmutate_apply, if_pos (Or.inl rfl), hI.g0 x, neg_zero]
    · obtain ⟨x, hx⟩ := hI.rows o
      refine ⟨x, ?_⟩
      simp only [St.mut_B]
      rw [gmutate_apply, if_neg (by simp), hI.g0 x, corr_zero_right, add_zero]
      exact hx
    · simp only [St.mut_v, transport_apply_self, hI.gv, sub_zero]
      unfold budget
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rcases j with x | _ | o
      · rw [hI.g0 x]; simp [pos]
      · rw [hskew.diag]; simp [pos]
      · rw [hv o, mul_zero]
  · exact absurd rfl (hk o)

lemma out_contra {σ : St (Vtx m s)} {o : Row m s} (hI : OutInv σ) (hker : (σ.B *ᵥ σ.v) (.inr (some o)) = 0)
    (hnn : ∀ j, 0 ≤ σ.v j) (hact : ∀ x, 1 ≤ σ.v (.inl x)) (hv0 : σ.v (.inr (some o)) = 0)
    (hv1 : (σ.mut (.inr (some o))).v (.inr (some o)) = 0) : False := by
  simp only [St.mut_v, transport_apply_self, hv0, sub_zero] at hv1
  obtain ⟨x, hx⟩ := hI.rows o
  have hnnf : ∀ j ∈ Finset.univ, 0 ≤ pos (σ.B (.inr (some o)) j) * σ.v j :=
    fun j _ => mul_nonneg (pos_nonneg _) (hnn j)
  have hnng : ∀ j ∈ Finset.univ, 0 ≤ pos (-σ.B (.inr (some o)) j) * σ.v j :=
    fun j _ => mul_nonneg (pos_nonneg _) (hnn j)
  have h1 := Finset.single_le_sum hnnf (Finset.mem_univ (.inl x))
  have h2 := Finset.single_le_sum hnng (Finset.mem_univ (.inl x))
  have hb1 : budget σ.B σ.v (.inr (some o)) = ∑ j, pos (σ.B (.inr (some o)) j) * σ.v j := rfl
  have hb2 := budget_eq_neg hker
  simp only at h1 h2
  have hab := pos_add_pos_neg (σ.B (.inr (some o)) (.inl x))
  have hpos : 1 ≤ |σ.B (.inr (some o)) (.inl x)| := Int.one_le_abs hx
  have hvx := hact x
  have hp1 := pos_nonneg (σ.B (.inr (some o)) (.inl x))
  have hp2 := pos_nonneg (-σ.B (.inr (some o)) (.inl x))
  nlinarith

lemma outInv_init (z : Coord m s → ℤ) : OutInv (⟨Bst M z 0 ∅, v0⟩ : St (Vtx m s)) where
  g0 := by
    rintro ⟨⟨c, a⟩, γ⟩
    show Bst M z 0 ∅ (.inr none) (.inl ((c, a), γ)) = 0
    rw [Bst_oa]; simp [Xs, Ys]
  rows := by
    intro o
    obtain ⟨a, ha⟩ := exists_unit M z o
    refine ⟨((false, a), false), ?_⟩
    show Bst M z 0 ∅ (.inr (some o)) (.inl ((false, a), false)) ≠ 0
    rw [Bst_oa]
    simp only [Xs, Ys, sg_false, one_mul]
    rw [← mul_add, ha, mul_one]
    exact (gsc_pos o).ne'
  gv := rfl

/-- **Lemma 7 (letters).** A connecting word reduces, without lengthening and with the same endpoint,
to a word without outside letters (only active and guard letters). -/
theorem out_free {C C' : Config m s} {ks : List (Vtx m s)} {π : Equiv.Perm (Vtx m s)}
    (h : gmutateSeq ks (Bmat M C) = grelabel π (Bmat M C')) :
    ∃ ks' : List (Vtx m s), (∀ k ∈ ks', ∀ o, k ≠ .inr (some o)) ∧
      gmutateSeq ks' (Bmat M C) = gmutateSeq ks (Bmat M C) ∧ ks'.length ≤ ks.length := by
  have hπ := perm_fix_out M h
  set s0 : St (Vtx m s) := ⟨Bmat M C, v0⟩ with hs0
  have hgood : Good (fun _ => True) s0 :=
    { skew := Bst_skew M _ _ _
      even := fun i j _ _ => Bst_even M _ i j
      frz := fun i hi => absurd trivial hi
      ker := fun i _ => Bst_ker M _ i }
  have hnn0 : ∀ j, 0 ≤ s0.v j := by
    intro j; rcases j with _ | _ <;> simp [hs0, v0]
  have hinc : ∀ k, (fun _ => True) k → Inc s0 k := by
    intro k _
    rcases k with ⟨⟨c, a⟩, γ⟩ | o
    · unfold Inc
      have := budget_act_ge M (enc (liftC C)) v0 hnn0 c γ a (fun ν => rfl)
      have e : s0.v (.inl ((c, a), γ)) = 1 := rfl
      rw [e]; exact le_trans (by norm_num) this
    · unfold Inc
      have e : s0.v (.inr o) = 0 := rfl
      rw [e, mul_zero]; exact budget_nonneg hnn0 _
  obtain ⟨ks', hp, hrun, hlen⟩ := normalize_len hgood hnn0 hinc ks (fun _ _ => trivial)
  have hBE : (s0.run ks').B = grelabel π (Bmat M C') := by rw [hrun, St.run_B]; exact h
  refine ⟨ks', ?_, by have := congrArg St.B hrun; rwa [St.run_B, St.run_B] at this, hlen⟩
  have hgE : Good (fun _ => True) (s0.run ks') := hgood.run (fun _ _ => trivial)
  have hnnE := hp.nonneg hnn0
  -- the guard row at the end
  have hact0 : ∀ x, (s0.run ks').B (.inr none) (.inl x) = 0 := by
    intro x
    rw [hBE]
    show Bmat M C' (π (.inr none)) (π (.inl x)) = 0
    rw [hπ]
    rcases hx : π (.inl x) with ⟨⟨c, a⟩, γ⟩ | o'
    · unfold Bmat; rw [Bst_oa]; simp [Xs, Ys]
    · exfalso
      exact Sum.inr_ne_inl (π.injective ((hπ o').trans hx.symm))
  have hgout : ∀ o, (s0.run ks').B (.inr none) (.inr (some o)) = 2 * gsc o := by
    intro o
    rw [hBE]
    show Bmat M C' (π (.inr none)) (π (.inr (some o))) = _
    rw [hπ, hπ]; rfl
  -- outside coordinates vanish at the end
  have hout : ∀ o, (s0.run ks').v (.inr (some o)) = 0 := by
    have hker := hgE.ker (.inr none) trivial
    simp only [mulVec, dotProduct] at hker
    rw [sum_vtx] at hker
    simp only [hact0, zero_mul, add_zero, Finset.sum_const_zero, zero_add] at hker
    rw [Fintype.sum_option, hgE.skew.diag, zero_mul, zero_add] at hker
    simp only [hgout] at hker
    have hnn' : ∀ o ∈ Finset.univ, 0 ≤ 2 * gsc o * (s0.run ks').v (.inr (some o)) :=
      fun o _ => mul_nonneg (by have := gsc_pos o; positivity) (hnnE _)
    intro o
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn').1 hker o (Finset.mem_univ o)
    rcases mul_eq_zero.1 this with h0 | h0
    · have := gsc_pos o; omega
    · exact h0
  -- facts at every prefix
  have hpre : ∀ w w', ks' = w ++ w' →
      (∀ o, (s0.run w).v (.inr (some o)) = 0) ∧ (∀ x, 1 ≤ (s0.run w).v (.inl x)) ∧
      (∀ j, 0 ≤ (s0.run w).v j) := by
    intro w w' hw
    have hp' : NonDecPath (fun _ => True) (w ++ w') s0 := hw ▸ hp
    have hpw := ((NonDecPath.append_iff _ _ _).1 hp').1
    refine ⟨fun o => ?_, fun x => ?_, fun j => hpw.nonneg hnn0 j⟩
    · have h1 := (hp'.v_le (.inr (some o))).2
      rw [← hw, hout o] at h1
      have h2 := hpw.nonneg hnn0 (.inr (some o))
      omega
    · exact (hp'.v_le (.inl x)).1
  have key : ∀ (w2 w1 : List (Vtx m s)), ks' = w1 ++ w2 → OutInv (s0.run w1) →
      ∀ k ∈ w2, ∀ o, k ≠ .inr (some o) := by
    intro w2
    induction w2 with
    | nil => intro _ _ _ k hk; simp at hk
    | cons k w2 ih =>
      intro w1 hw hI
      have hw' : ks' = (w1 ++ [k]) ++ w2 := by rw [hw]; simp
      obtain ⟨hv1, hact1, hnn1⟩ := hpre w1 _ hw
      have hk : ∀ o, k ≠ .inr (some o) := by
        intro o hko
        have hg1 : Good (fun _ => True) (s0.run w1) := hgood.run (fun _ _ => trivial)
        have h2 := (hpre (w1 ++ [k]) w2 hw').1 o
        rw [St.run_concat, hko] at h2
        exact out_contra hI (hg1.ker _ trivial) hnn1 hact1 (hv1 o) h2
      intro k' hk'
      rcases List.mem_cons.1 hk' with h' | hk'
      · rw [h']; exact hk
      · have hI' : OutInv (s0.run (w1 ++ [k])) := by
          rw [St.run_concat]
          exact outInv_mut hI (hgood.run (fun _ _ => trivial)).skew hv1 k hk
        exact ih (w1 ++ [k]) hw' hI' k' hk'
  exact key ks' [] (by simp) (outInv_init M _)

end CounterSim
