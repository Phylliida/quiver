import QuiverMutation.SimpleDesc.EvictCoordModels

/-!
# LEVICT coordinate sorts, part 3: the models `D_{k+2}` and `D̃_{k+2}` (`LEVICT-PROOF.md` §6, Lemma 6.2(b),(c))

* `dZ k` — roots of `D_{k+2}`: `α_i = u_i − u_{i+1}` (`i ≤ k`), `α_{k+1} = u_k + u_{k+1}`; coweights `ωD`.
* `DStruct M ν`: the nodes `ν i` of `M` carry the `D_{k+2}` roots with offset `0`. Then every coordinate
  permutation (`reach_DS_perm`) and every sign change on an even set (`reach_DS_flipEven`) is reachable
  (**Lemma 6.2(b)**).
* `dtZ k` — roots of `D̃_{k+2}`: finite part `D_{k+2}`, `α_none = −u_0 − u_1 = −θ`; null vector `dDt`
  (marks `1` at `none, 0, k, k+1`, else `2`); `affData_Dt`; translations by `L k`, `Σ k` even (`move_Dt`,
  **Lemma 6.2(c)**).
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite

set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J]

/-! ### Roots of `D_{k+2}` -/

/-- Roots of `D_{k+2}`. -/
def dZ (k : ℕ) (i : Fin (k + 2)) : Fin (k + 2) → ℤ :=
  if h : i.val ≤ k then Pi.single i 1 - Pi.single ⟨i.val + 1, by omega⟩ 1
  else Pi.single ⟨k, by omega⟩ 1 + Pi.single (Fin.last (k + 1)) 1

lemma dZ_apply (k : ℕ) (i t : Fin (k + 2)) : dZ k i t =
    if i.val ≤ k then (if t.val = i.val then 1 else 0) - (if t.val = i.val + 1 then 1 else 0)
    else (if t.val = k then 1 else 0) + (if t.val = k + 1 then 1 else 0) := by
  unfold dZ
  split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff]

lemma castD (k : ℕ) (i : Fin (k + 2)) : (fun t => (dZ k i t : ℚ)) =
    if h : i.val ≤ k then Pi.single i 1 - Pi.single ⟨i.val + 1, by omega⟩ 1
    else Pi.single ⟨k, by omega⟩ 1 + Pi.single (Fin.last (k + 1)) 1 := by
  unfold dZ
  split_ifs
  · exact castZ_ss _ _
  · exact castZ_sa _ _

lemma gram_D (k : ℕ) (i j : Fin (k + 2)) : gramZ (dZ k) i j =
    if i.val ≤ k then dZ k j i - (if j.val ≤ k then (if i.val + 1 = j.val then 1 else 0) -
      (if i.val = j.val then 1 else 0) else (if i.val + 1 = k then 1 else 0) + (if i.val = k then 1 else 0))
    else dZ k j ⟨k, by omega⟩ + dZ k j (Fin.last (k + 1)) := by
  rw [gramZ]
  by_cases hi : i.val ≤ k
  · have : dZ k i = Pi.single i 1 - Pi.single ⟨i.val + 1, by omega⟩ 1 := by unfold dZ; rw [dif_pos hi]
    rw [this, sumZ_ss, if_pos hi, dZ_apply k j ⟨i.val + 1, _⟩]
    simp only
    split_ifs <;> first | contradiction | omega
  · have : dZ k i = Pi.single ⟨k, by omega⟩ 1 + Pi.single (Fin.last (k + 1)) 1 := by unfold dZ; rw [dif_neg hi]
    rw [this, sumZ_sa, if_neg hi]

lemma gram_D' (k : ℕ) (i j : Fin (k + 2)) : gramZ (dZ k) i j =
    if i = j then 2 else
    if i.val ≤ k ∧ j.val ≤ k then (if i.val = j.val + 1 ∨ j.val = i.val + 1 then -1 else 0)
    else if i.val + 2 = k + 1 ∨ j.val + 2 = k + 1 then -1 else 0 := by
  rw [gram_D]
  simp only [dZ_apply, Fin.ext_iff, Fin.val_last]
  have := i.isLt; have := j.isLt
  split_ifs <;> first | contradiction | omega

lemma gcm_D (k : ℕ) : GCM (gramZ (dZ k)) :=
  ⟨fun i => by rw [gram_D']; simp, fun i j h => by rw [gram_D', if_neg h]; split_ifs <;> norm_num,
    gramZ_symm _⟩

/-- Coweights of `D_{k+2}`. -/
def ωD (k : ℕ) (j : Fin (k + 2)) : Fin (k + 2) → ℚ := fun t =>
  if j.val < k then (if t.val ≤ j.val then 1 else 0)
  else if j.val = k then (if t.val ≤ k then 1 / 2 else -1 / 2) else 1 / 2

lemma coweight_D (k : ℕ) : IsCoweight (dZ k) (ωD k) := by
  intro i j
  rw [castD]
  have := i.isLt; have := j.isLt
  by_cases h : i.val ≤ k
  · rw [dif_pos h, dot_ss]; simp only [ωD, Fin.ext_iff, Fin.val_last]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rw [dif_neg h, dot_sa]; simp only [ωD, Fin.ext_iff, Fin.val_last]
    split_ifs <;> first | (exfalso; omega) | norm_num

/-- The walk `0, 1, …, k, k − 1, k + 1` through `D_{k+2}`. -/
def walkD (k t : ℕ) : Fin (k + 2) :=
  if h : t ≤ k then ⟨t, by omega⟩ else if t = k + 1 then ⟨k - 1, by omega⟩ else Fin.last (k + 1)

lemma cutConn_D (k : ℕ) (hk : 1 ≤ k) : CutConn (gramZ (dZ k)) univ := by
  refine cutConn_of_walk (gramZ_symm _) (walkD k) (k + 2) (fun j => ?_) (fun t ht => ?_)
  · by_cases hj : j.val ≤ k
    · exact ⟨j.val, by omega, by rw [walkD, dif_pos hj]⟩
    · refine ⟨k + 2, le_rfl, ?_⟩
      rw [walkD, dif_neg (by omega), if_neg (by omega)]; exact Fin.ext (by simp <;> omega)
  · have key : ∀ a b : Fin (k + 2), walkD k t = a → walkD k (t + 1) = b →
        (a.val ≤ k ∧ b.val ≤ k ∧ (a.val = b.val + 1 ∨ b.val = a.val + 1)) ∨
        (b.val = k + 1 ∧ a.val + 2 = k + 1) → gramZ (dZ k) (walkD k t) (walkD k (t + 1)) ≠ 0 := by
      intro a b ha hb hab
      rw [ha, hb, gram_D']
      have := a.isLt; have := b.isLt
      simp only [Fin.ext_iff]
      split_ifs <;> first | (exfalso; omega) | norm_num
    by_cases h1 : t + 1 ≤ k
    · exact key ⟨t, by omega⟩ ⟨t + 1, by omega⟩ (by rw [walkD, dif_pos (by omega)])
        (by rw [walkD, dif_pos h1]) (Or.inl ⟨by simp <;> omega, by simp <;> omega, by simp⟩)
    · by_cases h2 : t = k
      · subst h2
        exact key ⟨t, by omega⟩ ⟨t - 1, by omega⟩ (by rw [walkD, dif_pos le_rfl])
          (by rw [walkD, dif_neg (by omega), if_pos rfl]) (Or.inl ⟨by simp, by simp <;> omega, by simp <;> omega⟩)
      · exact key ⟨k - 1, by omega⟩ (Fin.last (k + 1)) (by rw [walkD, dif_neg (by omega), if_pos (by omega)])
          (by rw [walkD, dif_neg (by omega), if_neg (by omega)]) (Or.inr ⟨by simp, by simp <;> omega⟩)

/-- The model of `D_{k+2}` (offsets `0`). -/
def mD (k : ℕ) : Model (Fin (k + 2)) (k + 2) := ofZ (dZ k) 0

/-! ### Sign changes -/

/-- Negate the coordinates in `S`. -/
def flip {r : ℕ} (S : Finset (Fin r)) (l : Fin r → ℚ) : Fin r → ℚ := fun t => if t ∈ S then -l t else l t

lemma exists_perm2 {r : ℕ} {x y a b : Fin r} (hxy : x ≠ y) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin r), σ x = a ∧ σ y = b := by
  refine ⟨(Equiv.swap x a).trans (Equiv.swap (Equiv.swap x a y) b), ?_, ?_⟩
  · simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    have : Equiv.swap x a y ≠ a := by
      intro h; apply hxy; exact ((Equiv.swap x a).injective (h.trans (Equiv.swap_apply_left x a).symm)).symm
    rw [Equiv.swap_apply_of_ne_of_ne this.symm hab]
  · simp

/-- The nodes `ν i` of `M` carry the roots of `D_{k+2}` with offset `0`. -/
def DStruct {k : ℕ} (M : Model J (k + 2)) (ν : Fin (k + 2) → J) : Prop :=
  ∀ i, M.α (ν i) = (fun t => (dZ k i t : ℚ)) ∧ M.c (ν i) = 0

section DS

variable {k : ℕ} {M : Model J (k + 2)} {ν : Fin (k + 2) → J}

lemma reach_DS_perm (h : DStruct M ν) (π : Equiv.Perm (Fin (k + 2))) (l : Fin (k + 2) → ℚ) :
    M.Reach l (l ∘ π) := by
  refine Model.reach_perm (n := k + 1) (fun a l => ?_) π l
  have hα : M.α (ν a.castSucc) = Pi.single a.castSucc 1 - Pi.single a.succ 1 := by
    rw [(h _).1, castD, dif_pos (by simp <;> omega)]; rfl
  rw [← M.refl_eq_swap (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne) hα (h _).2 l]
  exact Model.Reach.single l _

lemma reach_DS_flipLast (h : DStruct M ν) (l : Fin (k + 2) → ℚ) :
    M.Reach l (flip {⟨k, by omega⟩, Fin.last (k + 1)} l) := by
  have hne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp
  have hα : M.α (ν (Fin.last (k + 1))) = Pi.single ⟨k, by omega⟩ 1 + Pi.single (Fin.last (k + 1)) 1 := by
    rw [(h _).1, castD, dif_neg (by simp)]
  have h1 := Model.Reach.single (M := M) l (ν (Fin.last (k + 1)))
  rw [M.refl_eq_negswap hne hα (h _).2 l] at h1
  have := h1.trans (reach_DS_perm h (Equiv.swap ⟨k, by omega⟩ (Fin.last (k + 1))) _)
  convert this using 1
  funext t
  simp only [flip, Function.comp_apply, Equiv.swap_apply_def, mem_insert, mem_singleton]
  by_cases h1 : t = ⟨k, by omega⟩
  · subst h1; simp [hne, Ne.symm hne]
  · by_cases h2 : t = Fin.last (k + 1)
    · subst h2; simp [hne, Ne.symm hne]
    · simp [h1, h2]

lemma reach_DS_flipPair (h : DStruct M ν) {a b : Fin (k + 2)} (hab : a ≠ b) (l : Fin (k + 2) → ℚ) :
    M.Reach l (flip {a, b} l) := by
  have hne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) := by rw [Ne, Fin.ext_iff]; simp
  obtain ⟨σ, hσa, hσb⟩ := exists_perm2 hne hab
  have := ((reach_DS_perm h σ l).trans (reach_DS_flipLast h _)).trans (reach_DS_perm h σ.symm _)
  convert this using 1
  funext t
  simp only [flip, Function.comp_apply, mem_insert, mem_singleton, Equiv.apply_symm_apply]
  congr 1
  apply propext
  constructor
  · rintro (rfl | rfl)
    · left; rw [← hσa]; simp
    · right; rw [← hσb]; simp
  · rintro (h1 | h1)
    · left; rw [← hσa, ← h1]; simp
    · right; rw [← hσb, ← h1]; simp

lemma reach_DS_flipEven (h : DStruct M ν) : ∀ (S : Finset (Fin (k + 2))), Even S.card →
    ∀ l, M.Reach l (flip S l) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS l
    rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · convert Model.Reach.rfl' (M := M) l using 1
    · have hc : 1 ≤ (S.erase a).card := by
        rw [card_erase_of_mem ha]
        rcases hS with ⟨m, hm⟩
        have := card_pos.2 ⟨a, ha⟩; omega
      obtain ⟨b, hb⟩ := card_pos.1 hc
      have hba : b ≠ a := ne_of_mem_erase hb
      have hbS : b ∈ S := mem_of_mem_erase hb
      set T := (S.erase a).erase b
      have hT : T ⊂ S := (erase_ssubset hb).trans (erase_ssubset ha)
      have hTc : Even T.card := by
        have h1 : T.card + 2 = S.card := by
          show ((S.erase a).erase b).card + 2 = S.card
          have e1 := card_erase_of_mem hb; have e2 := card_erase_of_mem ha; omega
        rcases hS with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      have := (reach_DS_flipPair h hba.symm l).trans (ih T hT hTc _)
      convert this using 1
      funext t
      simp only [flip, mem_insert, mem_singleton, T, mem_erase]
      by_cases h1 : t = a
      · subst h1; simp [ha, hba.symm]
      · by_cases h2 : t = b
        · subst h2; simp [hbS, hba]
        · simp [h1, h2]

end DS

lemma dStruct_mD (k : ℕ) : DStruct (mD k) id := fun _ => ⟨rfl, rfl⟩


/-! ### `D̃_{k+2}` -/

/-- Roots of `D̃_{k+2}`: finite part `D_{k+2}`, affine root `α_none = −u_0 − u_1 = −θ`. -/
def dtZ (k : ℕ) : Option (Fin (k + 2)) → Fin (k + 2) → ℤ
  | some i => dZ k i
  | none => -(Pi.single 0 1 + Pi.single 1 1)

/-- The null vector of `D̃_{k+2}`: marks `1` at `none, 0, k, k + 1`, else `2`. -/
def dDt (k : ℕ) : Option (Fin (k + 2)) → ℤ
  | none => 1
  | some i => if i.val = 0 ∨ k ≤ i.val then 1 else 2

/-- Coweights of the finite part of `D̃_{k+2}`. -/
def ωDt (k : ℕ) : Option (Fin (k + 2)) → Fin (k + 2) → ℚ
  | none => 0
  | some j => ωD k j

/-- `θ = Σ_i d_i α_i = u_0 + u_1`. -/
lemma theta_D (k : ℕ) (hk : 1 ≤ k) (t : Fin (k + 2)) :
    ∑ i : Fin (k + 2), dDt k (some i) * dZ k i t = (if t.val = 0 then 1 else 0) + (if t.val = 1 then 1 else 0) := by
  set F : ℕ → ℤ := fun i => (if i = 0 ∨ k ≤ i then 1 else 2) *
    (if i ≤ k then (if t.val = i then 1 else 0) - (if t.val = i + 1 then 1 else 0)
     else (if t.val = k then 1 else 0) + (if t.val = k + 1 then 1 else 0)) with hF
  have h1 : ∀ i : Fin (k + 2), dDt k (some i) * dZ k i t = F i.val := fun i => by
    simp only [dDt, dZ_apply, hF]
  rw [sum_congr rfl fun i _ => h1 i, Fin.sum_univ_eq_sum_range F, sum_range_succ]
  have h2 : ∀ i ∈ range (k + 1), F i = (if t.val = i then (if i = 0 ∨ k ≤ i then 1 else 2) else 0) -
      (if t.val = i + 1 then (if i = 0 ∨ k ≤ i then 1 else 2) else 0) := by
    intro i hi
    rw [mem_range] at hi
    simp only [hF, if_pos (show i ≤ k by omega)]
    split_ifs <;> first | (exfalso; omega) | norm_num
  rw [sum_congr rfl h2, sum_sub_distrib, sum_ite_eq]
  simp only [mem_range]
  have h3 : ∑ i ∈ range (k + 1), (if t.val = i + 1 then (if i = 0 ∨ k ≤ i then (1 : ℤ) else 2) else 0) =
      if 1 ≤ t.val ∧ t.val ≤ k + 1 then (if t.val - 1 = 0 ∨ k ≤ t.val - 1 then 1 else 2) else 0 := by
    by_cases ht : 1 ≤ t.val ∧ t.val ≤ k + 1
    · rw [if_pos ht, sum_eq_single (t.val - 1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · rw [if_neg ht]; exact sum_eq_zero fun i hi => by rw [mem_range] at hi; rw [if_neg (by omega)]
  rw [h3]
  have := t.isLt
  simp only [hF]
  split_ifs <;> first | (exfalso; omega) | norm_num

lemma castNeg_sa {r : ℕ} (a b : Fin r) :
    (fun t => ((-(Pi.single a 1 + Pi.single b 1) : Fin r → ℤ) t : ℚ)) = -(Pi.single a 1 + Pi.single b 1) := by
  funext t; simp only [Pi.neg_apply, Int.cast_neg, Pi.add_apply, Int.cast_add, Pi.single_apply]
  split_ifs <;> simp

lemma gram_Dt_none_some (k : ℕ) (i : Fin (k + 2)) :
    gramZ (dtZ k) none (some i) = -(dZ k i 0 + dZ k i 1) := by
  rw [gramZ]; simp only [dtZ, Pi.neg_apply, neg_mul, sum_neg_distrib]; rw [sumZ_sa]

lemma affData_Dt (k : ℕ) (hk : 1 ≤ k) : AffData (gramZ (dtZ k)) (dDt k) := by
  have h01 : ((1 : Fin (k + 2)) : ℕ) = 1 := by simp
  refine affData_of_coweight (ω := ωDt k) (j₀ := none) ?_ ?_ ?_ rfl ?_ ?_ ?_
  · rintro (_ | i)
    · rw [gramZ]; simp only [dtZ, Pi.neg_apply, neg_mul, mul_neg, neg_neg]; rw [sumZ_sa]
      simp [Pi.single_apply, Fin.ext_iff, h01]
    · exact (gcm_D k).diag i
  · rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · rw [gram_Dt_none_some, dZ_apply, dZ_apply]; simp only [Fin.val_zero, h01]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · rw [gramZ_symm, gram_Dt_none_some, dZ_apply, dZ_apply]; simp only [Fin.val_zero, h01]
      split_ifs <;> first | (exfalso; omega) | norm_num
    · exact (gcm_D k).off i j (fun e => h (by rw [e]))
  · rintro (_ | i)
    · exact one_pos
    · simp only [dDt]; split_ifs <;> norm_num
  · intro t
    rw [Fintype.sum_option]
    simp only [dtZ]
    rw [theta_D k hk t]
    simp only [dDt, Pi.neg_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, h01]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · rintro (_ | i) (_ | j) hi hj
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · simp only [dtZ, ωDt, Option.some.injEq]; exact coweight_D k i j
  · rintro (_ | j) hj
    · exact absurd rfl hj
    · simp only [dtZ, ωDt, dDt]
      rw [castNeg_sa]
      have := j.isLt
      simp only [dot, Pi.neg_apply, Pi.add_apply, mul_neg, mul_add, sum_neg_distrib, sum_add_distrib]
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
      simp only [ωD, Fin.val_zero, h01]
      split_ifs <;> first | (exfalso; omega) | norm_num

/-- The model of `D̃_{k+2}` at level `−L`. -/
def mDt (k : ℕ) (L : ℚ) : Model (Option (Fin (k + 2))) (k + 2) := ofZ (dtZ k) (cAff L)

lemma dStruct_mDt (k : ℕ) (L : ℚ) : DStruct (mDt k L) some := fun _ => ⟨rfl, rfl⟩

lemma two_Dt (k : ℕ) (hk : 1 ≤ k) (L : ℚ) (i : Option (Fin (k + 2))) :
    dot ((mDt k L).α i) ((mDt k L).α i) = 2 := by
  have := isGram_ofZ (dtZ k) (cAff L) i i
  rw [(affData_Dt k hk).gcm.diag i] at this
  rw [mDt, ← this]; norm_num

lemma flip_add {r : ℕ} (S : Finset (Fin r)) (a b : Fin r → ℚ) : flip S (a + b) = flip S a + flip S b := by
  funext t; simp only [flip, Pi.add_apply]; split_ifs <;> ring

lemma flip_flip {r : ℕ} (S : Finset (Fin r)) (a : Fin r → ℚ) : flip S (flip S a) = a := by
  funext t; simp only [flip]; split_ifs <;> ring

lemma dot_neg_right {r : ℕ} (x y : Fin r → ℚ) : dot x (-y) = -dot x y := by
  simp [dot, sum_neg_distrib]

/-- The basic translation of `D̃_{k+2}`: `l ↦ l − L(u_0 + u_1)`. -/
lemma move_Dt_basic (k : ℕ) (hk : 1 ≤ k) (L : ℚ) :
    (mDt k L).IsMove ((-L) • (Pi.single 0 1 + Pi.single 1 1)) := by
  intro l
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by rw [Ne, Fin.ext_iff]; simp
  have hg := (reach_DS_perm (dStruct_mDt k L) (Equiv.swap 0 1) l).trans
    (reach_DS_flipPair (dStruct_mDt k L) h01 _)
  set g := flip {0, 1} (l ∘ Equiv.swap 0 1) with hgdef
  have g0 : g 0 = -l 1 := by simp [hgdef, flip]
  have g1 : g 1 = -l 0 := by simp [hgdef, flip]
  have gt : ∀ t, t ≠ 0 → t ≠ 1 → g t = l t := fun t h0 h1 => by
    simp [hgdef, flip, h0, h1, Equiv.swap_apply_of_ne_of_ne h0 h1]
  have hco : (mDt k L).coord g none = l 0 + l 1 - L := by
    simp only [Model.coord, mDt, ofZ, dtZ, cAff]
    rw [castNeg_sa, dot_neg_right, dot_sa, g0, g1]; ring
  have := hg.trans (Model.Reach.single _ none)
  convert this using 1
  funext t
  simp only [Model.refl, hco, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mDt, ofZ, dtZ, castNeg_sa, Pi.neg_apply, Pi.add_apply, Pi.single_apply]
  by_cases ht0 : t = 0
  · subst ht0; simp [h01, g0]; ring
  · by_cases ht1 : t = 1
    · subst ht1; simp [Ne.symm h01, g1]; ring
    · simp [ht0, ht1, gt t ht0 ht1]

/-- **Lemma 6.2(c) for `D̃_{k+2}`.** Translations by `L k`, `Σ k` even, are reachable. -/
lemma move_Dt (k : ℕ) (hk : 1 ≤ k) (L : ℚ) (v : Fin (k + 2) → ℤ) (hv : Even (∑ a, v a)) :
    (mDt k L).IsMove (L • fun t => (v t : ℚ)) := by
  have h2 := two_Dt k hk L
  have hD := dStruct_mDt k L
  have h01 : (0 : Fin (k + 2)) ≠ 1 := by rw [Ne, Fin.ext_iff]; simp
  set b2 : Fin (k + 2) := ⟨2, by omega⟩ with hb2
  have h12 : (1 : Fin (k + 2)) ≠ b2 := by rw [Ne, Fin.ext_iff]; simp [hb2]
  have h02 : (0 : Fin (k + 2)) ≠ b2 := by rw [Ne, Fin.ext_iff]; simp [hb2]
  have m1 : (mDt k L).IsMove (L • (Pi.single 0 1 + Pi.single 1 1)) := by
    have := (move_Dt_basic k hk L).neg h2; rwa [neg_smul, neg_neg] at this
  have m2 : (mDt k L).IsMove (L • (Pi.single 0 1 - Pi.single 1 1)) := by
    have := m1.map (g := flip {1, b2}) (h := flip {1, b2}) (flip_add _) (flip_flip _)
      (reach_DS_flipPair hD h12) (reach_DS_flipPair hD h12)
    convert this using 1
    funext t
    simp only [flip, mem_insert, mem_singleton, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
      smul_eq_mul]
    by_cases ht0 : t = 0
    · subst ht0; simp [h01, h02]
    · by_cases ht1 : t = 1
      · subst ht1; simp [h01.symm]
      · by_cases ht2 : t = b2
        · subst ht2; simp [h02.symm, h12.symm]
        · simp [ht0, ht1, ht2]
  have m3 : ∀ a, (mDt k L).IsMove (L • (Pi.single a 1 - Pi.single 0 1)) := by
    intro a
    by_cases ha : a = 0
    · subst ha; rw [sub_self, smul_zero]; exact Model.isMove_zero
    have := (m2.neg h2).perm (reach_DS_perm hD) (Equiv.swap 1 a)
    convert this using 1
    funext t
    simp only [Function.comp_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
      Equiv.swap_apply_def]
    by_cases ht0 : t = 0
    · subst ht0; simp [h01, Ne.symm ha]
    · by_cases hta : t = a
      · subst hta; by_cases h1 : t = 1
        · subst h1; simp [h01.symm]
        · simp [h1, ht0]
      · by_cases ht1 : t = 1
        · subst ht1; simp [h01.symm, hta, Ne.symm hta, ha]
        · simp [ht0, hta, ht1]
  obtain ⟨c, hc⟩ := hv
  have hdec : (L • fun t => (v t : ℚ)) = (∑ a, v a • (L • (Pi.single a 1 - Pi.single 0 1))) +
      c • (L • (Pi.single 0 1 + Pi.single 1 1) + L • (Pi.single 0 1 - Pi.single 1 1)) := by
    funext t
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
    simp only [Pi.single_apply, smul_eq_mul, zsmul_eq_mul]
    have hc' : (c : ℚ) + c = ∑ a, (v a : ℚ) := by exact_mod_cast hc.symm
    have e1 : ∑ a, (v a : ℚ) * (L * ((if t = a then 1 else 0) - if t = 0 then 1 else 0)) =
        ∑ a, (if t = a then L * v a else 0) - (L * if t = 0 then 1 else 0) * ∑ a, (v a : ℚ) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun a _ => ?_; split_ifs <;> ring
    rw [e1, sum_ite_eq, if_pos (mem_univ _), ← hc']
    by_cases ht0 : t = 0
    · subst ht0; simp [h01]; ring
    · by_cases ht1 : t = 1
      · subst ht1; simp [h01.symm]
      · simp [ht0, ht1]
  rw [hdec]
  exact (Model.IsMove.sum _ fun a _ => (m3 a).zsmul h2 (v a)).add ((m1.add m2).zsmul h2 c)

end QuiverMutation.SimpleDesc.EvictCoord
