import QuiverMutation.SimpleDesc.Graph
import QuiverMutation.Affine.Classes

/-!
# SDESC: affine blocks (§3, Lemmas 3.1–3.3)

For a symmetric generalized Cartan matrix `G` (library `UGFinite.GCM`) and a set `J`:

* `AffB G J d`: `J` is an affine block (cut-connected, positive semidefinite on `J`) with null vector `d`, which is
  positive on `J` and generates all integer null vectors supported on `J` (so `d` is primitive);
* `rowsum_zero_of_psd`: a norm-zero vector of a PSD block is a null vector on the block;
* `kernel_sign`: a nonzero null vector of a connected PSD block is positive or negative on the block;
* `exists_affB` (**Lemma 3.2**): a connected PSD block that is not positive definite is affine;
* `affB_eq_of_psd` (**Lemma 3.3**): an affine block inside a connected PSD block is the whole block.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Row sum `(G v)_j`. -/
def gv (G : Matrix ι ι ℤ) (v : ι → ℤ) (j : ι) : ℤ := ∑ c, G j c * v c

/-- PSD on vectors supported in `J` (library `UGStrategy.PSDon`, restated). -/
def PSDJ (G : Matrix ι ι ℤ) (J : Finset ι) : Prop := ∀ x : ι → ℤ, (∀ c, c ∉ J → x c = 0) → 0 ≤ Q G x x

/-- **Affine block** `J` with primitive positive null vector `d`. -/
structure AffB (G : Matrix ι ι ℤ) (J : Finset ι) (d : ι → ℤ) : Prop where
  conn : CutConn G J
  psd : PSDJ G J
  supp : ∀ c, c ∉ J → d c = 0
  pos : ∀ c ∈ J, 0 < d c
  null : ∀ j ∈ J, gv G d j = 0
  gen : ∀ v : ι → ℤ, (∀ c, c ∉ J → v c = 0) → (∀ j ∈ J, gv G v j = 0) → ∃ m : ℤ, v = m • d

variable {G : Matrix ι ι ℤ}

lemma Q_eq_sum_gv (hG : GCM G) (x y : ι → ℤ) : Q G x y = ∑ j, x j * gv G y j := by
  unfold Q gv
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma Q_ev_left (hG : GCM G) (j : ι) (y : ι → ℤ) : Q G (Pi.single j 1) y = gv G y j := by
  rw [Q_eq_sum_gv hG]
  simp [Pi.single_apply]

lemma Q_self_of_null (hG : GCM G) {J : Finset ι} {x : ι → ℤ} (hx : ∀ c, c ∉ J → x c = 0)
    (hnull : ∀ j ∈ J, gv G x j = 0) : Q G x x = 0 := by
  rw [Q_eq_sum_gv hG]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ J
  · rw [hnull j hj, mul_zero]
  · rw [hx j hj, zero_mul]

/-- A norm-zero vector of a PSD block is a null vector on the block. -/
lemma rowsum_zero_of_psd (hG : GCM G) {J : Finset ι} (hpsd : PSDJ G J) {x : ι → ℤ}
    (hx : ∀ c, c ∉ J → x c = 0) (hz : Q G x x = 0) : ∀ j ∈ J, gv G x j = 0 := by
  intro j hj
  rw [← Q_ev_left hG, Q_symm hG]
  by_contra hne
  set y : ι → ℤ := Pi.single j 1
  have hy : ∀ c, c ∉ J → y c = 0 := fun c hc => by
    have hcj : c ≠ j := fun e => hc (e ▸ hj)
    simp [y, Pi.single_apply, hcj]
  set t : ℤ := -(Q G y y + 1) * Q G x y
  have h := hpsd (t • x + y) (fun c hc => by simp [hx c hc, hy c hc])
  rw [Q_add_self hG, Q_smul_left, Q_smul_right, Q_smul_left, hz] at h
  have hyy := hpsd y hy
  have hsq : 0 < Q G x y * Q G x y := mul_self_pos.2 hne
  have : t * Q G x y = -(Q G y y + 1) * (Q G x y * Q G x y) := by simp only [t]; ring
  nlinarith

/-- A nonnegative nonzero null vector of a connected block is positive on the block. -/
lemma pos_of_null (hG : GCM G) {J : Finset ι} (hJ : CutConn G J) {u : ι → ℤ} (hu0 : ∀ c, 0 ≤ u c)
    (hu : ∀ c, c ∉ J → u c = 0) (hnull : ∀ j ∈ J, gv G u j = 0) (hne : u ≠ 0) : ∀ c ∈ J, 0 < u c := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨c0, hc0, hc0u⟩ := hno
  set A := J.filter fun c => u c = 0
  have hA : A ⊆ J := filter_subset _ _
  have hAne : A.Nonempty := ⟨c0, mem_filter.2 ⟨hc0, le_antisymm hc0u (hu0 c0)⟩⟩
  have hAJ : A ≠ J := by
    intro e; apply hne; funext c
    by_cases hc : c ∈ J
    · have : c ∈ A := e ▸ hc
      exact (mem_filter.1 this).2
    · exact hu c hc
  obtain ⟨j, hjA, l, hl, hjl⟩ := hJ A hA hAne hAJ
  rw [mem_sdiff] at hl
  have hj := mem_filter.1 hjA
  have hlpos : 0 < u l := lt_of_le_of_ne (hu0 l) (fun e => hl.2 (mem_filter.2 ⟨hl.1, e.symm⟩))
  have hjl' : j ≠ l := fun e => hl.2 (e ▸ hjA)
  have hGjl : G j l < 0 := lt_of_le_of_ne (hG.off j l hjl') hjl
  have hsum := hnull j hj.1
  unfold gv at hsum
  have : ∑ c, G j c * u c ≤ G j l * u l := by
    rw [← Finset.sum_erase_add _ _ (mem_univ l)]
    have : ∑ c ∈ univ.erase l, G j c * u c ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      by_cases hcj : c = j
      · rw [hcj, hj.2, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (hG.off j c (Ne.symm hcj)) (hu0 c)
    linarith
  nlinarith

/-- A nonzero null vector of a connected PSD block is positive or negative on the block. -/
lemma kernel_sign (hG : GCM G) {J : Finset ι} (hJ : CutConn G J) (hpsd : PSDJ G J) {u : ι → ℤ}
    (hu : ∀ c, c ∉ J → u c = 0) (hnull : ∀ j ∈ J, gv G u j = 0) (hne : u ≠ 0) :
    (∀ c ∈ J, 0 < u c) ∨ (∀ c ∈ J, u c < 0) := by
  set a : ι → ℤ := fun c => |u c|
  have ha : ∀ c, c ∉ J → a c = 0 := fun c hc => by simp [a, hu c hc]
  have hQa : Q G a a = 0 := le_antisymm
    ((Affine.Q_abs_le hG u).trans (le_of_eq (Q_self_of_null hG hu hnull))) (hpsd a ha)
  have hnulla := rowsum_zero_of_psd hG hpsd ha hQa
  set v : ι → ℤ := u + a
  have hv : ∀ c, c ∉ J → v c = 0 := fun c hc => by simp [v, hu c hc, ha c hc]
  have hnullv : ∀ j ∈ J, gv G v j = 0 := fun j hj => by
    have h1 := hnull j hj; have h2 := hnulla j hj
    unfold gv at h1 h2 ⊢
    simp only [v, Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  by_cases hv0 : v = 0
  · right
    have hapos := pos_of_null hG hJ (fun c => abs_nonneg _) ha hnulla (by
      intro h0; apply hne; funext c; have := congrFun h0 c; simpa [a] using this)
    intro c hc
    have e := congrFun hv0 c
    simp only [v, a, Pi.add_apply, Pi.zero_apply] at e
    have := hapos c hc
    simp only [a] at this
    rcases abs_cases (u c) with h | h <;> linarith [h.1]
  · left
    have hvpos := pos_of_null hG hJ (fun c => by simp only [v, a, Pi.add_apply]; linarith [neg_abs_le (u c)])
      hv hnullv hv0
    intro c hc
    have := hvpos c hc
    simp only [v, a, Pi.add_apply] at this
    rcases abs_cases (u c) with h | h <;> linarith [h.1]

/-- **Lemma 3.2.** A connected PSD block that is not positive definite is affine. -/
lemma exists_affB (hG : GCM G) {J : Finset ι} (hJ : CutConn G J) (hpsd : PSDJ G J)
    (hnpd : ¬ PDon G J) : ∃ d, AffB G J d := by
  classical
  simp only [PDon, not_forall, not_lt] at hnpd
  obtain ⟨x, hx, hx0, hQ⟩ := hnpd
  have hQ0 : Q G x x = 0 := le_antisymm hQ (hpsd x hx)
  have hnullx := rowsum_zero_of_psd hG hpsd hx hQ0
  have hJne : J.Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; subst h
    exact hx0 (funext fun c => hx c (by simp))
  obtain ⟨j0, hj0⟩ := hJne
  -- positive null vectors
  let Pd : ℕ → Prop := fun m => ∃ d : ι → ℤ, (∀ c, c ∉ J → d c = 0) ∧ (∀ j ∈ J, gv G d j = 0) ∧
    (∀ c ∈ J, 0 < d c) ∧ d j0 = m
  have hex : ∃ m, Pd m := by
    rcases kernel_sign hG hJ hpsd hx hnullx hx0 with h | h
    · exact ⟨(x j0).toNat, x, hx, hnullx, h, by rw [Int.toNat_of_nonneg (h j0 hj0).le]⟩
    · refine ⟨(-x j0).toNat, -x, fun c hc => by simp [hx c hc], fun j hj => ?_, fun c hc => by
        simp; exact h c hc, by simp only [Pi.neg_apply]; rw [Int.toNat_of_nonneg (by linarith [h j0 hj0])]⟩
      have := hnullx j hj; unfold gv at this ⊢; simp [this]
  obtain ⟨d, hds, hdn, hdp, hdj⟩ := Nat.find_spec hex
  refine ⟨d, hJ, hpsd, hds, hdp, hdn, fun v hv hvn => ?_⟩
  -- division with remainder at `j0`
  set q := v j0 / d j0
  set u := v - q • d
  have hu : ∀ c, c ∉ J → u c = 0 := fun c hc => by simp [u, hv c hc, hds c hc]
  have hun : ∀ j ∈ J, gv G u j = 0 := fun j hj => by
    have h1 := hvn j hj; have h2 := hdn j hj
    unfold gv at h1 h2 ⊢
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, h1]
    rw [show ∑ c, G j c * (q * d c) = q * ∑ c, G j c * d c by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring, h2]; ring
  have hdj0 := hdp j0 hj0
  have hr0 : 0 ≤ u j0 := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := Int.emod_nonneg (v j0) (ne_of_gt hdj0)
    have := Int.emod_def (v j0) (d j0)
    linarith [mul_comm q (d j0)]
  have hr1 : u j0 < d j0 := by
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := Int.emod_lt_of_pos (v j0) hdj0
    have := Int.emod_def (v j0) (d j0)
    linarith [mul_comm q (d j0)]
  by_cases hu0 : u = 0
  · refine ⟨q, ?_⟩
    funext c; have := congrFun hu0 c
    simp only [u, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]; linarith
  · exfalso
    rcases kernel_sign hG hJ hpsd hu hun hu0 with h | h
    · have hm : Pd (u j0).toNat := ⟨u, hu, hun, h, by rw [Int.toNat_of_nonneg hr0]⟩
      have := Nat.find_min' hex hm
      omega
    · have := h j0 hj0; omega

/-- **Lemma 3.3.** An affine block inside a connected PSD block is the whole block. -/
lemma affB_eq_of_psd (hG : GCM G) {K C : Finset ι} {d : ι → ℤ} (hK : AffB G K d) (hKne : K.Nonempty)
    (hKC : K ⊆ C) (hC : CutConn G C) (hpsd : PSDJ G C) : K = C := by
  by_contra hne
  obtain ⟨j, hjK, l, hl, hjl⟩ := hC K hKC hKne hne
  rw [mem_sdiff] at hl
  set w : ι → ℤ := (2 : ℤ) • d + Pi.single l 1
  have hw : ∀ c, c ∉ C → w c = 0 := fun c hc => by
    have hcK : c ∉ K := fun h => hc (hKC h)
    have hcl : c ≠ l := fun e => hc (e ▸ hl.1)
    simp [w, hK.supp c hcK, Pi.single_apply, hcl]
  have h := hpsd w hw
  have hdd : Q G d d = 0 := Q_self_of_null hG hK.supp hK.null
  have hdl : Q G d (Pi.single l 1) ≤ -1 := by
    rw [Q_symm hG, Q_ev_left hG]
    unfold gv
    rw [← Finset.sum_erase_add _ _ (mem_univ j)]
    have hjl' : l ≠ j := fun e => hl.2 (e ▸ hjK)
    have h1 : ∑ c ∈ univ.erase j, G l c * d c ≤ 0 := by
      refine Finset.sum_nonpos fun c hc => ?_
      by_cases hcK : c ∈ K
      · have hcl : l ≠ c := fun e => hl.2 (e ▸ hcK)
        exact mul_nonpos_of_nonpos_of_nonneg (hG.off l c hcl) (hK.pos c hcK).le
      · rw [hK.supp c hcK, mul_zero]
    have h2 : G l j ≤ -1 := by
      have := hG.off l j hjl'
      rw [hG.symm] at hjl
      omega
    have h3 := hK.pos j hjK
    nlinarith
  have hll : Q G (Pi.single l 1) (Pi.single l 1) = 2 := by
    rw [Q_ev_left hG]; unfold gv; simp [Pi.single_apply, hG.diag]
  simp only [w] at h
  rw [Q_add_self hG, Q_smul_left, Q_smul_right, hdd, hll, Q_smul_left] at h
  linarith

end QuiverMutation.SimpleDesc
