import QuiverMutation.SimpleDesc.EvictBitsDen
import QuiverMutation.SimpleDesc.EvictSmallTot

/-!
# LEVICT bit sizes: the coordinates of the step-5 oracle (`LEVICT-PROOF.md` §6, §8.1, §8.2)

The model totals of the oracle (`totAC`, `totDC`, `totAtC2`, `totDtC2`; `EvictSort5Coord.lean`, `EvictSmallTot.lean`)
compute, from the model pairings `p` (`|p_j| ≤ P`), the coordinates `λ = Σ_j p_j ω_j` (`lamOf`; coweights with
entries `0`, `1`, `±1/2`, centred by `/(n+1)` for `Ã`), the level `L`, the keys `X = λ/L`, integer parts, fractional
parts, nearest integers and residuals, sorted / rotated lists of these, `μ = L·(entry)`, `v = λ − μ`, and the totals
`totAff ω d p L v` (`dot` products, `dot v v / 2`, a division by `L`) and their floors. Generic bounds (`DenB`):

* `dot_denB`, `lamOf_denB`, `totAff_denB` (with any `v` whose entries have a common denominator);
* coweight entries: `ωA_den`, `ωD_den`, `ωAt₀_den`, `ωDt_den`; `lamAt_denB` (centred `Ã` coordinates);
* lists: `listF_denB`, `rot_denB`, `ofFn_comp_denB` (sorted lists are permutations, `msortC_ofFn`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Finset EvictCoord

namespace DenB

variable {x : ℚ} {D M : ℤ}

lemma congrD {D' : ℤ} (h : DenB x D M) (e : D = D') : DenB x D' M := e ▸ h

lemma zero (hD : 0 < D) (hM : 0 ≤ M) : DenB 0 D M := ⟨hD, 0, by simp, by simpa using hM⟩

/-- Division by any integer (`x / 0 = 0`). -/
lemma div_int' (h : DenB x D M) (L : ℤ) : DenB (x / L) (D * max |L| 1) M := by
  rcases eq_or_ne L 0 with rfl | hL
  · simp only [Int.cast_zero, div_zero, abs_zero]
    exact zero (mul_pos h.1 (by norm_num)) h.nonneg
  · rw [max_eq_left (Int.one_le_abs hL)]; exact h.div_int hL

end DenB

/-- The dot product of two vectors with entrywise common denominators. -/
lemma dot_denB {r : ℕ} {x y : Fin r → ℚ} {Dx Dy Mx My : ℤ} (hx : ∀ t, DenB (x t) Dx Mx)
    (hy : ∀ t, DenB (y t) Dy My) (hD : 0 < Dx * Dy) : DenB (dot x y) (Dx * Dy) (r * (Mx * My)) := by
  unfold dot
  have := DenB.sum_const univ (fun t _ => (hx t).mul (hy t)) hD
  simpa using this

/-- **Coordinates** `λ = Σ_j p_j ω_j`. -/
lemma lamOf_denB {J : Type*} [Fintype J] {r : ℕ} {ω : J → Fin r → ℚ} {p : J → ℤ} {q a P : ℤ}
    (hω : ∀ j t, DenB (ω j t) q a) (hq : 0 < q) (hp : ∀ j, |p j| ≤ P) (t : Fin r) :
    DenB (lamOf ω p t) q (Fintype.card J * (P * a)) := by
  have e : lamOf ω p t = ∑ j, (p j : ℚ) * ω j t := by simp [lamOf, Finset.sum_apply]
  rw [e]
  have := DenB.sum_const univ (fun j _ => (DenB.int (p j) (hp j)).mul (hω j t)) (by rwa [one_mul])
  simpa using this

/-- **The totals of Lemma 6.4(b)** `t_j = ω_j·v + t₀ d_j`, `t₀ = (Σ_j p_j ω_j·v − v·v/2)/L`. -/
theorem totAff_denB {J : Type*} [Fintype J] {r : ℕ} {ω : J → Fin r → ℚ} {d p : J → ℤ} (Lz : ℤ) {v : Fin r → ℚ}
    {q a P Dv Mv : ℤ} (hω : ∀ j t, DenB (ω j t) q a) (hq : 0 < q) (hp : ∀ j, |p j| ≤ P)
    (hd : ∀ j, |d j| ≤ 2) (hv : ∀ t, DenB (v t) Dv Mv) (hDv : 0 < Dv) (j : J) :
    DenB (totAff ω d p (Lz : ℚ) v j) (q * Dv * (Dv * 2) * max |Lz| 1)
      (r * (a * Mv) * (Dv * 2 * max |Lz| 1) +
        (Fintype.card J * (P * (r * (a * Mv))) * (Dv * 2) + r * (Mv * Mv) * q) * 2) := by
  have hm : 0 < max |Lz| 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hdot : ∀ j', DenB (dot (ω j') v) (q * Dv) (r * (a * Mv)) := fun j' =>
    dot_denB (hω j') hv (mul_pos hq hDv)
  have hS1 : DenB (∑ j', (p j' : ℚ) * dot (ω j') v) (1 * (q * Dv)) (Fintype.card J * (P * (r * (a * Mv)))) := by
    have := DenB.sum_const univ (fun j' _ => (DenB.int (p j') (hp j')).mul (hdot j'))
      (by rw [one_mul]; exact mul_pos hq hDv)
    simpa using this
  have hvv := dot_denB hv hv (mul_pos hDv hDv)
  have hvv2 : DenB (dot v v / 2) (Dv * Dv * 2) (r * (Mv * Mv)) := by
    have := hvv.div_int (L := 2) (by norm_num)
    simpa using this
  have hN : DenB ((∑ j', (p j' : ℚ) * dot (ω j') v) - dot v v / 2) (q * Dv * (Dv * 2))
      (Fintype.card J * (P * (r * (a * Mv))) * (Dv * 2) + r * (Mv * Mv) * q) :=
    ((hS1.scale (by positivity : (0 : ℤ) < Dv * 2)).congrD (by ring)).sub
      ((hvv2.scale hq).congrD (by ring))
  have ht0 := (hN.div_int' Lz).mul (DenB.int (d j) (hd j))
  rw [mul_one] at ht0
  have hw := ((hdot j).scale (by positivity : (0 : ℤ) < Dv * 2 * max |Lz| 1)).congrD
    (show q * Dv * (Dv * 2 * max |Lz| 1) = q * Dv * (Dv * 2) * max |Lz| 1 by ring)
  have e : totAff ω d p (Lz : ℚ) v j = dot (ω j) v +
      ((∑ j', (p j' : ℚ) * dot (ω j') v) - dot v v / 2) / (Lz : ℚ) * (d j : ℚ) := rfl
  rw [e]
  exact hw.add ht0

/-! ### Coweight entries -/

lemma ωA_den (m : ℕ) (j : Fin m) (t : Fin (m + 1)) : DenB (ωA m j t) 1 1 := by
  unfold ωA; split_ifs
  · exact ⟨one_pos, 1, by simp, by norm_num⟩
  · exact ⟨one_pos, 0, by simp, by norm_num⟩

lemma ωD_den (k : ℕ) (j t : Fin (k + 2)) : DenB (ωD k j t) 2 2 := by
  unfold ωD; split_ifs
  · exact ⟨two_pos, 2, by norm_num, by norm_num⟩
  · exact ⟨two_pos, 0, by norm_num, by norm_num⟩
  · exact ⟨two_pos, 1, by norm_num, by norm_num⟩
  · exact ⟨two_pos, -1, by norm_num, by norm_num⟩
  · exact ⟨two_pos, 1, by norm_num, by norm_num⟩

lemma ωAt₀_den (n : ℕ) (j : Option (Fin n)) (t : Fin (n + 1)) : DenB (ωAt₀ n j t) 1 1 := by
  rcases j with _ | j
  · exact ⟨one_pos, 0, by simp [ωAt₀], by norm_num⟩
  · exact ωA_den n j t

lemma ωDt_den (k : ℕ) (j : Option (Fin (k + 2))) (t : Fin (k + 2)) : DenB (ωDt k j t) 2 2 := by
  rcases j with _ | j
  · exact ⟨two_pos, 0, by simp [ωDt], by norm_num⟩
  · exact ωD_den k j t

/-- **Centred `Ã_n` coordinates**: denominators dividing `n + 1`. -/
lemma lamAt_denB (n : ℕ) {p : Option (Fin n) → ℤ} {P : ℤ} (hp : ∀ j, |p j| ≤ P) (t : Fin (n + 1)) :
    DenB (lamAt n p t) (n + 1) (2 * (n + 1) * (n * P)) := by
  have hP : 0 ≤ P := le_trans (abs_nonneg _) (hp none)
  have hl0 : ∀ u, DenB (lamOf (ωA n) (fun j => p (some j)) u) 1 (n * (P * 1)) := fun u => by
    have := lamOf_denB (ωA_den n) one_pos (p := fun j => p (some j)) (fun j => hp _) u
    simpa using this
  have hsum : DenB (∑ u, lamOf (ωA n) (fun j => p (some j)) u) 1 ((n + 1) * (n * (P * 1))) := by
    have := DenB.sum_const univ (fun u _ => hl0 u) one_pos
    simpa using this
  have hn1 : ((n : ℤ) + 1) ≠ 0 := by positivity
  have hdiv := hsum.div_int hn1
  rw [abs_of_pos (by positivity : (0 : ℤ) < (n : ℤ) + 1), one_mul] at hdiv
  have hsc := (hl0 t).scale (by positivity : (0 : ℤ) < (n : ℤ) + 1)
  rw [one_mul] at hsc
  have e : lamAt n p t = lamOf (ωA n) (fun j => p (some j)) t -
      (∑ u, lamOf (ωA n) (fun j => p (some j)) u) / (((n : ℤ) + 1 : ℤ) : ℚ) := by
    simp [lamAt]
  rw [e]
  exact (hsc.sub hdiv).mono (by nlinarith)

/-! ### Lists -/

lemma listF_denB {l : List ℚ} {D M : ℤ} (hl : ∀ y ∈ l, DenB y D M) (hD : 0 < D) (hM : 0 ≤ M) (r : ℕ)
    (t : Fin r) : DenB (EvictSort5.listF l r t) D M := by
  unfold EvictSort5.listF
  rw [List.getD_eq_getElem?_getD]
  rcases h : l[(t : ℕ)]? with _ | y
  · simpa using DenB.zero hD hM
  · exact hl y (List.mem_of_getElem? h)

lemma rot_denB {F : List ℚ} {D M : ℤ} (hF : ∀ y ∈ F, DenB y D M) (N s : ℕ) :
    ∀ y ∈ rot F N s, DenB y D (M + D) := by
  intro y hy
  rcases List.mem_append.1 hy with h | h
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
    have h1 := hF z (List.mem_of_mem_drop hz)
    have h2 : DenB (1 : ℚ) D D := ⟨h1.1, D, by simp, le_of_eq (abs_of_pos h1.1)⟩
    exact h1.sub h2
  · have h1 := hF y (List.mem_of_mem_take h)
    exact h1.mono (by linarith [h1.1])

lemma ofFn_comp_denB {r : ℕ} {f : Fin r → ℚ} {D M : ℤ} (hf : ∀ t, DenB (f t) D M) (σ : Equiv.Perm (Fin r)) :
    ∀ y ∈ List.ofFn (f ∘ σ), DenB y D M := by
  intro y hy
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hy
  exact hf _

end QuiverMutation.SimpleDesc.Evict
