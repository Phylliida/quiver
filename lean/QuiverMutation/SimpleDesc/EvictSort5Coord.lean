import QuiverMutation.SimpleDesc.EvictSort5Model
import QuiverMutation.SimpleDesc.EvictCoordBucket
import QuiverMutation.SimpleDesc.EvictCoordCostD

/-!
# LEVICT step 5: the model totals with step counts (`LEVICT-PROOF.md` §6, §8.1 "step 5")

Costed versions of the totals of the four coordinate procedures (`coordA`, `coordD`, `coordAt`, `coordDt`):
* the coordinates `λ` by running sums (`A`: `EvictCoord.suffix`; `D`: `sufB`, running differences with the
  last pair, `lamD_list` — gap 2 of LEVICT4a);
* the sort: `A` — the run merge if `λ` has at most five runs (Lemma 6.5), else merge sort (`sortSelC`); `D` — the
  split run merge `stepDC` if `λ` has at most five runs, else merge sort of `−|λ|`; the affine types — merge sort
  (`msortC`) of the fractional parts (`Ã`, then the rotation `rot`) or of `−|ρ|` (`D̃`);
* the final totals by the closed formulas (prefix sums of `λ − λ'`, Lemma 6.4), linear in `m`.
`*_val`: the values are the totals of the procedures of `EvictCoord*`.
-/

namespace QuiverMutation.SimpleDesc.EvictSort5

open Finset QuiverMutation.Costed EvictCoord

/-- A list read as a function on `Fin r` (missing entries `0`). -/
def listF (l : List ℚ) (r : ℕ) : Fin r → ℚ := fun t => l.getD t 0

lemma listF_ofFn {r : ℕ} (f : Fin r → ℚ) : listF (List.ofFn f) r = f := by
  funext t; simp [listF, List.getD_eq_getElem?_getD]

/-- Sort by the run merge if there are at most four descents (five runs), else by merge sort (the descent count:
`r` steps). -/
def sortSelC (l : List ℚ) : Costed (List ℚ) := do
  tick l.length
  if desc l ≤ 4 then sortRunsC l else msortC l

lemma sortSelC_ofFn {r : ℕ} (f : Fin r → ℚ) : (sortSelC (List.ofFn f)).val = List.ofFn (f ∘ Tuple.sort f) := by
  simp only [sortSelC, val_bind, val_tick]
  split_ifs
  · exact sortRunsC_ofFn f
  · exact msortC_ofFn f

/-! ### `A_m` -/

/-- **Total of `A_m`**: running sums (`m + 1`), the sort, `λ − λ'` and its prefix sums with floors (`3m + 3`). -/
def totAC (m : ℕ) (p : Fin m → ℤ) : Costed (Fin m → ℤ) := do
  tick (m + 1)
  let lam := suffix (List.ofFn fun j => (p j : ℚ))
  let μ ← sortSelC lam
  tick (3 * m + 3)
  pure fun j => ⌊dot (ωA m j) (listF lam (m + 1) - listF μ (m + 1))⌋

theorem totAC_val (m : ℕ) (p : Fin m → ℤ) : (totAC m p).val = (coordA m p).1 := by
  simp only [totAC, val_bind, val_tick, val_pure]
  rw [suffix_lamA, sortSelC_ofFn, listF_ofFn, listF_ofFn]
  rfl

/-! ### `D_{k+2}` -/

/-- Suffix sums on top of a base value `b`. -/
def sufB (b : ℚ) : List ℚ → List ℚ
  | [] => [b]
  | a :: l => (a + (sufB b l).headD 0) :: sufB b l

lemma sufB_ofFn (b : ℚ) : ∀ {m : ℕ} (q : Fin m → ℚ),
    sufB b (List.ofFn q) = List.ofFn (fun t : Fin (m + 1) => b + ∑ j : Fin m, if t.val ≤ j.val then q j else 0)
  | 0, q => by simp [sufB]
  | m + 1, q => by
    rw [List.ofFn_succ, sufB, sufB_ofFn b (fun i : Fin m => q i.succ), List.ofFn_succ (n := m + 1)]
    congr 1
    · rw [List.ofFn_succ, List.headD_cons, Fin.sum_univ_succ]
      simp
      ring
    · congr 1; funext t
      rw [Fin.sum_univ_succ]; simp [Fin.val_succ]

/-- The `D_{k+2}` coordinates by running differences: `λ_{k+1} = (p_{k+1} − p_k)/2`, `λ_k = (p_k + p_{k+1})/2`,
`λ_t = p_t + λ_{t+1}` (`k + 4` steps). -/
def lamD_list (k : ℕ) (p : Fin (k + 2) → ℤ) : List ℚ :=
  sufB (((p ⟨k, by omega⟩ : ℚ) + p (Fin.last (k + 1))) / 2) (List.ofFn fun j : Fin k => (p (Fin.castLE (by omega) j) : ℚ))
    ++ [((p (Fin.last (k + 1)) : ℚ) - p ⟨k, by omega⟩) / 2]

lemma lamD_list_eq (k : ℕ) (p : Fin (k + 2) → ℤ) : lamD_list k p = List.ofFn (lamOf (ωD k) p) := by
  rw [lamD_list, sufB_ofFn]
  rw [show List.ofFn (lamOf (ωD k) p) = List.ofFn (fun t : Fin (k + 1) => lamOf (ωD k) p t.castSucc) ++
      [lamOf (ωD k) p (Fin.last (k + 1))] from List.ofFn_succ' _ |>.trans (by simp [List.concat_eq_append])]
  congr 1
  · congr 1; funext t
    simp only [lamOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ωD]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ht := t.isLt
    simp only [Fin.val_castSucc, Fin.val_last, lt_self_iff_false, if_false,
      show (k + 1 < k) = False from by simp, show ¬ (k + 1 = k) from by omega]
    have e1 : ∀ j : Fin k, ((j : ℕ) < k) = True := fun j => by simp [j.isLt]
    simp only [e1, if_true, show (t : ℕ) ≤ k from by omega]
    have e2 : (Fin.last k : Fin (k + 1)).castSucc = (⟨k, by omega⟩ : Fin (k + 2)) := Fin.ext (by simp)
    have e3 : ∀ j : Fin k, (Fin.castLE (by omega : k ≤ k + 2) j) = j.castSucc.castSucc := fun j => Fin.ext rfl
    simp only [e3, e2, mul_ite, mul_one, mul_zero]
    ring
  · congr 1
    simp only [lamOf, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ωD]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last,  show ¬ (k + 1 < k) from by omega,
      show ¬ (k + 1 = k) from by omega, if_false, show ¬ (k + 1 ≤ k) from by omega]
    have e1 : ∀ j : Fin k, ¬ (k + 1 ≤ (j : ℕ)) := fun j => by omega
    simp only [e1, if_false, mul_zero, Finset.sum_const_zero, zero_add, lt_irrefl]
    have e2 : (Fin.last k : Fin (k + 1)).castSucc = (⟨k, by omega⟩ : Fin (k + 2)) := Fin.ext (by simp)
    rw [e2]; simp; ring

/-- **Total of `D_{k+2}`**: running differences (`k + 4`), `−|λ|` sorted (split run merge if at most five runs,
else merge sort of `−|λ|`, `k + 2` steps to map), the parity (`k + 2`) and the sign of the last entry, `λ − λ'` with
prefix sums and floors (`4k + 8`). -/
def totDC (k : ℕ) (p : Fin (k + 2) → ℤ) : Costed (Fin (k + 2) → ℤ) := do
  tick (k + 4)
  let lam := lamD_list k p
  let s ← if desc lam ≤ 4 then stepDC lam else do tick (k + 2); msortC (lam.map negAbs)
  tick (5 * k + 10)
  let l := listF lam (k + 2)
  let sF := listF s (k + 2)
  let μ := if Even (univ.filter fun t => 0 < l t).card then sF
    else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
  pure fun j => ⌊dot (ωD k j) (l - μ)⌋

theorem totDC_val (k : ℕ) (p : Fin (k + 2) → ℤ) : (totDC k p).val = (coordD k p).1 := by
  unfold totDC
  rw [lamD_list_eq]
  by_cases h : desc (List.ofFn (lamOf (ωD k) p)) ≤ 4
  · rw [if_pos h]
    simp only [val_bind, val_tick, val_pure]
    rw [stepDC_val, listF_ofFn, listF_ofFn]; rfl
  · rw [if_neg h]
    simp only [val_bind, val_tick, val_pure]
    rw [List.map_ofFn, msortC_ofFn, listF_ofFn, listF_ofFn]; rfl

/-! ### `Ã_n` -/

/-- **Total of `Ã_n`**: centred coordinates, level, `X = λ/L`, floors and fractional parts (`5n + 8`); merge sort of
the fractional parts; the rotation, `λ' = L·ρ'` and the totals of Lemma 6.4(b) (prefix sums, `t₀`, floors:
`8n + 12`). -/
def totAtC (n : ℕ) (p : Option (Fin n) → ℤ) : Costed (Option (Fin n) → ℤ) := do
  tick (5 * n + 8)
  let L := levAt n p
  let l := lamAt n p
  let fr ← msortC (List.ofFn fun t => frac (l t / L))
  tick (8 * n + 12)
  let s := (-∑ t, ⌊l t / L⌋).toNat
  let μ : Fin (n + 1) → ℚ := fun t => L * listF (rot fr (n + 1) s) (n + 1) t
  pure fun j => ⌊totAff (ωAt₀ n) (dAt n) p L (l - μ) j⌋

theorem totAtC_val (n : ℕ) (p : Option (Fin n) → ℤ) (hL : levAt n p ≠ 0) :
    (totAtC n p).val = (coordAt n p).1 := by
  simp only [totAtC, val_bind, val_pure]
  set L := levAt n p
  set l := lamAt n p
  rw [msortC_ofFn]
  set B : ℕ := ∑ t, lv (l t / L)
  have hB : ∀ t, lv (l t / L) ≤ B := fun t =>
    Finset.single_le_sum (f := fun u => lv (l u / L)) (fun _ _ => Nat.zero_le _) (mem_univ t)
  have h := atSort_bucket n hL l B hB
  rw [bucketC_val _ B hB] at h
  rw [← h, listF_ofFn]
  have hμ : (fun t => L * (atSort n L l t / L)) = atSort n L l := by
    funext t; field_simp
  simp only [coordAt]
  rw [hμ]

/-! ### `D̃_{k+2}` -/

/-- **Total of `D̃_{k+2}`**: running differences, level, `X`, nearest integers, residuals, a largest residual by
a scan (ties: last index), the parity correction (`8k + 20`); merge sort of `−|ρ|`; the parity of the signs, the
last sign, `λ − λ'` and the totals of Lemma 6.4(b) (`8k + 20`). -/
def totDtC (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : Costed (Option (Fin (k + 2)) → ℤ) := do
  tick (8 * k + 20)
  let L := levDt k p
  let l := lamOf (ωD k) (fun j => p (some j))
  let ρ : Fin (k + 2) → ℚ := fun t => l t - L * dtShift k L l t
  let s ← msortC (List.ofFn fun t => -|ρ t|)
  tick (8 * k + 20)
  let sF := listF s (k + 2)
  let μ := if Even (univ.filter fun t => 0 < ρ t).card then sF
    else Function.update sF (Fin.last (k + 1)) (-(sF (Fin.last (k + 1))))
  pure fun j => ⌊totAff (ωDt k) (dDt k) p L (l - μ) j⌋

theorem totDtC_val (k : ℕ) (p : Option (Fin (k + 2)) → ℤ) : (totDtC k p).val = (coordDt k p).1 := by
  simp only [totDtC, val_bind, val_pure]
  rw [msortC_ofFn, listF_ofFn]
  rfl

end QuiverMutation.SimpleDesc.EvictSort5
