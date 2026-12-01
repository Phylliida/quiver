import QuiverMutation.NormRoute.Words
import QuiverMutation.SmallCancel.FreeProd.Cert

/-!
# Window certificates for the σ-closed families in `R` (norm route, N1)

`docs/size-reduction/NORM-ROUTE-BRIEF.md`. Window injectivity is certified by sorting the window codes
(`encW`) with a fuel-bounded merge sort (`msortF`, a permutation for every fuel) and checking the result strictly
increasing (`decide +kernel`, `O(N log N)` comparisons).

* `mergeF`, `msortF`, `msortF_perm`, **`nodup_of_msortF`**, **`winHyp_of_sorted`**;
* the Collatz family: six `XY`-words (`ξCol`), `hCol = jred ∘ expandJ`, **`winHyp_col : WinHyp (hh hCol) 146 23`**,
  `hCol_reduced`;
* the KLR family (four of the Collatz words): **`winHyp_klrN : WinHyp (hh hKLRn) 146 23`**, `hKLRn_reduced`.
-/

namespace NormRoute

open SmallCancel SmallCancel.FP

/-- Fuel-bounded merge. -/
def mergeF : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | f + 1, x :: xs, y :: ys => if x ≤ y then x :: mergeF f xs (y :: ys) else y :: mergeF f (x :: xs) ys

theorem mergeF_perm : ∀ (f : ℕ) (xs ys : List ℕ), (mergeF f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => by simp [mergeF]
  | _ + 1, x :: xs, [] => by simp [mergeF]
  | f + 1, x :: xs, y :: ys => by
    unfold mergeF
    split_ifs
    · exact (mergeF_perm f xs (y :: ys)).cons x
    · exact ((mergeF_perm f (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- Fuel-bounded merge sort. -/
def msortF : ℕ → List ℕ → List ℕ
  | 0, l => l
  | f + 1, l => if l.length ≤ 1 then l else
      mergeF l.length (msortF f (l.take (l.length / 2))) (msortF f (l.drop (l.length / 2)))

theorem msortF_perm : ∀ (f : ℕ) (l : List ℕ), (msortF f l).Perm l
  | 0, l => List.Perm.refl _
  | f + 1, l => by
    unfold msortF
    split_ifs
    · exact List.Perm.refl _
    · refine (mergeF_perm _ _ _).trans ?_
      have := (msortF_perm f (l.take (l.length / 2))).append (msortF_perm f (l.drop (l.length / 2)))
      rwa [List.take_append_drop] at this

theorem nodup_of_msortF {f : ℕ} {l : List ℕ} (h : (msortF f l).IsChain (· < ·)) : l.Nodup :=
  (msortF_perm f l).nodup_iff.1 (List.IsChain.pairwise h).nodup

/-- **The window certificate from a sorted code list.** -/
theorem winHyp_of_sorted {W n L : ℕ} (h : Fin W → List (Fin 3)) (hlen : ∀ j, (h j).length = n)
    (hn : 0 < n) (hL : 2 ≤ L) (hb : 6 * (L + 1) < n + 1) (f : ℕ)
    (hs : (msortF f ((winList h n L).map encW)).IsChain (· < ·)) : WinHyp h n L := by
  have hnd : (winList h n L).Nodup := nodup_of_encW (nodup_of_msortF hs)
  refine ⟨hlen, hn, hL, fun k₁ k₂ ε₁ ε₂ p₁ p₂ h1 h2 he => ?_, hb⟩
  have := List.inj_on_of_nodup_map hnd (mem_triples k₁ ε₁ h1) (mem_triples k₂ ε₂ h2) he
  simpa only [Prod.mk.injEq] using this

/-! ### The Collatz family -/

/-- The Collatz `XY`-words (for `a, b, t, s, c, x`). -/
def ξCol : Fin 6 → XYWord := ![
  [2, 1, 1, 1, 1, 1, 0, 0, 3, 2, 3, 2, 3, 3, 2, 1, 0, 0, 3, 3, 2, 2, 3, 2, 2, 1, 2, 3, 2, 1, 1, 2, 2, 1, 1, 0, 0, 3, 0],
  [3, 3, 3, 0, 1, 2, 2, 1, 0, 1, 0, 3, 0, 0, 3, 2, 3, 3, 0, 1, 2, 3, 2, 1, 1, 0, 3, 3, 2, 3, 2, 1, 2, 1, 2, 2, 3, 0, 3, 0, 3],
  [0, 0, 3, 3, 0, 1, 2, 3, 3, 3, 3, 0, 3, 0, 1, 2, 2, 3, 0, 1, 2, 1, 1, 0, 0, 0, 3, 3, 3, 0, 3, 0, 0, 3, 2, 1, 2, 3, 2, 3, 2],
  [1, 2, 3, 3, 0, 3, 3, 3, 0, 1, 1, 1, 2, 3, 2, 2, 3, 0, 3, 0, 1, 2, 3, 0, 0, 0, 3, 3, 2, 3, 0, 3, 0, 0, 3, 3, 3, 2, 1, 2, 2],
  [0, 0, 1, 2, 2, 1, 1, 1, 1, 0, 1, 2, 1, 0, 0, 3, 2, 2, 3, 3, 0, 3, 0, 1, 1, 1, 0, 0, 1, 2, 1, 0, 3, 0, 3, 0, 3, 3, 0, 3, 3],
  [2, 2, 3, 3, 3, 0, 3, 2, 2, 3, 0, 0, 3, 0, 0, 0, 1, 2, 3, 2, 3, 3, 3, 0, 1, 2, 1, 1, 2, 2, 3, 0, 3, 3, 2, 1, 0, 1, 2, 1]]

/-- The Collatz certificate words (in `J`, reduced). -/
def hCol (j : Fin 6) : List (Fin 3) := jred (expandJ (ξCol j))

theorem hCol_length : ∀ j, (hh hCol j).length = 146 := by decide +kernel

theorem hCol_reduced : ∀ j, (hCol j).IsChain (· ≠ ·) := by decide +kernel

set_option maxHeartbeats 0 in
theorem hCol_sorted : (msortF 20 ((winList (hh hCol) 146 23).map encW)).IsChain (· < ·) := by
  decide +kernel

/-- **The window certificate of the σ-closed Collatz family.** -/
theorem winHyp_col : WinHyp (hh hCol) 146 23 :=
  winHyp_of_sorted _ hCol_length (by norm_num) (by norm_num) (by norm_num) 20 hCol_sorted

/-! ### The KLR family (four of the Collatz words) -/

/-- The KLR `XY`-words (three generators and `x`). -/
def ξKLR : Fin 4 → XYWord := fun j => ξCol (Fin.castLE (by norm_num) j)

/-- The KLR certificate words. -/
def hKLRn (j : Fin 4) : List (Fin 3) := jred (expandJ (ξKLR j))

theorem hKLRn_length : ∀ j, (hh hKLRn j).length = 146 := by decide +kernel

theorem hKLRn_reduced : ∀ j, (hKLRn j).IsChain (· ≠ ·) := by decide +kernel

set_option maxHeartbeats 0 in
theorem hKLRn_sorted : (msortF 20 ((winList (hh hKLRn) 146 23).map encW)).IsChain (· < ·) := by
  decide +kernel

/-- **The window certificate of the σ-closed KLR family.** -/
theorem winHyp_klrN : WinHyp (hh hKLRn) 146 23 :=
  winHyp_of_sorted _ hKLRn_length (by norm_num) (by norm_num) (by norm_num) 20 hKLRn_sorted

end NormRoute
