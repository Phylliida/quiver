import QuiverMutation.TLPSurf.DReach
import QuiverMutation.TLP.Polytope

/-!
# Type D: sufficiency of the test and tracking of heights (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D" (Theorem; "Test and
sufficiency"; "Necessity": "Track two fixed labels. Their heights on fixed lifts are constant
through any word avoiding them.").

* `exists_heightsD_of_tlp`: a TLP order has degrees `mD + δp` (consistency).
* **`tlpOnline_typeD`**: an order with degrees `mD + δp` passing the test (D2) is online TLP.
* `track_runD`: along a run of a word, the heights change only at the mutated labels.
* `nec_word`: for a TLP order and a word avoiding `e`, `f`, the flipped triangulation carries heights
  equal to `p` at `e`, `f` with degrees `mD + δp'` in `{0,1}`.
* `test_of_adj`: two labels joined by an arrow satisfy the test in both directions.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- **Consistency is necessary**: a TLP order has degrees `mD + δp` (all TLP orders lie in the
totally proper cyclic class, [FN, Thm 14.3], which contains the reference class `mD`). -/
theorem exists_heightsD_of_tlp (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T)
    {o : Equiv.Perm (Fin m)} (htlp : TLP (polyD n T) o) :
    ∃ p : Fin m → ℤ, HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i) := by
  have hB := polyD_isSkew n T
  obtain ⟨o₀, q, ho₀, hc₀⟩ := exists_refD hn hT
  have hw := tlp_wEquiv_of_totallyProper hB htlp ho₀
  obtain ⟨p, hp⟩ := exists_isHeight hB (hw.symm hB)
  refine ⟨p + q, fun i j hij => ?_⟩
  rw [hp i j hij, hc₀ i j hij]
  simp only [Pi.add_apply]; ring

/-- **Sufficiency, online** [P10-PROOF, type D, Test and sufficiency]: an order with degrees
`mD + δp` passing the test (D2) is online TLP. -/
theorem tlpOnline_typeD (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    {p : Fin m → ℤ} (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i))
    (htest : TestD n T p) : TLPOnline (polyD n T) o := by
  have hB := polyD_isSkew n T
  obtain ⟨o₀, q, ho₀, hc₀⟩ := exists_refD hn hT
  have hh : IsHeight (polyD n T) o₀ o (p - q) := by
    intro i j hij
    rw [hd i j hij, hc₀ i j hij]
    simp only [Pi.sub_apply]; ring
  refine tlpOnline_of_hdegD hn hT (num_of hT) p (hh.totallyProper hB ho₀) (fun i j hij => ?_)
  rw [hd i j hij]
  unfold hdegD
  simp only
  rw [phatD_eq htest, phatD_eq htest]

/-- **Heights along a run**: after a run of a word from an order with degrees `mD + δp`, the final
order has degrees `mD + δp'` for the flipped triangulation, with `p' = p` off the word. -/
theorem track_runD (hn : 2 ≤ n) : ∀ (ks : List (Fin m)) {T : Fin m → DArc}, IsDTri n T →
    ∀ {o o' : Equiv.Perm (Fin m)} {p : Fin m → ℤ},
    HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i) → LRun (polyD n T) o ks o' →
    ∃ p' : Fin m → ℤ, (∀ i, i ∉ ks → p' i = p i) ∧
      HasCut (polyD n (dflipSeq n T ks)) o' (fun i j => mDg n (dflipSeq n T ks) i j + p' j - p' i)
  | [], T, hT, o, o', p, hd, hr => by
    cases hr with
    | nil hw => exact ⟨p, fun _ _ => rfl, hd.of_lwEquiv (polyD_isSkew n T) hw⟩
  | k :: ks, T, hT, o, o', p, hd, hr => by
    have hB := polyD_isSkew n T
    cases hr with
    | cons hw hs hr =>
      rename_i o₁ o₂
      obtain ⟨s, -, hc⟩ := hasCut_lStep hB hs (hd.of_lwEquiv hB hw)
      have hT' := isDTri_dflip hT hn k
      have hBd := polyD_dflip hT hn k
      have hr' : LRun (polyD n (dflip n T k)) o₂ ks o' := by rw [hBd]; exact hr
      obtain ⟨c, -, -, -, -, hg, -⟩ := gauge_dflip hT hn k
      have hd2 : HasCut (polyD n (dflip n T k)) o₂ (fun i j => mDg n (dflip n T k) i j +
          Function.update p k (p k + s + c) j - Function.update p k (p k + s + c) i) := by
        intro i j hij
        rw [hBd] at hij
        rw [hc i j hij]
        exact dstep_of_gcert hB hg p s i j hij
      obtain ⟨p', h1, h2⟩ := track_runD hn ks hT' hd2 hr'
      refine ⟨p', fun i hi => ?_, by rw [dflipSeq_cons]; exact h2⟩
      have hik : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
      rw [h1 i (fun h => hi (List.mem_cons_of_mem _ h)), Function.update_of_ne hik]

/-- **Words avoiding two labels** [P10-PROOF, type D, Necessity]: for a TLP order with degrees
`mD + δp` and a word avoiding `e`, `f`, the flipped triangulation carries heights `p'` with
`p' e = p e`, `p' f = p f` and degrees `mD + δp'` in `{0,1}`. -/
theorem nec_word (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) (ks : List (Fin m))
    {e f : Fin m} (he : e ∉ ks) (hf : f ∉ ks) :
    ∃ p' : Fin m → ℤ, p' e = p e ∧ p' f = p f ∧
      ∀ i j, 0 < polyD n (dflipSeq n T ks) i j →
        0 ≤ mDg n (dflipSeq n T ks) i j + p' j - p' i ∧
          mDg n (dflipSeq n T ks) i j + p' j - p' i ≤ 1 := by
  obtain ⟨o', hr, -⟩ := htlp.2 ks
  obtain ⟨p', h1, h2⟩ := track_runD hn ks hT hd hr
  refine ⟨p', h1 e he, h1 f hf, fun i j hij => ?_⟩
  have e := h2 i j hij
  simp only at e
  rw [← e]
  rcases cutDeg_mem o' i j with h | h <;> rw [h] <;> norm_num

/-- **Adjacent labels satisfy the test** in both directions: an arrow between `e` and `f` with
degree in `{0,1}` gives `p e - p f ≤ mD(e,f)` and `p f - p e ≤ mD(f,e)` (`mD(e,f) + mD(f,e) = 1`
on a lifted chain). -/
theorem test_of_adj (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {p : Fin m → ℤ}
    (hdeg : ∀ i j, 0 < polyD n T i j → 0 ≤ mDg n T i j + p j - p i ∧ mDg n T i j + p j - p i ≤ 1)
    {e f : Fin m} (h : 0 < polyD n T e f ∨ 0 < polyD n T f e) :
    p e - p f ≤ mD n (T e) (T f) ∧ p f - p e ≤ mD n (T f) (T e) := by
  have hn0 : 0 < n := by omega
  have key : ∀ i j, 0 < polyD n T i j → mD n (T i) (T j) + mD n (T j) (T i) = 1 := by
    intro i j hij
    obtain ⟨s, t, hs, ht, hl | hl⟩ := arrow_lch hT hn hij
    · have := mD_chain hn0 (num_of hT i) (num_of hT j) hs ht hl; omega
    · have := mD_chain hn0 (num_of hT j) (num_of hT i) ht hs hl; omega
  rcases h with h | h
  · have := hdeg e f h; have := key e f h; unfold mDg at *; constructor <;> linarith
  · have := hdeg f e h; have := key f e h; unfold mDg at *; constructor <;> linarith

end QuiverMutation.TLP.Punctured
