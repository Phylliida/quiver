import QuiverMutation.TLPSurf.DNec10

/-!
# Type D: the polynomial TLP criterion (TLPSURF, milestone M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D" (Theorem; "Model and
degrees", "Flips", "Test and sufficiency", "Necessity"); `P10-RESULTS.md` item 14; reference
implementation `checks/p10_punctured.py` (`tlp_type_d`).

Model: a quiver of type `D` is the signed adjacency matrix `polyD n T` of a tagged triangulation `T`
of the once-punctured `n`-gon (`IsDTri n T`; peripheral arcs `(a, b)`, `2 ≤ b - a < n`, and tagged
radii `(a, a + n)`, numbered `a < n`). An order `o` passes the test if its cut degrees are
`mD (T i) (T j) + p j - p i` on the arrows for integer heights `p` (consistency, (D1)) and
`p i - p j ≤ mD (T i) (T j)` for all labels (D2), where `mD x y = min {s : x ≤ T^s y}` for the
coordinatewise order of the lifts `T^s (a, b) = (a + s n, b + s n)` (distinct tags at identical
coordinates incomparable).

* `test_of_tlpD` (**necessity**, `n ≥ 3`): pairs of peripheral arcs (`nec_per`), a radius and a
  peripheral arc (`nec_rad_start`, `nec_rad_end`, `nec_rad_in1`, `nec_rad_in2`), the folded pair
  (`nec_fpair`), two spokes (`nec_spokes`).
* **`tlp_typeD_iff`**: `TLP (polyD n T) o ↔ ∃ p, consistency ∧ test`.
* **`tlp_iff_tlpOnline_typeD`**: TLP and online TLP agree; `tlpOnline_typeD` (in `TypeDSuff`) is the
  online sufficiency.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

set_option maxHeartbeats 2000000 in
/-- **Necessity of the test** [P10-PROOF, type D, Necessity]. -/
theorem test_of_tlpD (hn : 3 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) : TestD n T p := by
  intro e f
  by_cases hef : e = f
  · subst hef; rw [mD_self]; simp
  have ce := valid_coord hT e; have cf := valid_coord hT f
  by_cases he : IsRad n (T e) <;> by_cases hf : IsRad n (T f)
  · -- two radii
    have heb : (T e).b = (T e).a + n := he
    have hfb : (T f).b = (T f).a + n := hf
    by_cases ha : (T e).a = (T f).a
    · exact nec_fpair hT hn hd he hf ha hef
    rcases lt_or_gt_of_ne ha with h | h
    · have := (nec_spokes hT hn htlp hd he hf h).1
      have := mD_nonneg (n := n) (T e) (T f); linarith
    · have := (nec_spokes hT hn htlp hd hf he h).2
      have hm : mD n (T e) (T f) = 1 := by
        unfold mD; rw [if_neg (fun h' => by omega), if_pos ⟨by omega, by omega⟩]
      rw [hm]; linarith
  · -- radius `e`, peripheral `f`
    have pf := per_facts hT hf
    have hin : ¬ Inside n (T e).a (T f) := fun h =>
      hT.comp f e (Or.inr (Or.inr (Or.inl ⟨hf, he, h⟩)))
    unfold Inside at hin
    obtain ⟨sy, hsy, hY1, hY2⟩ : ∃ sy, (sy = n ∨ sy = 2 * n) ∧ (T e).a + n ≤ (T f).a + sy ∧
        (T f).b + sy ≤ (T e).a + 2 * n := by
      by_cases h : (T e).a ≤ (T f).a
      · exact ⟨n, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
    by_cases h1 : (T f).a = (T e).a
    · exact (nec_rad_start hT hn htlp hd he hf h1).1
    by_cases h2 : (T f).b + sy = (T e).a + 2 * n
    · refine (nec_rad_end hT hn htlp hd he hf ?_ (by unfold Inside; omega)).1
      unfold wR; split_ifs <;> omega
    · exact nec_rad_in2 hT hn htlp hd he hf hsy (by omega) (by omega)
  · -- peripheral `e`, radius `f`
    have pe := per_facts hT he
    have hin : ¬ Inside n (T f).a (T e) := fun h =>
      hT.comp e f (Or.inr (Or.inr (Or.inl ⟨he, hf, h⟩)))
    unfold Inside at hin
    obtain ⟨sy, hsy, hY1, hY2⟩ : ∃ sy, (sy = n ∨ sy = 2 * n) ∧ (T f).a + n ≤ (T e).a + sy ∧
        (T e).b + sy ≤ (T f).a + 2 * n := by
      by_cases h : (T f).a ≤ (T e).a
      · exact ⟨n, Or.inl rfl, by omega, by omega⟩
      · exact ⟨2 * n, Or.inr rfl, by omega, by omega⟩
    by_cases h1 : (T e).a = (T f).a
    · exact (nec_rad_start hT hn htlp hd hf he h1).2
    by_cases h2 : (T e).b + sy = (T f).a + 2 * n
    · refine (nec_rad_end hT hn htlp hd hf he ?_ (by unfold Inside; omega)).2
      unfold wR; split_ifs <;> omega
    · exact nec_rad_in1 hT hn htlp hd hf he hsy (by omega) (by omega)
  · exact nec_per hT hn htlp hd he hf hef

/-- **Type D TLP criterion** [P10-PROOF, "All ranks of type D", Theorem; P10-RESULTS item 14]: for the
signed adjacency matrix of a tagged triangulation `T` of the once-punctured `n`-gon (`n ≥ 3`; [P10]
states `n ≥ 4`, the type `D_n` range) and a linear order `o`, `o` is totally linearly proper iff its
cut degrees are `mD (T i) (T j) + p j - p i` on the arrows for integer heights `p` with
`p i - p j ≤ mD (T i) (T j) = min {s : T i ≤ T^s (T j)}` for all labels `i, j`. -/
theorem tlp_typeD_iff (hn : 3 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) (o : Equiv.Perm (Fin m)) :
    TLP (polyD n T) o ↔ ∃ p : Fin m → ℤ,
      (∀ i j, 0 < polyD n T i j → cutDeg o i j = mD n (T i) (T j) + p j - p i) ∧
      ∀ i j, p i - p j ≤ mD n (T i) (T j) := by
  have hn2 : 2 ≤ n := by omega
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_heightsD_of_tlp hn2 hT h
    exact ⟨p, hp, test_of_tlpD hn hT h hp⟩
  · rintro ⟨p, hp, ht⟩
    exact (tlpOnline_typeD hn2 hT hp ht).tlp

/-- For type D, TLP and online TLP agree. -/
theorem tlp_iff_tlpOnline_typeD (hn : 3 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T)
    (o : Equiv.Perm (Fin m)) : TLP (polyD n T) o ↔ TLPOnline (polyD n T) o := by
  refine ⟨fun h => ?_, fun h => h.tlp⟩
  obtain ⟨p, hp, ht⟩ := (tlp_typeD_iff hn hT o).1 h
  exact tlpOnline_typeD (by omega) hT hp ht

end QuiverMutation.TLP.Punctured
