import QuiverMutation.TLPSurf.TypeASuff

/-!
# Type A: the polynomial TLP criterion (TLPSURF, milestone M1)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type A" (Theorem; "The test",
"Necessity", "Sufficiency"); `P10-RESULTS.md` item 13; reference implementation
`checks/p10_polygon.py` (`tlp_type_a`).

Model: a quiver of type `A` is the signed adjacency matrix `polyB N T` of a triangulation `T` of a
convex `N`-gon (`IsTri N T`; its diagonals `T i = (a, b)`, `a < b < N`, are the labels). The
reference degrees `gref T` are `1` exactly on the arrows `bc → ab` of the faces `a < b < c`. An
order `o` passes the test if its degrees are `gref + δp` for integer heights `p` (consistency) and
`p e - p f ≤ min {r : e ≤ T^r f}` for all diagonals `e, f` (`mT`; lifts `T(a, b) = (b, a + N)`,
coordinatewise order).

* `track_run`: along a run of a word, the heights change only at the mutated labels.
* `nec_insert`: inserting chords keeping two labels, with heights fixed at the two labels.
* `test_of_tlp` (**necessity**): common end, disjoint (`ab, cd`: `0 ≤ Δ ≤ 2`) and nested (`ad, bc`:
  `|Δ| ≤ 1`) pairs.
* **`tlp_typeA_iff`**: `TLP (polyB N T) o ↔ ∃ p, consistency ∧ test`.
* **`tlpOnline_typeA`**: a passing order is online TLP; `tlp_iff_tlpOnline_typeA`.
-/

namespace QuiverMutation.TLP.Polygon

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP
open scoped Classical

variable {n N : ℕ}

/-- **Heights along a run**: after a run of a word from an order with degrees `gref + δp`, the
final order has degrees `gref + δp'` for the flipped triangulation, with `p' = p` off the word. -/
theorem track_run : ∀ (ks : List (Fin n)) {T : Fin n → ℕ × ℕ}, IsTri N T →
    ∀ {o o' : Equiv.Perm (Fin n)} {p : Fin n → ℤ},
    HasCut (polyB N T) o (fun i j => gref T i j + p j - p i) → LRun (polyB N T) o ks o' →
    ∃ p' : Fin n → ℤ, (∀ i, i ∉ ks → p' i = p i) ∧
      HasCut (polyB N (flipSeq N T ks)) o' (fun i j => gref (flipSeq N T ks) i j + p' j - p' i)
  | [], T, hT, o, o', p, hd, hr => by
    cases hr with
    | nil hw => exact ⟨p, fun _ _ => rfl, hd.of_lwEquiv (polyB_isSkew hT) hw⟩
  | k :: ks, T, hT, o, o', p, hd, hr => by
    have hB := polyB_isSkew hT
    cases hr with
    | cons hw hs hr =>
      rename_i o₁ o₂
      obtain ⟨s, -, hc⟩ := hasCut_lStep hB hs (hd.of_lwEquiv hB hw)
      have hT' := isTri_flip hT k
      have hr' : LRun (polyB N (flip N T k)) o₂ ks o' := by rw [polyB_flip hT k]; exact hr
      obtain ⟨a, b, c, d, hq, ⟨hk, hk', hg⟩ | ⟨hk, hk', hg⟩⟩ := flip_cases hT k
      · have hd2 : HasCut (polyB N (flip N T k)) o₂ (fun i j => gref (flip N T k) i j +
            Function.update p k (p k + s) j - Function.update p k (p k + s) i) := by
          intro i j hij
          have e := hg p s i j hij
          show cutDeg o₂ i j = _
          simp only at e ⊢
          rw [← e]
          rw [polyB_flip hT k] at hij
          exact hc i j hij
        obtain ⟨p', h1, h2⟩ := track_run ks hT' hd2 hr'
        refine ⟨p', fun i hi => ?_, by rw [flipSeq_cons]; exact h2⟩
        have hik : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
        rw [h1 i (fun h => hi (List.mem_cons_of_mem _ h)), Function.update_of_ne hik]
      · have hd2 : HasCut (polyB N (flip N T k)) o₂ (fun i j => gref (flip N T k) i j +
            Function.update p k (p k + s - 1) j - Function.update p k (p k + s - 1) i) := by
          intro i j hij
          have e := hg p s i j hij
          show cutDeg o₂ i j = _
          simp only at e ⊢
          rw [← e]
          rw [polyB_flip hT k] at hij
          exact hc i j hij
        obtain ⟨p', h1, h2⟩ := track_run ks hT' hd2 hr'
        refine ⟨p', fun i hi => ?_, by rw [flipSeq_cons]; exact h2⟩
        have hik : i ≠ k := fun e => hi (e ▸ List.mem_cons_self)
        rw [h1 i (fun h => hi (List.mem_cons_of_mem _ h)), Function.update_of_ne hik]

/-- **Inserting chords keeping two labels** [P10-PROOF, Necessity]: for a TLP order with degrees
`gref + δp`, after inserting a list of pairwise noncrossing chords avoiding `T e`, `T f`, the
resulting triangulation carries heights `p'` with `p' e = p e`, `p' f = p f` and degrees
`gref + δp'` in `{0,1}`. -/
theorem nec_insert {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {o : Equiv.Perm (Fin n)}
    (htlp : TLP (polyB N T) o) {p : Fin n → ℤ}
    (hd : HasCut (polyB N T) o (fun i j => gref T i j + p j - p i))
    (L : List (ℕ × ℕ)) (hL : ∀ z ∈ L, z.1 < z.2 ∧ z.2 < N) (hLL : ∀ z ∈ L, ∀ w ∈ L, ¬ Cross z w)
    (e f : Fin n) (hK : ∀ z ∈ L, ¬ Cross z (T e) ∧ ¬ Cross z (T f)) :
    ∃ (T' : Fin n → ℕ × ℕ) (p' : Fin n → ℤ), IsTri N T' ∧ T' e = T e ∧ T' f = T f ∧
      (∀ z ∈ L, Edge N T' z) ∧ p' e = p e ∧ p' f = p f ∧
      ∀ i j, 0 < polyB N T' i j → 0 ≤ gref T' i j + p' j - p' i ∧ gref T' i j + p' j - p' i ≤ 1 := by
  obtain ⟨ks, hks, hE⟩ := exists_insert_list L T hT hL hLL (fun i => i = e ∨ i = f)
    (fun i hi z hz => by rcases hi with rfl | rfl; exacts [(hK z hz).1, (hK z hz).2])
  obtain ⟨o', hr, -⟩ := htlp.2 ks
  obtain ⟨p', h1, h2⟩ := track_run ks hT hd hr
  have he : e ∉ ks := fun h => hks e h (Or.inl rfl)
  have hf : f ∉ ks := fun h => hks f h (Or.inr rfl)
  refine ⟨flipSeq N T ks, p', isTri_flipSeq ks hT, flipSeq_apply_of_not_mem ks T he,
    flipSeq_apply_of_not_mem ks T hf, hE, h1 e he, h1 f hf, fun i j hij => ?_⟩
  have e := h2 i j hij
  simp only at e
  rw [← e]
  rcases cutDeg_mem o' i j with h | h <;> rw [h] <;> norm_num

/-- A diagonal that is an edge is a label. -/
lemma exists_label {T : Fin n → ℕ × ℕ} {z : ℕ × ℕ} (h : Edge N T z) (h2 : z.1 + 2 ≤ z.2)
    (h3 : ¬ (z.1 = 0 ∧ z.2 + 1 = N)) : ∃ l, T l = z := by
  rcases h with ⟨-, -, h⟩ | h
  · omega
  · exact h

/-- Unfold membership in explicit lists. -/
macro "lsimp" : tactic => `(tactic| simp only [List.forall_mem_cons, List.forall_mem_nil, and_true,
  List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, IsEmpty.forall_iff,
  forall_const, implies_true])

section Necessity

variable {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {o : Equiv.Perm (Fin n)} (htlp : TLP (polyB N T) o)
  {p : Fin n → ℤ} (hd : HasCut (polyB N T) o (fun i j => gref T i j + p j - p i))
include hT htlp hd

/-- Two diagonals `ab`, `ac` of a common face (`b < c`): `0 ≤ p(ac) - p(ab) ≤ 1`. -/
lemma nec_ab_ac {e f : Fin n} {a b c : ℕ} (he : T e = (a, b)) (hf : T f = (a, c)) (hbc : b < c) :
    p e ≤ p f ∧ p f ≤ p e + 1 := by
  have hle := hT.lt e; have hlf := hT.lt f
  rw [he] at hle; rw [hf] at hlf; simp only at hle hlf
  obtain ⟨T', p', hT', he', hf', hE, hpe, hpf, hb⟩ := nec_insert hT htlp hd [(b, c)]
    (by lsimp; omega) (by lsimp; simp only [Cross]; omega) e f (by lsimp; simp only [Cross, he, hf]; omega)
  have harr : 0 < polyB N T' e f := by
    rw [polyB_pos_iff hT', he', hf', he, hf]
    exact Or.inl ⟨rfl, hbc, hE _ (by simp)⟩
  have := hb e f harr
  unfold gref at this; rw [he', hf', he, hf] at this; simp only [lt_irrefl, if_false] at this
  omega

/-- Two diagonals `ac`, `bc` of a common face (`a < b`): `0 ≤ p(bc) - p(ac) ≤ 1`. -/
lemma nec_ac_bc {e f : Fin n} {a b c : ℕ} (he : T e = (a, c)) (hf : T f = (b, c)) (hab : a < b) :
    p e ≤ p f ∧ p f ≤ p e + 1 := by
  have hle := hT.lt e; have hlf := hT.lt f
  rw [he] at hle; rw [hf] at hlf; simp only at hle hlf
  obtain ⟨T', p', hT', he', hf', hE, hpe, hpf, hb⟩ := nec_insert hT htlp hd [(a, b)]
    (by lsimp; omega) (by lsimp; simp only [Cross]; omega) e f (by lsimp; simp only [Cross, he, hf]; omega)
  have harr : 0 < polyB N T' e f := by
    rw [polyB_pos_iff hT', he', hf', he, hf]
    exact Or.inr (Or.inl ⟨rfl, hab, hE _ (by simp)⟩)
  have := hb e f harr
  unfold gref at this; rw [he', hf', he, hf] at this; simp only [show ¬ b < a from by omega, if_false] at this
  omega

/-- Two diagonals `ab`, `bc` of a common face: `0 ≤ p(bc) - p(ab) ≤ 1`. -/
lemma nec_ab_bc {e f : Fin n} {a b c : ℕ} (he : T e = (a, b)) (hf : T f = (b, c)) :
    p e ≤ p f ∧ p f ≤ p e + 1 := by
  have hle := hT.lt e; have hlf := hT.lt f
  rw [he] at hle; rw [hf] at hlf; simp only at hle hlf
  obtain ⟨T', p', hT', he', hf', hE, hpe, hpf, hb⟩ := nec_insert hT htlp hd [(a, c)]
    (by lsimp; omega) (by lsimp; simp only [Cross]; omega) e f (by lsimp; simp only [Cross, he, hf]; omega)
  have harr : 0 < polyB N T' f e := by
    rw [polyB_pos_iff hT', he', hf', he, hf]
    exact Or.inr (Or.inr ⟨rfl, hE _ (by simp)⟩)
  have := hb f e harr
  unfold gref at this; rw [he', hf', he, hf] at this; simp only [show a < b from by omega, if_true] at this
  omega

/-- **Disjoint diagonals** `ab`, `cd` (`b < c`): `0 ≤ p(cd) - p(ab) ≤ 2` (faces `abc`, `acd`). -/
lemma nec_disjoint {e f : Fin n} {a b c d : ℕ} (he : T e = (a, b)) (hf : T f = (c, d)) (hbc : b < c) :
    p e ≤ p f ∧ p f ≤ p e + 2 := by
  have hle := hT.lt e; have hlf := hT.lt f
  rw [he] at hle; rw [hf] at hlf; simp only at hle hlf
  obtain ⟨T', p', hT', he', hf', hE, hpe, hpf, hb⟩ := nec_insert hT htlp hd
    [(a, c), (b, c), (a, d)] (by lsimp; omega) (by lsimp; simp only [Cross]; omega) e f
    (by lsimp; simp only [Cross, he, hf]; omega)
  obtain ⟨z, hz⟩ := exists_label (hE (a, c) (by simp)) (by simp; omega) (by simp; omega)
  have h1 : 0 < polyB N T' e z := by
    rw [polyB_pos_iff hT', he', hz, he]
    exact Or.inl ⟨rfl, by omega, hE _ (by simp)⟩
  have h2 : 0 < polyB N T' f z := by
    rw [polyB_pos_iff hT', hf', hz, hf]
    exact Or.inr (Or.inr ⟨rfl, hE _ (by simp)⟩)
  have b1 := hb e z h1; have b2 := hb f z h2
  unfold gref at b1 b2; rw [he', hz, he] at b1; rw [hf', hz, hf] at b2
  simp only [lt_irrefl, if_false, show a < c from by omega, if_true] at b1 b2
  omega

/-- **Nested diagonals** `ad ⊃ bc`: `|p(ad) - p(bc)| ≤ 1` (faces `abc`, `acd`). -/
lemma nec_nested {e f : Fin n} {a b c d : ℕ} (he : T e = (a, d)) (hf : T f = (b, c)) (hab : a < b)
    (hcd : c < d) : p e ≤ p f + 1 ∧ p f ≤ p e + 1 := by
  have hle := hT.lt e; have hlf := hT.lt f
  rw [he] at hle; rw [hf] at hlf; simp only at hle hlf
  obtain ⟨T', p', hT', he', hf', hE, hpe, hpf, hb⟩ := nec_insert hT htlp hd
    [(a, c), (a, b), (c, d)] (by lsimp; omega) (by lsimp; simp only [Cross]; omega) e f
    (by lsimp; simp only [Cross, he, hf]; omega)
  obtain ⟨z, hz⟩ := exists_label (hE (a, c) (by simp)) (by simp; omega) (by simp; omega)
  have h1 : 0 < polyB N T' z f := by
    rw [polyB_pos_iff hT', hf', hz, hf]
    exact Or.inr (Or.inl ⟨rfl, hab, hE _ (by simp)⟩)
  have h2 : 0 < polyB N T' z e := by
    rw [polyB_pos_iff hT', he', hz, he]
    exact Or.inl ⟨rfl, hcd, hE _ (by simp)⟩
  have b1 := hb z f h1; have b2 := hb z e h2
  unfold gref at b1 b2; rw [hf', hz, hf] at b1; rw [he', hz, he] at b2
  simp only [lt_irrefl, if_false, show ¬ b < a from by omega] at b1 b2
  omega

/-- **Necessity of the test** [P10-PROOF, type A, Necessity]. -/
theorem test_of_tlp : Test N T p := by
  intro e f
  by_cases hef : e = f
  · subst hef; rw [mT_self]; simp
  have hle := hT.lt e; have hlf := hT.lt f
  have hne : T e ≠ T f := fun h => hef (hT.inj h)
  have hc1 := hT.noncross e f; have hc2 := hT.noncross f e
  rcases hx : T e with ⟨x1, x2⟩
  rcases hy : T f with ⟨y1, y2⟩
  rw [hx] at hle hne hc1 hc2; rw [hy] at hlf hne hc1 hc2
  simp only [ne_eq, Prod.mk.injEq] at hle hlf hne
  unfold Cross at hc1 hc2; simp only at hc1 hc2
  unfold mT Le2 liftT; simp only
  by_cases e1 : x1 = y1
  · subst e1
    rcases lt_or_gt_of_ne (show x2 ≠ y2 by omega) with h | h
    · have := nec_ab_ac hT htlp hd hx hy h; split_ifs <;> omega
    · have := nec_ab_ac hT htlp hd hy hx h; split_ifs <;> omega
  by_cases e2 : x2 = y2
  · subst e2
    rcases lt_or_gt_of_ne e1 with h | h
    · have := nec_ac_bc hT htlp hd hx hy h; split_ifs <;> omega
    · have := nec_ac_bc hT htlp hd hy hx h; split_ifs <;> omega
  by_cases e3 : x2 = y1
  · subst e3
    have := nec_ab_bc hT htlp hd hx hy; split_ifs <;> omega
  by_cases e4 : x1 = y2
  · subst e4
    have := nec_ab_bc hT htlp hd hy hx; split_ifs <;> omega
  by_cases d1 : x2 < y1
  · have := nec_disjoint hT htlp hd hx hy d1; split_ifs <;> omega
  by_cases d2 : y2 < x1
  · have := nec_disjoint hT htlp hd hy hx d2; split_ifs <;> omega
  by_cases n1 : x1 < y1
  · have := nec_nested hT htlp hd hx hy n1 (by omega); split_ifs <;> omega
  · have := nec_nested hT htlp hd hy hx (by omega) (by omega); split_ifs <;> omega

end Necessity

/-- **Consistency is necessary**: a TLP order has degrees `gref + δp` (all TLP orders lie in the
totally proper cyclic class, [FN, Thm 14.3], which contains the reference class `gref`). -/
theorem exists_heights_of_tlp {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {o : Equiv.Perm (Fin n)}
    (htlp : TLP (polyB N T) o) :
    ∃ p : Fin n → ℤ, HasCut (polyB N T) o (fun i j => gref T i j + p j - p i) := by
  have hB := polyB_isSkew hT
  obtain ⟨o₀, q, ho₀, hc₀⟩ := exists_ref hT
  have hw := tlp_wEquiv_of_totallyProper hB htlp ho₀
  obtain ⟨p, hp⟩ := exists_isHeight hB (hw.symm hB)
  refine ⟨p + q, fun i j hij => ?_⟩
  rw [hp i j hij, hc₀ i j hij]
  simp only [Pi.add_apply]; ring

/-- **Sufficiency, online** [P10-PROOF, type A, Sufficiency]: an order with degrees `gref + δp`
passing the test is online TLP. -/
theorem tlpOnline_typeA {T : Fin n → ℕ × ℕ} (hT : IsTri N T) {o : Equiv.Perm (Fin n)}
    {p : Fin n → ℤ} (hd : HasCut (polyB N T) o (fun i j => gref T i j + p j - p i))
    (htest : Test N T p) : TLPOnline (polyB N T) o := by
  have hB := polyB_isSkew hT
  obtain ⟨o₀, q, ho₀, hc₀⟩ := exists_ref hT
  have hh : IsHeight (polyB N T) o₀ o (p - q) := by
    intro i j hij
    rw [hd i j hij, hc₀ i j hij]
    simp only [Pi.sub_apply]; ring
  refine tlpOnline_of_hdeg hT T p (hh.totallyProper hB ho₀) (fun i j hij => ?_)
  rw [hd i j hij]
  unfold hdeg
  simp only
  rw [phat_eq htest, phat_eq htest]

/-- **Type A TLP criterion** [P10-PROOF, "All ranks of type A", Theorem; P10-RESULTS item 13]: for
the signed adjacency matrix of a triangulation `T` of a convex `N`-gon and a linear order `o`,
`o` is totally linearly proper iff its cut degrees are `gref + δp` for integer heights `p` with
`p e - p f ≤ min {r : e ≤ T^r f}` (`mT`) for all diagonals `e, f`. -/
theorem tlp_typeA_iff {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (o : Equiv.Perm (Fin n)) :
    TLP (polyB N T) o ↔ ∃ p : Fin n → ℤ,
      (∀ i j, 0 < polyB N T i j → cutDeg o i j = gref T i j + p j - p i) ∧
      ∀ i j, p i - p j ≤ mT N (T i) (T j) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_heights_of_tlp hT h
    exact ⟨p, hp, test_of_tlp hT h hp⟩
  · rintro ⟨p, hp, ht⟩
    exact (tlpOnline_typeA hT hp ht).tlp

/-- For type A, TLP and online TLP agree. -/
theorem tlp_iff_tlpOnline_typeA {T : Fin n → ℕ × ℕ} (hT : IsTri N T) (o : Equiv.Perm (Fin n)) :
    TLP (polyB N T) o ↔ TLPOnline (polyB N T) o := by
  refine ⟨fun h => ?_, fun h => h.tlp⟩
  obtain ⟨p, hp, ht⟩ := (tlp_typeA_iff hT o).1 h
  exact tlpOnline_typeA hT hp ht

end QuiverMutation.TLP.Polygon
