import QuiverMutation.SimpleDesc.Step

/-!
# SDESC: the shift size and the pivot root

`SDESC-PROOF.md` §0.2 step 4, Lemma 1.2 and (S4): for a chosen pair `(x, y)` with positive heights,

* `kOf_nonneg`: `k ≥ 0`;
* `hbeta_pos`, `two_hbeta_le`: `h(β) ≥ 1`, and `2h(β) ≤ H` if the search succeeds;
* `R_le_two_a`: `R ≤ 2a` (so `a ≥ 1`);
* `betaOf_nonneg`, `betaOf_y`, `betaOf_supp`: `β ≥ 0`, `β_y = 0`, `supp β ⊆ {x} ∪ V`.
-/

namespace QuiverMutation.SimpleDesc

open Matrix

variable {n : ℕ} {κ : Cfg}

lemma dot_nonneg_of_nonneg {h z : Vec n} (hh : ∀ j, 0 < h j) (hz : ∀ c, 0 ≤ z c) : 0 ≤ h ⬝ᵥ z :=
  Finset.sum_nonneg fun c _ => mul_nonneg (hh c).le (hz c)

lemma ev_apply (j c : Fin n) : ev j c = if c = j then 1 else 0 := by
  simp [ev, Pi.single_apply]

section
variable {E : Mat n} {h : Vec n} {x y : Fin n}

lemma elig_two_le {j : Fin n} (hj : elig κ E h x y j = true) : 2 * h j ≤ h y := by
  simp only [elig, Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1

lemma elig_low {j : Fin n} (hj : elig κ E h x y j = true) : -(κ.K) * symA E x y ≤ symA E y j := by
  simp only [elig, Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2

lemma elig_y_false (hy : 0 < h y) : elig κ E h x y y = false := by
  by_contra hc
  have := elig_two_le (Bool.not_eq_false _ ▸ hc)
  omega

/-- The three shift-size facts: `k ≥ 0`, `2(h_x + k g) ≤ H`, `R ≤ 2(R − kL)`. -/
lemma shiftK_facts (hpos : ∀ j, 0 < h j) (hR : 0 < symA E x y) (hx : 2 * h x ≤ h y) {z : Vec n}
    (hz : ∀ c, 0 ≤ z c) :
    0 ≤ shiftK E h x y z ∧ 2 * (h x + shiftK E h x y z * (h ⬝ᵥ (ev x + z))) ≤ h y ∧
      symA E x y ≤ 2 * (symA E x y + shiftK E h x y z * (symA E y ⬝ᵥ (ev x + z))) := by
  have hg : 0 < h ⬝ᵥ (ev x + z) := by
    rw [dotProduct_add, dot_ev]; have := dot_nonneg_of_nonneg hpos hz; have := hpos x; omega
  set g := h ⬝ᵥ (ev x + z)
  set L := -(symA E y ⬝ᵥ (ev x + z)) with hL
  set kh := (h y - 2 * h x) / (2 * g)
  have hkh0 : 0 ≤ kh := Int.ediv_nonneg (by omega) (by omega)
  have hkh1 : kh * (2 * g) ≤ h y - 2 * h x := Int.ediv_mul_le _ (by omega)
  have hk : shiftK E h x y z = if 0 < L then min kh (symA E x y / (2 * L)) else kh := rfl
  have hAL : symA E y ⬝ᵥ (ev x + z) = -L := by rw [hL, neg_neg]
  rw [hAL]
  by_cases hL0 : 0 < L
  · rw [if_pos hL0] at hk
    have hq0 : 0 ≤ symA E x y / (2 * L) := Int.ediv_nonneg hR.le (by omega)
    have hq1 : symA E x y / (2 * L) * (2 * L) ≤ symA E x y := Int.ediv_mul_le _ (by omega)
    rw [hk]
    have hm1 := min_le_left kh (symA E x y / (2 * L))
    have hm2 := min_le_right kh (symA E x y / (2 * L))
    have hm0 : 0 ≤ min kh (symA E x y / (2 * L)) := le_min hkh0 hq0
    set k := min kh (symA E x y / (2 * L))
    refine ⟨hm0, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · rw [if_neg hL0] at hk
    rw [hk]
    refine ⟨hkh0, by nlinarith, by nlinarith⟩

lemma kOf_some {z : Vec n} (hs : search κ E h x y = some z) : kOf κ E h x y = shiftK E h x y z := by
  simp [kOf, hs]

lemma kOf_none (hs : search κ E h x y = none) : kOf κ E h x y = 0 := by
  simp [kOf, hs]

variable (hE : UnitDiag E) (hpos : ∀ j, 0 < h j) (hc : choosePair E h = some (x, y))
include hE hpos hc

lemma search_facts {z : Vec n} (hs : search κ E h x y = some z) :
    0 ≤ kOf κ E h x y ∧ 2 * (h x + kOf κ E h x y * (h ⬝ᵥ (ev x + z))) ≤ h y ∧
      symA E x y ≤ 2 * (symA E x y + kOf κ E h x y * (symA E y ⬝ᵥ (ev x + z))) := by
  obtain ⟨hxV, ⟨-, hz, -⟩, -, -⟩ := search_spec hE hs
  rw [kOf_some hs]
  exact shiftK_facts hpos (choosePair_spec hc).1 (elig_two_le hxV) hz

lemma kOf_nonneg : 0 ≤ kOf κ E h x y := by
  rcases hs : search κ E h x y with _ | z
  · rw [kOf_none hs]
  · exact (search_facts hE hpos hc hs).1

lemma hbeta_eq {z : Vec n} (hs : search κ E h x y = some z) :
    h ⬝ᵥ betaOf κ E h x y = h x + kOf κ E h x y * (h ⬝ᵥ (ev x + z)) := by
  rw [betaOf_some hs]
  simp only [dotProduct_add, dotProduct_smul, dot_ev, smul_eq_mul]; ring

lemma aOf_eq {z : Vec n} (hs : search κ E h x y = some z) :
    aOf κ E h x y = symA E x y + kOf κ E h x y * (symA E y ⬝ᵥ (ev x + z)) := by
  rw [aOf, betaOf_some hs]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [show symA E y ⬝ᵥ ev x = symA E x y by rw [dot_ev, symA_symm]]; ring

/-- `2h(β) ≤ H` after a successful search. -/
lemma two_hbeta_le {z : Vec n} (hs : search κ E h x y = some z) : 2 * (h ⬝ᵥ betaOf κ E h x y) ≤ h y := by
  rw [hbeta_eq hE hpos hc hs]; exact (search_facts hE hpos hc hs).2.1

/-- `h(β) ≥ h_x ≥ 1`. -/
lemma hx_le_hbeta : h x ≤ h ⬝ᵥ betaOf κ E h x y := by
  rcases hs : search κ E h x y with _ | z
  · rw [betaOf_none hs, dot_ev]
  · rw [hbeta_eq hE hpos hc hs]
    obtain ⟨-, ⟨-, hz, -⟩, -, -⟩ := search_spec hE hs
    have : 0 ≤ h ⬝ᵥ (ev x + z) := by
      rw [dotProduct_add, dot_ev]; have := dot_nonneg_of_nonneg hpos hz; have := hpos x; omega
    have := kOf_nonneg (κ := κ) hE hpos hc
    nlinarith

/-- `R ≤ 2a`. -/
lemma R_le_two_a : symA E x y ≤ 2 * aOf κ E h x y := by
  rcases hs : search κ E h x y with _ | z
  · rw [aOf, betaOf_none hs, dot_ev]; have := (choosePair_spec hc).1; have := symA_symm E y x; omega
  · rw [aOf_eq hE hpos hc hs]; exact (search_facts hE hpos hc hs).2.2

lemma one_le_a : 1 ≤ aOf κ E h x y := by
  have := R_le_two_a (κ := κ) hE hpos hc; have := (choosePair_spec hc).1; omega

/-- `β ≥ 0`, `β_y = 0`, and `β` is supported on `{x} ∪ V`. -/
lemma betaOf_supp (c : Fin n) :
    0 ≤ betaOf κ E h x y c ∧ (betaOf κ E h x y c ≠ 0 → c = x ∨ elig κ E h x y c = true) := by
  have hxy := choosePair_ne hc
  rcases hs : search κ E h x y with _ | z
  · rw [betaOf_none hs, ev_apply]
    split_ifs with h1
    · exact ⟨by norm_num, fun _ => Or.inl h1⟩
    · exact ⟨le_refl _, fun h0 => absurd rfl h0⟩
  · rw [betaOf_some hs]
    obtain ⟨-, ⟨-, hz, hsupp⟩, -, -⟩ := search_spec hE hs
    have hk := kOf_nonneg (κ := κ) hE hpos hc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev_apply]
    refine ⟨?_, fun h0 => ?_⟩
    · split_ifs <;> nlinarith [hz c]
    · by_cases h1 : c = x
      · exact Or.inl h1
      · right
        by_contra h2
        rw [if_neg h1, hsupp c (Bool.not_eq_true _ ▸ h2)] at h0
        simp at h0

lemma betaOf_y : betaOf κ E h x y y = 0 := by
  by_contra h0
  rcases (betaOf_supp (κ := κ) hE hpos hc y).2 h0 with h1 | h1
  · exact choosePair_ne hc h1.symm
  · rw [elig_y_false (hpos y)] at h1; exact absurd h1 (by simp)

end

end QuiverMutation.SimpleDesc
