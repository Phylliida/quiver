import QuiverMutation.TLPSurf.DMut

/-!
# Flipping a radius of the folded pair is a mutation (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips", case 3: with just
two spokes `y = r_a`, `x = r_b`, the local arrows `A → y → B → x → A` become `A → y → B`, `A → z → B`,
`B → A` (the folded face). Here the folded direction: the base face `(A, b, A + n)` with both tags on
the base becomes the two spoke faces `(A, b, ∞)`, `(b, A + n, ∞)`.

* `transfer_rad`: faces without radius sides are unchanged when only radii change their lifts.
* `polyD_flip_of_split`: flip = mutation from local contributions (general special-face predicate).
* `local_S1`: the local identity; `polyD_dflip_S1`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

variable (n) in
/-- No radius sits on a side of `F`. -/
def NoRad (T : Fin m → DArc) (F : ℕ × ℕ × Option ℕ) : Prop :=
  ∀ i, IsRad n (T i) → ¬ (Sits n T i (F.1, some F.2.1) ∨ Sits n T i (F.1, F.2.2) ∨
    Sits n T i (F.2.1, F.2.2))

lemma lift_per (T₁ T₂ : Fin m → DArc) {x : DArc} (hx : ¬ IsRad n x) (s : ℕ) :
    lift n T₁ x s = lift n T₂ x s := by
  unfold lift
  rw [if_neg (fun h => hx h.1), if_neg (fun h => hx h.1)]

/-- A lift of a radius is not a boundary side and not a lift of a peripheral arc (`n ≥ 2`). -/
lemma rad_lift_not {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {j i : Fin m}
    (hj : IsRad n (T j)) (hi : ¬ IsRad n (T i)) {c : LChord} (hjc : Sits n T j c) :
    ¬ c.2 = some (c.1 + 1) ∧ ¬ Sits n T i c := by
  obtain ⟨u, w⟩ := c
  rcases w with _ | v
  · exact ⟨by simp, fun h => hi (sits_spoke h).1.1⟩
  · obtain ⟨hj1, s, hs, e1, e2⟩ := sits_fin hjc
    have cj := (valid_coord hT j).2.2.2.1.2 hj
    refine ⟨by simp only [Option.some.injEq]; omega, fun h => ?_⟩
    obtain ⟨-, s', hs', e3, e4⟩ := sits_fin h
    have ci := valid_coord hT i
    have : ¬ (T i).b = (T i).a + n := fun e => hi (ci.2.2.2.1.1 e)
    have := ci.2.2.1
    omega

lemma rad_lift_side {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {j : Fin m}
    (hj : IsRad n (T j)) {c : LChord} (hjc : Sits n T j c) : ¬ c.2 = some (c.1 + 1) := by
  obtain ⟨u, w⟩ := c
  rcases w with _ | v
  · simp
  · obtain ⟨hj1, s, hs, e1, e2⟩ := sits_fin hjc
    have cj := (valid_coord hT j).2.2.2.1.2 hj
    simp only [Option.some.injEq]; omega

/-- **Faces without radius sides are unchanged** when only the label `k` changes, from a radius to a
radius (all radii may change their lifts: spokes ↔ base chords). -/
lemma transfer_rad {T₁ T₂ : Fin m → DArc} (hT₂ : IsDTri n T₂) (hn : 2 ≤ n)
    {k : Fin m} (hupd : ∀ i, i ≠ k → T₂ i = T₁ i) (hk1 : IsRad n (T₁ k)) (hk2 : IsRad n (T₂ k))
    {F : ℕ × ℕ × Option ℕ} (hF : F ∈ faceSet n T₁) (hR : NoRad n T₁ F) :
    F ∈ faceSet n T₂ ∧ NoRad n T₂ F ∧ ∀ i j, fw n T₂ F i j = fw n T₁ F i j := by
  have hrad : ∀ i, IsRad n (T₂ i) ↔ IsRad n (T₁ i) := by
    intro i
    by_cases hi : i = k
    · subst hi; exact ⟨fun _ => hk1, fun _ => hk2⟩
    · rw [hupd i hi]
  have sper : ∀ i, ¬ IsRad n (T₁ i) → ∀ c, Sits n T₂ i c ↔ Sits n T₁ i c := by
    intro i hi c
    have hik : i ≠ k := by rintro rfl; exact hi hk1
    unfold Sits
    rw [hupd i hik]
    simp only [lift_per T₂ T₁ hi]
  unfold faceSet at hF ⊢
  rw [Finset.mem_filter] at hF ⊢
  obtain ⟨hb, f1, f2, e1, e2, e3⟩ := hF
  have edge : ∀ c, EdgeL n T₁ c → (∀ i, IsRad n (T₁ i) → ¬ Sits n T₁ i c) →
      EdgeL n T₂ c ∧ ∀ j, IsRad n (T₂ j) → ¬ Sits n T₂ j c := by
    intro c he hno
    have hE : c.2 = some (c.1 + 1) ∨ ∃ i, ¬ IsRad n (T₁ i) ∧ Sits n T₁ i c := by
      rcases he with h | ⟨i, hi⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, fun r => hno i r hi, hi⟩
    refine ⟨?_, fun j hj hjc => ?_⟩
    · rcases hE with h | ⟨i, hi, hic⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, (sper i hi c).2 hic⟩
    · rcases hE with h | ⟨i, hi, hic⟩
      · exact rad_lift_side hT₂ hn hj hjc h
      · exact (rad_lift_not hT₂ hn hj (i := i) (by rw [hrad]; exact hi) hjc).2 ((sper i hi c).2 hic)
  have n1 : ∀ i, IsRad n (T₁ i) → ¬ Sits n T₁ i (F.1, some F.2.1) :=
    fun i hi h => hR i hi (Or.inl h)
  have n2 : ∀ i, IsRad n (T₁ i) → ¬ Sits n T₁ i (F.1, F.2.2) :=
    fun i hi h => hR i hi (Or.inr (Or.inl h))
  have n3 : ∀ i, IsRad n (T₁ i) → ¬ Sits n T₁ i (F.2.1, F.2.2) :=
    fun i hi h => hR i hi (Or.inr (Or.inr h))
  obtain ⟨g1, m1⟩ := edge _ e1 n1
  obtain ⟨g2, m2⟩ := edge _ e2 n2
  obtain ⟨g3, m3⟩ := edge _ e3 n3
  refine ⟨⟨hb, f1, f2, g1, g2, g3⟩, fun j hj h => ?_, fun i j => ?_⟩
  · rcases h with h | h | h
    exacts [m1 j hj h, m2 j hj h, m3 j hj h]
  · have s : ∀ (l : Fin m) c, (c = (F.1, some F.2.1) ∨ c = (F.1, F.2.2) ∨ c = (F.2.1, F.2.2)) →
        (Sits n T₂ l c ↔ Sits n T₁ l c) := by
      intro l c hc
      by_cases hl : IsRad n (T₁ l)
      · have hl2 : IsRad n (T₂ l) := (hrad l).2 hl
        rcases hc with rfl | rfl | rfl
        · exact ⟨fun h => absurd h (m1 l hl2), fun h => absurd h (n1 l hl)⟩
        · exact ⟨fun h => absurd h (m2 l hl2), fun h => absurd h (n2 l hl)⟩
        · exact ⟨fun h => absurd h (m3 l hl2), fun h => absurd h (n3 l hl)⟩
      · exact sper l hl c
    unfold fw
    rw [s i _ (Or.inl rfl), s i _ (Or.inr (Or.inl rfl)), s i _ (Or.inr (Or.inr rfl)),
      s j _ (Or.inl rfl), s j _ (Or.inr (Or.inl rfl)), s j _ (Or.inr (Or.inr rfl))]

/-- **Flip = mutation from local contributions**, with an arbitrary special-face predicate. -/
theorem polyD_flip_of_split {T T' : Fin m → DArc} {k : Fin m}
    (P : (ℕ × ℕ × Option ℕ) → Prop) (P' : (ℕ × ℕ × Option ℕ) → Prop)
    (hset : (faceSet n T).filter (fun F => ¬ P F) = (faceSet n T').filter (fun F => ¬ P' F))
    (hrem : ∀ F ∈ (faceSet n T).filter (fun F => ¬ P F), ∀ i j, fw n T' F i j = fw n T F i j)
    (hzero : ∀ F ∈ (faceSet n T).filter (fun F => ¬ P F), ∀ i, fw n T F i k = 0 ∧ fw n T F k i = 0)
    (L L' : Fin m → Fin m → ℤ)
    (hL : ∀ i j, ∑ F ∈ (faceSet n T).filter P, (fw n T F i j - fw n T F j i) = L i j)
    (hL' : ∀ i j, ∑ F ∈ (faceSet n T').filter P', (fw n T' F i j - fw n T' F j i) = L' i j)
    (hk : ∀ i j, i = k ∨ j = k → L' i j = - L i j)
    (hne : ∀ i j, i ≠ k → j ≠ k →
      L' i j = L i j + pos (L i k) * pos (L k j) - pos (-L i k) * pos (-L k j)) :
    polyD n T' = mutate k (polyD n T) := by
  have split : ∀ (T₀ : Fin m → DArc) (Q : (ℕ × ℕ × Option ℕ) → Prop) (i j : Fin m),
      polyD n T₀ i j = ∑ F ∈ (faceSet n T₀).filter (fun F => ¬ Q F), (fw n T₀ F i j - fw n T₀ F j i) +
        ∑ F ∈ (faceSet n T₀).filter Q, (fw n T₀ F i j - fw n T₀ F j i) := by
    intro T₀ Q i j
    unfold polyD
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hR : ∀ i j, ∑ F ∈ (faceSet n T').filter (fun F => ¬ P' F), (fw n T' F i j - fw n T' F j i) =
      ∑ F ∈ (faceSet n T).filter (fun F => ¬ P F), (fw n T F i j - fw n T F j i) := by
    intro i j
    rw [← hset]
    exact Finset.sum_congr rfl (fun F hF => by rw [hrem F hF, hrem F hF])
  have hz : ∀ i, ∑ F ∈ (faceSet n T).filter (fun F => ¬ P F), (fw n T F i k - fw n T F k i) = 0 ∧
      ∑ F ∈ (faceSet n T).filter (fun F => ¬ P F), (fw n T F k i - fw n T F i k) = 0 := by
    intro i
    constructor <;> refine Finset.sum_eq_zero (fun F hF => ?_) <;>
      rw [(hzero F hF i).1, (hzero F hF i).2] <;> simp
  have hBk : ∀ i, polyD n T i k = L i k ∧ polyD n T k i = L k i := by
    intro i
    rw [split T P i k, split T P k i, (hz i).1, (hz i).2, hL, hL]
    simp
  ext i j
  unfold mutate
  have eT : polyD n T i j = ∑ F ∈ (faceSet n T).filter (fun F => ¬ P F),
      (fw n T F i j - fw n T F j i) + L i j := by rw [split T P i j, hL]
  rw [split T' P' i j, hR, hL']
  by_cases hij : i = k ∨ j = k
  · rw [if_pos hij, hk i j hij, eT]
    rcases hij with rfl | rfl
    · rw [(hz j).2]; ring
    · rw [(hz i).1]; ring
  · rw [if_neg hij, eT]
    push Not at hij
    rw [hne i j hij.1 hij.2, (hBk i).1, (hBk j).2]
    ring

/-- **The only face on a base chord** `(A, A + n)` (folded form) is the base face. -/
theorem face_base {T : Fin m → DArc} (hT : IsDTri n T) (hF : IsFolded n T) {A b : ℕ}
    (h1 : A < b) (h2 : b < A + n) (eAb : EdgeL n T (A, some b)) (ebA : EdgeL n T (b, some (A + n)))
    {G : ℕ × ℕ × Option ℕ} (hG : IsFace n T G)
    (hs : (G.1 = A ∧ G.2.1 = A + n) ∨ (G.1 = A ∧ G.2.2 = some (A + n)) ∨
      (G.2.1 = A ∧ G.2.2 = some (A + n))) : G = (A, b, some (A + n)) := by
  obtain ⟨u, v, w⟩ := G
  obtain ⟨f1, f2, euv, euw, evw⟩ := hG
  simp only at f1 f2 euv euw evw hs ⊢
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exfalso
    rcases w with _ | w'
    · rcases euw with h | ⟨i, hi⟩
      · simp at h
      · exact (sits_spoke hi).1.2 hF
    · have := f2 w' rfl
      have := (euw.fin_lt hT).2
      omega
  · have c1 := noncross_fin hT euv ebA
    have c2 := noncross_fin hT eAb evw
    have := f2 _ rfl
    simp only [Prod.mk.injEq, true_and, and_true]
    omega
  · exfalso
    have := (euw.fin_lt hT).2
    omega

/-- The sum over a single special face. -/
lemma sum_one_face {T : Fin m → DArc} (hT : IsDTri n T) {P : (ℕ × ℕ × Option ℕ) → Prop}
    {F1 : ℕ × ℕ × Option ℕ} (hF1 : IsFace n T F1) (h1u : F1.1 < 4 * n) (h1s : F1.2.1 ≤ F1.1 + n)
    (h1w : ∀ w, F1.2.2 = some w → w ≤ F1.1 + n) (hP1 : P (normF n F1))
    (hall : ∀ F ∈ faceSet n T, P F → F = normF n F1) (i j : Fin m) :
    ∑ F ∈ (faceSet n T).filter P, (fw n T F i j - fw n T F j i) = fw n T F1 i j - fw n T F1 j i := by
  obtain ⟨m1, w1⟩ := normF_mem hT hF1 h1u h1s h1w
  have hset : (faceSet n T).filter P = {normF n F1} := by
    ext F
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩; exact hall F h1 h2
    · rintro rfl; exact ⟨m1, hP1⟩
  rw [hset, Finset.sum_singleton, w1, w1]

/-- Arrows of the base face `(A, b, A + n)` (both tags `k`, `x'` on the base). -/
noncomputable def sF (k x' : Fin m) (PA PB : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PA i ∧ (j = k ∨ j = x')) + ind ((i = k ∨ i = x') ∧ PB j) + ind (PB i ∧ PA j)
/-- Arrows of the spoke face `(A, b, ∞)` (`x'` at `A`, `k` at `b`). -/
noncomputable def sG1 (k x' : Fin m) (PA : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PA i ∧ j = x') + ind (i = x' ∧ j = k) + ind (i = k ∧ PA j)
/-- Arrows of the spoke face `(b, A + n, ∞)`. -/
noncomputable def sG2 (k x' : Fin m) (PB : Fin m → Prop) (i j : Fin m) : ℤ :=
  ind (PB i ∧ j = k) + ind (i = k ∧ j = x') + ind (i = x' ∧ PB j)

/-- **The local identity of the folded flip.** -/
lemma local_S1 {k x' : Fin m} {PA PB : Fin m → Prop} (hkx : k ≠ x') (hk : ¬ PA k ∧ ¬ PB k)
    (hx : ¬ PA x' ∧ ¬ PB x') (hex : ∀ l, ¬ (PA l ∧ PB l)) :
    (∀ i j, i = k ∨ j = k →
      (sG1 k x' PA i j - sG1 k x' PA j i) + (sG2 k x' PB i j - sG2 k x' PB j i) =
        -(sF k x' PA PB i j - sF k x' PA PB j i)) ∧
    (∀ i j, i ≠ k → j ≠ k →
      (sG1 k x' PA i j - sG1 k x' PA j i) + (sG2 k x' PB i j - sG2 k x' PB j i) =
        (sF k x' PA PB i j - sF k x' PA PB j i) +
        pos (sF k x' PA PB i k - sF k x' PA PB k i) * pos (sF k x' PA PB k j - sF k x' PA PB j k) -
        pos (-(sF k x' PA PB i k - sF k x' PA PB k i)) *
          pos (-(sF k x' PA PB k j - sF k x' PA PB j k))) := by
  obtain ⟨ka, kb⟩ := hk
  obtain ⟨xa, xb⟩ := hx
  have hxk : x' ≠ k := fun e => hkx e.symm
  constructor
  · intro i j hij
    unfold sF sG1 sG2
    rcases hij with rfl | rfl
    · by_cases hj : j = i
      · subst hj; simp [ind, ka, kb, hkx]
      · have hj' : i ≠ j := fun e => hj e.symm
        by_cases hjx : j = x'
        · subst hjx; simp [ind, ka, kb, xa, xb, hkx, hxk]
        · by_cases pa : PA j <;> by_cases pb : PB j <;>
            simp [ind, ka, kb, hj, hj', hjx, pa, pb, hkx]
    · by_cases hi : i = j
      · subst hi; simp [ind, ka, kb, hkx]
      · have hi' : j ≠ i := fun e => hi e.symm
        by_cases hix : i = x'
        · subst hix; simp [ind, ka, kb, xa, xb, hkx, hxk]
        · by_cases pa : PA i <;> by_cases pb : PB i <;>
            simp [ind, ka, kb, hi, hi', hix, pa, pb, hkx]
  · intro i j hi hj
    have hik : k ≠ i := fun e => hi e.symm
    have hjk : k ≠ j := fun e => hj e.symm
    unfold sF sG1 sG2
    by_cases hix : i = x'
    · subst hix
      by_cases hjx : j = i
      · subst hjx; simp [ind, ka, kb, xa, xb]
      · by_cases pa : PA j <;> by_cases pb : PB j <;>
          simp [ind, pos, xa, xb, hi, hj, hik, hjk, hjx, pa, pb, ka, kb]
    · by_cases hjx : j = x'
      · subst hjx
        by_cases pa : PA i <;> by_cases pb : PB i <;>
          simp [ind, pos, xa, xb, hi, hj, hik, hjk, hix, pa, pb, ka, kb]
      · have ei := hex i; have ej := hex j
        by_cases pa : PA i <;> by_cases pb : PB i <;> by_cases qa : PA j <;> by_cases qb : PB j <;>
          simp_all [ind, pos]

set_option maxHeartbeats 1000000 in
/-- **Flipping a radius of the folded pair is the mutation** [P10-PROOF, type D, Flips, case 3]. -/
theorem polyD_dflip_S1 {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {k : Fin m}
    (hk : IsRad n (T k)) (hF : IsFolded n T) : polyD n (dflip n T k) = mutate k (polyD n T) := by
  obtain ⟨b, t, hb1, hb2, eAb, ebA, ht, ht1, ht2, hfd⟩ := flipData_S1 hT hk hF hn
  have hdf : dflip n T k = Function.update T k ⟨b - t, b - t + n, !(T k).t⟩ := by
    unfold dflip; rw [dflipArc_eq hT hfd]
  rw [hdf]
  set y : DArc := ⟨b - t, b - t + n, !(T k).t⟩ with hy
  set T' := Function.update T k y with hT'def
  have hT' : IsDTri n T' := hfd.isDTri hT
  have hupd : ∀ i, i ≠ k → T' i = T i := fun i hi => Function.update_of_ne hi _ _
  have hTk' : T' k = y := Function.update_self _ _ _
  have ck := valid_coord hT k
  have hkb : (T k).b = (T k).a + n := hk
  have hks : ¬ SpokeLab n T (T k) := fun h => h.2 hF
  obtain ⟨a0, ha0⟩ := hF
  have e0 := folded_rad hT ha0 hk
  -- the other tag
  obtain ⟨x', hx'⟩ : ∃ x', T x' = ⟨(T k).a, (T k).a + n, !(T k).t⟩ := by
    obtain ⟨⟨j0, hj0⟩, ⟨j1, hj1⟩⟩ := ha0
    rcases Bool.eq_false_or_eq_true (T k).t with h | h
    · exact ⟨j0, by rw [hj0, e0, h]; rfl⟩
    · exact ⟨j1, by rw [hj1, e0, h]; rfl⟩
  have hx'k : x' ≠ k := by
    intro e
    have := congrArg DArc.t hx'
    rw [e] at this
    simp only at this
    revert this
    cases (T k).t <;> decide
  have hkx' : k ≠ x' := fun e => hx'k e.symm
  have hx'r : IsRad n (T x') := by rw [hx']; rfl
  have hx's : ¬ SpokeLab n T (T x') := fun h => h.2 ⟨a0, ha0⟩
  -- radii
  have radT : ∀ i, IsRad n (T i) → i = k ∨ i = x' := by
    intro i hi
    have ei := folded_rad hT ha0 hi
    have hbi : (T i).b = (T i).a + n := hi
    rcases Bool.eq_false_or_eq_true ((T i).t == (T k).t) with h | h
    · left; apply hT.inj
      have : (T i).t = (T k).t := by simpa using h
      exact darc_eq (by omega) (by omega) this
    · right; apply hT.inj
      rw [hx']
      have : (T i).t = !(T k).t := by
        revert h; cases (T i).t <;> cases (T k).t <;> decide
      exact darc_eq (by simp; omega) (by simp; omega) this
  have yr : IsRad n y := by unfold IsRad; simp [hy]
  have radT' : ∀ i, IsRad n (T' i) → i = k ∨ i = x' := by
    intro i hi
    by_cases hik : i = k
    · exact Or.inl hik
    · rw [hupd i hik] at hi; exact radT i hi
  have hF' : ¬ IsFolded n T' := by
    rintro ⟨a1, ⟨i1, hi1⟩, ⟨j1, hj1⟩⟩
    have r1 : IsRad n (T' i1) := by rw [hi1]; rfl
    have r2 : IsRad n (T' j1) := by rw [hj1]; rfl
    have tag : ∀ i, IsRad n (T' i) → (T' i).t = !(T k).t := by
      intro i hi
      rcases radT' i hi with rfl | rfl
      · rw [hTk']
      · rw [hupd _ hx'k, hx']
    have t1 := tag i1 r1; have t2 := tag j1 r2
    rw [hi1] at t1; rw [hj1] at t2
    simp only at t1 t2
    rw [← t1] at t2; exact Bool.false_ne_true t2.symm
  have hys : SpokeLab n T' (T' k) := ⟨by rw [hTk']; exact yr, hF'⟩
  have hx's' : SpokeLab n T' (T' x') := ⟨by rw [hupd _ hx'k]; exact hx'r, hF'⟩
  set A := (T k).a + n with hA
  -- lifts of the radii
  have hkbase : Sits n T k (A, some (A + n)) := by
    have := sits_of_fin hks (s := n) (by unfold Sh; omega); rwa [hkb] at this
  have hxbase : Sits n T x' (A, some (A + n)) := by
    have := sits_of_fin hx's (s := n) (by unfold Sh; omega)
    rwa [hx', show (T k).a + n + n = A + n by omega] at this
  have hyk : Sits n T' k (b, none) := by
    have := sits_of_spoke hys (s := t) (by unfold Sh; omega)
    rwa [hTk', show y.a + t = b by simp [hy]; omega] at this
  have hx1 : Sits n T' x' (A, none) := by
    have := sits_of_spoke hx's' (s := n) (by unfold Sh; omega)
    rwa [hupd _ hx'k, hx'] at this
  have hx2 : Sits n T' x' (A + n, none) := by
    have := sits_of_spoke hx's' (s := 2 * n) (by unfold Sh; omega)
    rwa [hupd _ hx'k, hx', show (T k).a + 2 * n = A + n by omega] at this
  have hAn : n ≤ A := by omega
  have hA2 : A < 2 * n := by omega
  have hbA : A < b := by omega
  have hbA2 : b < A + n := by omega
  have ebA0 : EdgeL n T (b, some (A + n)) := by
    rwa [show A + n = (T k).a + 2 * n by omega]
  -- sitting characterizations
  have iB : ∀ l, Sits n T l (A, some (A + n)) ↔ l = k ∨ l = x' := by
    intro l
    constructor
    · intro h
      obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h
      have cl := valid_coord hT l
      exact radT l (cl.2.2.2.1.1 (by omega))
    · rintro (rfl | rfl)
      · exact hkbase
      · exact hxbase
  have notx : ∀ s0, Sh n s0 → (T k).a + s0 ≠ b := by
    intro s0 hs0 e; unfold Sh at hs0; omega
  have iK : ∀ l, Sits n T' l (b, none) ↔ l = k := by
    intro l
    refine ⟨fun h => ?_, fun h => h ▸ hyk⟩
    obtain ⟨h1, s0, hs0, e1⟩ := sits_spoke h
    rcases radT' l h1.1 with h' | h'
    · exact h'
    · subst h'
      rw [hupd _ hx'k, hx'] at e1
      exact absurd e1.symm (notx s0 hs0)
  have yA : ∀ s0, Sh n s0 → y.a + s0 ≠ A ∧ y.a + s0 ≠ A + n := by
    intro s0 hs0
    simp only [hy]; unfold Sh at hs0; constructor <;> omega
  have iX1 : ∀ l, Sits n T' l (A, none) ↔ l = x' := by
    intro l
    refine ⟨fun h => ?_, fun h => h ▸ hx1⟩
    obtain ⟨h1, s0, hs0, e1⟩ := sits_spoke h
    rcases radT' l h1.1 with h' | h'
    · subst h'; rw [hTk'] at e1; exact absurd e1.symm (yA s0 hs0).1
    · exact h'
  have iX2 : ∀ l, Sits n T' l (A + n, none) ↔ l = x' := by
    intro l
    refine ⟨fun h => ?_, fun h => h ▸ hx2⟩
    obtain ⟨h1, s0, hs0, e1⟩ := sits_spoke h
    rcases radT' l h1.1 with h' | h'
    · subst h'; rw [hTk'] at e1; exact absurd e1.symm (yA s0 hs0).2
    · exact h'
  have sfin : ∀ l (u v : ℕ), v < u + n → (Sits n T' l (u, some v) ↔ Sits n T l (u, some v)) := by
    intro l u v huv
    by_cases hl : IsRad n (T l)
    · have hl' : l = k ∨ l = x' := radT l hl
      have r' : IsRad n (T' l) := by
        rcases hl' with rfl | rfl
        · rw [hTk']; exact yr
        · rw [hupd _ hx'k]; exact hl
      constructor
      · intro h; exact absurd ⟨r', hF'⟩ (sits_fin h).1
      · intro h
        obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h
        have := (valid_coord hT l).2.2.2.1.2 hl
        omega
    · have hlk : l ≠ k := by rintro rfl; exact hl hk
      unfold Sits
      rw [hupd l hlk]
      simp only [lift_per T' T hl]
  have sA := fun l => sfin l A b (by omega)
  have sB := fun l => sfin l b (A + n) (by omega)
  have nA : ∀ l, l = k ∨ l = x' → ¬ Sits n T l (A, some b) := by
    rintro l hl h
    obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h
    have r : IsRad n (T l) := by rcases hl with rfl | rfl; exacts [hk, hx'r]
    have := (valid_coord hT l).2.2.2.1.2 r
    omega
  have nB : ∀ l, l = k ∨ l = x' → ¬ Sits n T l (b, some (A + n)) := by
    rintro l hl h
    obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h
    have r : IsRad n (T l) := by rcases hl with rfl | rfl; exacts [hk, hx'r]
    have := (valid_coord hT l).2.2.2.1.2 r
    omega
  have hex : ∀ l, ¬ (Sits n T l (A, some b) ∧ Sits n T l (b, some (A + n))) :=
    fun l h => sits_two hT h.1 h.2 hbA (by omega)
  -- edges and faces of `T'`
  have eT' : ∀ u v, v < u + n → EdgeL n T (u, some v) → EdgeL n T' (u, some v) := by
    intro u v huv h
    rcases h with h | ⟨i, hi⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, (sfin i u v huv).2 hi⟩
  have eAb' := eT' A b (by omega) eAb
  have ebA' := eT' b (A + n) (by omega) ebA0
  have hq' : QuadD n T' A b (A + n) none :=
    ⟨hbA, hbA2, fun _ h => by simp at h, eAb', ebA', Or.inr ⟨x', hx2⟩, Or.inr ⟨x', hx1⟩⟩
  have fFb : IsFace n T (A, b, some (A + n)) :=
    ⟨hbA, fun w hw => (Option.some.inj hw) ▸ hbA2, eAb, Or.inr ⟨k, hkbase⟩, ebA0⟩
  have fG1 : IsFace n T' (A, b, none) :=
    ⟨hbA, fun _ h => by simp at h, eAb', Or.inr ⟨x', hx1⟩, Or.inr ⟨k, hyk⟩⟩
  have fG2 : IsFace n T' (b, A + n, none) :=
    ⟨hbA2, fun _ h => by simp at h, ebA', Or.inr ⟨k, hyk⟩, Or.inr ⟨x', hx2⟩⟩
  obtain ⟨ta1, ta2, ta3⟩ := normT_cases (n := n) (u := A) (by omega)
  obtain ⟨tb1, tb2, tb3⟩ := normT_cases (n := n) (u := b) (by omega)
  have hFT : IsFolded n T := ⟨a0, ha0⟩
  have hL := sum_one_face hT (P := KSide n T k) fFb (by simp only; omega) (by simp only; omega)
    (fun w hw => by simp only [Option.some.injEq] at hw ⊢; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT hkbase (t := normT n A) ta1 ta2)))
    (fun F hF hK => by
      obtain ⟨t1, ht1', hpos⟩ := kside_shift hT hF hK hkbase (by simp only; omega)
        (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT hF ht1'
      have := face_base hT hFT hbA hbA2 eAb ebA0 hG (by simpa using hpos)
      exact eq_normF hfF.1.1 (by omega) this)
  have hL' := sum_two_faces hT' fG1 fG2 (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (by simp only; omega) (fun w hw => by simp at hw)
    (fun w hw => by simp at hw)
    (by unfold normF; simp only [ne_eq, Prod.mk.injEq]; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inr (by
          have := sits_sub hT' hyk (t := normT n A) ta1 (by omega); simpa using this)))
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (by
          have := sits_sub hT' hyk (t := normT n b) tb1 tb2; simpa using this)))
    (fun F hF hK => by
      obtain ⟨t1, ht1', hpos⟩ := kside_shift hT' hF hK hyk (by simp only; omega)
        (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT' hF ht1'
      rcases face_bd hT' hq' hG (by simpa using hpos) with hG' | hG'
      · exact Or.inl (eq_normF hfF.1.1 (by omega) hG')
      · exact Or.inr (eq_normF hfF.1.1 (by omega) hG'))
  -- the complements
  have sameT : ∀ c, Sits n T x' c → Sits n T k c := by
    rintro c ⟨s0, hs0, hl⟩
    refine ⟨s0, hs0, ?_⟩
    rw [← hl, lift_of_fin hks, lift_of_fin hx's, hx', hkb]
  have noradT : ∀ F, ¬ KSide n T k F → NoRad n T F := by
    intro F hK l hl hs
    rcases radT l hl with rfl | rfl
    · exact hK hs
    · rcases hs with h | h | h
      · exact hK (Or.inl (sameT _ h))
      · exact hK (Or.inr (Or.inl (sameT _ h)))
      · exact hK (Or.inr (Or.inr (sameT _ h)))
  have noradT' : ∀ F ∈ faceSet n T', ¬ KSide n T' k F → NoRad n T' F := by
    intro F hF hK l hl hs
    rcases radT' l hl with rfl | rfl
    · exact hK hs
    · -- `x'` on a spoke side: the other spoke side carries `k`
      unfold faceSet at hF; rw [Finset.mem_filter] at hF
      obtain ⟨-, f1, f2, euv, euw, evw⟩ := hF
      obtain ⟨u, v, w⟩ := F
      simp only at f1 f2 euv euw evw hs hK
      have hw : w = none := by
        rcases hs with h | h | h
        · exact absurd ⟨hl, hF'⟩ (sits_fin h).1
        · rcases w with _ | w; rfl; exact absurd ⟨hl, hF'⟩ (sits_fin h).1
        · rcases w with _ | w; rfl; exact absurd ⟨hl, hF'⟩ (sits_fin h).1
      subst hw
      apply hK
      unfold KSide; simp only
      rcases euw with h | ⟨lu, hlu⟩
      · simp at h
      rcases evw with h | ⟨lv, hlv⟩
      · simp at h
      have rlu := radT' lu (sits_spoke hlu).1.1
      have rlv := radT' lv (sits_spoke hlv).1.1
      rcases rlu with rfl | rfl
      · exact Or.inr (Or.inl hlu)
      rcases rlv with rfl | rfl
      · exact Or.inr (Or.inr hlv)
      exfalso
      have hl1 := (euv.fin_lt hT').2
      by_cases hvu : v = u + n
      · subst hvu
        rcases euv with h | ⟨l', hl'⟩
        · simp only [Option.some.injEq] at h; omega
        · obtain ⟨hns, s0, hs0, e1, e2⟩ := sits_fin hl'
          have cl := valid_coord hT' l'
          exact hns ⟨cl.2.2.2.1.1 (by omega), hF'⟩
      · exact sits_two hT' hlu hlv f1 (by omega)
  have hupd' : ∀ i, i ≠ k → T i = T' i := fun i hi => (hupd i hi).symm
  have hset : (faceSet n T).filter (fun F => ¬ KSide n T k F) =
      (faceSet n T').filter (fun F => ¬ KSide n T' k F) := by
    ext F
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, g2, -⟩ := transfer_rad hT' hn hupd hk (by rw [hTk']; exact yr) h1 (noradT F h2)
      exact ⟨g1, fun h => g2 k (by rw [hTk']; exact yr) h⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨g1, g2, -⟩ := transfer_rad hT hn hupd' (by rw [hTk']; exact yr) hk h1
        (noradT' F h1 h2)
      exact ⟨g1, fun h => g2 k hk h⟩
  have hrem : ∀ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F), ∀ i j,
      fw n T' F i j = fw n T F i j := by
    intro F hF i j
    rw [Finset.mem_filter] at hF
    exact (transfer_rad hT' hn hupd hk (by rw [hTk']; exact yr) hF.1 (noradT F hF.2)).2.2 i j
  have hzero : ∀ F ∈ (faceSet n T).filter (fun F => ¬ KSide n T k F), ∀ i,
      fw n T F i k = 0 ∧ fw n T F k i = 0 := by
    intro F hF i
    rw [Finset.mem_filter] at hF
    exact fw_k_eq_zero hF.2 i
  -- the local identity
  have eF : ∀ i j, fw n T (A, b, some (A + n)) i j =
      sF k x' (fun l => Sits n T l (A, some b)) (fun l => Sits n T l (b, some (A + n))) i j := by
    intro i j; unfold fw sF; simp only [iB]
  have eG1 : ∀ i j, fw n T' (A, b, none) i j = sG1 k x' (fun l => Sits n T l (A, some b)) i j := by
    intro i j; unfold fw sG1; simp only [iX1, iK, sA]
  have eG2 : ∀ i j, fw n T' (b, A + n, none) i j =
      sG2 k x' (fun l => Sits n T l (b, some (A + n))) i j := by
    intro i j; unfold fw sG2; simp only [iX2, iK, sB]
  obtain ⟨hk', hne'⟩ := local_S1 (PA := fun l => Sits n T l (A, some b))
    (PB := fun l => Sits n T l (b, some (A + n))) hkx'
    ⟨nA k (Or.inl rfl), nB k (Or.inl rfl)⟩ ⟨nA x' (Or.inr rfl), nB x' (Or.inr rfl)⟩ hex
  refine polyD_flip_of_split (KSide n T k) (KSide n T' k) hset hrem hzero _ _ hL hL'
    (fun i j hij => ?_) (fun i j hi hj => ?_)
  · rw [eF, eF, eG1, eG1, eG2, eG2]; exact hk' i j hij
  · rw [eF, eF, eG1, eG1, eG2, eG2, eF i k, eF k i, eF k j, eF j k]
    exact hne' i j hi hj

end QuiverMutation.TLP.Punctured
