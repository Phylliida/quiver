import QuiverMutation.TLPRank4.Line

/-!
# The path tests at one position, centre by centre (TLP3)

[P10-PROOF, "Width lemma"]. `PTest M G x y δ` splits into the edge test `ETest` and one centre test
`CTest … v` per other vertex `v` (`ptest_iff`). In cost form (`ctest_iff`), with
`D = cost(x,v) - cost(y,v)`: a directed path `x → v → y` asks `δ ∈ [D, D+1]`, a directed path
`y → v → x` asks `δ ∈ [D-1, D]`, and otherwise (both incident) `δ ∈ [D-1, D+1]`.

* `ctest_mut_self`: the test at `v` is unchanged by a formal step at `v` (reversal of the incidence).
* `ctest_mut_far`: the test at `v` is unchanged by a formal step at a centre not joined to `v`.
* `etest_iff_dir`: when a directed two-path `x → v → y` is present, the edge test coincides with
  the path test (triangle windings); `ctest_of_etest`: with an edge present, the edge test implies
  the test at a source or sink `v`.
* `etest_mut_nodir`: a step at a centre carrying no directed two-path between `x, y` keeps the edge.
* `square_cost`: around a chordless square `x - a - y - b` in which `a` and `b` are sources or sinks
  for `x, y`, the two cost differences agree (winding `0`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The edge test between `x` and `y` for `δ = p_x - p_y`. -/
def ETest (M : Mat n) (G : Fin n → Fin n → ℤ) (x y : Fin n) (δ : ℤ) : Prop :=
  (0 < M x y → 0 ≤ G x y - δ ∧ G x y - δ ≤ 1) ∧ (0 < M y x → 0 ≤ G y x + δ ∧ G y x + δ ≤ 1)

/-- The two-path tests between `x` and `y` through `v`. -/
def CTest (M : Mat n) (G : Fin n → Fin n → ℤ) (x y v : Fin n) (δ : ℤ) : Prop :=
  (0 < M x v → 0 < M v y → 0 ≤ G x v + G v y - δ ∧ G x v + G v y - δ ≤ 1) ∧
  (0 < M y v → 0 < M v x → 0 ≤ G y v + G v x + δ ∧ G y v + G v x + δ ≤ 1) ∧
  (M x v ≠ 0 → M y v ≠ 0 →
    -1 ≤ δ - (cost M G x v - cost M G y v) ∧ δ - (cost M G x v - cost M G y v) ≤ 1)

lemma ptest_iff {M : Mat n} {G : Fin n → Fin n → ℤ} {x y : Fin n} {δ : ℤ} :
    PTest M G x y δ ↔ ETest M G x y δ ∧ ∀ v, v ≠ x → v ≠ y → CTest M G x y v δ :=
  and_assoc.symm

/-- **The centre test in cost form.** -/
lemma ctest_iff {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {x y v : Fin n} {δ : ℤ} :
    CTest M G x y v δ ↔
      (0 < M x v → M y v < 0 →
        cost M G x v - cost M G y v ≤ δ ∧ δ ≤ cost M G x v - cost M G y v + 1) ∧
      (0 < M y v → M x v < 0 →
        cost M G x v - cost M G y v - 1 ≤ δ ∧ δ ≤ cost M G x v - cost M G y v) ∧
      (M x v ≠ 0 → M y v ≠ 0 →
        cost M G x v - cost M G y v - 1 ≤ δ ∧ δ ≤ cost M G x v - cost M G y v + 1) := by
  have sx := hM x v; have sy := hM y v
  unfold CTest cost
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have := h1 a (by omega)
      rw [if_pos a, if_neg (by omega)]; omega
    · have := h2 a (by omega)
      rw [if_pos a, if_neg (by omega)]; omega
    · have := h3 a b; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have := h1 a (by omega)
      rw [if_pos a, if_neg (by omega)] at this; omega
    · have := h2 a (by omega)
      rw [if_pos a, if_neg (by omega)] at this; omega
    · have := h3 a b; omega

lemma ctest_congr {M : Mat n} (hM : IsSkew M) {G G' : Fin n → Fin n → ℤ} {x y v : Fin n}
    (hc : M x v ≠ 0 → M y v ≠ 0 → cost M G x v - cost M G y v = cost M G' x v - cost M G' y v)
    {δ : ℤ} : CTest M G x y v δ ↔ CTest M G' x y v δ := by
  rw [ctest_iff hM, ctest_iff hM]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · rw [← hc a.ne' b.ne]; exact h1 a b
    · rw [← hc b.ne a.ne']; exact h2 a b
    · rw [← hc a b]; exact h3 a b
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · rw [hc a.ne' b.ne]; exact h1 a b
    · rw [hc b.ne a.ne']; exact h2 a b
    · rw [hc a b]; exact h3 a b

lemma EqOnArr.ctest {M : Mat n} (hM : IsSkew M) {G G' : Fin n → Fin n → ℤ} (h : EqOnArr M G G')
    {x y v : Fin n} {δ : ℤ} : CTest M G x y v δ ↔ CTest M G' x y v δ :=
  ctest_congr hM fun a b => by rw [h.cost_eq hM a, h.cost_eq hM b]

lemma EqOnArr.etest {M : Mat n} {G G' : Fin n → Fin n → ℤ} (h : EqOnArr M G G') {x y : Fin n}
    {δ : ℤ} : ETest M G x y δ ↔ ETest M G' x y δ := by
  unfold ETest
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => by rw [← h x y a]; exact h1 a, fun a => by rw [← h y x a]; exact h2 a⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun a => by rw [h x y a]; exact h1 a, fun a => by rw [h y x a]; exact h2 a⟩

/-- **The test at a centre is unchanged by a formal step at that centre.** -/
lemma ctest_mut_self {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {x y v : Fin n}
    (hx : x ≠ v) (hy : y ≠ v) {δ : ℤ} :
    CTest (mutate v M) (fstep M v G) x y v δ ↔ CTest M G x y v δ := by
  rw [ctest_iff (mutate_isSkew hM), ctest_iff hM, mutate_apply_k_right, mutate_apply_k_right]
  have cx : M x v ≠ 0 → cost (mutate v M) (fstep M v G) x v =
      cost M G x v - (if M x v < 0 then 1 else 0) := cost_mut_self hM hx
  have cy : M y v ≠ 0 → cost (mutate v M) (fstep M v G) y v =
      cost M G y v - (if M y v < 0 then 1 else 0) := cost_mut_self hM hy
  rcases lt_trichotomy (M x v) 0 with a | a | a <;> rcases lt_trichotomy (M y v) 0 with b | b | b
  · rw [cx a.ne, cy b.ne, if_pos a, if_pos b]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by have := h3 (by omega) (by omega); omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  · rw [cx a.ne, cy b.ne', if_pos a, if_neg (by omega)]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨fun c d => by omega, fun c d => by have := h1 (by omega) (by omega); omega,
        fun c d => by have := h3 (by omega) (by omega); omega⟩
    · exact ⟨fun c d => by have := h2 (by omega) (by omega); omega, fun c d => by omega,
        fun c d => by have := h3 (by omega) (by omega); omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  · rw [cx a.ne', cy b.ne, if_neg (by omega), if_pos b]
    constructor <;> rintro ⟨h1, h2, h3⟩
    · exact ⟨fun c d => by have := h2 (by omega) (by omega); omega, fun c d => by omega,
        fun c d => by have := h3 (by omega) (by omega); omega⟩
    · exact ⟨fun c d => by omega, fun c d => by have := h1 (by omega) (by omega); omega,
        fun c d => by have := h3 (by omega) (by omega); omega⟩
  · constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  · rw [cx a.ne', cy b.ne', if_neg (by omega), if_neg (by omega)]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by have := h3 (by omega) (by omega); omega⟩

/-- A step at `c` leaves the entries and degrees at `v` alone when `c, v` are not joined. -/
lemma cost_mut_far {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {c u v : Fin n}
    (hcv : M c v = 0) (hu : u ≠ c) (hv : v ≠ c) (huv : M u v ≠ 0) :
    mutate c M u v = M u v ∧ cost (mutate c M) (fstep M c G) u v = cost M G u v := by
  have e : mutate c M u v = M u v := by
    simp only [mutate, hu, hv, or_self, if_false, hcv, pos, neg_zero, max_self, mul_zero, sub_zero,
      add_zero]
  refine ⟨e, ?_⟩
  have s := hM u v
  unfold cost fstep
  rw [e, if_neg hu, if_neg hv, if_neg hv, if_neg hu]
  by_cases a : 0 < M u v
  · rw [if_pos a, if_pos a, if_pos a]
  · rw [if_neg a, if_neg a, if_pos (by omega : 0 < M v u)]

/-- **The test at a centre `v` is unchanged by a step at a centre `c` not joined to `v`.** -/
lemma ctest_mut_far {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {c x y v : Fin n}
    (hcv : M c v = 0) (hx : x ≠ c) (hy : y ≠ c) (hv : v ≠ c) {δ : ℤ} :
    CTest (mutate c M) (fstep M c G) x y v δ ↔ CTest M G x y v δ := by
  rw [ctest_iff (mutate_isSkew hM), ctest_iff hM]
  by_cases a : M x v = 0
  · have : mutate c M x v = 0 := by
      simp only [mutate, hx, hv, or_self, if_false, hcv, pos, neg_zero, max_self, mul_zero, sub_zero,
        add_zero, a]
    rw [this, a]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  by_cases b : M y v = 0
  · have : mutate c M y v = 0 := by
      simp only [mutate, hy, hv, or_self, if_false, hcv, pos, neg_zero, max_self, mul_zero, sub_zero,
        add_zero, b]
    rw [this, b]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c d => by omega, fun c d => by omega, fun c d => by omega⟩
  obtain ⟨ex, cx⟩ := cost_mut_far hM (G := G) hcv hx hv a
  obtain ⟨ey, cy⟩ := cost_mut_far hM (G := G) hcv hy hv b
  rw [ex, ey, cx, cy]

/-! ### The edge test -/

lemma etest_symm {M : Mat n} {G : Fin n → Fin n → ℤ} {x y : Fin n} {δ : ℤ} :
    ETest M G x y δ ↔ ETest M G y x (-δ) := by
  unfold ETest
  constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun a => by have := h2 a; omega, fun a => by have := h1 a; omega⟩

/-- **The edge test is implied by a directed two-path test** (triangle windings). -/
lemma etest_of_dir {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y v : Fin n} (hxv : 0 < M x v) (hvy : 0 < M v y) {δ : ℤ}
    (h : 0 ≤ G x v + G v y - δ ∧ G x v + G v y - δ ≤ 1) : ETest M G x y δ := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have := hG.tri_trans hM hxv hvy a; omega
  · have := hG.tri_fwd hM hxv hvy a; omega

/-- **A directed two-path test is implied by the edge test** when the edge is present. -/
lemma dir_of_etest {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y v : Fin n} (hxv : 0 < M x v) (hvy : 0 < M v y) (he : M x y ≠ 0) {δ : ℤ}
    (h : ETest M G x y δ) : 0 ≤ G x v + G v y - δ ∧ G x v + G v y - δ ≤ 1 := by
  rcases lt_or_gt_of_ne he with a | a
  · have a' : 0 < M y x := by have := hM x y; omega
    have := hG.tri_fwd hM hxv hvy a'; have := h.2 a'; omega
  · have := hG.tri_trans hM hxv hvy a; have := h.1 a; omega

/-- **With an edge present, the edge test implies the test at a source or sink.** -/
lemma ctest_of_etest {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y v : Fin n} (hxv : M x v ≠ 0) (hyv : M y v ≠ 0) (hs : 0 < M x v ↔ 0 < M y v)
    (he : M x y ≠ 0) {δ : ℤ} (h : ETest M G x y δ) :
    cost M G x v - cost M G y v - 1 ≤ δ ∧ δ ≤ cost M G x v - cost M G y v + 1 := by
  have sx := hM x v; have sy := hM y v; have sxy := hM x y
  unfold cost
  rcases lt_or_gt_of_ne hxv with a | a
  · have b : M y v < 0 := by
      rcases lt_or_gt_of_ne hyv with b | b; exact b; exact absurd (hs.2 b) (by omega)
    rw [if_neg (by omega), if_neg (by omega)]
    rcases lt_or_gt_of_ne he with e | e
    · have := hG.tri_trans hM (show 0 < M v y by omega) (show 0 < M y x by omega)
        (show 0 < M v x by omega)
      have := h.2 (by omega); omega
    · have := hG.tri_trans hM (show 0 < M v x by omega) e (show 0 < M v y by omega)
      have := h.1 e; omega
  · have b : 0 < M y v := hs.1 a
    rw [if_pos a, if_pos b]
    rcases lt_or_gt_of_ne he with e | e
    · have := hG.tri_trans hM (show 0 < M y x by omega) a b
      have := h.2 (by omega); omega
    · have := hG.tri_trans hM e b a
      have := h.1 e; omega

/-- **A step at a centre carrying no directed two-path between `x` and `y` keeps their edge.** -/
lemma etest_mut_nodir {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} {c x y : Fin n}
    (hx : x ≠ c) (hy : y ≠ c) (h1 : ¬ (0 < M x c ∧ 0 < M c y)) (h2 : ¬ (0 < M y c ∧ 0 < M c x))
    {δ : ℤ} : mutate c M x y = M x y ∧
      (ETest (mutate c M) (fstep M c G) x y δ ↔ ETest M G x y δ) := by
  have sx := hM x c; have sy := hM y c
  have e : mutate c M x y = M x y := by
    simp only [mutate, hx, hy, or_self, if_false]
    have p1 : pos (M x c) * pos (M c y) = 0 := by
      unfold pos
      by_cases a : 0 < M x c
      · rw [max_eq_right (show M c y ≤ 0 by by_contra hh; exact h1 ⟨a, by omega⟩)]; ring
      · rw [max_eq_right (show M x c ≤ 0 by omega)]; ring
    have p2 : pos (-M x c) * pos (-M c y) = 0 := by
      unfold pos
      by_cases a : M x c < 0
      · rw [max_eq_right (show -M c y ≤ 0 by by_contra hh; exact h2 ⟨by omega, by omega⟩)]; ring
      · rw [max_eq_right (show -M x c ≤ 0 by omega)]; ring
    rw [p1, p2]; ring
  have e' : mutate c M y x = M y x := by
    rw [mutate_isSkew hM x y, e, hM x y]
  refine ⟨e, ?_⟩
  unfold ETest fstep
  rw [e, e', if_neg hx, if_neg hy, if_neg hy, if_neg hx]
  constructor
  · rintro ⟨a1, a2⟩
    exact ⟨fun a => by have := a1 a; rwa [if_pos a] at this,
      fun a => by have := a2 a; rwa [if_pos a] at this⟩
  · rintro ⟨a1, a2⟩
    exact ⟨fun a => by rw [if_pos a]; exact a1 a, fun a => by rw [if_pos a]; exact a2 a⟩

/-! ### The chordless square -/

lemma square_chordless {M : Mat n} {x a y b : Fin n} (h1 : x ≠ a) (h2 : x ≠ y) (h3 : x ≠ b)
    (h4 : a ≠ y) (h5 : a ≠ b) (h6 : y ≠ b) (hxa : M x a ≠ 0) (hay : M a y ≠ 0) (hyb : M y b ≠ 0)
    (hbx : M b x ≠ 0) (hxy : M x y = 0) (hyx : M y x = 0) (hab : M a b = 0) (hba : M b a = 0) :
    IsChordlessCycle M ![x, a, y, b] := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · intro i
    fin_cases i
    · exact hxa
    · exact hay
    · exact hyb
    · exact hbx
  · intro i j hij hj hi
    have key : ∀ i j : Fin 4, i ≠ j → j ≠ finRotate 4 i → i ≠ finRotate 4 j →
        (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by decide
    rcases key i j hij hj hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact hyx
    · exact hab
    · exact hba

/-- **Square winding** [P10-PROOF, "Width lemma", nonadjacent centres: "Otherwise use the chordless
square"]: around a chordless square `x - a - y - b` where `a` and `b` are each a source or a sink
for `x, y`, the cost differences through `a` and through `b` agree. -/
lemma square_cost {M : Mat n} (hM : IsSkew M) {G : Fin n → Fin n → ℤ} (hG : IsRef M G)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b) (hMab : M a b = 0) (hMxy : M x y = 0)
    (hxa : M x a ≠ 0) (hya : M y a ≠ 0) (hxb : M x b ≠ 0) (hyb : M y b ≠ 0)
    (ha : 0 < M x a ↔ 0 < M y a) (hb : 0 < M x b ↔ 0 < M y b) :
    cost M G x a - cost M G y a = cost M G x b - cost M G y b := by
  obtain ⟨o, p, hT, hd⟩ := hG
  have hΛ := fn_cor_14_10 hM hT
  have nxa := ne_of_joined hM hxa; have nya := ne_of_joined hM hya
  have nxb := ne_of_joined hM hxb; have nyb := ne_of_joined hM hyb
  have sxa := hM x a; have sya := hM y a; have sxb := hM x b; have syb := hM y b
  have hay : M a y ≠ 0 := by omega
  have hbx : M b x ≠ 0 := by omega
  have hcyc : IsChordlessCycle M ![x, a, y, b] :=
    square_chordless nxa hxy nxb (fun e => nya e.symm) hab (fun e => nyb e) hxa hay (by omega) hbx
      hMxy (by have := hM x y; omega) hMab (by have := hM a b; omega)
  have hw := hΛ 4 _ hcyc
  have nf : ¬ IsFwd M ![x, a, y, b] := fun h => by
    have h0 : 0 < M x a := by simpa using h 0
    have h1 : 0 < M a y := by simpa using h 1
    have := ha.1 h0; omega
  have nb : ¬ IsBwd M ![x, a, y, b] := fun h => by
    have h0 : M x a < 0 := by simpa using h 0
    have h1 : M a y < 0 := by simpa using h 1
    have := ha.2 (by omega); omega
  have hw4 : wind M o ![x, a, y, b] = eta M o x a + eta M o a y + eta M o y b + eta M o b x := by
    rw [wind_eq_sum_eta, Fin.sum_univ_four]; rfl
  rw [if_neg nf, if_neg nb, hw4] at hw
  -- express the etas through `G`
  have et : ∀ u v, M u v ≠ 0 → eta M o u v =
      (if 0 < M u v then G u v + p v - p u else -(G v u + p u - p v)) := by
    intro u v huv
    split_ifs with h
    · rw [eta_eq_cutDeg h, hd u v h]
    · have h' : 0 < M v u := by have := hM u v; omega
      rw [eta_anti hM o v u, eta_eq_cutDeg h', hd v u h']
  rw [et x a hxa, et a y hay, et y b (by omega), et b x hbx] at hw
  unfold cost
  rcases lt_or_gt_of_ne hxa with c1 | c1 <;> rcases lt_or_gt_of_ne hxb with c2 | c2
  · have d1 : M y a < 0 := by rcases lt_or_gt_of_ne hya with d | d; exact d; exact absurd (ha.2 d) (by omega)
    have d2 : M y b < 0 := by rcases lt_or_gt_of_ne hyb with d | d; exact d; exact absurd (hb.2 d) (by omega)
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)] at hw
    linarith
  · have d1 : M y a < 0 := by rcases lt_or_gt_of_ne hya with d | d; exact d; exact absurd (ha.2 d) (by omega)
    have d2 : 0 < M y b := hb.1 c2
    rw [if_neg (by omega), if_neg (by omega), if_pos c2, if_pos d2]
    rw [if_neg (by omega), if_pos (by omega), if_pos d2, if_neg (by omega)] at hw
    linarith
  · have d1 : 0 < M y a := ha.1 c1
    have d2 : M y b < 0 := by rcases lt_or_gt_of_ne hyb with d | d; exact d; exact absurd (hb.2 d) (by omega)
    rw [if_pos c1, if_pos d1, if_neg (by omega), if_neg (by omega)]
    rw [if_pos c1, if_neg (by omega), if_neg (by omega), if_pos (by omega)] at hw
    linarith
  · have d1 : 0 < M y a := ha.1 c1
    have d2 : 0 < M y b := hb.1 c2
    rw [if_pos c1, if_pos d1, if_pos c2, if_pos d2]
    rw [if_pos c1, if_neg (by omega), if_pos d2, if_neg (by omega)] at hw
    linarith

end QuiverMutation.TLP
