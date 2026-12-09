import QuiverMutation.UGStrategy
import QuiverMutation.McMullen.Lehmer

/-!
# The pattern lemma with Lehmer-sharp witnesses

A copy of `UGPattern.lean` (the classification-free pattern lemma) with a different witness notion. The
library witness (integer, entries `≤ 231`, column sums `≤ -1`) only gives `D y ≥ (2 + 1/231) y` for the adjacency
matrix `D = 2I - A`; here a witness on `S` is a real `y ≥ 0`, `y ≠ 0` with `Σ_{i∈S} y_i A_ij ≤ -c y_j` on `S`
(`LWit`), i.e. `D y ≥ (2 + c) y`. For `c = α_L - 2` (`α_L ≈ 2.0065936` the Perron root of `E₁₀ = T(1,2,6)`)
every non-PSD set carries such a witness (`pattern_lemma_lehmer`).

Only the witness-dependent part is new: `MinK` (now with a constant `c ≤ 1/100`, the new `nopat`, and a field
`noT126` so that the `E₁₀` pattern can be discharged by an exact witness here and by minimality in the equality
case), `PatOK`/`wit_of_pat`/`pat_false`, and the 16 rational certificates (`100·Σ_a w_a B_ab ≤ -w_b`). The
structural part (`Q_eq_sum_K` … `minK_false`) is copied verbatim from `UGPattern.lean` (with `MinK A K` →
`MinK A K c`); see `docs/lean-ug/PATTERN-PLAN.md` for its plan.
-/

namespace QuiverMutation

namespace LPattern

set_option linter.unusedSectionVars false

open UGStrategy UGCharge UGFinite McMullen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Basic notions -/

/-- Neighbours of `i` inside `K`. -/
def N (A : Matrix ι ι ℤ) (K : Finset ι) (i : ι) : Finset ι := K.filter fun j => j ≠ i ∧ A i j ≠ 0

/-- A Lehmer-type witness on `S` with constant `c`: `y ≥ 0`, `y ≠ 0` on `S`, column sums `≤ -c y`. -/
structure LWit (A : Matrix ι ι ℤ) (S : Finset ι) (y : ι → ℝ) (c : ℝ) : Prop where
  nonneg : ∀ i ∈ S, 0 ≤ y i
  ne : ∃ i ∈ S, 0 < y i
  col : ∀ j ∈ S, ∑ i ∈ S, y i * (A i j : ℝ) ≤ -c * y j

/-- A minimal non-PSD set containing no witness (`T(1,2,6)` handled by the field `noT126`). -/
structure MinK (A : Matrix ι ι ℤ) (K : Finset ι) (c : ℝ) : Prop where
  gcm : GCM A
  npsd : ¬ PSDon A K
  sub : ∀ S, S ⊆ K → S ≠ K → PSDon A S
  hc : c ≤ 1 / 100
  nopat : ∀ S ⊆ K, ∀ y, ¬ LWit A S y c
  noT126 : ∀ {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ι}, [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup →
    v0 ∈ K → v1 ∈ N A K v0 → v2 ∈ N A K v0 → v4 ∈ N A K v0 → v3 ∈ N A K v2 → v5 ∈ N A K v4 →
    v6 ∈ N A K v5 → v7 ∈ N A K v6 → v8 ∈ N A K v7 → v9 ∈ N A K v8 → False

variable {A : Matrix ι ι ℤ} {K : Finset ι} {c : ℝ}

lemma mem_N {i j : ι} : j ∈ N A K i ↔ j ∈ K ∧ j ≠ i ∧ A i j ≠ 0 := by
  simp [N]

lemma N_K {i j : ι} (h : j ∈ N A K i) : j ∈ K := (mem_N.1 h).1

lemma N_ne {i j : ι} (h : j ∈ N A K i) : j ≠ i := (mem_N.1 h).2.1

lemma N_le (hA : GCM A) {i j : ι} (h : j ∈ N A K i) : A i j ≤ -1 := by
  have h1 := (mem_N.1 h).2.2
  have h2 := hA.off i j (mem_N.1 h).2.1.symm
  omega

lemma N_symm (hA : GCM A) {i j : ι} (hi : i ∈ K) (h : j ∈ N A K i) : i ∈ N A K j := by
  rw [mem_N] at h ⊢
  exact ⟨hi, h.2.1.symm, by rw [hA.symm]; exact h.2.2⟩

lemma not_N {i j : ι} (hj : j ∈ K) (hji : j ≠ i) (h : j ∉ N A K i) : A i j = 0 := by
  by_contra hc
  exact h (mem_N.2 ⟨hj, hji, hc⟩)

/-! ### Patterns -/

/-- A real pattern: diagonal `2`, a real witness `y ≥ 0`, `y ≠ 0` with column sums `≤ -c y`, and an edge list
`E` containing every nonzero off-diagonal entry. -/
structure PatOKR {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (y : Fin k → ℝ) (E : List (Fin k × Fin k × ℤ))
    (c : ℝ) : Prop where
  diag : ∀ a, B a a = 2
  nonneg : ∀ a, 0 ≤ y a
  ne : ∃ a, 0 < y a
  col : ∀ b, ∑ a, y a * (B a b : ℝ) ≤ -c * y b
  edge : ∀ a b, a ≠ b → B a b = 0 ∨ (a, b, B a b) ∈ E ∨ (b, a, B a b) ∈ E

/-- **Transfer.** A pattern image (edges at least as heavy) carries a witness. -/
theorem wit_of_pat (hA : GCM A) {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ} {w : Fin k → ℝ}
    {E : List (Fin k × Fin k × ℤ)} (hok : PatOKR B w E c) (f : Fin k → ι) (hnd : (List.ofFn f).Nodup)
    (hm : ∀ a, f a ∈ K) (he : ∀ p ∈ E, A (f p.1) (f p.2.1) ≤ p.2.2) :
    ∃ S ⊆ K, ∃ y, LWit A S y c := by
  have hf : Function.Injective f := List.nodup_ofFn.mp hnd
  set S : Finset ι := Finset.univ.image f
  set v : ι → ℝ := Function.extend f w 0
  have hv : ∀ a, v (f a) = w a := fun a => hf.extend_apply w 0 a
  have hSK : S ⊆ K := by
    intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    exact hm a
  refine ⟨S, hSK, v, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hi
    rw [hv]; exact hok.nonneg a
  · obtain ⟨a, ha⟩ := hok.ne
    exact ⟨f a, Finset.mem_image_of_mem _ (Finset.mem_univ _), by rw [hv]; exact ha⟩
  · intro j hj
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hj
    rw [Finset.sum_image (fun x _ y _ hxy => hf hxy), hv]
    refine le_trans (Finset.sum_le_sum fun a _ => ?_) (hok.col b)
    rw [hv]
    refine mul_le_mul_of_nonneg_left ?_ (hok.nonneg a)
    have hle : A (f a) (f b) ≤ B a b := by
      by_cases hab : a = b
      · subst hab; rw [hA.diag, hok.diag]
      · have hne : f a ≠ f b := fun e => hab (hf e)
        rcases hok.edge a b hab with h0 | h1 | h2
        · rw [h0]; exact hA.off _ _ hne
        · exact he _ h1
        · rw [hA.symm]; exact he _ h2
    exact_mod_cast hle

/-- A rational pattern: integer witness `w ≥ 1` with `100 · Σ_a w_a B_ab ≤ -w_b`. -/
structure PatOK {k : ℕ} (B : Matrix (Fin k) (Fin k) ℤ) (w : Fin k → ℤ) (E : List (Fin k × Fin k × ℤ)) :
    Prop where
  pos : 0 < k
  diag : ∀ a, B a a = 2
  wpos : ∀ a, 1 ≤ w a
  col : ∀ b, 100 * ∑ a, w a * B a b ≤ -(w b)
  edge : ∀ a b, a ≠ b → B a b = 0 ∨ (a, b, B a b) ∈ E ∨ (b, a, B a b) ∈ E

lemma PatOK.real {k : ℕ} {B : Matrix (Fin k) (Fin k) ℤ} {w : Fin k → ℤ} {E : List (Fin k × Fin k × ℤ)}
    (hok : PatOK B w E) (hc : c ≤ 1 / 100) : PatOKR B (fun a => (w a : ℝ)) E c := by
  refine ⟨hok.diag, fun a => by have := hok.wpos a; exact_mod_cast (by omega : (0 : ℤ) ≤ w a),
    ⟨⟨0, hok.pos⟩, by have := hok.wpos ⟨0, hok.pos⟩; exact_mod_cast (by omega : (0 : ℤ) < w ⟨0, hok.pos⟩)⟩,
    fun b => ?_, hok.edge⟩
  have h1 : (100 : ℝ) * ∑ a, (w a : ℝ) * (B a b : ℝ) ≤ -(w b : ℝ) := by exact_mod_cast hok.col b
  have h2 : (0 : ℝ) ≤ w b := by have := hok.wpos b; exact_mod_cast (by omega : (0 : ℤ) ≤ w b)
  nlinarith

/-- **Transfer** for rational patterns: a pattern image in `K` contradicts minimality. -/
theorem pat_false (h : MinK A K c) {k : ℕ} (_hk : k ≤ 10) {B : Matrix (Fin k) (Fin k) ℤ} {w : Fin k → ℤ}
    {E : List (Fin k × Fin k × ℤ)} (hok : PatOK B w E) (f : Fin k → ι) (hnd : (List.ofFn f).Nodup)
    (hm : ∀ a, f a ∈ K) (he : ∀ p ∈ E, A (f p.1) (f p.2.1) ≤ p.2.2) : False := by
  obtain ⟨S, hS, y, hy⟩ := wit_of_pat h.gcm (hok.real h.hc) f hnd hm he
  exact h.nopat S hS y hy

/-- Pattern `pair3`. -/
def B_P3 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -3; -3, 2]
def w_P3 : Fin 2 → ℤ := ![1, 1]
def E_P3 : List (Fin 2 × Fin 2 × ℤ) := [(0, 1, -3)]
theorem ok_P3 : PatOK B_P3 w_P3 E_P3 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_P3 (h : MinK A K c) {v0 v1 : ι} (hnd : [v0, v1].Nodup) (h0 : v0 ∈ K) (h1 : v1 ∈ K)
    (e01 : A v0 v1 ≤ -3) : False :=
  pat_false h (by norm_num) ok_P3 ![v0, v1] hnd
    (by intro a; fin_cases a; exacts [h0, h1])
    (by simp only [E_P3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact e01)

/-- Pattern `A1t+pend`. -/
def B_A1t : Matrix (Fin 3) (Fin 3) ℤ := !![2, -2, -1; -2, 2, 0; -1, 0, 2]
def w_A1t : Fin 3 → ℤ := ![7, 6, 3]
def E_A1t : List (Fin 3 × Fin 3 × ℤ) := [(0, 1, -2), (0, 2, -1)]
theorem ok_A1t : PatOK B_A1t w_A1t E_A1t := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_A1t (h : MinK A K c) {v0 v1 v2 : ι} (hnd : [v0, v1, v2].Nodup) (h0 : v0 ∈ K) (h1 : v1 ∈ K) (h2 : v2 ∈ K)
    (e01 : A v0 v1 ≤ -2) (e02 : A v0 v2 ≤ -1) : False :=
  pat_false h (by norm_num) ok_A1t ![v0, v1, v2] hnd
    (by intro a; fin_cases a; exacts [h0, h1, h2])
    (by simp only [E_A1t, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨e01, e02⟩)

/-- Pattern `C3+pend`. -/
def B_C3 : Matrix (Fin 4) (Fin 4) ℤ := !![2, -1, -1, -1; -1, 2, -1, 0; -1, -1, 2, 0; -1, 0, 0, 2]
def w_C3 : Fin 4 → ℤ := ![7, 6, 6, 3]
def E_C3 : List (Fin 4 × Fin 4 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 3, -1), (1, 2, -1)]
theorem ok_C3 : PatOK B_C3 w_C3 E_C3 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C3 (h : MinK A K c) {v0 v1 v2 v3 : ι} (hnd : [v0, v1, v2, v3].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) : False :=
  pat_false h (by norm_num) ok_C3 ![v0, v1, v2, v3] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e0_3])
    (by simp only [E_C3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_2, N_le h.gcm e0_3, N_le h.gcm e1_2⟩)

/-- Pattern `C4+pend`. -/
def B_C4 : Matrix (Fin 5) (Fin 5) ℤ := !![2, -1, 0, -1, -1; -1, 2, -1, 0, 0; 0, -1, 2, -1, 0; -1, 0, -1, 2, 0; -1, 0, 0, 0, 2]
def w_C4 : Fin 5 → ℤ := ![11, 9, 8, 9, 5]
def E_C4 : List (Fin 5 × Fin 5 × ℤ) := [(0, 1, -1), (0, 3, -1), (0, 4, -1), (1, 2, -1), (2, 3, -1)]
theorem ok_C4 : PatOK B_C4 w_C4 E_C4 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C4 (h : MinK A K c) {v0 v1 v2 v3 v4 : ι} (hnd : [v0, v1, v2, v3, v4].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) : False :=
  pat_false h (by norm_num) ok_C4 ![v0, v1, v2, v3, v4] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e0_3, N_K e0_4])
    (by simp only [E_C4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_3, N_le h.gcm e0_4, N_le h.gcm e1_2, N_le h.gcm e2_3⟩)

/-- Pattern `C5+pend`. -/
def B_C5 : Matrix (Fin 6) (Fin 6) ℤ := !![2, -1, 0, 0, -1, -1; -1, 2, -1, 0, 0, 0; 0, -1, 2, -1, 0, 0; 0, 0, -1, 2, -1, 0; -1, 0, 0, -1, 2, 0; -1, 0, 0, 0, 0, 2]
def w_C5 : Fin 6 → ℤ := ![11, 9, 8, 8, 9, 5]
def E_C5 : List (Fin 6 × Fin 6 × ℤ) := [(0, 1, -1), (0, 4, -1), (0, 5, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1)]
theorem ok_C5 : PatOK B_C5 w_C5 E_C5 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C5 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 : ι} (hnd : [v0, v1, v2, v3, v4, v5].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) : False :=
  pat_false h (by norm_num) ok_C5 ![v0, v1, v2, v3, v4, v5] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e0_4, N_K e0_5])
    (by simp only [E_C5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_4, N_le h.gcm e0_5, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_4⟩)

/-- Pattern `C6+pend`. -/
def B_C6 : Matrix (Fin 7) (Fin 7) ℤ := !![2, -1, 0, 0, 0, -1, -1; -1, 2, -1, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, -1, 2, -1, 0; -1, 0, 0, 0, -1, 2, 0; -1, 0, 0, 0, 0, 0, 2]
def w_C6 : Fin 7 → ℤ := ![17, 14, 12, 11, 12, 14, 8]
def E_C6 : List (Fin 7 × Fin 7 × ℤ) := [(0, 1, -1), (0, 5, -1), (0, 6, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 5, -1)]
theorem ok_C6 : PatOK B_C6 w_C6 E_C6 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C6 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e0_6 : v6 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) (e4_5 : v5 ∈ N A K v4) : False :=
  pat_false h (by norm_num) ok_C6 ![v0, v1, v2, v3, v4, v5, v6] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e3_4, N_K e0_5, N_K e0_6])
    (by simp only [E_C6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_5, N_le h.gcm e0_6, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_4, N_le h.gcm e4_5⟩)

/-- Pattern `C7+pend`. -/
def B_C7 : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, 0, 0, 0, 0, -1, -1; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; -1, 0, 0, 0, 0, -1, 2, 0; -1, 0, 0, 0, 0, 0, 0, 2]
def w_C7 : Fin 8 → ℤ := ![15, 12, 10, 9, 9, 10, 12, 7]
def E_C7 : List (Fin 8 × Fin 8 × ℤ) := [(0, 1, -1), (0, 6, -1), (0, 7, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 5, -1), (5, 6, -1)]
theorem ok_C7 : PatOK B_C7 w_C7 E_C7 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C7 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_6 : v6 ∈ N A K v0) (e0_7 : v7 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) (e4_5 : v5 ∈ N A K v4) (e5_6 : v6 ∈ N A K v5) : False :=
  pat_false h (by norm_num) ok_C7 ![v0, v1, v2, v3, v4, v5, v6, v7] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e3_4, N_K e4_5, N_K e0_6, N_K e0_7])
    (by simp only [E_C7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_6, N_le h.gcm e0_7, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_4, N_le h.gcm e4_5, N_le h.gcm e5_6⟩)

/-- Pattern `C8+pend`. -/
def B_C8 : Matrix (Fin 9) (Fin 9) ℤ := !![2, -1, 0, 0, 0, 0, 0, -1, -1; -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, -1, 2, -1, 0; -1, 0, 0, 0, 0, 0, -1, 2, 0; -1, 0, 0, 0, 0, 0, 0, 0, 2]
def w_C8 : Fin 9 → ℤ := ![25, 20, 17, 15, 14, 15, 17, 20, 12]
def E_C8 : List (Fin 9 × Fin 9 × ℤ) := [(0, 1, -1), (0, 7, -1), (0, 8, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 5, -1), (5, 6, -1), (6, 7, -1)]
theorem ok_C8 : PatOK B_C8 w_C8 E_C8 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_C8 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_7 : v7 ∈ N A K v0) (e0_8 : v8 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) (e4_5 : v5 ∈ N A K v4) (e5_6 : v6 ∈ N A K v5) (e6_7 : v7 ∈ N A K v6) : False :=
  pat_false h (by norm_num) ok_C8 ![v0, v1, v2, v3, v4, v5, v6, v7, v8] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e3_4, N_K e4_5, N_K e5_6, N_K e0_7, N_K e0_8])
    (by simp only [E_C8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_7, N_le h.gcm e0_8, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_4, N_le h.gcm e4_5, N_le h.gcm e5_6, N_le h.gcm e6_7⟩)

/-- Pattern `K15`. -/
def B_K15 : Matrix (Fin 6) (Fin 6) ℤ := !![2, -1, -1, -1, -1, -1; -1, 2, 0, 0, 0, 0; -1, 0, 2, 0, 0, 0; -1, 0, 0, 2, 0, 0; -1, 0, 0, 0, 2, 0; -1, 0, 0, 0, 0, 2]
def w_K15 : Fin 6 → ℤ := ![7, 3, 3, 3, 3, 3]
def E_K15 : List (Fin 6 × Fin 6 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 3, -1), (0, 4, -1), (0, 5, -1)]
theorem ok_K15 : PatOK B_K15 w_K15 E_K15 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_K15 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 : ι} (hnd : [v0, v1, v2, v3, v4, v5].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) : False :=
  pat_false h (by norm_num) ok_K15 ![v0, v1, v2, v3, v4, v5] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e0_3, N_K e0_4, N_K e0_5])
    (by simp only [E_K15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_2, N_le h.gcm e0_3, N_le h.gcm e0_4, N_le h.gcm e0_5⟩)

/-- Pattern `K14+leafpend`. -/
def B_K14 : Matrix (Fin 6) (Fin 6) ℤ := !![2, -1, -1, -1, -1, 0; -1, 2, 0, 0, 0, -1; -1, 0, 2, 0, 0, 0; -1, 0, 0, 2, 0, 0; -1, 0, 0, 0, 2, 0; 0, -1, 0, 0, 0, 2]
def w_K14 : Fin 6 → ℤ := ![30, 19, 14, 14, 14, 9]
def E_K14 : List (Fin 6 × Fin 6 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 3, -1), (0, 4, -1), (1, 5, -1)]
theorem ok_K14 : PatOK B_K14 w_K14 E_K14 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_K14 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 : ι} (hnd : [v0, v1, v2, v3, v4, v5].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e1_5 : v5 ∈ N A K v1) : False :=
  pat_false h (by norm_num) ok_K14 ![v0, v1, v2, v3, v4, v5] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e0_3, N_K e0_4, N_K e1_5])
    (by simp only [E_K14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_2, N_le h.gcm e0_3, N_le h.gcm e0_4, N_le h.gcm e1_5⟩)

/-- Pattern `T(1, 2, 6)`. -/
def B_T126 : Matrix (Fin 10) (Fin 10) ℤ := !![2, -1, -1, 0, -1, 0, 0, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 2, 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 2, -1, 0, 0, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0, 0, 0; 0, 0, 0, 0, 0, -1, 2, -1, 0, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, 0, 0, -1, 2]
def E_T126 : List (Fin 10 × Fin 10 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 4, -1), (2, 3, -1), (4, 5, -1), (5, 6, -1), (6, 7, -1), (7, 8, -1), (8, 9, -1)]

theorem no_T126 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e2_3 : v3 ∈ N A K v2) (e4_5 : v5 ∈ N A K v4) (e5_6 : v6 ∈ N A K v5) (e6_7 : v7 ∈ N A K v6) (e7_8 : v8 ∈ N A K v7) (e8_9 : v9 ∈ N A K v8) : False :=
  h.noT126 hnd h0 e0_1 e0_2 e0_4 e2_3 e4_5 e5_6 e6_7 e7_8 e8_9

/-- Pattern `T(1, 3, 4)`. -/
def B_T134 : Matrix (Fin 9) (Fin 9) ℤ := !![2, -1, -1, 0, 0, -1, 0, 0, 0; -1, 2, 0, 0, 0, 0, 0, 0, 0; -1, 0, 2, -1, 0, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, 0, -1, 2, 0, 0, 0, 0; -1, 0, 0, 0, 0, 2, -1, 0, 0; 0, 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, 0, -1, 2]
def w_T134 : Fin 9 → ℤ := ![234, 116, 172, 113, 56, 183, 135, 89, 44]
def E_T134 : List (Fin 9 × Fin 9 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 5, -1), (2, 3, -1), (3, 4, -1), (5, 6, -1), (6, 7, -1), (7, 8, -1)]
theorem ok_T134 : PatOK B_T134 w_T134 E_T134 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_T134 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) (e5_6 : v6 ∈ N A K v5) (e6_7 : v7 ∈ N A K v6) (e7_8 : v8 ∈ N A K v7) : False :=
  pat_false h (by norm_num) ok_T134 ![v0, v1, v2, v3, v4, v5, v6, v7, v8] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e2_3, N_K e3_4, N_K e0_5, N_K e5_6, N_K e6_7, N_K e7_8])
    (by simp only [E_T134, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_2, N_le h.gcm e0_5, N_le h.gcm e2_3, N_le h.gcm e3_4, N_le h.gcm e5_6, N_le h.gcm e6_7, N_le h.gcm e7_8⟩)

/-- Pattern `T(2, 2, 3)`. -/
def B_T223 : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, 0, -1, 0, -1, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, 0, 0, 0, 0, 0; -1, 0, 0, 2, -1, 0, 0, 0; 0, 0, 0, -1, 2, 0, 0, 0; -1, 0, 0, 0, 0, 2, -1, 0; 0, 0, 0, 0, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]
def w_T223 : Fin 8 → ℤ := ![94, 61, 30, 61, 30, 69, 45, 22]
def E_T223 : List (Fin 8 × Fin 8 × ℤ) := [(0, 1, -1), (0, 3, -1), (0, 5, -1), (1, 2, -1), (3, 4, -1), (5, 6, -1), (6, 7, -1)]
theorem ok_T223 : PatOK B_T223 w_T223 E_T223 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_T223 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e3_4 : v4 ∈ N A K v3) (e5_6 : v6 ∈ N A K v5) (e6_7 : v7 ∈ N A K v6) : False :=
  pat_false h (by norm_num) ok_T223 ![v0, v1, v2, v3, v4, v5, v6, v7] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e0_3, N_K e3_4, N_K e0_5, N_K e5_6, N_K e6_7])
    (by simp only [E_T223, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_3, N_le h.gcm e0_5, N_le h.gcm e1_2, N_le h.gcm e3_4, N_le h.gcm e5_6, N_le h.gcm e6_7⟩)

/-- Pattern `Dt1+leaf`. -/
def B_Dt1 : Matrix (Fin 7) (Fin 7) ℤ := !![2, -1, -1, -1, 0, 0, 0; -1, 2, 0, 0, -1, -1, 0; -1, 0, 2, 0, 0, 0, -1; -1, 0, 0, 2, 0, 0, 0; 0, -1, 0, 0, 2, 0, 0; 0, -1, 0, 0, 0, 2, 0; 0, 0, -1, 0, 0, 0, 2]
def w_Dt1 : Fin 7 → ℤ := ![39, 36, 25, 19, 17, 17, 12]
def E_Dt1 : List (Fin 7 × Fin 7 × ℤ) := [(0, 1, -1), (0, 2, -1), (0, 3, -1), (1, 4, -1), (1, 5, -1), (2, 6, -1)]
theorem ok_Dt1 : PatOK B_Dt1 w_Dt1 E_Dt1 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_Dt1 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_2 : v2 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e1_4 : v4 ∈ N A K v1) (e1_5 : v5 ∈ N A K v1) (e2_6 : v6 ∈ N A K v2) : False :=
  pat_false h (by norm_num) ok_Dt1 ![v0, v1, v2, v3, v4, v5, v6] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e0_2, N_K e0_3, N_K e1_4, N_K e1_5, N_K e2_6])
    (by simp only [E_Dt1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_2, N_le h.gcm e0_3, N_le h.gcm e1_4, N_le h.gcm e1_5, N_le h.gcm e2_6⟩)

/-- Pattern `Dt2+leaf`. -/
def B_Dt2 : Matrix (Fin 8) (Fin 8) ℤ := !![2, -1, 0, -1, -1, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, 0, 0, -1, -1, 0; -1, 0, 0, 2, 0, 0, 0, -1; -1, 0, 0, 0, 2, 0, 0, 0; 0, 0, -1, 0, 0, 2, 0, 0; 0, 0, -1, 0, 0, 0, 2, 0; 0, 0, 0, -1, 0, 0, 0, 2]
def w_Dt2 : Fin 8 → ℤ := ![48, 43, 41, 31, 23, 20, 20, 15]
def E_Dt2 : List (Fin 8 × Fin 8 × ℤ) := [(0, 1, -1), (0, 3, -1), (0, 4, -1), (1, 2, -1), (2, 5, -1), (2, 6, -1), (3, 7, -1)]
theorem ok_Dt2 : PatOK B_Dt2 w_Dt2 E_Dt2 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_Dt2 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_3 : v3 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_5 : v5 ∈ N A K v2) (e2_6 : v6 ∈ N A K v2) (e3_7 : v7 ∈ N A K v3) : False :=
  pat_false h (by norm_num) ok_Dt2 ![v0, v1, v2, v3, v4, v5, v6, v7] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e0_3, N_K e0_4, N_K e2_5, N_K e2_6, N_K e3_7])
    (by simp only [E_Dt2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_3, N_le h.gcm e0_4, N_le h.gcm e1_2, N_le h.gcm e2_5, N_le h.gcm e2_6, N_le h.gcm e3_7⟩)

/-- Pattern `Dt3+leaf`. -/
def B_Dt3 : Matrix (Fin 9) (Fin 9) ℤ := !![2, -1, 0, 0, -1, -1, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, -1, 2, 0, 0, -1, -1, 0; -1, 0, 0, 0, 2, 0, 0, 0, -1; -1, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, -1, 0, 0, 2, 0, 0; 0, 0, 0, -1, 0, 0, 0, 2, 0; 0, 0, 0, 0, -1, 0, 0, 0, 2]
def w_Dt3 : Fin 9 → ℤ := ![60, 54, 49, 47, 39, 29, 23, 23, 19]
def E_Dt3 : List (Fin 9 × Fin 9 × ℤ) := [(0, 1, -1), (0, 4, -1), (0, 5, -1), (1, 2, -1), (2, 3, -1), (3, 6, -1), (3, 7, -1), (4, 8, -1)]
theorem ok_Dt3 : PatOK B_Dt3 w_Dt3 E_Dt3 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_Dt3 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 v8 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_4 : v4 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_6 : v6 ∈ N A K v3) (e3_7 : v7 ∈ N A K v3) (e4_8 : v8 ∈ N A K v4) : False :=
  pat_false h (by norm_num) ok_Dt3 ![v0, v1, v2, v3, v4, v5, v6, v7, v8] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e0_4, N_K e0_5, N_K e3_6, N_K e3_7, N_K e4_8])
    (by simp only [E_Dt3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_4, N_le h.gcm e0_5, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_6, N_le h.gcm e3_7, N_le h.gcm e4_8⟩)

/-- Pattern `Dt4+leaf`. -/
def B_Dt4 : Matrix (Fin 10) (Fin 10) ℤ := !![2, -1, 0, 0, 0, -1, -1, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0, 0, 0; 0, 0, -1, 2, -1, 0, 0, 0, 0, 0; 0, 0, 0, -1, 2, 0, 0, -1, -1, 0; -1, 0, 0, 0, 0, 2, 0, 0, 0, -1; -1, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, -1, 0, 0, 2, 0, 0; 0, 0, 0, 0, -1, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, -1, 0, 0, 0, 2]
def w_Dt4 : Fin 10 → ℤ := ![63, 56, 50, 47, 45, 41, 31, 22, 22, 20]
def E_Dt4 : List (Fin 10 × Fin 10 × ℤ) := [(0, 1, -1), (0, 5, -1), (0, 6, -1), (1, 2, -1), (2, 3, -1), (3, 4, -1), (4, 7, -1), (4, 8, -1), (5, 9, -1)]
theorem ok_Dt4 : PatOK B_Dt4 w_Dt4 E_Dt4 := ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem no_Dt4 (h : MinK A K c) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ι} (hnd : [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup) (h0 : v0 ∈ K)
    (e0_1 : v1 ∈ N A K v0) (e0_5 : v5 ∈ N A K v0) (e0_6 : v6 ∈ N A K v0) (e1_2 : v2 ∈ N A K v1) (e2_3 : v3 ∈ N A K v2) (e3_4 : v4 ∈ N A K v3) (e4_7 : v7 ∈ N A K v4) (e4_8 : v8 ∈ N A K v4) (e5_9 : v9 ∈ N A K v5) : False :=
  pat_false h (by norm_num) ok_Dt4 ![v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] hnd
    (by intro a; fin_cases a; exacts [h0, N_K e0_1, N_K e1_2, N_K e2_3, N_K e3_4, N_K e0_5, N_K e0_6, N_K e4_7, N_K e4_8, N_K e5_9])
    (by simp only [E_Dt4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; exact ⟨N_le h.gcm e0_1, N_le h.gcm e0_5, N_le h.gcm e0_6, N_le h.gcm e1_2, N_le h.gcm e2_3, N_le h.gcm e3_4, N_le h.gcm e4_7, N_le h.gcm e4_8, N_le h.gcm e5_9⟩)


/-! ### PSD tools -/

lemma Q_eq_sum_K {x : ι → ℤ} (hx : ∀ i, i ∉ K → x i = 0) :
    Q A x x = ∑ i ∈ K, ∑ j ∈ K, x i * A i j * x j := by
  unfold Q
  rw [← Finset.sum_subset (Finset.subset_univ K) (fun i _ hi => by
    refine Finset.sum_eq_zero fun j _ => ?_; rw [hx i hi]; ring)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_subset (Finset.subset_univ K) (fun j _ hj => by rw [hx j hj]; ring)]

/-- **u-lemma.** A positive `u` on `K` with `(A u)_i ≥ 0` on `K` makes `A` PSD on `K`. -/
theorem psd_of_u (hA : GCM A) (u : ι → ℤ) (hu : ∀ i ∈ K, 0 < u i)
    (hAu : ∀ i ∈ K, 0 ≤ ∑ j ∈ K, A i j * u j) : PSDon A K := by
  intro x hx
  rw [Q_eq_sum_K hx]
  have key : ∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x i : ℝ) ^ 2 * u j / u i + (x j : ℝ) ^ 2 * u i / u j) / 2 ≤
      ((∑ i ∈ K, ∑ j ∈ K, x i * A i j * x j : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    have hui : (0 : ℝ) < u i := by exact_mod_cast hu i hi
    have huj : (0 : ℝ) < u j := by exact_mod_cast hu j hj
    by_cases hij : i = j
    · subst hij
      have : (u i : ℝ) / u i = 1 := div_self hui.ne'
      have e : (x i : ℝ) ^ 2 * u i / u i = (x i : ℝ) ^ 2 := by rw [mul_div_assoc, this, mul_one]
      rw [e]; nlinarith
    · have hA' : (A i j : ℝ) ≤ 0 := by exact_mod_cast hA.off i j hij
      have e : (x i : ℝ) ^ 2 * u j / u i + (x j : ℝ) ^ 2 * u i / u j - 2 * x i * x j =
          ((x i : ℝ) * u j - x j * u i) ^ 2 / (u i * u j) := by
        field_simp; ring
      have h2 : 0 ≤ ((x i : ℝ) * u j - x j * u i) ^ 2 / (u i * u j) := by positivity
      nlinarith
  have e1 : ∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x i : ℝ) ^ 2 * u j / u i + (x j : ℝ) ^ 2 * u i / u j) / 2 =
      (∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x i : ℝ) ^ 2 * u j / u i)) / 2 +
        (∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x j : ℝ) ^ 2 * u i / u j)) / 2 := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have e2 : ∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x j : ℝ) ^ 2 * u i / u j) =
      ∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x i : ℝ) ^ 2 * u j / u i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA.symm j i]
  have e3 : ∑ i ∈ K, ∑ j ∈ K, (A i j : ℝ) * ((x i : ℝ) ^ 2 * u j / u i) =
      ∑ i ∈ K, (x i : ℝ) ^ 2 / u i * ∑ j ∈ K, (A i j : ℝ) * u j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hnn : 0 ≤ ∑ i ∈ K, (x i : ℝ) ^ 2 / u i * ∑ j ∈ K, (A i j : ℝ) * u j := by
    refine Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_
    · have : (0 : ℝ) < u i := by exact_mod_cast hu i hi
      positivity
    · have := hAu i hi
      exact_mod_cast this
  rw [e1, e2, e3] at key
  have : (0 : ℝ) ≤ ((∑ i ∈ K, ∑ j ∈ K, x i * A i j * x j : ℤ) : ℝ) := by linarith
  exact_mod_cast this

/-- **Closure.** In a minimal non-PSD set, a nonempty subset with no edges leaving it is everything. -/
theorem closure (h : MinK A K c) {S : Finset ι} (hSK : S ⊆ K) (hS : S.Nonempty)
    (hcl : ∀ i ∈ K, i ∉ S → ∀ j ∈ S, A i j = 0) : S = K := by
  by_contra hne
  apply h.npsd
  intro x hx
  set T := K \ S
  have hTK : T ⊆ K := Finset.sdiff_subset
  have hTne : T ≠ K := by
    obtain ⟨s, hs⟩ := hS
    intro e
    have : s ∈ T := e ▸ hSK hs
    simp only [T, Finset.mem_sdiff] at this
    exact this.2 hs
  set xS : ι → ℤ := fun i => if i ∈ S then x i else 0
  set xT : ι → ℤ := fun i => if i ∈ S then 0 else x i
  have hx' : x = xS + xT := by
    funext i; simp only [xS, xT, Pi.add_apply]; split_ifs <;> simp
  have h1 : 0 ≤ Q A xS xS := h.sub S hSK hne xS (fun i hi => by simp [xS, hi])
  have h2 : 0 ≤ Q A xT xT := by
    refine h.sub T hTK hTne xT (fun i hi => ?_)
    simp only [T, Finset.mem_sdiff, not_and, not_not] at hi
    by_cases hiS : i ∈ S
    · simp [xT, hiS]
    · have hiK : i ∉ K := fun hk => hiS (hi hk)
      simp [xT, hiS, hx i hiK]
  have h3 : Q A xS xT = 0 := by
    unfold Q
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · simp [xT, hj]
      · by_cases hjK : j ∈ K
        · rw [h.gcm.symm, hcl j hjK hj i hi]; simp
        · simp [xT, hj, hx j hjK]
    · simp [xS, hi]
  rw [hx', Q_add_self h.gcm, h3]
  linarith

/-- All off-diagonal weights inside `K` are `0` or `-1`. -/
def Simple (A : Matrix ι ι ℤ) (K : Finset ι) : Prop := ∀ i ∈ K, ∀ j ∈ K, i ≠ j → -1 ≤ A i j

/-- With unit weights, `(A u)_i = 2 u_i - ∑_{j ∼ i} u_j`. -/
lemma Au_eq (hA : GCM A) (hs : Simple A K) {i : ι} (hi : i ∈ K) (u : ι → ℤ) :
    ∑ j ∈ K, A i j * u j = 2 * u i - ∑ j ∈ N A K i, u j := by
  rw [N, Finset.sum_filter]
  have : ∀ j ∈ K, A i j * u j = (if i = j then 2 * u i else 0) - (if j ≠ i ∧ A i j ≠ 0 then u j else 0) := by
    intro j hj
    by_cases hij : i = j
    · subst hij; simp [hA.diag]
    · have h1 := hs i hi j hj hij
      have h2 := hA.off i j hij
      have hji : j ≠ i := fun e => hij e.symm
      by_cases h0 : A i j = 0
      · simp [hij, h0]
      · have : A i j = -1 := by omega
        simp [hij, hji, this]
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  simp [hi]

/-- Minimal non-PSD sets are nonempty. -/
lemma MinK.nonempty (h : MinK A K c) : K.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  apply h.npsd
  intro x hx
  have : x = 0 := funext fun i => hx i (Finset.notMem_empty i)
  subst this
  simp [Q]

/-- PSD from a positive `u` whose neighbour sums are bounded: `∑_{j ∼ i} u_j ≤ 2 u_i`. -/
theorem psd_nbr (hA : GCM A) (hs : Simple A K) (u : ι → ℤ) (hu : ∀ i, 0 < u i)
    (hN : ∀ i ∈ K, ∃ T : Finset ι, N A K i ⊆ T ∧ ∑ j ∈ T, u j ≤ 2 * u i) : PSDon A K := by
  refine psd_of_u hA u (fun i _ => hu i) fun i hi => ?_
  rw [Au_eq hA hs hi]
  obtain ⟨T, hT, hsum⟩ := hN i hi
  have := Finset.sum_le_sum_of_subset_of_nonneg hT (fun j _ _ => (hu j).le)
  linarith

/-- Distinctness of explicit vertex lists: simp with the given facts, then `omega` on indices. -/
macro "nd_tac" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp (disch := omega) only [List.nodup_cons, List.mem_cons, List.not_mem_nil,
    List.nodup_nil, or_false, not_or, and_true, not_false_eq_true, true_and, and_self, $ts,*] <;> omega))

/-! ### Weights and degrees -/

theorem w2 (h : MinK A K c) : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → -2 ≤ A i j := by
  intro i hi j hj hij
  by_contra hc
  exact no_P3 h (by simp [hij]) hi hj (by omega)

theorem simple (h : MinK A K c) : Simple A K := by
  intro i hi j hj hij
  by_contra hcon
  have h2 := w2 h i hi j hj hij
  have hij2 : A i j = -2 := by omega
  have hji2 : A j i = -2 := by rw [h.gcm.symm]; exact hij2
  have hS : ({i, j} : Finset ι) = K := by
    refine closure h (by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption) ⟨i, by simp⟩ ?_
    intro c hc hcS t ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcS ht
    by_contra hne
    rcases ht with rfl | rfl
    · have hle : A t c ≤ -1 := by
        have := h.gcm.off t c (Ne.symm hcS.1); rw [h.gcm.symm] at hne; omega
      exact no_A1t h (by simp [hij, Ne.symm hcS.1, Ne.symm hcS.2]) hi hj hc (by omega) hle
    · have hle : A t c ≤ -1 := by
        have := h.gcm.off t c (Ne.symm hcS.2); rw [h.gcm.symm] at hne; omega
      exact no_A1t h (by simp [Ne.symm hij, Ne.symm hcS.1, Ne.symm hcS.2]) hj hi hc (by omega) hle
  apply h.npsd
  rw [← hS]
  refine psd_of_u h.gcm (fun _ => 1) (fun _ _ => one_pos) ?_
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rw [Finset.sum_pair hij]
  rcases ht with rfl | rfl
  · simp [h.gcm.diag, hij2]
  · simp [h.gcm.diag, hji2]

lemma exists_list (s : Finset ι) {n : ℕ} (h : n ≤ s.card) :
    ∃ l : List ι, l.length = n ∧ l.Nodup ∧ ∀ x ∈ l, x ∈ s := by
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq h
  exact ⟨t.toList, by simp [htc], t.nodup_toList, fun x hx => hts (Finset.mem_toList.1 hx)⟩

theorem deg_le4 (h : MinK A K c) : ∀ c ∈ K, (N A K c).card ≤ 4 := by
  intro c hc
  by_contra hlt
  obtain ⟨l, hl, hnd, hm⟩ := exists_list (N A K c) (show 5 ≤ _ by omega)
  match l, hl, hnd, hm with
  | [a, b, d, e, f], _, hnd, hm =>
    have hc' : c ∉ [a, b, d, e, f] := fun hmem => N_ne (hm c hmem) rfl
    exact no_K15 h (List.nodup_cons.2 ⟨hc', hnd⟩) hc (hm a (by simp)) (hm b (by simp))
      (hm d (by simp)) (hm e (by simp)) (hm f (by simp))

theorem deg_le3 (h : MinK A K c) (hs : Simple A K) : ∀ c ∈ K, (N A K c).card ≤ 3 := by
  intro c hc
  by_contra hlt
  have h4 : (N A K c).card = 4 := le_antisymm (deg_le4 h c hc) (by omega)
  -- no edges between leaves
  have hll : ∀ p ∈ N A K c, ∀ q ∈ N A K c, p ≠ q → q ∉ N A K p := by
    intro p hp q hq hpq hqp
    obtain ⟨r, hr, hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := ({p, q} : Finset ι)) (t := N A K c)
      (by rw [h4]; exact lt_of_le_of_lt (Finset.card_le_two) (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr'
    exact no_C3 h (v0 := c) (v1 := p) (v2 := q) (v3 := r)
      (by nd_tac [hpq, Ne.symm (N_ne hp), Ne.symm (N_ne hq), Ne.symm (N_ne hr), Ne.symm hr'.1,
        Ne.symm hr'.2]) hc hp hq hr hqp
  -- no vertex outside the star adjacent to a leaf
  have hpend : ∀ x ∈ K, x ≠ c → x ∉ N A K c → ∀ p ∈ N A K c, x ∉ N A K p := by
    intro x hx hxc hxN p hp hxp
    have h3 : ((N A K c).erase p).card = 3 := by rw [Finset.card_erase_of_mem hp, h4]
    obtain ⟨q1, q2, q3, h12, h13, h23, he⟩ := Finset.card_eq_three.1 h3
    have hq : ∀ q ∈ ({q1, q2, q3} : Finset ι), q ∈ N A K c ∧ q ≠ p := by
      intro q hq; rw [← he] at hq; exact ⟨Finset.mem_of_mem_erase hq, Finset.ne_of_mem_erase hq⟩
    have hq1 := hq q1 (by simp); have hq2 := hq q2 (by simp); have hq3 := hq q3 (by simp)
    have hxne : ∀ q ∈ N A K c, x ≠ q := fun q hq e => hxN (e ▸ hq)
    exact no_K14 h (v0 := c) (v1 := p) (v2 := q1) (v3 := q2) (v4 := q3) (v5 := x)
      (by nd_tac [h12, h13, h23, Ne.symm h12, Ne.symm h13, Ne.symm h23, Ne.symm hq1.2, Ne.symm hq2.2,
        Ne.symm hq3.2, Ne.symm (N_ne hp), Ne.symm (N_ne hq1.1), Ne.symm (N_ne hq2.1),
        Ne.symm (N_ne hq3.1), Ne.symm hxc, Ne.symm (hxne p hp), Ne.symm (hxne q1 hq1.1),
        Ne.symm (hxne q2 hq2.1), Ne.symm (hxne q3 hq3.1)])
      hc hp hq1.1 hq2.1 hq3.1 hxp
  -- closure: K is the star
  have hK : insert c (N A K c) = K := by
    refine closure h (Finset.insert_subset hc (Finset.filter_subset _ _)) ⟨c, by simp⟩ ?_
    intro z hz hzS t ht
    simp only [Finset.mem_insert, not_or] at hzS ht
    by_contra hne
    have hzt : z ∈ N A K t := by
      refine mem_N.2 ⟨hz, ?_, by rwa [h.gcm.symm]⟩
      rintro rfl; rcases ht with rfl | ht; exacts [hzS.1 rfl, hzS.2 ht]
    rcases ht with rfl | ht
    · exact hzS.2 hzt
    · exact hpend z hz hzS.1 hzS.2 t ht hzt
  apply h.npsd
  refine psd_nbr h.gcm hs (fun v => if v = c then 2 else 1) (fun v => by simp only; split_ifs <;> norm_num) ?_
  intro t ht
  rw [← hK, Finset.mem_insert] at ht
  rcases ht with rfl | ht
  · refine ⟨N A K t, subset_rfl, ?_⟩
    rw [Finset.sum_congr rfl (fun j hj => if_neg (N_ne hj))]
    simp [h4]
  · refine ⟨{c}, fun z hz => ?_, ?_⟩
    · have hzK := N_K hz
      rw [← hK, Finset.mem_insert] at hzK
      rcases hzK with rfl | hzK
      · simp
      · exact absurd hz (hll t ht z hzK (N_ne hz).symm)
    · simp [N_ne ht]

/-- Some vertex has degree exactly `3`. -/
theorem exists_branch (h : MinK A K c) (hs : Simple A K) : ∃ b ∈ K, (N A K b).card = 3 := by
  by_contra hno
  push Not at hno
  apply h.npsd
  refine psd_nbr h.gcm hs (fun _ => 1) (fun _ => one_pos) fun i hi => ⟨N A K i, subset_rfl, ?_⟩
  have := deg_le3 h hs i hi
  have := hno i hi
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  omega

/-! ### Paths, cycles and rays -/

/-- A path `w 0, …, w a` in `K` (distinct vertices, consecutive ones adjacent). -/
structure Path (A : Matrix ι ι ℤ) (K : Finset ι) (w : ℕ → ι) (a : ℕ) : Prop where
  mem : ∀ k ≤ a, w k ∈ K
  inj : ∀ i ≤ a, ∀ j ≤ a, w i = w j → i = j
  adj : ∀ k < a, w (k + 1) ∈ N A K (w k)

lemma Path.inj_iff {w : ℕ → ι} {a : ℕ} (hc : Path A K w a) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a) :
    w i = w j ↔ i = j :=
  ⟨hc.inj i hi j hj, fun e => e ▸ rfl⟩

lemma Path.nb (hA : GCM A) {w : ℕ → ι} {a : ℕ} (hc : Path A K w a) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ a)
    (h : i + 1 = j ∨ j + 1 = i) : w j ∈ N A K (w i) := by
  rcases h with rfl | rfl
  · exact hc.adj i (by omega)
  · exact N_symm hA (hc.mem _ hj) (hc.adj j (by omega))

/-- **Cycle plus pendant.** A cycle `c 0, …, c m` (`m ≥ 2`) and a vertex `x` off it adjacent to `c 0`. -/
theorem cyc_pend (h : MinK A K c) {c : ℕ → ι} {m : ℕ} (hc : Path A K c m) (hm : 2 ≤ m)
    (hcl : c m ∈ N A K (c 0)) {x : ι} (hx : x ∈ N A K (c 0)) (hxc : ∀ k ≤ m, x ≠ c k) : False := by
  have hxc' : ∀ k ≤ m, c k ≠ x := fun k hk => (hxc k hk).symm
  have h0 := hc.mem 0 (by omega)
  have e : ∀ i j, i ≤ m → j ≤ m → (i + 1 = j ∨ j + 1 = i) → c j ∈ N A K (c i) :=
    fun i j hi hj hij => hc.nb h.gcm hi hj hij
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ 8 ≤ m by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | hm8
  · exact no_C3 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega))
  · exact no_C4 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := c 3) (v4 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
  · exact no_C5 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := c 3) (v4 := c 4) (v5 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
  · exact no_C6 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := c 3) (v4 := c 4) (v5 := c 5) (v6 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
  · exact no_C7 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := c 3) (v4 := c 4) (v5 := c 5) (v6 := c 6) (v7 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
  · exact no_C8 h (v0 := c 0) (v1 := c 1) (v2 := c 2) (v3 := c 3) (v4 := c 4) (v5 := c 5) (v6 := c 6) (v7 := c 7) (v8 := x)
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      (e _ _ (by omega) (by omega) (by omega)) hcl hx (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
  · exact no_T126 h (v0 := c 0) (v1 := x) (v2 := c 1) (v3 := c 2) (v4 := c m) (v5 := c (m - 1))
      (v6 := c (m - 2)) (v7 := c (m - 3)) (v8 := c (m - 4)) (v9 := c (m - 5))
      (by nd_tac [hc.inj_iff, hxc, hxc']) h0
      hx (e _ _ (by omega) (by omega) (by omega)) hcl (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega))

/-- A ray: a path whose interior vertices have exactly their two path neighbours. -/
structure Ray (A : Matrix ι ι ℤ) (K : Finset ι) (w : ℕ → ι) (a : ℕ) : Prop where
  path : Path A K w a
  int : ∀ k, 1 ≤ k → k < a → ∀ z ∈ N A K (w k), z = w (k - 1) ∨ z = w (k + 1)

/-- **Maximal rays.** From `b` through a neighbour `n`, a ray ends at a leaf, at a branch vertex, or
returns to `b`. -/
theorem ray_end (h : MinK A K c) (hdeg : ∀ i ∈ K, (N A K i).card ≤ 3) {b n : ι} (hb : b ∈ K)
    (hn : n ∈ N A K b) :
    ∃ w a, Ray A K w a ∧ w 0 = b ∧ w 1 = n ∧ 1 ≤ a ∧
      ((∀ z ∈ N A K (w a), z = w (a - 1)) ∨ (N A K (w a)).card = 3 ∨ (2 ≤ a ∧ b ∈ N A K (w a))) := by
  suffices H : ∀ m w a, Ray A K w a → w 0 = b → w 1 = n → 1 ≤ a → a + m = K.card →
      ∃ w a, Ray A K w a ∧ w 0 = b ∧ w 1 = n ∧ 1 ≤ a ∧
        ((∀ z ∈ N A K (w a), z = w (a - 1)) ∨ (N A K (w a)).card = 3 ∨
          (2 ≤ a ∧ b ∈ N A K (w a))) by
    refine H (K.card - 1) (fun k => if k = 0 then b else n) 1 ⟨⟨?_, ?_, ?_⟩, ?_⟩ rfl rfl le_rfl ?_
    · intro k hk; split_ifs; exacts [hb, N_K hn]
    · intro i hi j hj hij
      have hbn : b ≠ n := (N_ne hn).symm
      interval_cases i <;> interval_cases j <;> simp_all
    · intro k hk
      have : k = 0 := by omega
      subst this; simpa using hn
    · intro k hk1 hk2; omega
    · have := Finset.card_pos.2 ⟨b, hb⟩; omega
  intro m
  induction m with
  | zero =>
    intro w a hr _ _ _ hac
    exfalso
    have hsub : (Finset.range (a + 1)).image w ⊆ K := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
      exact hr.path.mem k (by simp at hk; omega)
    have hcard : ((Finset.range (a + 1)).image w).card = a + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      exact hr.path.inj i (by simp at hi; omega) j (by simp at hj; omega) hij
    have := Finset.card_le_card hsub
    omega
  | succ m ih =>
    intro w a hr h0 h1 ha hac
    have hP := hr.path
    have hprev : w (a - 1) ∈ N A K (w a) := hP.nb h.gcm (by omega) (by omega) (by omega)
    by_cases hd3 : (N A K (w a)).card = 3
    · exact ⟨w, a, hr, h0, h1, ha, Or.inr (Or.inl hd3)⟩
    by_cases hd1 : ∀ z ∈ N A K (w a), z = w (a - 1)
    · exact ⟨w, a, hr, h0, h1, ha, Or.inl hd1⟩
    push Not at hd1
    obtain ⟨y, hy, hyne⟩ := hd1
    have hN2 : ∀ z ∈ N A K (w a), z = w (a - 1) ∨ z = y := by
      intro z hz
      by_contra hc
      push Not at hc
      have hsub : ({w (a - 1), y, z} : Finset ι) ⊆ N A K (w a) := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      have h3 : ({w (a - 1), y, z} : Finset ι).card = 3 :=
        Finset.card_eq_three.2 ⟨_, _, _, hyne.symm, Ne.symm hc.1, Ne.symm hc.2, rfl⟩
      have := Finset.card_le_card hsub
      have := hdeg (w a) (hP.mem a le_rfl)
      omega
    by_cases hyp : ∃ i ≤ a, y = w i
    · obtain ⟨i, hi, rfl⟩ := hyp
      rcases (show i = 0 ∨ (1 ≤ i ∧ i + 2 ≤ a) ∨ i + 1 = a ∨ i = a by omega)
        with rfl | ⟨hi1, hi2⟩ | hia | rfl
      · refine ⟨w, a, hr, h0, h1, ha, Or.inr (Or.inr ⟨?_, h0 ▸ hy⟩)⟩
        by_contra hlt
        have : a = 1 := by omega
        subst this
        exact hyne rfl
      · exfalso
        have hwa : w a ∈ N A K (w i) := N_symm h.gcm (hP.mem a le_rfl) hy
        rcases hr.int i hi1 (by omega) _ hwa with e | e
        · have := hP.inj _ le_rfl _ (by omega) e; omega
        · have := hP.inj _ le_rfl _ (by omega) e; omega
      · exfalso
        exact hyne (by rw [← hia]; simp)
      · exfalso
        exact N_ne hy rfl
    · push Not at hyp
      refine ih (fun k => if k = a + 1 then y else w k) (a + 1) ⟨⟨?_, ?_, ?_⟩, ?_⟩ ?_ ?_ (by omega)
        (by omega)
      · intro k hk
        split_ifs
        · exact N_K hy
        · exact hP.mem k (by omega)
      · intro i hi j hj hij
        simp only at hij
        split_ifs at hij with h1 h2 h2
        · omega
        · exact absurd hij (hyp j (by omega))
        · exact absurd hij.symm (hyp i (by omega))
        · exact hP.inj i (by omega) j (by omega) hij
      · intro k hk
        rw [if_neg (by omega)]
        by_cases hka : k = a
        · subst hka; rw [if_pos rfl]; exact hy
        · rw [if_neg (by omega)]; exact hP.adj k (by omega)
      · intro k hk1 hk2 z hz
        simp only at hz ⊢
        rw [if_neg (by omega)] at hz
        rw [if_neg (by omega)]
        by_cases hka : k = a
        · subst hka; rw [if_pos rfl]; exact hN2 z hz
        · rw [if_neg (by omega)]; exact hr.int k hk1 (by omega) z hz
      · simp only; rw [if_neg (by omega)]; exact h0
      · simp only; rw [if_neg (by omega)]; exact h1

/-- **Lollipop.** A ray from a branch vertex returning to it gives a cycle plus pendant. -/
theorem lollipop (h : MinK A K c) {w : ℕ → ι} {a : ℕ} (hr : Ray A K w a) (ha : 2 ≤ a)
    (hb : w 0 ∈ N A K (w a)) (hdeg : (N A K (w 0)).card = 3) : False := by
  have hP := hr.path
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {w 1, w a})
    (t := N A K (w 0)) (by rw [hdeg]; exact lt_of_le_of_lt Finset.card_le_two (by norm_num))
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx'
  refine cyc_pend h hP ha (N_symm h.gcm (hP.mem a le_rfl) hb) hx ?_
  intro k hk e
  subst e
  rcases (show k = 0 ∨ k = 1 ∨ k = a ∨ (2 ≤ k ∧ k < a) by omega) with rfl | rfl | rfl | ⟨hk2, hka⟩
  · exact N_ne hx rfl
  · exact hx'.1 rfl
  · exact hx'.2 rfl
  · have := N_symm h.gcm (hP.mem 0 (by omega)) hx
    rcases hr.int k (by omega) hka _ this with e | e
    · have := hP.inj 0 (by omega) _ (by omega) e; omega
    · have := hP.inj 0 (by omega) _ (by omega) e; omega

/-! ### Two branch vertices: the `D̃` configuration -/

lemma Path.snoc {w : ℕ → ι} {a : ℕ} (hP : Path A K w a) {y : ι} (hy : y ∈ N A K (w a))
    (hoff : ∀ k ≤ a, y ≠ w k) : Path A K (fun k => if k ≤ a then w k else y) (a + 1) where
  mem k hk := by
    split_ifs with h1
    · exact hP.mem k h1
    · exact N_K hy
  inj i hi j hj hij := by
    split_ifs at hij with h1 h2 h2
    · exact hP.inj i h1 j h2 hij
    · exact absurd hij.symm (hoff i h1)
    · exact absurd hij (hoff j h2)
    · omega
  adj k hk := by
    by_cases hka : k = a
    · subst hka; rw [if_neg (show ¬ (k + 1 ≤ k) by omega), if_pos (le_refl k)]; exact hy
    · rw [if_pos (by omega), if_pos (by omega)]; exact hP.adj k (by omega)

/-- A path `w 0 … w d` between two branch vertices, with the other neighbours `x1, x2` of `w 0` and
`y1, y2` of `w d`. -/
structure DConf (A : Matrix ι ι ℤ) (K : Finset ι) (w : ℕ → ι) (d : ℕ) (x1 x2 y1 y2 : ι) : Prop where
  ray : Ray A K w d
  d1 : 1 ≤ d
  nb : ∀ z, z ∈ N A K (w 0) ↔ z = w 1 ∨ z = x1 ∨ z = x2
  nq : ∀ z, z ∈ N A K (w d) ↔ z = w (d - 1) ∨ z = y1 ∨ z = y2
  x12 : x1 ≠ x2
  x1n : x1 ≠ w 1
  x2n : x2 ≠ w 1
  y12 : y1 ≠ y2
  y1n : y1 ≠ w (d - 1)
  y2n : y2 ≠ w (d - 1)

namespace DConf

variable {w : ℕ → ι} {d : ℕ} {x1 x2 y1 y2 : ι}

lemma swapx (hD : DConf A K w d x1 x2 y1 y2) : DConf A K w d x2 x1 y1 y2 :=
  { hD with nb := fun z => by rw [hD.nb]; tauto, x12 := hD.x12.symm, x1n := hD.x2n, x2n := hD.x1n }

lemma swapy (hD : DConf A K w d x1 x2 y1 y2) : DConf A K w d x1 x2 y2 y1 :=
  { hD with nq := fun z => by rw [hD.nq]; tauto, y12 := hD.y12.symm, y1n := hD.y2n, y2n := hD.y1n }

lemma rev (hA : GCM A) (hD : DConf A K w d x1 x2 y1 y2) :
    DConf A K (fun k => w (d - k)) d y1 y2 x1 x2 where
  ray := ⟨⟨fun k hk => hD.ray.path.mem _ (by omega),
      fun i hi j hj hij => by have := hD.ray.path.inj _ (by omega) _ (by omega) hij; omega,
      fun k hk => hD.ray.path.nb hA (by omega) (by omega) (by omega)⟩,
    fun k hk1 hk2 z hz => by
      rcases hD.ray.int (d - k) (by omega) (by omega) z hz with e | e
      · exact Or.inr (e.trans (congrArg w (by omega)))
      · exact Or.inl (e.trans (congrArg w (by omega)))⟩
  d1 := hD.d1
  nb z := by simp only [Nat.sub_zero]; exact hD.nq z
  nq z := by
    simp only [Nat.sub_self]
    rw [hD.nb, show d - (d - 1) = 1 by have := hD.d1; omega]
  x12 := hD.y12
  x1n := hD.y1n
  x2n := hD.y2n
  y12 := hD.x12
  y1n := by rw [show d - (d - 1) = 1 by have := hD.d1; omega]; exact hD.x1n
  y2n := by rw [show d - (d - 1) = 1 by have := hD.d1; omega]; exact hD.x2n

lemma hx1 (hD : DConf A K w d x1 x2 y1 y2) : x1 ∈ N A K (w 0) := (hD.nb x1).2 (by tauto)
lemma hy1 (hD : DConf A K w d x1 x2 y1 y2) : y1 ∈ N A K (w d) := (hD.nq y1).2 (by tauto)

lemma x_on (hA : GCM A) (hD : DConf A K w d x1 x2 y1 y2) {k : ℕ} (hk : k ≤ d) (e : x1 = w k) :
    k = d ∧ 2 ≤ d := by
  have hP := hD.ray.path
  have hx1 := hD.hx1
  rcases (show k = 0 ∨ k = 1 ∨ (2 ≤ k ∧ k < d) ∨ (k = d ∧ 2 ≤ d) by omega)
    with rfl | rfl | ⟨hk2, hkd⟩ | hkd
  · rw [e] at hx1; exact absurd rfl (N_ne hx1)
  · exact absurd e hD.x1n
  · exfalso
    have h0 : w 0 ∈ N A K (w k) := by rw [← e]; exact N_symm hA (hP.mem 0 (by omega)) hx1
    rcases hD.ray.int k (by omega) hkd _ h0 with e' | e'
    · have := hP.inj 0 (by omega) _ (by omega) e'; omega
    · have := hP.inj 0 (by omega) _ (by omega) e'; omega
  · exact hkd

lemma x_off (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : ∀ k ≤ d, x1 ≠ w k := by
  intro k hk e
  obtain ⟨rfl, hd2⟩ := x_on h.gcm hD hk e
  have hP := hD.ray.path
  refine cyc_pend h hP hd2 ?_ hD.swapx.hx1 ?_
  · rw [← e]; exact hD.hx1
  · intro k' hk' e'
    obtain ⟨rfl, -⟩ := x_on h.gcm hD.swapx hk' e'
    exact hD.x12 (e.trans e'.symm)

lemma y_off (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : ∀ k ≤ d, y1 ≠ w k := by
  intro k hk e
  refine x_off h (hD.rev h.gcm) (d - k) (by omega) ?_
  rw [show d - (d - k) = k by omega]
  exact e

lemma xy_ne (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : x1 ≠ y1 := by
  intro e
  have hP := hD.ray.path
  have hd1 := hD.d1
  refine cyc_pend h (hP.snoc hD.hy1 (y_off h hD)) (by omega) ?_ hD.swapx.hx1 ?_
  · simp only [show ¬ (d + 1 ≤ d) by omega, if_false, Nat.zero_le, if_true]
    rw [← e]; exact hD.hx1
  · intro k hk e'
    split_ifs at e' with hkd
    · exact x_off h hD.swapx k hkd e'
    · exact hD.x12 (e.trans e'.symm)

lemma xx_nadj (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : x2 ∉ N A K x1 := by
  intro hx
  have hP := hD.ray.path
  have hx1 := hD.hx1
  have hx2 := hD.swapx.hx1
  have hw1 : w 1 ∈ N A K (w 0) := (hD.nb (w 1)).2 (by tauto)
  exact no_C3 h (v0 := w 0) (v1 := x1) (v2 := x2) (v3 := w 1)
    (by nd_tac [hD.x12, hD.x1n, hD.x2n, Ne.symm (N_ne hx1), Ne.symm (N_ne hx2), Ne.symm (N_ne hw1)])
    (hP.mem 0 (by omega)) hx1 hx2 hw1 hx

lemma xy_nadj (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : x1 ∉ N A K y1 := by
  intro hxy
  have hP := hD.ray.path
  have hd1 := hD.d1
  have hP1 := hP.snoc hD.hy1 (y_off h hD)
  have hoff1 : ∀ k ≤ d + 1, x1 ≠ (fun k => if k ≤ d then w k else y1) k := by
    intro k hk
    simp only
    split_ifs with hkd
    · exact x_off h hD k hkd
    · exact xy_ne h hD
  have hP2 := hP1.snoc (by simp only [show ¬ (d + 1 ≤ d) by omega, if_false]; exact hxy) hoff1
  refine cyc_pend h hP2 (by omega) ?_ hD.swapx.hx1 ?_
  · simp only [show ¬ (d + 1 + 1 ≤ d + 1) by omega, if_false, Nat.zero_le, if_true]
    exact hD.hx1
  · intro k hk e
    split_ifs at e with h1 h2
    · exact x_off h hD.swapx k h2 e
    · exact xy_ne h hD.swapx e
    · exact hD.x12 e.symm

lemma x_nadj_path (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) {k : ℕ} (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    x1 ∉ N A K (w k) := by
  intro hx
  rcases (show k < d ∨ k = d by omega) with hlt | rfl
  · rcases hD.ray.int k hk1 hlt x1 hx with e | e
    · exact x_off h hD _ (by omega) e
    · exact x_off h hD _ (by omega) e
  · rcases (hD.nq x1).1 hx with e | e | e
    · exact x_off h hD _ (by omega) e
    · exact xy_ne h hD e
    · exact xy_ne h hD.swapy e

lemma ne_all {f : ℕ → ι} {x : ι} {d : ℕ} (hx : ∀ k ≤ d, x ≠ f k) : ∀ k ≤ d, f k ≠ x :=
  fun k hk => (hx k hk).symm

/-- A neighbour of `x1` other than `w 0` gives `D̃_d` plus a pendant, or `T(1,2,6)`. -/
lemma x_leaf (h : MinK A K c) (hD : DConf A K w d x1 x2 y1 y2) : ∀ z ∈ N A K x1, z = w 0 := by
  intro z hz
  by_contra hz0
  have hP := hD.ray.path
  have hd1 := hD.d1
  have hx1 := hD.hx1
  have hx2 := hD.swapx.hx1
  have hy1 := hD.hy1
  have hy2 := hD.swapy.hy1
  have hx1K := N_K hx1
  have hzw : ∀ k ≤ d, z ≠ w k := by
    intro k hk e
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · exact hz0 e
    · exact x_nadj_path h hD hk1 hk (e ▸ N_symm h.gcm hx1K hz)
  have hzw' := ne_all hzw
  have hzx1 : z ≠ x1 := N_ne hz
  have hzx2 : z ≠ x2 := fun e => xx_nadj h hD (e ▸ hz)
  have hzy1 : z ≠ y1 := fun e => xy_nadj h hD (N_symm h.gcm hx1K (e ▸ hz))
  have hzy2 : z ≠ y2 := fun e => xy_nadj h hD.swapy (N_symm h.gcm hx1K (e ▸ hz))
  have xo1 := x_off h hD
  have xo2 := x_off h hD.swapx
  have yo1 := y_off h hD
  have yo2 := y_off h hD.swapy
  have xo1' := ne_all xo1
  have xo2' := ne_all xo2
  have yo1' := ne_all yo1
  have yo2' := ne_all yo2
  have xy11 := xy_ne h hD
  have xy12 := xy_ne h hD.swapy
  have xy21 := xy_ne h hD.swapx
  have xy22 := xy_ne h hD.swapx.swapy
  have e : ∀ i j, i ≤ d → j ≤ d → (i + 1 = j ∨ j + 1 = i) → w j ∈ N A K (w i) :=
    fun i j hi hj hij => hP.nb h.gcm hi hj hij
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ 6 ≤ d by omega)
    with rfl | rfl | rfl | rfl | rfl | hd6
  · exact no_Dt1 h (v0 := w 0) (v1 := w 1) (v2 := x1) (v3 := x2) (v4 := y1) (v5 := y2) (v6 := z)
      (by nd_tac [hP.inj_iff, xo1, xo2, yo1, yo2, xo1', xo2', yo1', yo2', xy11, xy12, xy21, xy22,
        xy11.symm, xy12.symm, xy21.symm, xy22.symm, hD.x12, hD.x12.symm, hD.y12, hD.y12.symm, hzw, hzw',
        hzx1, hzx2, hzy1, hzy2, hzx1.symm, hzx2.symm, hzy1.symm, hzy2.symm])
      (hP.mem 0 (by omega)) (e _ _ (by omega) (by omega) (by omega)) hx1 hx2 hy1 hy2 hz
  · exact no_Dt2 h (v0 := w 0) (v1 := w 1) (v2 := w 2) (v3 := x1) (v4 := x2) (v5 := y1) (v6 := y2) (v7 := z)
      (by nd_tac [hP.inj_iff, xo1, xo2, yo1, yo2, xo1', xo2', yo1', yo2', xy11, xy12, xy21, xy22,
        xy11.symm, xy12.symm, xy21.symm, xy22.symm, hD.x12, hD.x12.symm, hD.y12, hD.y12.symm, hzw, hzw',
        hzx1, hzx2, hzy1, hzy2, hzx1.symm, hzx2.symm, hzy1.symm, hzy2.symm])
      (hP.mem 0 (by omega)) (e _ _ (by omega) (by omega) (by omega)) hx1 hx2 (e _ _ (by omega) (by omega) (by omega)) hy1 hy2 hz
  · exact no_Dt3 h (v0 := w 0) (v1 := w 1) (v2 := w 2) (v3 := w 3) (v4 := x1) (v5 := x2) (v6 := y1) (v7 := y2) (v8 := z)
      (by nd_tac [hP.inj_iff, xo1, xo2, yo1, yo2, xo1', xo2', yo1', yo2', xy11, xy12, xy21, xy22,
        xy11.symm, xy12.symm, xy21.symm, xy22.symm, hD.x12, hD.x12.symm, hD.y12, hD.y12.symm, hzw, hzw',
        hzx1, hzx2, hzy1, hzy2, hzx1.symm, hzx2.symm, hzy1.symm, hzy2.symm])
      (hP.mem 0 (by omega)) (e _ _ (by omega) (by omega) (by omega)) hx1 hx2 (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) hy1 hy2 hz
  · exact no_Dt4 h (v0 := w 0) (v1 := w 1) (v2 := w 2) (v3 := w 3) (v4 := w 4) (v5 := x1) (v6 := x2) (v7 := y1) (v8 := y2) (v9 := z)
      (by nd_tac [hP.inj_iff, xo1, xo2, yo1, yo2, xo1', xo2', yo1', yo2', xy11, xy12, xy21, xy22,
        xy11.symm, xy12.symm, xy21.symm, xy22.symm, hD.x12, hD.x12.symm, hD.y12, hD.y12.symm, hzw, hzw',
        hzx1, hzx2, hzy1, hzy2, hzx1.symm, hzx2.symm, hzy1.symm, hzy2.symm])
      (hP.mem 0 (by omega)) (e _ _ (by omega) (by omega) (by omega)) hx1 hx2 (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) hy1 hy2 hz
  · exact no_T126 h (v0 := w 0) (v1 := x2) (v2 := x1) (v3 := z) (v4 := w 1) (v5 := w 2) (v6 := w 3)
      (v7 := w 4) (v8 := w 5) (v9 := y1)
      (by nd_tac [hP.inj_iff, xo1, xo2, yo1, yo2, xo1', xo2', yo1', yo2', xy11, xy12, xy21, xy22,
        xy11.symm, xy12.symm, xy21.symm, xy22.symm, hD.x12, hD.x12.symm, hD.y12, hD.y12.symm, hzw, hzw',
        hzx1, hzx2, hzy1, hzy2, hzx1.symm, hzx2.symm, hzy1.symm, hzy2.symm])
      (hP.mem 0 (by omega)) hx2 hx1 (e _ _ (by omega) (by omega) (by omega)) hz
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega)) hy1
  · exact no_T126 h (v0 := w 0) (v1 := x2) (v2 := x1) (v3 := z) (v4 := w 1) (v5 := w 2) (v6 := w 3)
      (v7 := w 4) (v8 := w 5) (v9 := w 6)
      (by nd_tac [hP.inj_iff, xo1, xo2, xo1', xo2', hD.x12, hD.x12.symm, hzw, hzw',
        hzx1, hzx2, hzx1.symm, hzx2.symm])
      (hP.mem 0 (by omega)) hx2 hx1 (e _ _ (by omega) (by omega) (by omega)) hz
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega)) (e _ _ (by omega) (by omega) (by omega))
      (e _ _ (by omega) (by omega) (by omega))

end DConf

lemma sum_toFinset_le (u : ι → ℤ) (hu : ∀ i, 0 ≤ u i) (L : List ι) :
    ∑ j ∈ L.toFinset, u j ≤ (L.map u).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem ha]; linarith [hu a]
    · rw [Finset.sum_insert ha]; linarith

/-- `psd_nbr` with the neighbour bound given by a list (repetitions allowed). -/
theorem psd_list (hA : GCM A) (hs : Simple A K) (u : ι → ℤ) (hu : ∀ i, 0 < u i)
    (hN : ∀ i ∈ K, ∃ L : List ι, (∀ j ∈ N A K i, j ∈ L) ∧ (L.map u).sum ≤ 2 * u i) : PSDon A K :=
  psd_nbr hA hs u hu fun i hi => by
    obtain ⟨L, hL, hsum⟩ := hN i hi
    exact ⟨L.toFinset, fun j hj => List.mem_toFinset.2 (hL j hj),
      (sum_toFinset_le u (fun i => (hu i).le) L).trans hsum⟩

/-- **The `D̃` case.** Two branch vertices joined by a ray give a contradiction. -/
theorem dt_false (h : MinK A K c) (hs : Simple A K) {w : ℕ → ι} {d : ℕ} {x1 x2 y1 y2 : ι}
    (hD : DConf A K w d x1 x2 y1 y2) : False := by
  have hP := hD.ray.path
  have hd1 := hD.d1
  have xl1 := DConf.x_leaf h hD
  have xl2 := DConf.x_leaf h hD.swapx
  have yl1 : ∀ z ∈ N A K y1, z = w d := fun z hz => by
    simpa using DConf.x_leaf h (hD.rev h.gcm) z hz
  have yl2 : ∀ z ∈ N A K y2, z = w d := fun z hz => by
    simpa using DConf.x_leaf h (hD.rev h.gcm).swapx z hz
  have hwS : ∀ k ≤ d, w k ∈ (Finset.range (d + 1)).image w ∪ {x1, x2, y1, y2} := fun k hk =>
    Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩)
  have hxS : ∀ z, (z = x1 ∨ z = x2 ∨ z = y1 ∨ z = y2) →
      z ∈ (Finset.range (d + 1)).image w ∪ {x1, x2, y1, y2} := by
    intro z hz
    apply Finset.mem_union_right
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hz
  have hNS : ∀ j ∈ (Finset.range (d + 1)).image w ∪ {x1, x2, y1, y2}, ∀ z ∈ N A K j,
      z ∈ (Finset.range (d + 1)).image w ∪ {x1, x2, y1, y2} := by
    intro j hj z hz
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      rw [Finset.mem_range] at hk
      rcases (show k = 0 ∨ k = d ∨ (1 ≤ k ∧ k < d) by omega) with rfl | rfl | ⟨hk1, hkd⟩
      · rcases (hD.nb z).1 hz with rfl | rfl | rfl
        · exact hwS 1 hd1
        · exact hxS _ (by tauto)
        · exact hxS _ (by tauto)
      · rcases (hD.nq z).1 hz with rfl | rfl | rfl
        · exact hwS _ (by omega)
        · exact hxS _ (by tauto)
        · exact hxS _ (by tauto)
      · rcases hD.ray.int k hk1 hkd z hz with rfl | rfl
        · exact hwS _ (by omega)
        · exact hwS _ (by omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      · rw [xl1 z hz]; exact hwS 0 (by omega)
      · rw [xl2 z hz]; exact hwS 0 (by omega)
      · rw [yl1 z hz]; exact hwS d le_rfl
      · rw [yl2 z hz]; exact hwS d le_rfl
  have hSK : (Finset.range (d + 1)).image w ∪ {x1, x2, y1, y2} ⊆ K := by
    intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      exact hP.mem k (by rw [Finset.mem_range] at hk; omega)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      exacts [N_K hD.hx1, N_K hD.swapx.hx1, N_K hD.hy1, N_K hD.swapy.hy1]
  have hK := closure h hSK ⟨w 0, hwS 0 (by omega)⟩ fun i hi hiS j hj => by
    by_contra hne
    exact hiS (hNS j hj i (mem_N.2 ⟨hi, fun e => hiS (e ▸ hj), by rwa [h.gcm.symm]⟩))
  apply h.npsd
  obtain ⟨u, hu⟩ : ∃ u : ι → ℤ, u = fun v => if v = x1 ∨ v = x2 ∨ v = y1 ∨ v = y2 then 1 else 2 :=
    ⟨_, rfl⟩
  have xo1 := DConf.x_off h hD
  have xo2 := DConf.x_off h hD.swapx
  have yo1 := DConf.y_off h hD
  have yo2 := DConf.y_off h hD.swapy
  have uw : ∀ k ≤ d, u (w k) = 2 := by
    intro k hk
    simp only [hu]
    rw [if_neg]
    push Not
    exact ⟨(xo1 k hk).symm, (xo2 k hk).symm, (yo1 k hk).symm, (yo2 k hk).symm⟩
  have ux : ∀ z, (z = x1 ∨ z = x2 ∨ z = y1 ∨ z = y2) → u z = 1 := fun z hz => by simp only [hu]; rw [if_pos hz]
  refine psd_list h.gcm hs u (fun v => by simp only [hu]; split_ifs <;> norm_num) fun i hi => ?_
  rw [← hK] at hi
  rcases Finset.mem_union.1 hi with hi | hi
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_range] at hk
    rcases (show k = 0 ∨ k = d ∨ (1 ≤ k ∧ k < d) by omega) with rfl | rfl | ⟨hk1, hkd⟩
    · refine ⟨[w 1, x1, x2], fun z hz => by simpa using (hD.nb z).1 hz, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw 1 hd1, uw 0 (by omega), ux x1 (by tauto),
        ux x2 (by tauto)]
      norm_num
    · refine ⟨[w (k - 1), y1, y2], fun z hz => by simpa using (hD.nq z).1 hz, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw (k - 1) (by omega), uw k le_rfl, ux y1 (by tauto),
        ux y2 (by tauto)]
      norm_num
    · refine ⟨[w (k - 1), w (k + 1)], fun z hz => by simpa using hD.ray.int k hk1 hkd z hz, ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw (k - 1) (by omega), uw (k + 1) (by omega), uw k (by omega)]
      norm_num
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · refine ⟨[w 0], fun z hz => by simp [xl1 z hz], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw 0 (by omega), ux i (by tauto)]
      norm_num
    · refine ⟨[w 0], fun z hz => by simp [xl2 z hz], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw 0 (by omega), ux i (by tauto)]
      norm_num
    · refine ⟨[w d], fun z hz => by simp [yl1 z hz], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw d le_rfl, ux i (by tauto)]
      norm_num
    · refine ⟨[w d], fun z hz => by simp [yl2 z hz], ?_⟩
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, uw d le_rfl, ux i (by tauto)]
      norm_num

/-! ### One branch vertex: tripods -/

/-- A branch vertex `b` with three rays `r i 0 = b, …, r i (a i)`, each ending at a leaf. -/
structure TConf (A : Matrix ι ι ℤ) (K : Finset ι) (b : ι) (r : Fin 3 → ℕ → ι) (a : Fin 3 → ℕ) :
    Prop where
  ray : ∀ i, Ray A K (r i) (a i)
  zero : ∀ i, r i 0 = b
  pos : ∀ i, 1 ≤ a i
  leaf : ∀ i, ∀ z ∈ N A K (r i (a i)), z = r i (a i - 1)
  nb : ∀ z, z ∈ N A K b ↔ ∃ i, z = r i 1
  dist : ∀ i j, r i 1 = r j 1 → i = j

namespace TConf

variable {b : ι} {r : Fin 3 → ℕ → ι} {a : Fin 3 → ℕ}

lemma perm (hT : TConf A K b r a) (σ : Equiv.Perm (Fin 3)) :
    TConf A K b (fun i => r (σ i)) (fun i => a (σ i)) where
  ray i := hT.ray (σ i)
  zero i := hT.zero (σ i)
  pos i := hT.pos (σ i)
  leaf i := hT.leaf (σ i)
  nb z := by
    rw [hT.nb]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨σ.symm i, by simpa using hi⟩
    · rintro ⟨i, hi⟩; exact ⟨σ i, hi⟩
  dist i j hij := σ.injective (hT.dist _ _ hij)

lemma on_ray (hT : TConf A K b r a) {i : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ a i) :
    ∀ z ∈ N A K (r i k), ∃ k' ≤ a i, z = r i k' := by
  intro z hz
  rcases (show k < a i ∨ k = a i by omega) with hlt | heq
  · rcases (hT.ray i).int k hk1 hlt z hz with e | e
    · exact ⟨k - 1, by omega, e⟩
    · exact ⟨k + 1, by omega, e⟩
  · rw [heq] at hz
    exact ⟨a i - 1, by omega, hT.leaf i z hz⟩

lemma b_nbr (hT : TConf A K b r a) {i : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ a i)
    (hb : b ∈ N A K (r i k)) : k = 1 := by
  have hP := (hT.ray i).path
  obtain ⟨k', hk', e⟩ := hT.on_ray hk1 hk b hb
  rw [← hT.zero i] at e
  have h0 := hP.inj 0 (by omega) k' hk' e
  subst h0
  rcases (show k < a i ∨ k = a i by omega) with hlt | heq
  · rcases (hT.ray i).int k hk1 hlt (r i 0) (by rw [hT.zero i]; exact hb) with e' | e'
    · have := hP.inj 0 (by omega) _ (by omega) e'; omega
    · have := hP.inj 0 (by omega) _ (by omega) e'; omega
  · have hb' : r i 0 ∈ N A K (r i (a i)) := by rw [hT.zero i, ← heq]; exact hb
    have := hP.inj 0 (by omega) _ (by omega) (hT.leaf i _ hb'); omega

lemma disj (hT : TConf A K b r a) (hA : GCM A) {i j : Fin 3} (hij : i ≠ j) :
    ∀ l, 1 ≤ l → l ≤ a j → ∀ k ≤ a i, r j l ≠ r i k := by
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro hl1 hl k hk e
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hT.zero i, ← hT.zero j] at e
      have := (hT.ray j).path.inj _ hl 0 (by omega) e; omega
    rcases (show l = 1 ∨ 2 ≤ l by omega) with rfl | hl2
    · have hb : b ∈ N A K (r i k) := by
        rw [← e]
        refine N_symm hA ?_ ((hT.nb _).2 ⟨j, rfl⟩)
        rw [← hT.zero j]; exact (hT.ray j).path.mem 0 (by omega)
      have := hT.b_nbr hk1 hk hb
      subst this
      exact hij (hT.dist _ _ e).symm
    · have hn : r j (l - 1) ∈ N A K (r i k) := by
        rw [← e]; exact (hT.ray j).path.nb hA (by omega) (by omega) (by omega)
      obtain ⟨k', hk', e'⟩ := hT.on_ray hk1 hk _ hn
      exact ih (l - 1) (by omega) (by omega) (by omega) k' hk' e'

lemma pos_eq (hT : TConf A K b r a) (hA : GCM A) {i j : Fin 3} {k l : ℕ} (hk : k ≤ a i) (hl : l ≤ a j)
    (e : r i k = r j l) : (k = 0 ∧ l = 0) ∨ (i = j ∧ k = l) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1 <;> rcases Nat.eq_zero_or_pos l with rfl | hl1
  · exact Or.inl ⟨rfl, rfl⟩
  · exfalso
    rw [hT.zero i, ← hT.zero j] at e
    have := (hT.ray j).path.inj 0 (by omega) l hl e; omega
  · exfalso
    rw [hT.zero j, ← hT.zero i] at e
    have := (hT.ray i).path.inj k hk 0 (by omega) e; omega
  · right
    by_cases hij : i = j
    · subst hij; exact ⟨rfl, (hT.ray i).path.inj k hk l hl e⟩
    · exact absurd e (hT.disj hA (Ne.symm hij) k hk1 hk l hl)

/-- Injectivity in the form used by `nd_tac`. -/
lemma inj_iff (hT : TConf A K b r a) (hA : GCM A) {i j : Fin 3} {k l : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ a i)
    (hl : l ≤ a j) : r i k = r j l ↔ i = j ∧ k = l := by
  constructor
  · intro e
    rcases hT.pos_eq hA hk hl e with h' | h'
    · omega
    · exact h'
  · rintro ⟨rfl, rfl⟩; rfl

lemma b_ne (hT : TConf A K b r a) {i : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ a i) : b ≠ r i k := by
  intro e
  rw [← hT.zero i] at e
  have := (hT.ray i).path.inj 0 (by omega) k hk e; omega

lemma ne_b (hT : TConf A K b r a) {i : Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ a i) : r i k ≠ b :=
  (hT.b_ne hk1 hk).symm

lemma b_mem (hT : TConf A K b r a) : b ∈ K := by
  rw [← hT.zero 0]; exact (hT.ray 0).path.mem 0 (by omega)

/-- Closure: `K` is the tripod. -/
lemma closure_eq (h : MinK A K c) (hT : TConf A K b r a) :
    Finset.univ.biUnion (fun i => (Finset.range (a i + 1)).image (r i)) = K := by
  have hmem : ∀ i, ∀ k ≤ a i, r i k ∈ Finset.univ.biUnion (fun i => (Finset.range (a i + 1)).image (r i)) :=
    fun i k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_image.2 ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩
  have hNS : ∀ j ∈ Finset.univ.biUnion (fun i => (Finset.range (a i + 1)).image (r i)),
      ∀ z ∈ N A K j, z ∈ Finset.univ.biUnion (fun i => (Finset.range (a i + 1)).image (r i)) := by
    intro j hj z hz
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at hj
    obtain ⟨i, k, hk, rfl⟩ := hj
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [hT.zero i] at hz
      obtain ⟨i', rfl⟩ := (hT.nb z).1 hz
      exact hmem i' 1 (hT.pos i')
    · obtain ⟨k', hk', rfl⟩ := hT.on_ray hk1 (by omega) z hz
      exact hmem i k' hk'
  refine closure h ?_ ⟨b, by rw [← hT.zero 0]; exact hmem 0 0 (by omega)⟩ fun i hi hiS j hj => ?_
  · intro j hj
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at hj
    obtain ⟨i, k, hk, rfl⟩ := hj
    exact (hT.ray i).path.mem k (by omega)
  · by_contra hne
    exact hiS (hNS j hj i (mem_N.2 ⟨hi, fun e => hiS (e ▸ hj), by rwa [h.gcm.symm]⟩))

/-- **Tripod PSD.** With `u = β - s_i k` at position `k` of arm `i`. -/
theorem psd_false (h : MinK A K c) (hs : Simple A K) (hT : TConf A K b r a) (β : ℤ) (s : Fin 3 → ℤ)
    (hβ : 0 < β) (hs0 : ∀ i, 0 ≤ s i) (hsi : ∀ i, s i * (a i + 1) ≤ β) (hsum : β ≤ s 0 + s 1 + s 2) :
    False := by
  classical
  have hK := closure_eq h hT
  apply h.npsd
  obtain ⟨u, hu⟩ : ∃ u : ι → ℤ, u = fun v => if hv : ∃ p : Fin 3 × ℕ, p.2 ≤ a p.1 ∧ r p.1 p.2 = v then
      β - s (Classical.choose hv).1 * (Classical.choose hv).2 else 1 := ⟨_, rfl⟩
  have upos' : ∀ i k, k ≤ a i → 0 < β - s i * k := by
    intro i k hk
    have h1 := hsi i
    rcases eq_or_lt_of_le (hs0 i) with h0 | h0
    · rw [← h0]; simpa using hβ
    · have : s i * k ≤ s i * a i := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (hs0 i)
      nlinarith
  have u_ray : ∀ i k, k ≤ a i → u (r i k) = β - s i * k := by
    intro i k hk
    have hv : ∃ p : Fin 3 × ℕ, p.2 ≤ a p.1 ∧ r p.1 p.2 = r i k := ⟨(i, k), hk, rfl⟩
    simp only [hu]
    rw [dif_pos hv]
    obtain ⟨hp1, hp2⟩ := Classical.choose_spec hv
    rcases hT.pos_eq h.gcm hp1 hk hp2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1]; simp [h2]
    · rw [h1, h2]
  have upos : ∀ v, 0 < u v := by
    intro v
    simp only [hu]
    split_ifs with hv
    · exact upos' _ _ (Classical.choose_spec hv).1
    · norm_num
  refine psd_list h.gcm hs u upos fun v hv => ?_
  rw [← hK] at hv
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨i, k, hk, rfl⟩ := hv
  have hp := hT.pos
  rcases (show k = 0 ∨ (1 ≤ k ∧ k < a i) ∨ (k = a i ∧ 1 ≤ k) by have := hT.pos i; omega)
    with rfl | ⟨hk1, hka⟩ | ⟨hka, hk1⟩
  · refine ⟨[r 0 1, r 1 1, r 2 1], fun z hz => ?_, ?_⟩
    · rw [hT.zero i] at hz
      obtain ⟨j, rfl⟩ := (hT.nb z).1 hz
      fin_cases j <;> simp
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u_ray 0 1 (hp 0), u_ray 1 1 (hp 1), u_ray 2 1 (hp 2),
        u_ray i 0 (by omega)]
      push_cast
      linarith
  · refine ⟨[r i (k - 1), r i (k + 1)], fun z hz => by simpa using (hT.ray i).int k hk1 hka z hz, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u_ray i (k - 1) (by omega), u_ray i (k + 1) (by omega),
      u_ray i k (by omega)]
    have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    push_cast
    rw [e1]
    ring_nf
    linarith
  · refine ⟨[r i (k - 1)], fun z hz => ?_, ?_⟩
    · rw [hka] at hz ⊢; simpa using hT.leaf i z hz
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, u_ray i (k - 1) (by omega), u_ray i k (by omega)]
      have e1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have h2 := hsi i
      rw [← hka] at h2
      rw [e1]
      ring_nf
      nlinarith

end TConf

namespace TConf

variable {b : ι} {r : Fin 3 → ℕ → ι} {a : Fin 3 → ℕ}

/-- **Tripods, sorted arm lengths.** `T(2,2,3)`, `T(1,3,4)`, `T(1,2,6)` or a PSD shape. -/
theorem sorted_false (h : MinK A K c) (hs : Simple A K) (hT : TConf A K b r a) (h01 : a 0 ≤ a 1)
    (h12 : a 1 ≤ a 2) : False := by
  have hA := h.gcm
  have hp0 := hT.pos 0
  have hbK := hT.b_mem
  have hbn : ∀ i, r i 1 ∈ N A K b := fun i => (hT.nb _).2 ⟨i, rfl⟩
  have he : ∀ i k l, k ≤ a i → l ≤ a i → (k + 1 = l ∨ l + 1 = k) → r i l ∈ N A K (r i k) :=
    fun i k l hk hl hkl => (hT.ray i).path.nb hA hk hl hkl
  by_cases c1 : 2 ≤ a 0 ∧ 3 ≤ a 2
  · obtain ⟨c1, c2⟩ := c1
    exact no_T223 h (v0 := b) (v1 := r 0 1) (v2 := r 0 2) (v3 := r 1 1) (v4 := r 1 2) (v5 := r 2 1)
      (v6 := r 2 2) (v7 := r 2 3) (by nd_tac [hT.inj_iff hA, hT.b_ne, hT.ne_b]) hbK (hbn 0) (hbn 1) (hbn 2)
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
  by_cases c2 : 3 ≤ a 1 ∧ 4 ≤ a 2
  · obtain ⟨c2, c3⟩ := c2
    exact no_T134 h (v0 := b) (v1 := r 0 1) (v2 := r 1 1) (v3 := r 1 2) (v4 := r 1 3) (v5 := r 2 1)
      (v6 := r 2 2) (v7 := r 2 3) (v8 := r 2 4) (by nd_tac [hT.inj_iff hA, hT.b_ne, hT.ne_b]) hbK (hbn 0) (hbn 1) (hbn 2)
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
  by_cases c3 : 2 ≤ a 1 ∧ 6 ≤ a 2
  · obtain ⟨c3, c4⟩ := c3
    exact no_T126 h (v0 := b) (v1 := r 0 1) (v2 := r 1 1) (v3 := r 1 2) (v4 := r 2 1) (v5 := r 2 2)
      (v6 := r 2 3) (v7 := r 2 4) (v8 := r 2 5) (v9 := r 2 6) (by nd_tac [hT.inj_iff hA, hT.b_ne, hT.ne_b]) hbK (hbn 0) (hbn 1)
      (hbn 2) (he _ _ _ (by omega) (by omega) (by omega))
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
      (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega)) (he _ _ _ (by omega) (by omega) (by omega))
  have hp1 := hT.pos 1
  have hp2 := hT.pos 2
  rcases (show a 1 = 1 ∨ (a 0 = 1 ∧ a 1 = 2 ∧ a 2 ≤ 5) ∨ (a 0 = 1 ∧ a 1 = 3 ∧ a 2 = 3) ∨
      (a 0 = 2 ∧ a 1 = 2 ∧ a 2 = 2) by omega) with d | d | d | d
  · exact psd_false h hs hT 2 ![1, 1, 0] (by norm_num) (by intro i; fin_cases i <;> simp)
      (by intro i; fin_cases i <;> simp <;> omega) (by simp)
  · exact psd_false h hs hT 6 ![3, 2, 1] (by norm_num) (by intro i; fin_cases i <;> simp)
      (by intro i; fin_cases i <;> simp <;> omega) (by simp)
  · exact psd_false h hs hT 4 ![2, 1, 1] (by norm_num) (by intro i; fin_cases i <;> simp)
      (by intro i; fin_cases i <;> simp <;> omega) (by simp)
  · exact psd_false h hs hT 3 ![1, 1, 1] (by norm_num) (by intro i; fin_cases i <;> simp)
      (by intro i; fin_cases i <;> simp <;> omega) (by simp)

theorem tri_false (h : MinK A K c) (hs : Simple A K) (hT : TConf A K b r a) : False := by
  have hm := Tuple.monotone_sort a
  exact sorted_false h hs (hT.perm (Tuple.sort a)) (hm (by decide : (0 : Fin 3) ≤ 1))
    (hm (by decide : (1 : Fin 3) ≤ 2))

end TConf

/-! ### The main argument -/

lemma three_split (t : Finset ι) (ht : t.card = 3) {p : ι} (hp : p ∈ t) :
    ∃ q r, q ≠ r ∧ q ≠ p ∧ r ≠ p ∧ ∀ z, z ∈ t ↔ z = p ∨ z = q ∨ z = r := by
  have h2 : (t.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, ht]
  obtain ⟨q, r, hqr, he⟩ := Finset.card_eq_two.1 h2
  have hq : q ∈ t.erase p := by rw [he]; simp
  have hr : r ∈ t.erase p := by rw [he]; simp
  refine ⟨q, r, hqr, Finset.ne_of_mem_erase hq, Finset.ne_of_mem_erase hr, fun z => ?_⟩
  constructor
  · intro hz
    by_cases hzp : z = p
    · exact Or.inl hzp
    · have : z ∈ t.erase p := Finset.mem_erase.2 ⟨hzp, hz⟩
      rw [he] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      exact Or.inr this
  · rintro (rfl | rfl | rfl)
    · exact hp
    · exact Finset.mem_of_mem_erase hq
    · exact Finset.mem_of_mem_erase hr

/-- **No minimal non-PSD set avoids all patterns.** -/
theorem minK_false (h : MinK A K c) : False := by
  have hs := simple h
  have hdeg := deg_le3 h hs
  obtain ⟨b, hb, hb3⟩ := exists_branch h hs
  have hleaf : ∀ n ∈ N A K b, ∃ w a, Ray A K w a ∧ w 0 = b ∧ w 1 = n ∧ 1 ≤ a ∧
      ∀ z ∈ N A K (w a), z = w (a - 1) := by
    intro n hn
    obtain ⟨w, a, hr, h0, h1, ha, hend⟩ := ray_end h hdeg hb hn
    rcases hend with hl | h3 | ⟨ha2, hbN⟩
    · exact ⟨w, a, hr, h0, h1, ha, hl⟩
    · exfalso
      obtain ⟨x1, x2, hx12, hx1, hx2, hxN⟩ :=
        three_split (N A K (w 0)) (by rw [h0]; exact hb3) (p := w 1) (by rw [h0, h1]; exact hn)
      obtain ⟨y1, y2, hy12, hy1, hy2, hyN⟩ := three_split (N A K (w a)) h3 (p := w (a - 1))
        (hr.path.nb h.gcm (by omega) (by omega) (by omega))
      exact dt_false h hs ⟨hr, ha, hxN, hyN, hx12, hx1, hx2, hy12, hy1, hy2⟩
    · exfalso
      exact lollipop h hr ha2 (h0 ▸ hbN) (h0 ▸ hb3)
  obtain ⟨n0, n1, n2, h01, h02, h12, hNb⟩ := Finset.card_eq_three.1 hb3
  obtain ⟨w0, a0, hr0, h00, h10, ha0, hl0⟩ := hleaf n0 (by rw [hNb]; simp)
  obtain ⟨w1, a1, hr1, h01', h11, ha1, hl1⟩ := hleaf n1 (by rw [hNb]; simp)
  obtain ⟨w2, a2, hr2, h02', h12', ha2, hl2⟩ := hleaf n2 (by rw [hNb]; simp)
  refine TConf.tri_false h hs (b := b) (r := ![w0, w1, w2]) (a := ![a0, a1, a2])
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    exacts [hr0, hr1, hr2]
  · intro i; fin_cases i
    exacts [h00, h01', h02']
  · intro i; fin_cases i
    exacts [ha0, ha1, ha2]
  · intro i; fin_cases i
    exacts [hl0, hl1, hl2]
  · intro z
    rw [hNb]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, h10.symm⟩, ⟨1, h11.symm⟩, ⟨2, h12'.symm⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl h10
      · exact Or.inr (Or.inl h11)
      · exact Or.inr (Or.inr h12')
  · intro i j hij
    have hn : ∀ i : Fin 3, ![w0, w1, w2] i 1 = ![n0, n1, n2] i := by
      intro i; fin_cases i
      exacts [h10, h11, h12']
    rw [hn, hn] at hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [h01, h02, h12, h01.symm, h02.symm,
      h12.symm] at hij)


/-! ### The pattern lemma -/

/-- **Pattern lemma, generic form.** If every embedded `T(1,2,6)` in a set carries a witness, then every set on
which `A` is not PSD contains a set carrying a witness (`c ≤ 1/100`). -/
theorem pattern_lemma_of {A : Matrix ι ι ℤ} (hA : GCM A) {c : ℝ} (hc : c ≤ 1 / 100)
    (hT : ∀ (K : Finset ι) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ι}, [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9].Nodup →
      v0 ∈ K → v1 ∈ N A K v0 → v2 ∈ N A K v0 → v4 ∈ N A K v0 → v3 ∈ N A K v2 → v5 ∈ N A K v4 →
      v6 ∈ N A K v5 → v7 ∈ N A K v6 → v8 ∈ N A K v7 → v9 ∈ N A K v8 → ∃ S ⊆ K, ∃ y, LWit A S y c)
    (P : Finset ι) (hP : ¬ PSDon A P) : ∃ S ⊆ P, ∃ y, LWit A S y c := by
  classical
  by_contra hno
  obtain ⟨K, hK, hmin⟩ := (P.powerset.filter (fun S => ¬ PSDon A S)).exists_min_image Finset.card
    ⟨P, by simp [hP]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK hmin
  have hnoK : ∀ S ⊆ K, ∀ y, ¬ LWit A S y c := fun S hSK y hy => hno ⟨S, hSK.trans hK.1, y, hy⟩
  refine minK_false (A := A) (K := K) (c := c) ⟨hA, hK.2, fun S hSK hne => ?_, hc, hnoK,
    fun hnd h0 e01 e02 e04 e23 e45 e56 e67 e78 e89 => ?_⟩
  · by_contra hS
    have h1 := hmin S ⟨hSK.trans hK.1, hS⟩
    have h2 := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSK, hne⟩)
    omega
  · obtain ⟨S, hSK, y, hy⟩ := hT K hnd h0 e01 e02 e04 e23 e45 e56 e67 e78 e89
    exact hnoK S hSK y hy

end LPattern

end QuiverMutation
