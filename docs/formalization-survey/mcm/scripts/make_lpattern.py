import json, re, sys
src_path, wit_path, out_path = sys.argv[1:4]
L = open(src_path).read().split('\n')
wit = json.load(open(wit_path))
# segments (1-based line numbers from UGPattern.lean)
pat_seg = L[105:309]      # lines 106..309: pattern defs + no_X lemmas
struct_seg = L[309:1436]  # lines 310..1436: structural part
header = r'''import QuiverMutation.UGStrategy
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
'''
# --- pattern segment: replace witnesses, drop T126 certificate, no_T126 via field
seg = '\n'.join(pat_seg)
for name, w in wit.items():
    seg, cnt = re.subn(r'def w_%s : Fin (\d+) → ℤ := !\[[^\]]*\]' % name,
                       lambda m: 'def w_%s : Fin %s → ℤ := ![%s]' % (name, m.group(1), ', '.join(map(str, w))), seg)
    assert cnt == 1, name
seg = seg.replace('⟨by decide, by decide, by decide, by decide, by decide, by decide⟩',
                  '⟨by decide, by decide, by decide, by decide, by decide⟩')
# T126: remove w_T126 and ok_T126, prove no_T126 from the field
seg = re.sub(r'def w_T126 [^\n]*\n', '', seg)
seg = re.sub(r'theorem ok_T126 [^\n]*\n', '', seg)
m = re.search(r'(theorem no_T126 .*?: False :=\n)(.*?)(\n\n)', seg, re.S)
assert m
seg = seg[:m.start(2)] + '  h.noT126 hnd h0 e0_1 e0_2 e0_4 e2_3 e4_5 e5_6 e6_7 e7_8 e8_9' + seg[m.end(2):]
seg = seg.replace('(h : MinK A K)', '(h : MinK A K c)')
struct = '\n'.join(struct_seg).replace('(h : MinK A K)', '(h : MinK A K c)')
assert 'MinK A K)' not in struct
footer = r'''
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
'''
out = header + '\n' + seg + '\n' + struct + '\n' + footer
open(out_path, 'w').write(out)
print("lines", out.count('\n'))
