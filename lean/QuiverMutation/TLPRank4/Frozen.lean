import QuiverMutation.TLP.Acyc
import QuiverMutation.TLP.Projection

/-!
# Frozen-pair tests (TLP3)

[P10-PROOF] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "Full recognition on at most four
vertices", "Intervals from freezing a pair".

* `ftrans B g ks`: the formal plus-gauge reference transported along a word (`fstep` at every
  letter); `ftrans_cob`: transport commutes with adding a coboundary `δp` (`cob g p`).
* `PTest B g i j δ`: the path tests between `i` and `j` [P10-PROOF, "Intervals from freezing a pair"]
  for `δ = p_i - p_j`: the edge between `i` and `j` has degree in `{0,1}`, a directed two-path
  between them has degree sum in `{0,1}`, and for every two-path `i - v - j` the two edge constraints
  can be met by some height of `v` (`cost`: the comparison cost from a vertex to `v`).
* `Allowed B g i j δ`: `δ` passes the path tests at every position reached by a word avoiding `i`
  and `j` (the frozen-pair interval `-C_ji ≤ δ ≤ C_ij`); `FPOK B g`: `0` is allowed for every pair.
* `fpok_of_twoIndex` (necessity): for `n ≤ 4`, if every word on two letters has a run ending
  linearly proper, the order passes all frozen-pair tests in its own gauge.
* `IsRef B g`: `g` is the degree assignment of an order of the totally proper class up to a
  coboundary; `isRef_ftrans`: for mutation-acyclic `B` this persists along every word.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Formal transport -/

/-- `g + δp`: `(g + δp)(v → w) = g v w + p w - p v`. -/
def cob (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun v w => g v w + p w - p v

lemma cob_cob (g : Fin n → Fin n → ℤ) (p q : Fin n → ℤ) : cob (cob g p) q = cob g (p + q) := by
  funext v w; simp only [cob, Pi.add_apply]; ring

lemma cob_zero (g : Fin n → Fin n → ℤ) : cob g 0 = g := by
  funext v w; simp [cob]

lemma fstep_cob (B : Mat n) (k : Fin n) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) :
    fstep B k (cob g p) = cob (fstep B k g) p := by
  funext v w
  unfold fstep cob
  by_cases hv : v = k
  · subst hv; simp only [if_true]; ring
  · by_cases hw : w = k
    · subst hw; simp only [if_neg hv, if_true]; ring
    · simp only [if_neg hv, if_neg hw]; split_ifs <;> ring

/-- Formal transport of a reference along a word (plus gauge at every letter). -/
def ftrans : Mat n → (Fin n → Fin n → ℤ) → List (Fin n) → (Fin n → Fin n → ℤ)
  | _, g, [] => g
  | B, g, k :: ks => ftrans (mutate k B) (fstep B k g) ks

@[simp] lemma ftrans_nil (B : Mat n) (g : Fin n → Fin n → ℤ) : ftrans B g [] = g := rfl

@[simp] lemma ftrans_cons (B : Mat n) (g : Fin n → Fin n → ℤ) (k : Fin n) (ks : List (Fin n)) :
    ftrans B g (k :: ks) = ftrans (mutate k B) (fstep B k g) ks := rfl

lemma ftrans_cob : ∀ (ks : List (Fin n)) (B : Mat n) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ),
    ftrans B (cob g p) ks = cob (ftrans B g ks) p
  | [], _, _, _ => rfl
  | k :: ks, B, g, p => by
    simp only [ftrans_cons, fstep_cob]; exact ftrans_cob ks _ _ _

lemma ftrans_append : ∀ (ks ls : List (Fin n)) (B : Mat n) (g : Fin n → Fin n → ℤ),
    ftrans B g (ks ++ ls) = ftrans (mutateSeq ks B) (ftrans B g ks) ls
  | [], _, _, _ => rfl
  | k :: ks, ls, B, g => by
    simp only [List.cons_append, ftrans_cons, mutateSeq_cons]; exact ftrans_append ks ls _ _

/-! ### Path tests -/

/-- The comparison cost from `u` to `v`: `g u v` along an arrow `u → v`, `1 - g v u` along an arrow
`v → u`. With heights `p`, the edge constraint reads `p_v - p_u ∈ [-cost, 1 - cost]`. -/
def cost (B : Mat n) (g : Fin n → Fin n → ℤ) (u v : Fin n) : ℤ :=
  if 0 < B u v then g u v else 1 - g v u

lemma cost_cob (B : Mat n) (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ) (u v : Fin n) :
    cost B (cob g p) u v = cost B g u v + p v - p u := by
  unfold cost cob; split_ifs <;> ring

/-- **The path tests between `i` and `j`** [P10-PROOF, "Intervals from freezing a pair"], for heights
with `p_i - p_j = δ` and actual degrees `g + δp`: the edge between `i` and `j` has degree in
`{0, 1}`; a directed two-path between them has degree sum in `{0, 1}`; for every two-path
`i - v - j` the two edge constraints at `v` can be met by one height of `v`. -/
def PTest (B : Mat n) (g : Fin n → Fin n → ℤ) (i j : Fin n) (δ : ℤ) : Prop :=
  (0 < B i j → 0 ≤ g i j - δ ∧ g i j - δ ≤ 1) ∧
  (0 < B j i → 0 ≤ g j i + δ ∧ g j i + δ ≤ 1) ∧
  ∀ v, v ≠ i → v ≠ j →
    (0 < B i v → 0 < B v j → 0 ≤ g i v + g v j - δ ∧ g i v + g v j - δ ≤ 1) ∧
    (0 < B j v → 0 < B v i → 0 ≤ g j v + g v i + δ ∧ g j v + g v i + δ ≤ 1) ∧
    (B i v ≠ 0 → B j v ≠ 0 →
      -1 ≤ δ - (cost B g i v - cost B g j v) ∧ δ - (cost B g i v - cost B g j v) ≤ 1)

lemma PTest_cob {B : Mat n} {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} {i j : Fin n} {δ : ℤ} :
    PTest B (cob g p) i j δ ↔ PTest B g i j (δ + (p i - p j)) := by
  unfold PTest
  simp only [cost_cob, cob]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun v hv1 hv2 => ?_⟩
    · have := h1 h; omega
    · have := h2 h; omega
    · obtain ⟨a, b, c⟩ := h3 v hv1 hv2
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · have := a x y; omega
      · have := b x y; omega
      · have := c x y; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun v hv1 hv2 => ?_⟩
    · have := h1 h; omega
    · have := h2 h; omega
    · obtain ⟨a, b, c⟩ := h3 v hv1 hv2
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · have := a x y; omega
      · have := b x y; omega
      · have := c x y; omega

lemma PTest_symm {B : Mat n} {g : Fin n → Fin n → ℤ} {i j : Fin n} {δ : ℤ} :
    PTest B g i j δ ↔ PTest B g j i (-δ) := by
  unfold PTest
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun v hv1 hv2 => ?_⟩
    · have := h2 h; omega
    · have := h1 h; omega
    · obtain ⟨a, b, c⟩ := h3 v hv2 hv1
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · have := b x y; omega
      · have := a x y; omega
      · have := c y x; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => ?_, fun h => ?_, fun v hv1 hv2 => ?_⟩
    · have := h2 h; omega
    · have := h1 h; omega
    · obtain ⟨a, b, c⟩ := h3 v hv2 hv1
      refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · have := b x y; omega
      · have := a x y; omega
      · have := c y x; omega

/-- The path tests define an interval of `δ`. -/
lemma PTest.mid {B : Mat n} {g : Fin n → Fin n → ℤ} {i j : Fin n} {δ₁ δ₂ δ : ℤ}
    (h₁ : PTest B g i j δ₁) (h₂ : PTest B g i j δ₂) (hl : δ₁ ≤ δ) (hu : δ ≤ δ₂) :
    PTest B g i j δ := by
  obtain ⟨a1, a2, a3⟩ := h₁
  obtain ⟨b1, b2, b3⟩ := h₂
  refine ⟨fun h => ?_, fun h => ?_, fun v hv1 hv2 => ?_⟩
  · have := a1 h; have := b1 h; omega
  · have := a2 h; have := b2 h; omega
  · obtain ⟨a, b, c⟩ := a3 v hv1 hv2
    obtain ⟨a', b', c'⟩ := b3 v hv1 hv2
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · have := a x y; have := a' x y; omega
    · have := b x y; have := b' x y; omega
    · have := c x y; have := c' x y; omega

/-- Degrees in `{0,1}` on every arrow and on every two-path pass the path tests. -/
lemma ptest_of_ok {B : Mat n} (hB : IsSkew B) {g : Fin n → Fin n → ℤ} {q : Fin n → ℤ}
    (hE : EdgeOK B g q) (hN : EndOK B g q) (i j : Fin n) : PTest B g i j (q i - q j) := by
  refine ⟨fun h => ?_, fun h => ?_, fun v _ _ => ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_⟩⟩
  · have := hE i j h; omega
  · have := hE j i h; omega
  · have := hE i v a; have := hE v j b; have := hN i v j a b; omega
  · have := hE j v a; have := hE v i b; have := hN j v i a b; omega
  · have ci : -cost B g i v ≤ q v - q i ∧ q v - q i ≤ 1 - cost B g i v := by
      unfold cost
      split_ifs with h
      · have := hE i v h; omega
      · have h' : 0 < B v i := by have := hB i v; omega
        have := hE v i h'; omega
    have cj : -cost B g j v ≤ q v - q j ∧ q v - q j ≤ 1 - cost B g j v := by
      unfold cost
      split_ifs with h
      · have := hE j v h; omega
      · have h' : 0 < B v j := by have := hB j v; omega
        have := hE v j h'; omega
    omega

/-! ### Frozen-pair intervals -/

/-- The word avoids `i` and `j`. -/
def Avoid (i j : Fin n) (w : List (Fin n)) : Prop := ∀ c ∈ w, c ≠ i ∧ c ≠ j

/-- **The frozen-pair interval** [P10-PROOF]: `δ = p_i - p_j` passes the path tests between `i` and
`j` at every matrix reached by mutations avoiding `i` and `j`, with the transported reference. -/
def Allowed (B : Mat n) (g : Fin n → Fin n → ℤ) (i j : Fin n) (δ : ℤ) : Prop :=
  ∀ w, Avoid i j w → PTest (mutateSeq w B) (ftrans B g w) i j δ

/-- All frozen-pair tests pass in the gauge of `g` (heights `0`). -/
def FPOK (B : Mat n) (g : Fin n → Fin n → ℤ) : Prop := ∀ i j, i ≠ j → Allowed B g i j 0

lemma Allowed_cob {B : Mat n} {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ} {i j : Fin n} {δ : ℤ} :
    Allowed B (cob g p) i j δ ↔ Allowed B g i j (δ + (p i - p j)) := by
  unfold Allowed
  simp only [ftrans_cob, PTest_cob]

lemma Allowed_symm {B : Mat n} {g : Fin n → Fin n → ℤ} {i j : Fin n} {δ : ℤ} :
    Allowed B g i j δ ↔ Allowed B g j i (-δ) := by
  unfold Allowed
  have : ∀ w, Avoid i j w ↔ Avoid j i w := fun w =>
    ⟨fun h c hc => (h c hc).symm, fun h c hc => (h c hc).symm⟩
  simp only [this, PTest_symm (i := i)]

lemma Allowed.mid {B : Mat n} {g : Fin n → Fin n → ℤ} {i j : Fin n} {δ₁ δ₂ δ : ℤ}
    (h₁ : Allowed B g i j δ₁) (h₂ : Allowed B g i j δ₂) (hl : δ₁ ≤ δ) (hu : δ ≤ δ₂) :
    Allowed B g i j δ := fun w hw => (h₁ w hw).mid (h₂ w hw) hl hu

/-- The tests at the starting position. -/
lemma Allowed.ptest {B : Mat n} {g : Fin n → Fin n → ℤ} {i j : Fin n} {δ : ℤ}
    (h : Allowed B g i j δ) : PTest B g i j δ := h [] (fun _ h => absurd h List.not_mem_nil)

/-- **Covariance** [P10-PROOF, "They are intrinsic with the following covariance"]: moving the origin
of the line by one mutation at a vertex `k ∉ {i, j}` keeps the frozen-pair interval of `i, j`
(one inclusion; the other uses involutivity, `Allowed_mutate`). -/
lemma Allowed.mutate {B : Mat n} {g : Fin n → Fin n → ℤ} {i j k : Fin n} {δ : ℤ}
    (h : Allowed B g i j δ) (hki : k ≠ i) (hkj : k ≠ j) :
    Allowed (mutate k B) (fstep B k g) i j δ := fun w hw => by
  have := h (k :: w) (fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨hki, hkj⟩
    · exact hw c hc)
  simpa using this

/-! ### Necessity: runs and solutions -/

/-- A solution of the difference system of a word gives heights at the end that agree with the
initial ones off the word and satisfy the edge and two-path constraints. -/
lemma sol_end : ∀ (ks : List (Fin n)) {B : Mat n} {g : Fin n → Fin n → ℤ} {p : Fin n → ℤ},
    Sol B g ks p → ∃ q : Fin n → ℤ, (∀ v, v ∉ ks → q v = p v) ∧
      EdgeOK (mutateSeq ks B) (ftrans B g ks) q ∧ EndOK (mutateSeq ks B) (ftrans B g ks) q
  | [], _, _, p, h => ⟨p, fun _ _ => rfl, h.1, h.2⟩
  | k :: ks, B, g, p, ⟨_, y, _, _, h⟩ => by
    obtain ⟨q, hq, h1, h2⟩ := sol_end ks h
    refine ⟨q, fun v hv => ?_, h1, h2⟩
    have hv' : v ∉ ks := fun h => hv (List.mem_cons_of_mem _ h)
    have hvk : v ≠ k := fun e => hv (e ▸ List.mem_cons_self ..)
    rw [hq v hv', Function.update_of_ne hvk]

/-- With at most four vertices, the vertices other than `i, j` are covered by two letters. -/
lemma exists_cover (hn : n ≤ 4) {i j : Fin n} (hij : i ≠ j) :
    ∃ f s : Fin n, ∀ c, c ≠ i → c ≠ j → c = f ∨ c = s := by
  by_contra hc
  push Not at hc
  obtain ⟨c1, h1i, h1j, h1f, -⟩ := hc i i
  obtain ⟨c2, h2i, h2j, h21, -⟩ := hc c1 c1
  obtain ⟨c3, h3i, h3j, h31, h32⟩ := hc c1 c2
  have hcard : ({i, j, c1, c2, c3} : Finset (Fin n)).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp; tauto), Finset.card_insert_of_notMem (by simp; tauto),
      Finset.card_insert_of_notMem (by simp; tauto), Finset.card_insert_of_notMem (by simp; tauto)]
    simp
  have := Finset.card_le_univ ({i, j, c1, c2, c3} : Finset (Fin n))
  simp only [Fintype.card_fin] at this
  omega

/-- **Necessity of the frozen-pair tests** [P10-PROOF, "They are necessary for the two-index test"]:
for `n ≤ 4` and `o` in the totally proper class, if every word on (at most) two letters has a run
ending in a linearly proper order, then `o` passes all frozen-pair tests in its own gauge. -/
theorem fpok_of_twoIndex {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)}
    (hT : TotallyProper B o) (hn : n ≤ 4)
    (h2 : ∀ f s : Fin n, ∀ w : List (Fin n), (∀ c ∈ w, c = f ∨ c = s) →
      ∃ o', LRun B o w o' ∧ LinProper (mutateSeq w B) o') :
    FPOK B (cutDeg o) := by
  intro i j hij w hw
  obtain ⟨f, s, hfs⟩ := exists_cover hn hij
  have hd : HasDeg B o (cutDeg o) 0 := fun i j _ => by simp
  have hsol := (run_iff_sol w hB hT hd).1 (h2 f s w (fun c hc => hfs c (hw c hc).1 (hw c hc).2))
  obtain ⟨q, hq, h1, h2'⟩ := sol_end w hsol
  have := ptest_of_ok (mutateSeq_isSkew w hB) h1 h2' i j
  simp only [hq i (fun h => (hw i h).1 rfl), hq j (fun h => (hw j h).2 rfl), Pi.zero_apply,
    sub_self] at this
  exact this

/-! ### References along words -/

/-- Degrees along a run: the final order has degrees `ftrans g + δp'`. -/
theorem LRun.hasDeg {B : Mat n} {o o' : Equiv.Perm (Fin n)} {ks : List (Fin n)}
    (hr : LRun B o ks o') : IsSkew B → ∀ (g : Fin n → Fin n → ℤ) (p : Fin n → ℤ), HasDeg B o g p →
      ∃ p', HasDeg (mutateSeq ks B) o' (ftrans B g ks) p' := by
  induction hr with
  | nil h => exact fun hB g p hd => ⟨p, hd.of_lwEquiv hB h⟩
  | cons hw hs hr ih =>
    intro hB g p hd
    have hd1 := hd.of_lwEquiv hB hw
    cases hs with
    | plus h => exact ih (mutate_isSkew hB) _ _ (hasDeg_mutPlus hB h hd1)
    | minus h => exact ih (mutate_isSkew hB) _ _ (hasDeg_mutMinus hB h hd1)

/-- `g` is a reference of the totally proper class: the degrees of a totally proper order up to a
coboundary. -/
def IsRef (B : Mat n) (g : Fin n → Fin n → ℤ) : Prop :=
  ∃ (o : Equiv.Perm (Fin n)) (p : Fin n → ℤ), TotallyProper B o ∧ HasDeg B o g p

/-- **The transported reference stays in the totally proper class** [P10-PROOF, "Such a reference
exists by NT Theorem 5.1"]: for mutation-acyclic `B`, along every word. -/
theorem isRef_ftrans {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B)
    {g : Fin n → Fin n → ℤ} (hg : IsRef B g) (ks : List (Fin n)) :
    IsRef (mutateSeq ks B) (ftrans B g ks) := by
  obtain ⟨o, p, hT, hd⟩ := hg
  obtain ⟨o₀, h0⟩ := exists_tlp_of_mutationAcyclic hB hMA
  have hT0 := tlp_cyclic_totallyProper hB h0
  obtain ⟨q, hq⟩ := exists_isHeight hB (fn_thm_14_3 hB hT0 hT)
  have hd0 : HasDeg B o₀ g (p - q) := fun i j hij => by
    have e1 : cutDeg o i j = cutDeg o₀ i j + q j - q i := hq i j hij
    have e2 : cutDeg o i j = g i j + p j - p i := hd i j hij
    simp only [Pi.sub_apply]
    linarith
  obtain ⟨o', hr, -⟩ := h0.2 ks
  obtain ⟨p', hp'⟩ := hr.hasDeg hB g (p - q) hd0
  exact ⟨o', p', TotallyProper.of_pmClass hT0 (hr.pmClass hB), hp'⟩

lemma IsRef.cob {B : Mat n} {g : Fin n → Fin n → ℤ} (h : IsRef B g) (p : Fin n → ℤ) :
    IsRef B (cob g p) := by
  obtain ⟨o, q, hT, hd⟩ := h
  refine ⟨o, q - p, hT, fun i j hij => ?_⟩
  have e : cutDeg o i j = g i j + q j - q i := hd i j hij
  show cutDeg o i j = (g i j + p j - p i) + (q j - p j) - (q i - p i)
  linarith

lemma isRef_cutDeg {B : Mat n} {o : Equiv.Perm (Fin n)} (hT : TotallyProper B o) :
    IsRef B (cutDeg o) := ⟨o, 0, hT, fun i j _ => by simp⟩

/-! ### Triangle windings of a reference -/

lemma tri_fwd_cutDeg {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {u v w : Fin n} (h1 : 0 < B u v) (h2 : 0 < B v w) (h3 : 0 < B w u) :
    cutDeg o u v + cutDeg o v w + cutDeg o w u = 1 := by
  have hc := triangle_chordless hB h1.ne' h2.ne' h3.ne'
  have := hΛ 3 _ hc
  rw [wind_vec3, if_pos (isFwd_vec3.2 ⟨h1, h2, h3⟩), eta_eq_cutDeg h1, eta_eq_cutDeg h2,
    eta_eq_cutDeg h3] at this
  exact this

lemma tri_trans_cutDeg {B : Mat n} (hB : IsSkew B) {o : Equiv.Perm (Fin n)} (hΛ : InLambda B o)
    {u v w : Fin n} (h1 : 0 < B u v) (h2 : 0 < B v w) (h3 : 0 < B u w) :
    cutDeg o u v + cutDeg o v w = cutDeg o u w := by
  have h3' : B w u < 0 := by rw [hB u w] at *; have := hB w u; omega
  have hc := triangle_chordless hB h1.ne' h2.ne' h3'.ne
  have := hΛ 3 _ hc
  have nf : ¬ IsFwd B ![u, v, w] := fun h => by
    have := (isFwd_vec3.1 h).2.2; omega
  have nb : ¬ IsBwd B ![u, v, w] := fun h => by
    have := (isBwd_vec3.1 h).1; omega
  rw [wind_vec3, if_neg nf, if_neg nb, eta_eq_cutDeg h1, eta_eq_cutDeg h2, eta_anti hB o u w,
    eta_eq_cutDeg h3] at this
  linarith

/-- A reference has winding `1` on a directed triangle. -/
lemma IsRef.tri_fwd {B : Mat n} (hB : IsSkew B) {g : Fin n → Fin n → ℤ} (hg : IsRef B g)
    {u v w : Fin n} (h1 : 0 < B u v) (h2 : 0 < B v w) (h3 : 0 < B w u) :
    g u v + g v w + g w u = 1 := by
  obtain ⟨o, p, hT, hd⟩ := hg
  have := tri_fwd_cutDeg hB (fn_cor_14_10 hB hT) h1 h2 h3
  rw [hd u v h1, hd v w h2, hd w u h3] at this
  linarith

/-- A reference is additive on a transitive triangle. -/
lemma IsRef.tri_trans {B : Mat n} (hB : IsSkew B) {g : Fin n → Fin n → ℤ} (hg : IsRef B g)
    {u v w : Fin n} (h1 : 0 < B u v) (h2 : 0 < B v w) (h3 : 0 < B u w) :
    g u v + g v w = g u w := by
  obtain ⟨o, p, hT, hd⟩ := hg
  have := tri_trans_cutDeg hB (fn_cor_14_10 hB hT) h1 h2 h3
  rw [hd u v h1, hd v w h2, hd u w h3] at this
  linarith

end QuiverMutation.TLP
