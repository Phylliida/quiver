import QuiverMutation.SkewUG.ConnRootS

/-!
# The terminal real-root test on a positive semidefinite connected support (SKEWAFF)

Generic over a finite linearly ordered index type `ι` (used with `ι = ↥D`, `D` the support).

* `descG C f x`: greedy descent (first node with positive pairing, `rr C i`) with fuel `f`; it returns
  `some true` (a simple root was reached), `some false` (stuck), or `none` (fuel exhausted), together with the
  visited states.
* `termG C x`: a descent with fuel `N1 = (s+1)^10 + 1`; if the fuel runs out, the first pair of visited states
  `x_a, x_b` (`a < b`) whose difference `v` is a nonzero null vector, the jump `y = x_a - j v` with `j` maximal
  such that `y ≥ 0`, and a second descent from `y` with fuel `N2 = (4 N1 + 1)(s+1)^10 + 1`.
* **`termG_sound`** (any symmetrizable GCM): `termG C x = true → IsRR C x` (descents are reflections; a jump by a
  null vector stays in the Weyl orbit, `jump_null`).
* **`termG_complete`**: if `D_e C` is positive semidefinite and `C` connected, every nonnegative real root passes
  (finite type: `descent_lengthS`; affine type: `class_repeat`, the jump lands in the box `y ≤ 4 N1 δ`,
  `descent_length_box`).
* `AffDataS.primitive`: affine data with a primitive null vector and a Bézout vector.
-/

namespace QuiverMutation

namespace SkewUG

set_option linter.unusedSectionVars false

open Finset UGFinite

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℤ} {e : ι → ℤ}

/-! ### Primitive null vectors -/

lemma exists_bezout_fin (s : Finset ι) (f : ι → ℤ) :
    ∃ (g : ℤ) (c : ι → ℤ), 0 ≤ g ∧ (∀ i ∈ s, g ∣ f i) ∧ ∑ i ∈ s, c i * f i = g := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, c, hg0, hgd, hc⟩ := ih
    refine ⟨(Int.gcd (f a) g : ℤ), Function.update (fun i => Int.gcdB (f a) g * c i) a (Int.gcdA (f a) g),
      by positivity, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact Int.gcd_dvd_left _ _
      · exact (Int.gcd_dvd_right _ _).trans (hgd i hi')
    · rw [Finset.sum_insert ha, Function.update_self, Int.gcd_eq_gcd_ab]
      have : ∑ i ∈ s, Function.update (fun i => Int.gcdB (f a) g * c i) a (Int.gcdA (f a) g) i * f i =
          g * Int.gcdB (f a) g := by
        rw [← hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (fun h => ha (by rw [← h]; exact hi))]; ring
      rw [this]; ring

/-- Affine data with a primitive null vector (and its Bézout vector). -/
lemma AffDataS.primitive {δ : ι → ℤ} (hA : AffDataS C e δ) (i0 : ι) :
    ∃ δ0 c : ι → ℤ, AffDataS C e δ0 ∧ ∑ i, c i * δ0 i = 1 := by
  obtain ⟨g, c, hg0, hgd, hc⟩ := exists_bezout_fin Finset.univ δ
  have hgd' : ∀ i, g ∣ δ i := fun i => hgd i (Finset.mem_univ i)
  have hgpos : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · exfalso
      have := hgd' i0
      rw [← h, zero_dvd_iff] at this
      have := hA.pos i0; omega
  set δ0 : ι → ℤ := fun i => δ i / g with hδ0
  have hδ : ∀ i, δ i = g * δ0 i := fun i => (Int.mul_ediv_cancel' (hgd' i)).symm
  refine ⟨δ0, c, ⟨hA.sgcm, hA.psd, fun i => ?_, fun i => ?_, hA.proper⟩, ?_⟩
  · have := hA.pos i; rw [hδ i] at this; exact pos_of_mul_pos_right this hgpos.le
  · have := hA.null i
    have e1 : ∑ j, C i j * δ j = g * ∑ j, C i j * δ0 j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hδ j]; ring
    rw [e1] at this
    exact (mul_eq_zero.1 this).resolve_left hgpos.ne'
  · have e1 : ∑ i, c i * δ i = g * ∑ i, c i * δ0 i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by rw [hδ j]; ring
    rw [e1] at hc
    have := hc
    nlinarith [this]

/-! ### The algorithm -/

section Alg

variable [LinearOrder ι] (C)

/-- The pairing `⟨α_i^∨, x⟩ = (C x)_i`. -/
def pairC (x : ι → ℤ) (i : ι) : ℤ := ∑ j, C i j * x j

/-- The nodes in increasing order. -/
def ordL : List ι := Finset.univ.sort (· ≤ ·)

lemma mem_ordL (i : ι) : i ∈ (ordL : List ι) := Finset.mem_sort _ |>.2 (Finset.mem_univ i)

/-- The first node with positive pairing. -/
def firstPos (x : ι → ℤ) : Option ι := (ordL : List ι).find? fun i => decide (0 < pairC C x i)

/-- Is `x` a simple root? -/
def isSimp (x : ι → ℤ) : Bool := decide (∃ i, x = UGFinite.e i)

/-- Greedy descent with fuel: outcome (`some true`: simple reached, `some false`: stuck, `none`: fuel out)
and the visited states. -/
def descG : ℕ → (ι → ℤ) → Option Bool × List (ι → ℤ)
  | 0, x => (if isSimp x then some true else none, [x])
  | f + 1, x =>
    if isSimp x then (some true, [x]) else
      match firstPos C x with
      | none => (some false, [x])
      | some i => let r := descG f (rr C i x); (r.1, x :: r.2)

/-- `v` is a nonzero null vector. -/
def isNull (v : ι → ℤ) : Bool := decide (v ≠ 0 ∧ ∀ i, pairC C v i = 0)

/-- The first pair of states (in list order) with a nonzero null difference. -/
def findPair : List (ι → ℤ) → Option ((ι → ℤ) × (ι → ℤ))
  | [] => none
  | xa :: rest =>
    match rest.find? (fun xb => isNull C (xa - xb)) with
    | some xb => some (xa, xa - xb)
    | none => findPair rest

/-- The jump `min_{v_i > 0} ⌊x_i / v_i⌋`. -/
def jumpK (xa v : ι → ℤ) : ℕ :=
  (((ordL : List ι).filterMap fun i => if 0 < v i then some (xa i / v i) else none).min?.getD 0).toNat

/-- The fuels. -/
def N1 (ι : Type*) [Fintype ι] : ℕ := (Fintype.card ι + 1) ^ 10 + 1
def N2 (ι : Type*) [Fintype ι] : ℕ := (4 * N1 ι + 1) * (Fintype.card ι + 1) ^ 10 + 1

/-- **The terminal test.** -/
def termG (x : ι → ℤ) : Bool :=
  match (descG C (N1 ι) x).1 with
  | some b => b
  | none =>
    match findPair C (descG C (N1 ι) x).2 with
    | none => false
    | some (xa, v) => (descG C (N2 ι) (xa - (jumpK xa v : ℤ) • v)).1 == some true

end Alg

/-! ### Soundness -/

section Sound

variable [LinearOrder ι]

lemma firstPos_spec {x : ι → ℤ} {i : ι} (h : firstPos C x = some i) : 0 < pairC C x i := by
  have := List.find?_some h
  simpa using this

lemma firstPos_none {x : ι → ℤ} (h : firstPos C x = none) (i : ι) : ¬ 0 < pairC C x i := by
  have := List.find?_eq_none.1 h i (mem_ordL i)
  simpa using this

lemma isSimp_iff {x : ι → ℤ} : isSimp x = true ↔ ∃ i, x = UGFinite.e i := by simp [isSimp]

lemma descG_sound (h : SGCM C e) : ∀ (f : ℕ) (x : ι → ℤ), (descG C f x).1 = some true → IsRR C x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [descG] at hx
    split_ifs at hx with hs
    obtain ⟨i, rfl⟩ := isSimp_iff.1 hs
    exact IsRR.simple i
  | succ f ih =>
    intro x hx
    simp only [descG] at hx
    split_ifs at hx with hs
    · obtain ⟨i, rfl⟩ := isSimp_iff.1 hs
      exact IsRR.simple i
    · split at hx
      · simp at hx
      · rename_i i _
        have := IsRR.refl i (ih _ hx)
        rwa [rr_rr h] at this

/-- Consecutive states are related by simple reflections. -/
def Chain (C : Matrix ι ι ℤ) : List (ι → ℤ) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => (∃ i, y = rr C i x) ∧ Chain C (y :: rest)

lemma descG_head : ∀ (f : ℕ) (x : ι → ℤ), ∃ rest, (descG C f x).2 = x :: rest := by
  intro f
  induction f with
  | zero => intro x; exact ⟨[], rfl⟩
  | succ f ih =>
    intro x
    simp only [descG]
    split_ifs
    · exact ⟨[], rfl⟩
    · split
      · exact ⟨[], rfl⟩
      · exact ⟨_, rfl⟩

lemma descG_chain : ∀ (f : ℕ) (x : ι → ℤ), Chain C (descG C f x).2 := by
  intro f
  induction f with
  | zero => intro x; trivial
  | succ f ih =>
    intro x
    simp only [descG]
    split_ifs
    · trivial
    · split
      · trivial
      · rename_i i _
        obtain ⟨rest, hr⟩ := descG_head f (rr C i x)
        have := ih (rr C i x)
        rw [hr] at this ⊢
        simp only [Chain]
        exact ⟨⟨i, rfl⟩, this⟩

lemma Chain.tail' {x : ι → ℤ} {l : List (ι → ℤ)} (h : Chain C (x :: l)) : Chain C l := by
  match l, h with
  | [], _ => trivial
  | _ :: _, h => exact h.2

lemma Chain.word : ∀ {x : ι → ℤ} {l : List (ι → ℤ)}, Chain C (x :: l) → ∀ y ∈ l, ∃ w, rrW C w x = y := by
  intro x l
  induction l generalizing x with
  | nil => intro _ y hy; simp at hy
  | cons z l ih =>
    intro h y hy
    obtain ⟨⟨i, hi⟩, h'⟩ := h
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨[i], by rw [hi]; rfl⟩
    · obtain ⟨w, hw⟩ := ih h' y hy'
      exact ⟨w ++ [i], by rw [rrW_append, ← hw, hi]; rfl⟩

lemma findPair_spec : ∀ {l : List (ι → ℤ)} {xa v : ι → ℤ}, findPair C l = some (xa, v) →
    ∃ l1 rest xb, l = l1 ++ xa :: rest ∧ xb ∈ rest ∧ v = xa - xb ∧ isNull C v = true := by
  intro l
  induction l with
  | nil => intro xa v h; simp [findPair] at h
  | cons x l ih =>
    intro xa v h
    simp only [findPair] at h
    split at h
    · rename_i xb hxb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], l, xb, rfl, List.mem_of_find?_eq_some hxb, rfl, by simpa using List.find?_some hxb⟩
    · obtain ⟨l1, rest, xb, hl, hxb, hv, hn⟩ := ih h
      exact ⟨x :: l1, rest, xb, by rw [hl]; rfl, hxb, hv, hn⟩

lemma Chain.suffix : ∀ {l1 l2 : List (ι → ℤ)}, Chain C (l1 ++ l2) → Chain C l2 := by
  intro l1
  induction l1 with
  | nil => intro l2 h; exact h
  | cons x l1 ih => intro l2 h; exact ih (Chain.tail' h)

lemma rrW_null' {v : ι → ℤ} (hv : ∀ i, pairC C v i = 0) (l : List ι) : rrW C l v = v :=
  rrW_null hv l

/-- **Soundness of the terminal test.** -/
theorem termG_sound (h : SGCM C e) {x : ι → ℤ} (hx : termG C x = true) : IsRR C x := by
  unfold termG at hx
  split at hx
  · rename_i b hb
    subst hx
    exact descG_sound h _ x hb
  · split at hx
    · simp at hx
    · rename_i xa v hp
      obtain ⟨l1, rest, xb, hl, hxb, hv, hn⟩ := findPair_spec hp
      have hch := descG_chain (C := C) (N1 ι) x
      have hy := descG_sound h _ _ (by simpa using hx)
      have hnull : ∀ i, pairC C v i = 0 := by
        simp only [isNull, decide_eq_true_eq] at hn; exact hn.2
      -- `x_b` is reached from `x_a`
      have hch' : Chain C (xa :: rest) := by rw [hl] at hch; exact Chain.suffix hch
      obtain ⟨w, hw⟩ := Chain.word hch' xb hxb
      have hw' : rrW C w xa = xa - v := by rw [hw, hv]; abel
      have hxa : IsRR C xa := (jump_null hnull h hw' _).1 hy
      -- `x_a` is reached from `x`
      obtain ⟨rest0, h0⟩ := descG_head (C := C) (N1 ι) x
      rw [h0] at hch hl
      rcases l1 with _ | ⟨z, l1⟩
      · simp only [List.nil_append, List.cons.injEq] at hl
        rw [hl.1]; exact hxa
      · simp only [List.cons_append, List.cons.injEq] at hl
        obtain ⟨rfl, hl'⟩ := hl
        obtain ⟨w0, hw0⟩ := Chain.word hch xa (by rw [hl']; simp)
        exact IsRR.of_rrW h w0 (hw0 ▸ hxa)

end Sound

/-! ### Completeness -/

section Complete

variable [LinearOrder ι]

lemma GreedyDesc.ht_lt (h : SGCM C e) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ} (hg : GreedyDesc C x j T)
    (h0 : IsRR C (x 0)) (h00 : ∀ k, 0 ≤ x 0 k) : ∀ s t, s < t → t ≤ T → ht (x t) < ht (x s) := by
  intro s t hst htT
  induction t with
  | zero => omega
  | succ t ih =>
    have hr := hg.roots h h0 h00 t (by omega)
    obtain ⟨-, -, g3⟩ := desc_step h hr.1 hr.2.1 (hg.nsimple t (by omega) _) (hg.pos t (by omega))
    rw [hg.step t (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hst with h' | h'
    · linarith [ih h' (by omega)]
    · subst h'; exact g3

lemma GreedyDesc.ht_drop {δ : ι → ℤ} (hA : AffDataS C e δ) {x : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hg : GreedyDesc C x j T) (h0 : IsRR C (x 0)) (h00 : ∀ k, 0 ≤ x 0 k) :
    ∀ s d, s + d ≤ T → ht (x s) - ht (x (s + d)) ≤ 4 * d := by
  intro s d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hsd
    have hr := hg.roots hA.sgcm h0 h00 (s + d) (by omega)
    have h4 := pair_le4 hA hr.1 (j (s + d))
    have hstep : x (s + (d + 1)) = rr C (j (s + d)) (x (s + d)) := by
      rw [show s + (d + 1) = s + d + 1 by omega]; exact hg.step (s + d) (by omega)
    rw [hstep, ht_rr]
    have := ih (by omega)
    push_cast; linarith

lemma descG_greedy (h : SGCM C e) : ∀ (f : ℕ) (x : ι → ℤ), IsRR C x → (∀ k, 0 ≤ x k) →
    (descG C f x).1 = some true ∨ ((descG C f x).1 = none ∧ ∃ (xs : ℕ → ι → ℤ) (js : ℕ → ι),
      xs 0 = x ∧ GreedyDesc C xs js f ∧ (descG C f x).2 = (List.range (f + 1)).map xs) := by
  intro f
  induction f with
  | zero =>
    intro x hx hx0
    obtain ⟨-, i0, -⟩ := hx.exists_word
    simp only [descG]
    by_cases hs : isSimp x = true
    · left; rw [if_pos hs]
    · right
      refine ⟨by rw [if_neg hs], fun _ => x, fun _ => i0, rfl,
        ⟨fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega), fun t ht => absurd ht (by omega)⟩,
        by simp⟩
  | succ f ih =>
    intro x hx hx0
    simp only [descG]
    by_cases hs : isSimp x = true
    · left; rw [if_pos hs]
    rw [if_neg hs]
    have hns : ∀ i, x ≠ UGFinite.e i := fun i hi => hs (isSimp_iff.2 ⟨i, hi⟩)
    obtain ⟨k, hQ, -⟩ := hx.len h
    have hQpos : 0 < Q (DA C e) x x := by rw [hQ]; have := h.pos k; omega
    rcases hfp : firstPos C x with _ | i
    · exfalso
      obtain ⟨i, -, hpos⟩ := exists_pos_pair h hx0 hQpos
      exact firstPos_none hfp i hpos
    · have hpos := firstPos_spec hfp
      obtain ⟨hr, hr0, -⟩ := desc_step h hx hx0 (hns i) hpos
      simp only
      rcases ih (rr C i x) hr hr0 with h1 | ⟨hnone, xs, js, h0, hg, hl⟩
      · left; exact h1
      · right
        refine ⟨hnone, fun t => if t = 0 then x else xs (t - 1), fun t => if t = 0 then i else js (t - 1),
          by simp, ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
        · rcases t with _ | t
          · simp [← h0]
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
            exact hg.step t (by omega)
        · rcases t with _ | t
          · simpa using hpos
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
            exact hg.pos t (by omega)
        · rcases t with _ | t
          · simpa using hns
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
            exact hg.nsimple t (by omega)
        · rw [hl]
          conv_rhs => rw [List.range_succ_eq_map]
          simp [List.map_map, Function.comp_def]

lemma findPair_ne_none : ∀ (l : List (ι → ℤ)) (a b : ℕ) (hab : a < b) (hb : b < l.length),
    isNull C (l[a] - l[b]) = true → findPair C l ≠ none := by
  intro l
  induction l with
  | nil => intro a b _ hb; simp at hb
  | cons x l ih =>
    intro a b hab hb hn
    simp only [findPair]
    split
    · simp
    · rename_i hnone
      rcases a with _ | a
      · exfalso
        have hmem : l[b - 1]'(by simp at hb; omega) ∈ l := List.getElem_mem _
        have := List.find?_eq_none.1 hnone _ hmem
        simp only [List.getElem_cons_zero] at hn
        have e : (x :: l)[b] = l[b - 1]'(by simp at hb; omega) := by
          rcases b with _ | b
          · omega
          · simp
        rw [e] at hn
        exact this hn
      · rcases b with _ | b
        · omega
        · exact ih a b (by omega) (by simpa using hb) (by simpa using hn)

lemma findPair_spec' : ∀ {l : List (ι → ℤ)} {xa v : ι → ℤ}, findPair C l = some (xa, v) →
    ∃ a b, ∃ (hab : a < b) (hb : b < l.length), l[a] = xa ∧ v = xa - l[b] ∧ isNull C v = true := by
  intro l
  induction l with
  | nil => intro xa v h; simp [findPair] at h
  | cons x l ih =>
    intro xa v h
    simp only [findPair] at h
    split at h
    · rename_i xb hxb
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨m, hm, hmx⟩ := List.mem_iff_getElem.1 (List.mem_of_find?_eq_some hxb)
      refine ⟨0, m + 1, by omega, by simp; omega, rfl, by simp [hmx], by simpa using List.find?_some hxb⟩
    · obtain ⟨a, b, hab, hb, h1, h2, h3⟩ := ih h
      exact ⟨a + 1, b + 1, by omega, by simp; omega, by simpa using h1, by simpa using h2, h3⟩

lemma Q_null {v : ι → ℤ} (hv : ∀ i, pairC C v i = 0) : Q (DA C e) v v = 0 := by
  rw [Q_e_mul]
  exact Finset.sum_eq_zero fun i _ => by
    have := hv i; simp only [pairC] at this; rw [this]; ring

/-- **Completeness of the terminal test** on a positive semidefinite connected GCM. -/
theorem termG_complete (h : SGCM C e) (hpsd : ∀ z : ι → ℤ, 0 ≤ Q (DA C e) z z) (hconn : ConnS C)
    {x : ι → ℤ} (hx : IsRR C x) (hx0 : ∀ k, 0 ≤ x k) : termG C x = true := by
  obtain ⟨-, i0, -⟩ := hx.exists_word
  have hN1 : (Fintype.card ι + 1) ^ 8 < N1 ι := by
    unfold N1
    have : (Fintype.card ι + 1) ^ 8 ≤ (Fintype.card ι + 1) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hpd : PosDefZ (DA C e)
  · rcases descG_greedy h (N1 ι) x hx hx0 with h1 | ⟨-, xs, js, h0, hg, -⟩
    · unfold termG; rw [h1]
    · have := descent_lengthS h hpd hg (h0 ▸ hx) (h0 ▸ hx0)
      omega
  -- affine type
  obtain ⟨z, hz0, hzQ⟩ : ∃ z : ι → ℤ, z ≠ 0 ∧ Q (DA C e) z z = 0 := by
    unfold PosDefZ at hpd; push Not at hpd
    obtain ⟨z, hz, hle⟩ := hpd
    exact ⟨z, hz, le_antisymm hle (hpsd z)⟩
  obtain ⟨δ, hδpos, hδnull⟩ := exists_null h hpsd hconn hz0 hzQ
  obtain ⟨δ0, c, hA, hc⟩ := (AffDataS.of_connected h hpsd hconn hδpos hδnull).primitive i0
  rcases descG_greedy h (N1 ι) x hx hx0 with h1 | ⟨hnone, xs, js, h0, hg, hl⟩
  · unfold termG; rw [h1]
  have hx0' : IsRR C (xs 0) := h0 ▸ hx
  have hx00 : ∀ k, 0 ≤ xs 0 k := h0 ▸ hx0
  -- a class repeat, hence a null pair
  obtain ⟨a, b, hab, hb, k, hk1, -, hxb, -⟩ := class_repeat hA hc hg hx0' hx00 (by unfold N1; omega)
  have hlen : ((descG C (N1 ι) x).2).length = N1 ι + 1 := by rw [hl]; simp
  have hne : findPair C (descG C (N1 ι) x).2 ≠ none := by
    refine findPair_ne_none (descG C (N1 ι) x).2 a b hab (by rw [hlen]; unfold N1; omega) ?_
    simp only [hl, List.getElem_map, List.getElem_range, isNull, decide_eq_true_eq]
    refine ⟨fun h' => ?_, fun i => ?_⟩
    · have := congr_fun h' i0
      rw [hxb] at this
      simp only [Pi.sub_apply, sub_sub_cancel, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      have := hA.pos i0
      have : (k : ℤ) * δ0 i0 > 0 := mul_pos (by omega) this
      linarith
    · rw [hxb]
      simp only [pairC, Pi.sub_apply, sub_sub_cancel, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ j, C i j * (k * δ0 j)) = k * ∑ j, C i j * δ0 j by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hA.null i, mul_zero]
  obtain ⟨⟨xa, v⟩, hfp⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨a', b', hab', hb', hxa, hv, hn⟩ := findPair_spec' hfp
  rw [hlen] at hb'
  have hxa' : xa = xs a' := by rw [← hxa]; simp [hl]
  have hxb' : (descG C (N1 ι) x).2[b'] = xs b' := by simp [hl]
  rw [hxb'] at hv
  have hra := hg.roots h hx0' hx00 a' (by omega)
  have hrb := hg.roots h hx0' hx00 b' (by omega)
  have hnull : ∀ i, pairC C v i = 0 := by
    simp only [isNull, decide_eq_true_eq] at hn; exact hn.2
  have hvne : v ≠ 0 := by simp only [isNull, decide_eq_true_eq] at hn; exact hn.1
  -- `v` is a positive multiple of `δ0`, and `v ≤ 4 N1 δ0`
  have hhtv : 0 < ht v := by
    have := hg.ht_lt h hx0' hx00 a' b' hab' (by omega)
    rw [hv, hxa']; simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
    simp only [ht] at this; linarith
  have hhtv4 : ht v ≤ 4 * N1 ι := by
    have := hg.ht_drop hA hx0' hx00 a' (b' - a') (by omega)
    rw [show a' + (b' - a') = b' by omega] at this
    rw [hv, hxa']; simp only [ht, Pi.sub_apply, Finset.sum_sub_distrib]
    simp only [ht] at this
    have : ((b' - a' : ℕ) : ℤ) ≤ N1 ι := by omega
    push_cast at this ⊢; nlinarith
  obtain ⟨α, β, hα, hαβ⟩ := ker_rat hA (Q_null hnull)
  have hhtd : 0 < ht δ0 := Finset.sum_pos (fun i _ => hA.pos i) ⟨i0, Finset.mem_univ _⟩
  have hcoord : ∀ i, v i * ht δ0 = ht v * δ0 i := by
    intro i
    have h1 := congr_fun hαβ i
    have h2 : α * ht v = β * ht δ0 := by
      have := congr_arg (fun w : ι → ℤ => ∑ j, w j) hαβ
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at this
      exact this
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    apply mul_left_cancel₀ hα
    calc α * (v i * ht δ0) = (α * v i) * ht δ0 := by ring
      _ = (β * δ0 i) * ht δ0 := by rw [h1]
      _ = (β * ht δ0) * δ0 i := by ring
      _ = α * (ht v * δ0 i) := by rw [← h2]; ring
  have hvpos : ∀ i, 0 < v i := by
    intro i
    have := hcoord i
    have hd := hA.pos i
    by_contra hc'; push Not at hc'
    have : v i * ht δ0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc' hhtd.le
    nlinarith
  have hvbox : ∀ i, v i ≤ (4 * N1 ι : ℕ) * δ0 i := by
    intro i
    have := hcoord i
    have hd := hA.pos i
    have h1 : v i ≤ ht v * δ0 i := by
      calc v i ≤ v i * ht δ0 := le_mul_of_one_le_right (hvpos i).le hhtd
        _ = ht v * δ0 i := this
    have h2 : ht v * δ0 i ≤ (4 * N1 ι : ℤ) * δ0 i := mul_le_mul_of_nonneg_right hhtv4 hd.le
    push_cast
    linarith
  -- the jump
  set L := (ordL : List ι).filterMap fun i => if 0 < v i then some (xa i / v i) else none with hL
  have hLmem : ∀ i, xa i / v i ∈ L := by
    intro i
    rw [hL, List.mem_filterMap]
    exact ⟨i, mem_ordL i, by rw [if_pos (hvpos i)]⟩
  have hLne : L ≠ [] := fun h' => by have := hLmem i0; rw [h'] at this; simp at this
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (List.isSome_min?_of_ne_nil hLne)
  obtain ⟨hmL, hmle⟩ := List.min?_eq_some_iff.1 hm
  have hxa0 : ∀ i, 0 ≤ xa i := by rw [hxa']; exact hra.2.1
  have hm0 : 0 ≤ m := by
    rw [hL, List.mem_filterMap] at hmL
    obtain ⟨i, -, hi⟩ := hmL
    rw [if_pos (by by_contra h'; rw [if_neg h'] at hi; simp at hi)] at hi
    simp only [Option.some.injEq] at hi
    rw [← hi]; exact Int.ediv_nonneg (hxa0 i) (hvpos i).le
  have hj : (jumpK xa v : ℤ) = m := by
    unfold jumpK; rw [← hL, hm]; simp [hm0]
  have hjle : ∀ i, m * v i ≤ xa i := fun i =>
    (mul_le_mul_of_nonneg_right (hmle _ (hLmem i)) (hvpos i).le).trans (Int.ediv_mul_le _ (hvpos i).ne')
  obtain ⟨i1, hi1⟩ : ∃ i1, m = xa i1 / v i1 := by
    rw [hL, List.mem_filterMap] at hmL
    obtain ⟨i, -, hi⟩ := hmL
    rw [if_pos (by by_contra h'; rw [if_neg h'] at hi; simp at hi)] at hi
    simp only [Option.some.injEq] at hi
    exact ⟨i, hi.symm⟩
  have hlt1 : xa i1 < (m + 1) * v i1 := by
    rw [hi1]; exact Int.lt_ediv_add_one_mul_self _ (hvpos i1)
  set y := xa - (jumpK xa v : ℤ) • v with hy
  -- `x_b` is reached from `x_a` by a word
  obtain ⟨w, hw⟩ := hg.word a' (b' - a') (by omega)
  rw [show a' + (b' - a') = b' by omega] at hw
  have hw' : rrW C w xa = xa - v := by rw [hxa', hw, hv, hxa']; abel
  have hya : IsRR C y := by
    rw [hy]; exact (jump_null hnull h hw' _).2 (hxa' ▸ hra.1)
  have hy1 : IsRR C (y - v) := by
    have := (jump_null hnull h hw' (jumpK xa v + 1)).2 (hxa' ▸ hra.1)
    rw [hy]; convert this using 1; push_cast; module
  have hy0 : ∀ i, 0 ≤ y i := by
    intro i; rw [hy]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj]; linarith [hjle i]
  have hyv : ∀ i, y i ≤ v i := by
    rcases hy1.sign h with h' | h'
    · exfalso
      have := h' i1
      simp only [hy, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hj] at this
      nlinarith
    · intro i; have := h' i; simp only [Pi.sub_apply] at this; linarith
  -- the second descent
  have hfin : (descG C (N2 ι) y).1 = some true := by
    rcases descG_greedy h (N2 ι) y hya hy0 with h1 | ⟨-, ys, js', hys0, hg', -⟩
    · exact h1
    · exfalso
      have := descent_length_box hA hc (4 * N1 ι) hg' (hys0 ▸ hya) (hys0 ▸ hy0)
        (fun i => by rw [hys0]; exact (hyv i).trans (hvbox i))
      unfold N2 at this; omega
  unfold termG
  rw [hnone]
  simp only
  rw [hfp]
  simp only
  rw [← hy, hfin]; rfl

end Complete

end SkewUG

end QuiverMutation
