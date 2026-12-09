import QuiverMutation.FPSTConj2.PosIso
import QuiverMutation.FPSTConj2.Delta

/-!
# The transposed-torus strand reduction

astraprover's positive strand reduction (`docs/prover-prompts-2026-12-08/P2-TRANSPOSED-TORUS.md`): for `a ≥ b ≥ 1`
the positive braid `(σ_{a-1} ⋯ σ_1)^b` on `a` strands is positive-isotopic (FPST Def. 13.1: braid relations,
cyclic shifts, positive Markov moves) to `(σ_1 ⋯ σ_{b-1})^a` on `b` strands.

Notation: `F_p = σ_{p-1} ⋯ σ_1` (`dseg 1 (p-1)`), `D_p = σ_1 ⋯ σ_{p-1}` (`aseg 1 (p-1)`),
`A(s, t) = σ_s ⋯ σ_t` (`aseg s (t-s+1)`), `x^t` = `wpow x t`.

* `ident1`: `F_p^m = A(p-m, p-1) F_{p-1}^m` in `B⁺` for `1 ≤ m < p` (identity (1)).
* `strand_reduce`: `C_p^t F_p^b ~ C_{p-1}^{t+1} F_{p-1}^b` with `C_p = A(p-b+1, p-1)` (identity (1), the shift identity
  `σ_j A(s,t) = A(s,t) σ_{j-1}`, and one inverse positive Markov move), iterated down to `p = b`.
* `fd_pow`: `F_p^p = D_p^p` in `B⁺`.
* `torus_posIso`: `(a, F_a^b) ~ (b, D_b^a)` for `1 ≤ b ≤ a`.
* `coxEq_of_perm`: every Coxeter word (a permutation `x` of `1, …, n`) satisfies `(k, x^t) ~ (k, F_{n+1}^t)` by
  commutations and cyclic shifts only.
* **`torus_posIso_perm`**: for all `a, b ≥ 1` and Coxeter words `x` of `B_a`, `y` of `B_b`:
  `(a, x^b) ~ (b, y^a)`; in particular **`torus_transpose`**: `(a, D_a^b) ~ (b, D_b^a)`.
-/

namespace QuiverMutation.FPSTConj

/-! ### Reversal and shifting of braid words -/

lemma BRel.reverse {u v : List ℕ} (h : BRel u v) : BRel u.reverse v.reverse := by
  cases h with
  | @comm u v i j h =>
    simpa using BRel.comm v.reverse u.reverse (i := j) (j := i) (by unfold Far at *; omega)
  | braid u v i => simpa using BRel.braid v.reverse u.reverse i

lemma BRel.map_add {u v : List ℕ} (h : BRel u v) (c : ℕ) : BRel (u.map (· + c)) (v.map (· + c)) := by
  cases h with
  | @comm u v i j h =>
    simpa using BRel.comm (u.map (· + c)) (v.map (· + c)) (i := i + c) (j := j + c) (by unfold Far at *; omega)
  | braid u v i =>
    have := BRel.braid (u.map (· + c)) (v.map (· + c)) (i + c)
    rw [show i + c + 1 = i + 1 + c by omega] at this
    simpa using this

namespace BraidEq

theorem reverse {u v : List ℕ} (h : BraidEq u v) : BraidEq u.reverse v.reverse := by
  induction h with
  | rel x y h => exact of_rel h.reverse
  | refl x => exact refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

theorem map_add {u v : List ℕ} (h : BraidEq u v) (c : ℕ) : BraidEq (u.map (· + c)) (v.map (· + c)) := by
  induction h with
  | rel x y h => exact of_rel (h.map_add c)
  | refl x => exact refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end BraidEq

/-! ### Ascending runs and powers -/

/-- The ascending run `[lo, lo + 1, …, lo + len - 1]`. -/
def aseg (lo len : ℕ) : List ℕ := (List.range len).map (lo + ·)

lemma aseg_reverse (lo len : ℕ) : (aseg lo len).reverse = dseg lo len := rfl

lemma dseg_reverse (lo len : ℕ) : (dseg lo len).reverse = aseg lo len := by simp [dseg, aseg]

lemma mem_aseg {lo len x : ℕ} : x ∈ aseg lo len ↔ lo ≤ x ∧ x < lo + len := by
  rw [← List.mem_reverse, aseg_reverse, mem_dseg]

lemma aseg_succ (lo len : ℕ) : aseg lo (len + 1) = aseg lo len ++ [lo + len] := by
  simp [aseg, List.range_succ]

lemma aseg_succ' (lo len : ℕ) : aseg lo (len + 1) = lo :: aseg (lo + 1) len := by
  simp only [aseg, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 2
  funext x; simp only [Function.comp]; omega

lemma dseg_succ (lo len : ℕ) : dseg lo (len + 1) = (lo + len) :: dseg lo len := by
  rw [← aseg_reverse, aseg_succ]; simp [aseg_reverse]

lemma dseg_map_add (lo len c : ℕ) : (dseg lo len).map (· + c) = dseg (lo + c) len := by
  simp only [dseg, List.map_reverse, List.map_map]
  congr 2
  funext x; simp only [Function.comp]; omega

lemma aseg_map_sub (lo len : ℕ) : (aseg (lo + 1) len).map (· - 1) = aseg lo len := by
  simp only [aseg, List.map_map]
  congr 1
  funext x; simp only [Function.comp]; omega

lemma aseg_perm (lo len : ℕ) : (aseg lo len).Perm (dseg lo len) := by
  rw [← aseg_reverse]; exact (List.reverse_perm _).symm

/-- The power `x^t = x x ⋯ x` of a word. -/
def wpow (x : List ℕ) : ℕ → List ℕ
  | 0 => []
  | t + 1 => wpow x t ++ x

@[simp] lemma wpow_zero (x : List ℕ) : wpow x 0 = [] := rfl

lemma wpow_succ (x : List ℕ) (t : ℕ) : wpow x (t + 1) = wpow x t ++ x := rfl

lemma wpow_succ' (x : List ℕ) (t : ℕ) : wpow x (t + 1) = x ++ wpow x t := by
  induction t with
  | zero => simp [wpow]
  | succ t ih => show wpow x (t + 1) ++ x = x ++ (wpow x t ++ x); rw [ih, List.append_assoc]

lemma wpow_add (x : List ℕ) (s t : ℕ) : wpow x (s + t) = wpow x s ++ wpow x t := by
  induction t with
  | zero => simp
  | succ t ih => rw [← Nat.add_assoc, wpow_succ, ih, wpow_succ, List.append_assoc]

lemma mem_wpow {x : List ℕ} {t y : ℕ} (h : y ∈ wpow x t) : y ∈ x := by
  induction t with
  | zero => simp at h
  | succ t ih =>
    rw [wpow_succ, List.mem_append] at h
    rcases h with h | h
    · exact ih h
    · exact h

lemma map_wpow (f : ℕ → ℕ) (x : List ℕ) (t : ℕ) : (wpow x t).map f = wpow (x.map f) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wpow_succ, List.map_append, ih, wpow_succ]

lemma reverse_wpow (x : List ℕ) (t : ℕ) : (wpow x t).reverse = wpow x.reverse t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [wpow_succ, List.reverse_append, ih, ← wpow_succ']

lemma wpow_append_succ (u v : List ℕ) (t : ℕ) : wpow (u ++ v) (t + 1) = u ++ (wpow (v ++ u) t ++ v) := by
  induction t with
  | zero => simp [wpow]
  | succ t ih => rw [wpow_succ, ih, wpow_succ]; simp [List.append_assoc]

theorem BraidEq.wpow {x y : List ℕ} (h : BraidEq x y) (t : ℕ) :
    BraidEq (QuiverMutation.FPSTConj.wpow x t) (QuiverMutation.FPSTConj.wpow y t) := by
  induction t with
  | zero => exact BraidEq.refl _
  | succ t ih => exact BraidEq.append ih h

/-! ### The shift identity -/

/-- `σ_{lo+len-1} ⋯ σ_{lo} · σ_x = σ_{x-1} · σ_{lo+len-1} ⋯ σ_{lo}` for `lo < x < lo + len`. -/
lemma push_one_lo {lo len x : ℕ} (h0 : 1 ≤ lo) (h1 : lo + 1 ≤ x) (h2 : x + 1 ≤ lo + len) :
    BraidEq (dseg lo len ++ [x]) ((x - 1) :: dseg lo len) := by
  have h := (push_one (n := len) (x := x + 1 - lo) (by omega) (by omega)).map_add (lo - 1)
  simp only [List.map_append, List.map_cons, List.map_nil, dseg_map_add] at h
  rw [show 1 + (lo - 1) = lo by omega, show x + 1 - lo + (lo - 1) = x by omega,
    show x + 1 - lo - 1 + (lo - 1) = x - 1 by omega] at h
  exact h

/-- **Shift identity**: `σ_x A(lo, lo+len-1) = A(lo, lo+len-1) σ_{x-1}` for `lo < x < lo + len`. -/
lemma apush_one {lo len x : ℕ} (h0 : 1 ≤ lo) (h1 : lo + 1 ≤ x) (h2 : x + 1 ≤ lo + len) :
    BraidEq (x :: aseg lo len) (aseg lo len ++ [x - 1]) := by
  have h := (push_one_lo h0 h1 h2).reverse
  simpa [dseg_reverse] using h

/-- Block version of the shift identity. -/
lemma apush {lo len : ℕ} (h0 : 1 ≤ lo) (L : List ℕ) (hL : ∀ x ∈ L, lo + 1 ≤ x ∧ x + 1 ≤ lo + len) :
    BraidEq (L ++ aseg lo len) (aseg lo len ++ L.map (· - 1)) := by
  induction L with
  | nil => simpa using BraidEq.refl _
  | cons x L ih =>
    have hx := hL x (by simp)
    have h1 := BraidEq.cons x (ih (fun y hy => hL y (by simp [hy])))
    have h2 := BraidEq.ctx (apush_one h0 hx.1 hx.2) [] (L.map (· - 1))
    simp only [List.nil_append, List.append_assoc, List.cons_append] at h1 h2
    simpa using h1.trans h2

/-! ### Identity (1) -/

/-- Pushing `σ_x` leftwards through `F_{n+1}^m`. -/
lemma pushpow {n : ℕ} : ∀ (m x : ℕ), x ≤ n → m + 1 ≤ x →
    BraidEq (wpow (dseg 1 n) m ++ [x]) ((x - m) :: wpow (dseg 1 n) m) := by
  intro m
  induction m with
  | zero => intro x _ _; simpa using BraidEq.refl _
  | succ m ih =>
    intro x hx hm
    have h1 := BraidEq.ctx (push_one (n := n) (x := x) (by omega) hx) (wpow (dseg 1 n) m) []
    have h2 := BraidEq.ctx (ih (x - 1) (by omega) (by omega)) [] (dseg 1 n)
    rw [show x - 1 - m = x - (m + 1) by omega] at h2
    simp only [List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
      at h1 h2
    rw [wpow_succ, List.append_assoc]
    exact h1.trans h2

/-- **Identity (1)**: `F_{n+1}^m = A(n+1-m, n) · F_n^m` in `B⁺` for `1 ≤ m ≤ n`. -/
theorem ident1 {n : ℕ} : ∀ m, 1 ≤ m → m ≤ n →
    BraidEq (wpow (dseg 1 n) m) (aseg (n + 1 - m) m ++ wpow (dseg 1 (n - 1)) m) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hm
    have hF : dseg 1 n = n :: dseg 1 (n - 1) := by
      have := dseg_succ 1 (n - 1)
      rw [show n - 1 + 1 = n by omega, show 1 + (n - 1) = n by omega] at this
      exact this
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · rw [show n + 1 - (0 + 1) = n by omega]
      exact BraidEq.of_eq (by simp [wpow, aseg, hF])
    · have h1 := BraidEq.ctx (pushpow m n le_rfl (by omega)) [] (dseg 1 (n - 1))
      have h2 := BraidEq.cons (n - m) (BraidEq.ctx (ih hm0 (by omega)) [] (dseg 1 (n - 1)))
      simp only [List.nil_append, List.append_assoc, List.cons_append]
        at h1 h2
      have e : wpow (dseg 1 n) (m + 1) = wpow (dseg 1 n) m ++ n :: dseg 1 (n - 1) := by rw [wpow_succ, ← hF]
      rw [e, show n + 1 - (m + 1) = n - m by omega, aseg_succ',
        show n - m + 1 = n + 1 - m by omega, wpow_succ]
      simp only [List.cons_append]
      exact h1.trans h2

/-! ### Positive isotopy helpers -/

namespace PosIso

theorem refl (a : ℕ × List ℕ) : PosIso a a := Relation.EqvGen.refl a

theorem symm {a b : ℕ × List ℕ} (h : PosIso a b) : PosIso b a := Relation.EqvGen.symm _ _ h

theorem trans {a b c : ℕ × List ℕ} (h1 : PosIso a b) (h2 : PosIso b c) : PosIso a c :=
  Relation.EqvGen.trans _ _ _ h1 h2

theorem of_eq {a b : ℕ × List ℕ} (h : a = b) : PosIso a b := h ▸ refl a

theorem of_braidEq (k : ℕ) {u v : List ℕ} (h : BraidEq u v) : PosIso (k, u) (k, v) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (PIStep.braid k h)
  | refl x => exact refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Cyclic rotation `u v ↦ v u` (iterated cyclic shifts). -/
theorem rotate (k : ℕ) (u v : List ℕ) : PosIso (k, u ++ v) (k, v ++ u) := by
  induction u generalizing v with
  | nil => simpa using refl _
  | cons x u ih =>
    have h1 : PosIso (k, u ++ (v ++ [x])) (k, x :: u ++ v) := by
      have := Relation.EqvGen.rel _ _ (PIStep.cyclic k (u ++ v) x)
      simpa using this
    have h2 := ih (v ++ [x])
    simpa using h1.symm.trans h2

/-- An inverse positive Markov move: delete the unique top letter `σ_k` of a word on `k + 1` strands. -/
theorem markov (k : ℕ) (u v : List ℕ) (hk : 1 ≤ k) (h : ∀ x ∈ u ++ v, 1 ≤ x ∧ x + 1 ≤ k) :
    PosIso (k + 1, u ++ [k] ++ v) (k, u ++ v) :=
  (Relation.EqvGen.rel _ _ (PIStep.markov k u v hk h)).symm

end PosIso

/-! ### The strand reduction -/

/-- **Main iteration** (astraprover). Write `p = b + d` and `C_p = A(p-b+1, p-1)`. Then
`(p, C_p^t F_p^b) ~ (b, D_b^{t+d} F_b^b)`: at each step identity (1) gives `C_p^t A(p-b, p-1) F_{p-1}^b`, the
shift identity gives `A(p-b, p-1) C_{p-1}^t F_{p-1}^b`, in which `σ_{p-1}` occurs once; an inverse positive Markov
move leaves `C_{p-1}^{t+1} F_{p-1}^b` on `p - 1` strands. -/
theorem strand_reduce (b : ℕ) (hb : 1 ≤ b) : ∀ d t : ℕ,
    PosIso (b + d, wpow (aseg (d + 1) (b - 1)) t ++ wpow (dseg 1 (b + d - 1)) b)
      (b, wpow (aseg 1 (b - 1)) (t + d) ++ wpow (dseg 1 (b - 1)) b) := by
  intro d
  induction d with
  | zero => intro t; exact PosIso.refl _
  | succ d ih =>
    intro t
    -- identity (1) with `n = b + d`, `m = b`
    have h1 := ident1 (n := b + d) b hb (by omega)
    rw [show b + d + 1 - b = d + 1 by omega] at h1
    -- the shift identity
    have hL : ∀ x ∈ wpow (aseg (d + 2) (b - 1)) t, d + 1 + 1 ≤ x ∧ x + 1 ≤ d + 1 + b := by
      intro x hx; have := mem_aseg.1 (mem_wpow hx); omega
    have h2 := apush (lo := d + 1) (len := b) (by omega) _ hL
    rw [map_wpow, show d + 2 = d + 1 + 1 by omega, aseg_map_sub] at h2
    have hA : aseg (d + 1) b = aseg (d + 1) (b - 1) ++ [b + d] := by
      have := aseg_succ (d + 1) (b - 1)
      rw [show b - 1 + 1 = b by omega, show d + 1 + (b - 1) = b + d by omega] at this
      exact this
    rw [hA] at h1 h2
    have e1 := BraidEq.ctx h1 (wpow (aseg (d + 1 + 1) (b - 1)) t) []
    have e2 := BraidEq.ctx h2 [] (wpow (dseg 1 (b + d - 1)) b)
    simp only [List.append_nil, List.nil_append, List.append_assoc] at e1 e2
    have step1 : PosIso (b + (d + 1), wpow (aseg (d + 1 + 1) (b - 1)) t ++ wpow (dseg 1 (b + (d + 1) - 1)) b)
        (b + d + 1, aseg (d + 1) (b - 1) ++ [b + d] ++
          (wpow (aseg (d + 1) (b - 1)) t ++ wpow (dseg 1 (b + d - 1)) b)) := by
      rw [show b + (d + 1) - 1 = b + d by omega, show b + (d + 1) = b + d + 1 by omega]
      refine PosIso.of_braidEq _ ((e1.trans e2).trans (BraidEq.of_eq ?_))
      simp only [List.append_assoc, List.cons_append]
    have step2 := PosIso.markov (b + d) (aseg (d + 1) (b - 1))
      (wpow (aseg (d + 1) (b - 1)) t ++ wpow (dseg 1 (b + d - 1)) b) (by omega) (by
        intro x hx
        simp only [List.mem_append] at hx
        rcases hx with hx | hx | hx
        · have := mem_aseg.1 hx; omega
        · have := mem_aseg.1 (mem_wpow hx); omega
        · have := mem_dseg.1 (mem_wpow hx); omega)
    have step3 := ih (t + 1)
    rw [show t + 1 + d = t + (d + 1) by omega, wpow_succ'] at step3
    refine step1.trans (step2.trans (PosIso.of_eq ?_ |>.trans step3))
    simp only [List.append_assoc]

/-- **`F_p^p = D_p^p`** in the positive braid monoid (`p = n + 1`): induction via identity (1) at `m = p - 1` and
its reversal `D_p^{p-1} = D_{p-1}^{p-1} F_p`. -/
theorem fd_pow : ∀ n : ℕ, BraidEq (wpow (dseg 1 n) (n + 1)) (wpow (aseg 1 n) (n + 1)) := by
  intro n
  induction n with
  | zero => exact BraidEq.of_eq (by simp [wpow, dseg, aseg])
  | succ n ih =>
    have h1 := ident1 (n := n + 1) (n + 1) (by omega) le_rfl
    rw [show n + 1 + 1 - (n + 1) = 1 by omega, show n + 1 - 1 = n by omega] at h1
    have h2 := h1.reverse
    rw [reverse_wpow, dseg_reverse, List.reverse_append, reverse_wpow, dseg_reverse, aseg_reverse] at h2
    -- h2 : D_{n+2}^{n+1} = D_{n+1}^{n+1} F_{n+2}
    have e1 := BraidEq.ctx h1 [] (dseg 1 (n + 1))
    have e2 := BraidEq.ctx ih (aseg 1 (n + 1)) (dseg 1 (n + 1))
    have e3 := BraidEq.ctx h2.symm (aseg 1 (n + 1)) []
    simp only [List.append_nil, List.nil_append, List.append_assoc] at e1 e2 e3
    rw [wpow_succ, wpow_succ' (aseg 1 (n + 1)) (n + 1)]
    exact e1.trans (e2.trans e3)

/-- **Strand reduction** (astraprover, `P2-TRANSPOSED-TORUS.md`): for `1 ≤ b ≤ a`, the positive braid
`(σ_{a-1} ⋯ σ_1)^b` on `a` strands is positive-isotopic (FPST Def. 13.1) to `(σ_1 ⋯ σ_{b-1})^a` on `b` strands. -/
theorem torus_posIso (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) :
    PosIso (a, wpow (dseg 1 (a - 1)) b) (b, wpow (aseg 1 (b - 1)) a) := by
  have h := strand_reduce b hb (a - b) 0
  rw [show b + (a - b) = a by omega, show a - b + 1 = a - b + 1 from rfl, wpow_zero, List.nil_append,
    Nat.zero_add] at h
  have hF := BraidEq.ctx (fd_pow (b - 1)) (wpow (aseg 1 (b - 1)) (a - b)) []
  rw [show b - 1 + 1 = b by omega, List.append_nil, List.append_nil, ← wpow_add,
    show a - b + b = a by omega] at hF
  exact h.trans (PosIso.of_braidEq b hF)

/-! ### Coxeter words -/

/-- Two words are *Coxeter-equivalent* if all their powers are positive-isotopic on any number of strands by braid
relations and cyclic shifts. -/
def CoxEq (x y : List ℕ) : Prop := ∀ k t : ℕ, PosIso (k, wpow x t) (k, wpow y t)

namespace CoxEq

theorem refl (x : List ℕ) : CoxEq x x := fun _ _ => PosIso.refl _

theorem symm {x y : List ℕ} (h : CoxEq x y) : CoxEq y x := fun k t => (h k t).symm

theorem trans {x y z : List ℕ} (h1 : CoxEq x y) (h2 : CoxEq y z) : CoxEq x z :=
  fun k t => (h1 k t).trans (h2 k t)

theorem of_braidEq {x y : List ℕ} (h : BraidEq x y) : CoxEq x y :=
  fun k t => PosIso.of_braidEq k (h.wpow t)

/-- `(u v)^t ~ (v u)^t`: move the initial `u` to the end. -/
theorem rotate (u v : List ℕ) : CoxEq (u ++ v) (v ++ u) := by
  intro k t
  cases t with
  | zero => exact PosIso.refl _
  | succ t =>
    rw [wpow_append_succ, wpow_succ]
    simpa [List.append_assoc] using PosIso.rotate k u (wpow (v ++ u) t ++ v)

end CoxEq

/-- Every word `w` that is a permutation of `1, …, j`, preceded by a prefix `p` of letters `> j`, is
Coxeter-equivalent to `p F_{j+1}` (induction on `j`: commute the letters before `j` past `p`, rotate them to the
end, and absorb `j` into the prefix). -/
theorem coxEq_of_perm_aux : ∀ (j : ℕ) (p w : List ℕ), (∀ y ∈ p, j + 1 ≤ y) → w.Perm (dseg 1 j) →
    CoxEq (p ++ w) (p ++ dseg 1 j) := by
  intro j
  induction j with
  | zero =>
    intro p w _ hw
    rw [show dseg 1 0 = [] from rfl, List.perm_nil] at hw
    subst hw; exact CoxEq.refl _
  | succ j ih =>
    intro p w hp hw
    have hd : dseg 1 (j + 1) = (j + 1) :: dseg 1 j := by rw [dseg_succ, Nat.add_comm]
    rw [hd] at hw
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (hw.symm.subset (List.mem_cons_self ..))
    have huv : (u ++ v).Perm (dseg 1 j) := (List.perm_middle.symm.trans hw).cons_inv
    have hu : ∀ x ∈ u, x + 2 ≤ j + 2 := fun x hx => by
      have := mem_dseg.1 (huv.subset (List.mem_append_left _ hx)); omega
    -- commute `u` to the front
    have c1 : BraidEq (p ++ u) (u ++ p) := BraidEq.comm_block _ _ (by
      intro y hy x hx; have := hp y hy; have := hu x hx; unfold Far; omega)
    have s1 : CoxEq (p ++ (u ++ (j + 1) :: v)) (u ++ (p ++ (j + 1) :: v)) := by
      have := BraidEq.ctx c1 [] ((j + 1) :: v)
      simp only [List.nil_append, List.append_assoc] at this
      exact CoxEq.of_braidEq this
    have s2 := CoxEq.rotate u (p ++ (j + 1) :: v)
    have s3 := ih (p ++ [j + 1]) (v ++ u) (by
      intro y hy; simp only [List.mem_append, List.mem_singleton] at hy
      rcases hy with hy | rfl
      · have := hp y hy; omega
      · omega) (List.perm_append_comm.trans huv)
    rw [hd]
    refine s1.trans (s2.trans ?_)
    simpa [List.append_assoc] using s3

/-- **Coxeter words** (astraprover): every permutation `x` of `σ_1, …, σ_n` is Coxeter-equivalent to
`F_{n+1} = σ_n ⋯ σ_1` (commutations and cyclic shifts of powers; source–sink flips). -/
theorem coxEq_of_perm {n : ℕ} {x : List ℕ} (hx : x.Perm (dseg 1 n)) : CoxEq x (dseg 1 n) :=
  coxEq_of_perm_aux n [] x (by simp) hx

/-- **Transposed torus braids** (astraprover's strand reduction, all Coxeter forms): for all `a, b ≥ 1`, any
Coxeter word `x` of `B_a` (a permutation of `σ_1, …, σ_{a-1}`) and any Coxeter word `y` of `B_b`, the braid `x^b`
on `a` strands is positive-isotopic (FPST Def. 13.1) to `y^a` on `b` strands. No coprimality is needed. -/
theorem torus_posIso_perm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x y : List ℕ} (hx : x.Perm (dseg 1 (a - 1)))
    (hy : y.Perm (dseg 1 (b - 1))) : PosIso (a, wpow x b) (b, wpow y a) := by
  have key : ∀ a b : ℕ, 1 ≤ b → b ≤ a → ∀ x y : List ℕ, x.Perm (dseg 1 (a - 1)) → y.Perm (dseg 1 (b - 1)) →
      PosIso (a, wpow x b) (b, wpow y a) := by
    intro a b hb hab x y hx hy
    exact ((coxEq_of_perm hx) a b).trans ((torus_posIso a b hb hab).trans
      ((coxEq_of_perm (aseg_perm 1 (b - 1))).trans (coxEq_of_perm hy).symm b a))
  rcases le_total b a with h | h
  · exact key a b hb h x y hx hy
  · exact (key b a ha h y x hy hx).symm

/-- **Transposed torus braids**: `(σ_1 ⋯ σ_{a-1})^b` on `a` strands is positive-isotopic to `(σ_1 ⋯ σ_{b-1})^a` on
`b` strands, for all `a, b ≥ 1` (FPST Def. 13.1; astraprover, `P2-TRANSPOSED-TORUS.md`). -/
theorem torus_transpose {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    PosIso (a, wpow (aseg 1 (a - 1)) b) (b, wpow (aseg 1 (b - 1)) a) :=
  torus_posIso_perm ha hb (aseg_perm 1 _) (aseg_perm 1 _)

end QuiverMutation.FPSTConj
