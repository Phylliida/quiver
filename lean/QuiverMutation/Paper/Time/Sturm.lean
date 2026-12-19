import Mathlib

/-!
# Sturm's theorem (for the root isolation of Algorithm 8.1, Paper §8.3)

Sign variations `svar` of a list of signs (zeros removed). A *Sturm chain* is a list of real polynomials
`p₀, p₁, …, p_m` such that
* the last one has no real root;
* if `p_k(x) = 0` for `0 < k < m`, then `p_{k-1}(x) p_{k+1}(x) < 0` (`TailOK`);
* at every root `x` of `p₀`, the product `p₀ p₁` is negative just left of `x` and positive just right of `x`
  (`FirstOK`).

`sturm_count`: for `a < b`, `V(a) = V(b) + #{distinct roots of p₀ in (a, b]}`, where `V(x)` is the number of
sign variations of `p₀(x), …, p_m(x)`.
-/

namespace QuiverMutation.Paper.Sturm

open Polynomial

/-! ### Sign variations -/

/-- Number of sign changes between consecutive entries. -/
def cnt : List SignType → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + cnt (b :: l)
  | _ => 0

/-- Number of sign variations, zeros removed. -/
def svar (l : List SignType) : ℕ := cnt (l.filter (· ≠ 0))

@[simp] lemma cnt_nil : cnt [] = 0 := rfl
@[simp] lemma cnt_single (a : SignType) : cnt [a] = 0 := rfl
lemma cnt_cons_cons (a b : SignType) (l : List SignType) :
    cnt (a :: b :: l) = (if a = b then 0 else 1) + cnt (b :: l) := rfl

/-- `w` (signs at a point, possibly with isolated zeros) and `u` (signs nearby, no zeros) are compatible. -/
inductive Compat : List SignType → List SignType → Prop
  | nil : Compat [] []
  | keep {a : SignType} {l l' : List SignType} (ha : a ≠ 0) (h : Compat l l') : Compat (a :: l) (a :: l')
  | gap {a u : SignType} {l l' : List SignType} (ha : a ≠ 0) (hu : u ≠ 0) (h : Compat (-a :: l) (-a :: l')) :
      Compat (a :: 0 :: (-a) :: l) (a :: u :: (-a) :: l')

lemma Compat.head {w u : List SignType} (h : Compat w u) :
    (w = [] ∧ u = []) ∨ ∃ a w' u', a ≠ 0 ∧ w = a :: w' ∧ u = a :: u' := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | keep ha _ => exact Or.inr ⟨_, _, _, ha, rfl, rfl⟩
  | gap ha _ _ => exact Or.inr ⟨_, _, _, ha, rfl, rfl⟩

lemma filter_cons_ne {a : SignType} (ha : a ≠ 0) (l : List SignType) :
    (a :: l).filter (· ≠ 0) = a :: l.filter (· ≠ 0) := by
  simp [ha]

lemma neg_ne_zero' {a : SignType} (ha : a ≠ 0) : -a ≠ 0 := by
  cases a <;> simp_all

lemma ne_neg_self {a : SignType} (ha : a ≠ 0) : a ≠ -a := by
  cases a <;> simp_all

/-- **Compatible sign lists have the same number of variations.** -/
theorem svar_eq_cnt {w u : List SignType} (h : Compat w u) : svar w = cnt u := by
  induction h with
  | nil => rfl
  | @keep a l l' ha h ih =>
    rw [svar, filter_cons_ne ha]
    rcases h.head with ⟨rfl, rfl⟩ | ⟨b, w', u', hb, rfl, rfl⟩
    · rfl
    · rw [svar, filter_cons_ne hb] at ih
      rw [filter_cons_ne hb, cnt_cons_cons, cnt_cons_cons, ih]
  | @gap a u l l' ha hu h ih =>
    have hna := neg_ne_zero' ha
    rw [svar, filter_cons_ne ha, List.filter_cons, if_neg (by simp), filter_cons_ne hna]
    rw [svar, filter_cons_ne hna] at ih
    rw [cnt_cons_cons, ih, cnt_cons_cons, cnt_cons_cons, if_neg (ne_neg_self ha)]
    have : (if a = u then 0 else 1) + (if u = -a then 0 else 1) = 1 := by
      cases a <;> cases u <;> simp_all
    omega

/-! ### Sturm chains -/

/-- The signs of `p(x)` for `p` in the list. -/
noncomputable def signs (x : ℝ) (ps : List ℝ[X]) : List SignType := ps.map fun p => SignType.sign (p.eval x)

/-- `V(x)`: the number of sign variations of the chain at `x`. -/
noncomputable def V (ps : List ℝ[X]) (x : ℝ) : ℕ := svar (signs x ps)

/-- The conditions on `p₁, …, p_m` given the predecessor `p`: a zero of a middle element has neighbours of
opposite signs, and the last element has no real root. -/
def TailOK : ℝ[X] → List ℝ[X] → Prop
  | _, [] => True
  | p, q :: l => (∀ x : ℝ, q.eval x = 0 → ∃ r ∈ l.head?, p.eval x * r.eval x < 0) ∧ TailOK q l

/-- At every root of `p`, `p q` changes sign from negative to positive. -/
def FirstOK (p q : ℝ[X]) : Prop :=
  ∀ x : ℝ, p.eval x = 0 → ∃ ε > 0, (∀ y, x - ε < y → y < x → p.eval y * q.eval y < 0) ∧
    ∀ y, x < y → y < x + ε → 0 < p.eval y * q.eval y

/-- The shape conditions of a Sturm chain. -/
def ChainOK : List ℝ[X] → Prop
  | [] => False
  | [p] => ∀ x : ℝ, p.eval x ≠ 0
  | p :: q :: l => FirstOK p q ∧ TailOK p (q :: l)

/-- A Sturm chain: nonzero polynomials with the shape conditions. -/
structure IsChain (ps : List ℝ[X]) : Prop where
  ne : ∀ p ∈ ps, p ≠ 0
  ok : ChainOK ps

/-- `z` lies between `c` (excluded) and `y` (included). -/
def Btw (c y z : ℝ) : Prop := (c < z ∧ z ≤ y) ∨ (y ≤ z ∧ z < c)

/-- No polynomial of the list vanishes between `c` (excluded) and `y` (included). -/
def Clear (ps : List ℝ[X]) (c y : ℝ) : Prop := ∀ p ∈ ps, ∀ z, Btw c y z → p.eval z ≠ 0

lemma sign_eq_of_clear {p : ℝ[X]} {c y : ℝ} (hc : p.eval c ≠ 0) (h : ∀ z, Btw c y z → p.eval z ≠ 0) :
    SignType.sign (p.eval y) = SignType.sign (p.eval c) := by
  have hcont : Continuous fun x => p.eval x := p.continuous
  have key : ∀ u v : ℝ, u ≤ v → (∀ z, u ≤ z → z ≤ v → p.eval z ≠ 0) →
      SignType.sign (p.eval u) = SignType.sign (p.eval v) := by
    intro u v huv hz
    have hu := hz u le_rfl huv
    have hv := hz v huv le_rfl
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · rw [sign_neg hu', sign_neg hv']
    · obtain ⟨z, ⟨h1, h2⟩, hz0⟩ := intermediate_value_Icc huv hcont.continuousOn ⟨hu'.le, hv'.le⟩
      exact absurd hz0 (hz z h1 h2)
    · obtain ⟨z, ⟨h1, h2⟩, hz0⟩ := intermediate_value_Icc' huv hcont.continuousOn ⟨hv'.le, hu'.le⟩
      exact absurd hz0 (hz z h1 h2)
    · rw [sign_pos hu', sign_pos hv']
  rcases le_total c y with hcy | hcy
  · refine (key c y hcy fun z h1 h2 => ?_).symm
    rcases eq_or_lt_of_le h1 with rfl | h1
    · exact hc
    · exact h z (Or.inl ⟨h1, h2⟩)
  · refine key y c hcy fun z h1 h2 => ?_
    rcases eq_or_lt_of_le h2 with rfl | h2
    · exact hc
    · exact h z (Or.inr ⟨h1, h2⟩)

lemma signs_cons (x : ℝ) (p : ℝ[X]) (ps : List ℝ[X]) :
    signs x (p :: ps) = SignType.sign (p.eval x) :: signs x ps := rfl

lemma Clear.tail {p : ℝ[X]} {ps : List ℝ[X]} {c y : ℝ} (h : Clear (p :: ps) c y) : Clear ps c y :=
  fun q hq => h q (List.mem_cons_of_mem _ hq)

lemma Clear.head {p : ℝ[X]} {ps : List ℝ[X]} {c y : ℝ} (h : Clear (p :: ps) c y) :
    ∀ z, Btw c y z → p.eval z ≠ 0 := h p List.mem_cons_self

lemma btw_self {c y : ℝ} (h : c ≠ y) : Btw c y y := by
  rcases lt_or_gt_of_ne h with h | h
  · exact Or.inl ⟨h, le_rfl⟩
  · exact Or.inr ⟨le_rfl, h⟩

/-- **Local compatibility** along a tail whose first element does not vanish at `c`. -/
theorem tail_compat {c y : ℝ} (hcy : c ≠ y) :
    ∀ (k : ℕ) (L : List ℝ[X]) (p : ℝ[X]), L.length ≤ k → TailOK p L → p.eval c ≠ 0 → Clear (p :: L) c y →
      Compat (signs c (p :: L)) (signs y (p :: L)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L p hk hT hp hcl
    have hpy := sign_eq_of_clear hp hcl.head
    have hpc : SignType.sign (p.eval c) ≠ 0 := by simpa using hp
    match L, hT with
    | [], _ =>
      rw [signs_cons, signs_cons, hpy]
      exact .keep hpc .nil
    | q :: l, ⟨hq, hT'⟩ =>
      by_cases hqc : q.eval c = 0
      · obtain ⟨r, hr, hpr⟩ := hq c hqc
        cases l with
        | nil => simp at hr
        | cons r' l' =>
          have hrr : r = r' := by simpa using hr.symm
          subst hrr
          obtain ⟨_, hT''⟩ := hT'
          have hrc : r.eval c ≠ 0 := by rintro h; rw [h, mul_zero] at hpr; exact lt_irrefl 0 hpr
          have hsr : SignType.sign (r.eval c) = -SignType.sign (p.eval c) := by
            rcases lt_or_gt_of_ne hp with h | h
            · rw [sign_neg h, sign_pos (by nlinarith)]; rfl
            · rw [sign_pos h, sign_neg (by nlinarith)]
          have hqy : q.eval y ≠ 0 := hcl.tail.head y (btw_self hcy)
          have hry := sign_eq_of_clear hrc hcl.tail.tail.head
          have hrest := ih (l'.length) (by simp at hk; omega) l' r le_rfl hT'' hrc hcl.tail.tail
          simp only [signs_cons] at hrest ⊢
          rw [hry, hsr] at hrest
          rw [hpy, hqc, sign_zero, hry, hsr]
          exact .gap hpc (by simpa using hqy) hrest
      · have hrest := ih l.length (by simp at hk; omega) l q le_rfl hT' hqc hcl.tail
        simp only [signs_cons] at hrest ⊢
        rw [hpy]
        exact .keep hpc hrest

/-! ### Local behaviour at a point -/

/-- A nonzero polynomial has no root in a punctured neighbourhood of `c`. -/
lemma punct {P : ℝ[X]} (hP : P ≠ 0) (c : ℝ) : ∃ ε > 0, ∀ y, y ≠ c → |y - c| < ε → P.eval y ≠ 0 := by
  classical
  set S := P.roots.toFinset.erase c
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨1, one_pos, fun y hy _ h0 => ?_⟩
    have : y ∈ S := Finset.mem_erase.2 ⟨hy, Multiset.mem_toFinset.2 ((mem_roots hP).2 h0)⟩
    rw [hS] at this; exact absurd this (Finset.notMem_empty _)
  · obtain ⟨r, hr, hmin⟩ := S.exists_min_image (fun r => |r - c|) hS
    have hrc : r ≠ c := (Finset.mem_erase.1 hr).1
    refine ⟨|r - c|, abs_pos.2 (sub_ne_zero.2 hrc), fun y hy hlt h0 => ?_⟩
    have : y ∈ S := Finset.mem_erase.2 ⟨hy, Multiset.mem_toFinset.2 ((mem_roots hP).2 h0)⟩
    exact absurd (hmin y this) (not_le.2 hlt)

lemma prod_ne_zero_of {ps : List ℝ[X]} (h : ∀ p ∈ ps, p ≠ 0) : ps.prod ≠ 0 :=
  List.prod_ne_zero fun h0 => h 0 h0 rfl

lemma eval_ne_of_prod {ps : List ℝ[X]} {z : ℝ} (h : ps.prod.eval z ≠ 0) : ∀ p ∈ ps, p.eval z ≠ 0 := by
  intro p hp h0
  rw [eval_list_prod] at h
  exact h (List.prod_eq_zero (List.mem_map.2 ⟨p, hp, h0⟩))

lemma prod_eval_eq_zero {ps : List ℝ[X]} {z : ℝ} {p : ℝ[X]} (hp : p ∈ ps) (h : p.eval z = 0) :
    ps.prod.eval z = 0 := by
  rw [eval_list_prod]; exact List.prod_eq_zero (List.mem_map.2 ⟨p, hp, h⟩)

/-- Near `c` (but not at `c`) nothing in the chain vanishes. -/
lemma clear_near {ps : List ℝ[X]} (h : ∀ p ∈ ps, p ≠ 0) (c : ℝ) :
    ∃ ε > 0, ∀ y, y ≠ c → |y - c| < ε → Clear ps c y := by
  obtain ⟨ε, hε, hP⟩ := punct (prod_ne_zero_of h) c
  refine ⟨ε, hε, fun y hy hyc p hp z hz => eval_ne_of_prod (hP z ?_ ?_) p hp⟩
  · rcases hz with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact ne_of_gt h1; exact ne_of_lt h2]
  · refine lt_of_le_of_lt ?_ hyc
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith

lemma svar_of_nz {l : List SignType} (h : ∀ a ∈ l, a ≠ 0) : svar l = cnt l := by
  rw [svar, List.filter_eq_self.2]; simpa using h

lemma signs_nz {ps : List ℝ[X]} {c y : ℝ} (hcy : c ≠ y) (h : Clear ps c y) : ∀ a ∈ signs y ps, a ≠ 0 := by
  intro a ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  simpa using h p hp y (btw_self hcy)

lemma svar_zero_cons (l : List SignType) : svar (0 :: l) = svar l := by
  simp [svar]

/-- **Sturm, local form.** Right of `c`, `V` equals `V(c)`; left of `c`, it is larger by one exactly when
`c` is a root of `p₀`. -/
theorem local_eq {p : ℝ[X]} {L : List ℝ[X]} (h : IsChain (p :: L)) (c : ℝ) : ∃ ε > 0,
    (∀ y, c < y → y < c + ε → V (p :: L) y = V (p :: L) c) ∧
    (∀ y, c - ε < y → y < c → V (p :: L) y = V (p :: L) c + if p.eval c = 0 then 1 else 0) := by
  obtain ⟨ε₀, hε₀, hcl⟩ := clear_near h.ne c
  have hcl' : ∀ y, c < y → y < c + ε₀ → Clear (p :: L) c y := fun y h1 h2 =>
    hcl y (ne_of_gt h1) (by rw [abs_of_pos (by linarith)]; linarith)
  have hcl'' : ∀ y, c - ε₀ < y → y < c → Clear (p :: L) c y := fun y h1 h2 =>
    hcl y (ne_of_lt h2) (by rw [abs_of_neg (by linarith)]; linarith)
  have hok := h.ok
  by_cases hpc : p.eval c = 0
  · -- `c` is a root of `p₀`
    match L, hok with
    | [], hok => exact absurd hpc (hok c)
    | q :: l, ⟨hF, hq, hT⟩ =>
      obtain ⟨ε₁, hε₁, hl, hr⟩ := hF c hpc
      have hqc : q.eval c ≠ 0 := by
        intro hqc
        obtain ⟨r, -, hpr⟩ := hq c hqc
        rw [hpc, zero_mul] at hpr; exact lt_irrefl 0 hpr
      refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun y h1 h2 => ?_, fun y h1 h2 => ?_⟩
      · have hy := hcl' y h1 (lt_of_lt_of_le h2 (by simp))
        have hcomp := svar_eq_cnt (tail_compat (ne_of_lt h1) l.length l q le_rfl hT hqc hy.tail)
        have hc : signs c (p :: q :: l) = 0 :: signs c (q :: l) := by simp [signs_cons, hpc]
        rw [V, V, svar_of_nz (signs_nz (ne_of_lt h1) hy), hc, svar_zero_cons, hcomp]
        have hpq := hr y h1 (lt_of_lt_of_le h2 (by simp))
        rw [signs_cons, signs_cons, cnt_cons_cons, ← signs_cons]
        rw [if_pos]
        · simp
        · rcases lt_or_gt_of_ne (show p.eval y ≠ 0 from fun e => by rw [e, zero_mul] at hpq; exact lt_irrefl 0 hpq)
            with hp | hp
          · rw [sign_neg hp, sign_neg (by nlinarith)]
          · rw [sign_pos hp, sign_pos (by nlinarith)]
      · have hy := hcl'' y (by linarith [min_le_left ε₀ ε₁]) h2
        have hcomp := svar_eq_cnt (tail_compat (ne_of_gt h2) l.length l q le_rfl hT hqc hy.tail)
        have hc : signs c (p :: q :: l) = 0 :: signs c (q :: l) := by simp [signs_cons, hpc]
        rw [V, V, svar_of_nz (signs_nz (ne_of_gt h2) hy), hc, svar_zero_cons, hcomp, if_pos hpc]
        have hpq := hl y (by linarith [min_le_right ε₀ ε₁]) h2
        rw [signs_cons, signs_cons, cnt_cons_cons, ← signs_cons]
        rw [if_neg]
        · omega
        · rcases lt_or_gt_of_ne (show p.eval y ≠ 0 from fun e => by rw [e, zero_mul] at hpq; exact lt_irrefl 0 hpq)
            with hp | hp
          · rw [sign_neg hp, sign_pos (by nlinarith)]; decide
          · rw [sign_pos hp, sign_neg (by nlinarith)]; decide
  · have key : ∀ y, y ≠ c → Clear (p :: L) c y → V (p :: L) y = V (p :: L) c := by
      intro y hyc hy
      rw [V, V, svar_of_nz (signs_nz (Ne.symm hyc) hy)]
      match L, hok with
      | [], hok =>
        simp only [signs, List.map_cons, List.map_nil, cnt_single, svar]
        rw [List.filter_singleton]; cases decide (SignType.sign (eval c p) ≠ 0) <;> rfl
      | q :: l, ⟨_, hT⟩ =>
        exact (svar_eq_cnt (tail_compat (Ne.symm hyc) (q :: l).length (q :: l) p le_rfl hT hpc hy)).symm
    refine ⟨ε₀, hε₀, fun y h1 h2 => key y (ne_of_gt h1) (hcl' y h1 h2), fun y h1 h2 => ?_⟩
    rw [if_neg hpc, add_zero]
    exact key y (ne_of_lt h2) (hcl'' y h1 h2)

/-! ### Sturm's theorem -/

/-- The distinct real roots of `p` in `(a, b]`. -/
noncomputable def rootsIn (p : ℝ[X]) (a b : ℝ) : Finset ℝ := p.roots.toFinset.filter fun z => a < z ∧ z ≤ b

lemma mem_rootsIn {p : ℝ[X]} (hp : p ≠ 0) {a b z : ℝ} :
    z ∈ rootsIn p a b ↔ p.eval z = 0 ∧ a < z ∧ z ≤ b := by
  simp [rootsIn, Multiset.mem_toFinset, mem_roots hp, IsRoot]

lemma signs_const {ps : List ℝ[X]} {u v : ℝ} (huv : u ≤ v)
    (h : ∀ p ∈ ps, ∀ z, u ≤ z → z ≤ v → p.eval z ≠ 0) : signs u ps = signs v ps := by
  unfold signs
  refine List.map_congr_left fun p hp => (sign_eq_of_clear (h p hp u le_rfl huv) fun z hz => ?_).symm
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h p hp z h1.le h2
  · exact absurd (lt_of_le_of_lt huv (lt_of_le_of_lt h1 h2)) (lt_irrefl _)

lemma rootsIn_split {p : ℝ[X]} (hp : p ≠ 0) {a c b : ℝ} (hac : a < c) (hcb : c ≤ b)
    (hno : ∀ z, a < z → z < c → p.eval z ≠ 0) :
    (rootsIn p a b).card = (if p.eval c = 0 then 1 else 0) + (rootsIn p c b).card := by
  classical
  have hsplit : rootsIn p a b = (if p.eval c = 0 then {c} else ∅) ∪ rootsIn p c b := by
    ext z
    rw [mem_rootsIn hp, Finset.mem_union, mem_rootsIn hp]
    constructor
    · rintro ⟨h0, h1, h2⟩
      rcases lt_trichotomy z c with hz | rfl | hz
      · exact absurd h0 (hno z h1 hz)
      · left; rw [if_pos h0]; exact Finset.mem_singleton_self _
      · exact Or.inr ⟨h0, hz, h2⟩
    · rintro (h | ⟨h0, h1, h2⟩)
      · split_ifs at h with h0
        · rw [Finset.mem_singleton] at h; subst h; exact ⟨h0, hac, hcb⟩
        · exact absurd h (Finset.notMem_empty _)
      · exact ⟨h0, lt_trans hac h1, h2⟩
  rw [hsplit, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro z hz hz'
    split_ifs at hz
    · rw [Finset.mem_singleton] at hz; subst hz
      exact lt_irrefl _ ((mem_rootsIn hp).1 hz').2.1
    · exact Finset.notMem_empty _ hz

/-- **Sturm's theorem.** For a Sturm chain `p₀, …, p_m` and `a < b`, `V(a) - V(b)` is the number of distinct
roots of `p₀` in `(a, b]`. -/
theorem sturm_count {p : ℝ[X]} {L : List ℝ[X]} (h : IsChain (p :: L)) {a b : ℝ} (hab : a < b) :
    V (p :: L) a = V (p :: L) b + (rootsIn p a b).card := by
  classical
  have hP : (p :: L).prod ≠ 0 := prod_ne_zero_of h.ne
  have hp0 : p ≠ 0 := h.ne p List.mem_cons_self
  set crit := (p :: L).prod.roots.toFinset
  have hcrit : ∀ q ∈ p :: L, ∀ z, q.eval z = 0 → z ∈ crit := fun q hq z hz =>
    Multiset.mem_toFinset.2 ((mem_roots hP).2 (prod_eval_eq_zero hq hz))
  suffices H : ∀ N a, a < b → (crit.filter fun z => a < z ∧ z ≤ b).card = N →
      V (p :: L) a = V (p :: L) b + (rootsIn p a b).card from H _ a hab rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a hab hN
    obtain ⟨εa, hεa, hRa, -⟩ := local_eq h a
    set T := crit.filter fun z => a < z ∧ z ≤ b with hTdef
    rcases T.eq_empty_or_nonempty with hT | hT
    · have hnz : ∀ q ∈ p :: L, ∀ z, a < z → z ≤ b → q.eval z ≠ 0 := by
        intro q hq z h1 h2 h0
        have : z ∈ T := Finset.mem_filter.2 ⟨hcrit q hq z h0, h1, h2⟩
        rw [hT] at this; exact Finset.notMem_empty _ this
      set y := min (a + εa / 2) b
      have hy1 : a < y := lt_min (by linarith) hab
      have hy2 : y ≤ b := min_le_right _ _
      have hy3 : y < a + εa := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hrt : rootsIn p a b = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨h0, h1, h2⟩ := (mem_rootsIn hp0).1 hz
        exact hnz p List.mem_cons_self z h1 h2 h0
      rw [hrt, Finset.card_empty, add_zero, ← hRa y hy1 hy3, V, V,
        signs_const hy2 fun q hq z h1 h2 => hnz q hq z (lt_of_lt_of_le hy1 h1) h2]
    · set c := T.min' hT
      have hcT : c ∈ T := T.min'_mem hT
      obtain ⟨-, hac, hcb⟩ := Finset.mem_filter.1 hcT
      have hmin : ∀ z ∈ T, c ≤ z := fun z hz => T.min'_le z hz
      have hfree : ∀ q ∈ p :: L, ∀ z, a < z → z < c → q.eval z ≠ 0 := by
        intro q hq z h1 h2 h0
        exact absurd (hmin z (Finset.mem_filter.2 ⟨hcrit q hq z h0, h1, by linarith⟩)) (not_le.2 h2)
      obtain ⟨εc, hεc, -, hLc⟩ := local_eq h c
      set y₁ := a + min εa (c - a) / 2
      set y₂ := c - min εc (c - a) / 2
      have hm1 := min_le_left εa (c - a)
      have hm2 := min_le_right εa (c - a)
      have hm3 := min_le_left εc (c - a)
      have hm4 := min_le_right εc (c - a)
      have hm5 : 0 < min εa (c - a) := lt_min hεa (by linarith)
      have hm6 : 0 < min εc (c - a) := lt_min hεc (by linarith)
      have e1 := hRa y₁ (by simp only [y₁]; linarith) (by simp only [y₁]; linarith)
      have e2 := hLc y₂ (by simp only [y₂]; linarith) (by simp only [y₂]; linarith)
      have e3 : V (p :: L) y₁ = V (p :: L) y₂ := by
        have hy₁a : a < y₁ := by simp only [y₁]; linarith
        have hy₁c : y₁ < c := by simp only [y₁]; linarith
        have hy₂a : a < y₂ := by simp only [y₂]; linarith
        have hy₂c : y₂ < c := by simp only [y₂]; linarith
        rcases le_total y₁ y₂ with hle | hle
        · rw [V, V, signs_const hle fun q hq z h1 h2 => hfree q hq z (by linarith) (by linarith)]
        · rw [V, V, signs_const hle fun q hq z h1 h2 => hfree q hq z (by linarith) (by linarith)]
      have hsplit := rootsIn_split hp0 hac hcb fun z h1 h2 => hfree p List.mem_cons_self z h1 h2
      rcases eq_or_lt_of_le hcb with hcb' | hcb'
      · have hrt : rootsIn p c b = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro z hz
          obtain ⟨-, h1, h2⟩ := (mem_rootsIn hp0).1 hz
          linarith
        rw [hsplit, hrt, Finset.card_empty, add_zero, ← e1, e3, e2, hcb']
      · have hlt : (crit.filter fun z => c < z ∧ z ≤ b).card < N := by
          rw [← hN]
          apply Finset.card_lt_card
          refine ⟨fun z hz => ?_, fun hsub => ?_⟩
          · obtain ⟨h0, h1, h2⟩ := Finset.mem_filter.1 hz
            exact Finset.mem_filter.2 ⟨h0, lt_trans hac h1, h2⟩
          · have := (Finset.mem_filter.1 (hsub hcT)).2.1
            exact lt_irrefl _ this
        rw [hsplit, ← e1, e3, e2, ih _ hlt c hcb' rfl]
        ring

end QuiverMutation.Paper.Sturm
