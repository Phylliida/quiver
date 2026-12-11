import QuiverMutation.FeST.Glue2

/-!
# The final criterion of [FeST, proof of Thm 5.2] (SURF5b)

A skew-symmetric matrix `S` with entries in `{-1, 0, 1}`, all of whose pairwise adjacent triples are cyclically
oriented, such that the link of every vertex is a matching (`matching`) with at most two "classes"
(among any three neighbours of a vertex two are adjacent, `three`), is block-decomposable: the oriented
3-cycles are blocks of type II and the remaining arrows blocks of type I.

This is the last paragraph of the proof of [FeST, Thm 5.2] (Felikson–Shapiro–Tumarkin, arXiv:0811.1703),
stated in the fibre-system language (`lcSys`, one singleton-fibre triangle per 3-cycle, one arc per other
arrow).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

/-- The local criterion. -/
structure LocCrit (S : Matrix V V ℤ) : Prop where
  skew : ∀ u w, S w u = -S u w
  simple : ∀ u w, S u w = 0 ∨ S u w = 1 ∨ S u w = -1
  orient : ∀ a b c, S a b ≠ 0 → S b c ≠ 0 → S c a ≠ 0 → S a b = S b c
  matching : ∀ v w c c', S v w ≠ 0 → S v c ≠ 0 → S v c' ≠ 0 → S w c ≠ 0 → S w c' ≠ 0 → c = c'
  three : ∀ v a b c, S v a ≠ 0 → S v b ≠ 0 → S v c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    S a b ≠ 0 ∨ S b c ≠ 0 ∨ S a c ≠ 0

namespace LocCrit

/-- A rank function (any injection into `ℕ`). -/
noncomputable def rk (v : V) : ℕ := (Fintype.equivFin V v : ℕ)

lemma rk_inj {a b : V} (h : rk a = rk b) : a = b :=
  (Fintype.equivFin V).injective (Fin.ext h)

variable {S : Matrix V V ℤ}

/-- Oriented 3-cycles `a → b → c → a`, `a` of minimal rank. -/
def Cyc (S : Matrix V V ℤ) : Type :=
  {p : V × V × V // S p.1 p.2.1 = 1 ∧ S p.2.1 p.2.2 = 1 ∧ S p.2.2 p.1 = 1 ∧ rk p.1 < rk p.2.1 ∧ rk p.1 < rk p.2.2}

/-- Arrows `a → b` lying in no 3-cycle. -/
def Arc (S : Matrix V V ℤ) : Type := {p : V × V // S p.1 p.2 = 1 ∧ ∀ c, S p.1 c = 0 ∨ S p.2 c = 0}

noncomputable instance : Fintype (Cyc S) := by unfold Cyc; infer_instance
noncomputable instance : Fintype (Arc S) := by unfold Arc; infer_instance

/-- The vertices of a 3-cycle. -/
def cv (t : Cyc S) : Fin 3 → V := ![t.1.1, t.1.2.1, t.1.2.2]

/-- The fibres. -/
def fib : Cyc S ⊕ Arc S → Fin 3 → Finset V
  | .inl t => fun i => {cv t i}
  | .inr e => ![{e.1.1}, {e.1.2}, ∅]

section
variable (hS : LocCrit S)
include hS

lemma diag (x : V) : S x x = 0 := by have := hS.skew x x; omega

lemma ne_of_ne {x y : V} (h : S x y ≠ 0) : x ≠ y := by rintro rfl; exact h (hS.diag x)

lemma cv_ne (t : Cyc S) {i k : Fin 3} (h : i ≠ k) : cv t i ≠ cv t k := by
  obtain ⟨⟨a, b, c⟩, h1, h2, h3, -, -⟩ := t
  have e1 := hS.ne_of_ne (x := a) (y := b) (by rw [h1]; decide)
  have e2 := hS.ne_of_ne (x := b) (y := c) (by rw [h2]; decide)
  have e3 := hS.ne_of_ne (x := c) (y := a) (by rw [h3]; decide)
  fin_cases i <;> fin_cases k <;> simp_all [cv] <;> exact fun h => by subst h; simp_all

lemma arc_ne (e : Arc S) : e.1.1 ≠ e.1.2 := hS.ne_of_ne (by rw [e.2.1]; decide)

/-- Entries inside a 3-cycle. -/
lemma cv_S (t : Cyc S) (i k : Fin 3) :
    S (cv t i) (cv t k) = if k = i + 1 then 1 else if i = k + 1 then -1 else 0 := by
  obtain ⟨⟨a, b, c⟩, h1, h2, h3, -, -⟩ := t
  have g1 : S b a = -1 := by rw [hS.skew, h1]
  have g2 : S c b = -1 := by rw [hS.skew, h2]
  have g3 : S a c = -1 := by rw [hS.skew, h3]
  fin_cases i <;> fin_cases k <;> simp [cv, h1, h2, h3, g1, g2, g3, hS.diag]

/-- `x` is a vertex of the triangle `j`. -/
def inT (j : Cyc S ⊕ Arc S) (x : V) : Prop := ∃ i, x ∈ fib j i

omit hS in
lemma inT_cyc (t : Cyc S) (x : V) : inT (.inl t) x ↔ ∃ i, x = cv t i := by
  simp [inT, fib]

omit hS in
lemma inT_arc (e : Arc S) (x : V) : inT (.inr e) x ↔ x = e.1.1 ∨ x = e.1.2 := by
  constructor
  · rintro ⟨i, hi⟩; fin_cases i <;> simp_all [fib]
  · rintro (h | h)
    · exact ⟨0, by simp [fib, h]⟩
    · exact ⟨1, by simp [fib, h]⟩

/-- Two distinct vertices of a triangle are adjacent. -/
lemma adj_of_inT {j : Cyc S ⊕ Arc S} {x y : V} (hx : inT j x) (hy : inT j y) (hxy : x ≠ y) : S x y ≠ 0 := by
  rcases j with t | e
  · rw [inT_cyc] at hx hy
    obtain ⟨i, rfl⟩ := hx; obtain ⟨k, rfl⟩ := hy
    rw [hS.cv_S]
    have hik : i ≠ k := fun h => hxy (h ▸ rfl)
    fin_cases i <;> fin_cases k <;> simp_all
  · rw [inT_arc] at hx hy
    have h1 := e.2.1
    have h2 : S e.1.2 e.1.1 = -1 := by rw [hS.skew, h1]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- Two 3-cycles with the same vertices coincide. -/
lemma cyc_eq {t t' : Cyc S} (h : ∀ x, (∃ i, x = cv t i) ↔ (∃ i, x = cv t' i)) : t = t' := by
  obtain ⟨⟨a, b, c⟩, h1, h2, h3, r1, r2⟩ := t
  obtain ⟨⟨a', b', c'⟩, h1', h2', h3', r1', r2'⟩ := t'
  simp only [cv] at h
  have mem : ∀ x, (x = a ∨ x = b ∨ x = c) ↔ (x = a' ∨ x = b' ∨ x = c') := by
    intro x
    have := h x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := this.1 (by rcases hx with hx | hx | hx; exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩])
      fin_cases i <;> simp_all
    · intro hx
      obtain ⟨i, hi⟩ := this.2 (by rcases hx with hx | hx | hx; exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩])
      fin_cases i <;> simp_all
  -- the rank-minimal vertices agree
  simp only at h1 h2 h3 r1 r2 h1' h2' h3' r1' r2'
  have ha : a = a' := by
    apply rk_inj
    have le1 : rk a ≤ rk a' := by
      rcases (mem a').2 (Or.inl rfl) with e | e | e <;> rw [e] <;> omega
    have le2 : rk a' ≤ rk a := by
      rcases (mem a).1 (Or.inl rfl) with e | e | e <;> rw [e] <;> omega
    omega
  subst ha
  have g1 : S c a = 1 := h3
  have gac : S a c = -1 := by rw [hS.skew, g1]
  have gab : S a b' = 1 := h1'
  have hb : b = b' := by
    rcases (mem b').2 (Or.inr (Or.inl rfl)) with hb | hb | hb
    · subst hb; rw [hS.diag] at gab; omega
    · exact hb.symm
    · subst hb; rw [gac] at gab; omega
  subst hb
  have hc : c = c' := by
    rcases (mem c').2 (Or.inr (Or.inr rfl)) with hc | hc | hc
    · subst hc; rw [hS.diag] at h3'; omega
    · subst hc; rw [hS.diag] at h2'; omega
    · exact hc.symm
  subst hc
  rfl

/-- **Uniqueness**: two distinct vertices lie in at most one common triangle. -/
lemma uniq {j j' : Cyc S ⊕ Arc S} {x y : V} (hxy : x ≠ y) (hx : inT j x) (hy : inT j y) (hx' : inT j' x)
    (hy' : inT j' y) : j = j' := by
  -- the third vertex of a 3-cycle through `x, y` is a common neighbour
  have third : ∀ t : Cyc S, inT (.inl t) x → inT (.inl t) y →
      ∃ z, z ≠ x ∧ z ≠ y ∧ S x z ≠ 0 ∧ S y z ≠ 0 ∧ ∀ w, (∃ i, w = cv t i) ↔ (w = x ∨ w = y ∨ w = z) := by
    intro t htx hty
    rw [inT_cyc] at htx hty
    obtain ⟨i, rfl⟩ := htx; obtain ⟨k, rfl⟩ := hty
    have hik : i ≠ k := fun h => hxy (h ▸ rfl)
    have adj : ∀ p q : Fin 3, p ≠ q → S (cv t p) (cv t q) ≠ 0 := by
      intro p q hpq; rw [hS.cv_S]; fin_cases p <;> fin_cases q <;> simp_all
    fin_cases i <;> fin_cases k <;> simp at hik
    all_goals first
      | exact ⟨cv t 2, hS.cv_ne t (by decide), hS.cv_ne t (by decide), adj _ _ (by decide), adj _ _ (by decide),
          fun w => ⟨fun ⟨p, hp⟩ => by fin_cases p <;> simp_all, fun hw => by
            rcases hw with hw | hw | hw <;> exact ⟨_, hw⟩⟩⟩
      | exact ⟨cv t 1, hS.cv_ne t (by decide), hS.cv_ne t (by decide), adj _ _ (by decide), adj _ _ (by decide),
          fun w => ⟨fun ⟨p, hp⟩ => by fin_cases p <;> simp_all, fun hw => by
            rcases hw with hw | hw | hw <;> exact ⟨_, hw⟩⟩⟩
      | exact ⟨cv t 0, hS.cv_ne t (by decide), hS.cv_ne t (by decide), adj _ _ (by decide), adj _ _ (by decide),
          fun w => ⟨fun ⟨p, hp⟩ => by fin_cases p <;> simp_all, fun hw => by
            rcases hw with hw | hw | hw <;> exact ⟨_, hw⟩⟩⟩
  rcases j with t | e <;> rcases j' with t' | e'
  · obtain ⟨z, -, -, hxz, hyz, hz⟩ := third t hx hy
    obtain ⟨z', -, -, hxz', hyz', hz'⟩ := third t' hx' hy'
    have hzz : z = z' := hS.matching x y z z' (hS.adj_of_inT hx hy hxy) hxz hxz' hyz hyz'
    subst hzz
    exact congrArg _ (hS.cyc_eq fun w => by rw [hz, hz'])
  · obtain ⟨z, -, -, hxz, hyz, -⟩ := third t hx hy
    rw [inT_arc] at hx' hy'
    rcases e'.2.2 z with h | h
    · rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all
    · rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all
  · obtain ⟨z, -, -, hxz, hyz, -⟩ := third t' hx' hy'
    rw [inT_arc] at hx hy
    rcases e.2.2 z with h | h
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · rw [inT_arc] at hx hy hx' hy'
    obtain ⟨⟨p, q⟩, he, he2⟩ := e; obtain ⟨⟨p', q'⟩, he', he2'⟩ := e'
    simp only at hx hy hx' hy' he he'
    have ge : S q p = -1 := by rw [hS.skew, he]
    have ge' : S q' p' = -1 := by rw [hS.skew, he']
    have hpq : p = p' ∧ q = q' := by
      rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;> rcases hx' with h3 | h3 <;>
        rcases hy' with h4 | h4
      all_goals first
        | exact absurd (h1.trans h2.symm) hxy
        | exact absurd (h3.trans h4.symm) hxy
        | exact ⟨h1.symm.trans h3, h2.symm.trans h4⟩
        | exact ⟨h2.symm.trans h4, h1.symm.trans h3⟩
        | (exfalso; rw [← h1, ← h2] at he; rw [← h3, ← h4] at ge'; omega)
        | (exfalso; rw [← h1, ← h2] at ge; rw [← h3, ← h4] at he'; omega)
    obtain ⟨rfl, rfl⟩ := hpq
    rfl

/-- Every arrow lies in a triangle. -/
lemma exists_tri {x y : V} (hxy : S x y ≠ 0) : ∃ j : Cyc S ⊕ Arc S, inT j x ∧ inT j y := by
  by_cases hc : ∃ z, S x z ≠ 0 ∧ S y z ≠ 0
  · obtain ⟨z, hxz, hyz⟩ := hc
    have hzx : S z x ≠ 0 := by rw [hS.skew]; exact neg_ne_zero.2 hxz
    -- orient the cycle
    have key : ∀ a b c : V, S a b = 1 → S b c = 1 → S c a = 1 →
        ∀ w, (w = a ∨ w = b ∨ w = c) → ∃ t : Cyc S, ∀ w', (w' = a ∨ w' = b ∨ w' = c) → inT (.inl t) w' := by
      intro a b c h1 h2 h3 _ _
      have nab := hS.ne_of_ne (x := a) (y := b) (by rw [h1]; decide)
      have nbc := hS.ne_of_ne (x := b) (y := c) (by rw [h2]; decide)
      have nca := hS.ne_of_ne (x := c) (y := a) (by rw [h3]; decide)
      have r1 : rk a ≠ rk b := fun h => nab (rk_inj h)
      have r2 : rk b ≠ rk c := fun h => nbc (rk_inj h)
      have r3 : rk c ≠ rk a := fun h => nca (rk_inj h)
      have mk : ∀ p q r : V, S p q = 1 → S q r = 1 → S r p = 1 → rk p < rk q → rk p < rk r →
          (∀ w', (w' = a ∨ w' = b ∨ w' = c) → (w' = p ∨ w' = q ∨ w' = r)) →
          ∃ t : Cyc S, ∀ w', (w' = a ∨ w' = b ∨ w' = c) → inT (.inl t) w' := by
        intro p q r g1 g2 g3 g4 g5 hw
        refine ⟨⟨(p, q, r), g1, g2, g3, g4, g5⟩, fun w' hw' => ?_⟩
        rw [inT_cyc]
        rcases hw w' hw' with h | h | h
        exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
      rcases lt_or_gt_of_ne r1 with r1 | r1 <;> rcases lt_or_gt_of_ne r2 with r2 | r2 <;>
        rcases lt_or_gt_of_ne r3 with r3 | r3
      all_goals first
        | omega
        | exact mk a b c h1 h2 h3 (by omega) (by omega) (fun w' hw' => by tauto)
        | exact mk b c a h2 h3 h1 (by omega) (by omega) (fun w' hw' => by tauto)
        | exact mk c a b h3 h1 h2 (by omega) (by omega) (fun w' hw' => by tauto)
    rcases hS.simple x y with h | h | h
    · exact absurd h hxy
    · have h2 : S y z = 1 := by rw [← hS.orient x y z hxy hyz hzx, h]
      have h3 : S z x = 1 := by rw [← hS.orient y z x hyz hzx hxy, h2]
      obtain ⟨t, ht⟩ := key x y z h h2 h3 x (Or.inl rfl)
      exact ⟨_, ht x (Or.inl rfl), ht y (Or.inr (Or.inl rfl))⟩
    · have hyx : S y x = 1 := by rw [hS.skew, h]; rfl
      have hzy : S z y ≠ 0 := by rw [hS.skew]; exact neg_ne_zero.2 hyz
      have hxz' : S x z = 1 := by rw [← hS.orient y x z (by rw [hyx]; decide) hxz hzy, hyx]
      have hzy' : S z y = 1 := by rw [← hS.orient x z y hxz hzy (by rw [hyx]; decide), hxz']
      obtain ⟨t, ht⟩ := key y x z hyx hxz' hzy' y (Or.inl rfl)
      exact ⟨_, ht x (Or.inr (Or.inl rfl)), ht y (Or.inl rfl)⟩
  · push_neg at hc
    have hc' : ∀ z, S x z = 0 ∨ S y z = 0 := fun z => by
      by_cases h : S x z = 0
      · exact Or.inl h
      · exact Or.inr (hc z h)
    rcases hS.simple x y with h | h | h
    · exact absurd h hxy
    · exact ⟨.inr ⟨(x, y), h, hc'⟩, (inT_arc _ _).2 (Or.inl rfl), (inT_arc _ _).2 (Or.inr rfl)⟩
    · have hyx : S y x = 1 := by rw [hS.skew, h]; rfl
      exact ⟨.inr ⟨(y, x), hyx, fun z => (hc' z).symm⟩, (inT_arc _ _).2 (Or.inr rfl),
        (inT_arc _ _).2 (Or.inl rfl)⟩

/-- Every triangle has a second vertex. -/
lemma other {j : Cyc S ⊕ Arc S} {v : V} (hv : inT j v) : ∃ w, w ≠ v ∧ inT j w := by
  rcases j with t | e
  · rw [inT_cyc] at hv
    obtain ⟨i, rfl⟩ := hv
    exact ⟨cv t (i + 1), hS.cv_ne t (by fin_cases i <;> decide), (inT_cyc _ _).2 ⟨_, rfl⟩⟩
  · rw [inT_arc] at hv
    have := hS.arc_ne e
    rcases hv with rfl | rfl
    · exact ⟨e.1.2, Ne.symm this, (inT_arc _ _).2 (Or.inr rfl)⟩
    · exact ⟨e.1.1, this, (inT_arc _ _).2 (Or.inl rfl)⟩

lemma three_aux (j1 j2 j3 : Cyc S ⊕ Arc S) (v : V) (h12 : j1 ≠ j2) (h13 : j1 ≠ j3)
    (h23 : j2 ≠ j3) (m1 : inT j1 v) (m2 : inT j2 v) (m3 : inT j3 v) : False := by
  obtain ⟨w1, n1, k1⟩ := hS.other m1
  obtain ⟨w2, n2, k2⟩ := hS.other m2
  obtain ⟨w3, n3, k3⟩ := hS.other m3
  have a1 := hS.adj_of_inT m1 k1 n1.symm
  have a2 := hS.adj_of_inT m2 k2 n2.symm
  have a3 := hS.adj_of_inT m3 k3 n3.symm
  have d12 : w1 ≠ w2 := by rintro rfl; exact h12 (hS.uniq n1.symm m1 k1 m2 k2)
  have d13 : w1 ≠ w3 := by rintro rfl; exact h13 (hS.uniq n1.symm m1 k1 m3 k3)
  have d23 : w2 ≠ w3 := by rintro rfl; exact h23 (hS.uniq n2.symm m2 k2 m3 k3)
  -- two of the `wᵢ` are adjacent; the 3-cycle through them and `v` contains both triangles
  have tri : ∀ (ja jb : Cyc S ⊕ Arc S) (wa wb : V), ja ≠ jb → wa ≠ v → wb ≠ v → inT ja v → inT ja wa →
      inT jb v → inT jb wb → S v wa ≠ 0 → S v wb ≠ 0 → S wa wb ≠ 0 → False := by
    intro ja jb wa wb hab na nb ma ka mb kb aa ab hw
    obtain ⟨j, hj1, hj2⟩ := hS.exists_tri hw
    -- `v` lies in the triangle `j` of `wa, wb`
    have hjv : inT j v := by
      rcases j with t | e
      · rw [inT_cyc] at hj1 hj2 ⊢
        obtain ⟨p, rfl⟩ := hj1; obtain ⟨q, rfl⟩ := hj2
        have hpq : p ≠ q := fun h => by subst h; rw [hS.diag] at hw; exact hw rfl
        -- the third vertex is a common neighbour of `wa, wb`, hence equals `v` by `matching`
        obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin 3, r ≠ p ∧ r ≠ q := by
          revert hpq; fin_cases p <;> fin_cases q <;> decide
        have adj : ∀ p' q' : Fin 3, p' ≠ q' → S (cv t p') (cv t q') ≠ 0 := by
          intro p' q' h; rw [hS.cv_S]; fin_cases p' <;> fin_cases q' <;> simp_all
        have e1 : S (cv t p) v ≠ 0 := by rw [hS.skew]; exact neg_ne_zero.2 aa
        refine ⟨r, ?_⟩
        exact (hS.matching (cv t p) (cv t q) v (cv t r) hw e1 (adj p r (Ne.symm hrp))
          (by rw [hS.skew]; exact neg_ne_zero.2 ab) (adj q r (Ne.symm hrq))).symm ▸ rfl
      · rw [inT_arc] at hj1 hj2
        rcases e.2.2 v with h | h
        · rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
          · rw [hS.diag] at hw; exact absurd rfl hw
          · exact absurd (by rw [hS.skew, h, neg_zero]) aa
          · exact absurd (by rw [hS.skew, h, neg_zero]) ab
          · rw [hS.diag] at hw; exact absurd rfl hw
        · rcases hj1 with rfl | rfl <;> rcases hj2 with rfl | rfl
          · rw [hS.diag] at hw; exact absurd rfl hw
          · exact absurd (by rw [hS.skew, h, neg_zero]) ab
          · exact absurd (by rw [hS.skew, h, neg_zero]) aa
          · rw [hS.diag] at hw; exact absurd rfl hw
    exact hab ((hS.uniq na.symm ma ka hjv hj1).trans (hS.uniq nb.symm mb kb hjv hj2).symm)
  rcases hS.three v w1 w2 w3 a1 a2 a3 d12 d13 d23 with h | h | h
  · exact tri j1 j2 w1 w2 h12 n1 n2 m1 k1 m2 k2 a1 a2 h
  · exact tri j2 j3 w2 w3 h23 n2 n3 m2 k2 m3 k3 a2 a3 h
  · exact tri j1 j3 w1 w3 h13 n1 n3 m1 k1 m3 k3 a1 a3 h

/-- The fibre system of the criterion. -/
noncomputable def sys : FibSys V where
  J := Cyc S ⊕ Arc S
  F := fib
  card_le := by
    rintro (t | e) i
    · simp [fib]
    · fin_cases i <;> simp [fib]
  disj := by
    rintro (t | e) i i' h
    · simp only [fib, Finset.disjoint_singleton]; exact hS.cv_ne t h
    · have := hS.arc_ne e
      fin_cases i <;> fin_cases i' <;> simp_all [fib, eq_comm]
  single := by
    rintro (t | e) j' i i' v - hv -
    · simp [fib]
    · fin_cases i <;> simp_all [fib]
  three := by
    intro j1 j2 j3 i1 i2 i3 v h12 h13 h23 m1 m2 m3
    exact hS.three_aux j1 j2 j3 v h12 h13 h23 ⟨_, m1⟩ ⟨_, m2⟩ ⟨_, m3⟩
  fJ := inferInstance

lemma contrib_eq (j : Cyc S ⊕ Arc S) (x y : V) :
    (hS.sys).contrib j x y = if inT j x ∧ inT j y then S x y else 0 := by
  split_ifs with h
  · obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := h
    rw [FibSys.contrib_eval (hS.sys) (s := j) hi hk]
    rcases j with t | e
    · simp only [sys, fib, Finset.mem_singleton] at hi hk
      subst hi; subst hk
      rw [hS.cv_S]
    · have h1 := e.2.1
      have h2 : S e.1.2 e.1.1 = -1 := by rw [hS.skew, h1]
      fin_cases i <;> fin_cases k <;> simp_all [sys, fib, hS.diag]
  · rw [not_and_or] at h
    rcases h with h | h
    · exact (hS.sys).contrib_of_not_mem (fun i hi => h ⟨i, hi⟩) y
    · exact (hS.sys).contrib_of_not_mem' (fun i hi => h ⟨i, hi⟩) x

/-- The matrix of the criterion's fibre system is `S`. -/
lemma sys_mat : (hS.sys).mat = S := by
  funext x y
  rw [FibSys.mat_eq_sum]
  simp only [hS.contrib_eq]
  by_cases hxy : S x y = 0
  · simp [hxy]
  · obtain ⟨j0, h0x, h0y⟩ := hS.exists_tri hxy
    have hne : x ≠ y := hS.ne_of_ne hxy
    rw [Fintype.sum_eq_single (f := fun j : (hS.sys).J => if inT j x ∧ inT j y then S x y else 0) j0]
    · simp [h0x, h0y]
    · intro j hj
      rw [if_neg]
      rintro ⟨hjx, hjy⟩
      exact hj (hS.uniq hne hjx hjy h0x h0y)

end

/-- **Final criterion** ([FeST, proof of Thm 5.2], last step). -/
theorem decomposable {S : Matrix V V ℤ} (hS : LocCrit S) : Decomposable S := by
  rw [← hS.sys_mat]; exact FibSys.decomposable _


end LocCrit

end QuiverMutation.FeST
