import QuiverMutation.ST.OnlyIf
import QuiverMutation.ST.Braid

/-!
# Reachability calculus (milestone M10)

BLUEPRINT §2.4(E) step 4, §5 M10; descent.md §5 (the real-root hypothesis of `NCConnected`).

This file reduces the "if" half of [ST, Thm 1.4] to the connectivity statement `NCConnected`
(every noncrossing family with real-root classes reaches a signed-simple family by noncrossing
mutations), which M12 proves from the descent lemma.

* **Definitions.** `Reachable B0 c` (`c` is, up to reordering, the `c`-vector family of a seed: the
  left side of the axiom `speyerThomas`), `IsSignedSimple V` (all classes are `±e_j`),
  `NCConnected B0`.
* **`cmut` is an involution** (`cmut_cmut`) on sign-coherent families with `c i ≠ 0`; it uses only
  `ω(x, x) = 0` for skew `B0` (`bil_self_eq_zero`).
* **Reachability is invariant under `cmut`**: `reachable_cmut` (one more mutation of the seed, no
  side conditions), `reachable_cmut_iff'` (class level), `reachable_cmut_iff` (blueprint statement,
  for noncrossing families over any field) and `reachable_foldl_ncMut_iff` (along a list).
* **Signed-simple families are reachable** (`reachable_of_signedSimple`). At the `c`-vector level:
  if `S` is a set of vertices with no arrow from `S` to its complement, mutating at the vertices of
  `S` in decreasing order (sinks first) only negates their `c`-vectors (`exists_seedOf_cvec_signed`).
  For a noncrossing signed-simple family, the negative vertices form such a set ((NC3) and the
  Euler form, `noArrow_of_signedSimple`).
* **Main theorems.** `reachable_of_connected` (`NCConnected` ⇒ every noncrossing family over `ℚ`
  with real-root classes is reachable), `reachable_of_conditions`, and
  `speyerThomas_if_of_connected`: the backward implication of the axiom `speyerThomas`, verbatim,
  under the hypothesis `NCConnected B0`.
* **For M12b.** `IsNoncrossing.foldl_ncMut`, `IsNoncrossing.isRealRoot_foldl_ncMut` (M6's
  `isRealRoot_ncMut` along a list) and `ncConnected_of_measure` (a descent along an `ℕ`-valued
  measure proves `NCConnected`).

**Name clash** (as in `CanMutate`): inside a declaration named `IsNoncrossing.*`, write
`ST.ncMut V i` for the function.
-/

namespace QuiverMutation.ST

open Matrix

variable {n : ℕ}

/-! ### Definitions -/

/-- `c` is, up to reordering, the `c`-vector family of a seed of the cluster pattern with initial
extended matrix `(B⁰; I)`: the left side of the axiom `speyerThomas`. -/
def Reachable (B0 : Mat n) (c : Fin n → Vec n) : Prop :=
  ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = c a

/-- All classes of the family are `±e_j`. -/
def IsSignedSimple {k : Type} [Field k] {B0 : Mat n} (V : Fin n → SRep k B0) : Prop :=
  ∀ a, ∃ j, (V a).cls = simple j ∨ (V a).cls = -simple j

/-- **Connectivity** ([ST, Cor 6.2] in the form needed here; descent.md §5): every noncrossing
family over `ℚ` whose classes are real roots reaches a signed-simple family by noncrossing
mutations. -/
def NCConnected (B0 : Mat n) : Prop :=
  ∀ V : Fin n → SRep ℚ B0, IsNoncrossing V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
    ∃ is : List (Fin n), IsSignedSimple (is.foldl ncMut V)

/-! ### `cmut` is an involution -/

section Cmut

variable {B0 : Mat n}

/-- `ω(x, x) = 0` for skew `B0`. -/
lemma bil_self_eq_zero (hskew : IsSkew B0) (x : Vec n) : bil B0 x x = 0 := by
  rw [bil_skew_eq hskew, sub_self]

lemma bil_simple_simple_apply (S : Mat n) (i j : Fin n) : bil S (simple i) (simple j) = S i j := by
  simp [bil, simple, mulVec, dotProduct, Pi.single_apply]

lemma nonneg_neg_iff {v : Vec n} : Nonneg (-v) ↔ Nonpos v := by
  simp [Nonneg, Nonpos]

lemma cmut_self (B0 : Mat n) (i : Fin n) (c : Fin n → Vec n) : cmut B0 i c i = -c i := if_pos rfl

lemma cmut_of_ne (B0 : Mat n) {i j : Fin n} (c : Fin n → Vec n) (hji : j ≠ i) :
    cmut B0 i c j = c j + pos ((if Nonneg (c i) then 1 else -1) * bil B0 (c i) (c j)) • c i :=
  if_neg hji

/-- **`cmut` is an involution** on families that are sign-coherent at `i` with `c i ≠ 0`. -/
theorem cmut_cmut (B0 : Mat n) (hskew : IsSkew B0) (i : Fin n) (c : Fin n → Vec n)
    (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0) : cmut B0 i (cmut B0 i c) = c := by
  -- the sign of `-c i` is the opposite of the sign of `c i`
  have hsgn : (if Nonneg (-c i) then (1 : ℤ) else -1) = -(if Nonneg (c i) then 1 else -1) := by
    by_cases h : Nonneg (c i)
    · have h' : ¬ Nonneg (-c i) := fun h' =>
        hne (eq_zero_of_nonneg_of_nonpos h (nonneg_neg_iff.1 h'))
      rw [if_pos h, if_neg h']
    · rw [if_neg h, if_pos (nonneg_neg_iff.2 (hsc.resolve_left h)), neg_neg]
  funext j
  by_cases hji : j = i
  · subst hji; rw [cmut_self, cmut_self, neg_neg]
  rw [cmut_of_ne B0 _ hji, cmut_self, cmut_of_ne B0 _ hji, hsgn]
  set p := pos ((if Nonneg (c i) then 1 else -1) * bil B0 (c i) (c j))
  have key : bil B0 (-c i) (c j + p • c i) = -bil B0 (c i) (c j) := by
    have h0 := bil_self_eq_zero hskew (c i)
    simp only [bil] at h0 ⊢
    rw [mulVec_add, mulVec_smul, neg_dotProduct, dotProduct_add, dotProduct_smul, h0, smul_zero,
      add_zero]
  rw [key, neg_mul_neg, smul_neg, add_neg_cancel_right]

end Cmut

/-! ### Reachability is invariant under `cmut` / `ncMut` -/

section Reach

variable {B0 : Mat n}

/-- One more seed mutation: if `c` is reachable, so is `cmut B0 i c`. -/
theorem reachable_cmut (hskew : IsSkew B0) (hup : UpperLabelled B0) {c : Fin n → Vec n}
    (h : Reachable B0 c) (i : Fin n) : Reachable B0 (cmut B0 i c) := by
  obtain ⟨ks, ℓ, h⟩ := h
  refine ⟨ks ++ [ℓ i], ℓ, fun a => ?_⟩
  have hc : (seedOf B0 ks).cvec ∘ ℓ = c := funext h
  rw [cvec_seedOf_append hskew hup, ← hc, ← cmut_comp_perm]
  rfl

/-- Class-level form of `reachable_cmut_iff`. -/
theorem reachable_cmut_iff' (hskew : IsSkew B0) (hup : UpperLabelled B0) {c : Fin n → Vec n}
    (i : Fin n) (hsc : Nonneg (c i) ∨ Nonpos (c i)) (hne : c i ≠ 0) :
    Reachable B0 (cmut B0 i c) ↔ Reachable B0 c :=
  ⟨fun h => cmut_cmut B0 hskew i c hsc hne ▸ reachable_cmut hskew hup h i,
    fun h => reachable_cmut hskew hup h i⟩

variable {k : Type} [Field k]

/-- **A noncrossing mutation preserves reachability, in both directions.** -/
theorem reachable_cmut_iff (hskew : IsSkew B0) (hup : UpperLabelled B0) {V : Fin n → SRep k B0}
    (hV : IsNoncrossing V) (i : Fin n) :
    Reachable B0 (fun a => (ncMut V i a).cls) ↔ Reachable B0 (fun a => (V a).cls) := by
  rw [hV.cls_ncMut hskew hup i]
  exact reachable_cmut_iff' hskew hup i (V i).cls_nonneg_or_nonpos (hV.cls_ne_zero i)

/-- Iterated noncrossing mutation preserves noncrossing families. -/
theorem IsNoncrossing.foldl_ncMut {V : Fin n → SRep k B0} (hV : IsNoncrossing V)
    (is : List (Fin n)) : IsNoncrossing (is.foldl ST.ncMut V) := by
  induction is generalizing V with
  | nil => exact hV
  | cons i is ih => exact ih (hV.ncMut i)

/-- Iterated noncrossing mutation preserves real-root classes. -/
theorem IsNoncrossing.isRealRoot_foldl_ncMut (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls)
    (is : List (Fin n)) : ∀ a, IsRealRoot (cartan B0) (is.foldl ST.ncMut V a).cls := by
  induction is generalizing V with
  | nil => exact hroot
  | cons i is ih => exact ih (hV.ncMut i) (hV.isRealRoot_ncMut hskew hup hroot i)

/-- Reachability along a list of noncrossing mutations. -/
theorem reachable_foldl_ncMut_iff (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (is : List (Fin n)) :
    Reachable B0 (fun a => (is.foldl ncMut V a).cls) ↔ Reachable B0 (fun a => (V a).cls) := by
  induction is generalizing V with
  | nil => exact Iff.rfl
  | cons i is ih => exact (ih (hV.ncMut i)).trans (reachable_cmut_iff hskew hup hV i)

end Reach

/-! ### Signed-simple families are reachable -/

section SignedSimple

variable {B0 : Mat n}

/-- **Mutating sinks first.** If `S` is a set of vertices with no arrow from `S` to its complement
(`b⁰_xl ≤ 0` for `x ∈ S`, `l ∉ S`), then mutating at the vertices of `S` in decreasing order
negates exactly their `c`-vectors. -/
theorem exists_seedOf_cvec_signed (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (S : Finset (Fin n)) (hS : ∀ x ∈ S, ∀ l ∉ S, B0 x l ≤ 0) :
    ∃ ks : List (Fin n),
      (seedOf B0 ks).cvec = fun l => if l ∈ S then -simple l else simple l := by
  induction S using Finset.induction_on_min with
  | empty =>
    refine ⟨[], funext fun l => ?_⟩
    ext r
    simp [Seed.cvec, simple, Pi.single_apply, Matrix.one_apply, eq_comm]
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    obtain ⟨ks, hks⟩ := ih fun x hx l hl => by
      by_cases hla : l = a
      · subst hla
        have h1 := hup l x (ha x hx)
        have h2 := hskew l x
        omega
      · exact hS x (Finset.mem_insert_of_mem hx) l (by simp [hla, hl])
    refine ⟨ks ++ [a], ?_⟩
    rw [cvec_seedOf_append hskew hup, hks]
    funext l
    by_cases hla : l = a
    · subst hla
      rw [cmut_self]
      simp [has]
    rw [cmut_of_ne B0 _ hla]
    simp only [if_neg has, if_pos (simple_nonneg a), one_mul]
    by_cases hl : l ∈ s
    · have hpos : pos (bil B0 (simple a) (-simple l)) = 0 := by
        have := hup a l (ha l hl)
        rw [bil_neg_right, bil_simple_simple_apply]
        exact max_eq_right (by omega)
      rw [if_pos hl, hpos, zero_smul, add_zero, if_pos (Finset.mem_insert_of_mem hl)]
    · have hpos : pos (bil B0 (simple a) (simple l)) = 0 := by
        have := hS a (Finset.mem_insert_self a s) l (by simp [hla, hl])
        rw [bil_simple_simple_apply]
        exact max_eq_right this
      have hl' : l ∉ insert a s := by simp [hla, hl]
      rw [if_neg hl, hpos, zero_smul, add_zero, if_neg hl']

variable {k : Type} [Field k]

/-- In a noncrossing family, a negative term with class `-e_x` and a positive term with class
`e_l` force "no arrow `x → l`": `b⁰_xl ≤ 0` ((NC3) and the Euler form). -/
lemma IsNoncrossing.noArrow_of_signed (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) {a b : Fin n} {x l : Fin n}
    (ha : (V a).s = -1) (hb : (V b).s = 0) (hxa : (V a).cls = -simple x)
    (hlb : (V b).cls = simple l) : B0 x l ≤ 0 := by
  have h3 := hV.homDim_eq_zero_of_neg_pos ha hb
  have hχ := bil_companion_cls hskew hup (V a) (V b)
  rw [h3.1, h3.2, hxa, hlb, bil_neg_left, bil_simple_simple_apply] at hχ
  simp only [Nat.cast_zero, sub_self, mul_zero, neg_eq_zero] at hχ
  have hxl : x ≠ l := by
    rintro rfl
    simp [companion] at hχ
  simp only [companion, if_neg hxl] at hχ
  by_cases h : x < l
  · rw [if_pos h, neg_eq_zero] at hχ; omega
  · have h1 := hup l x (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hxl))
    have h2 := hskew l x
    omega

/-- **Signed-simple noncrossing families are reachable**: mutate at the negative vertices, sinks
first. -/
theorem reachable_of_signedSimple (hskew : IsSkew B0) (hup : UpperLabelled B0)
    {V : Fin n → SRep k B0} (hV : IsNoncrossing V) (hs : IsSignedSimple V) :
    Reachable B0 (fun a => (V a).cls) := by
  choose π hπ using hs
  -- the sign of each class is read off the shift
  have hcls : ∀ a, (V a).cls = if (V a).s = -1 then -simple (π a) else simple (π a) := by
    intro a
    have hj1 : simple (π a) (π a) = 1 := by simp [simple]
    split_ifs with ha
    · rcases hπ a with h | h
      · have := SRep.nonpos_cls_of_s_eq_neg_one ha (π a)
        rw [h, hj1] at this; omega
      · exact h
    · have ha' : (V a).s = 0 := (hV.s_eq a).resolve_right ha
      rcases hπ a with h | h
      · exact h
      · have := SRep.nonneg_cls_of_s_eq_zero ha' (π a)
        rw [h, Pi.neg_apply, hj1] at this; omega
  -- the vertex map is injective, hence a permutation
  have hinj : Function.Injective π := by
    intro a b hab
    by_contra hne
    rcases hπ a with ha | ha <;> rcases hπ b with hb | hb
    · exact hV.cls_ne hskew hup hne (by rw [ha, hb, hab])
    · exact hV.cls_ne_neg hskew hup hne (by rw [ha, hb, hab, neg_neg])
    · exact hV.cls_ne_neg hskew hup hne (by rw [ha, hb, hab])
    · exact hV.cls_ne hskew hup hne (by rw [ha, hb, hab])
  let ℓ : Equiv.Perm (Fin n) := Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj)
  have hℓ : ∀ a, ℓ a = π a := fun a => rfl
  -- the negative vertices
  let S : Finset (Fin n) := Finset.univ.filter fun x => (V (ℓ.symm x)).s = -1
  have hS : ∀ x ∈ S, ∀ l ∉ S, B0 x l ≤ 0 := by
    intro x hx l hl
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hl
    have hb : (V (ℓ.symm l)).s = 0 := (hV.s_eq _).resolve_right hl
    refine hV.noArrow_of_signed hskew hup hx hb ?_ ?_
    · rw [hcls, if_pos hx, ← hℓ, Equiv.apply_symm_apply]
    · rw [hcls, if_neg hl, ← hℓ, Equiv.apply_symm_apply]
  obtain ⟨ks, hks⟩ := exists_seedOf_cvec_signed hskew hup S hS
  refine ⟨ks, ℓ, fun a => ?_⟩
  have hmem : ℓ a ∈ S ↔ (V a).s = -1 := by simp [S]
  rw [hks]
  show (if ℓ a ∈ S then -simple (ℓ a) else simple (ℓ a)) = (V a).cls
  rw [hcls a]
  by_cases h : (V a).s = -1
  · rw [if_pos (hmem.2 h), if_pos h, hℓ]
  · rw [if_neg (mt hmem.1 h), if_neg h, hℓ]

end SignedSimple

/-! ### From connectivity to the "if" half -/

section If

variable {B0 : Mat n}

/-- **`NCConnected` makes every noncrossing family with real-root classes reachable.** -/
theorem reachable_of_connected (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hc : NCConnected B0) {V : Fin n → SRep ℚ B0} (hV : IsNoncrossing V)
    (hroot : ∀ a, IsRealRoot (cartan B0) (V a).cls) : Reachable B0 (fun a => (V a).cls) := by
  obtain ⟨is, his⟩ := hc V hV hroot
  exact (reachable_foldl_ncMut_iff hskew hup hV is).1
    (reachable_of_signedSimple hskew hup (hV.foldl_ncMut is) his)

/-- **`NCConnected` ⇒ (conditions (1)–(3) ⇒ reachable).** -/
theorem reachable_of_conditions (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hc : NCConnected B0) (v : Fin n → Vec n)
    (h : (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :
    Reachable B0 v := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨V, hV, hcls⟩ := exists_noncrossing_of_conditions (k := ℚ) hskew hup v h1 h2 h3
  have hr := reachable_of_connected hskew hup hc hV fun a => hcls a ▸ h1 a
  rwa [show (fun a => (V a).cls) = v from funext hcls] at hr

/-- **The "if" half of Speyer–Thomas, Theorem 1.4, modulo connectivity**: the backward
implication of the axiom `speyerThomas` (`Axioms/Literature.lean`), with the same statement, under
the hypothesis `NCConnected B0`. -/
theorem speyerThomas_if_of_connected (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hc : NCConnected B0) (v : Fin n → Vec n)
    (h : (∀ a, IsRealRoot (cartan B0) (v a)) ∧
      (∀ a b, a ≠ b → SameSign (v a) (v b) → bil (cartan B0) (v a) (v b) ≤ 0) ∧
      (∃ τ : Equiv.Perm (Fin n), (∀ a b, a < b → ¬ (Nonpos (v (τ a)) ∧ Nonneg (v (τ b)))) ∧
        reflProd (cartan B0) (v ∘ τ) = coxeter B0)) :
    ∃ (ks : List (Fin n)) (ℓ : Equiv.Perm (Fin n)), ∀ a, (seedOf B0 ks).cvec (ℓ a) = v a :=
  reachable_of_conditions hskew hup hc v h

/-- **For M12b**: a descent along an `ℕ`-valued measure proves `NCConnected`. -/
theorem ncConnected_of_measure (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (μ : (Fin n → SRep ℚ B0) → ℕ)
    (hμ : ∀ V : Fin n → SRep ℚ B0, IsNoncrossing V → (∀ a, IsRealRoot (cartan B0) (V a).cls) →
      ¬ IsSignedSimple V → ∃ i, μ (ncMut V i) < μ V) :
    NCConnected B0 := by
  suffices H : ∀ m, ∀ V : Fin n → SRep ℚ B0, μ V = m → IsNoncrossing V →
      (∀ a, IsRealRoot (cartan B0) (V a).cls) → ∃ is : List (Fin n), IsSignedSimple (is.foldl ncMut V) from
    fun V => H _ V rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro V hm hV hroot
    by_cases hs : IsSignedSimple V
    · exact ⟨[], hs⟩
    · obtain ⟨i, hi⟩ := hμ V hV hroot hs
      obtain ⟨is, his⟩ := ih _ (hm ▸ hi) (ncMut V i) rfl (hV.ncMut i)
        (hV.isRealRoot_ncMut hskew hup hroot i)
      exact ⟨i :: is, his⟩

end If

end QuiverMutation.ST
