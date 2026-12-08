import QuiverMutation.Gabriel.Classify

/-!
# Gabriel's theorem (GAB, part 2)

[Gab] P. Gabriel, *Unzerlegbare Darstellungen I*, Manuscripta Math. 6 (1972), 71–103;
[BGP] I. N. Bernstein, I. M. Gelfand, V. A. Ponomarev, *Coxeter functors and Gabriel's theorem*,
Russian Math. Surveys 28 (1973), no. 2, 17–32, Theorem 1 (§2).

A finite quiver on `Fin n` is an arrow-count matrix `B0 : Mat n` (`(B0 i j).toNat` arrows `i → j`; loops,
oriented cycles and multiple arrows allowed). Over an arbitrary field `k`:

* `gabriel`: a connected finite quiver has finite representation type iff its underlying graph is a
  simply-laced Dynkin diagram `A_m, D_m, E_6, E_7, E_8` ([Gab], [BGP, Thm 1]);
* `gabriel_roots`: if the underlying graph is Dynkin, `V ↦ dim V` is a bijection from isomorphism classes of
  indecomposable representations onto the positive roots of the Tits form `q` (nonnegative `x` with
  `q(x) = 1`), for every orientation ([BGP, Thm 1(2)]).

Non-Dynkin quivers have infinitely many indecomposables with distinct dimension vectors over every field
(`isDynkinGraph_or_hasIndecSeq`): Jordan families when an arrow is not a bridge (loops, multiple edges,
cycles), and the BGP defect argument on a Euclidean full subquiver otherwise.
-/

namespace QuiverMutation.Gabriel

open Matrix FiniteType ST Module

variable {n : ℕ}

/-! ### Quivers without loops and multiple edges -/

/-- No loops and at most one edge between two vertices. -/
def IsSimpleQ (B0 : Mat n) : Prop := ∀ i j, ucount B0 i j ≤ 1

/-- The skew-symmetric matrix of a quiver. -/
def skewOf (B0 : Mat n) : Mat n := fun i j => ((B0 i j).toNat : ℤ) - (B0 j i).toNat

lemma skewOf_isSkew (B0 : Mat n) : IsSkew (skewOf B0) := fun i j => by simp only [skewOf]; ring

lemma IsSimpleQ.loop {B0 : Mat n} (h : IsSimpleQ B0) (i : Fin n) : (B0 i i).toNat = 0 := by
  have := h i i; simp only [ucount] at this; omega

lemma toNat_skewOf {B0 : Mat n} (h : IsSimpleQ B0) (i j : Fin n) :
    (skewOf B0 i j).toNat = (B0 i j).toNat := by
  have := h i j; simp only [ucount] at this
  simp only [skewOf]
  rcases Nat.eq_zero_or_pos (B0 j i).toNat with h0 | h0
  · rw [h0, Nat.cast_zero, sub_zero, Int.toNat_natCast]
  · have h1 : (B0 i j).toNat = 0 := by omega
    rw [h1, Nat.cast_zero, zero_sub]
    exact Int.toNat_of_nonpos (by omega)

lemma abs_skewOf {B0 : Mat n} (h : IsSimpleQ B0) (i j : Fin n) :
    |skewOf B0 i j| = (ucount B0 i j : ℤ) := by
  have := h i j; simp only [ucount] at this ⊢
  simp only [skewOf]
  rcases Nat.eq_zero_or_pos (B0 j i).toNat with h0 | h0
  · rw [h0]; simp
  · have : (B0 i j).toNat = 0 := by omega
    rw [this]; push_cast; simp [abs_neg]

lemma isConnected_skewOf {B0 : Mat n} (h : IsSimpleQ B0) (hc : UConnected B0) :
    IsConnected (skewOf B0) := fun i j => by
  refine Relation.ReflTransGen.mono (fun a b hab => ?_) (hc i j)
  unfold Adj
  intro h0
  have := abs_skewOf h a b
  rw [h0, abs_zero] at this
  exact hab (by exact_mod_cast this.symm)

/-! ### Loops and multiple edges -/

lemma exists_arrow_of_ucount {B0 : Mat n} {a b : Fin n} (h : ucount B0 a b ≠ 0) :
    ∃ p : Arrow B0, (p.1 = a ∧ p.2.1 = b) ∨ (p.1 = b ∧ p.2.1 = a) := by
  simp only [ucount] at h
  rcases Nat.eq_zero_or_pos (B0 a b).toNat with h0 | h0
  · exact ⟨⟨b, a, ⟨0, by omega⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨⟨a, b, ⟨0, h0⟩⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- **Jordan families on a general connected quiver**: if every pair of distinct adjacent vertices is joined
by an arrow other than `d`, there are infinitely many indecomposables. -/
theorem hasIndecSeq_of_nonbridge {B0 : Mat n} (hc : UConnected B0) (d : Arrow B0)
    (hpair : ∀ a b, a ≠ b → ucount B0 a b ≠ 0 → NDAdj B0 d a b) (k : Type) [Field k] :
    HasIndecSeq k B0 := by
  refine hasIndecSeq_jordan B0 d fun l => ?_
  induction hc d.1 l with
  | refl => exact .refl
  | @tail c l _ hcl ih =>
    by_cases h : c = l
    · rw [← h]; exact ih
    · exact ih.tail (hpair c l h hcl)

lemma hasIndecSeq_of_loop {B0 : Mat n} (hc : UConnected B0) {v : Fin n} (hv : 1 ≤ (B0 v v).toNat)
    (k : Type) [Field k] : HasIndecSeq k B0 := by
  refine hasIndecSeq_of_nonbridge hc ⟨v, v, ⟨0, hv⟩⟩ (fun a b hab hu => ?_) k
  obtain ⟨p, hp⟩ := exists_arrow_of_ucount hu
  refine ⟨p, fun h => hab ?_, hp⟩
  subst h
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1.symm.trans h2
  · exact (h1.symm.trans h2).symm

lemma hasIndecSeq_of_multi {B0 : Mat n} (hc : UConnected B0) {u w : Fin n} (huw : u ≠ w)
    (h2 : 2 ≤ ucount B0 u w) (k : Type) [Field k] : HasIndecSeq k B0 := by
  simp only [ucount] at h2
  -- two distinct arrows `d ≠ e` between `u` and `w`
  obtain ⟨d, e, hed, hd, he⟩ : ∃ d e : Arrow B0, e ≠ d ∧
      ((d.1 = u ∧ d.2.1 = w) ∨ (d.1 = w ∧ d.2.1 = u)) ∧ ((e.1 = u ∧ e.2.1 = w) ∨ (e.1 = w ∧ e.2.1 = u)) := by
    by_cases h1 : 2 ≤ (B0 u w).toNat
    · refine ⟨⟨u, w, ⟨0, by omega⟩⟩, ⟨u, w, ⟨1, by omega⟩⟩, ?_, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
      intro h; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h; omega
    by_cases h1' : 2 ≤ (B0 w u).toNat
    · refine ⟨⟨w, u, ⟨0, by omega⟩⟩, ⟨w, u, ⟨1, by omega⟩⟩, ?_, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      intro h; simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, Fin.mk.injEq] at h; omega
    · refine ⟨⟨u, w, ⟨0, by omega⟩⟩, ⟨w, u, ⟨0, by omega⟩⟩, ?_, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩
      intro h; simp only [Sigma.mk.inj_iff] at h; exact huw h.1.symm
  refine hasIndecSeq_of_nonbridge hc d (fun a b hab hu => ?_) k
  obtain ⟨p, hp⟩ := exists_arrow_of_ucount hu
  by_cases hpd : p = d
  · refine ⟨e, hed, ?_⟩
    rw [hpd] at hp
    obtain ⟨d1, d2, d3⟩ := d
    obtain ⟨e1, e2, e3⟩ := e
    simp only at hp hd he ⊢
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases he with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> subst_vars <;> simp
  · exact ⟨p, hpd, hp⟩

/-! ### Dynkin quivers have finite type -/

lemma IsDynkinGraph.isSimpleQ {B0 : Mat n} (h : IsDynkinGraph B0) : IsSimpleQ B0 := by
  obtain ⟨X, hX, σ, hσ⟩ := h
  intro i j
  have := hσ (σ.symm i) (σ.symm j)
  simp only [Equiv.apply_symm_apply] at this
  rw [this]
  have h3 : ((X.quiver n (σ.symm i) (σ.symm j)).natAbs : ℤ) ≤ 1 := by
    rw [Int.natCast_natAbs, abs_quiver]; split_ifs <;> norm_num
  exact_mod_cast h3

lemma posDef_of_orient {B : Mat n} {X : DynkinFamily} (hX : X.Valid n) (σ : Equiv.Perm (Fin n))
    (habs : ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j|) : ∀ y : Vec n, y ≠ 0 → 0 < bil (cartan B) y y := by
  intro y hy
  have hpd := DynkinFamily.posDef_cartan hX (y ∘ σ) (fun h => hy (by
    funext i; have := congrFun h (σ.symm i); simpa using this))
  have e : bil (cartan B) y y = bil (cartan (X.quiver n)) (y ∘ σ) (y ∘ σ) := by
    rw [bil_eq_sum', bil_eq_sum']
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Function.comp_apply, cartan, σ.injective.eq_iff, habs]
  rw [e]; exact hpd

/-- Transport of finite type along equal arrow counts. -/
lemma FiniteType.recast {k : Type} [Field k] {B B' : Mat n} (h : ∀ i j, (B i j).toNat = (B' i j).toNat)
    (hf : FiniteType k B) : FiniteType k B' := by
  obtain ⟨N, L, hL⟩ := hf
  have h' : ∀ i j, (B' i j).toNat = (B i j).toNat := fun i j => (h i j).symm
  refine ⟨N, fun i => (L i).recast h, fun V hV => ?_⟩
  obtain ⟨i, ⟨φ⟩⟩ := hL (V.recast h') (hV.recast h')
  exact ⟨i, ⟨RepIso.unrecast h' (show RepIso (V.recast h') (((L i).recast h).recast h') from φ)⟩⟩

theorem finiteType_of_isDynkinGraph {k : Type} [Field k] {B0 : Mat n} (hD : IsDynkinGraph B0) :
    FiniteType k B0 := by
  have hs := hD.isSimpleQ
  obtain ⟨X, hX, σ, hσ⟩ := hD
  have hn : 0 < n := by cases X <;> simp only [DynkinFamily.Valid] at hX <;> omega
  set B := skewOf B0
  have habs : ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j| := fun i j => by
    rw [abs_skewOf hs, hσ]; exact Int.natCast_natAbs _
  have ha := isAcyclic_of_orientation (skewOf_isSkew B0) hX σ habs
  obtain ⟨sq⟩ := exists_sinkSeq (skewOf_isSkew B0) ha hn
  exact (finiteType_of_posDef sq (posDef_of_orient hX σ habs)).recast (toNat_skewOf hs)

/-! ### Non-Dynkin quivers have infinite type -/

/-- **Every connected finite quiver has Dynkin underlying graph or infinitely many indecomposables with
distinct dimension vectors over every field.** -/
theorem isDynkinGraph_or_hasIndecSeq {B0 : Mat n} (hn : 0 < n) (hc : UConnected B0) :
    IsDynkinGraph B0 ∨ ∀ (k : Type) [Field k], HasIndecSeq k B0 := by
  by_cases hloop : ∃ v, 1 ≤ (B0 v v).toNat
  · obtain ⟨v, hv⟩ := hloop
    exact Or.inr fun k _ => hasIndecSeq_of_loop hc hv k
  by_cases hmulti : ∃ u w, u ≠ w ∧ 2 ≤ ucount B0 u w
  · obtain ⟨u, w, huw, h2⟩ := hmulti
    exact Or.inr fun k _ => hasIndecSeq_of_multi hc huw h2 k
  push Not at hloop hmulti
  have hs : IsSimpleQ B0 := fun i j => by
    by_cases hij : i = j
    · subst hij; simp only [ucount]; have := hloop i; omega
    · have := hmulti i j hij; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases classify m (skewOf B0) (skewOf_isSkew B0) (isConnected_skewOf hs hc) with
    ⟨X, hX, σ, hσ⟩ | hinf
  · left
    refine ⟨X, hX, σ, fun i j => ?_⟩
    have := hσ i j
    rw [abs_skewOf hs, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  · right
    intro k _
    exact (hinf k).recast (toNat_skewOf hs)

/-! ### Gabriel's theorem -/

/-- **Gabriel's theorem** ([Gab]; [BGP, Thm 1]). A connected finite quiver has finite representation type
over a field `k` if and only if its underlying graph is one of the simply-laced Dynkin diagrams
`A_m (m ≥ 1)`, `D_m (m ≥ 4)`, `E_6`, `E_7`, `E_8`. -/
theorem gabriel (k : Type) [Field k] (B0 : Mat n) (hn : 0 < n) (hc : UConnected B0) :
    FiniteType k B0 ↔ IsDynkinGraph B0 := by
  constructor
  · intro hf
    rcases isDynkinGraph_or_hasIndecSeq hn hc with h | h
    · exact h
    · exact absurd hf (h k).not_finiteType
  · exact finiteType_of_isDynkinGraph

/-! ### Indecomposables and positive roots -/

lemma bil_cartan_skewOf {B0 : Mat n} (hs : IsSimpleQ B0) (x : Vec n) :
    bil (cartan (skewOf B0)) x x = 2 * titsQ B0 x := by
  rw [bil_eq_sum']
  unfold titsQ
  have hrow : ∀ i j, x i * cartan (skewOf B0) i j * x j =
      (if i = j then 2 * (x i * x i) else 0) -
        ((B0 i j).toNat : ℤ) * (x i * x j) - ((B0 j i).toNat : ℤ) * (x j * x i) := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [cartan, hs.loop i]; ring
    · simp only [cartan, if_neg hij, abs_skewOf hs, ucount]; push_cast; ring
  simp only [hrow, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm (f := fun i j => ((B0 j i).toNat : ℤ) * (x j * x i)), ← Finset.mul_sum]
  ring

/-- **Gabriel's theorem, root version** ([Gab]; [BGP, Thm 1(2)]). If the underlying graph of `B0` is a
simply-laced Dynkin diagram, then over any field and for any orientation:
1. the dimension vector of every indecomposable representation is a positive root of the Tits form;
2. indecomposable representations with the same dimension vector are isomorphic;
3. every positive root of the Tits form is the dimension vector of an indecomposable representation.
So `V ↦ dim V` is a bijection from isomorphism classes of indecomposables onto the positive roots. -/
theorem gabriel_roots (k : Type) [Field k] {B0 : Mat n} (hD : IsDynkinGraph B0) :
    (∀ V : Rep k B0, IsIndec V → IsPosRoot B0 V.dimv) ∧
      (∀ V W : Rep k B0, IsIndec V → IsIndec W → V.dimv = W.dimv → Nonempty (RepIso V W)) ∧
      (∀ α : Vec n, IsPosRoot B0 α → ∃ V : Rep k B0, IsIndec V ∧ V.dimv = α) := by
  have hs := hD.isSimpleQ
  obtain ⟨X, hX, σ, hσ⟩ := hD
  have hn : 0 < n := by cases X <;> simp only [DynkinFamily.Valid] at hX <;> omega
  set B := skewOf B0
  have habs : ∀ i j, |B (σ i) (σ j)| = |X.quiver n i j| := fun i j => by
    rw [abs_skewOf hs, hσ]; exact Int.natCast_natAbs _
  have ha := isAcyclic_of_orientation (skewOf_isSkew B0) hX σ habs
  obtain ⟨sq⟩ := exists_sinkSeq (skewOf_isSkew B0) ha hn
  have hpd := posDef_of_orient hX σ habs
  have h1 : ∀ i j, (B0 i j).toNat = (B i j).toNat := fun i j => (toNat_skewOf hs i j).symm
  have h2 : ∀ i j, (B i j).toNat = (B0 i j).toNat := toNat_skewOf hs
  refine ⟨fun V hV => ?_, fun V W hV hW hVW => ?_, fun α hα => ?_⟩
  · obtain ⟨hroot, -⟩ := root_and_unique_B sq hpd (hV.recast h1)
    refine ⟨dimv_nonneg V, ?_⟩
    rw [Rep.recast_dimv, bil_cartan_skewOf hs] at hroot
    omega
  · obtain ⟨-, huniq⟩ := root_and_unique_B sq hpd (hV.recast h1)
    obtain ⟨φ⟩ := huniq (W.recast h1) (hW.recast h1) hVW.symm
    exact ⟨RepIso.unrecast h1 φ⟩
  · have h2α : bil (cartan B) α α = 2 := by rw [bil_cartan_skewOf hs, hα.2]; ring
    obtain ⟨V, hV, hdV⟩ := exists_indec_of_root (k := k) sq hpd α hα.1 h2α
    exact ⟨V.recast h2, hV.recast h2, hdV⟩

end QuiverMutation.Gabriel
