import QuiverMutation.GIUp.Gadget

/-!
# The gadget graphs are isomorphic iff the weighted quivers are

* `gadget_reverse`: an isomorphism `gG w ≃g gG w'` (`2 ≤ s`, weights `< 2^s`) gives a permutation `π` with
  `w' (π u) (π v) = w u v`: degrees identify the kinds of nodes (`kind_of_dg`), adjacency to `vert` nodes fixes the
  gadget of each pair, and degrees of `bit` nodes fix the binary digits.
* `gadget_forward`: conversely `π` induces an isomorphism (relabel all indices).
* `wOf A u v = max (A u v) 0`: for skew `A, A'`, equal positive parts after relabelling iff `relabel π A' = A`
  (`wOf_relabel_iff`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix SimpleGraph

variable {m s : ℕ}

lemma thr_ge (j : Fin s) (x : ℕ) : s + 2 ≤ thr s j x := by unfold thr; omega

/-- **Degrees determine the kind of a node** (for `s ≥ 2`). -/
lemma kind_of_dg (w : Fin m → Fin m → ℕ) (hs : 2 ≤ s) (x : GNode m s) :
    (dg w x = 3 * s + 3 + 2 * m → ∃ u, x = .vert u) ∧ (dg w x = 2 → ∃ u v, x = .tl u v) ∧
      (dg w x = 3 → ∃ u v, x = .hd u v) ∧ (dg w x = s + 2 → ∃ u v, x = .arc u v) ∧
      (s + 3 ≤ dg w x → dg w x ≤ 3 * s + 2 → ∃ u v j, x = .bit u v j) := by
  cases x with
  | vert u =>
    simp only [dg]
    exact ⟨fun _ => ⟨u, rfl⟩, fun h => by omega, fun h => by omega, fun h => by omega, fun h1 h2 => by omega⟩
  | pad u k =>
    simp only [dg]
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h1 h2 => by omega⟩
  | tl u v =>
    simp only [dg]
    exact ⟨fun h => by omega, fun _ => ⟨u, v, rfl⟩, fun h => by omega, fun h => by omega, fun h1 h2 => by omega⟩
  | hd u v =>
    simp only [dg]
    exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨u, v, rfl⟩, fun h => by omega, fun h1 h2 => by omega⟩
  | hl u v =>
    simp only [dg]
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h1 h2 => by omega⟩
  | arc u v =>
    simp only [dg]
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => ⟨u, v, rfl⟩, fun h1 h2 => by omega⟩
  | bit u v j =>
    simp only [dg]
    have h1 := thr_le j (w u v)
    have h2 := thr_ge j (w u v)
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega,
      fun _ _ => ⟨u, v, j, rfl⟩⟩
  | leaf u v j k =>
    by_cases hk : k.val < thr s j (w u v) <;> simp only [dg, hk, if_true, if_false] <;>
    exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega, fun h1 h2 => by omega⟩

/-- Digits from leaf counts. -/
lemma testBit_of_thr {j j' : Fin s} {x x' : ℕ} (h : thr s j' x' = thr s j x) :
    j' = j ∧ x'.testBit j'.val = x.testBit j.val := by
  unfold thr at h
  have hj : j'.val = j.val := by split_ifs at h <;> omega
  have hj' : j' = j := Fin.ext hj
  subst hj'
  refine ⟨rfl, ?_⟩
  by_cases h1 : x'.testBit j'.val <;> by_cases h2 : x.testBit j'.val <;> simp_all

/-- **An isomorphism of gadget graphs gives an isomorphism of the weighted quivers.** -/
theorem gadget_reverse {w w' : Fin m → Fin m → ℕ} (hs : 2 ≤ s) (hw : ∀ u v, w u v < 2 ^ s)
    (hw' : ∀ u v, w' u v < 2 ^ s) (φ : gG (s := s) w ≃g gG (s := s) w') :
    ∃ π : Equiv.Perm (Fin m), ∀ u v, w' (π u) (π v) = w u v := by
  have hdeg : ∀ x, dg w' (φ x) = dg w x := fun x => by
    rw [← degree_eq, ← degree_eq]; exact Iso.degree_eq' φ x
  have hadj : ∀ x y, (gG w).Adj x y → (gG w').Adj (φ x) (φ y) := fun x y h => φ.map_rel_iff.2 h
  -- vertices
  have hv : ∀ u, ∃ u', φ (.vert u) = .vert u' := fun u =>
    (kind_of_dg w' hs (φ (.vert u))).1 (by rw [hdeg]; rfl)
  choose π0 hπ0 using hv
  have hinj : Function.Injective π0 := by
    intro a b hab
    have : φ (.vert a) = φ (.vert b) := by rw [hπ0, hπ0, hab]
    have := φ.injective this
    cases this; rfl
  set π := Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp hinj)
  have hπ : ∀ u, π u = π0 u := fun u => rfl
  -- tails and heads
  have htl : ∀ u v, ∃ y, φ (.tl u v) = .tl (π u) y := by
    intro u v
    obtain ⟨a, b, hab⟩ := (kind_of_dg w' hs (φ (.tl u v))).2.1 (by rw [hdeg]; rfl)
    have h := hadj (.tl u v) (.vert u) ((adj_tl w u v _).2 (Or.inl rfl))
    rw [hab, hπ0, adj_tl] at h
    rcases h with h | h
    · cases h; exact ⟨b, by rw [hab, hπ]⟩
    · cases h
  have hhd : ∀ u v, ∃ x, φ (.hd u v) = .hd x (π v) := by
    intro u v
    obtain ⟨a, b, hab⟩ := (kind_of_dg w' hs (φ (.hd u v))).2.2.1 (by rw [hdeg]; rfl)
    have h := hadj (.hd u v) (.vert v) ((adj_hd w u v _).2 (Or.inr (Or.inl rfl)))
    rw [hab, hπ0, adj_hd] at h
    rcases h with h | h | h
    · cases h
    · cases h; exact ⟨a, by rw [hab, hπ]⟩
    · cases h
  -- arcs
  have harc : ∀ u v, φ (.arc u v) = .arc (π u) (π v) := by
    intro u v
    obtain ⟨a, b, hab⟩ := (kind_of_dg w' hs (φ (.arc u v))).2.2.2.1 (by rw [hdeg]; rfl)
    obtain ⟨y, hy⟩ := htl u v
    obtain ⟨x, hx⟩ := hhd u v
    have h1 := hadj (.arc u v) (.tl u v) ((adj_arc w u v _).2 (Or.inl rfl))
    have h2 := hadj (.arc u v) (.hd u v) ((adj_arc w u v _).2 (Or.inr (Or.inl rfl)))
    rw [hab, hy, adj_arc] at h1
    rw [hab, hx, adj_arc] at h2
    rcases h1 with h1 | h1 | ⟨j, h1⟩
    · cases h1
      rcases h2 with h2 | h2 | ⟨j, h2⟩
      · cases h2
      · cases h2; exact hab
      · cases h2
    · cases h1
    · cases h1
  -- digits
  have hbit : ∀ u v (j : Fin s), (w' (π u) (π v)).testBit j.val = (w u v).testBit j.val := by
    intro u v j
    have hd := hdeg (.bit u v j)
    have hl := thr_le j (w u v)
    have hg := thr_ge j (w u v)
    obtain ⟨a, b, j', hab⟩ := (kind_of_dg w' hs (φ (.bit u v j))).2.2.2.2
      (by rw [hd]; simp only [dg]; omega) (by rw [hd]; simp only [dg]; omega)
    have h := hadj (.bit u v j) (.arc u v) ((adj_bit w u v j _).2 (Or.inl rfl))
    rw [hab, harc, adj_bit] at h
    rcases h with h | ⟨k, h, -⟩
    · cases h
      rw [hab] at hd
      simp only [dg] at hd
      obtain ⟨rfl, h2⟩ := testBit_of_thr (by omega : thr s j' (w' (π u) (π v)) = thr s j (w u v))
      exact h2
    · cases h
  refine ⟨π, fun u v => Nat.eq_of_testBit_eq fun i => ?_⟩
  by_cases hi : i < s
  · exact hbit u v ⟨i, hi⟩
  · have hp : 2 ^ s ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow ((hw' _ _).trans_le hp), Nat.testBit_lt_two_pow ((hw _ _).trans_le hp)]

/-! ### The converse -/

/-- Relabel all indices of a node. -/
def mapN (π : Equiv.Perm (Fin m)) : GNode m s → GNode m s
  | .vert u => .vert (π u)
  | .pad u k => .pad (π u) k
  | .tl u v => .tl (π u) (π v)
  | .hd u v => .hd (π u) (π v)
  | .hl u v => .hl (π u) (π v)
  | .arc u v => .arc (π u) (π v)
  | .bit u v j => .bit (π u) (π v) j
  | .leaf u v j k => .leaf (π u) (π v) j k

lemma mapN_symm (π : Equiv.Perm (Fin m)) (x : GNode m s) : mapN π.symm (mapN π x) = x := by
  cases x <;> simp [mapN]

lemma mapN_symm' (π : Equiv.Perm (Fin m)) (x : GNode m s) : mapN π (mapN π.symm x) = x := by
  cases x <;> simp [mapN]

lemma eB_mapN {w w' : Fin m → Fin m → ℕ} (π : Equiv.Perm (Fin m)) (h : ∀ u v, w' (π u) (π v) = w u v)
    (x y : GNode m s) : eB w' (mapN π x) (mapN π y) = eB w x y := by
  cases x <;> cases y <;> simp [eB, mapN, h, π.injective.eq_iff]

/-- **An isomorphism of the weighted quivers gives an isomorphism of gadget graphs.** -/
def gadgetIso {w w' : Fin m → Fin m → ℕ} (π : Equiv.Perm (Fin m)) (h : ∀ u v, w' (π u) (π v) = w u v) :
    gG (s := s) w ≃g gG (s := s) w' where
  toFun := mapN π
  invFun := mapN π.symm
  left_inv := mapN_symm π
  right_inv := mapN_symm' π
  map_rel_iff' := by
    intro a b
    simp only [Equiv.coe_fn_mk, gG_adj, eB_mapN π h]
    have hinj : Function.Injective (mapN (s := s) π) := Function.LeftInverse.injective (mapN_symm π)
    rw [hinj.ne_iff]

/-- **Gadget graphs are isomorphic iff the weights agree after a relabelling.** -/
theorem gadget_iff {w w' : Fin m → Fin m → ℕ} (hs : 2 ≤ s) (hw : ∀ u v, w u v < 2 ^ s)
    (hw' : ∀ u v, w' u v < 2 ^ s) :
    Nonempty (gG (s := s) w ≃g gG (s := s) w') ↔ ∃ π : Equiv.Perm (Fin m), ∀ u v, w' (π u) (π v) = w u v :=
  ⟨fun ⟨φ⟩ => gadget_reverse hs hw hw' φ, fun ⟨π, h⟩ => ⟨gadgetIso π h⟩⟩

/-! ### Positive parts of skew matrices -/

/-- The weight of the arc `u → v`: the positive part of `A u v`. -/
def wOf (A : Mat m) (u v : Fin m) : ℕ := (max (A u v) 0).toNat

lemma wOf_relabel_iff {A A' : Mat m} (hA : IsSkew A) (hA' : IsSkew A') (π : Equiv.Perm (Fin m)) :
    (∀ u v, wOf A' (π u) (π v) = wOf A u v) ↔ relabel π A' = A := by
  constructor
  · intro h
    ext u v
    have h1 := h u v
    have h2 := h v u
    simp only [wOf] at h1 h2
    rw [hA' (π u) (π v), hA u v] at h2
    simp only [relabel_apply]
    omega
  · intro h u v
    rw [← h]; rfl

lemma wOf_lt {A : Mat m} {s : ℕ} (hs : Nat.size (maxAbs A) ≤ s) (u v : Fin m) : wOf A u v < 2 ^ s := by
  have h1 : (max (A u v) 0).toNat ≤ maxAbs A := by
    have := abs_le_maxAbs A u v
    have : max (A u v) 0 ≤ (maxAbs A : ℤ) := max_le ((le_abs_self _).trans this) (by positivity)
    omega
  have h2 : maxAbs A < 2 ^ s :=
    (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by norm_num) hs)
  exact lt_of_le_of_lt h1 h2

end GIUp

end QuiverMutation
