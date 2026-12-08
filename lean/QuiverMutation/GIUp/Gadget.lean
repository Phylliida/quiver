import QuiverMutation.GIUp.GraphEnc

/-!
# Weighted quivers as simple graphs (edge gadgets)

For a weight function `w : Fin m → Fin m → ℕ` with `w u v < 2^s` (`s ≥ 2`), the graph `gG w` has, for every vertex
`u`, a node `vert u` with `3s + 3` pendant nodes `pad u k`, and for **every** ordered pair `(u, v)` a gadget
```
vert u — tl u v — arc u v — hd u v — vert v,     hd u v — hl u v,     arc u v — bit u v j  (j < s),
bit u v j — leaf u v j k   for k < s + 2 + 2j + b,  b the j-th binary digit of w u v
```
(the other `leaf` nodes are isolated). Degrees (`degree_eq`): `vert` `3s + 3 + 2m`, `tl` `2`, `hd` `3`,
`arc` `s + 2`, `bit u v j` `s + 3 + 2j + b`, all others `≤ 1`. They separate the kinds, so a graph isomorphism maps
`vert` nodes to `vert` nodes (a permutation `π`), the gadget of `(u, v)` to the gadget of `(π u, π v)`, and keeps
the binary digits: **`gG w ≅ gG w'` iff `w' (π u) (π v) = w u v` for some permutation `π`** (`gadget_iff`).

The nodes are enumerated computably (`gEnc : GNode m s ≃ Fin (gN m s)`).
-/

namespace QuiverMutation

namespace GIUp

open Matrix SimpleGraph

/-- Nodes of the gadget graph. -/
inductive GNode (m s : ℕ) where
  | vert (u : Fin m)
  | pad (u : Fin m) (k : Fin (3 * s + 3))
  | tl (u v : Fin m)
  | hd (u v : Fin m)
  | hl (u v : Fin m)
  | arc (u v : Fin m)
  | bit (u v : Fin m) (j : Fin s)
  | leaf (u v : Fin m) (j : Fin s) (k : Fin (3 * s + 1))
  deriving DecidableEq

variable {m s : ℕ}

/-! ### Enumeration -/

/-- The nodes as a sum of products of finite types. -/
abbrev GS (m s : ℕ) : Type :=
  Fin m ⊕ (Fin m × Fin (3 * s + 3)) ⊕ (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕
    (Fin m × Fin m × Fin s) ⊕ (Fin m × Fin m × Fin s × Fin (3 * s + 1))

def toGS : GNode m s → GS m s
  | .vert u => .inl u
  | .pad u k => .inr (.inl (u, k))
  | .tl u v => .inr (.inr (.inl (u, v)))
  | .hd u v => .inr (.inr (.inr (.inl (u, v))))
  | .hl u v => .inr (.inr (.inr (.inr (.inl (u, v)))))
  | .arc u v => .inr (.inr (.inr (.inr (.inr (.inl (u, v))))))
  | .bit u v j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, v, j)))))))
  | .leaf u v j k => .inr (.inr (.inr (.inr (.inr (.inr (.inr (u, v, j, k)))))))

def ofGS : GS m s → GNode m s
  | .inl u => .vert u
  | .inr (.inl (u, k)) => .pad u k
  | .inr (.inr (.inl (u, v))) => .tl u v
  | .inr (.inr (.inr (.inl (u, v)))) => .hd u v
  | .inr (.inr (.inr (.inr (.inl (u, v))))) => .hl u v
  | .inr (.inr (.inr (.inr (.inr (.inl (u, v)))))) => .arc u v
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (u, v, j))))))) => .bit u v j
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (u, v, j, k))))))) => .leaf u v j k

def gsEquiv : GNode m s ≃ GS m s where
  toFun := toGS
  invFun := ofGS
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (u | ⟨u, k⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v, j⟩ | ⟨u, v, j, k⟩) <;> rfl

instance : Fintype (GNode m s) := Fintype.ofEquiv _ gsEquiv.symm

/-- `α ⊕ β ≃ Fin (a + b)`. -/
def sumFin {α β : Type} {a b : ℕ} (ea : α ≃ Fin a) (eb : β ≃ Fin b) : α ⊕ β ≃ Fin (a + b) :=
  (Equiv.sumCongr ea eb).trans finSumFinEquiv

/-- `α × β ≃ Fin (a * b)`. -/
def prodFin {α β : Type} {a b : ℕ} (ea : α ≃ Fin a) (eb : β ≃ Fin b) : α × β ≃ Fin (a * b) :=
  (Equiv.prodCongr ea eb).trans finProdFinEquiv

/-- The number of nodes. -/
def gN (m s : ℕ) : ℕ :=
  m + (m * (3 * s + 3) + (m * m + (m * m + (m * m + (m * m + (m * (m * s) + m * (m * (s * (3 * s + 1)))))))))

/-- **The computable enumeration of the nodes.** -/
def gEnc : GNode m s ≃ Fin (gN m s) :=
  gsEquiv.trans <|
    sumFin (Equiv.refl _) <| sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) <|
    sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) <| sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) <|
    sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) <| sumFin (prodFin (Equiv.refl _) (Equiv.refl _)) <|
    sumFin (prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _)))
      (prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (prodFin (Equiv.refl _) (Equiv.refl _))))

/-! ### The graph -/

/-- Leaves attached to `bit u v j`: `s + 2 + 2j + b`, `b` the `j`-th digit of `x = w u v`. -/
def thr (s : ℕ) (j : Fin s) (x : ℕ) : ℕ := s + 2 + 2 * j.val + (if x.testBit j.val then 1 else 0)

lemma thr_le (j : Fin s) (x : ℕ) : thr s j x ≤ 3 * s + 1 := by
  unfold thr; have := j.isLt; split_ifs <;> omega

/-- The edges, each listed once. -/
def eB (w : Fin m → Fin m → ℕ) : GNode m s → GNode m s → Bool
  | .vert u, .pad u' _ => decide (u = u')
  | .vert u, .tl u' _ => decide (u = u')
  | .tl u v, .arc u' v' => decide (u = u' ∧ v = v')
  | .arc u v, .hd u' v' => decide (u = u' ∧ v = v')
  | .hd _ v, .vert v' => decide (v = v')
  | .hd u v, .hl u' v' => decide (u = u' ∧ v = v')
  | .arc u v, .bit u' v' _ => decide (u = u' ∧ v = v')
  | .bit u v j, .leaf u' v' j' k => decide (u = u' ∧ v = v' ∧ j = j' ∧ k.val < thr s j (w u v))
  | _, _ => false

/-- **The gadget graph of `w`.** -/
def gG (w : Fin m → Fin m → ℕ) : SimpleGraph (GNode m s) := SimpleGraph.fromRel fun x y => eB w x y = true

instance (w : Fin m → Fin m → ℕ) : DecidableRel (gG (s := s) w).Adj := by unfold gG; infer_instance

variable (w : Fin m → Fin m → ℕ)

lemma gG_adj (x y : GNode m s) : (gG w).Adj x y ↔ x ≠ y ∧ (eB w x y = true ∨ eB w y x = true) :=
  SimpleGraph.fromRel_adj _ _ _

/-! ### Neighbourhoods -/

lemma adj_vert (u : Fin m) (y : GNode m s) :
    (gG w).Adj (.vert u) y ↔ (∃ k, .pad u k = y) ∨ (∃ v, .tl u v = y) ∨ ∃ x, .hd x u = y := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

lemma adj_pad (u : Fin m) (k : Fin (3 * s + 3)) (y : GNode m s) : (gG w).Adj (.pad u k) y ↔ y = .vert u := by
  rw [gG_adj]; cases y <;> simp [eB]

lemma adj_tl (u v : Fin m) (y : GNode m s) : (gG w).Adj (.tl u v) y ↔ y = .vert u ∨ y = .arc u v := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

lemma adj_hd (u v : Fin m) (y : GNode m s) :
    (gG w).Adj (.hd u v) y ↔ y = .arc u v ∨ y = .vert v ∨ y = .hl u v := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

lemma adj_hl (u v : Fin m) (y : GNode m s) : (gG w).Adj (.hl u v) y ↔ y = .hd u v := by
  rw [gG_adj]; cases y <;> simp [eB]

lemma adj_arc (u v : Fin m) (y : GNode m s) :
    (gG w).Adj (.arc u v) y ↔ y = .tl u v ∨ y = .hd u v ∨ ∃ j, .bit u v j = y := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

lemma adj_bit (u v : Fin m) (j : Fin s) (y : GNode m s) :
    (gG w).Adj (.bit u v j) y ↔ y = .arc u v ∨ ∃ k : Fin (3 * s + 1), y = .leaf u v j k ∧ k.val < thr s j (w u v) := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

lemma adj_leaf (u v : Fin m) (j : Fin s) (k : Fin (3 * s + 1)) (y : GNode m s) :
    (gG w).Adj (.leaf u v j k) y ↔ y = .bit u v j ∧ k.val < thr s j (w u v) := by
  rw [gG_adj]; cases y <;> simp [eB]; all_goals aesop

/-! ### Degrees -/

lemma degree_of_iff {x : GNode m s} {S : Finset (GNode m s)} (h : ∀ y, (gG w).Adj x y ↔ y ∈ S) :
    (gG w).degree x = S.card := by
  rw [← card_neighborFinset_eq_degree]
  congr 1; ext y; rw [mem_neighborFinset, h]

/-- The degree of each node. -/
def dg : GNode m s → ℕ
  | .vert _ => 3 * s + 3 + 2 * m
  | .pad _ _ => 1
  | .tl _ _ => 2
  | .hd _ _ => 3
  | .hl _ _ => 1
  | .arc _ _ => s + 2
  | .bit u v j => 1 + thr s j (w u v)
  | .leaf u v j k => if k.val < thr s j (w u v) then 1 else 0

lemma inj_pad (u : Fin m) : Function.Injective (GNode.pad (s := s) u) := fun a b h => by cases h; rfl
lemma inj_tl (u : Fin m) : Function.Injective (GNode.tl (s := s) u) := fun a b h => by cases h; rfl
lemma inj_hd' (u : Fin m) : Function.Injective (fun x => GNode.hd (s := s) x u) := fun a b h => by cases h; rfl
lemma inj_bit (u v : Fin m) : Function.Injective (GNode.bit (s := s) u v) := fun a b h => by cases h; rfl

theorem degree_eq (x : GNode m s) : (gG w).degree x = dg w x := by
  cases x with
  | vert u =>
    rw [degree_of_iff w (S := (Finset.univ.image (GNode.pad u)) ∪ ((Finset.univ.image (GNode.tl u)) ∪
      (Finset.univ.image fun x => GNode.hd x u))) (fun y => by rw [adj_vert]; simp)]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (inj_pad u),
      Finset.card_image_of_injective _ (inj_tl u), Finset.card_image_of_injective _ (inj_hd' u)]
    · simp only [dg, Finset.card_univ, Fintype.card_fin]; omega
    · rw [Finset.disjoint_left]; simp
    · rw [Finset.disjoint_left]; simp
  | pad u k => rw [degree_of_iff w (S := {GNode.vert u}) (fun y => by rw [adj_pad]; simp)]; rfl
  | tl u v =>
    rw [degree_of_iff w (S := {GNode.vert u, GNode.arc u v}) (fun y => by rw [adj_tl]; simp)]
    rw [Finset.card_pair (by simp)]; rfl
  | hd u v =>
    rw [degree_of_iff w (S := {GNode.arc u v, GNode.vert v, GNode.hl u v}) (fun y => by rw [adj_hd]; simp)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]; rfl
  | hl u v => rw [degree_of_iff w (S := {GNode.hd u v}) (fun y => by rw [adj_hl]; simp)]; rfl
  | arc u v =>
    rw [degree_of_iff w (S := insert (GNode.tl u v) (insert (GNode.hd u v) (Finset.univ.image (GNode.bit u v))))
      (fun y => by rw [adj_arc]; simp)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (inj_bit u v)]
    simp only [dg, Finset.card_univ, Fintype.card_fin]
  | bit u v j =>
    have hle := thr_le j (w u v)
    rw [degree_of_iff w (S := insert (GNode.arc u v) (Finset.univ.image fun k : Fin (thr s j (w u v)) =>
      GNode.leaf u v j (Fin.castLE hle k))) (fun y => by
        rw [adj_bit]
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (h | ⟨k, rfl, hk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨⟨k.val, hk⟩, rfl⟩
        · rintro (h | ⟨k, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨_, rfl, k.isLt⟩)]
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective]
    · simp only [dg, Finset.card_univ, Fintype.card_fin]; omega
    · intro a b h
      simp only [GNode.leaf.injEq, true_and] at h
      exact Fin.castLE_injective hle h
  | leaf u v j k =>
    by_cases hk : k.val < thr s j (w u v)
    · rw [degree_of_iff w (S := {GNode.bit u v j}) (fun y => by rw [adj_leaf]; simp [hk])]
      simp [dg, hk]
    · rw [degree_of_iff w (S := ∅) (fun y => by rw [adj_leaf]; simp [hk])]
      simp [dg, hk]

end GIUp

end QuiverMutation
