import QuiverMutation.SimpleDesc.EvictCostWit

/-!
# LEVICT costs: a tournament tree for the least positive label

LEVICT's PD replay (`Phase.Ctx.pdSort`, used by `pdEv` when the bulk endpoint fails the height check) fires the
**least** positive label of the block each time. A firing changes the pairings only at the fired label and its
`≤ 4` neighbours, so the least positive label is kept in a **tournament tree** over the labels of the block in
increasing order: leaves carry the positivity flags, inner nodes the least flagged label of their subtree (`mn`) and
the size of their left subtree (navigation by position). An update of one flag costs `depth + 1 ≤ ⌈log₂ m⌉ + 1`
(`upd_cost`, `build_depth`); the query is the root (`mn_eq`).

This logarithmic factor is the only reason the every-input bound for a rule equal to `descendEv` is
`O(n⁴ Z log n)` rather than `O(n⁴ Z)` (coordinator decision 2026-12-23): `descendEv` fixes the least-first order of the
replay, whose stopping state depends on the order.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- Tournament tree: empty, a leaf (label, flag), or a node (size of the left subtree, least flagged label,
children). -/
inductive TT (n : ℕ) where
  | nil : TT n
  | leaf : Fin n → Bool → TT n
  | node : ℕ → Option (Fin n) → TT n → TT n → TT n

namespace TT

/-- The cached least flagged label. -/
def mn : TT n → Option (Fin n)
  | nil => none
  | leaf l b => if b then some l else none
  | node _ m _ _ => m

/-- The leaves in order. -/
def ls : TT n → List (Fin n × Bool)
  | nil => []
  | leaf l b => [(l, b)]
  | node _ _ L R => L.ls ++ R.ls

/-- Well-formed caches. -/
def WF : TT n → Prop
  | nil => True
  | leaf _ _ => True
  | node s m L R => s = L.ls.length ∧ m = L.mn.or R.mn ∧ L.WF ∧ R.WF

/-- Depth. -/
def depth : TT n → ℕ
  | nil => 0
  | leaf _ _ => 0
  | node _ _ L R => max L.depth R.depth + 1

/-- **The query**: the cached minimum is the first flagged leaf. -/
lemma mn_eq : ∀ t : TT n, t.WF → t.mn = (t.ls.find? (·.2)).map (·.1)
  | nil, _ => rfl
  | leaf l b, _ => by cases b <;> simp [mn, ls]
  | node s m L R, ⟨_, hm, hL, hR⟩ => by
    show m = _
    rw [hm, mn_eq L hL, mn_eq R hR]
    simp only [ls, List.find?_append]
    cases L.ls.find? (·.2) <;> simp

end TT

/-- Set the flag at position `i`. -/
def setFl : List (Fin n × Bool) → ℕ → Bool → List (Fin n × Bool)
  | [], _, _ => []
  | a :: as, 0, v => (a.1, v) :: as
  | a :: as, i + 1, v => a :: setFl as i v

lemma setFl_length : ∀ (xs : List (Fin n × Bool)) (i : ℕ) (v : Bool), (setFl xs i v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: as, i + 1, v => by simp [setFl, setFl_length as i v]

lemma setFl_append : ∀ (xs ys : List (Fin n × Bool)) (i : ℕ) (v : Bool),
    setFl (xs ++ ys) i v = if i < xs.length then setFl xs i v ++ ys else xs ++ setFl ys (i - xs.length) v
  | [], ys, i, v => by simp
  | a :: as, ys, 0, v => by simp [setFl]
  | a :: as, ys, i + 1, v => by
    simp only [List.cons_append, setFl, setFl_append as ys i v, List.length_cons]
    by_cases h : i < as.length
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]; simp

lemma setFl_map {fl : Fin n → Bool} {j : Fin n} {v : Bool} :
    ∀ L : List (Fin n), L.Nodup → j ∈ L →
      setFl (L.map fun l => (l, fl l)) (L.idxOf j) v = L.map fun l => (l, Function.update fl j v l)
  | [], _, h => by simp at h
  | a :: L, hnd, hj => by
    have hnd' := List.nodup_cons.1 hnd
    by_cases haj : a = j
    · subst haj
      simp only [List.map_cons, List.idxOf_cons_self, setFl, Function.update_self, List.cons.injEq, true_and]
      exact List.map_congr_left fun l hl => by
        rw [Function.update_of_ne (fun e : l = a => hnd'.1 (e ▸ hl))]
    · have hjL : j ∈ L := (List.mem_cons.1 hj).resolve_left (Ne.symm haj)
      rw [List.idxOf_cons_ne L haj]
      simp only [List.map_cons, setFl, setFl_map L hnd'.2 hjL, Function.update_of_ne haj]

/-- **Build** a balanced tree over the listed labels with flags `fl` (one step per node). -/
def build (fl : Fin n → Bool) : List (Fin n) → TT n
  | [] => .nil
  | [a] => .leaf a (fl a)
  | a :: b :: xs =>
    .node ((xs.length + 2) / 2)
      ((build fl ((a :: b :: xs).take ((xs.length + 2) / 2))).mn.or
        (build fl ((a :: b :: xs).drop ((xs.length + 2) / 2))).mn)
      (build fl ((a :: b :: xs).take ((xs.length + 2) / 2)))
      (build fl ((a :: b :: xs).drop ((xs.length + 2) / 2)))
termination_by xs => xs.length
decreasing_by all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

lemma build_spec (fl : Fin n → Bool) : ∀ (m : ℕ) (xs : List (Fin n)), xs.length ≤ m →
    (build fl xs).ls = xs.map (fun l => (l, fl l)) ∧ (build fl xs).WF ∧
      (build fl xs).depth ≤ Nat.clog 2 xs.length
  | _, [], _ => by simp [build, TT.ls, TT.WF, TT.depth]
  | _, [a], _ => by simp [build, TT.ls, TT.WF, TT.depth]
  | 0, a :: b :: xs, h => by simp at h
  | m + 1, a :: b :: xs, h => by
    have hlen : (a :: b :: xs).length = xs.length + 2 := rfl
    rw [hlen] at h
    have h1 : ((a :: b :: xs).take ((xs.length + 2) / 2)).length ≤ m := by
      rw [List.length_take, hlen]; omega
    have h2 : ((a :: b :: xs).drop ((xs.length + 2) / 2)).length ≤ m := by
      rw [List.length_drop, hlen]; omega
    obtain ⟨l1, w1, d1⟩ := build_spec fl m _ h1
    obtain ⟨l2, w2, d2⟩ := build_spec fl m _ h2
    rw [build]
    refine ⟨?_, ⟨?_, rfl, w1, w2⟩, ?_⟩
    · simp only [TT.ls, l1, l2, ← List.map_append, List.take_append_drop]
    · rw [l1, List.length_map, List.length_take, hlen]; omega
    · simp only [TT.depth]
      have hc : Nat.clog 2 (xs.length + 2) = Nat.clog 2 ((xs.length + 2 + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      have e1 : ((a :: b :: xs).take ((xs.length + 2) / 2)).length ≤ (xs.length + 2 + 2 - 1) / 2 := by
        rw [List.length_take, hlen]; omega
      have e2 : ((a :: b :: xs).drop ((xs.length + 2) / 2)).length ≤ (xs.length + 2 + 2 - 1) / 2 := by
        rw [List.length_drop, hlen]; omega
      have := Nat.clog_mono_right 2 e1
      have := Nat.clog_mono_right 2 e2
      rw [hlen, hc]; omega

/-- **Update** the flag at position `i` (one step per level). -/
def upd (i : ℕ) (v : Bool) : TT n → Costed (TT n)
  | .nil => do tick 1; pure .nil
  | .leaf l b => do tick 1; pure (.leaf l (if i = 0 then v else b))
  | .node s _ L R => do
    tick 1
    if i < s then do
      let L' ← upd i v L
      pure (.node s (L'.mn.or R.mn) L' R)
    else do
      let R' ← upd (i - s) v R
      pure (.node s (L.mn.or R'.mn) L R')

lemma upd_spec (v : Bool) : ∀ (t : TT n) (i : ℕ), t.WF →
    (upd i v t).val.ls = setFl t.ls i v ∧ (upd i v t).val.WF ∧ (upd i v t).val.depth = t.depth ∧
      (upd i v t).cost ≤ t.depth + 1
  | .nil, i, _ => by simp [upd, TT.ls, setFl, TT.WF, TT.depth]
  | .leaf l b, i, _ => by
    rcases i with _ | i <;> simp [upd, TT.ls, setFl, TT.WF, TT.depth]
  | .node s m L R, i, ⟨hs, hm, hL, hR⟩ => by
    obtain ⟨a1, a2, a3, a4⟩ := upd_spec v L i hL
    obtain ⟨b1, b2, b3, b4⟩ := upd_spec v R (i - s) hR
    by_cases hi : i < s
    · simp only [upd, if_pos hi, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨?_, ⟨?_, rfl, a2, hR⟩, ?_, ?_⟩
      · simp only [TT.ls, a1, setFl_append, ← hs, if_pos hi]
      · rw [a1, setFl_length, hs]
      · simp only [TT.depth, a3]
      · simp only [TT.depth]; omega
    · simp only [upd, if_neg hi, val_bind, val_pure, cost_bind, cost_tick, cost_pure]
      refine ⟨?_, ⟨hs, rfl, hL, b2⟩, ?_, ?_⟩
      · simp only [TT.ls, b1, setFl_append, ← hs, if_neg hi]
      · simp only [TT.depth, b3]
      · simp only [TT.depth]; omega

/-- Apply a list of updates `(position, flag)`. -/
def updAll : List (ℕ × Bool) → TT n → Costed (TT n)
  | [], t => pure t
  | (i, v) :: us, t => do
    let t' ← upd i v t
    updAll us t'

lemma updAll_spec : ∀ (us : List (ℕ × Bool)) (t : TT n), t.WF →
    (updAll us t).val.WF ∧ (updAll us t).val.depth = t.depth ∧
      (updAll us t).cost ≤ us.length * (t.depth + 1) ∧
      (updAll us t).val.ls = us.foldl (fun xs u => setFl xs u.1 u.2) t.ls
  | [], t, ht => by simp [updAll, ht]
  | (i, v) :: us, t, ht => by
    obtain ⟨a1, a2, a3, a4⟩ := upd_spec v t i ht
    obtain ⟨b1, b2, b3, b4⟩ := updAll_spec us _ a2
    simp only [updAll, val_bind, cost_bind, List.length_cons, List.foldl_cons]
    refine ⟨b1, by rw [b2, a3], ?_, by rw [b4, a1]⟩
    rw [a3] at b3; nlinarith

end QuiverMutation.SimpleDesc.Evict
