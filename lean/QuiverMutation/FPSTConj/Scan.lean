import QuiverMutation.FPSTConj.AG

/-!
# Scannable divides as event words, and their A'Campo–Gusein-Zade quivers

FPST = Fomin–Pylyavskyy–Shustin–Thurston, *Morsifications and mutations*, arXiv:1711.10598.

A scannable divide (FPST Def. 13.1) with `k` strands is drawn in a rectangle so that every vertical tangency is a
U-turn at the left end `x = a₁` or at the right end `x = a₂`. Up to isotopy it is determined by the word of its
**events**, scanned left to right: the caps at the left end (strands `l`, `l+1` joined), the nodes (strands `l`,
`l+1` crossing), and the caps at the right end. An event is recorded by its level `l` and whether it is a node.

**The A'Campo–Gusein-Zade diagram of a scannable divide** (FPST Def. 3.1), in terms of the event word
`ev 0, ev 1, …`:
* nodes: the node events;
* regions: the bounded components of the complement are exactly the open intervals between two consecutive events
  at the same level `l` (between strands `l` and `l+1`); a region is recorded by the position `e` of its right
  end event (its left end is `prv e`, the previous event at level `lvl e`). (The components before the first and
  after the last event at a level, and those below strand `1` and above strand `k`, reach the boundary.)
* colours: a region at level `l` is `⊕` iff `l` is even (the checkerboard colouring);
* edges: a node `x` at level `l` is a corner of the two level-`l` regions ending and starting at `x`, and of the
  level-`(l ± 1)` regions whose interval contains `x` (each once); a level-`l` region and a level-`(l+1)` region
  share a `1`-cell (a piece of strand `l+1`) iff their intervals overlap (exactly one `1`-cell).

The resulting quiver (FPST Def. 4.2) is `scanQuiver ev N`, and `scanAG_quiver` identifies it with the quiver of
the A'Campo–Gusein-Zade diagram `scanAG ev N`. This closed form was checked against an exact geometric computation
of `Q(D)` (polylines, planar arrangement, faces) on 717 random scannable divides
(`docs/formalization-survey/fpst-conj/scripts/scan.py`).
-/

namespace QuiverMutation.FPSTConj

/-- An event of a scannable divide: a node (`node = true`) or a cap (`node = false`) between the strands `lvl` and
`lvl + 1` (strands numbered bottom up from `1`). -/
structure Ev where
  node : Bool
  lvl : ℕ
  deriving DecidableEq

section events

variable (ev : ℕ → Ev)

/-- The event at position `e` has an earlier event at the same level (so `e` closes a bounded region). -/
def HasPrev (e : ℕ) : Prop := ∃ p, p < e ∧ (ev p).lvl = (ev e).lvl

instance : DecidablePred (HasPrev ev) := fun e => by unfold HasPrev; infer_instance

/-- The previous event at the level of `e` (meaningful when `HasPrev ev e`). -/
def prv (e : ℕ) : ℕ := Nat.findGreatest (fun p => p < e ∧ (ev p).lvl = (ev e).lvl) e

variable {ev}

lemma prv_spec {e : ℕ} (h : HasPrev ev e) : prv ev e < e ∧ (ev (prv ev e)).lvl = (ev e).lvl := by
  obtain ⟨p, hp, hl⟩ := h
  exact Nat.findGreatest_spec (P := fun p => p < e ∧ (ev p).lvl = (ev e).lvl) hp.le ⟨hp, hl⟩

lemma prv_lt {e : ℕ} (h : HasPrev ev e) : prv ev e < e := (prv_spec h).1

lemma prv_lvl {e : ℕ} (h : HasPrev ev e) : (ev (prv ev e)).lvl = (ev e).lvl := (prv_spec h).2

lemma prv_max {e q : ℕ} (h1 : prv ev e < q) (h2 : q < e) : (ev q).lvl ≠ (ev e).lvl := fun hl =>
  Nat.findGreatest_is_greatest (P := fun p => p < e ∧ (ev p).lvl = (ev e).lvl) h1 h2.le ⟨h2, hl⟩

lemma prv_eq_of {e p : ℕ} (hp : p < e) (hl : (ev p).lvl = (ev e).lvl)
    (hmax : ∀ q, p < q → q < e → (ev q).lvl ≠ (ev e).lvl) : prv ev e = p := by
  unfold prv
  rw [Nat.findGreatest_eq_iff]
  refine ⟨hp.le, fun _ => ⟨hp, hl⟩, fun q hq hqe hP => hmax q hq hP.1 hP.2⟩

lemma hasPrev_of {e p : ℕ} (hp : p < e) (hl : (ev p).lvl = (ev e).lvl) : HasPrev ev e := ⟨p, hp, hl⟩

variable (ev)

/-- Region sign: `⊕` (`+1`) at even levels, `⊖` (`-1`) at odd levels. -/
def sgn (l : ℕ) : ℤ := if l % 2 = 0 then 1 else -1

/-- The node at position `x` is a corner of the region ending at `e`. -/
def NR (x e : ℕ) : Prop :=
  ((ev e).lvl = (ev x).lvl ∧ (prv ev e = x ∨ e = x)) ∨
  (((ev e).lvl = (ev x).lvl + 1 ∨ (ev x).lvl = (ev e).lvl + 1) ∧ prv ev e < x ∧ x < e)

/-- The region ending at `e` (level `l`) and the region ending at `f` (level `l + 1`) share a `1`-cell. -/
def RR (e f : ℕ) : Prop := (ev f).lvl = (ev e).lvl + 1 ∧ max (prv ev e) (prv ev f) < min e f

instance (x e : ℕ) : Decidable (NR ev x e) := by unfold NR; infer_instance
instance (e f : ℕ) : Decidable (RR ev e f) := by unfold RR; infer_instance

/-- The exchange matrix entries of the quiver of a scannable divide, on labels `(true, x)` (the node at `x`) and
`(false, e)` (the region ending at `e`). -/
def qv : Bool × ℕ → Bool × ℕ → ℤ
  | (true, x), (false, e) => if NR ev x e then sgn (ev e).lvl else 0
  | (false, e), (true, x) => if NR ev x e then -sgn (ev e).lvl else 0
  | (false, e), (false, f) => (if RR ev e f then sgn (ev e).lvl else 0) - (if RR ev f e then sgn (ev f).lvl else 0)
  | (true, _), (true, _) => 0

/-- Vertex labels of the quiver: nodes `(true, x)` and regions `(false, e)` (with `e` closing a region). -/
def IsVert (N : ℕ) (v : Bool × Fin N) : Prop := if v.1 then (ev v.2).node = true else HasPrev ev v.2

instance (N : ℕ) : DecidablePred (IsVert ev N) := fun v => by unfold IsVert; infer_instance

/-- The vertex set of the quiver of the scannable divide with events `ev 0, …, ev (N-1)`. -/
abbrev SV (N : ℕ) := {v : Bool × Fin N // IsVert ev N v}

/-- The quiver `Q(D)` (FPST Def. 4.2) of the scannable divide with event word `ev 0, …, ev (N-1)`. -/
def scanQuiver (N : ℕ) : Matrix (SV ev N) (SV ev N) ℤ := fun u v => qv ev (u.1.1, u.1.2.1) (v.1.1, v.1.2.1)

/-- The A'Campo–Gusein-Zade diagram (FPST Def. 3.1) of the scannable divide with event word `ev`. -/
def scanAG (N : ℕ) : AGDiagram (SV ev N) where
  col v := if v.1.1 then .node else if (ev v.1.2).lvl % 2 = 0 then .plus else .minus
  adj u v :=
    match u.1.1, v.1.1 with
    | true, false => if NR ev u.1.2 v.1.2 then 1 else 0
    | false, true => if NR ev v.1.2 u.1.2 then 1 else 0
    | false, false => if RR ev u.1.2 v.1.2 ∨ RR ev v.1.2 u.1.2 then 1 else 0
    | true, true => 0

lemma not_RR_of_RR {e f : ℕ} (h : RR ev e f) : ¬ RR ev f e := by
  unfold RR at *; omega

/-- The quiver of the A'Campo–Gusein-Zade diagram (orientation `● → ⊕ → ⊖ → ●`, FPST Def. 4.2) is
`scanQuiver`. -/
theorem scanAG_quiver (N : ℕ) : (scanAG ev N).quiver = scanQuiver ev N := by
  ext ⟨⟨a, x⟩, hx⟩ ⟨⟨b, y⟩, hy⟩
  simp only [AGDiagram.quiver, scanAG, scanQuiver]
  cases a <;> cases b <;> simp only [qv, sgn, Bool.false_eq_true, ↓reduceIte]
  · -- region, region
    by_cases h1 : RR ev x y
    · have h2 := not_RR_of_RR ev h1
      have hl : (ev y).lvl = (ev x).lvl + 1 := h1.1
      by_cases hp : (ev x).lvl % 2 = 0
      · have : ¬ (ev y).lvl % 2 = 0 := by omega
        simp [h1, h2, hp, this]
      · have : (ev y).lvl % 2 = 0 := by omega
        simp [h1, h2, hp, this]
    · by_cases h2 : RR ev y x
      · have hl : (ev x).lvl = (ev y).lvl + 1 := h2.1
        by_cases hp : (ev y).lvl % 2 = 0
        · have : ¬ (ev x).lvl % 2 = 0 := by omega
          simp [h1, h2, hp, this]
        · have : (ev x).lvl % 2 = 0 := by omega
          simp [h1, h2, hp, this]
      · simp [h1, h2]; split_ifs <;> simp
  · -- region, node
    by_cases h : NR ev y x <;> by_cases hp : (ev x).lvl % 2 = 0 <;> simp [h, hp]
  · -- node, region
    by_cases h : NR ev x y <;> by_cases hp : (ev y).lvl % 2 = 0 <;> simp [h, hp]

end events

/-! ### Scannable divides (FPST Def. 13.1) -/

/-- A scannable divide, by its left caps, crossings and right caps (levels; FPST Def. 13.1). -/
structure ScanDivide where
  /-- levels of the caps at the left end -/
  L : List ℕ
  /-- levels of the crossings, scanned left to right -/
  w : List ℕ
  /-- levels of the caps at the right end -/
  R : List ℕ

namespace ScanDivide

/-- The event at position `x`: left caps, then crossings (nodes), then right caps. -/
def ev (D : ScanDivide) (x : ℕ) : Ev :=
  if x < D.L.length then ⟨false, D.L.getD x 0⟩
  else if x < D.L.length + D.w.length then ⟨true, D.w.getD (x - D.L.length) 0⟩
  else ⟨false, D.R.getD (x - D.L.length - D.w.length) 0⟩

/-- The number of events. -/
def N (D : ScanDivide) : ℕ := D.L.length + D.w.length + D.R.length

lemma getD_of_forall {l : List ℕ} {a x : ℕ} (h : ∀ y ∈ l, y = a) (hx : x < l.length) : l.getD x 0 = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; exact h _ (List.getElem_mem hx)

lemma ev_node_iff (D : ScanDivide) (x : ℕ) :
    (D.ev x).node = true ↔ D.L.length ≤ x ∧ x < D.L.length + D.w.length := by
  unfold ev; split_ifs <;> simp <;> omega

/-- If all levels equal `a`, every event (in range) is at level `a`. -/
lemma ev_lvl_of_forall (D : ScanDivide) {a x : ℕ} (h : ∀ l ∈ D.L ++ D.w ++ D.R, l = a) (hx : x < D.N) :
    (D.ev x).lvl = a := by
  unfold ev N at *
  have hL : ∀ y ∈ D.L, y = a := fun y hy => h y (by simp [hy])
  have hw : ∀ y ∈ D.w, y = a := fun y hy => h y (by simp [hy])
  have hR : ∀ y ∈ D.R, y = a := fun y hy => h y (by simp [hy])
  split_ifs with h1 h2
  · exact getD_of_forall hL h1
  · exact getD_of_forall hw (by omega)
  · exact getD_of_forall hR (by omega)

/-- Validity with `k` strands (FPST Def. 13.1): all levels in `[1, k-1]`; at each end the caps are at pairwise
non-adjacent levels (a strand is capped at most once at each end), listed increasingly. -/
def Valid (k : ℕ) (D : ScanDivide) : Prop :=
  (∀ l ∈ D.L ++ D.w ++ D.R, 1 ≤ l ∧ l + 1 ≤ k) ∧ D.L.Pairwise (fun a b => a + 2 ≤ b) ∧
    D.R.Pairwise (fun a b => a + 2 ≤ b)

/-- The vertex set of `Q(D)`. -/
abbrev V (D : ScanDivide) := SV D.ev D.N

/-- The quiver `Q(D)` of a scannable divide (FPST Def. 4.2). -/
def quiver (D : ScanDivide) : Matrix D.V D.V ℤ := scanQuiver D.ev D.N

/-- The A'Campo–Gusein-Zade diagram of a scannable divide (FPST Def. 3.1). -/
def ag (D : ScanDivide) : AGDiagram D.V := scanAG D.ev D.N

theorem ag_quiver (D : ScanDivide) : D.ag.quiver = D.quiver := scanAG_quiver _ _

end ScanDivide

end QuiverMutation.FPSTConj
