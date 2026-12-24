import QuiverMutation.SimpleDesc.EvictCostEnt
import QuiverMutation.SimpleDesc.EvictSort5Final

/-!
# LEVICT costs: admission and the sort of the new component (steps 4–5)

* `sortC` (step 5): the component `C` of the entrant by `bfs`, the pairings on `C` (`pval`), the affine/PD decision from
  the maintained `G b`, LEVICT4c's oracle `EvictSort5.sortBlockC` for the bulk endpoint, the height check, and — for a
  PD component whose endpoint fails the check — the checked replay `replayC` with a tournament tree.
  `sortC_val`: the value is `sortJ c F C b W` (via `EvictSort5.sortJ_eq_bulk`, `EvictSort5.sortBlockC_val`,
  `replayC_val`).
* `admC` (steps 4–5): insertion of `x` into the arrays, the admission firing, the height check, `sortC`, and the new
  call state with LEVICT's residence totals `newR`. `admC_val`.
* Support lemmas: every sort changes `W` only on the sorted component (`sortJ_supp`).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-! ### Supports -/

lemma corrLoop_supp (c : Ctx n) (J : Finset (Fin n)) :
    ∀ (k : ℕ) (W W' : Vec n), c.corrLoop J k W = some W' → ∀ l, l ∉ J → W' l = W l
  | 0, _, _, h => by simp [Ctx.corrLoop] at h
  | k + 1, W, W', h => by
    intro l hl
    unfold Ctx.corrLoop at h
    rcases hf : (List.finRange n).find? (fun m => decide (m ∈ J) && decide (0 < c.p W m)) with _ | m <;>
      rw [hf] at h
    · simp only [Option.some.injEq] at h; rw [h]
    · have hmJ : m ∈ J := by
        have := List.find?_some hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
      rw [corrLoop_supp c J k _ _ h l hl]
      have hlm : l ≠ m := fun e => hl (e ▸ hmJ)
      simp [Ctx.fire, ev, Pi.single_apply, hlm]

lemma pdSort_supp (c : Ctx n) (C : Finset (Fin n)) :
    ∀ (k : ℕ) (W W' : Vec n), c.pdSort C k W = .cont W' → ∀ l, l ∉ C → W' l = W l
  | 0, _, _, h => by simp [Ctx.pdSort] at h
  | k + 1, W, W', h => by
    intro l hl
    unfold Ctx.pdSort at h
    rcases hf : (List.finRange n).find? (fun m => decide (m ∈ C) && decide (0 < c.p W m)) with _ | m <;>
      rw [hf] at h
    · simp only [PO.cont.injEq] at h; rw [h]
    · have hmC : m ∈ C := by
        have := List.find?_some hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
      simp only at h
      unfold Ctx.chk at h
      rcases hh : hcheck c.H (c.ht (c.fire W m)) with _ | ε | _ <;> rw [hh] at h <;> simp only [PO.bind] at h
      · rw [pdSort_supp c C k _ _ h l hl]
        have hlm : l ≠ m := fun e => hl (e ▸ hmC)
        simp [Ctx.fire, ev, Pi.single_apply, hlm]
      · cases h
      · cases h

lemma bulkJ_supp (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W W' : Vec n)
    (h : EvictSort5.bulkJ c F C b W = some W') : ∀ l, l ∉ C → W' l = W l := by
  intro l hl
  unfold EvictSort5.bulkJ at h
  split_ifs at h with h1 h2 h3
  · simp only [Option.some.injEq] at h; rw [h]
  · rw [corrLoop_supp c C _ _ _ h l hl]
    simp [EvictSort5.foldT_supp c (EvictSort5.marks_supp C b) W l hl]
  · simp only [Option.some.injEq] at h
    rw [← h]
    push Not at h2
    obtain ⟨m, hmC, hm⟩ := h2
    have hf : ((List.finRange n).find? (fun l => decide (l ∈ C) && decide (0 < c.p W l))).isSome := by
      rw [List.find?_isSome]; exact ⟨m, List.mem_finRange m, by simp [hmC, hm]⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hf
    have hiC : i ∈ C := by
      have := List.find?_some hi; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1
    have hli : l ≠ i := fun e => hl (e ▸ hiC)
    simp [Ctx.reflW, hi, ev, Pi.single_apply, hli, Ctx.marks, hl]
  · rw [corrLoop_supp c C _ _ _ h l hl]

lemma sortJ_supp (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W W' : Vec n) (h : sortJ c F C b W = .cont W') :
    ∀ l, l ∉ C → W' l = W l := by
  intro l hl
  rw [EvictSort5.sortJ_eq_bulk] at h
  split_ifs at h with h1 h2
  · simp only [PO.cont.injEq] at h; rw [h]
  · rcases hb : EvictSort5.bulkJ c F C b W with _ | W2 <;> rw [hb] at h
    · cases h
    · simp only [Ctx.chk] at h
      rcases hh : hcheck c.H (c.ht W2) with _ | ε | _ <;> rw [hh] at h <;> simp only at h
      · simp only [PO.cont.injEq] at h; rw [← h]; exact bulkJ_supp c F C b W W2 hb l hl
      · cases h
      · cases h
  · rcases hb : EvictSort5.bulkJ c F C b W with _ | W2 <;> rw [hb] at h
    · cases h
    · simp only at h
      rcases hh : hcheck c.H (c.ht W2) with _ | ε | _ <;> rw [hh] at h <;> simp only at h
      · simp only [PO.cont.injEq] at h; rw [← h]; exact bulkJ_supp c F C b W W2 hb l hl
      · exact rp_supp (F.rep.ok.play c C _ W) h l hl
      · exact rp_supp (F.rep.ok.play c C _ W) h l hl

/-! ### Step 5 -/

/-- **Step 5, costed**: `bfs`; the pairings on `C` and the two tests on them (`Σ_{j∈C} (2 len j + 5) + 1`); the oracle;
the height check (`n + 1`); for a failed PD endpoint the list of `C` with positions and the tree (`n + 2|C| + 2`) and
the replay. -/
def sortC (c : Ctx n) (F : EvFuel) (A' : Finset (Fin n)) (x : Fin n) (b g W1 : Vec n) (hY1 : ℤ) (D3 : Dat n) :
    Costed (PO n) := do
  let r ← bfs D3 (2 * n + 1) [x] {x} [x]
  tick ((r.2.map fun j => 2 * D3.len j + 5).sum + 1)
  if ∀ l ∈ r.1, g l = 0 then
    if ∀ l ∈ r.1, pval c A' D3 l ≤ 0 then pure (.cont W1)
    else do
      let o ← EvictSort5.sortBlockC c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
      match o with
      | none => pure .oof
      | some W2 => do
        tick (n + 1)
        pure (c.chk W2)
  else do
    let o ← EvictSort5.sortBlockC c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
    match o with
    | none => pure .oof
    | some W2 => do
      tick (n + 1)
      match hcheck c.H (c.ht W2) with
      | .cont => pure (.cont W2)
      | _ => do
        tick (n + 2 * r.2.length + 2)
        replayC c (fun j => if j ∈ r.1 then D3.rl j else []) (fun u => (toL r.1).idxOf u) F.pd W1
          (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
          (build (fun u => decide (0 < (fun j => if j ∈ r.1 then pval c A' D3 j else 0) u)) (toL r.1))

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Step 5, value**: `sortC` computes LEVICT's `sortJ` on the component of `x`. -/
theorem sortC_val {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) (hrep : F.rep = Rep.least)
    {A' : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ A') {b g W1 : Vec n} (hgi : GI c A' b) (hg : ∀ l ∈ A', g l = gb c.G b l) {hY1 : ℤ}
    (hhY : hY1 = c.ht W1) {D3 : Dat n} (hD : DI c W1 A' D3) :
    (sortC c F A' x b g W1 hY1 D3).val = sortJ c F (Phase.comp c.G A' x) b W1 := by
  obtain ⟨hb1, hb2, hb3⟩ := bfs_comp hD.pk hx
  set C := Phase.comp c.G A' x with hC
  have hCA : C ⊆ A' := Phase.comp_subset c.G A' hx
  have hpv : ∀ j ∈ C, (fun j => if j ∈ C then pval c A' D3 j else 0) j = c.p W1 j := fun j hj => by
    simp only [if_pos hj]; exact pval_eq hD j
  have hnbr : ∀ j ∈ C, ∀ l, l ∈ D3.rl j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0) := fun j hj l => by
    rw [mem_rl hD.pk]
    constructor
    · rintro ⟨hlA, hlj, hG⟩
      exact ⟨Phase.comp_closed c.G A' hj hlA (by rwa [c.gsym]), hlj, hG⟩
    · rintro ⟨hlC, hlj, hG⟩; exact ⟨hCA hlC, hlj, hG⟩
  set r := (bfs D3 (2 * n + 1) [x] {x} [x]).val with hr
  have hr1 : r.1 = C := hb1
  have hB : EvictSort5.BlkOK c C W1 r.2 D3.rl (fun j => if j ∈ C then pval c A' D3 j else 0) :=
    ⟨hb2, fun l => by rw [← List.mem_toFinset, hb3], hnbr, fun j _ => rl_nodup hD.pk j, hpv⟩
  have horc := EvictSort5.sortBlockC_val hU hFr hcp hgi hx hB hhY hF
  have haff : (∀ l ∈ C, g l = 0) ↔ (∀ l ∈ C, gb c.G b l = 0) := by
    constructor
    · intro h l hl; rw [← hg l (hCA hl)]; exact h l hl
    · intro h l hl; rw [hg l (hCA hl)]; exact h l hl
  have hpos : (∀ l ∈ C, pval c A' D3 l ≤ 0) ↔ (∀ l ∈ C, c.p W1 l ≤ 0) := by
    constructor
    · intro h l hl; rw [← pval_eq hD]; exact h l hl
    · intro h l hl; rw [pval_eq hD]; exact h l hl
  simp only [sortC, val_bind, val_tick, ← hr, hr1]
  rw [EvictSort5.sortJ_eq_bulk]
  by_cases h1 : ∀ l ∈ C, gb c.G b l = 0
  · rw [if_pos (haff.2 h1), if_pos h1]
    by_cases h2 : ∀ l ∈ C, c.p W1 l ≤ 0
    · rw [if_pos (hpos.2 h2), if_pos h2]; rfl
    · rw [if_neg (fun h => h2 (hpos.1 h)), if_neg h2]
      simp only [val_bind]
      rw [horc]
      rcases EvictSort5.bulkJ c F C b W1 with _ | W2 <;> rfl
  · rw [if_neg (fun h => h1 (haff.1 h)), if_neg h1]
    simp only [val_bind]
    rw [horc]
    rcases hbk : EvictSort5.bulkJ c F C b W1 with _ | W2
    · rfl
    · simp only [val_bind, val_tick]
      rcases hcheck c.H (c.ht W2) with _ | ε | _
      · rfl
      all_goals
        simp only [val_bind, val_tick]
        have hnb : NbOK c C (fun j => if j ∈ C then D3.rl j else []) := fun j hj => by
          simp only [if_pos hj]; exact ⟨rl_nodup hD.pk j, hnbr j hj⟩
        obtain ⟨bl, bw, -⟩ := build_spec (fun u => decide (0 < (fun j => if j ∈ C then pval c A' D3 j else 0) u))
          (toL C).length (toL C) le_rfl
        rw [hrep]
        exact replayC_val hnb F.pd W1 _ hY1 _ ⟨bw, bl, fun u _ => rfl, hpv, hhY⟩

end Val

/-! ### Steps 4–5 -/

/-- **Admission, costed**: insertion of `x` into the arrays (`3n + 1`), the firing with its height check
(`2 len x + 8`), step 5 (`sortC`), and the commit of the sort to `R` and `h(Y)` (`2n + 2`). Returns the selection
outcome, the data and `h(Y)`. -/
def admTail (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n) (A : Finset (Fin n))
    (b g : Vec n) (D1 : Dat n) (hY : ℤ) : HC → Costed (SR n × Dat n × ℤ)
  | .stop ε => pure (.stop (s.W + pval c (insert x A) (D1.ins c x) x • ev x) ε, D1.ins c x, hY)
  | .rej => pure (.rej, D1.ins c x, hY)
  | .cont => do
    let r ← sortC c F (insert x A) x b g (s.W + pval c (insert x A) (D1.ins c x) x • ev x)
      (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
      ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x))
    match r with
    | .cont W' => do
      tick (2 * n + 2)
      pure (.next ⟨W', insert x A, newR (insert x A) x s.R s.W W', s.k + 1, snap, insert x srv⟩,
        ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x)).addW
          (s.W + pval c (insert x A) (D1.ins c x) x • ev x) W', c.ht W')
    | .stop W' ε => pure (.stop W' ε, D1, hY)
    | .reset _ _ => pure (.oof, D1, hY)
    | .rej => pure (.rej, D1, hY)
    | .oof => pure (.oof, D1, hY)

/-- **Admission, costed**: insertion of `x` into the arrays (`3n + 1`), the firing with its height check
(`2 len x + 8`), step 5 (`sortC`), and the commit of the sort to `R` and `h(Y)` (`2n + 2`). Returns the selection
outcome, the data and `h(Y)`. -/
def admC (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n) (A : Finset (Fin n))
    (b g : Vec n) (D1 : Dat n) (hY : ℤ) : Costed (SR n × Dat n × ℤ) := do
  tick (3 * n + 1)
  tick (2 * (D1.ins c x).len x + 8)
  admTail c F s snap srv x A b g D1 hY (hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x))

section Val2

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Steps 4–5, value**: the continuation of LEVICT's `admitStep` after pruning, with the data invariant, the
residence totals and `h(Y)` of the next selection state. -/
theorem admC_val {F : EvFuel} (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr) (hrep : F.rep = Rep.least) {s : St n}
    {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    (hR : ∀ l, D1.R l = if l ∈ A then s.R l else 0) {hY : ℤ} (hhY : hY = c.ht s.W) :
    (admC c F s snap srv x A b g D1 hY).val.1 =
      (match (c.chk (c.fire s.W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b) with
        | .cont W' => .next ⟨W', insert x A, newR (insert x A) x s.R s.W W', s.k + 1, snap, insert x srv⟩
        | .stop W' ε => .stop W' ε
        | .reset _ _ => .oof
        | .rej => .rej
        | .oof => .oof) ∧
    ∀ s', (admC c F s snap srv x A b g D1 hY).val.1 = .next s' →
      DI c s'.W s'.A (admC c F s snap srv x A b g D1 hY).val.2.1 ∧
      (admC c F s snap srv x A b g D1 hY).val.2.1.R = s'.R ∧ (admC c F s snap srv x A b g D1 hY).val.2.2 = c.ht s'.W := by
  have hD2 := hD.ins hxA
  have ha : pval c (insert x A) (D1.ins c x) x = c.p s.W x := pval_eq hD2 x
  have hfire : c.fire s.W x = s.W + pval c (insert x A) (D1.ins c x) x • ev x := by rw [ha]; rfl
  have hht : c.ht (s.W + pval c (insert x A) (D1.ins c x) x • ev x) =
      hY - pval c (insert x A) (D1.ins c x) x * c.h x := by rw [ht_fire, hhY]
  simp only [admC, val_bind, val_tick]
  rw [hfire, Ctx.chk, hht]
  rcases hh : hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x) with _ | ε | _
  · simp only [admTail, PO.bind, val_bind]
    set W1 := s.W + pval c (insert x A) (D1.ins c x) x • ev x with hW1
    have hD3 : DI c W1 (insert x A) ((D1.ins c x).addW s.W W1) := hD2.addW fun l hl => by
      have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
      simp [hW1, ev, Pi.single_apply, hlx]
    rw [sortC_val hU hFr hcp hF hrep (mem_insert_self x A) hgi hg hht.symm hD3]
    rcases hsj : sortJ c F (Phase.comp c.G (insert x A) x) b W1 with W' | ⟨W', ε⟩ | _ | _ | _
    · simp only [val_bind, val_tick, val_pure]
      refine ⟨by first | trivial | rfl, fun s' hs' => ?_⟩
      simp only [SR.next.injEq] at hs'
      subst hs'
      have hsupp := sortJ_supp c F _ b W1 W' hsj
      have hCA : Phase.comp c.G (insert x A) x ⊆ insert x A := Phase.comp_subset c.G _ (mem_insert_self x A)
      have hoff : ∀ l, l ∉ insert x A → W' l = W1 l := fun l hl => hsupp l (fun h => hl (hCA h))
      refine ⟨hD3.addW hoff, ?_, rfl⟩
      funext l
      simp only [Dat.addW, Dat.ins, hR l, newR]
      by_cases hl : l ∈ insert x A
      · rw [if_pos hl]
        by_cases hlx : l = x
        · subst hlx; rw [if_neg hxA, if_pos rfl]; ring
        · rw [if_neg hlx, if_pos ((mem_insert.1 hl).resolve_left hlx)]; ring
      · rw [if_neg hl, if_neg (fun h => hl (mem_insert_of_mem h)), hoff l hl]
        have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
        simp [hW1, ev, Pi.single_apply, hlx]
    all_goals simp
  · exact ⟨by simp [admTail, PO.bind], fun s' h => by simp [admTail] at h⟩
  · exact ⟨by simp [admTail, PO.bind], fun s' h => by simp [admTail] at h⟩

end Val2

end QuiverMutation.SimpleDesc.Evict
