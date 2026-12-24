import QuiverMutation.SimpleDesc.EvictCostWOrc
import QuiverMutation.SimpleDesc.EvictCostAdmCost

/-!
# LEVB3 costs: step 5 with the refined oracle, the worklist replay and the incidence of the fold

* `sortCW O` (step 5): the component `C` of the entrant by `bfs`, the pairings on `C` (`pval`), the affine/PD decision
  from the maintained `G b`, the oracle `O.sort` for the bulk endpoint, the height check; for a continuing affine fold
  with positive level the largeness test `O.large` (the incidence `|C|` of a large continuing fold, as `foldInc`);
  for a PD component whose endpoint fails the check the worklist replay `repC` over `toL C` with the sorted
  neighbour lists (`(D3.rl l).insertionSort`).
  `sortCW_val`: the value is `(sortJ c F C b W, foldInc c F C b W)` when `F.rep = Rep.work`.
* `admCW` (steps 4–5): as LEVICT4d's `admC`, also returning the incidence (`0` unless the admission firing passes
  its check). `admCW_val`.
* `sortJR_supp`: with any replay a continuing sort changes `W` only on the component.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-- **Step 5, costed** (oracle `O`): `bfs`; the pairings on `C` and the two tests (`Σ_{j∈C} (2 len j + 5) + 1`); the
oracle; the height check (`n + 1`); for a continuing affine fold the level (`2|C| + 1`) and, if it is positive, the
largeness test; for a failed PD endpoint the list `toL C` (`n + 1`) and the worklist replay. Returns the outcome and
the incidence. -/
def sortCW (O : Orc) (c : Ctx n) (F : EvFuel) (A' : Finset (Fin n)) (x : Fin n) (b g W1 : Vec n) (hY1 : ℤ)
    (D3 : Dat n) : Costed (PO n × ℕ) := do
  let r ← bfs D3 (2 * n + 1) [x] {x} [x]
  tick ((r.2.map fun j => 2 * D3.len j + 5).sum + 1)
  if ∀ l ∈ r.1, g l = 0 then
    if ∀ l ∈ r.1, pval c A' D3 l ≤ 0 then pure (.cont W1, 0)
    else do
      let o ← O.sort c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
      match o with
      | none => pure (.oof, 0)
      | some W2 => do
        tick (n + 1)
        match hcheck c.H (c.ht W2) with
        | .cont => do
          tick (2 * r.2.length + 1)
          if 0 < -(r.2.map fun l => b l * (if l ∈ r.1 then pval c A' D3 l else 0)).sum then do
            let lg ← O.large c r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0)
            pure (.cont W2, if lg then r.2.length else 0)
          else pure (.cont W2, 0)
        | .stop ε => pure (.stop W2 ε, 0)
        | .rej => pure (.rej, 0)
  else do
    let o ← O.sort c F r.1 b W1 r.2 D3.rl (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1
    match o with
    | none => pure (.oof, 0)
    | some W2 => do
      tick (n + 1)
      match hcheck c.H (c.ht W2) with
      | .cont => pure (.cont W2, 0)
      | _ => do
        tick (n + 1)
        let o ← repC c r.1 (fun l => (D3.rl l).insertionSort (· ≤ ·)) (n * F.pd) W1
          (fun j => if j ∈ r.1 then pval c A' D3 j else 0) hY1 (toL r.1)
        pure (o, 0)

/-- A continuing checked play changes `W` only on `C`. -/
lemma rp_suppW {c : Ctx n} {C : Finset (Fin n)} {W : Vec n} {o : PO n} (h : RP c C W o) :
    ∀ W', o = .cont W' → ∀ l, l ∉ C → W' l = W l := by
  induction h with
  | done hs => intro W' e; cases e; intro l _; rfl
  | @step W l o hlC hpos hc _ ih =>
    intro W' e m hm
    rw [ih W' e m hm]
    have : m ≠ l := fun e => hm (e ▸ hlC)
    simp [Ctx.fire, ev, this]
  | halt hl hp hc => intro W' e; exact absurd e (hc W')
  | oof => intro W' e; cases e

/-- A continuing step 5 (any replay) changes `W` only on `C`. -/
lemma sortJR_supp (c : Ctx n) (F : EvFuel) (C : Finset (Fin n)) (b W W' : Vec n)
    (h : sortJ c F C b W = .cont W') : ∀ l, l ∉ C → W' l = W l := by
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
      · exact rp_suppW (F.rep.ok.play c C F.pd W) W' h l hl
      · exact rp_suppW (F.rep.ok.play c C F.pd W) W' h l hl

/-- The level from the block list. -/
lemma levL_eq {c : Ctx n} {C : Finset (Fin n)} {L : List (Fin n)} (hnd : L.Nodup) (hL : L.toFinset = C)
    (b W pv : Vec n) (hpv : ∀ l ∈ C, pv l = c.p W l) :
    -(L.map fun l => b l * (if l ∈ C then pv l else 0)).sum = c.lev C (Ctx.marks C b) W := by
  unfold Ctx.lev
  rw [← List.sum_toFinset _ hnd, hL]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  simp [Ctx.marks, hl, hpv l hl]

/-- The pairing list of the oracle (`pvC`). -/
abbrev pvC (c : Ctx n) (A' C : Finset (Fin n)) (D3 : Dat n) : Vec n := fun j => if j ∈ C then pval c A' D3 j else 0

section Val

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Step 5, value**: `sortCW` computes LEVICT's `sortJ` (worklist replay) on the component of `x`, and the incidence
`foldInc` of the sort. -/
theorem sortCW_val (O : Orc) {F : EvFuel} (hR : F.rep = Rep.work) (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)
    {A' : Finset (Fin n)} {x : Fin n} (hx : x ∈ A') {b g W1 : Vec n} (hgi : GI c A' b)
    (hg : ∀ l ∈ A', g l = gb c.G b l) {hY1 : ℤ} (hhY : hY1 = c.ht W1) {D3 : Dat n} (hD : DI c W1 A' D3) :
    (sortCW O c F A' x b g W1 hY1 D3).val =
      (sortJ c F (Phase.comp c.G A' x) b W1, foldInc c F (Phase.comp c.G A' x) b W1) := by
  have hc := ctxOK_of_frame hU hFr hcp
  obtain ⟨hb1, hb2, hb3⟩ := bfs_comp hD.pk hx
  set C := Phase.comp c.G A' x with hC
  have hCA : C ⊆ A' := Phase.comp_subset c.G A' hx
  have hpv : ∀ j ∈ C, pvC c A' C D3 j = c.p W1 j := fun j hj => by
    simp only [pvC, if_pos hj]; exact pval_eq hD j
  have hnbr : ∀ j ∈ C, ∀ l, l ∈ D3.rl j ↔ (l ∈ C ∧ l ≠ j ∧ c.G j l ≠ 0) := fun j hj l => by
    rw [mem_rl hD.pk]
    constructor
    · rintro ⟨hlA, hlj, hG⟩
      exact ⟨Phase.comp_closed c.G A' hj hlA (by rwa [c.gsym]), hlj, hG⟩
    · rintro ⟨hlC, hlj, hG⟩; exact ⟨hCA hlC, hlj, hG⟩
  set r := (bfs D3 (2 * n + 1) [x] {x} [x]).val with hr
  have hr1 : r.1 = C := hb1
  have hB : EvictSort5.BlkOK c C W1 r.2 D3.rl (pvC c A' C D3) :=
    ⟨hb2, fun l => by rw [← List.mem_toFinset, hb3], hnbr, fun j _ => rl_nodup hD.pk j, hpv⟩
  have horc := O.sort_val hU hFr hcp hgi hx hB hhY hF
  have haff : (∀ l ∈ C, g l = 0) ↔ (∀ l ∈ C, gb c.G b l = 0) := by
    constructor
    · intro h l hl; rw [← hg l (hCA hl)]; exact h l hl
    · intro h l hl; rw [hg l (hCA hl)]; exact h l hl
  have hpos : (∀ l ∈ C, pval c A' D3 l ≤ 0) ↔ (∀ l ∈ C, c.p W1 l ≤ 0) := by
    constructor
    · intro h l hl; rw [← pval_eq hD]; exact h l hl
    · intro h l hl; rw [pval_eq hD]; exact h l hl
  have hlev := levL_eq hb2 hb3 b W1 (pval c A' D3) (fun l _ => pval_eq hD l)
  have hlen : r.2.length = C.card := by rw [← List.toFinset_card_of_nodup hb2, hb3]
  simp only [sortCW, val_bind, val_tick, ← hr, hr1]
  rw [hlev, EvictSort5.sortJ_eq_bulk]
  by_cases h1 : ∀ l ∈ C, gb c.G b l = 0
  · rw [if_pos (haff.2 h1), if_pos h1]
    by_cases h2 : ∀ l ∈ C, c.p W1 l ≤ 0
    · have hfi : foldInc c F C b W1 = 0 := by unfold foldInc; rw [if_neg (fun h => h.2.1 h2)]
      rw [if_pos (hpos.2 h2), if_pos h2, hfi]; rfl
    · rw [if_neg (fun h => h2 (hpos.1 h)), if_neg h2]
      simp only [val_bind]
      rw [horc]
      have hbk : EvictSort5.bulkJ c F C b W1 = if 0 < c.lev C (Ctx.marks C b) W1 then
          c.corrLoop C F.corr (W1 + c.foldT C (Ctx.marks C b) W1)
          else some (c.reflW C (Ctx.marks C b) W1) := by
        unfold EvictSort5.bulkJ; rw [if_pos h1, if_neg h2]
      by_cases h3 : 0 < c.lev C (Ctx.marks C b) W1
      · rw [hbk, if_pos h3]
        rcases hcl : c.corrLoop C F.corr (W1 + c.foldT C (Ctx.marks C b) W1) with _ | W2
        · have hfi : foldInc c F C b W1 = 0 := by
            unfold foldInc; split_ifs <;> simp [hcl]
          rw [hfi]; rfl
        · rcases hh : hcheck c.H (c.ht W2) with _ | ε | _
          · simp only [val_bind, val_tick, Ctx.chk, hh, if_pos h3, val_pure]
            rw [O.large_val hc hgi hx hB h1, ← hC]
            by_cases h4 : IsLarge c C (Ctx.marks C b) W1
            · have hfi : foldInc c F C b W1 = C.card := by
                unfold foldInc; rw [if_pos ⟨h1, h2, h3, h4⟩, hcl]; simp [hh, isContB]
              rw [hfi]; simp [h4, hlen]
            · have hfi : foldInc c F C b W1 = 0 := by
                unfold foldInc; rw [if_neg (fun h => h4 h.2.2.2)]
              rw [hfi]; simp [h4]
          · have hfi : foldInc c F C b W1 = 0 := by
              unfold foldInc; split_ifs <;> simp [hcl, hh, isContB]
            simp only [val_bind, val_tick, Ctx.chk, hh, val_pure, hfi]
          · have hfi : foldInc c F C b W1 = 0 := by
              unfold foldInc; split_ifs <;> simp [hcl, hh, isContB]
            simp only [val_bind, val_tick, Ctx.chk, hh, val_pure, hfi]
      · have hfi : foldInc c F C b W1 = 0 := by unfold foldInc; rw [if_neg (fun h => h3 h.2.2.1)]
        rw [hbk, if_neg h3, hfi]
        rcases hh : hcheck c.H (c.ht (c.reflW C (Ctx.marks C b) W1)) with _ | ε | _
        · simp only [val_bind, val_tick, Ctx.chk, hh, if_neg h3, val_pure]
        · simp only [val_bind, val_tick, Ctx.chk, hh, val_pure]
        · simp only [val_bind, val_tick, Ctx.chk, hh, val_pure]
  · have hfi : foldInc c F C b W1 = 0 := by unfold foldInc; rw [if_neg (fun h => h1 h.1)]
    rw [if_neg (fun h => h1 (haff.1 h)), if_neg h1, hfi]
    simp only [val_bind]
    rw [horc]
    rcases hbk : EvictSort5.bulkJ c F C b W1 with _ | W2
    · rfl
    · simp only [val_bind, val_tick]
      rcases hcheck c.H (c.ht W2) with _ | ε | _
      · rfl
      all_goals
        simp only [val_bind, val_tick, val_pure]
        have hnb : ∀ l ∈ C, (D3.rl l).insertionSort (· ≤ ·) = nbL c C l := fun l hl =>
          isort_nbL (rl_nodup hD.pk l) (hnbr l hl)
        rw [repC_val hnb (n * F.pd) W1 _ hY1 (toL C) hpv hhY, hR]
        rfl

end Val

/-! ### Steps 4–5 -/

/-- The tail of an admission after the height check of the entrant's firing: step 5 (`sortCW`) and the commit of the
sort to `R` and `h(Y)` (`2n + 2`). Returns the selection outcome, the data, `h(Y)` and the incidence. -/
def admTailW (O : Orc) (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) : HC → Costed (SR n × Dat n × ℤ × ℕ)
  | .stop ε => pure (.stop (s.W + pval c (insert x A) (D1.ins c x) x • ev x) ε, D1.ins c x, hY, 0)
  | .rej => pure (.rej, D1.ins c x, hY, 0)
  | .cont => do
    let r ← sortCW O c F (insert x A) x b g (s.W + pval c (insert x A) (D1.ins c x) x • ev x)
      (hY - pval c (insert x A) (D1.ins c x) x * c.h x)
      ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x))
    match r.1 with
    | .cont W' => do
      tick (2 * n + 2)
      pure (.next ⟨W', insert x A, newR (insert x A) x s.R s.W W', s.k + 1, snap, insert x srv⟩,
        ((D1.ins c x).addW s.W (s.W + pval c (insert x A) (D1.ins c x) x • ev x)).addW
          (s.W + pval c (insert x A) (D1.ins c x) x • ev x) W', c.ht W', r.2)
    | .stop W' ε => pure (.stop W' ε, D1, hY, r.2)
    | .reset _ _ => pure (.oof, D1, hY, r.2)
    | .rej => pure (.rej, D1, hY, r.2)
    | .oof => pure (.oof, D1, hY, r.2)

/-- **Admission, costed** (oracle `O`): insertion of `x` into the arrays (`3n + 1`), the firing with its height
check (`2 len x + 8`), and the tail. -/
def admCW (O : Orc) (c : Ctx n) (F : EvFuel) (s : St n) (snap srv : Finset (Fin n)) (x : Fin n)
    (A : Finset (Fin n)) (b g : Vec n) (D1 : Dat n) (hY : ℤ) : Costed (SR n × Dat n × ℤ × ℕ) := do
  tick (3 * n + 1)
  tick (2 * (D1.ins c x).len x + 8)
  admTailW O c F s snap srv x A b g D1 hY (hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x))

section Val2

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hFr : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hcp : choosePair c.E c.h = some (x₀, c.y))
include hU hFr hcp

/-- **Steps 4–5, value**: the continuation of LEVICT's `admitStep` after pruning, the incidence of the sort (`0` if
the entrant's firing fails its check), and the data invariant, the residence totals and `h(Y)` of the next state. -/
theorem admCW_val (O : Orc) {F : EvFuel} (hR : F.rep = Rep.work) (hF : 4 * n ^ 2 < F.pd ∧ 96 * n ^ 2 < F.corr)
    {s : St n} {snap srv : Finset (Fin n)} {x : Fin n} {A : Finset (Fin n)} (hxA : x ∉ A) {b g : Vec n}
    (hgi : GI c (insert x A) b) (hg : ∀ l ∈ insert x A, g l = gb c.G b l) {D1 : Dat n} (hD : DI c s.W A D1)
    (hRD : ∀ l, D1.R l = if l ∈ A then s.R l else 0) {hY : ℤ} (hhY : hY = c.ht s.W) :
    (admCW O c F s snap srv x A b g D1 hY).val.1 =
      (match (c.chk (c.fire s.W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b) with
        | .cont W' => .next ⟨W', insert x A, newR (insert x A) x s.R s.W W', s.k + 1, snap, insert x srv⟩
        | .stop W' ε => .stop W' ε
        | .reset _ _ => .oof
        | .rej => .rej
        | .oof => .oof) ∧
    (admCW O c F s snap srv x A b g D1 hY).val.2.2.2 =
      (if isContB (hcheck c.H (c.ht (c.fire s.W x))) = true then
        foldInc c F (Phase.comp c.G (insert x A) x) b (c.fire s.W x) else 0) ∧
    ∀ s', (admCW O c F s snap srv x A b g D1 hY).val.1 = .next s' →
      DI c s'.W s'.A (admCW O c F s snap srv x A b g D1 hY).val.2.1 ∧
      (admCW O c F s snap srv x A b g D1 hY).val.2.1.R = s'.R ∧
      (admCW O c F s snap srv x A b g D1 hY).val.2.2.1 = c.ht s'.W := by
  have hD2 := hD.ins hxA
  have ha : pval c (insert x A) (D1.ins c x) x = c.p s.W x := pval_eq hD2 x
  have hfire : c.fire s.W x = s.W + pval c (insert x A) (D1.ins c x) x • ev x := by rw [ha]; rfl
  have hht : c.ht (s.W + pval c (insert x A) (D1.ins c x) x • ev x) =
      hY - pval c (insert x A) (D1.ins c x) x * c.h x := by rw [ht_fire, hhY]
  simp only [admCW, val_bind, val_tick]
  rw [hfire, Ctx.chk, hht]
  rcases hh : hcheck c.H (hY - pval c (insert x A) (D1.ins c x) x * c.h x) with _ | ε | _
  · simp only [admTailW, PO.bind, val_bind, isContB, if_true]
    set W1 := s.W + pval c (insert x A) (D1.ins c x) x • ev x with hW1
    have hD3 : DI c W1 (insert x A) ((D1.ins c x).addW s.W W1) := hD2.addW fun l hl => by
      have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
      simp [hW1, ev, Pi.single_apply, hlx]
    rw [sortCW_val hU hFr hcp O hR hF (mem_insert_self x A) hgi hg hht.symm hD3]
    rcases hsj : sortJ c F (Phase.comp c.G (insert x A) x) b W1 with W' | ⟨W', ε⟩ | _ | _ | _
    · simp only [val_bind, val_tick, val_pure]
      refine ⟨by first | trivial | rfl, by first | trivial | rfl, fun s' hs' => ?_⟩
      simp only [SR.next.injEq] at hs'
      subst hs'
      have hsupp := sortJR_supp c F _ b W1 W' hsj
      have hCA : Phase.comp c.G (insert x A) x ⊆ insert x A := Phase.comp_subset c.G _ (mem_insert_self x A)
      have hoff : ∀ l, l ∉ insert x A → W' l = W1 l := fun l hl => hsupp l (fun h => hl (hCA h))
      refine ⟨hD3.addW hoff, ?_, rfl⟩
      funext l
      simp only [Dat.addW, Dat.ins, hRD l, newR]
      by_cases hl : l ∈ insert x A
      · rw [if_pos hl]
        by_cases hlx : l = x
        · subst hlx; rw [if_neg hxA, if_pos rfl]; ring
        · rw [if_neg hlx, if_pos ((mem_insert.1 hl).resolve_left hlx)]; ring
      · rw [if_neg hl, if_neg (fun h => hl (mem_insert_of_mem h)), hoff l hl]
        have hlx : l ≠ x := fun e => hl (e ▸ mem_insert_self _ _)
        simp [hW1, ev, Pi.single_apply, hlx]
    all_goals exact ⟨by simp, by simp, fun s' h => by simp at h⟩
  · exact ⟨by simp [admTailW, PO.bind], by simp [admTailW, isContB], fun s' h => by simp [admTailW] at h⟩
  · exact ⟨by simp [admTailW, PO.bind], by simp [admTailW, isContB], fun s' h => by simp [admTailW] at h⟩

end Val2

end QuiverMutation.SimpleDesc.Evict
