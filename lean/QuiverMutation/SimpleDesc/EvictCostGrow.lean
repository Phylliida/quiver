import QuiverMutation.SimpleDesc.EvictCostRule
import QuiverMutation.DecideCost

/-!
# LEVICT costs: the growth vector by a worklist (exact PSD tests in `O(Σ(1 + deg))`)

PHASE's growth loop `growLoop` increments the *least* label with `(G b)_l < 0`; a scan for it costs `n` per
increment. Here the growth vector is computed with a **worklist** and a **maintained** `g = G b` on the occupied
set `P`, reading only adjacency lists `adj l` (which must contain the neighbours of `l` in `P`, `AdjOK`):
* `wloop`: pop `l`; if `l ∈ P` and `g_l < 0`: report `indef` if `b_l = 6`, else `b_l += 1`, update `g` on the
  listed neighbours (`gAdd`) and push `adj l` and `l`;
* `insG`: insert one label (`b_j = 1`, `g_j` by one pass over `adj j`), then `wloop`; `insL`: a list.

The outcome does not depend on the order (PHASE-PROOF Lemma 2.2 / Corollary 2.5, `below_step`, `Below.insert`,
`psd_dom`): an `ok` result carries the growth invariant `GI` (so it is the least dominant vector, `gi_unique`), an
`indef` result means "not PSD". Hence `growT_eq`: the worklist test of a set `P ⊆ S` returns exactly LEVICT's
`test c F P` (`EvictRule.lean`), for every context with `CtxOK c`.

Costs (`wloop_cost`, `insL_cost`): with the potential `Ψ(b) = Σ_{l∈P} (6 − b_l)(5|adj l| + 5)`, inserting a list
costs at most `Σ_j (34|adj j| + 34)`.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase QuiverMutation.Costed

variable {n : ℕ}

/-! ### Sparse updates -/

/-- Sparse update of the maintained `G b` after `b_l += 1`: `g_m += G_{ml}` for the listed `m ∈ P`. -/
def gAdd (G : Mat n) (P : Finset (Fin n)) (l : Fin n) : Vec n → List (Fin n) → Vec n
  | g, [] => g
  | g, m :: ms => gAdd G P l (if m ∈ P then Function.update g m (g m + G m l) else g) ms

lemma gAdd_apply (G : Mat n) (P : Finset (Fin n)) (l : Fin n) :
    ∀ (ls : List (Fin n)) (g : Vec n), ls.Nodup → ∀ m,
      gAdd G P l g ls m = if m ∈ P ∧ m ∈ ls then g m + G m l else g m
  | [], g, _, m => by simp [gAdd]
  | a :: ls, g, hnd, m => by
    rw [gAdd, gAdd_apply G P l ls _ (List.nodup_cons.1 hnd).2 m]
    have ha := (List.nodup_cons.1 hnd).1
    by_cases hm : m = a
    · subst hm
      by_cases hP : m ∈ P <;> simp [hP, ha]
    · by_cases hP : a ∈ P <;> simp [hP, hm, Function.update_of_ne hm]

/-- `Σ_{m ∈ ls, m ∈ P} G_{jm} b_m` by one pass over the list. -/
def dotAdj (G : Mat n) (P : Finset (Fin n)) (j : Fin n) (b : Vec n) : List (Fin n) → ℤ
  | [] => 0
  | m :: ms => (if m ∈ P then G j m * b m else 0) + dotAdj G P j b ms

lemma dotAdj_eq (G : Mat n) (P : Finset (Fin n)) (j : Fin n) (b : Vec n) :
    ∀ ls : List (Fin n), ls.Nodup → dotAdj G P j b ls = ∑ m ∈ P.filter (· ∈ ls), G j m * b m
  | [], _ => by simp [dotAdj]
  | a :: ls, hnd => by
    rw [dotAdj, dotAdj_eq G P j b ls (List.nodup_cons.1 hnd).2]
    have ha := (List.nodup_cons.1 hnd).1
    have e : P.filter (· ∈ a :: ls) = (if a ∈ P then insert a (P.filter (· ∈ ls)) else P.filter (· ∈ ls)) := by
      ext m; by_cases hP : a ∈ P <;> by_cases hm : m = a <;> simp_all
    rw [e]
    by_cases hP : a ∈ P
    · rw [if_pos hP, if_pos hP, sum_insert (by simp [ha])]
    · rw [if_neg hP, if_neg hP, zero_add]

/-! ### The worklist loop -/

/-- Outcome of the worklist growth: stabilized `(b, g)`, indefinite, or out of fuel. -/
inductive WO (n : ℕ) where
  | ok : Vec n → Vec n → WO n
  | indef : WO n
  | oof : WO n

/-- The growth outcome as PHASE's `GO`. -/
def WO.toGO : WO n → GO n
  | .ok b _ => .ok b
  | .indef => .indef
  | .oof => .oof

/-- **Worklist growth** on `P` with maintained `g`: a pop costs `3` (membership, comparison, `b_l = 6`); an increment costs
`2|adj l| + 2` (the sparse update of `g` and the pushes). -/
def wloop (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    ℕ → List (Fin n) → Vec n → Vec n → Costed (WO n)
  | 0, _, _, _ => pure .oof
  | _ + 1, [], b, g => pure (.ok b g)
  | f + 1, l :: wl, b, g => do
    tick 3
    if l ∈ P ∧ g l < 0 then
      if b l = 6 then pure .indef
      else do
        tick (2 * (adj l).length + 2)
        wloop G adj P f (adj l ++ l :: wl) (b + ev l)
          (Function.update (gAdd G P l g (adj l)) l (g l + G l l))
    else wloop G adj P f wl b g

/-- Fuel of one worklist run. -/
def wfuel (n : ℕ) : ℕ := 7 * (n + 1) ^ 2

/-- **Insert one label** `j` (`b_j = 1`; `g_j` and the neighbours' `g` by one pass over `adj j`), then run the
worklist from `j :: adj j`. -/
def insG (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) (j : Fin n) (b g : Vec n) :
    Costed (WO n) := do
  tick (5 * (adj j).length + 3)
  wloop G adj (insert j P) (wfuel n) (j :: adj j) (Function.update b j 1)
    (Function.update (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j))

/-- **Insert a list** of labels, stopping at the first `indef`. -/
def insL (G : Mat n) (adj : Fin n → List (Fin n)) : List (Fin n) → Finset (Fin n) → Vec n → Vec n → Costed (WO n)
  | [], _, b, g => pure (.ok b g)
  | j :: ls, P, b, g => do
    let r ← insG G adj P j b g
    match r with
    | .ok b' g' => insL G adj ls (insert j P) b' g'
    | .indef => pure .indef
    | .oof => pure .oof

/-- **The worklist PSD test** of `P` (labels inserted in increasing order). -/
def growT (c : Ctx n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) : Costed (WO n) :=
  insL c.G adj (toL P) ∅ 0 0

/-! ### Specification -/

/-- The adjacency lists cover the neighbours inside `P`. -/
def AdjOK (c : Ctx n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) : Prop :=
  ∀ l ∈ P, (adj l).Nodup ∧ l ∉ adj l ∧ ∀ m ∈ P, m ≠ l → c.G l m ≠ 0 → m ∈ adj l

lemma AdjOK.mono {c : Ctx n} {adj : Fin n → List (Fin n)} {P Q : Finset (Fin n)} (h : AdjOK c adj Q)
    (hPQ : P ⊆ Q) : AdjOK c adj P := fun l hl =>
  ⟨(h l (hPQ hl)).1, (h l (hPQ hl)).2.1, fun m hm => (h l (hPQ hl)).2.2 m (hPQ hm)⟩

/-- Growth state invariant (before stabilization). -/
structure GW (c : Ctx n) (P : Finset (Fin n)) (b g : Vec n) : Prop where
  ok : GrowOK c P b
  below : Below c.G P b
  gv : ∀ l ∈ P, g l = gb c.G b l

/-- Remaining increments. -/
def Φg (P : Finset (Fin n)) (b : Vec n) : ℕ := ∑ l ∈ P, (6 - b l).toNat

lemma adj_length_le {adj : Fin n → List (Fin n)} {l : Fin n} (h : (adj l).Nodup) : (adj l).length ≤ n := by
  simpa using h.length_le_card

/-- Two stabilized growth vectors of the same set coincide (both are the least dominant vector). -/
lemma gi_unique {c : Ctx n} {P : Finset (Fin n)} {b b' : Vec n} (h : GI c P b) (h' : GI c P b') : b = b' := by
  have hD : ∀ {b}, GI c P b → Dom c.G P b := fun h => ⟨h.ok.pos, h.ok.zero, h.stab⟩
  funext l
  exact le_antisymm (h.below b' (hD h') l) (h'.below b (hD h) l)

/-- `indef` at a label with `b_l = 6` and `(G b)_l < 0`: not PSD (clear-at-7). -/
lemma not_psd_of_six {c : Ctx n} (hc : CtxOK c) {P : Finset (Fin n)} {b : Vec n} (hB : Below c.G P b)
    (hok : GrowOK c P b) {l : Fin n} (hl : l ∈ P) (hneg : gb c.G b l < 0) (h6 : b l = 6) :
    ¬ UGStrategy.PSDon c.G P := by
  intro hpsd
  have hob := hc.obtA hok.inS
  obtain ⟨D, hD, hD6⟩ := psd_dom c.gsym (fun l _ => hc.diag l) hob hpsd
  have hbD := hB D hD
  have heq : b l = D l := le_antisymm (hbD l) (by rw [h6]; exact hD6 l)
  have : gb c.G D l ≤ gb c.G b l := by
    unfold gb
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hxl : x = l
    · rw [hxl, heq]
    · by_cases hxA : x ∈ P
      · exact mul_le_mul_of_nonpos_left (hbD x) (hob l hl x hxA (Ne.symm hxl))
      · rw [hok.zero x hxA, hD.2.1 x hxA]
  have := hD.2.2 l hl
  omega

lemma gb_add_ev (G : Mat n) (b : Vec n) (l m : Fin n) : gb G (b + ev l) m = gb G b m + G m l := by
  simp [gb, ev, Pi.single_apply, mul_add, Finset.sum_add_distrib]

/-- **The worklist loop**: stabilized outcomes carry `GI` (with `g = G b`), `indef` means not PSD, and the fuel
`|wl| + (n+1)Φ < f` suffices. -/
lemma wloop_spec {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} {P : Finset (Fin n)}
    (hadj : AdjOK c adj P) :
    ∀ (f : ℕ) (wl : List (Fin n)) (b g : Vec n), GW c P b g → (∀ l ∈ P, gb c.G b l < 0 → l ∈ wl) →
      wl.length + (n + 1) * Φg P b < f →
      (∀ b' g', (wloop c.G adj P f wl b g).val = .ok b' g' → GI c P b' ∧ ∀ l ∈ P, g' l = gb c.G b' l) ∧
      ((wloop c.G adj P f wl b g).val = .indef → ¬ UGStrategy.PSDon c.G P) ∧
      (wloop c.G adj P f wl b g).val ≠ .oof
  | 0, _, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | f + 1, [], b, g, hW, hwl, _ => by
    refine ⟨fun b' g' h => ?_, by simp [wloop], by simp [wloop]⟩
    simp only [wloop, val_pure, WO.ok.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨hW.ok, hW.below, fun l hl => by by_contra h; exact absurd (hwl l hl (by omega)) (by simp)⟩, hW.gv⟩
  | f + 1, l :: wl, b, g, hW, hwl, hf => by
    simp only [wloop, val_bind, val_tick]
    by_cases hcnd : l ∈ P ∧ g l < 0
    · rw [if_pos hcnd]
      obtain ⟨hlP, hgl⟩ := hcnd
      have hneg : gb c.G b l < 0 := by rw [← hW.gv l hlP]; exact hgl
      by_cases h6 : b l = 6
      · rw [if_pos h6]
        exact ⟨fun _ _ h => by simp at h, fun _ => not_psd_of_six hc hW.below hW.ok hlP hneg h6, by simp⟩
      · rw [if_neg h6]
        simp only [val_bind, val_tick]
        have hob := hc.obtA hW.ok.inS
        have hlt : b l < 6 := lt_of_le_of_ne (hW.ok.le6 l) h6
        obtain ⟨hnd, hll, hcov⟩ := hadj l hlP
        have hadj0 : ∀ m ∈ P, m ≠ l → m ∉ adj l → c.G m l = 0 := fun m hm hml hma => by
          by_contra h; exact hma (hcov m hm hml (by rwa [c.gsym]))
        have hW' : GW c P (b + ev l) (Function.update (gAdd c.G P l g (adj l)) l (g l + c.G l l)) := by
          refine ⟨⟨hW.ok.inS, fun m hm => ?_, fun m hm => ?_, fun m => ?_⟩, below_step hW.below hob hW.ok.zero hlP
            hneg (hc.diag l), fun m hm => ?_⟩
          · have := hW.ok.pos m hm; simp only [Pi.add_apply, ev, Pi.single_apply]; split_ifs <;> omega
          · have hml : m ≠ l := fun e => hm (e ▸ hlP)
            simp [ev, Pi.single_apply, hml, hW.ok.zero m hm]
          · have := hW.ok.le6 m; simp only [Pi.add_apply, ev, Pi.single_apply]; split_ifs with h <;>
              [(subst h; omega); omega]
          · rw [gb_add_ev]
            by_cases hml : m = l
            · subst hml; rw [Function.update_self, hW.gv m hm]
            · rw [Function.update_of_ne hml, gAdd_apply _ _ _ _ _ hnd, hW.gv m hm]
              by_cases hma : m ∈ adj l
              · simp [hm, hma]
              · simp [hma, hadj0 m hm hml hma]
        have hwl' : ∀ m ∈ P, gb c.G (b + ev l) m < 0 → m ∈ adj l ++ l :: wl := by
          intro m hm hmn
          rw [gb_add_ev] at hmn
          by_cases hml : m = l
          · simp [hml]
          · by_cases hma : m ∈ adj l
            · simp [hma]
            · rw [hadj0 m hm hml hma, add_zero] at hmn
              have := hwl m hm hmn
              simp only [List.mem_cons] at this
              rcases this with h | h
              · exact absurd h hml
              · simp [h]
        have hΦ : Φg P (b + ev l) + 1 = Φg P b := by
          unfold Φg
          rw [← Finset.add_sum_erase _ _ hlP, ← Finset.add_sum_erase _ _ hlP]
          have e : ∑ x ∈ P.erase l, (6 - (b + ev l) x).toNat = ∑ x ∈ P.erase l, (6 - b x).toNat :=
            Finset.sum_congr rfl fun x hx => by
              have hxl : x ≠ l := Finset.ne_of_mem_erase hx
              simp [ev, Pi.single_apply, hxl]
          rw [e]
          have hb : (b + ev l) l = b l + 1 := by simp [ev]
          have : (6 - (b + ev l) l).toNat + 1 = (6 - b l).toNat := by rw [hb]; omega
          omega
        have hlen := adj_length_le hnd
        refine wloop_spec hc hadj f _ _ _ hW' hwl' ?_
        simp only [List.length_append, List.length_cons] at hf ⊢
        nlinarith
    · rw [if_neg hcnd]
      refine wloop_spec hc hadj f wl b g hW (fun m hm hmn => ?_) (by simp only [List.length_cons] at hf; omega)
      have := hwl m hm hmn
      simp only [List.mem_cons] at this
      rcases this with h | h
      · subst h; exact absurd ⟨hm, by rw [hW.gv m hm]; exact hmn⟩ hcnd
      · exact h

lemma Φg_le {c : Ctx n} {P : Finset (Fin n)} {b : Vec n} (h : GrowOK c P b) : Φg P b ≤ 5 * n := by
  unfold Φg
  have : ∑ l ∈ P, (6 - b l).toNat ≤ ∑ _l ∈ P, 5 :=
    Finset.sum_le_sum fun l hl => by have := h.pos l hl; omega
  have hc : P.card ≤ n := (card_le_univ _).trans (by simp)
  simp only [sum_const, smul_eq_mul] at this
  omega

/-- **Insertion of one label.** -/
lemma insG_spec {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} {P : Finset (Fin n)} {b g : Vec n}
    (hgi : GI c P b) (hgv : ∀ l ∈ P, g l = gb c.G b l) {j : Fin n} (hjS : c.inS j) (hjP : j ∉ P)
    (hadj : AdjOK c adj (insert j P)) :
    (∀ b' g', (insG c.G adj P j b g).val = .ok b' g' →
        GI c (insert j P) b' ∧ ∀ l ∈ insert j P, g' l = gb c.G b' l) ∧
      ((insG c.G adj P j b g).val = .indef → ¬ UGStrategy.PSDon c.G (insert j P)) ∧
      (insG c.G adj P j b g).val ≠ .oof := by
  obtain ⟨hB, h0, hob⟩ := hgi.upd hc hjS hjP
  obtain ⟨hnd, hjj, hcov⟩ := hadj j (mem_insert_self _ _)
  have hbj : b j = 0 := hgi.ok.zero j hjP
  have hupd : Function.update b j 1 = b + ev j := by
    funext m; by_cases hm : m = j
    · subst hm; simp [ev, hbj]
    · simp [ev, Pi.single_apply, hm]
  have hadj0 : ∀ m ∈ P, m ∉ adj j → c.G m j = 0 := fun m hm hma => by
    have hmj : m ≠ j := fun e => hjP (e ▸ hm)
    by_contra h; exact hma (hcov m (mem_insert_of_mem hm) hmj (by rwa [c.gsym]))
  have hGW : GW c (insert j P) (Function.update b j 1)
      (Function.update (gAdd c.G P j g (adj j)) j (dotAdj c.G P j b (adj j) + c.G j j)) := by
    refine ⟨⟨fun l hl => ?_, fun l hl => ?_, h0, fun l => ?_⟩, hB, fun m hm => ?_⟩
    · rcases mem_insert.1 hl with rfl | hl; exacts [hjS, hgi.ok.inS l hl]
    · by_cases hlj : l = j
      · subst hlj; simp
      · rw [Function.update_of_ne hlj]; exact hgi.ok.pos l ((mem_insert.1 hl).resolve_left hlj)
    · by_cases hlj : l = j
      · subst hlj; simp
      · rw [Function.update_of_ne hlj]; exact hgi.ok.le6 l
    · rw [hupd, gb_add_ev]
      by_cases hmj : m = j
      · subst hmj
        rw [Function.update_self, dotAdj_eq _ _ _ _ _ hnd]
        congr 1
        unfold gb
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        · simp only [mem_filter, not_and] at hx
          by_cases hxP : x ∈ P
          · have hxm : x ≠ m := fun e => hjP (e ▸ hxP)
            have := hadj0 x hxP (hx hxP)
            rw [c.gsym] at this; rw [this, zero_mul]
          · rw [hgi.ok.zero x hxP, mul_zero]
      · have hmP : m ∈ P := (mem_insert.1 hm).resolve_left hmj
        rw [Function.update_of_ne hmj, gAdd_apply _ _ _ _ _ hnd, hgv m hmP]
        by_cases hma : m ∈ adj j
        · simp [hmP, hma]
        · simp [hma, hadj0 m hmP hma]
  have hwl : ∀ l ∈ insert j P, gb c.G (Function.update b j 1) l < 0 → l ∈ j :: adj j := by
    intro l hl hneg
    by_cases hlj : l = j
    · simp [hlj]
    · have hlP : l ∈ P := (mem_insert.1 hl).resolve_left hlj
      by_cases hla : l ∈ adj j
      · simp [hla]
      · rw [hupd, gb_add_ev, hadj0 l hlP hla, add_zero] at hneg
        exact absurd (hgi.stab l hlP) (by omega)
  have hΦ := Φg_le hGW.ok
  have hlen := adj_length_le hnd
  have hfuel : (j :: adj j).length + (n + 1) * Φg (insert j P) (Function.update b j 1) < wfuel n := by
    simp only [List.length_cons, wfuel]; nlinarith
  have := wloop_spec hc hadj (wfuel n) _ _ _ hGW hwl hfuel
  simpa only [insG, val_bind, val_tick] using this

/-- **Insertion of a list.** -/
lemma insL_spec {c : Ctx n} (hc : CtxOK c) {adj : Fin n → List (Fin n)} :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), GI c P b → (∀ l ∈ P, g l = gb c.G b l) →
      (∀ i ∈ ls, c.inS i) → ls.Nodup → (∀ i ∈ ls, i ∉ P) → AdjOK c adj (P ∪ ls.toFinset) →
      (∀ b' g', (insL c.G adj ls P b g).val = .ok b' g' →
          GI c (P ∪ ls.toFinset) b' ∧ ∀ l ∈ P ∪ ls.toFinset, g' l = gb c.G b' l) ∧
        ((insL c.G adj ls P b g).val = .indef → ¬ UGStrategy.PSDon c.G (P ∪ ls.toFinset)) ∧
        (insL c.G adj ls P b g).val ≠ .oof
  | [], P, b, g, hgi, hgv, _, _, _, _ => by
    refine ⟨fun b' g' h => ?_, by simp [insL], by simp [insL]⟩
    simp only [insL, val_pure, WO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simpa using ⟨hgi, hgv⟩
  | j :: ls, P, b, g, hgi, hgv, hS, hnd, hdis, hadj => by
    have hjS := hS j (List.mem_cons_self ..)
    have hjP := hdis j (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have e : P ∪ (j :: ls).toFinset = insert j P ∪ ls.toFinset := by
      rw [List.toFinset_cons, Finset.union_insert, Finset.insert_union]
    rw [e] at hadj ⊢
    obtain ⟨i1, i2, i3⟩ := insG_spec hc hgi hgv hjS hjP (hadj.mono subset_union_left)
    simp only [insL, val_bind]
    rcases hr : (insG c.G adj P j b g).val with ⟨b₁, g₁⟩ | _ | _
    · obtain ⟨hgi₁, hgv₁⟩ := i1 b₁ g₁ hr
      exact insL_spec hc ls (insert j P) b₁ g₁ hgi₁ hgv₁ (fun i hi => hS i (List.mem_cons_of_mem _ hi)) hnd'.2
        (fun i hi hiP => by
          rcases mem_insert.1 hiP with rfl | hiP
          · exact hnd'.1 hi
          · exact hdis i (List.mem_cons_of_mem _ hi) hiP) hadj
    · refine ⟨fun _ _ h => by simp at h, fun _ hpsd => i2 hr (psd_mono subset_union_left hpsd), by simp⟩
    · exact absurd hr i3

/-- **The worklist test is LEVICT's PSD test** (`EvictRule.test`): same stabilized vector, same `indef`. -/
theorem growT_eq {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow) {adj : Fin n → List (Fin n)}
    {P : Finset (Fin n)} (hP : ∀ l ∈ P, c.inS l) (hadj : AdjOK c adj P) :
    (growT c adj P).val.toGO = test c F P := by
  have hsp := insL_spec hc (adj := adj) (toL P) ∅ 0 0 (GI.empty c) (by simp)
    (fun i hi => hP i (mem_toL.1 hi)) (toL_nodup P) (by simp) (by simpa [toL_toFinset] using hadj)
  simp only [empty_union, toL_toFinset] at hsp
  obtain ⟨i1, i2, i3⟩ := hsp
  obtain ⟨t1, t2, t3⟩ := test_spec hc hF hP
  unfold growT
  rcases hr : (insL c.G adj (toL P) ∅ 0 0).val with ⟨b, g⟩ | _ | _
  · have hgi := (i1 b g hr).1
    rcases ht : test c F P with b' | _ | _
    · rw [gi_unique hgi (t1 b' ht)]; rfl
    · exact absurd (psd_of_GI hc hgi) (t3 ht)
    · exact absurd ht t2
  · rcases ht : test c F P with b' | _ | _
    · exact absurd (psd_of_GI hc (t1 b' ht)) (i2 hr)
    · rfl
    · exact absurd ht t2
  · exact absurd hr i3

/-! ### Costs -/

/-- Cost potential of the remaining increments. -/
def Ψg (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) (b : Vec n) : ℕ :=
  ∑ l ∈ P, (6 - b l).toNat * (5 * (adj l).length + 5)

/-- The potential left after a worklist outcome (`0` unless stabilized). -/
def Ψfin (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) : WO n → ℕ
  | .ok b _ => Ψg adj P b
  | _ => 0

lemma Ψg_step {adj : Fin n → List (Fin n)} {P : Finset (Fin n)} {b : Vec n} {l : Fin n} (hl : l ∈ P)
    (hlt : b l < 6) : Ψg adj P (b + ev l) + (5 * (adj l).length + 5) = Ψg adj P b := by
  unfold Ψg
  rw [← Finset.add_sum_erase _ _ hl, ← Finset.add_sum_erase _ _ hl]
  have e : ∑ x ∈ P.erase l, (6 - (b + ev l) x).toNat * (5 * (adj x).length + 5) =
      ∑ x ∈ P.erase l, (6 - b x).toNat * (5 * (adj x).length + 5) :=
    Finset.sum_congr rfl fun x hx => by
      have hxl : x ≠ l := Finset.ne_of_mem_erase hx
      simp [ev, Pi.single_apply, hxl]
  rw [e]
  have hb : (b + ev l) l = b l + 1 := by simp [ev]
  have : (6 - (b + ev l) l).toNat + 1 = (6 - b l).toNat := by rw [hb]; omega
  rw [← this, add_mul, one_mul]; ring

lemma wloop_le6 (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    ∀ (f : ℕ) (wl : List (Fin n)) (b g : Vec n), (∀ l ∈ P, b l ≤ 6) →
      ∀ b' g', (wloop G adj P f wl b g).val = .ok b' g' → ∀ l ∈ P, b' l ≤ 6
  | 0, _, _, _, _, _, _, h => by simp [wloop] at h
  | f + 1, [], b, g, h6, b', g', h => by
    simp only [wloop, val_pure, WO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact h6
  | f + 1, l :: wl, b, g, h6, b', g', h => by
    simp only [wloop, val_bind, val_tick] at h
    split_ifs at h with hc hb
    · refine wloop_le6 G adj P f _ _ _ (fun m hm => ?_) b' g' h
      have := h6 m hm
      have hlt : b l < 6 := lt_of_le_of_ne (h6 l hc.1) hb
      simp only [Pi.add_apply, ev, Pi.single_apply]; split_ifs with e
      · subst e; omega
      · omega
    · exact wloop_le6 G adj P f wl b g h6 b' g' h

/-- **Cost of the worklist loop**: `3` per listed label plus the potential spent. -/
lemma wloop_cost (G : Mat n) (adj : Fin n → List (Fin n)) (P : Finset (Fin n)) :
    ∀ (f : ℕ) (wl : List (Fin n)) (b g : Vec n), (∀ l ∈ P, b l ≤ 6) →
      (wloop G adj P f wl b g).cost + Ψfin adj P (wloop G adj P f wl b g).val ≤
        3 * wl.length + Ψg adj P b
  | 0, _, _, _, _ => by simp [wloop, Ψfin]
  | f + 1, [], b, g, _ => by simp [wloop, Ψfin]
  | f + 1, l :: wl, b, g, h6 => by
    simp only [wloop, cost_bind, cost_tick, val_bind, val_tick]
    split_ifs with hc hb
    · simp [Ψfin]; omega
    · simp only [cost_bind, cost_tick, val_bind, val_tick]
      have hlt : b l < 6 := lt_of_le_of_ne (h6 l hc.1) hb
      have h6' : ∀ m ∈ P, (b + ev l) m ≤ 6 := fun m hm => by
        have := h6 m hm
        simp only [Pi.add_apply, ev, Pi.single_apply]; split_ifs with e
        · subst e; omega
        · omega
      have ih := wloop_cost G adj P f (adj l ++ l :: wl) (b + ev l)
        (Function.update (gAdd G P l g (adj l)) l (g l + G l l)) h6'
      have hs := Ψg_step (adj := adj) hc.1 hlt
      simp only [List.length_append, List.length_cons] at ih ⊢
      omega
    · have ih := wloop_cost G adj P f wl b g h6
      simp only [List.length_cons]
      omega

lemma Ψg_insert {adj : Fin n → List (Fin n)} {P : Finset (Fin n)} {b : Vec n} {j : Fin n} (hj : j ∉ P) :
    Ψg adj (insert j P) (Function.update b j 1) = Ψg adj P b + 5 * (5 * (adj j).length + 5) := by
  unfold Ψg
  rw [sum_insert hj, Function.update_self]
  have e : ∑ x ∈ P, (6 - Function.update b j 1 x).toNat * (5 * (adj x).length + 5) =
      ∑ x ∈ P, (6 - b x).toNat * (5 * (adj x).length + 5) :=
    Finset.sum_congr rfl fun x hx => by
      have hxj : x ≠ j := fun e => hj (e ▸ hx)
      rw [Function.update_of_ne hxj]
  rw [e]
  have h5 : (6 - (1 : ℤ)).toNat = 5 := by decide
  rw [h5]; ring

/-- **Cost of one insertion**: `34|adj j| + 34` plus the potential change. -/
lemma insG_cost (G : Mat n) (adj : Fin n → List (Fin n)) {P : Finset (Fin n)} {b : Vec n} (g : Vec n) {j : Fin n}
    (hj : j ∉ P) (h6 : ∀ l ∈ P, b l ≤ 6) :
    (insG G adj P j b g).cost + Ψfin adj (insert j P) (insG G adj P j b g).val ≤
      34 * (adj j).length + 34 + Ψg adj P b := by
  have h6' : ∀ l ∈ insert j P, Function.update b j 1 l ≤ 6 := fun l hl => by
    by_cases hlj : l = j
    · subst hlj; simp
    · rw [Function.update_of_ne hlj]; exact h6 l ((mem_insert.1 hl).resolve_left hlj)
  have := wloop_cost G adj (insert j P) (wfuel n) (j :: adj j) (Function.update b j 1)
    (Function.update (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j)) h6'
  rw [Ψg_insert hj] at this
  simp only [insG, cost_bind, cost_tick, val_bind, val_tick, List.length_cons] at this ⊢
  omega

lemma insG_le6 (G : Mat n) (adj : Fin n → List (Fin n)) {P : Finset (Fin n)} {b : Vec n} (g : Vec n) {j : Fin n}
    (h6 : ∀ l ∈ P, b l ≤ 6) : ∀ b' g', (insG G adj P j b g).val = .ok b' g' → ∀ l ∈ insert j P, b' l ≤ 6 := by
  intro b' g' h
  refine wloop_le6 G adj (insert j P) (wfuel n) _ _ _ (fun l hl => ?_) b' g' (by simpa [insG] using h)
  by_cases hlj : l = j
  · subst hlj; simp
  · rw [Function.update_of_ne hlj]; exact h6 l ((mem_insert.1 hl).resolve_left hlj)

/-- **Cost of inserting a list**: `Σ_j (34|adj j| + 34)` plus the initial potential. -/
lemma insL_cost (G : Mat n) (adj : Fin n → List (Fin n)) :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), (∀ l ∈ P, b l ≤ 6) → ls.Nodup →
      (∀ i ∈ ls, i ∉ P) →
      (insL G adj ls P b g).cost ≤ Ψg adj P b + (ls.map fun j => 34 * (adj j).length + 34).sum
  | [], _, _, _, _, _, _ => by simp [insL]
  | j :: ls, P, b, g, h6, hnd, hdis => by
    have hjP := hdis j (List.mem_cons_self ..)
    have hnd' := List.nodup_cons.1 hnd
    have hc := insG_cost G adj g hjP h6
    simp only [insL, cost_bind, List.map_cons, List.sum_cons]
    rcases hr : (insG G adj P j b g).val with ⟨b₁, g₁⟩ | _ | _ <;> rw [hr] at hc <;> simp only [Ψfin] at hc
    · have ih := insL_cost G adj ls (insert j P) b₁ g₁ (insG_le6 G adj g h6 b₁ g₁ hr) hnd'.2
        (fun i hi hiP => by
          rcases mem_insert.1 hiP with rfl | hiP
          · exact hnd'.1 hi
          · exact hdis i (List.mem_cons_of_mem _ hi) hiP)
      simp only
      omega
    · simp only [cost_pure]; omega
    · simp only [cost_pure]; omega

end QuiverMutation.SimpleDesc.Evict

namespace QuiverMutation.SimpleDesc.Phase

lemma GrowOK.le6' {n : ℕ} {c : Ctx n} {P : Finset (Fin n)} {b : Vec n} (h : GrowOK c P b) : ∀ l ∈ P, b l ≤ 6 :=
  fun l _ => h.le6 l

end QuiverMutation.SimpleDesc.Phase
