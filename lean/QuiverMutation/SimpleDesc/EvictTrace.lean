import QuiverMutation.SimpleDesc.EvictOuter
import QuiverMutation.SimpleDesc.PhaseLinFlip

/-!
# LEVICT: the trace of a call (`LEVICT-PROOF.md` §3, Lemmas 3.1, 3.3–3.5)

The selection states of a call `c.esq F α` (iterate `sel` from `St.init`), the number of completed admissions
`c.nadm F`, the subtraction at the selection times `c.ewsq F α`, the pruning trajectory `pA` (residents before
the `e`-th event of an admission) and the number of events `evN` of a selection step.

* `esq_next`, `nadm_le`, `evLoop_eq`: the call is the iteration of `sel` along `esq`;
* `step_facts`: what one completed selection step does (entrant, pruning, admission);
* `ci_esq`: the call invariant at every selection time;
* `res_pay`: residence totals are paid by the subtraction since the last time the label was outside `A`;
* `first_entry`, `service` (Lemmas 3.3–3.4): a positive label is admitted within `2n` admissions;
* `evN_window` (Lemma 3.5): `k + 1` consecutive admissions contain at most `n − 1 + k` events.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### Definitions -/

/-- The snapshot used by the selection step from `s`. -/
def snapOf (c : Ctx n) (s : St n) : Finset (Fin n) := if s.k % n = 0 then posSet c s.W else s.snap

/-- The served set used by the selection step from `s`. -/
def srvOf (s : St n) : Finset (Fin n) := if s.k % n = 0 then ∅ else s.srv

/-- The entrant of the selection step from `s`. -/
def entOf (c : Ctx n) (s : St n) : Fin n := entrant c s.A (snapOf c s) (srvOf s) s.W

/-- The selection states from `s`. -/
def esqFrom (c : Ctx n) (F : EvFuel) (s : St n) : ℕ → St n
  | 0 => s
  | α + 1 =>
    match sel c F (esqFrom c F s α) with
    | .next s' => s'
    | _ => esqFrom c F s α

/-- Number of completed admissions of `evLoop c F k s`. -/
def admCnt (c : Ctx n) (F : EvFuel) : ℕ → St n → ℕ
  | 0, _ => 0
  | k + 1, s =>
    match sel c F s with
    | .next s' => admCnt c F k s' + 1
    | _ => 0

/-- The selection states of the call. -/
def _root_.QuiverMutation.SimpleDesc.Phase.Ctx.esq (c : Ctx n) (F : EvFuel) (α : ℕ) : St n :=
  esqFrom c F St.init α

/-- The subtraction at the selection times of the call. -/
def _root_.QuiverMutation.SimpleDesc.Phase.Ctx.ewsq (c : Ctx n) (F : EvFuel) (α : ℕ) : Vec n :=
  (esqFrom c F St.init α).W

/-- The number of completed admissions of the call. -/
def _root_.QuiverMutation.SimpleDesc.Phase.Ctx.nadm (c : Ctx n) (F : EvFuel) : ℕ := admCnt c F F.adm St.init

/-- The subtraction written by the call (`0` if it does not end). -/
def _root_.QuiverMutation.SimpleDesc.Phase.Ctx.ewend (c : Ctx n) (F : EvFuel) : Vec n :=
  match evCall c F with
  | .ok W _ => W
  | _ => 0

/-- The residents before the `e`-th event of the pruning for entrant `x` from residents `A`. -/
def pA (c : Ctx n) (F : EvFuel) (x : Fin n) (A : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => A
  | e + 1 => pA c F x A e \ witnessSet c F x (pA c F x A e)

/-- The number of events of the selection step from `s`. -/
def evN (c : Ctx n) (F : EvFuel) (s : St n) : ℕ :=
  if ∀ j, c.inS j → c.p s.W j ≤ 0 then 0
  else
    match prune c F (entOf c s) F.prune s.A with
    | .ok _ _ evs => evs.length
    | .oof => 0

/-- `1` if the selection step from `s` admits (its pruning ends), else `0`. -/
def admN (c : Ctx n) (F : EvFuel) (s : St n) : ℕ :=
  if ∀ j, c.inS j → c.p s.W j ≤ 0 then 0
  else
    match prune c F (entOf c s) F.prune s.A with
    | .ok _ _ _ => 1
    | .oof => 0

/-- The call result of a selection outcome. -/
def SR.toCO : SR n → Ctx.CO n
  | .next _ => .oof
  | .stop W ε => .ok W ε
  | .rej => .rej
  | .oof => .oof

/-! ### The iteration -/

lemma sel_eq (c : Ctx n) (F : EvFuel) (s : St n) :
    sel c F s = if ∀ j, c.inS j → c.p s.W j ≤ 0 then .stop s.W 1
      else admitStep c F s (snapOf c s) (srvOf s) (entOf c s) := rfl

lemma esqFrom_succ' (c : Ctx n) (F : EvFuel) {s s' : St n} (h : sel c F s = .next s') :
    ∀ α, esqFrom c F s (α + 1) = esqFrom c F s' α
  | 0 => by simp [esqFrom, h]
  | α + 1 => by
    rw [esqFrom, esqFrom_succ' c F h α]; rfl

lemma admCnt_le (c : Ctx n) (F : EvFuel) : ∀ k (s : St n), admCnt c F k s ≤ k
  | 0, _ => le_rfl
  | k + 1, s => by
    unfold admCnt; split
    · have := admCnt_le c F k ‹_›; omega
    · omega

lemma esqFrom_next (c : Ctx n) (F : EvFuel) : ∀ k (s : St n) α, α < admCnt c F k s →
    sel c F (esqFrom c F s α) = .next (esqFrom c F s (α + 1))
  | 0, s, α, h => by simp [admCnt] at h
  | k + 1, s, α, h => by
    unfold admCnt at h
    rcases hs : sel c F s with s' | _ | _ | _ <;> rw [hs] at h <;> simp only at h
    · rcases α with _ | α
      · simp [esqFrom, hs]
      · rw [esqFrom_succ' c F hs, esqFrom_succ' c F hs]
        exact esqFrom_next c F k s' α (by omega)
    all_goals omega

lemma evLoop_eq (c : Ctx n) (F : EvFuel) : ∀ k (s : St n),
    evLoop c F k s = if admCnt c F k s < k then (sel c F (esqFrom c F s (admCnt c F k s))).toCO else .oof
  | 0, s => by simp [evLoop, admCnt]
  | k + 1, s => by
    simp only [evLoop, admCnt]
    rcases hs : sel c F s with s' | ⟨W, ε⟩ | _ | _
    · simp only
      rw [evLoop_eq c F k s', esqFrom_succ' c F hs]
      by_cases h : admCnt c F k s' < k
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    all_goals simp [esqFrom, hs, SR.toCO]

lemma esq_zero (c : Ctx n) (F : EvFuel) : c.esq F 0 = St.init := rfl

lemma ewsq_def (c : Ctx n) (F : EvFuel) (α : ℕ) : c.ewsq F α = (c.esq F α).W := rfl

lemma nadm_le (c : Ctx n) (F : EvFuel) : c.nadm F ≤ F.adm := admCnt_le c F _ _

lemma esq_next (c : Ctx n) (F : EvFuel) {α : ℕ} (h : α < c.nadm F) :
    sel c F (c.esq F α) = .next (c.esq F (α + 1)) := esqFrom_next c F _ _ α h

lemma evCall_eq (c : Ctx n) (F : EvFuel) :
    evCall c F = if c.nadm F < F.adm then (sel c F (c.esq F (c.nadm F))).toCO else .oof :=
  evLoop_eq c F _ _

/-- A call that ends `ok` ends at the selection step `nadm`. -/
lemma evCall_ok (c : Ctx n) (F : EvFuel) {W : Vec n} {ε : ℤ} (h : evCall c F = .ok W ε) :
    c.nadm F < F.adm ∧ sel c F (c.esq F (c.nadm F)) = .stop W ε := by
  rw [evCall_eq] at h
  split_ifs at h with hlt
  refine ⟨hlt, ?_⟩
  revert h
  rcases sel c F (c.esq F (c.nadm F)) with _ | ⟨W', ε'⟩ | _ | _ <;> simp [SR.toCO]

lemma ewend_eq (c : Ctx n) (F : EvFuel) {W : Vec n} {ε : ℤ} (h : evCall c F = .ok W ε) : c.ewend F = W := by
  unfold Ctx.ewend; rw [h]

/-! ### The pruning trajectory -/

section Prune

variable {c : Ctx n} (hc : CtxOK c) {F : EvFuel} (hF : 6 * n < F.grow)
include hc hF

/-- **The pruning trajectory**: the residents before each event are PSD subsets of `S`, the eviction set of each
event is a minimal non-PSD set (`witnessSet_spec`), each event removes between `1` and `9` residents, and the
final residents are `pA E` with `E = #events`. -/
lemma prune_trace {x : Fin n} (hx : c.inS x) :
    ∀ (k : ℕ) (A : Finset (Fin n)), (∀ l ∈ A, c.inS l) → UGStrategy.PSDon c.G A →
      ∀ A' b evs, prune c F x k A = .ok A' b evs →
        A' = pA c F x A evs.length ∧ GI c (insert x A') b ∧
        ∀ e < evs.length, (∀ l ∈ pA c F x A e, c.inS l) ∧ UGStrategy.PSDon c.G (pA c F x A e) ∧
          ¬ UGStrategy.PSDon c.G (insert x (pA c F x A e)) ∧ pA c F x A e ⊆ A
  | 0, A, _, _, A', b, evs, h => by simp [prune] at h
  | k + 1, A, hA, hpsd, A', b, evs, h => by
    have hS : ∀ l ∈ insert x A, c.inS l := fun l hl => by
      rcases mem_insert.1 hl with rfl | hl; exacts [hx, hA l hl]
    obtain ⟨t1, -, t3⟩ := test_spec hc hF hS
    unfold prune at h
    rcases ht : test c F (insert x A) with b₀ | _ | _ <;> rw [ht] at h
    · simp only [PR.ok.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨rfl, t1 _ ht, fun e he => by simp at he⟩
    · simp only at h
      set K := witnessSet c F x A
      have hAK : A \ K ⊆ A := sdiff_subset
      rcases hp : prune c F x k (A \ K) with ⟨A'', b'', evs''⟩ | _ <;> rw [hp] at h
      · simp only [PR.ok.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨i1, i2, i3⟩ := prune_trace hx k (A \ K) (fun l hl => hA l (hAK hl)) (psd_mono hAK hpsd)
          _ _ _ hp
        have hshift : ∀ e, pA c F x (A \ K) e = pA c F x A (e + 1) := by
          intro e
          induction e with
          | zero => rfl
          | succ e ih =>
            show pA c F x (A \ K) e \ witnessSet c F x (pA c F x (A \ K) e) =
              pA c F x A (e + 1) \ witnessSet c F x (pA c F x A (e + 1))
            rw [ih]
        refine ⟨by rw [i1, hshift]; rfl, i2, fun e he => ?_⟩
        rcases e with _ | e
        · exact ⟨hA, hpsd, t3 ht, subset_rfl⟩
        · simp only [List.length_cons] at he
          obtain ⟨j1, j2, j3, j4⟩ := i3 e (by omega)
          rw [hshift] at j1 j2 j3 j4
          exact ⟨j1, j2, j3, j4.trans hAK⟩
      · simp at h
    · simp at h

/-- One event removes between `1` and `9` residents. -/
lemma pA_card {x : Fin n} (hx : c.inS x) {A : Finset (Fin n)} {e : ℕ} (hA : ∀ l ∈ pA c F x A e, c.inS l)
    (hpsd : UGStrategy.PSDon c.G (pA c F x A e)) (hn : ¬ UGStrategy.PSDon c.G (insert x (pA c F x A e))) :
    (pA c F x A (e + 1)).card + 1 ≤ (pA c F x A e).card ∧
      (pA c F x A e).card ≤ (pA c F x A (e + 1)).card + 9 := by
  obtain ⟨h1, -, -, -, -, h10, hne, hsub⟩ := witnessSet_spec hc hF hx hA hpsd hn
  set K := witnessSet c F x (pA c F x A e)
  have e1 : pA c F x A (e + 1) = pA c F x A e \ K := rfl
  have e2 : pA c F x A e \ K = pA c F x A e \ K.erase x := by
    ext l; simp only [mem_sdiff, mem_erase]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, fun h'' => h' h''.2⟩
    · rintro ⟨h, h'⟩; refine ⟨h, fun hK => h' ⟨fun e => ?_, hK⟩⟩
      subst e
      exact absurd h (fun h => by
        have := hpsd
        exact hn (by rw [insert_eq_of_mem h]; exact hpsd))
  rw [e1, e2, card_sdiff_of_subset hsub]
  have hc9 : (K.erase x).card ≤ 9 := by rw [card_erase_of_mem h1]; omega
  have hc1 : 1 ≤ (K.erase x).card := card_pos.2 hne
  have : (K.erase x).card ≤ (pA c F x A e).card := card_le_card hsub
  omega

end Prune

/-! ### Facts along a call -/

lemma pA_le {c : Ctx n} {F : EvFuel} {x : Fin n} {A : Finset (Fin n)} : ∀ e, pA c F x A e ⊆ A
  | 0 => subset_rfl
  | e + 1 => sdiff_subset.trans (pA_le e)

lemma pA_anti {c : Ctx n} {F : EvFuel} {x : Fin n} {A : Finset (Fin n)} {e e' : ℕ} (h : e ≤ e') :
    pA c F x A e' ⊆ pA c F x A e := by
  induction e', h using Nat.le_induction with
  | base => exact subset_rfl
  | succ e' _ ih => exact sdiff_subset.trans ih

lemma card_posSet {c : Ctx n} (hcO : CtxOK c) (W : Vec n) : (posSet c W).card + 1 ≤ n := by
  have hy : c.y ∉ posSet c W := fun h => by
    simp only [posSet, mem_filter, mem_univ, true_and] at h
    exact inS_ne_y hcO h.1 rfl
  have : posSet c W ⊆ univ.erase c.y := fun l hl => mem_erase.2 ⟨fun e => hy (e ▸ hl), mem_univ _⟩
  have h2 := card_le_card this
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
  have : 0 < n := Fin.pos c.y
  omega

lemma card_S {c : Ctx n} (hcO : CtxOK c) {A : Finset (Fin n)} (hA : ∀ l ∈ A, c.inS l) : A.card + 1 ≤ n := by
  have hy : c.y ∉ A := fun h => inS_ne_y hcO (hA _ h) rfl
  have : A ⊆ univ.erase c.y := fun l hl => mem_erase.2 ⟨fun e => hy (e ▸ hl), mem_univ _⟩
  have h2 := card_le_card this
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h2
  have : 0 < n := Fin.pos c.y
  omega

section Frame

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hF hc

/-- **One completed selection step**: the entrant is a positive outsider in `S`, the pruning ends with residents
`A' ⊆ A`, the new state is the admission of the entrant, the subtraction grows (only on the new residents) and
the entrant is fired by at least its pairing. -/
lemma step_facts {F : EvFuel} {s s' : St n} (hI : CI U Mt c s) (h : sel c F s = .next s') :
    ¬ (∀ j, c.inS j → c.p s.W j ≤ 0) ∧ c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) ∧ entOf c s ∉ s.A ∧
    (∃ A' b evs, prune c F (entOf c s) F.prune s.A = .ok A' b evs ∧ A' ⊆ s.A ∧
      GI c (insert (entOf c s) A') b ∧ s'.A = insert (entOf c s) A' ∧
      s'.R = newR (insert (entOf c s) A') (entOf c s) s.R s.W s'.W ∧ s'.k = s.k + 1 ∧
      s'.snap = snapOf c s ∧ s'.srv = insert (entOf c s) (srvOf s) ∧
      (∀ l, l ∉ insert (entOf c s) A' → s'.W l = s.W l)) ∧
    (∀ l, s.W l ≤ s'.W l) ∧ c.p s.W (entOf c s) ≤ s'.W (entOf c s) - s.W (entOf c s) ∧
    CI U Mt c s' ∧ c.ht s'.W < c.ht s.W := by
  have hcO := ctxOK_of_frame hU hF hc
  have hs := sel_spec hU hF hc F hI
  rw [h] at hs
  rw [sel_eq] at h
  split_ifs at h with hex
  obtain ⟨hxS, hpx⟩ : c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) :=
    entrant_spec c s.A (snapOf c s) (srvOf s) s.W hex
  have hxA : entOf c s ∉ s.A := fun hA => by have := hI.sorted _ hA; omega
  unfold admitStep at h
  rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _ <;> rw [hp] at h
  · simp only at h
    obtain ⟨hAs, hgi⟩ := prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp
    have hB : BI c A s.W := ⟨hI.bi.big, hI.bi.nonneg, hI.bi.supp, fun l hl => hI.bi.inS l (hAs hl),
      fun l hl => hI.bi.fired l (hAs hl)⟩
    have ha := adm_e hU hF hc F hB hI.legal (fun l hl => hI.sorted l (hAs hl)) hxS hpx hgi
    revert h ha
    rcases (c.chk (c.fire s.W (entOf c s))).bind
      (sortJ c F (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b) with W' | ⟨W', ε⟩ | ⟨W', A''⟩ | _ | _ <;>
      intro h ha
    · simp only [SR.next.injEq] at h; subst h
      obtain ⟨-, -, -, hmono, hloc', hpxW, -⟩ := ha
      exact ⟨hex, hxS, hpx, hxA, ⟨A, b, evs, rfl, hAs, hgi, rfl, rfl, rfl, rfl, rfl, hloc'⟩, hmono, hpxW, hs⟩
    all_goals simp at h
  · simp at h

/-- **The call invariant at every selection time.** -/
lemma ci_esq {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) : ∀ α ≤ c.nadm F, CI U Mt c (c.esq F α)
  | 0, _ => ci_init hU hF hc hcall
  | α + 1, h => by
    have := step_facts hU hF hc (ci_esq hcall α (by omega)) (esq_next c F (by omega : α < c.nadm F))
    exact this.2.2.2.2.2.2.2.1

variable {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hcall

lemma step_at {α : ℕ} (hα : α < c.nadm F) :
    ¬ (∀ j, c.inS j → c.p (c.esq F α).W j ≤ 0) ∧ c.inS (entOf c (c.esq F α)) ∧
    0 < c.p (c.esq F α).W (entOf c (c.esq F α)) ∧ entOf c (c.esq F α) ∉ (c.esq F α).A ∧
    (∃ A' b evs, prune c F (entOf c (c.esq F α)) F.prune (c.esq F α).A = .ok A' b evs ∧ A' ⊆ (c.esq F α).A ∧
      GI c (insert (entOf c (c.esq F α)) A') b ∧ (c.esq F (α + 1)).A = insert (entOf c (c.esq F α)) A' ∧
      (c.esq F (α + 1)).R = newR (insert (entOf c (c.esq F α)) A') (entOf c (c.esq F α)) (c.esq F α).R
        (c.esq F α).W (c.esq F (α + 1)).W ∧ (c.esq F (α + 1)).k = (c.esq F α).k + 1 ∧
      (c.esq F (α + 1)).snap = snapOf c (c.esq F α) ∧
      (c.esq F (α + 1)).srv = insert (entOf c (c.esq F α)) (srvOf (c.esq F α)) ∧
      (∀ l, l ∉ insert (entOf c (c.esq F α)) A' → (c.esq F (α + 1)).W l = (c.esq F α).W l)) ∧
    (∀ l, (c.esq F α).W l ≤ (c.esq F (α + 1)).W l) ∧
    c.p (c.esq F α).W (entOf c (c.esq F α)) ≤ (c.esq F (α + 1)).W (entOf c (c.esq F α)) -
      (c.esq F α).W (entOf c (c.esq F α)) ∧
    CI U Mt c (c.esq F (α + 1)) ∧ c.ht (c.esq F (α + 1)).W < c.ht (c.esq F α).W :=
  step_facts hU hF hc (ci_esq hU hF hc hcall α hα.le) (esq_next c F hα)

/-- The admission counter is the selection time. -/
lemma esq_k : ∀ α ≤ c.nadm F, (c.esq F α).k = α
  | 0, _ => rfl
  | α + 1, h => by
    obtain ⟨-, -, -, -, ⟨A', b, evs, -, -, -, -, -, hk, -⟩, -⟩ := step_at hU hF hc hcall (by omega : α < c.nadm F)
    rw [hk, esq_k α (by omega)]

/-- Residence totals vanish outside the residents. -/
lemma esq_R0 : ∀ α ≤ c.nadm F, ∀ l, l ∉ (c.esq F α).A → (c.esq F α).R l = 0
  | 0, _, l, _ => rfl
  | α + 1, h, l, hl => by
    obtain ⟨-, -, -, -, ⟨A', b, evs, -, -, -, hA, hR, -⟩, -⟩ := step_at hU hF hc hcall (by omega : α < c.nadm F)
    rw [hR, newR, if_neg (by rw [← hA]; exact hl)]

lemma esq_R_nonneg {α : ℕ} (hα : α ≤ c.nadm F) (l : Fin n) : 0 ≤ (c.esq F α).R l := by
  by_cases hl : l ∈ (c.esq F α).A
  · have := ((ci_esq hU hF hc hcall α hα).res l hl).1; omega
  · rw [esq_R0 hU hF hc hcall α hα l hl]

/-- The subtraction grows along the call. -/
lemma ewsq_mono {α₁ α₂ : ℕ} (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ c.nadm F) (l : Fin n) :
    c.ewsq F α₁ l ≤ c.ewsq F α₂ l := by
  induction α₂, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ α _ ih =>
    exact le_trans (ih (by omega)) ((step_at hU hF hc hcall (by omega : α < c.nadm F)).2.2.2.2.2.1 l)

lemma ewsq_nonneg {α : ℕ} (hα : α ≤ c.nadm F) (l : Fin n) : 0 ≤ c.ewsq F α l :=
  (ci_esq hU hF hc hcall α hα).bi.nonneg l

lemma ewsq_supp {α : ℕ} (hα : α ≤ c.nadm F) (l : Fin n) (hl : c.ewsq F α l ≠ 0) : c.inS l :=
  (ci_esq hU hF hc hcall α hα).bi.supp l hl

lemma ewsq_big {α : ℕ} (hα : α ≤ c.nadm F) : 31 * c.H < 32 * c.ht (c.ewsq F α) :=
  (ci_esq hU hF hc hcall α hα).bi.big

lemma ewsq_legal {α : ℕ} (hα : α ≤ c.nadm F) : Legal U Mt c.y (c.ewsq F α) :=
  (ci_esq hU hF hc hcall α hα).legal

/-- **Residence totals are paid** (`LEVICT-PROOF.md` Lemma 5.2, (I4)): for an antitone weight `w ≥ 0` and a time
`γ ≤ α` at which `i` is not resident, `w α · R_i(α) ≤ Σ_{γ ≤ β < α} w(β+1) (W_{β+1} − W_β)_i`. -/
lemma res_pay (w : ℕ → ℤ) (hw0 : ∀ β, 0 ≤ w β) (hwa : ∀ β, w (β + 1) ≤ w β) (i : Fin n) {γ : ℕ}
    (hγ : i ∉ (c.esq F γ).A) : ∀ α, γ ≤ α → α ≤ c.nadm F →
      w α * (c.esq F α).R i ≤ ∑ β ∈ Ico γ α, w (β + 1) * (c.ewsq F (β + 1) i - c.ewsq F β i) := by
  intro α hγα
  induction α, hγα using Nat.le_induction with
  | base => intro hα; rw [esq_R0 hU hF hc hcall γ hα i hγ]; simp
  | succ α hγα ih =>
    intro hα
    have ih := ih (by omega)
    obtain ⟨-, -, -, -, ⟨A', b, evs, -, hAs, -, hA, hR, -⟩, hmono, -⟩ :=
      step_at hU hF hc hcall (by omega : α < c.nadm F)
    have hd : 0 ≤ (c.esq F (α + 1)).W i - (c.esq F α).W i := by have := hmono i; omega
    have hRn := esq_R_nonneg hU hF hc hcall (by omega : α ≤ c.nadm F) i
    have hsum : 0 ≤ ∑ β ∈ Ico γ α, w (β + 1) * (c.ewsq F (β + 1) i - c.ewsq F β i) := by
      refine sum_nonneg fun β hβ => mul_nonneg (hw0 _) ?_
      have hβ' : β < c.nadm F := by simp only [mem_Ico] at hβ; omega
      have := (step_at hU hF hc hcall hβ').2.2.2.2.2.1 i
      simp only [ewsq_def]; omega
    rw [sum_Ico_succ_top hγα, hR]
    simp only [ewsq_def] at hsum ih ⊢
    have hw1 := hw0 (α + 1)
    have hwd : 0 ≤ w (α + 1) * ((c.esq F (α + 1)).W i - (c.esq F α).W i) := mul_nonneg hw1 hd
    by_cases h1 : i ∈ insert (entOf c (c.esq F α)) A'
    · by_cases h2 : i = entOf c (c.esq F α)
      · have e : newR (insert (entOf c (c.esq F α)) A') (entOf c (c.esq F α)) (c.esq F α).R (c.esq F α).W
            (c.esq F (α + 1)).W i = (c.esq F (α + 1)).W i - (c.esq F α).W i := by
          simp only [newR, if_pos h1, if_pos h2, zero_add]
        rw [e]; linarith
      · have e : newR (insert (entOf c (c.esq F α)) A') (entOf c (c.esq F α)) (c.esq F α).R (c.esq F α).W
            (c.esq F (α + 1)).W i = (c.esq F α).R i + ((c.esq F (α + 1)).W i - (c.esq F α).W i) := by
          simp only [newR, if_pos h1, if_neg h2]
        rw [e]
        have h3 : w (α + 1) * (c.esq F α).R i ≤ w α * (c.esq F α).R i :=
          mul_le_mul_of_nonneg_right (hwa α) hRn
        nlinarith
    · have e : newR (insert (entOf c (c.esq F α)) A') (entOf c (c.esq F α)) (c.esq F α).R (c.esq F α).W
          (c.esq F (α + 1)).W i = 0 := by simp only [newR, if_neg h1]
      rw [e, mul_zero]; linarith

/-- **No admission keeps a label outside and positive** (Lemma 3.3): if `i ∈ S` is not resident at `α₀` and not
the entrant in `[α₀, α₁)`, it is not resident at `α₁` and its pairing did not decrease. -/
lemma first_entry {i : Fin n} (hiS : c.inS i) {α₀ : ℕ} (hi0 : i ∉ (c.esq F α₀).A) :
    ∀ α₁, α₀ ≤ α₁ → α₁ ≤ c.nadm F → (∀ α, α₀ ≤ α → α < α₁ → entOf c (c.esq F α) ≠ i) →
      i ∉ (c.esq F α₁).A ∧ c.p (c.ewsq F α₀) i ≤ c.p (c.ewsq F α₁) i := by
  have hcO := ctxOK_of_frame hU hF hc
  intro α₁ h01
  induction α₁, h01 using Nat.le_induction with
  | base => intro _ _; exact ⟨hi0, le_rfl⟩
  | succ α h0α ih =>
    intro hα hne
    obtain ⟨ih1, ih2⟩ := ih (by omega) (fun β h1 h2 => hne β h1 (by omega))
    obtain ⟨-, hxS, -, -, ⟨A', b, evs, -, hAs, hgi, hA, -, -, -, -, hloc⟩, hmono, -⟩ :=
      step_at hU hF hc hcall (by omega : α < c.nadm F)
    have hix : entOf c (c.esq F α) ≠ i := hne α h0α (by omega)
    have hiA' : i ∉ insert (entOf c (c.esq F α)) A' := fun h => by
      rcases mem_insert.1 h with h | h
      · exact hix h.symm
      · exact ih1 (hAs h)
    refine ⟨by rw [hA]; exact hiA', le_trans ih2 ?_⟩
    exact p_mono_out hcO hmono hloc (fun m hm => hgi.ok.inS m hm) hiS hiA'

/-- **Lemma 3.4 (service guarantee).** A label `i ∈ S` positive at the selection time `α₀` is the entrant of one of
the next `2n` admissions (if they are completed), with pairing at least its pairing at `α₀`. -/
lemma service {i : Fin n} (hiS : c.inS i) {α₀ : ℕ} (hp : 0 < c.p (c.ewsq F α₀) i) (hα : α₀ + 2 * n ≤ c.nadm F) :
    ∃ α, α₀ ≤ α ∧ α < α₀ + 2 * n ∧ entOf c (c.esq F α) = i ∧ c.p (c.ewsq F α₀) i ≤ c.p (c.ewsq F α) i := by
  classical
  have hcO := ctxOK_of_frame hU hF hc
  have hn : 0 < n := Fin.pos i
  have hi0 : i ∉ (c.esq F α₀).A := fun h => by
    have := (ci_esq (F := F) hU hF hc hcall α₀ (by omega)).sorted i h; rw [ewsq_def] at hp; omega
  by_cases hex : ∃ α, α₀ ≤ α ∧ α < α₀ + 2 * n ∧ entOf c (c.esq F α) = i
  · obtain ⟨α, ⟨h1, h2, h3⟩, hmin⟩ : ∃ α, (α₀ ≤ α ∧ α < α₀ + 2 * n ∧ entOf c (c.esq F α) = i) ∧
        ∀ β, (α₀ ≤ β ∧ β < α₀ + 2 * n ∧ entOf c (c.esq F β) = i) → α ≤ β :=
      ⟨Nat.find hex, Nat.find_spec hex, fun β hβ => Nat.find_min' hex hβ⟩
    refine ⟨α, h1, h2, h3, (first_entry (F := F) hU hF hc hcall hiS hi0 α h1 (by omega) fun β hb1 hb2 he =>
      absurd (hmin β ⟨hb1, by omega, he⟩) (by omega)).2⟩
  · exfalso
    push Not at hex
    set β := α₀ + (n - α₀ % n) % n with hβ
    have hβ0 : β % n = 0 := by
      have := Nat.mod_lt α₀ hn
      rcases Nat.eq_zero_or_pos (α₀ % n) with h0 | h0
      · rw [hβ, h0, Nat.sub_zero, Nat.mod_self, add_zero]; exact h0
      · rw [hβ, Nat.mod_eq_of_lt (by omega : n - α₀ % n < n)]
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : n - α₀ % n < n)]
        rw [show α₀ % n + (n - α₀ % n) = n by omega, Nat.mod_self]
    have hβ1 : α₀ ≤ β := by omega
    have hβ2 : β < α₀ + n := by have := Nat.mod_lt (n - α₀ % n) hn; omega
    have hfe : ∀ α, α₀ ≤ α → α ≤ β + n → i ∉ (c.esq F α).A ∧ c.p (c.ewsq F α₀) i ≤ c.p (c.ewsq F α) i :=
      fun α h1 h2 => first_entry (F := F) hU hF hc hcall hiS hi0 α h1 (by omega) fun γ hg1 hg2 => hex γ hg1 (by omega)
    set Sn := posSet c (c.ewsq F β) with hSn
    have hiSn : i ∈ Sn := by
      simp only [hSn, posSet, mem_filter, mem_univ, true_and]
      exact ⟨hiS, lt_of_lt_of_le hp (hfe β hβ1 (by omega)).2⟩
    have key : ∀ m, m < n → snapOf c (c.esq F (β + m)) = Sn ∧ srvOf (c.esq F (β + m)) ⊆ Sn.erase i ∧
        (srvOf (c.esq F (β + m))).card = m := by
      intro m
      induction m with
      | zero =>
        intro _
        have hk := esq_k (F := F) hU hF hc hcall β (by omega)
        simp only [add_zero, snapOf, srvOf, hk, hβ0, if_true]
        exact ⟨rfl, empty_subset _, card_empty⟩
      | succ m ih =>
        intro hm
        obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
        have hI := ci_esq (F := F) hU hF hc hcall (β + m) (by omega)
        obtain ⟨-, -, -, -, ⟨A', b, evs, -, -, -, -, -, hk, hsn, hsv, -⟩, -⟩ :=
          step_at (F := F) hU hF hc hcall (by omega : β + m < c.nadm F)
        have hk' := esq_k (F := F) hU hF hc hcall (β + (m + 1)) (by omega)
        have hmod : (β + (m + 1)) % n ≠ 0 := by
          rw [Nat.add_mod, hβ0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hs1 : snapOf c (c.esq F (β + (m + 1))) = (c.esq F (β + (m + 1))).snap := by
          simp only [snapOf, hk', if_neg hmod]
        have hs2 : srvOf (c.esq F (β + (m + 1))) = (c.esq F (β + (m + 1))).srv := by
          simp only [srvOf, hk', if_neg hmod]
        rw [show β + (m + 1) = β + m + 1 by omega] at hs1 hs2 ⊢
        have hgu := service_guard hI
        have hsv' : entOf c (c.esq F (β + m)) ∈ snapOf c (c.esq F (β + m)) ∧
            entOf c (c.esq F (β + m)) ∉ srvOf (c.esq F (β + m)) :=
          entrant_service c _ _ _ _ (fun j hj hjs => (hgu j hj hjs).2)
            ⟨i, by rw [ih1]; exact hiSn, fun h => by simpa using ih2 h⟩
        have hxi : entOf c (c.esq F (β + m)) ≠ i := hex _ (by omega) (by omega)
        refine ⟨by rw [hs1, hsn, ih1], ?_, ?_⟩
        · rw [hs2, hsv]
          refine insert_subset (mem_erase.2 ⟨hxi, by rw [← ih1]; exact hsv'.1⟩) ih2
        · rw [hs2, hsv, card_insert_of_notMem hsv'.2, ih3]
    obtain ⟨-, h2, h3⟩ := key (n - 1) (by omega)
    have := card_le_card h2
    rw [card_erase_of_mem hiSn, h3] at this
    have h4 : Sn.card + 1 ≤ n := by rw [hSn]; exact card_posSet hcO (c.ewsq F β)
    have h5 : 0 < Sn.card := card_pos.2 ⟨i, hiSn⟩
    omega

end Frame

/-! ### Events versus admissions (Lemma 3.5) -/

section Count

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {Mt : Mat n} {c : Ctx n}
  (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
  {F : EvFuel} (hG : 6 * n < F.grow)
include hU hF hc hG

/-- **One pruning**: at most `|A|` events, each removing at most `9` residents. -/
lemma prune_count {s : St n} (hI : CI U Mt c s) (hex : ¬ ∀ j, c.inS j → c.p s.W j ≤ 0)
    {A' : Finset (Fin n)} {b : Vec n} {evs : List (Finset (Fin n))}
    (hp : prune c F (entOf c s) F.prune s.A = .ok A' b evs) :
    evs.length + A'.card ≤ s.A.card ∧ s.A.card ≤ A'.card + 9 * evs.length := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨hxS, -⟩ : c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) :=
    entrant_spec c s.A (snapOf c s) (srvOf s) s.W hex
  obtain ⟨hA', -, hev⟩ := prune_trace hcO hG hxS F.prune s.A hI.bi.inS hI.psd A' b evs hp
  have key : ∀ e ≤ evs.length, (pA c F (entOf c s) s.A e).card + e ≤ s.A.card ∧
      s.A.card ≤ (pA c F (entOf c s) s.A e).card + 9 * e := by
    intro e
    induction e with
    | zero => intro _; simp [pA]
    | succ e ih =>
      intro he
      obtain ⟨i1, i2⟩ := ih (by omega)
      obtain ⟨j1, j2, j3, -⟩ := hev e (by omega)
      obtain ⟨k1, k2⟩ := pA_card hcO hG hxS j1 j2 j3
      constructor <;> omega
  rw [hA']
  obtain ⟨h1, h2⟩ := key evs.length le_rfl
  constructor <;> omega

variable (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j)
include hcall

lemma evN_le_card {α : ℕ} (hα : α ≤ c.nadm F) :
    evN c F (c.esq F α) ≤ (c.esq F α).A.card := by
  have hI := ci_esq hU hF hc hcall α hα
  unfold evN
  split_ifs with hex
  · exact Nat.zero_le _
  · split
    · rename_i A' b evs hp
      have := prune_count hU hF hc hG hI hex hp; omega
    · exact Nat.zero_le _

lemma evN_step {α : ℕ} (hα : α < c.nadm F) :
    evN c F (c.esq F α) + (c.esq F (α + 1)).A.card ≤ (c.esq F α).A.card + 1 ∧
      (c.esq F α).A.card + 1 ≤ (c.esq F (α + 1)).A.card + 9 * evN c F (c.esq F α) := by
  have hI := ci_esq hU hF hc hcall α hα.le
  obtain ⟨hex, -, -, hxA, ⟨A', b, evs, hp, hAs, -, hA, -⟩, -⟩ := step_at hU hF hc hcall hα
  have he : evN c F (c.esq F α) = evs.length := by
    unfold evN; rw [if_neg hex, hp]
  have hxA' : entOf c (c.esq F α) ∉ A' := fun h => hxA (hAs h)
  rw [he, hA, card_insert_of_notMem hxA']
  have := prune_count hU hF hc hG hI hex hp
  constructor <;> omega

/-- **Lemma 3.5 (events versus admissions)**: the selection steps `α₀, …, α₁` (`α₁ ≤ nadm`) make at most
`n − 1 + (α₁ − α₀)` events. -/
theorem evN_window {α₀ α₁ : ℕ} (h01 : α₀ ≤ α₁) (h1 : α₁ ≤ c.nadm F) :
    ∑ α ∈ Icc α₀ α₁, evN c F (c.esq F α) + 1 ≤ n + (α₁ - α₀) := by
  have hcO := ctxOK_of_frame hU hF hc
  have inv : ∀ α, α₀ ≤ α → α ≤ c.nadm F →
      ∑ β ∈ Ico α₀ α, evN c F (c.esq F β) + (c.esq F α).A.card ≤ (c.esq F α₀).A.card + (α - α₀) := by
    intro α h0
    induction α, h0 using Nat.le_induction with
    | base => intro _; simp
    | succ α h0 ih =>
      intro hα
      have ih := ih (by omega)
      have := (evN_step hU hF hc hG hcall (by omega : α < c.nadm F)).1
      rw [sum_Ico_succ_top h0]
      omega
  have h2 := inv α₁ h01 h1
  have h3 := evN_le_card hU hF hc hG hcall h1
  have h4 := card_S hcO (ci_esq (F := F) hU hF hc hcall α₀ (by omega)).bi.inS
  rw [← Ico_insert_right h01, sum_insert (by simp)]
  omega

/-- **Admissions of a call** (Lemma 3.5): `nadm + 1 ≤ n + 9 · #events before nadm`. -/
theorem nadm_le_events :
    c.nadm F + 1 ≤ n + 9 * ∑ α ∈ range (c.nadm F), evN c F (c.esq F α) := by
  have hcO := ctxOK_of_frame hU hF hc
  have inv : ∀ α ≤ c.nadm F, α ≤ (c.esq F α).A.card + 9 * ∑ β ∈ range α, evN c F (c.esq F β) := by
    intro α
    induction α with
    | zero => intro _; simp
    | succ α ih =>
      intro hα
      have ih := ih (by omega)
      have := (evN_step hU hF hc hG hcall (by omega : α < c.nadm F)).2
      rw [sum_range_succ]
      omega
  have h2 := inv (c.nadm F) le_rfl
  have h4 := card_S hcO (ci_esq hU hF hc hcall (c.nadm F) le_rfl).bi.inS
  omega

end Count

/-! ### The end of a call (valid inputs) -/

/-- The end predicate of a call (pre-flip state `Wp` of the last operation, `Flip`; a call that ends without a
drop ends exhausted at the last selection state `Wn`). -/
def EQ (U Mt : Mat n) (c : Ctx n) (Wn W : Vec n) (ε : ℤ) : Prop :=
  QC c W ε ∧ ∃ Wp : Vec n, (∀ l, Wn l ≤ Wp l) ∧ (∀ l, Wp l ≠ 0 → c.inS l) ∧ 31 * c.H < 32 * c.ht Wp ∧
    Legal U Mt c.y Wp ∧ (∀ l, Wp l ≤ W l) ∧ (ε = -1 → Flip c Wp W) ∧
    ((ε = 1 ∧ 31 * c.H < 32 * c.ht W) → W = Wn)

lemma chk_cont {c : Ctx n} {X W : Vec n} (h : c.chk X = .cont W) : W = X ∧ 31 * c.H < 32 * c.ht X := by
  unfold Ctx.chk at h
  split at h
  · rename_i hh; simp only [PO.cont.injEq] at h; exact ⟨h.symm, (hcheck_cont hh).2⟩
  all_goals simp at h

lemma affOp_stop {c : Ctx n} {J : Finset (Fin n)} {d W W' : Vec n} {fc : ℕ} {ε : ℤ}
    (h : c.affOp J d fc W = .stop W' ε) : hcheck c.H (c.ht W') = .stop ε := by
  unfold Ctx.affOp at h
  split_ifs at h
  · split at h
    · simp at h
    · obtain ⟨rfl, h2⟩ := chk_stop h; exact h2
  · obtain ⟨rfl, h2⟩ := chk_stop h; exact h2

section EndSec

variable {U : Mat n} (hU : ∀ i, U i i = 1) {h₀ : Vec n} {P : Mat n} (hV : Valid U h₀ P) {Mt : Mat n}
  {c : Ctx n} (hF : FInv U h₀ c.E c.h Mt) {x₀ : Fin n} (hc : choosePair c.E c.h = some (x₀, c.y))
include hU hV hF hc

/-- The replayed PD sort: a stop comes from a simple firing (flip data via `fire_flip`). -/
lemma pdSort_stop {A C : Finset (Fin n)} (hCA : C ⊆ A) : ∀ (k : ℕ) (W : Vec n), BI c A W →
    Legal U Mt c.y W → ∀ W' ε, c.pdSort C k W = .stop W' ε →
      ∃ Wp, (∀ l, W l ≤ Wp l) ∧ BI c A Wp ∧ Legal U Mt c.y Wp ∧ (∀ l, Wp l ≤ W' l) ∧
        hcheck c.H (c.ht W') = .stop ε ∧ (ε = -1 → Flip c Wp W')
  | 0, W, _, _, W', ε, h => by simp [Ctx.pdSort] at h
  | k + 1, W, hB, hL, W', ε, h => by
    unfold Ctx.pdSort at h
    split at h
    · simp at h
    · rename_i l hl
      have hl' := List.find?_some hl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl'
      have hlS : c.inS l := hB.inS l (hCA hl'.1)
      have hX0 : ∀ m, 0 ≤ c.fire W l m := fun m => le_trans (hB.nonneg m) (fire_ge W hl'.2 m)
      rcases hck : c.chk (c.fire W l) with W₁ | ⟨W₁, ε₁⟩ | ⟨W₁, A₁⟩ | _ | _ <;> rw [hck] at h <;>
        simp only [PO.bind] at h
      · obtain ⟨rfl, hbig⟩ := chk_cont hck
        have hB₁ : BI c A (c.fire W l) := ⟨hbig, hX0, fun m hm => by
            by_cases hml : m = l
            · rw [hml]; exact hlS
            · rw [fire_off W l m hml] at hm; exact hB.supp m hm, hB.inS,
          fun m hm => le_trans (hB.fired m hm) (fire_ge W hl'.2 m)⟩
        obtain ⟨Wp, h1, h2, h3, h4, h5, h6⟩ :=
          pdSort_stop hCA k _ hB₁ (legal_fire hU hF hL hlS) W' ε h
        exact ⟨Wp, fun m => le_trans (fire_ge W hl'.2 m) (h1 m), h2, h3, h4, h5, h6⟩
      · simp only [PO.stop.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hst⟩ := chk_stop hck
        refine ⟨W, fun _ => le_rfl, hB, hL, fire_ge W hl'.2, hst, fun he => ?_⟩
        subst he
        have hneg : c.ht (c.fire W l) < 0 := by
          rcases hcheck_stop hst with h | h
          · exact h.2.1
          · omega
        exact fire_flip hU hV hF hc (vp_virt hU hF hc hB hL) hlS hl'.2 hneg
      all_goals simp at h

/-- A checked positive play in any order (`RP`): a stop comes from a simple firing (generalizes `pdSort_stop`). -/
lemma rp_stop {A C : Finset (Fin n)} (hCA : C ⊆ A) {W : Vec n} {o : PO n} (hrp : RP c C W o) :
    BI c A W → Legal U Mt c.y W → ∀ W' ε, o = .stop W' ε →
      ∃ Wp, (∀ l, W l ≤ Wp l) ∧ BI c A Wp ∧ Legal U Mt c.y Wp ∧ (∀ l, Wp l ≤ W' l) ∧
        hcheck c.H (c.ht W') = .stop ε ∧ (ε = -1 → Flip c Wp W') := by
  induction hrp with
  | done _ => intro _ _ W' ε h; simp at h
  | @step W l o hl hp hck _ ih =>
    intro hB hL W' ε h
    have hlS : c.inS l := hB.inS l (hCA hl)
    have hX0 : ∀ m, 0 ≤ c.fire W l m := fun m => le_trans (hB.nonneg m) (fire_ge W hp m)
    obtain ⟨-, hbig⟩ := chk_cont hck
    have hB₁ : BI c A (c.fire W l) := ⟨hbig, hX0, fun m hm => by
        by_cases hml : m = l
        · rw [hml]; exact hlS
        · rw [fire_off W l m hml] at hm; exact hB.supp m hm, hB.inS,
      fun m hm => le_trans (hB.fired m hm) (fire_ge W hp m)⟩
    obtain ⟨Wp, h1, h2, h3, h4, h5, h6⟩ := ih hB₁ (legal_fire hU hF hL hlS) W' ε h
    exact ⟨Wp, fun m => le_trans (fire_ge W hp m) (h1 m), h2, h3, h4, h5, h6⟩
  | @halt W l hl hp _ =>
    intro hB hL W' ε h
    have hlS : c.inS l := hB.inS l (hCA hl)
    obtain ⟨rfl, hst⟩ := chk_stop h
    refine ⟨W, fun _ => le_rfl, hB, hL, fire_ge W hp, hst, fun he => ?_⟩
    subst he
    have hneg : c.ht (c.fire W l) < 0 := by
      rcases hcheck_stop hst with h | h
      · exact h.2.1
      · omega
    exact fire_flip hU hV hF hc (vp_virt hU hF hc hB hL) hlS hp hneg
  | oof => intro _ _ W' ε h; simp at h

/-- **An admission that ends the call**: the end data (pre-flip state, flip, failed height check). -/
lemma adm_stop (F : EvFuel) {A : Finset (Fin n)} {W b : Vec n} {x : Fin n} (hB : BI c A W)
    (hL : Legal U Mt c.y W) (hx : c.inS x) (hpx : 0 < c.p W x) (hgi : GI c (insert x A) b) {W' : Vec n} {ε : ℤ}
    (h : (c.chk (c.fire W x)).bind (sortJ c F (Phase.comp c.G (insert x A) x) b) = .stop W' ε) :
    ∃ Wp, (∀ l, W l ≤ Wp l) ∧ (∀ l, Wp l ≠ 0 → c.inS l) ∧ 31 * c.H < 32 * c.ht Wp ∧ Legal U Mt c.y Wp ∧
      (∀ l, Wp l ≤ W' l) ∧ hcheck c.H (c.ht W') = .stop ε ∧ (ε = -1 → Flip c Wp W') := by
  have hcO := ctxOK_of_frame hU hF hc
  have hxA' : x ∈ insert x A := mem_insert_self _ _
  have hA'S : ∀ l ∈ insert x A, c.inS l := fun l hl => by
    rcases mem_insert.1 hl with h | h
    · rw [h]; exact hx
    · exact hB.inS l h
  have hX0 : ∀ l, 0 ≤ c.fire W x l := fun l => le_trans (hB.nonneg l) (fire_ge W hpx l)
  have hXS : ∀ l, c.fire W x l ≠ 0 → c.inS l := fun l hl => by
    by_cases hlx : l = x
    · rw [hlx]; exact hx
    · rw [fire_off W x l hlx] at hl; exact hB.supp l hl
  rcases hck : c.chk (c.fire W x) with W₁ | ⟨W₁, ε₁⟩ | ⟨W₁, A₁⟩ | _ | _ <;> rw [hck] at h <;>
    simp only [PO.bind] at h
  · obtain ⟨rfl, hbig₁⟩ := chk_cont hck
    have hB₁ : BI c (insert x A) (c.fire W x) := by
      refine ⟨hbig₁, hX0, hXS, hA'S, fun l hl => ?_⟩
      by_cases hlx : l = x
      · rw [hlx, fire_self]; have := hB.nonneg x; omega
      · exact le_trans (hB.fired l ((mem_insert.1 hl).resolve_left hlx)) (fire_ge W hpx l)
    have hL₁ := legal_fire hU hF hL hx
    unfold sortJ at h
    split_ifs at h with haff
    · obtain ⟨h1, h2⟩ := aff_flip hU hV hF hc (vp_virt hU hF hc hB₁ hL₁) hgi hxA' haff h
      exact ⟨c.fire W x, fire_ge W hpx, hXS, hbig₁, hL₁, h1, affOp_stop h, h2⟩
    · unfold pdEvR at h
      rcases hcl : c.corrLoop (Phase.comp c.G (insert x A) x) F.pd (c.fire W x) with _ | W''
      · rw [hcl] at h; simp at h
      · rw [hcl] at h
        simp only at h
        split at h
        · simp at h
        all_goals
          obtain ⟨Wp, h1, h2, h3, h4, h5, h6⟩ := rp_stop hU hV hF hc
            (Phase.comp_subset c.G (insert x A) hxA') (F.rep.ok.play c _ F.pd _) hB₁ hL₁ W' ε h
          exact ⟨Wp, fun l => le_trans (fire_ge W hpx l) (h1 l), h2.supp, h2.big, h3, h4, h5, h6⟩
  · simp only [PO.stop.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, hst⟩ := chk_stop hck
    refine ⟨W, fun _ => le_rfl, hB.supp, hB.big, hL, fire_ge W hpx, hst, fun he => ?_⟩
    subst he
    have hneg : c.ht (c.fire W x) < 0 := by
      rcases hcheck_stop hst with h | h
      · exact h.2.1
      · omega
    exact fire_flip hU hV hF hc (vp_virt hU hF hc hB hL) hx hpx hneg
  all_goals simp at h

/-- **The end of a call** (valid inputs): `EQ` at the last selection state. -/
theorem end_spec {F : EvFuel} (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) {W : Vec n} {ε : ℤ}
    (h : evCall c F = .ok W ε) : EQ U Mt c (c.ewsq F (c.nadm F)) W ε := by
  have hcO := ctxOK_of_frame hU hF hc
  obtain ⟨-, hsel⟩ := evCall_ok c F h
  have hI := ci_esq hU hF hc hcall (c.nadm F) le_rfl
  have hQC := ((evCall_spec hU hF hc F hcall).1 W ε h).2
  refine ⟨hQC, ?_⟩
  rw [ewsq_def]
  set s := c.esq F (c.nadm F)
  rw [sel_eq] at hsel
  split_ifs at hsel with hex
  · simp only [SR.stop.injEq] at hsel
    obtain ⟨rfl, rfl⟩ := hsel
    exact ⟨s.W, fun _ => le_rfl, hI.bi.supp, hI.bi.big, hI.legal, fun _ => le_rfl, by norm_num, fun _ => rfl⟩
  · obtain ⟨hxS, hpx⟩ : c.inS (entOf c s) ∧ 0 < c.p s.W (entOf c s) :=
      entrant_spec c s.A (snapOf c s) (srvOf s) s.W hex
    unfold admitStep at hsel
    rcases hp : prune c F (entOf c s) F.prune s.A with ⟨A, b, evs⟩ | _ <;> rw [hp] at hsel
    · simp only at hsel
      obtain ⟨hAs, hgi⟩ := prune_ok hcO F hxS F.prune s.A hI.bi.inS A b evs hp
      have hB : BI c A s.W := ⟨hI.bi.big, hI.bi.nonneg, hI.bi.supp, fun l hl => hI.bi.inS l (hAs hl),
        fun l hl => hI.bi.fired l (hAs hl)⟩
      rcases hb : (c.chk (c.fire s.W (entOf c s))).bind
          (sortJ c F (Phase.comp c.G (insert (entOf c s) A) (entOf c s)) b) with
        W' | ⟨W', ε'⟩ | ⟨W', A''⟩ | _ | _ <;> rw [hb] at hsel <;> simp only [reduceCtorEq] at hsel
      simp only [SR.stop.injEq] at hsel
      obtain ⟨rfl, rfl⟩ := hsel
      obtain ⟨Wp, h1, h2, h3, h4, h5, h6, h7⟩ := adm_stop hU hV hF hc F hB hI.legal hxS hpx hgi hb
      refine ⟨Wp, h1, h2, h3, h4, h5, h7, fun ⟨he, hbig⟩ => ?_⟩
      rcases hcheck_stop h6 with h | h
      · rw [he] at h; norm_num at h
      · omega
    · simp at hsel

end EndSec

end QuiverMutation.SimpleDesc.Evict
