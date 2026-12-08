import QuiverMutation.GIUp.Oracle

/-!
# Greedy matching for difunctional relations

`greedyO t L L'`: for each `a ∈ L` in turn, take the first `b` of the remaining list `L'` with `t a b`, remove
it, and continue; accept if every `a` found a partner and nothing remains. If the tests decide a relation `R` that
is *difunctional* (`R a b`, `R a c`, `R d b` imply `R d c`; e.g. `R a b ↔ E (f a) (g b)` for an equivalence
relation `E`), then the greedy choice never blocks a perfect matching (`greedyO_iff`):
`greedyO t L L'` accepts iff `L'` can be permuted to a list elementwise `R`-related to `L`.

Steps: the tests, plus `|L'|` for each removal. Queries: those of the tests run (`queries_greedyO_mem`).
-/

namespace QuiverMutation

namespace GIUp

open OCosted

variable {α β : Type}

/-- The first `b ∈ l` passing the test (tests run in order until one passes). -/
def findO (t : β → OCosted Bool) : List β → OCosted (Option β)
  | [] => pure none
  | b :: l => t b >>= fun ok => if ok then pure (some b) else findO t l

/-- **Greedy matching.** -/
def greedyO [DecidableEq β] (t : α → β → OCosted Bool) : List α → List β → OCosted Bool
  | [], l' => pure l'.isEmpty
  | a :: l, l' => findO (t a) l' >>= fun o =>
    match o with
    | none => pure false
    | some b => otick l'.length >>= fun _ => greedyO t l (l'.erase b)

lemma val_findO (t : β → OCosted Bool) : ∀ l, (findO t l).val = l.find? fun b => (t b).val
  | [] => rfl
  | b :: l => by
    simp only [findO, val_bind, List.find?_cons]
    cases (t b).val
    · simp [val_findO t l]
    · simp

lemma forall₂_middle {R : α → β → Prop} :
    ∀ (X : List β) {L : List α} {b : β} {Y : List β}, List.Forall₂ R L (X ++ b :: Y) →
      ∃ LX d LY, L = LX ++ d :: LY ∧ List.Forall₂ R LX X ∧ R d b ∧ List.Forall₂ R LY Y := by
  intro X
  induction X with
  | nil =>
    intro L b Y h
    obtain ⟨d, LY, hd, hY, rfl⟩ := List.forall₂_cons_right_iff.1 h
    exact ⟨[], d, LY, rfl, List.Forall₂.nil, hd, hY⟩
  | cons x X ih =>
    intro L b Y h
    obtain ⟨a, L', ha, hL', rfl⟩ := List.forall₂_cons_right_iff.1 h
    obtain ⟨LX, d, LY, rfl, h1, h2, h3⟩ := ih hL'
    exact ⟨a :: LX, d, LY, rfl, List.Forall₂.cons ha h1, h2, h3⟩

/-- **Correctness of the greedy matching.** -/
theorem greedyO_iff [DecidableEq β] (t : α → β → OCosted Bool) (R : α → β → Prop)
    (hdi : ∀ a d b c, R a b → R a c → R d b → R d c) :
    ∀ (L : List α) (L' : List β), (∀ a ∈ L, ∀ b ∈ L', ((t a b).val = true ↔ R a b)) →
      ((greedyO t L L').val = true ↔ ∃ l, l.Perm L' ∧ List.Forall₂ R L l) := by
  intro L
  induction L with
  | nil =>
    intro L' _
    simp only [greedyO, val_pure, List.isEmpty_iff, List.forall₂_nil_left_iff]
    constructor
    · rintro rfl; exact ⟨[], List.Perm.nil, rfl⟩
    · rintro ⟨l, hp, rfl⟩; exact List.Perm.nil_eq hp |>.symm
  | cons a L ih =>
    intro L' ht
    simp only [greedyO, val_bind, val_findO]
    cases hf : L'.find? (fun b => (t a b).val) with
    | none =>
      simp only [val_pure, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro l hp h2
      obtain ⟨c, l₂, hac, -, rfl⟩ := List.forall₂_cons_left_iff.1 h2
      have hc : c ∈ L' := hp.subset (List.mem_cons_self)
      have := List.find?_eq_none.1 hf c hc
      exact this ((ht a List.mem_cons_self c hc).2 hac)
    | some b =>
      simp only [val_bind]
      have hb : b ∈ L' := List.mem_of_find?_eq_some hf
      have hab : R a b := (ht a List.mem_cons_self b hb).1 (List.find?_some (p := fun b => (t a b).val) hf)
      rw [ih (L'.erase b) fun a' ha' b' hb' => ht a' (List.mem_cons_of_mem _ ha') b' (List.mem_of_mem_erase hb')]
      constructor
      · rintro ⟨l₁, hp, h2⟩
        exact ⟨b :: l₁, (hp.cons b).trans (List.perm_cons_erase hb).symm, List.Forall₂.cons hab h2⟩
      · rintro ⟨l, hp, h2⟩
        obtain ⟨c, l₂, hac, hl₂, rfl⟩ := List.forall₂_cons_left_iff.1 h2
        have hpe : List.Perm (c :: l₂) (b :: L'.erase b) := hp.trans (List.perm_cons_erase hb)
        by_cases hcb : c = b
        · subst hcb; exact ⟨l₂, hpe.cons_inv, hl₂⟩
        · have hbl : b ∈ l₂ := by
            have : b ∈ c :: l₂ := hp.symm.subset hb
            rcases List.mem_cons.1 this with e | e
            · exact absurd e.symm hcb
            · exact e
          obtain ⟨X, Y, rfl⟩ := List.append_of_mem hbl
          obtain ⟨LX, d, LY, rfl, h1, hdb, h3⟩ := forall₂_middle X hl₂
          refine ⟨X ++ c :: Y, ?_, List.rel_append h1 (List.Forall₂.cons (hdi a d b c hab hac hdb) h3)⟩
          have e1 : List.Perm (b :: (X ++ c :: Y)) (c :: (X ++ b :: Y)) :=
            ((List.perm_middle.cons b).trans (List.Perm.swap c b _)).trans (List.perm_middle.cons c).symm
          exact (e1.trans hpe).cons_inv

/-! ### Steps and queries -/

lemma cost_findO_le (t : β → OCosted Bool) (C : ℕ) : ∀ l, (∀ b ∈ l, (t b).cost ≤ C) →
    (findO t l).cost ≤ l.length * C
  | [], _ => by simp [findO]
  | b :: l, h => by
    simp only [findO, cost_bind, List.length_cons]
    have h1 := h b List.mem_cons_self
    have h2 := cost_findO_le t C l fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    split <;> (try simp only [cost_pure]) <;> nlinarith

lemma queries_findO_mem (t : β → OCosted Bool) : ∀ l, ∀ q ∈ (findO t l).queries, ∃ b ∈ l, q ∈ (t b).queries
  | [], q, hq => by simp [findO] at hq
  | b :: l, q, hq => by
    simp only [findO, queries_bind, List.mem_append] at hq
    rcases hq with hq | hq
    · exact ⟨b, List.mem_cons_self, hq⟩
    · split at hq
      · simp at hq
      · obtain ⟨b', hb', h⟩ := queries_findO_mem t l q hq
        exact ⟨b', List.mem_cons_of_mem _ hb', h⟩

lemma queries_findO_length (t : β → OCosted Bool) (Q : ℕ) : ∀ l, (∀ b ∈ l, (t b).queries.length ≤ Q) →
    (findO t l).queries.length ≤ l.length * Q
  | [], _ => by simp [findO]
  | b :: l, h => by
    simp only [findO, queries_bind, List.length_append, List.length_cons]
    have h1 := h b List.mem_cons_self
    have h2 := queries_findO_length t Q l fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    split <;> (try simp only [queries_pure, List.length_nil]) <;> nlinarith

lemma cost_greedyO_le [DecidableEq β] (t : α → β → OCosted Bool) (C : ℕ) :
    ∀ (L : List α) (L' : List β), (∀ a ∈ L, ∀ b ∈ L', (t a b).cost ≤ C) →
      (greedyO t L L').cost ≤ L.length * (L'.length * C + L'.length)
  | [], L', _ => by simp [greedyO]
  | a :: L, L', h => by
    simp only [greedyO, cost_bind, List.length_cons]
    have h1 := cost_findO_le (t a) C L' fun b hb => h a List.mem_cons_self b hb
    split
    · simp only [cost_pure]; nlinarith
    · next b hfb =>
      simp only [cost_bind, cost_otick]
      have hlen : (L'.erase b).length ≤ L'.length := List.length_erase_le
      have h2 := cost_greedyO_le t C L (L'.erase b) fun a' ha' b' hb' =>
        h a' (List.mem_cons_of_mem _ ha') b' (List.mem_of_mem_erase hb')
      have h3 : L.length * ((L'.erase b).length * C + (L'.erase b).length) ≤
          L.length * (L'.length * C + L'.length) := by gcongr
      nlinarith

lemma queries_greedyO_length [DecidableEq β] (t : α → β → OCosted Bool) (Q : ℕ) :
    ∀ (L : List α) (L' : List β), (∀ a ∈ L, ∀ b ∈ L', (t a b).queries.length ≤ Q) →
      (greedyO t L L').queries.length ≤ L.length * (L'.length * Q)
  | [], L', _ => by simp [greedyO]
  | a :: L, L', h => by
    simp only [greedyO, queries_bind, List.length_append, List.length_cons]
    have h1 := queries_findO_length (t a) Q L' fun b hb => h a List.mem_cons_self b hb
    split
    · simp only [queries_pure, List.length_nil]; nlinarith
    · next b hfb =>
      simp only [queries_bind, queries_otick, List.nil_append]
      have hlen : (L'.erase b).length ≤ L'.length := List.length_erase_le
      have h2 := queries_greedyO_length t Q L (L'.erase b) fun a' ha' b' hb' =>
        h a' (List.mem_cons_of_mem _ ha') b' (List.mem_of_mem_erase hb')
      have h3 : L.length * ((L'.erase b).length * Q) ≤ L.length * (L'.length * Q) := by gcongr
      nlinarith

lemma queries_greedyO_mem [DecidableEq β] (t : α → β → OCosted Bool) :
    ∀ (L : List α) (L' : List β), ∀ q ∈ (greedyO t L L').queries, ∃ a ∈ L, ∃ b ∈ L', q ∈ (t a b).queries
  | [], L', q, hq => by simp [greedyO] at hq
  | a :: L, L', q, hq => by
    simp only [greedyO, queries_bind, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨b, hb, h⟩ := queries_findO_mem (t a) L' q hq
      exact ⟨a, List.mem_cons_self, b, hb, h⟩
    · split at hq
      · simp at hq
      · next b hfb =>
        simp only [queries_bind, queries_otick, List.nil_append] at hq
        obtain ⟨a', ha', b', hb', h⟩ := queries_greedyO_mem t L (L'.erase b) q hq
        exact ⟨a', List.mem_cons_of_mem _ ha', b', List.mem_of_mem_erase hb', h⟩

end GIUp

end QuiverMutation
