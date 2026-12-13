import QuiverMutation.CEFam.Sigma3

/-!
# Normal forms Σ⁰₁, Π⁰₁, Π⁰₂ and closure properties (for the Σ⁰₃ upper bound)

All matrices are primitive recursive. Quantifiers over a `Primcodable` type are reduced to
quantifiers over codes (`decode`).
-/

namespace CEFam

open Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β]

/-- Σ⁰₁ with primitive recursive matrix. -/
def Sig1P (q : α → Prop) : Prop := ∃ M : α × ℕ → Prop, PrimrecPred M ∧ ∀ x, q x ↔ ∃ c, M (x, c)

/-- Π⁰₁ with primitive recursive matrix. -/
def Pi1P (q : α → Prop) : Prop := ∃ M : α × ℕ → Prop, PrimrecPred M ∧ ∀ x, q x ↔ ∀ c, M (x, c)

/-- Π⁰₂ with primitive recursive matrix. -/
def Pi2P (q : α → Prop) : Prop := ∃ M : α × ℕ × ℕ → Prop, PrimrecPred M ∧ ∀ x, q x ↔ ∀ b, ∃ c, M (x, b, c)

theorem Sig1P.of_iff {q q' : α → Prop} (h : Sig1P q) (H : ∀ x, q x ↔ q' x) : Sig1P q' := by
  obtain ⟨M, hM, hq⟩ := h; exact ⟨M, hM, fun x => (H x).symm.trans (hq x)⟩

theorem Pi1P.of_iff {q q' : α → Prop} (h : Pi1P q) (H : ∀ x, q x ↔ q' x) : Pi1P q' := by
  obtain ⟨M, hM, hq⟩ := h; exact ⟨M, hM, fun x => (H x).symm.trans (hq x)⟩

theorem Pi2P.of_iff {q q' : α → Prop} (h : Pi2P q) (H : ∀ x, q x ↔ q' x) : Pi2P q' := by
  obtain ⟨M, hM, hq⟩ := h; exact ⟨M, hM, fun x => (H x).symm.trans (hq x)⟩

theorem Sigma3.of_iff {q q' : α → Prop} (h : Sigma3 q) (H : ∀ x, q x ↔ q' x) : Sigma3 q' := by
  obtain ⟨M, hM, hq⟩ := h; exact ⟨M, hM, fun x => (H x).symm.trans (hq x)⟩

theorem Sig1P.of_primrecPred {q : α → Prop} (h : PrimrecPred q) : Sig1P q :=
  ⟨fun z => q z.1, h.comp Primrec.fst, fun _ => ⟨fun hx => ⟨0, hx⟩, fun ⟨_, hx⟩ => hx⟩⟩

theorem Pi1P.of_primrecPred {q : α → Prop} (h : PrimrecPred q) : Pi1P q :=
  ⟨fun z => q z.1, h.comp Primrec.fst, fun _ => ⟨fun hx _ => hx, fun hx => hx 0⟩⟩

theorem Sig1P.comp {q : β → Prop} (h : Sig1P q) {f : α → β} (hf : Primrec f) : Sig1P fun x => q (f x) := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (f z.1, z.2), hM.comp (Primrec.pair (hf.comp Primrec.fst) Primrec.snd), fun x => hq (f x)⟩

theorem Pi1P.comp {q : β → Prop} (h : Pi1P q) {f : α → β} (hf : Primrec f) : Pi1P fun x => q (f x) := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (f z.1, z.2), hM.comp (Primrec.pair (hf.comp Primrec.fst) Primrec.snd), fun x => hq (f x)⟩

theorem Pi2P.comp {q : β → Prop} (h : Pi2P q) {f : α → β} (hf : Primrec f) : Pi2P fun x => q (f x) := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (f z.1, z.2), hM.comp (Primrec.pair (hf.comp Primrec.fst) Primrec.snd), fun x => hq (f x)⟩

/-- Projections of a code `n` to its two halves. -/
private theorem pr1 : Primrec fun z : α × ℕ => (z.1, z.2.unpair.1) :=
  Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
private theorem pr2 : Primrec fun z : α × ℕ => (z.1, z.2.unpair.2) :=
  Primrec.pair Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))

theorem Sig1P.and {q q' : α → Prop} (h : Sig1P q) (h' : Sig1P q') : Sig1P fun x => q x ∧ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  refine ⟨fun z => M (z.1, z.2.unpair.1) ∧ M' (z.1, z.2.unpair.2), (hM.comp pr1).and (hM'.comp pr2),
    fun x => ?_⟩
  beta_reduce
  rw [hq, hq']
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨Nat.pair a b, by simpa using ha, by simpa using hb⟩
  · rintro ⟨n, ha, hb⟩; exact ⟨⟨_, ha⟩, ⟨_, hb⟩⟩

theorem Sig1P.or {q q' : α → Prop} (h : Sig1P q) (h' : Sig1P q') : Sig1P fun x => q x ∨ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  refine ⟨fun z => M z ∨ M' z, hM.or hM', fun x => ?_⟩
  beta_reduce
  rw [hq, hq']
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, ha⟩)
    · exact ⟨a, Or.inl ha⟩
    · exact ⟨a, Or.inr ha⟩
  · rintro ⟨a, ha | ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩

theorem Sig1P.not {q : α → Prop} (h : Sig1P q) : Pi1P fun x => ¬ q x := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => ¬ M z, hM.not, fun x => by beta_reduce; rw [hq]; push Not; rfl⟩

theorem Pi1P.and {q q' : α → Prop} (h : Pi1P q) (h' : Pi1P q') : Pi1P fun x => q x ∧ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  refine ⟨fun z => M z ∧ M' z, hM.and hM', fun x => ?_⟩
  beta_reduce
  rw [hq, hq']
  exact ⟨fun ⟨ha, hb⟩ c => ⟨ha c, hb c⟩, fun h => ⟨fun c => (h c).1, fun c => (h c).2⟩⟩

theorem Pi1P.or {q q' : α → Prop} (h : Pi1P q) (h' : Pi1P q') : Pi1P fun x => q x ∨ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  refine ⟨fun z => M (z.1, z.2.unpair.1) ∨ M' (z.1, z.2.unpair.2), (hM.comp pr1).or (hM'.comp pr2),
    fun x => ?_⟩
  beta_reduce
  rw [hq, hq']
  constructor
  · rintro (ha | hb) n
    · exact Or.inl (ha _)
    · exact Or.inr (hb _)
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
    rcases h (Nat.pair a b) with h1 | h1
    · simp at h1; exact ha h1
    · simp at h1; exact hb h1

theorem Sig1P.pi2 {q : α → Prop} (h : Sig1P q) : Pi2P q := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (z.1, z.2.2), hM.comp (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd)),
    fun x => by beta_reduce; rw [hq]; exact ⟨fun ⟨c, hc⟩ _ => ⟨c, hc⟩, fun h => h 0⟩⟩

theorem Pi1P.pi2 {q : α → Prop} (h : Pi1P q) : Pi2P q := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M (z.1, z.2.1), hM.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)),
    fun x => by beta_reduce; rw [hq]; exact ⟨fun h b => ⟨0, h b⟩, fun h b => (h b).elim fun _ hc => hc⟩⟩

theorem Pi2P.and {q q' : α → Prop} (h : Pi2P q) (h' : Pi2P q') : Pi2P fun x => q x ∧ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  -- `b` even/odd style split via `unpair`: `b.unpair.1 = 0` selects the first conjunct
  refine ⟨fun z => (z.2.1.unpair.1 = 0 → M (z.1, z.2.1.unpair.2, z.2.2)) ∧
      (z.2.1.unpair.1 ≠ 0 → M' (z.1, z.2.1.unpair.2, z.2.2)), ?_, fun x => ?_⟩
  · have hb1 : Primrec fun z : α × ℕ × ℕ => z.2.1.unpair.1 :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd))
    have hm : Primrec fun z : α × ℕ × ℕ => (z.1, z.2.1.unpair.2, z.2.2) :=
      Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
    have h0 : PrimrecPred fun z : α × ℕ × ℕ => z.2.1.unpair.1 = 0 := Primrec.eq.comp hb1 (Primrec.const 0)
    refine ((h0.not.or (hM.comp hm)).and (h0.or (hM'.comp hm))).of_eq fun z => ?_
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨fun h => h1.resolve_left (not_not.2 h), fun h => h2.resolve_left h⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(em _).elim (fun h => Or.inr (h1 h)) Or.inl, (em _).elim Or.inl (fun h => Or.inr (h2 h))⟩
  · beta_reduce
    rw [hq, hq']
    constructor
    · rintro ⟨ha, hb⟩ b
      by_cases h0 : b.unpair.1 = 0
      · obtain ⟨c, hc⟩ := ha b.unpair.2
        exact ⟨c, fun _ => hc, fun h => absurd h0 h⟩
      · obtain ⟨c, hc⟩ := hb b.unpair.2
        exact ⟨c, fun h => absurd h h0, fun _ => hc⟩
    · intro h
      refine ⟨fun b => ?_, fun b => ?_⟩
      · obtain ⟨c, hc, -⟩ := h (Nat.pair 0 b)
        exact ⟨c, by simpa using hc (by simp)⟩
      · obtain ⟨c, -, hc⟩ := h (Nat.pair 1 b)
        exact ⟨c, by simpa using hc (by simp)⟩

theorem Pi2P.or {q q' : α → Prop} (h : Pi2P q) (h' : Pi2P q') : Pi2P fun x => q x ∨ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  have hm1 : Primrec fun z : α × ℕ × ℕ => (z.1, z.2.1.unpair.1, z.2.2.unpair.1) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  have hm2 : Primrec fun z : α × ℕ × ℕ => (z.1, z.2.1.unpair.2, z.2.2.unpair.2) :=
    Primrec.pair Primrec.fst (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))))
  refine ⟨fun z => M (z.1, z.2.1.unpair.1, z.2.2.unpair.1) ∨ M' (z.1, z.2.1.unpair.2, z.2.2.unpair.2),
    (hM.comp hm1).or (hM'.comp hm2), fun x => ?_⟩
  beta_reduce
  rw [hq, hq']
  constructor
  · rintro (ha | hb) b
    · obtain ⟨c, hc⟩ := ha b.unpair.1
      exact ⟨Nat.pair c 0, Or.inl (by simpa using hc)⟩
    · obtain ⟨c, hc⟩ := hb b.unpair.2
      exact ⟨Nat.pair 0 c, Or.inr (by simpa using hc)⟩
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
    obtain ⟨c, hc | hc⟩ := h (Nat.pair a b)
    · simp only [Nat.unpair_pair] at hc; exact ha _ hc
    · simp only [Nat.unpair_pair] at hc; exact hb _ hc

/-- `∀ p : β` over a `Primcodable` type. -/
theorem Pi2P.forall {q : α × β → Prop} (h : Pi2P q) : Pi2P fun x => ∀ p : β, q (x, p) := by
  obtain ⟨M, hM, hq⟩ := h
  -- `b = ⟨n, b'⟩`: decode `n`
  let M2 : α × ℕ × ℕ → Prop := fun z =>
    (decode (α := β) z.2.1.unpair.1).elim True fun p => M ((z.1, p), z.2.1.unpair.2, z.2.2)
  refine ⟨M2, ?_, fun x => ?_⟩
  · classical
    have hd : Primrec fun z : α × ℕ × ℕ => decode (α := β) z.2.1.unpair.1 :=
      Primrec.decode.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
    have hin : Primrec₂ fun (z : α × ℕ × ℕ) (p : β) => decide (M ((z.1, p), z.2.1.unpair.2, z.2.2)) :=
      (hM.decide.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))).to₂
    have hB := Primrec.option_casesOn hd (Primrec.const true) hin
    refine (PrimrecPred.of_eq (Primrec.eq.comp hB (Primrec.const true)) fun z => ?_)
    simp only [M2]
    cases decode (α := β) z.2.1.unpair.1 <;> simp
  · simp only [hq, M2]
    constructor
    · intro h b
      cases hdb : decode (α := β) b.unpair.1 with
      | none => exact ⟨0, by simp⟩
      | some p =>
        obtain ⟨c, hc⟩ := h p b.unpair.2
        exact ⟨c, by simpa using hc⟩
    · intro h p b
      obtain ⟨c, hc⟩ := h (Nat.pair (encode p) b)
      exact ⟨c, by simpa using hc⟩

/-- `∃ p : β` in front of a Π⁰₂ predicate gives Σ⁰₃. -/
theorem Sigma3.of_exists {q : α × β → Prop} (h : Pi2P q) : Sigma3 fun x => ∃ p : β, q (x, p) := by
  obtain ⟨M, hM, hq⟩ := h
  let M3 : α × ℕ × ℕ × ℕ → Prop := fun z =>
    (decode (α := β) z.2.1).elim False fun p => M ((z.1, p), z.2.2.1, z.2.2.2)
  refine ⟨M3, ?_, fun x => ?_⟩
  · classical
    have hd : Primrec fun z : α × ℕ × ℕ × ℕ => decode (α := β) z.2.1 :=
      Primrec.decode.comp (Primrec.fst.comp Primrec.snd)
    have hin : Primrec₂ fun (z : α × ℕ × ℕ × ℕ) (p : β) => decide (M ((z.1, p), z.2.2.1, z.2.2.2)) :=
      (hM.decide.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))).to₂
    have hB := Primrec.option_casesOn hd (Primrec.const false) hin
    refine (PrimrecPred.of_eq (Primrec.eq.comp hB (Primrec.const true)) fun z => ?_)
    simp only [M3]
    cases decode (α := β) z.2.1 <;> simp
  · simp only [hq, M3]
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨encode p, fun b => by simpa using hp b⟩
    · rintro ⟨a, ha⟩
      cases hda : decode (α := β) a with
      | none =>
        obtain ⟨c, hc⟩ := ha 0
        simp [hda] at hc
      | some p =>
        refine ⟨p, fun b => ?_⟩
        obtain ⟨c, hc⟩ := ha b
        exact ⟨c, by simpa [hda] using hc⟩

/-- A Π⁰₂ conjunct can be absorbed into Σ⁰₃. -/
theorem Sigma3.and_pi2 {q q' : α → Prop} (h : Pi2P q) (h' : Sigma3 q') : Sigma3 fun x => q x ∧ q' x := by
  obtain ⟨M, hM, hq⟩ := h
  obtain ⟨M', hM', hq'⟩ := h'
  -- `∃ a ∀ b ∃ c`, with `b = ⟨b₁, b₂⟩`, `c = ⟨c₁, c₂⟩`
  refine ⟨fun z => M (z.1, z.2.2.1.unpair.1, z.2.2.2.unpair.1) ∧
      M' (z.1, z.2.1, z.2.2.1.unpair.2, z.2.2.2.unpair.2), ?_, fun x => ?_⟩
  · exact (hM.comp (Primrec.pair Primrec.fst (Primrec.pair
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))).and
      (hM'.comp (Primrec.pair Primrec.fst (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.pair
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))))))
  · beta_reduce
    rw [hq, hq']
    constructor
    · rintro ⟨h1, a, h2⟩
      refine ⟨a, fun b => ?_⟩
      obtain ⟨c1, hc1⟩ := h1 b.unpair.1
      obtain ⟨c2, hc2⟩ := h2 b.unpair.2
      exact ⟨Nat.pair c1 c2, by simpa using hc1, by simpa using hc2⟩
    · rintro ⟨a, h⟩
      refine ⟨fun b => ?_, a, fun b => ?_⟩
      · obtain ⟨c, hc, -⟩ := h (Nat.pair b 0)
        exact ⟨_, by simpa using hc⟩
      · obtain ⟨c, -, hc⟩ := h (Nat.pair 0 b)
        exact ⟨_, by simpa using hc⟩

/-- `∀ n` in front of a Σ⁰₁ predicate gives Π⁰₂. -/
theorem Pi2P.forall_sig1 {q : α × ℕ → Prop} (h : Sig1P q) : Pi2P fun x => ∀ n, q (x, n) := by
  obtain ⟨M, hM, hq⟩ := h
  exact ⟨fun z => M ((z.1, z.2.1), z.2.2), hM.comp (Primrec.pair (Primrec.pair Primrec.fst
    (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)), fun x => by simp only [hq]⟩

end CEFam
