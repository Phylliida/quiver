import QuiverMutation.CEFam.Turing

/-!
# Finitely many oracle queries

**`turing_of_or`**: if `qs : α → List β` is primitive recursive and `p a ↔ ∃ b ∈ qs a, r b`, then
`chiP p ≤ᵀ chiP r` (ask the oracle about every element of the list `qs a`, answer yes iff one answer is yes).

Proof: an accumulator `oacc` defined by primitive recursion over the query index, whose step function calls the
oracle (`Nat.RecursiveIn.prec` with an oracle call inside the step), `recIn_oacc`.
-/

namespace IceComp

open Encodable

/-- The accumulator `acc(a, 0) = a₀(a)`, `acc(a, y+1) = s(a, y, acc(a, y), G(Q(a, y)))`. -/
def oacc (a0 : ℕ → ℕ) (s : ℕ → ℕ → ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ) (G : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a0 a
  | y + 1 => s a y (oacc a0 s Q G a y) (G (Q a y))

lemma comp_recIn {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) : Nat.RecursiveIn O fun n => Part.some (f n) :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hf)

/-- The accumulator is computable in the oracle `G`. -/
theorem recIn_oacc {G : ℕ → ℕ} {a0 : ℕ → ℕ} {s : ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (ha0 : Computable a0) (hs : Computable fun t : ℕ × ℕ × ℕ × ℕ => s t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hQ : Computable₂ Q) (hK : Computable K) :
    Nat.RecursiveIn {fun n => Part.some (G n)} fun n => Part.some (oacc a0 s Q G n (K n)) := by
  set O : Set (ℕ →. ℕ) := {fun n => Part.some (G n)}
  have hu1 : Computable fun t : ℕ => t.unpair.1 := Computable.fst.comp Computable.unpair
  have hu2 : Computable fun t : ℕ => t.unpair.2 := Computable.snd.comp Computable.unpair
  have hq : Computable fun t : ℕ => Q t.unpair.1 t.unpair.2.unpair.1 :=
    hQ.comp hu1 (hu1.comp hu2)
  have hGq : Nat.RecursiveIn O fun t => Part.some (G (Q t.unpair.1 t.unpair.2.unpair.1)) := by
    have := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle (fun n => Part.some (G n)) (Set.mem_singleton _))
      (comp_recIn (O := O) hq)
    refine this.of_eq fun t => ?_
    simp
  have hP := Nat.RecursiveIn.pair (comp_recIn (O := O) Computable.id) hGq
  have hs' : Computable fun m : ℕ =>
      s m.unpair.1.unpair.1 m.unpair.1.unpair.2.unpair.1 m.unpair.1.unpair.2.unpair.2 m.unpair.2 :=
    hs.comp (Computable.pair (hu1.comp hu1) (Computable.pair (hu1.comp (hu2.comp hu1))
      (Computable.pair (hu2.comp (hu2.comp hu1)) hu2)))
  have hstep : Nat.RecursiveIn O fun t =>
      Part.some (s t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2 (G (Q t.unpair.1 t.unpair.2.unpair.1))) := by
    refine (Nat.RecursiveIn.comp (comp_recIn hs') hP).of_eq fun t => ?_
    simp [Seq.seq]
  have hprec := Nat.RecursiveIn.prec (comp_recIn (O := O) ha0) hstep
  have hpk : Computable fun n => Nat.pair n (K n) := (Primrec₂.natPair.to_comp).comp Computable.id hK
  have key : ∀ n y, (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
      (fun y IH => IH.bind fun i => Part.some (s n y i (G (Q n y)))) y) = Part.some (oacc a0 s Q G n y) := by
    intro n y
    induction y with
    | zero => rfl
    | succ y ih =>
      show Part.bind (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
        (fun y IH => IH.bind fun i => Part.some (s n y i (G (Q n y)))) y) _ = _
      rw [ih, Part.bind_some]; rfl
  refine (Nat.RecursiveIn.comp hprec (comp_recIn hpk)).of_eq fun n => ?_
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair]
  exact key n (K n)

/-- With the step `i ↦ if g = 1 then 1 else i`, the accumulator records whether some answer is `1`. -/
lemma oacc_or (Q : ℕ → ℕ → ℕ) (G : ℕ → ℕ) (a : ℕ) :
    ∀ y, oacc (fun _ => 0) (fun _ _ i g => if g = 1 then 1 else i) Q G a y =
      if ∃ j < y, G (Q a j) = 1 then 1 else 0
  | 0 => by simp [oacc]
  | y + 1 => by
    rw [oacc, oacc_or Q G a y]
    by_cases h : G (Q a y) = 1
    · rw [if_pos h, if_pos ⟨y, Nat.lt_succ_self y, h⟩]
    · rw [if_neg h]
      congr 1
      apply propext
      constructor
      · rintro ⟨j, hj, e⟩; exact ⟨j, Nat.lt_succ_of_lt hj, e⟩
      · rintro ⟨j, hj, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact ⟨j, hj, e⟩
        · exact (h e).elim

/-- **Finitely many oracle queries.** -/
theorem turing_of_or {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {r : β → Prop}
    {qs : α → List β} (hqs : Primrec qs) (H : ∀ a, p a ↔ ∃ b ∈ qs a, r b) :
    TuringReducible (CEFam.chiP p) (CEFam.chiP r) := by
  classical
  let QL : ℕ → List ℕ := fun n => ((decode (α := α) n).map fun a => (qs a).map encode).getD []
  have hQL : Primrec QL :=
    Primrec.option_getD.comp (Primrec.option_map Primrec.decode
      (Primrec.list_map (hqs.comp Primrec.snd) (Primrec.encode.comp Primrec.snd).to₂)) (Primrec.const [])
  let Q : ℕ → ℕ → ℕ := fun n j => (QL n).getD j 0
  have hQ : Computable₂ Q := ((Primrec.list_getD 0).comp (hQL.comp Primrec.fst) Primrec.snd).to_comp
  have hK : Computable fun n => (QL n).length := (Primrec.list_length.comp hQL).to_comp
  have hs : Computable fun t : ℕ × ℕ × ℕ × ℕ => if t.2.2.2 = 1 then 1 else t.2.2.1 :=
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 1))
      (Primrec.const 1) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).to_comp
  have h := recIn_oacc (G := CEFam.chi r) (a0 := fun _ => 0)
    (s := fun _ _ i g => if g = 1 then 1 else i) (Computable.const 0) hs hQ hK
  rw [TuringReducible, RecursiveIn.iff_nat]
  refine h.of_eq fun n => ?_
  rw [oacc_or]
  show Part.some _ = Part.some (CEFam.chi p n)
  congr 1
  rcases hd : decode (α := α) n with _ | a
  · have : QL n = [] := by simp [QL, hd]
    simp [this, CEFam.chi, hd]
  · have hQL' : QL n = (qs a).map encode := by simp [QL, hd]
    have hchi : CEFam.chi p n = if p a then 1 else 0 := by simp [CEFam.chi, hd]
    rw [hchi]
    congr 1
    apply propext
    rw [H a]
    constructor
    · rintro ⟨j, hj, e⟩
      have hj' : j < (qs a).length := by simpa [hQL'] using hj
      refine ⟨(qs a)[j], List.getElem_mem hj', ?_⟩
      have : Q n j = encode (qs a)[j] := by simp [Q, hQL', hj']
      rw [this, CEFam.chi_encode] at e
      by_contra hr; rw [if_neg hr] at e; exact absurd e (by norm_num)
    · rintro ⟨b, hb, hrb⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      refine ⟨j, by simpa [hQL'] using hj, ?_⟩
      have : Q n j = encode (qs a)[j] := by simp [Q, hQL', hj]
      rw [this, CEFam.chi_encode, if_pos hrb]

end IceComp
