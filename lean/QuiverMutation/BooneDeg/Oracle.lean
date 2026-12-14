import QuiverMutation.CEFam.Turing

/-!
# BOONEDEG: truth-table reductions are Turing reductions

**`turing_of_tt`**: if `qs : α → List β` and `H : α → List Bool → Bool` are computable and
`p a ↔ H a ((qs a).map (decide ∘ r)) = true`, then `chiP p ≤ᵀ chiP r` (ask the oracle about every query, then
evaluate `H`). The accumulator `oaccB` and `recIn_oaccB` follow `IceComp/Oracle.lean` (copied to keep the
directories independent).
-/

namespace BooneDeg

open Encodable

/-- The accumulator `acc(a, 0) = a₀(a)`, `acc(a, y+1) = s(a, y, acc(a, y), G(Q(a, y)))`. -/
def oaccB (a0 : ℕ → ℕ) (s : ℕ → ℕ → ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ) (G : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a0 a
  | y + 1 => s a y (oaccB a0 s Q G a y) (G (Q a y))

theorem comp_recInB {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (hf : Computable f) :
    Nat.RecursiveIn O fun n => Part.some (f n) :=
  Nat.Partrec.recursiveIn (Partrec.nat_iff.1 hf)

theorem recIn_oaccB {G : ℕ → ℕ} {a0 : ℕ → ℕ} {s : ℕ → ℕ → ℕ → ℕ → ℕ} {Q : ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (ha0 : Computable a0) (hs : Computable fun t : ℕ × ℕ × ℕ × ℕ => s t.1 t.2.1 t.2.2.1 t.2.2.2)
    (hQ : Computable₂ Q) (hK : Computable K) :
    Nat.RecursiveIn {fun n => Part.some (G n)} fun n => Part.some (oaccB a0 s Q G n (K n)) := by
  set O : Set (ℕ →. ℕ) := {fun n => Part.some (G n)}
  have hu1 : Computable fun t : ℕ => t.unpair.1 := Computable.fst.comp Computable.unpair
  have hu2 : Computable fun t : ℕ => t.unpair.2 := Computable.snd.comp Computable.unpair
  have hq : Computable fun t : ℕ => Q t.unpair.1 t.unpair.2.unpair.1 :=
    hQ.comp hu1 (hu1.comp hu2)
  have hGq : Nat.RecursiveIn O fun t => Part.some (G (Q t.unpair.1 t.unpair.2.unpair.1)) := by
    have := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle (fun n => Part.some (G n)) (Set.mem_singleton _))
      (comp_recInB (O := O) hq)
    refine this.of_eq fun t => ?_
    simp
  have hP := Nat.RecursiveIn.pair (comp_recInB (O := O) Computable.id) hGq
  have hs' : Computable fun m : ℕ =>
      s m.unpair.1.unpair.1 m.unpair.1.unpair.2.unpair.1 m.unpair.1.unpair.2.unpair.2 m.unpair.2 :=
    hs.comp (Computable.pair (hu1.comp hu1) (Computable.pair (hu1.comp (hu2.comp hu1))
      (Computable.pair (hu2.comp (hu2.comp hu1)) hu2)))
  have hstep : Nat.RecursiveIn O fun t =>
      Part.some (s t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2 (G (Q t.unpair.1 t.unpair.2.unpair.1))) := by
    refine (Nat.RecursiveIn.comp (comp_recInB hs') hP).of_eq fun t => ?_
    simp [Seq.seq]
  have hprec := Nat.RecursiveIn.prec (comp_recInB (O := O) ha0) hstep
  have hpk : Computable fun n => Nat.pair n (K n) := (Primrec₂.natPair.to_comp).comp Computable.id hK
  have key : ∀ n y, (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
      (fun y IH => IH.bind fun i => Part.some (s n y i (G (Q n y)))) y) = Part.some (oaccB a0 s Q G n y) := by
    intro n y
    induction y with
    | zero => rfl
    | succ y ih =>
      show Part.bind (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
        (fun y IH => IH.bind fun i => Part.some (s n y i (G (Q n y)))) y) _ = _
      rw [ih, Part.bind_some]; rfl
  refine (Nat.RecursiveIn.comp hprec (comp_recInB hpk)).of_eq fun n => ?_
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair]
  exact key n (K n)

/-- The answer-list accumulator. -/
def ansStep (_n _y st g : ℕ) : ℕ := encode ((decode (α := List ℕ) st).getD [] ++ [g])

theorem oacc_ans (QL : ℕ → List ℕ) (G : ℕ → ℕ) (n : ℕ) :
    ∀ y, y ≤ (QL n).length →
      oaccB (fun _ => encode ([] : List ℕ)) ansStep (fun n y => (QL n).getD y 0) G n y =
        encode (((QL n).take y).map G)
  | 0, _ => by simp [oaccB]
  | y + 1, hy => by
    rw [oaccB, oacc_ans QL G n y (by omega), ansStep, encodek, Option.getD_some]
    congr 1
    rw [List.take_succ, List.map_append, List.getD_eq_getElem _ _ (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl

open Classical in
/-- **Truth-table reductions are Turing reductions.** -/
theorem turing_of_tt {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {r : β → Prop}
    {qs : α → List β} {H : α → List Bool → Bool} (hqs : Primrec qs) (hH : Primrec₂ H)
    (hpH : ∀ a, p a ↔ H a ((qs a).map fun b => decide (r b)) = true) :
    TuringReducible (CEFam.chiP p) (CEFam.chiP r) := by
  let QL : ℕ → List ℕ := fun n => ((decode (α := α) n).map fun a => (qs a).map encode).getD []
  have hQL : Computable QL :=
    (Primrec.option_getD.comp (Primrec.option_map Primrec.decode
      (Primrec.list_map (hqs.comp Primrec.snd) (Primrec.encode.comp Primrec.snd).to₂).to₂)
      (Primrec.const [])).to_comp
  have hQ : Computable₂ fun n y => (QL n).getD y 0 :=
    (Primrec.list_getD 0).to_comp.comp (hQL.comp Computable.fst) Computable.snd
  have hK : Computable fun n => (QL n).length := Computable.list_length.comp hQL
  have hs : Computable fun t : ℕ × ℕ × ℕ × ℕ => ansStep t.1 t.2.1 t.2.2.1 t.2.2.2 := by
    unfold ansStep
    exact Computable.encode.comp (Computable.list_append.comp
      (Computable.option_getD (Computable.decode.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Computable.const []))
      (Computable.list_cons.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (Computable.const [])))
  have hacc := recIn_oaccB (G := CEFam.chi r) (Computable.const (encode ([] : List ℕ))) hs hQ hK
  -- the final evaluation
  let fin : ℕ → ℕ → ℕ := fun n st => ((decode (α := α) n).map fun a =>
    if H a (((decode (α := List ℕ) st).getD []).map fun g => decide (g = 1)) then 1 else 0).getD 0
  have hans : Primrec fun x : (ℕ × ℕ) × α =>
      ((decode (α := List ℕ) x.1.2).getD []).map fun g => decide (g = 1) :=
    Primrec.list_map (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.const [])) (Primrec.eq.comp (Primrec.snd (α := (ℕ × ℕ) × α) (β := ℕ))
        (Primrec.const 1)).decide.to₂
  have hin : Primrec₂ fun (q : ℕ × ℕ) (a : α) =>
      if H a (((decode (α := List ℕ) q.2).getD []).map fun g => decide (g = 1)) = true then 1 else 0 :=
    Primrec.ite (Primrec.eq.comp (hH.comp Primrec.snd hans) (Primrec.const true)) (Primrec.const 1)
      (Primrec.const 0)
  have hfin : Computable₂ fin :=
    (Primrec.option_getD.comp (Primrec.option_map (Primrec.decode.comp Primrec.fst) hin)
      (Primrec.const 0)).to_comp
  rw [TuringReducible, RecursiveIn.iff_nat]
  have hall : Nat.RecursiveIn {fun n => Part.some (CEFam.chi r n)} fun n =>
      Part.some (fin n (oaccB (fun _ => encode ([] : List ℕ)) ansStep (fun n y => (QL n).getD y 0)
        (CEFam.chi r) n (QL n).length)) := by
    have hP := Nat.RecursiveIn.pair (comp_recInB Computable.id) hacc
    have hF' : Computable fun m : ℕ => fin m.unpair.1 m.unpair.2 :=
      hfin.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
    refine (Nat.RecursiveIn.comp (comp_recInB hF') hP).of_eq fun n => ?_
    simp [Seq.seq]
  refine hall.of_eq fun n => ?_
  show Part.some _ = Part.some (CEFam.chi p n)
  congr 1
  rw [oacc_ans QL (CEFam.chi r) n _ le_rfl, List.take_length]
  rcases hd : decode (α := α) n with _ | a
  · simp [fin, CEFam.chi, hd]
  · have hQLn : QL n = (qs a).map encode := by simp [QL, hd]
    simp only [fin, hd, Option.map_some, Option.getD_some, encodek, hQLn, List.map_map]
    have hans : ((qs a).map ((fun g => decide (g = 1)) ∘ CEFam.chi r ∘ encode)) =
        (qs a).map fun b => decide (r b) := by
      apply List.map_congr_left
      intro b _
      simp only [Function.comp_apply, CEFam.chi_encode]
      split_ifs <;> simp_all
    rw [hans, CEFam.chi, hd]
    simp only [Option.elim_some]
    by_cases hp : p a
    · rw [if_pos hp, if_pos ((hpH a).1 hp)]
    · rw [if_neg hp, if_neg (fun h => hp ((hpH a).2 h))]

end BooneDeg
