import QuiverMutation.IceComp.Oracle

/-!
# Adaptive oracle protocols

**`turing_of_fold`**: a predicate `p` is Turing reducible to `r` if `p a` is decided by the following protocol:
run through a computable list of letters `ls a`, starting from a computable state `i0 a`; at each letter `c`
ask the oracle about the computable query `qf a s c` and update the state by the computable map
`st a s c answer`; finally apply a partial computable decision `g a s` (which must be defined on the final
state and give the right answer there). This covers finite adaptive query protocols followed by a terminating
unbounded search.

Proof: the ℕ-level accumulator `oacc2` (primitive recursion whose step calls the oracle on a query computed from
the current accumulator), then composition with the partial recursive final stage.
-/

namespace IceComp

open Encodable

/-- The accumulator with adaptive queries: `acc 0 = a0 a`, `acc (y+1) = s a acc (G (Q a acc))`. -/
def oacc2 (a0 : ℕ → ℕ) (s : ℕ → ℕ → ℕ → ℕ) (Q : ℕ → ℕ → ℕ) (G : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a0 a
  | y + 1 => s a (oacc2 a0 s Q G a y) (G (Q a (oacc2 a0 s Q G a y)))

/-- The adaptive accumulator is computable in the oracle `G`. -/
theorem recIn_oacc2 {G : ℕ → ℕ} {a0 : ℕ → ℕ} {s : ℕ → ℕ → ℕ → ℕ} {Q : ℕ → ℕ → ℕ} {K : ℕ → ℕ}
    (ha0 : Computable a0) (hs : Computable fun t : ℕ × ℕ × ℕ => s t.1 t.2.1 t.2.2)
    (hQ : Computable₂ Q) (hK : Computable K) :
    Nat.RecursiveIn {fun n => Part.some (G n)} fun n => Part.some (oacc2 a0 s Q G n (K n)) := by
  set O : Set (ℕ →. ℕ) := {fun n => Part.some (G n)}
  have hu1 : Computable fun t : ℕ => t.unpair.1 := Computable.fst.comp Computable.unpair
  have hu2 : Computable fun t : ℕ => t.unpair.2 := Computable.snd.comp Computable.unpair
  have hq : Computable fun t : ℕ => Q t.unpair.1 t.unpair.2.unpair.2 := hQ.comp hu1 (hu2.comp hu2)
  have hGq : Nat.RecursiveIn O fun t => Part.some (G (Q t.unpair.1 t.unpair.2.unpair.2)) := by
    have := Nat.RecursiveIn.comp (Nat.RecursiveIn.oracle (fun n => Part.some (G n)) (Set.mem_singleton _))
      (comp_recIn (O := O) hq)
    refine this.of_eq fun t => ?_
    simp
  have hP := Nat.RecursiveIn.pair (comp_recIn (O := O) Computable.id) hGq
  have hs' : Computable fun m : ℕ => s m.unpair.1.unpair.1 m.unpair.1.unpair.2.unpair.2 m.unpair.2 :=
    hs.comp (Computable.pair (hu1.comp hu1) (Computable.pair (hu2.comp (hu2.comp hu1)) hu2))
  have hstep : Nat.RecursiveIn O fun t =>
      Part.some (s t.unpair.1 t.unpair.2.unpair.2 (G (Q t.unpair.1 t.unpair.2.unpair.2))) := by
    refine (Nat.RecursiveIn.comp (comp_recIn hs') hP).of_eq fun t => ?_
    simp [Seq.seq]
  have hprec := Nat.RecursiveIn.prec (comp_recIn (O := O) ha0) hstep
  have hpk : Computable fun n => Nat.pair n (K n) := (Primrec₂.natPair.to_comp).comp Computable.id hK
  have key : ∀ n y, (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
      (fun y IH => IH.bind fun i => Part.some (s n i (G (Q n i)))) y) = Part.some (oacc2 a0 s Q G n y) := by
    intro n y
    induction y with
    | zero => rfl
    | succ y ih =>
      show Part.bind (Nat.rec (motive := fun _ => Part ℕ) (Part.some (a0 n))
        (fun y IH => IH.bind fun i => Part.some (s n i (G (Q n i)))) y) _ = _
      rw [ih, Part.bind_some]; rfl
  refine (Nat.RecursiveIn.comp hprec (comp_recIn hpk)).of_eq fun n => ?_
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair]
  exact key n (K n)

section Typed

variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

/-- The query at a (state, remaining letters) pair. -/
def tq (qf : α → σ → γ → β) (a : α) (x : σ × List γ) : Option β := x.2.head?.map (qf a x.1)

/-- The update at a (state, remaining letters) pair, given the oracle's answer. -/
def tu (st : α → σ → γ → Bool → σ) (a : α) (x : σ × List γ) (b : Bool) : σ × List γ :=
  ((x.2.head?.map fun c => st a x.1 c b).getD x.1, x.2.tail)

/-- The oracle fold. -/
def ofold (O : β → Bool) (qf : α → σ → γ → β) (st : α → σ → γ → Bool → σ) (a : α) (s : σ) (l : List γ) : σ :=
  l.foldl (fun s c => st a s c (O (qf a s c))) s

lemma iterate_tu (O : β → Bool) (qf : α → σ → γ → β) (st : α → σ → γ → Bool → σ) (a : α) :
    ∀ (l : List γ) (s : σ), (fun x => tu st a x ((tq qf a x).elim false O))^[l.length] (s, l) =
      (ofold O qf st a s l, [])
  | [], s => rfl
  | c :: l, s => by
    rw [List.length_cons, Function.iterate_succ_apply]
    exact iterate_tu O qf st a l _

/-- Decoding the input and the accumulator. -/
def decS (α σ γ : Type*) [Primcodable α] [Primcodable σ] [Primcodable γ] (n acc : ℕ) :
    Option (α × (σ × List γ)) :=
  (decode (α := α) n).bind fun a => ((decode (α := Option (σ × List γ)) acc).bind id).map fun x => (a, x)

lemma computable_decS : Computable₂ (decS α σ γ) := by
  refine Computable.option_bind (Computable.decode.comp Computable.fst) ?_
  refine Computable.option_map (Computable.option_bind (Computable.decode.comp
    (Computable.snd.comp Computable.fst)) Computable.snd.to₂) ?_
  exact (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd).to₂

lemma decS_encode {n : ℕ} {a : α} (hd : decode (α := α) n = some a) (x : σ × List γ) :
    decS α σ γ n (encode (some x)) = some (a, x) := by
  simp [decS, hd]

/-- Initial accumulator. -/
def a0S (i0 : α → σ) (ls : α → List γ) (n : ℕ) : ℕ :=
  encode ((decode (α := α) n).map fun a => ((i0 a, ls a) : σ × List γ))

/-- The accumulator step. -/
def sS (α σ γ : Type*) [Primcodable α] [Primcodable σ] [Primcodable γ] (st : α → σ → γ → Bool → σ)
    (n acc g : ℕ) : ℕ :=
  encode ((decS α σ γ n acc).map fun ax => tu st ax.1 ax.2 (decide (g = 1)))

/-- The query. -/
def QS (α σ γ : Type*) [Primcodable α] [Primcodable σ] [Primcodable γ] (qf : α → σ → γ → β) (n acc : ℕ) : ℕ :=
  (((decS α σ γ n acc).bind fun ax => tq qf ax.1 ax.2).map encode).getD 0

/-- The number of steps. -/
def KS (ls : α → List γ) (n : ℕ) : ℕ := ((decode (α := α) n).map fun a => (ls a).length).getD 0

/-- The final stage. -/
def finS (α σ γ : Type*) [Primcodable α] [Primcodable σ] [Primcodable γ] (g : α → σ →. Bool) (t : ℕ × ℕ) :
    Part ℕ :=
  Option.casesOn (decS α σ γ t.1 t.2) (Part.some 0) fun ax => (g ax.1 ax.2.1).map fun b => cond b 1 0

/-- **Adaptive oracle protocols.** -/
theorem turing_of_fold {p : α → Prop} {r : β → Prop} (O : β → Bool) (hO : ∀ q, O q = true ↔ r q)
    (ls : α → List γ) (i0 : α → σ) (qf : α → σ → γ → β) (st : α → σ → γ → Bool → σ) (g : α → σ →. Bool)
    (hls : Computable ls) (hi0 : Computable i0) (hqf : Computable fun t : α × σ × γ => qf t.1 t.2.1 t.2.2)
    (hst : Computable fun t : α × σ × γ × Bool => st t.1 t.2.1 t.2.2.1 t.2.2.2) (hg : Partrec₂ g)
    (H : ∀ a, ∃ b ∈ g a (ofold O qf st a (i0 a) (ls a)), (b = true ↔ p a)) :
    TuringReducible (CEFam.chiP p) (CEFam.chiP r) := by
  classical
  have htq : Computable fun t : α × (σ × List γ) => tq qf t.1 t.2 :=
    Computable.option_map ((Primrec.list_head?.to_comp).comp (Computable.snd.comp Computable.snd))
      (hqf.comp (Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.fst.comp (Computable.snd.comp Computable.fst)) Computable.snd))).to₂
  have htu : Computable fun t : (α × (σ × List γ)) × Bool => tu st t.1.1 t.1.2 t.2 := by
    refine Computable.pair (Computable.option_getD (Computable.option_map
      ((Primrec.list_head?.to_comp).comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
      (hst.comp (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
        (Computable.pair (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
          (Computable.pair Computable.snd (Computable.snd.comp Computable.fst))))).to₂)
      (Computable.fst.comp (Computable.snd.comp Computable.fst)))
      ((Primrec.list_tail.to_comp).comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
  have hdec := computable_decS (α := α) (σ := σ) (γ := γ)
  have ha0 : Computable (a0S i0 ls) :=
    Computable.encode.comp (Computable.option_map Computable.decode
      (Computable.pair (hi0.comp Computable.snd) (hls.comp Computable.snd)).to₂)
  have hbit : Computable fun t : (ℕ × ℕ × ℕ) × (α × (σ × List γ)) => decide (t.1.2.2 = 1) :=
    (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)).decide.to_comp
  have hs : Computable fun t : ℕ × ℕ × ℕ => sS α σ γ st t.1 t.2.1 t.2.2 :=
    Computable.encode.comp (Computable.option_map
      (hdec.comp Computable.fst (Computable.fst.comp Computable.snd))
      (htu.comp (Computable.pair Computable.snd hbit)).to₂)
  have hQ : Computable₂ (QS α σ γ qf) :=
    Computable.option_getD (Computable.option_map (Computable.option_bind hdec (htq.comp Computable.snd).to₂)
      (Computable.encode.comp Computable.snd).to₂) (Computable.const 0)
  have hK : Computable (KS ls) :=
    Computable.option_getD (Computable.option_map Computable.decode
      ((Primrec.list_length.to_comp).comp (hls.comp Computable.snd)).to₂) (Computable.const 0)
  have hacc := recIn_oacc2 (G := CEFam.chi r) ha0 hs hQ hK
  have hfin : Partrec (finS α σ γ g) := by
    refine Partrec.optionCasesOn_right (hdec.comp Computable.fst Computable.snd) (Computable.const 0) ?_
    refine Partrec.map (hg.comp (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))) ?_
    exact (Computable.cond Computable.snd (Computable.const 1) (Computable.const 0)).to₂
  have hfin' : Nat.RecursiveIn {fun n => Part.some (CEFam.chi r n)}
      fun m => finS α σ γ g (m.unpair.1, m.unpair.2) :=
    Nat.Partrec.recursiveIn (Partrec.nat_iff.1 (hfin.comp (Computable.pair
      (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair))))
  have hall := Nat.RecursiveIn.comp hfin' (Nat.RecursiveIn.pair (comp_recIn Computable.id) hacc)
  rw [TuringReducible, RecursiveIn.iff_nat]
  refine hall.of_eq fun n => ?_
  simp [Seq.seq, CEFam.chiP]
  show finS α σ γ g (n, oacc2 (a0S i0 ls) (sS α σ γ st) (QS α σ γ qf) (CEFam.chi r) n (KS ls n)) =
    Part.some (CEFam.chi p n)
  rcases hd : decode (α := α) n with _ | a
  · have : decS α σ γ n (oacc2 (a0S i0 ls) (sS α σ γ st) (QS α σ γ qf) (CEFam.chi r) n (KS ls n)) = none := by
      simp [decS, hd]
    simp only [finS, this]
    simp [CEFam.chi, hd]
  · have hstep : ∀ y, oacc2 (a0S i0 ls) (sS α σ γ st) (QS α σ γ qf) (CEFam.chi r) n y =
        encode (some ((fun x => tu st a x ((tq qf a x).elim false O))^[y] (i0 a, ls a))) := by
      intro y
      induction y with
      | zero => simp [oacc2, a0S, hd]
      | succ y ih =>
        rw [oacc2, ih, Function.iterate_succ_apply']
        set x := (fun x => tu st a x ((tq qf a x).elim false O))^[y] (i0 a, ls a)
        simp only [sS, QS, decS_encode hd, Option.map_some, Option.bind_some]
        rcases htx : tq qf a x with _ | q
        · have hx : x.2 = [] := by simpa [tq] using htx
          simp [tu, hx]
        · congr 3
          simp only [Option.map_some, Option.getD_some, Option.elim_some, CEFam.chi_encode]
          by_cases hr : r q
          · simp [hr, (hO q).2 hr]
          · have : O q = false := by
              rcases e : O q with _ | _
              · rfl
              · exact absurd ((hO q).1 e) hr
            simp [hr, this]
    have hK' : KS ls n = (ls a).length := by simp [KS, hd]
    rw [hK', hstep, iterate_tu]
    simp only [finS, decS_encode hd]
    obtain ⟨b, hb, hbp⟩ := H a
    rw [Part.eq_some_iff.2 hb, Part.map_some]
    have hchi : CEFam.chi p n = if p a then 1 else 0 := by simp [CEFam.chi, hd]
    rw [hchi]
    cases b
    · have hp : ¬ p a := fun h => absurd (hbp.2 h) (by simp)
      simp [hp]
    · simp [hbp.1 rfl]

end Typed

end IceComp
