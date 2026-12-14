import QuiverMutation.BooneDeg.PrimBase

/-!
# BOONEDEG, part A12: primitive recursiveness of the tower algorithms

For a fixed coordinate rule list `cr`: `memA`, `pinchB`, `pushB`, `pushL`, `stepT`, `reduceT`, `markPass`
(rewritten as a left fold, `markPass_foldl`), `labelsOf`, `blockMem` (oracle as a parameter), `towerTriv`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach FreeGroup Tang

variable {d : ℕ} (cr : List (CRule d))

theorem primrec_memA : Primrec fun p : (ℕ × Bool) × BElt d => decide (memA cr p.1.1 p.1.2 p.2) := by
  refine (Primrec.and.comp
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.const cr.length)).decide
    (primrec_crlB cr (G := fun c b x => decide (memB (remb c b) x)) fun c b => primrec_memB _)).of_eq
      fun p => ?_
  rw [Bool.eq_iff_iff]
  simp [memA, embA_eq]

theorem primrec_pinchB : Primrec fun p : (ℕ × Bool) × BElt d => pinchB cr p.1.1 p.1.2 p.2 :=
  (primrec_crlB cr (G := fun c b x => phiB (remb c b) (remb c (!b)) x) fun c b => primrec_phiB _ _).of_eq
    fun _ => rfl

theorem primrec_pushB : Primrec₂ (pushB : Stk d → BElt d → Stk d) := by
  refine (Primrec.list_casesOn (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (primrec_mulB.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const []))
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (primrec_mulB.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
              (Primrec.snd.comp Primrec.fst))))
        (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun p => ?_
  rcases p with ⟨⟨h, _ | ⟨⟨i, b, g⟩, rest⟩⟩, x⟩ <;> rfl

section PushL

local notation "QT" => (Stk d × (ℕ × Bool)) × ((ℕ × Bool × BElt d) × List (ℕ × Bool × BElt d))

theorem primrec_pushL : Primrec fun p : Stk d × (ℕ × Bool) => pushL cr p.1 p.2.1 p.2.2 := by
  have he : Primrec fun q : QT => q.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun q : QT => q.2.1.1 := Primrec.fst.comp he
  have hc : Primrec fun q : QT => q.2.1.2.1 := Primrec.fst.comp (Primrec.snd.comp he)
  have hg : Primrec fun q : QT => q.2.1.2.2 := Primrec.snd.comp (Primrec.snd.comp he)
  have hi : Primrec fun q : QT => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec fun q : QT => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hh : Primrec fun q : QT => q.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec fun q : QT => q.2.2 := Primrec.snd.comp Primrec.snd
  have hjcg : Primrec fun q : QT => ((q.2.1.1, q.2.1.2.1), q.2.1.2.2) :=
    Primrec.pair (Primrec.pair hj hc) hg
  have hcond : PrimrecPred fun q : QT =>
      q.2.1.1 = q.1.2.1 ∧ q.1.2.2 = !q.2.1.2.1 ∧ memA cr q.2.1.1 q.2.1.2.1 q.2.1.2.2 :=
    (Primrec.eq.comp hj hi).and ((Primrec.eq.comp hb (Primrec.not.comp hc)).and
      (Primrec.primrecPred ((primrec_memA cr).comp hjcg)))
  refine (Primrec.list_casesOn (Primrec.snd.comp Primrec.fst)
    (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
        (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const oneB))) (Primrec.const [])))
    (Primrec.ite hcond (primrec_pushB.comp (Primrec.pair hh hr) ((primrec_pinchB cr).comp hjcg))
      (Primrec.pair hh (Primrec.list_cons.comp (Primrec.pair hi (Primrec.pair hb (Primrec.const oneB)))
        (Primrec.list_cons.comp he hr)))).to₂).of_eq fun p => ?_
  rcases p with ⟨⟨h, _ | ⟨⟨j, c, g⟩, rest⟩⟩, i, b⟩ <;> rfl

end PushL

theorem primrec_stepT : Primrec₂ (stepT cr) :=
  (Primrec.sumCasesOn Primrec.snd (primrec_pushB.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    ((primrec_pushL cr).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).of_eq
      fun p => by rcases p with ⟨μ, x | ib⟩ <;> rfl

theorem primrec_reduceT : Primrec (reduceT cr) :=
  (Primrec.list_foldl Primrec.id (Primrec.const ((oneB, []) : Stk d))
    ((primrec_stepT cr).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun _ => rfl

/-! ### `markPass` as a left fold -/

/-- The per-letter data of `markPass` (rule `c`, letter sign `b`, current head `x`): the pushed witness,
the lattice test, and the emitted labels. -/
def mpR (c : CRule d) (b : Bool) (x : BElt d) : BElt d × Bool × List (Vec d) :=
  (phiB (remb c (!b)) (remb c (!!b)) (sufOf (remb c (!b)) (reduce x.1), x.2),
    decide ((remb c (!b)).lin ((remb c (!b)).preL x.2) = x.2),
    (preOf (remb c (!b)) (reduce x.1)).map Prod.fst)

theorem primrec_mpR (c : CRule d) (b : Bool) : Primrec (mpR c b) :=
  Primrec.pair ((primrec_phiB _ _).comp
      (Primrec.pair ((primrec_sufOf _).comp (primrec_reduce.comp Primrec.fst)) Primrec.snd))
    (Primrec.pair ((primrec_linTest _).comp Primrec.snd)
      (Primrec.list_map ((primrec_preOf _).comp (primrec_reduce.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd).to₂))

/-- One step of the fold. -/
def mpStep (st : BElt d × Bool × List (Vec d)) (e : ℕ × Bool × BElt d) : BElt d × Bool × List (Vec d) :=
  (mulB (mpR (crl cr e.1) e.2.1 st.1).1 e.2.2, st.2.1 && (mpR (crl cr e.1) e.2.1 st.1).2.1,
    st.2.2 ++ (mpR (crl cr e.1) e.2.1 st.1).2.2)

/-- The final step. -/
def mpFin (st : BElt d × Bool × List (Vec d)) : Bool × List (Vec d) :=
  (st.2.1 && decide (st.1.2 = 0), st.2.2 ++ (reduce st.1.1).map Prod.fst)

theorem markPass_foldl : ∀ (F : List (ℕ × Bool × BElt d)) (x : BElt d) (c : Bool) (ls : List (Vec d)),
    mpFin (F.foldl (mpStep cr) (x, c, ls)) = (c && (markPass cr x F).1, ls ++ (markPass cr x F).2)
  | [], x, c, ls => rfl
  | (i, b, g) :: rest, x, c, ls => by
    rw [List.foldl_cons, markPass_foldl rest]
    simp only [mpStep, markPass, Bool.and_assoc, List.append_assoc]
    rfl

theorem markPass_eq_fold (x : BElt d) (F : List (ℕ × Bool × BElt d)) :
    markPass cr x F = mpFin (F.foldl (mpStep cr) (x, true, [])) := by
  rw [markPass_foldl]
  simp

theorem primrec_mpStep : Primrec₂ (mpStep cr) := by
  have hR : Primrec fun p : (BElt d × Bool × List (Vec d)) × (ℕ × Bool × BElt d) =>
      mpR (crl cr p.2.1) p.2.2.1 p.1.1 :=
    (primrec_crlB cr (G := mpR) primrec_mpR).comp (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.fst))
  exact Primrec.pair (primrec_mulB.comp (Primrec.fst.comp hR) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.pair (Primrec.and.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp hR)))
      (Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp (Primrec.snd.comp hR))))

theorem primrec_mpFin : Primrec (mpFin : BElt d × Bool × List (Vec d) → Bool × List (Vec d)) :=
  Primrec.pair (Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)).decide)
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.list_map (primrec_reduce.comp (Primrec.fst.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd).to₂))

theorem primrec_markPass : Primrec₂ (markPass cr) :=
  (primrec_mpFin.comp (Primrec.list_foldl Primrec.snd
    (Primrec.pair Primrec.fst (Primrec.const (true, ([] : List (Vec d)))))
    ((primrec_mpStep cr).comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).of_eq
      fun p => (markPass_eq_fold cr p.1 p.2).symm

theorem primrec_markRed : Primrec fun syls : List (TSyl d) =>
    markPass cr (reduceT cr syls).1 (reduceT cr syls).2.reverse :=
  (primrec_markPass cr).comp (Primrec.fst.comp (primrec_reduceT cr))
    (Primrec.list_reverse.comp (Primrec.snd.comp (primrec_reduceT cr)))

theorem primrec_labelsOf : Primrec (labelsOf cr) :=
  Primrec.snd.comp (primrec_markRed cr)

variable {α : Type*} [Primcodable α]

theorem primrec_blockMem {O : α → Vec d → Bool} (hO : Primrec₂ O) {s : α → List (TSyl d)} (hs : Primrec s) :
    Primrec fun a => blockMem cr (O a) (s a) :=
  Primrec.and.comp (Primrec.fst.comp ((primrec_markRed cr).comp hs))
    (primrec_list_all (Primrec.snd.comp ((primrec_markRed cr).comp hs)) hO)

theorem primrec_towerTriv : Primrec (towerTriv cr) := by
  have hR := primrec_reduceT cr
  refine (((Primrec.eq.comp (Primrec.snd.comp hR) (Primrec.const [])).and
    ((Primrec.eq.comp (primrec_reduce.comp (Primrec.fst.comp (Primrec.fst.comp hR))) (Primrec.const [])).and
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp hR)) (Primrec.const 0)))).decide).of_eq
        fun syls => ?_
  rw [Bool.eq_iff_iff]
  simp [towerTriv, isOneB]

end BooneDeg
