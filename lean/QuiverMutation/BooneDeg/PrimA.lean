import QuiverMutation.BooneDeg.PrimTower

/-!
# BOONEDEG, part A13: the query list and the truth table are primitive recursive

For every coordinate rule list `cr`: `Primrec (qsW cr)` (`primrec_qsW`) and `Primrec₂ (HW cr)` (`primrec_HW`),
via parsing (`parseL` has a finite domain), `splitK` as a right fold, blocks, the `k`-stack pass `kRunAux` as
a left fold over `(index, stack)`. Hence **`wp_le_comp`**: the word problem of the presentation
`rels (cr.map CRule.toRule) goal` is Turing reducible to the goal component, unconditionally.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach FreeGroup Tang

variable {d : ℕ} (cr : List (CRule d))

local notation "nC" => List.length (List.map CRule.toRule cr)

/-! ### Parsing and splitting -/

theorem primrec_parseL : Primrec (parseL cr) := Primrec.dom_finite _

theorem primrec_parseW : Primrec fun w : Word (Gens d nC) => w.map (parseL cr) :=
  Primrec.list_map Primrec.id ((primrec_parseL cr).comp Primrec.snd).to₂

/-- One step of `splitK` as a right fold. -/
def skStep (s : KSyl d) (acc : List (TSyl d) × List (Bool × List (TSyl d))) :
    List (TSyl d) × List (Bool × List (TSyl d)) :=
  Sum.casesOn s (fun t => (t :: acc.1, acc.2)) fun ε => ([], (ε, acc.1) :: acc.2)

theorem splitK_eq_foldr (L : List (KSyl d)) : splitK L = L.foldr skStep ([], []) := by
  induction L with
  | nil => rfl
  | cons s rest ih => rw [List.foldr_cons, ← ih]; rcases s with t | ε <;> rfl

theorem primrec_skStep : Primrec₂ (skStep : KSyl d → _ → _) :=
  Primrec.sumCasesOn Primrec.fst
    (Primrec.pair (Primrec.list_cons.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).to₂
    (Primrec.pair (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.pair Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))).to₂

theorem primrec_splitK : Primrec (splitK : List (KSyl d) → _) :=
  (Primrec.list_foldr Primrec.id (Primrec.const (([], []) : List (TSyl d) × List (Bool × List (TSyl d))))
    (primrec_skStep.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun L => (splitK_eq_foldr L).symm

theorem primrec_segsOf : Primrec (segsOf : List (KSyl d) → _) :=
  Primrec.list_cons.comp (Primrec.fst.comp primrec_splitK)
    (Primrec.list_map (Primrec.snd.comp primrec_splitK) (Primrec.snd.comp Primrec.snd).to₂)

theorem primrec_signsOf : Primrec (signsOf : List (KSyl d) → _) :=
  Primrec.list_map (Primrec.snd.comp primrec_splitK) (Primrec.fst.comp Primrec.snd).to₂

theorem primrec_segAt : Primrec₂ (segAt : List (KSyl d) → ℕ → _) :=
  (Primrec.list_getD []).comp (primrec_segsOf.comp Primrec.fst) Primrec.snd

theorem primrec_blockSyl : Primrec fun p : List (KSyl d) × ℕ × ℕ => blockSyl p.1 p.2.1 p.2.2 := by
  have ha : Primrec fun p : List (KSyl d) × ℕ × ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hb : Primrec fun p : List (KSyl d) × ℕ × ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  refine (Primrec.list_flatten.comp (Primrec.list_map
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp (Primrec.succ.comp hb) ha))
      (Primrec.nat_add.comp (ha.comp Primrec.fst) Primrec.snd).to₂)
    (primrec_segAt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).of_eq fun p => ?_
  simp only [blockSyl, List.range'_eq_map_range, List.map_map]

/-! ### The query list -/

theorem primrec_qsW : Primrec (qsW cr) := by
  have hL := primrec_parseW cr
  have hm : Primrec fun w : Word (Gens d nC) => (signsOf (w.map (parseL cr))).length + 1 :=
    Primrec.succ.comp (Primrec.list_length.comp (primrec_signsOf.comp hL))
  exact Primrec.list_flatMap (Primrec.list_range.comp hm)
    (Primrec.list_flatMap (Primrec.list_range.comp (hm.comp Primrec.fst))
      ((primrec_labelsOf cr).comp (primrec_blockSyl.comp (Primrec.pair (hL.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))).to₂).to₂

theorem primrec_lookupO :
    Primrec fun p : (List (Vec d) × List Bool) × Vec d => lookupO p.1.1 p.1.2 p.2 :=
  (Primrec.list_getD false).comp (Primrec.snd.comp Primrec.fst)
    (Primrec.list_idxOf.comp Primrec.snd (Primrec.fst.comp Primrec.fst))

/-! ### The `k`-stack pass -/

section KStep

variable {α : Type*} [Primcodable α]

local notation "KX" => α × (KStk × ℕ × Bool)
local notation "KE" => Bool × (ℕ × ℕ)

theorem primrec_kStep {memF : α → ℕ → ℕ → Bool}
    (hm : Primrec fun p : α × (ℕ × ℕ) => memF p.1 p.2.1 p.2.2) :
    Primrec fun p : KX => kStep (memF p.1) p.2.1 p.2.2.1 p.2.2.2 := by
  -- outer case split on the stack entries; `q = (p, (top, rest))`
  have hp : Primrec fun q : KX × (KE × List KE) => q.1 := Primrec.fst
  have hμ1 : Primrec fun q : KX × (KE × List KE) => q.1.2.1.1 := Primrec.fst.comp (Primrec.fst.comp
    (Primrec.snd.comp hp))
  have hi : Primrec fun q : KX × (KE × List KE) => q.1.2.2.1 := Primrec.fst.comp (Primrec.snd.comp
    (Primrec.snd.comp hp))
  have hε : Primrec fun q : KX × (KE × List KE) => q.1.2.2.2 := Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp hp))
  have he : Primrec fun q : KX × (KE × List KE) => q.2.1 := Primrec.fst.comp Primrec.snd
  have hr : Primrec fun q : KX × (KE × List KE) => q.2.2 := Primrec.snd.comp Primrec.snd
  have hcond : PrimrecPred fun q : KX × (KE × List KE) =>
      q.1.2.2.2 = !q.2.1.1 ∧ memF q.1.1 q.2.1.2.1 q.2.1.2.2 = true :=
    (Primrec.eq.comp hε (Primrec.not.comp (Primrec.fst.comp he))).and
      (Primrec.eq.comp (hm.comp (Primrec.pair (Primrec.fst.comp hp) (Primrec.snd.comp he)))
        (Primrec.const true))
  -- inner case split on the rest; `s = (q, (next, r))`
  have hin : Primrec fun q : KX × (KE × List KE) =>
      (List.casesOn q.2.2 ((q.1.2.1.1.1, q.1.2.2.1), [])
        fun (e2 : KE) (r : List KE) => (q.1.2.1.1, (e2.1, (e2.2.1, q.1.2.2.1)) :: r) : KStk) :=
    Primrec.list_casesOn hr (Primrec.pair (Primrec.pair (Primrec.fst.comp hμ1) hi) (Primrec.const []))
      (Primrec.pair (hμ1.comp Primrec.fst)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
            (hi.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd))).to₂
  refine (Primrec.list_casesOn (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const [])))
    (Primrec.ite hcond hin
      (Primrec.pair hμ1 (Primrec.list_cons.comp (Primrec.pair hε (Primrec.pair hi hi))
        (Primrec.list_cons.comp he hr)))).to₂).of_eq fun p => ?_
  rcases p with ⟨a, ⟨μ1, _ | ⟨⟨ε', a', b'⟩, _ | ⟨⟨ε'', a'', b''⟩, r⟩⟩⟩, i, ε⟩ <;> rfl

theorem kRunAux_eq_foldl (memF : ℕ → ℕ → Bool) : ∀ (εs : List Bool) (i : ℕ) (μ : KStk),
    kRunAux memF i εs μ = (εs.foldl (fun s ε => (s.1 + 1, kStep memF s.2 s.1 ε)) (i, μ)).2
  | [], _, _ => rfl
  | ε :: rest, i, μ => kRunAux_eq_foldl memF rest (i + 1) _

theorem primrec_kRun {memF : α → ℕ → ℕ → Bool}
    (hm : Primrec fun p : α × (ℕ × ℕ) => memF p.1 p.2.1 p.2.2) {εs : α → List Bool} (hε : Primrec εs) :
    Primrec fun a => kRun (memF a) (εs a) := by
  have hstep : Primrec₂ fun (a : α) (sε : (ℕ × KStk) × Bool) =>
      ((sε.1.1 + 1, kStep (memF a) sε.1.2 sε.1.1 sε.2) : ℕ × KStk) :=
    Primrec.pair (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      ((primrec_kStep hm).comp (Primrec.pair Primrec.fst (Primrec.pair
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)))))
  exact (Primrec.snd.comp (Primrec.list_foldl hε (Primrec.const ((1, ((0, 0), [])) : ℕ × KStk))
    hstep)).of_eq fun a => (kRunAux_eq_foldl (memF a) (εs a) 1 _).symm

end KStep

/-! ### The truth table -/

theorem primrec_HW : Primrec₂ (HW cr) := by
  have hL : Primrec fun c : Word (Gens d nC) × List Bool => c.1.map (parseL cr) :=
    (primrec_parseW cr).comp Primrec.fst
  have hO : Primrec₂ fun (c : Word (Gens d nC) × List Bool) (p : Vec d) => lookupO (qsW cr c.1) c.2 p :=
    primrec_lookupO.comp (Primrec.pair (Primrec.pair ((primrec_qsW cr).comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hm : Primrec fun p : (Word (Gens d nC) × List Bool) × (ℕ × ℕ) =>
      blockMem cr (lookupO (qsW cr p.1.1) p.1.2) (blockSyl (p.1.1.map (parseL cr)) p.2.1 p.2.2) :=
    primrec_blockMem cr (hO.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (primrec_blockSyl.comp (Primrec.pair (hL.comp Primrec.fst) Primrec.snd))
  exact (Primrec.and.comp
    (Primrec.eq.comp (Primrec.snd.comp (primrec_kRun hm (primrec_signsOf.comp hL))) (Primrec.const [])).decide
    ((primrec_towerTriv cr).comp (Primrec.list_flatten.comp (primrec_segsOf.comp hL)))).of_eq fun _ => rfl

/-- **The word problem of a coordinate-rule presentation is Turing reducible to the goal component**
(BLUEPRINT §2 (A); in fact a truth-table reduction). -/
theorem wp_le_comp (goal : Vec d) :
    TuringReducible (CEFam.chiP (IsTrivial (rels (cr.map CRule.toRule) goal)))
      (CEFam.chiP (compS (cr.map CRule.toRule) goal)) :=
  wp_le_comp_of_primrec cr goal (primrec_qsW cr) (primrec_HW cr)

end BooneDeg
