import QuiverMutation.BooneDeg.MarkedAlg
import QuiverMutation.BooneDeg.KStack

/-!
# BOONEDEG, part A9: the word problem of the `AffineReach` presentation, relative to the goal component

For a list `cr` of coordinate rules and a goal: a word is parsed letter by letter into tower syllables and
goal letters `k^{±1}` (`parseL`, `letter_val`), split at the `k`-letters into segments (`splitK`), and decided
by the `k`-stack (`kRun`) whose block-membership answers come from `markPass` on the reduced block plus an
oracle `O` for the goal component (`blockMem`), and by the tower test `towerTriv` on the whole word.

**`wp_iff_decideK`**: `IsTrivial (rels (cr.map toRule) goal) w ↔ decideK cr O w = true` for
`O p = decide (Connected … p goal)`. Every oracle call is on a label of `markPass` for some block `a..b`.
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach HNNExtension

variable {d : ℕ} (cr : List (CRule d)) (goal : Vec d)

local notation "rsC" => cr.map CRule.toRule
local notation "nC" => List.length (List.map CRule.toRule cr)

/-- Syllables of a model word: tower syllables and `k`-signs. -/
abbrev KSyl (d : ℕ) := TSyl d ⊕ Bool

/-- Parse a generator letter. -/
def parseL (p : Fin (Gens d nC) × Bool) : KSyl d :=
  if h : p.1.val < d then .inl (.inl ([], if p.2 then basis ⟨p.1.val, h⟩ else -basis ⟨p.1.val, h⟩))
  else if p.1.val = d then .inl (.inl ([((0 : Vec d), p.2)], 0))
  else if p.1.val < d + nC + 1 then .inl (.inr (p.1.val - d - 1, p.2))
  else .inr p.2

/-- The model value of a syllable. -/
noncomputable def valK : KSyl d → Model rsC goal
  | .inl s => HNNExtension.of (valSyl cr s)
  | .inr ε => kt (marked rsC goal) ε

theorem ev_nil' (v : Vec d) : BElt.ev (([] : List (Vec d × Bool)), v) = AffineReach.trans v := rfl

theorem ev_label (b : Bool) :
    BElt.ev ([((0 : Vec d), b)], (0 : Vec d)) = cond b (label 0) (label 0)⁻¹ := by
  cases b <;> rfl

theorem letter_val (p : Fin (Gens d nC) × Bool) :
    cond p.2 (modelGens rsC goal p.1) (modelGens rsC goal p.1)⁻¹ = valK cr goal (parseL cr p) := by
  obtain ⟨q, b⟩ := p
  rcases gens_cases rsC q with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ | rfl
  · have hj : (gTrans (n := nC) j).val < d := by simp [gTrans]
    simp only [parseL, dif_pos hj, valK, valSyl, modelGens, genAssign_trans, modelBase,
      MonoidHom.comp_apply]
    have hjj : (⟨(gTrans (n := nC) j).val, hj⟩ : Fin d) = j := Fin.ext (by simp [gTrans])
    rw [hjj]
    cases b
    · simp only [cond_false, Bool.false_eq_true, if_false, ev_nil', ← _root_.map_inv]
      congr 2
    · rfl
  · have h1 : ¬ (gLabel d nC).val < d := by simp [gLabel]
    have h2 : (gLabel d nC).val = d := by simp [gLabel]
    simp only [parseL, dif_neg h1, if_pos h2, valK, valSyl, modelGens, genAssign_label, modelBase,
      MonoidHom.comp_apply, ev_label]
    cases b <;> simp
  · have h1 : ¬ (gRule (n := nC) d j).val < d := by simp [gRule]
    have h2 : (gRule (n := nC) d j).val ≠ d := by simp [gRule]
    have hv : (gRule (n := nC) d j).val = d + (j.val + 1) := by simp [gRule]
    have h3 : (gRule (n := nC) d j).val < d + nC + 1 := by rw [hv]; have := j.isLt; omega
    have h4 : (gRule (n := nC) d j).val - d - 1 = j := by simp [gRule]
    simp only [parseL, dif_neg h1, if_neg h2, if_pos h3, h4, valK, valSyl, modelGens, genAssign_rule, sgn]
    cases b <;> simp
  · have h1 : ¬ (gGoal d nC).val < d := by simp [gGoal]
    have h2 : (gGoal d nC).val ≠ d := by simp [gGoal]
    have h3 : ¬ (gGoal d nC).val < d + nC + 1 := by simp [gGoal]
    simp only [parseL, dif_neg h1, if_neg h2, if_neg h3, valK, modelGens, genAssign_goal, kt]
    cases b <;> simp

theorem evalW_eq (w : Word (Gens d nC)) :
    evalW (modelGens rsC goal) w = ((w.map (parseL cr)).map (valK cr goal)).prod := by
  rw [evalW, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  exact letter_val cr goal p

/-! ### Splitting at the `k`-letters -/

/-- Split into the first segment and the `(sign, segment)` pairs. -/
def splitK : List (KSyl d) → List (TSyl d) × List (Bool × List (TSyl d))
  | [] => ([], [])
  | .inl s :: rest => (s :: (splitK rest).1, (splitK rest).2)
  | .inr ε :: rest => ([], (ε, (splitK rest).1) :: (splitK rest).2)

/-- The tower value of a segment. -/
noncomputable def segVal (L : List (TSyl d)) : (TW cr).P := (L.map (valSyl cr)).prod

theorem prod_valK_split (L : List (KSyl d)) :
    (L.map (valK cr goal)).prod = HNNExtension.of (segVal cr (splitK L).1) *
      ((splitK L).2.map fun e => kt (marked rsC goal) e.1 * HNNExtension.of (segVal cr e.2)).prod := by
  induction L with
  | nil => simp [splitK, segVal]
  | cons s rest ih =>
    rcases s with s | ε
    · simp only [splitK, List.map_cons, List.prod_cons, ih, valK, segVal, _root_.map_mul, mul_assoc]
    · simp only [splitK, List.map_cons, List.prod_cons, ih, valK, segVal, List.map_nil, List.prod_nil,
        _root_.map_one, one_mul, mul_assoc]

/-- The segments. -/
def segsOf (L : List (KSyl d)) : List (List (TSyl d)) := (splitK L).1 :: (splitK L).2.map Prod.snd

/-- The signs. -/
def signsOf (L : List (KSyl d)) : List Bool := (splitK L).2.map Prod.fst

/-- Segment `j`. -/
def segAt (L : List (KSyl d)) (j : ℕ) : List (TSyl d) := (segsOf L).getD j []

/-- The syllables of the block `a..b`. -/
def blockSyl (L : List (KSyl d)) (a b : ℕ) : List (TSyl d) :=
  ((List.range' a (b + 1 - a)).map (segAt L)).flatten

theorem segVal_flatten (Ls : List (List (TSyl d))) : segVal cr Ls.flatten = (Ls.map (segVal cr)).prod := by
  simp [segVal, List.map_flatten, List.prod_flatten, List.map_map, Function.comp_def]
  rfl

theorem segVal_blockSyl (L : List (KSyl d)) (a b : ℕ) :
    segVal cr (blockSyl L a b) = blockP (fun j => segVal cr (segAt L j)) a b := by
  rw [blockSyl, segVal_flatten, blockP, List.map_map]; rfl

theorem valFrom_eq (M : Subgroup (TW cr).P) (hh : ℕ → (TW cr).P) :
    ∀ (es : List (Bool × List (TSyl d))) (i : ℕ), (∀ k (hk : k < es.length), hh (i + k) = segVal cr es[k].2) →
      valFrom M hh i (es.map Prod.fst) = (es.map fun e => kt M e.1 * HNNExtension.of (segVal cr e.2)).prod
  | [], _, _ => rfl
  | e :: es, i, H => by
    have H' : ∀ k (hk : k < es.length), hh (i + 1 + k) = segVal cr es[k].2 := fun k hk => by
      rw [show i + 1 + k = i + (k + 1) by omega]
      simpa using H (k + 1) (by simp; omega)
    have H0 : hh i = segVal cr e.2 := by simpa using H 0 (by simp)
    simp only [List.map_cons, valFrom, List.prod_cons]
    rw [valFrom_eq M hh es (i + 1) H', H0, mul_assoc]

/-! ### Membership of blocks -/

/-- Membership of the value of a tower word in the marked subgroup, with oracle `O` for the goal
component. -/
def blockMem (O : Vec d → Bool) (syls : List (TSyl d)) : Bool :=
  (markPass cr (reduceT cr syls).1 (reduceT cr syls).2.reverse).1 &&
    (markPass cr (reduceT cr syls).1 (reduceT cr syls).2.reverse).2.all O

theorem blockMem_iff (syls : List (TSyl d)) (hv : ValidT cr syls) :
    blockMem cr (fun p => @decide (p ∈ compS rsC goal) (Classical.dec _)) syls = true ↔
      segVal cr syls ∈ marked rsC goal := by
  have hval := valS_reduceT cr syls hv
  have hred := RedS_redT cr (RedS_reduceT cr syls hv)
  rw [segVal, ← hval, valS, markPass_iff cr goal _ _ hred, blockMem, Bool.and_eq_true, List.all_eq_true]
  simp

instance : DecidablePred (isOneB (d := d)) := fun x => by unfold isOneB; infer_instance

/-- The tower test. -/
def towerTriv (syls : List (TSyl d)) : Bool :=
  decide ((reduceT cr syls).2 = [] ∧ isOneB (reduceT cr syls).1)

/-- **The decision procedure** (oracle `O` for the goal component). -/
def decideK (O : Vec d → Bool) (w : Word (Gens d nC)) : Bool :=
  decide ((kRun (fun a b => blockMem cr O (blockSyl (w.map (parseL cr)) a b))
      (signsOf (w.map (parseL cr)))).2 = []) &&
    towerTriv cr ((segsOf (w.map (parseL cr))).flatten)

/-! ### Validity of letters -/

/-- All rule letters of a list of model syllables are in range. -/
def ValidK (L : List (KSyl d)) : Prop := ∀ ib : ℕ × Bool, Sum.inl (Sum.inr ib) ∈ L → ib.1 < cr.length

theorem validK_parse (w : Word (Gens d nC)) : ValidK cr (w.map (parseL cr)) := by
  intro ib hib
  obtain ⟨p, -, hp⟩ := List.mem_map.1 hib
  unfold parseL at hp
  split_ifs at hp with h1 h2 h3 <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hp
  subst hp
  have hn : (List.map CRule.toRule cr).length = cr.length := List.length_map _
  show p.1.val - d - 1 < cr.length
  omega

theorem validT_segs (L : List (KSyl d)) (hL : ValidK cr L) : ∀ seg ∈ segsOf L, ValidT cr seg := by
  induction L with
  | nil => intro seg hseg; simp [segsOf, splitK] at hseg; subst hseg; intro ib hib; cases hib
  | cons s rest ih =>
    have ih' := ih (fun ib hib => hL ib (List.mem_cons_of_mem _ hib))
    intro seg hseg
    rcases s with s | ε
    · simp only [segsOf, splitK, List.mem_cons, List.mem_map] at hseg ih'
      rcases hseg with rfl | hseg
      · intro ib hib
        rcases List.mem_cons.1 hib with rfl | hib
        · exact hL ib List.mem_cons_self
        · exact ih' _ (Or.inl rfl) ib hib
      · exact ih' seg (Or.inr hseg)
    · simp only [segsOf, splitK, List.mem_cons, List.mem_map] at hseg ih'
      rcases hseg with rfl | ⟨e, he | he, rfl⟩
      · intro ib hib; cases hib
      · subst he; exact ih' _ (Or.inl rfl)
      · exact ih' _ (Or.inr ⟨e, he, rfl⟩)

theorem validT_flatten {Ls : List (List (TSyl d))} (h : ∀ seg ∈ Ls, ValidT cr seg) : ValidT cr Ls.flatten := by
  intro ib hib
  obtain ⟨seg, hseg, hib⟩ := List.mem_flatten.1 hib
  exact h seg hseg ib hib

theorem validT_segAt (L : List (KSyl d)) (hL : ValidK cr L) (j : ℕ) : ValidT cr (segAt L j) := by
  unfold segAt
  rcases Nat.lt_or_ge j (segsOf L).length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact validT_segs cr L hL _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; intro ib hib; cases hib

theorem validT_blockSyl (L : List (KSyl d)) (hL : ValidK cr L) (a b : ℕ) : ValidT cr (blockSyl L a b) :=
  validT_flatten cr fun seg hseg => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hseg
    exact validT_segAt cr L hL j

/-! ### Correctness -/

theorem segsOf_length (L : List (KSyl d)) : (segsOf L).length = (signsOf L).length + 1 := by
  simp [segsOf, signsOf]

/-- **The word problem relative to the goal component.** -/
theorem wp_iff_decideK (w : Word (Gens d nC)) :
    IsTrivial (rels rsC goal) w ↔
      decideK cr (fun p => @decide (p ∈ compS rsC goal) (Classical.dec _)) w = true := by
  set L := w.map (parseL cr)
  have hL : ValidK cr L := validK_parse cr w
  let hh : ℕ → (TW cr).P := fun j => segVal cr (segAt L j)
  have hF : ∀ a b, blockMem cr (fun p => @decide (p ∈ compS rsC goal) (Classical.dec _))
      (blockSyl L a b) = true ↔
      blockP hh a b ∈ marked rsC goal := fun a b => by
    rw [blockMem_iff cr goal _ (validT_blockSyl cr L hL a b), segVal_blockSyl]
  have hvalue : evalW (modelGens rsC goal) w =
      HNNExtension.of (hh 0) * valFrom (marked rsC goal) hh 1 (signsOf L) := by
    rw [evalW_eq, prod_valK_split]
    congr 1
    rw [signsOf, valFrom_eq cr (marked rsC goal) hh _ 1]
    intro k hk
    simp only [hh, segAt, segsOf]
    rw [show 1 + k = k + 1 by omega, List.getD_cons_succ, List.getD_eq_getElem _ _ (by simpa using hk)]
    simp
  have hblock : blockP hh 0 (signsOf L).length = segVal cr (segsOf L).flatten := by
    rw [segVal_flatten, blockP]
    congr 1
    rw [Nat.sub_zero, ← segsOf_length]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [hh, segAt, List.getElem_map, List.getElem_range', List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simpa using h2)]
    simp
  rw [trivial_iff_model, hvalue, kRun_iff hF, hblock, decideK, Bool.and_eq_true, decide_eq_true_eq,
    towerTriv, decide_eq_true_eq, segVal,
    ← tower_one_iff cr _ (validT_flatten cr (validT_segs cr L hL))]

end BooneDeg
