import QuiverMutation.BooneDeg.BaseNF
import QuiverMutation.BooneDeg.TowerBritton

/-!
# BOONEDEG, part A4: the word problem of the tower of a list of coordinate rules

For `cr : List (CRule d)`, the tower `TW cr = stepsTower (cr.map CRule.toRule)` is an iterated HNN extension
of `Base d`. Tower words are lists of syllables `BElt d ⊕ (ℕ × Bool)` (base elements and signed letters).

* `memA`, `pinchB`: the associated subgroups and isomorphisms on data (`mem_Asub_iff`, `pinch_val`);
* a stack (`Stk d`, top entry first) and the one-pass pinch reduction `reduceT` (`pushB`, `pushL`) with
  `valS_reduceT` (value) and `RedS_reduceT` (no pinch is left);
* **`tower_one_iff`**: a tower word is trivial iff its reduction has no letters and a trivial base part
  (Britton's lemma `britton_multi`).
-/

namespace BooneDeg

open WordProblem WordProblem.AffineReach

variable {d : ℕ} (cr : List (CRule d))

/-! ### Rules as data -/

/-- The rank-0 coordinate embedding. -/
def dfltE : CEmb 0 d := ⟨fun _ => none, fun _ => 0, 0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The default coordinate rule. -/
def dfltR : CRule d := ⟨0, dfltE, dfltE⟩

/-- Rule `i` (default if out of range). -/
def crl (i : ℕ) : CRule d := cr.getD i dfltR

/-- The tower of the rule list. -/
noncomputable abbrev TW : Tower (Base d) := stepsTower (cr.map CRule.toRule)

/-- The HNN data of the rule list. -/
noncomputable abbrev dsOf : List (HNNData (Base d)) := (cr.map CRule.toRule).map Rule.datum

theorem TW_eq : TW cr = tower (Base d) (dsOf cr) := rfl

/-- The embedding whose image is the associated subgroup of letter `i` with sign `b`. -/
def embA (i : ℕ) (b : Bool) : CEmb (crl cr i).rank d := if b then (crl cr i).src else (crl cr i).dst

instance {r : ℕ} (E : CEmb r d) : DecidablePred (memB E) := fun x => by unfold memB; infer_instance

/-- Membership in the associated subgroup (letter in range). -/
def memA (i : ℕ) (b : Bool) (g : BElt d) : Prop := i < cr.length ∧ memB (embA cr i b) g

instance (i : ℕ) (b : Bool) : DecidablePred (memA cr i b) := fun g => by unfold memA; infer_instance

/-- The pinch `s^b g s^(-b) ↦ φ^{±1}(g)` on data. -/
def pinchB (i : ℕ) (b : Bool) (g : BElt d) : BElt d := phiB (embA cr i b) (embA cr i (!b)) g

theorem dsOf_getElem? {i : ℕ} (hi : i < cr.length) : (dsOf cr)[i]? = some (crl cr i).toRule.datum := by
  simp [dsOf, crl, List.getD_eq_getElem _ _ hi, hi]

theorem Asub_eq {i : ℕ} (hi : i < cr.length) (b : Bool) :
    Asub (dsOf cr) i b = (embA cr i b).toEmb.hom.range := by
  rw [Asub, dsOf_getElem? cr hi]
  cases b <;> rfl

theorem mem_Asub_iff {i : ℕ} (hi : i < cr.length) (b : Bool) (g : BElt d) :
    g.ev ∈ Asub (dsOf cr) i b ↔ memA cr i b g := by
  rw [Asub_eq cr hi, mem_range_iff_memB, memA, and_iff_right hi]

theorem letter_rel {i : ℕ} (hi : i < cr.length) (g : Base (crl cr i).rank) :
    (TW cr).letter i * (TW cr).emb ((crl cr i).src.toEmb.hom g) =
      (TW cr).emb ((crl cr i).dst.toEmb.hom g) * (TW cr).letter i := by
  have hi' : i < (dsOf cr).length := by simpa using hi
  have hd : (dsOf cr)[i] = (crl cr i).toRule.datum := by
    have := dsOf_getElem? cr hi
    rw [List.getElem?_eq_getElem hi'] at this
    exact Option.some.inj this
  have key : ∀ (a : HNNData (Base d)), (dsOf cr)[i] = a → ∀ h : a.H,
      (TW cr).letter i * (TW cr).emb h = (TW cr).emb (a.φ h) * (TW cr).letter i := by
    rintro a rfl h
    exact tower_letter_rel (dsOf cr) i hi' h
  have hg := key _ hd ⟨(crl cr i).src.toEmb.hom g, ⟨g, rfl⟩⟩
  rwa [show ((crl cr i).toRule.datum.φ ⟨(crl cr i).src.toEmb.hom g, ⟨g, rfl⟩⟩ : Base d) =
    (crl cr i).dst.toEmb.hom g from Rule.datum_apply (crl cr i).toRule g _] at hg

theorem pinch_val {i : ℕ} (hi : i < cr.length) {b : Bool} {g : BElt d} (hm : memB (embA cr i b) g) :
    sgn (TW cr) i b * (TW cr).emb g.ev * sgn (TW cr) i (!b) = (TW cr).emb (pinchB cr i b g).ev := by
  obtain ⟨u, hu⟩ := (mem_range_iff_memB _ _).2 hm
  have hev := ev_phiB (embA cr i b) (embA cr i (!b)) hu.symm
  rw [pinchB, hev, ← hu]
  have hr := letter_rel cr hi u
  cases b
  · simp only [embA, sgn, Bool.not_false, Bool.false_eq_true, if_false, if_true] at hr ⊢
    rw [show (TW cr).emb ((crl cr i).dst.toEmb.hom u) = (TW cr).letter i *
      (TW cr).emb ((crl cr i).src.toEmb.hom u) * ((TW cr).letter i)⁻¹ by rw [hr]; group]
    group
  · simp only [embA, sgn, Bool.not_true, Bool.false_eq_true, if_false, if_true] at hr ⊢
    rw [hr]; group

/-! ### The stack -/

/-- A reduced tower word in construction: base head, entries `(letter, sign, piece)`, top first. -/
abbrev Stk (d : ℕ) := BElt d × List (ℕ × Bool × BElt d)

/-- Multiply by a base element. -/
def pushB (μ : Stk d) (x : BElt d) : Stk d :=
  match μ.2 with
  | [] => (mulB μ.1 x, [])
  | (i, b, g) :: rest => (μ.1, (i, b, mulB g x) :: rest)

/-- Multiply by a signed letter, pinching if possible. -/
def pushL (μ : Stk d) (i : ℕ) (b : Bool) : Stk d :=
  match μ.2 with
  | [] => (μ.1, [(i, b, oneB)])
  | (j, c, g) :: rest =>
    if j = i ∧ b = !c ∧ memA cr j c g then pushB (μ.1, rest) (pinchB cr j c g)
    else (μ.1, (i, b, oneB) :: (j, c, g) :: rest)

/-- Entries as group data. -/
def evE (x : ℕ × Bool × BElt d) : ℕ × Bool × Base d := (x.1, x.2.1, x.2.2.ev)

/-- The value of a stack. -/
noncomputable def valS (μ : Stk d) : (TW cr).P := valT (TW cr) μ.1.ev (μ.2.reverse.map evE)

/-- No pinch in the stack (top first) and letters in range. -/
def RedS (μ : Stk d) : Prop :=
  (μ.2.map evE).IsChain (fun y x => NoPinch (dsOf cr) x y) ∧ ∀ x ∈ μ.2, x.1 < cr.length

theorem RedS_redT {μ : Stk d} (h : RedS cr μ) : RedT (dsOf cr) (μ.2.reverse.map evE) := by
  refine ⟨?_, ?_⟩
  · rw [List.map_reverse, List.isChain_reverse]; exact h.1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simpa [evE] using h.2 y (List.mem_reverse.1 hy)

theorem valS_cons (h : BElt d) (x : ℕ × Bool × BElt d) (rest : List (ℕ × Bool × BElt d)) :
    valS cr (h, x :: rest) = valS cr (h, rest) * (sgn (TW cr) x.1 x.2.1 * (TW cr).emb x.2.2.ev) := by
  simp [valS, valT, evE, mul_assoc]

theorem valS_pushB (μ : Stk d) (x : BElt d) : valS cr (pushB μ x) = valS cr μ * (TW cr).emb x.ev := by
  obtain ⟨h, l⟩ := μ
  rcases l with _ | ⟨⟨i, b, g⟩, rest⟩
  · simp [pushB, valS, valT, ev_mulB]
  · simp only [pushB]
    rw [valS_cons, valS_cons, ev_mulB, map_mul, mul_assoc, mul_assoc]

theorem valS_pushL (μ : Stk d) (i : ℕ) (b : Bool) : valS cr (pushL cr μ i b) = valS cr μ * sgn (TW cr) i b := by
  obtain ⟨h, l⟩ := μ
  rcases l with _ | ⟨⟨j, c, g⟩, rest⟩
  · simp [pushL, valS, valT, evE, ev_oneB]
  · simp only [pushL]
    split_ifs with hp
    · obtain ⟨rfl, rfl, hj, hm⟩ := hp
      rw [valS_pushB, ← pinch_val cr hj hm, valS_cons]
      simp only [mul_assoc]
    · simp only [valS_cons, ev_oneB, map_one, mul_one]

theorem RedS_pushB {μ : Stk d} (hμ : RedS cr μ) (x : BElt d) : RedS cr (pushB μ x) := by
  obtain ⟨h, l⟩ := μ
  rcases l with _ | ⟨⟨i, b, g⟩, rest⟩
  · simp [pushB, RedS]
  · obtain ⟨hc, hl⟩ := hμ
    refine ⟨?_, ?_⟩
    · simp only [pushB, List.map_cons] at hc ⊢
      rw [List.isChain_cons] at hc ⊢
      refine ⟨fun y hy => ?_, hc.2⟩
      have := hc.1 y hy
      simpa [NoPinch, evE] using this
    · intro y hy
      simp only [pushB, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hl (i, b, g) List.mem_cons_self
      · exact hl y (List.mem_cons_of_mem _ hy)

theorem RedS_tail {h : BElt d} {x : ℕ × Bool × BElt d} {rest : List (ℕ × Bool × BElt d)}
    (hμ : RedS cr (h, x :: rest)) : RedS cr (h, rest) :=
  ⟨(List.isChain_cons.1 hμ.1).2, fun y hy => hμ.2 y (List.mem_cons_of_mem _ hy)⟩

theorem RedS_pushL {μ : Stk d} (hμ : RedS cr μ) {i : ℕ} (hi : i < cr.length) (b : Bool) :
    RedS cr (pushL cr μ i b) := by
  obtain ⟨h, l⟩ := μ
  rcases l with _ | ⟨⟨j, c, g⟩, rest⟩
  · refine ⟨by simp [pushL], ?_⟩
    simp only [pushL, List.mem_singleton]
    rintro y rfl; exact hi
  · simp only [pushL]
    split_ifs with hp
    · exact RedS_pushB cr (RedS_tail cr hμ) _
    · have hj : j < cr.length := hμ.2 _ List.mem_cons_self
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons]
        refine List.isChain_cons.2 ⟨?_, hμ.1⟩
        intro y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        simp only [NoPinch, evE, not_and]
        intro e1 e2 hmem
        exact hp ⟨e1, e2, (mem_Asub_iff cr hj c g).1 hmem⟩
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact hi
        · exact hμ.2 y hy

/-! ### Reduction of tower words -/

/-- Tower syllables: base elements and signed letters. -/
abbrev TSyl (d : ℕ) := BElt d ⊕ (ℕ × Bool)

def stepT (μ : Stk d) (s : TSyl d) : Stk d :=
  match s with
  | .inl x => pushB μ x
  | .inr ib => pushL cr μ ib.1 ib.2

/-- The one-pass pinch reduction. -/
def reduceT (syls : List (TSyl d)) : Stk d := syls.foldl (stepT cr) (oneB, [])

/-- The value of a syllable. -/
noncomputable def valSyl (s : TSyl d) : (TW cr).P :=
  match s with
  | .inl x => (TW cr).emb x.ev
  | .inr ib => sgn (TW cr) ib.1 ib.2

/-- All letters in range. -/
def ValidT (syls : List (TSyl d)) : Prop := ∀ ib : ℕ × Bool, Sum.inr ib ∈ syls → ib.1 < cr.length

theorem foldl_stepT (syls : List (TSyl d)) (hv : ValidT cr syls) :
    ∀ μ : Stk d, RedS cr μ →
      valS cr (syls.foldl (stepT cr) μ) = valS cr μ * ((syls.map (valSyl cr)).prod) ∧
        RedS cr (syls.foldl (stepT cr) μ) := by
  induction syls with
  | nil => intro μ hμ; simp [hμ]
  | cons s rest ih =>
    intro μ hμ
    have hv' : ValidT cr rest := fun ib hib => hv ib (List.mem_cons_of_mem _ hib)
    have hstep : valS cr (stepT cr μ s) = valS cr μ * valSyl cr s ∧ RedS cr (stepT cr μ s) := by
      rcases s with x | ⟨i, b⟩
      · exact ⟨valS_pushB cr μ x, RedS_pushB cr hμ x⟩
      · exact ⟨valS_pushL cr μ i b, RedS_pushL cr hμ (hv (i, b) List.mem_cons_self) b⟩
    obtain ⟨h1, h2⟩ := ih hv' _ hstep.2
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    exact ⟨h1.trans (by rw [hstep.1]), h2⟩

theorem valS_init : valS cr ((oneB, []) : Stk d) = 1 := by simp [valS, valT, ev_oneB]

theorem valS_reduceT (syls : List (TSyl d)) (hv : ValidT cr syls) :
    valS cr (reduceT cr syls) = (syls.map (valSyl cr)).prod := by
  rw [reduceT, (foldl_stepT cr syls hv _ ⟨List.isChain_nil, by simp⟩).1, valS_init, one_mul]

theorem RedS_reduceT (syls : List (TSyl d)) (hv : ValidT cr syls) : RedS cr (reduceT cr syls) :=
  (foldl_stepT cr syls hv _ ⟨List.isChain_nil, by simp⟩).2

/-- A stack whose list is nonempty has value outside the base group. -/
theorem valS_not_mem {μ : Stk d} (hμ : RedS cr μ) (hne : μ.2 ≠ []) :
    valS cr μ ∉ Set.range (TW cr).emb := by
  have := britton_multi (dsOf cr) μ.1.ev (μ.2.reverse.map evE) (RedS_redT cr hμ) (by simpa using hne)
  exact this

theorem valS_nil (h : BElt d) : valS cr (h, []) = (TW cr).emb h.ev := by simp [valS, valT]

/-- **Word problem of the tower.** -/
theorem tower_one_iff (syls : List (TSyl d)) (hv : ValidT cr syls) :
    (syls.map (valSyl cr)).prod = 1 ↔ (reduceT cr syls).2 = [] ∧ isOneB (reduceT cr syls).1 := by
  rw [← valS_reduceT cr syls hv]
  have hR := RedS_reduceT cr syls hv
  set μ := reduceT cr syls
  constructor
  · intro h1
    by_cases hne : μ.2 = []
    · refine ⟨hne, (ev_eq_one_iff _).1 ?_⟩
      have : valS cr (μ.1, μ.2) = (TW cr).emb μ.1.ev := by rw [hne, valS_nil]
      apply (TW cr).inj
      rw [map_one, ← this]; exact h1
    · exact absurd ⟨1, by rw [map_one, h1]⟩ (valS_not_mem cr hR hne)
  · rintro ⟨hne, h1⟩
    have : valS cr (μ.1, μ.2) = (TW cr).emb μ.1.ev := by rw [hne, valS_nil]
    rw [show μ = (μ.1, μ.2) from rfl, this, (ev_eq_one_iff _).2 h1, map_one]

end BooneDeg
