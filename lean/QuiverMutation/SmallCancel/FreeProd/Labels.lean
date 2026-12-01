import QuiverMutation.SmallCancel.Diagram.VanKampen
import QuiverMutation.SmallCancel.Diagram.Weak
import QuiverMutation.SmallCancel.Window

/-!
# Labels for diagrams over `C₂ * C₂ * C₂ * K` (free products, part 1)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. Edge labels are letters `Lbl K`: an involution `t i` or a
`K`-letter `k y`. Their values lie in the free product `CoprodI (Fac K)` (`Window.lean`).

* `word hw ε κ`: a relator `t_{hw} · κ` (`ε = true`) or its inverse form `κ · t_{hw.reverse}`, with the `K`-syllable
  subdivided into the run `κ`; `RelGood`: a rotation of such a word with `∏ κ = g⁻¹` (resp. `g`); `KFace`: a word
  of `K`-letters with value 1;
* `evW_surj`: every element of the free product is the value of a word;
* **`pattern_of_mem_K`** (innermost pair): a word whose value lies in `K` and which contains a letter `t i`
  contains `t i · Y · t i` with `Y` a `K`-run of value 1.
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid

set_option linter.unusedSectionVars false

/-- Edge labels. -/
inductive Lbl (K : Type) where
  | t (i : Fin 3)
  | k (y : K)

variable {K : Type} [Group K]

namespace Lbl

/-- The inverse letter. -/
def inv : Lbl K → Lbl K
  | t i => t i
  | k y => k y⁻¹

/-- The factor of a letter (`none` for `K`). -/
def sym : Lbl K → Option (Fin 3)
  | t i => some i
  | k _ => none

@[simp] theorem inv_t (i : Fin 3) : (t i : Lbl K).inv = t i := rfl
@[simp] theorem inv_k (y : K) : (k y : Lbl K).inv = k y⁻¹ := rfl
@[simp] theorem sym_t (i : Fin 3) : (t i : Lbl K).sym = some i := rfl
@[simp] theorem sym_k (y : K) : (k y : Lbl K).sym = none := rfl

theorem inv_inv (a : Lbl K) : a.inv.inv = a := by cases a <;> simp

theorem sym_inv (a : Lbl K) : a.inv.sym = a.sym := by cases a <;> rfl

end Lbl

/-- The generator of `C₂`. -/
def c2 : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

theorem c2_inv : c2⁻¹ = c2 := by decide

/-- The factor `K` inside the free product. -/
def ofK : K →* CoprodI (Fac K) := CoprodI.of (M := Fac K) (i := none)

theorem ofK_injective : Function.Injective (ofK : K → CoprodI (Fac K)) :=
  CoprodI.of_injective (M := Fac K) none

/-- The value of a letter. -/
def lev : Lbl K → CoprodI (Fac K)
  | .t i => CoprodI.of (M := Fac K) (i := some i) c2
  | .k y => ofK y

theorem lev_inv (a : Lbl K) : lev a.inv = (lev a)⁻¹ := by
  cases a with
  | t i => simp only [Lbl.inv, lev, ← map_inv]; congr 1
  | k y => simp only [Lbl.inv, lev, map_inv]

/-- The value of a word. -/
abbrev val (l : List (Lbl K)) : CoprodI (Fac K) := evW lev l

theorem val_append (l l' : List (Lbl K)) : val (l ++ l') = val l * val l' := evW_append lev l l'

@[simp] theorem val_nil : val ([] : List (Lbl K)) = 1 := rfl

theorem val_cons (a : Lbl K) (l : List (Lbl K)) : val (a :: l) = lev a * val l := by
  simp [val, evW]

theorem val_rinv (l : List (Lbl K)) : val (rinv Lbl.inv l) = (val l)⁻¹ := evW_rinv lev lev_inv l

theorem val_rotate (l : List (Lbl K)) (n : ℕ) : ∃ c, val (l.rotate n) = c⁻¹ * val l * c := by
  refine ⟨val (l.take (n % l.length)), ?_⟩
  have hl : val l = val (l.take (n % l.length)) * val (l.drop (n % l.length)) := by
    rw [← val_append, List.take_append_drop]
  rw [List.rotate_eq_drop_append_take_mod, val_append, hl]
  group

/-- Every element of the free product is the value of a word. -/
theorem val_surj (x : CoprodI (Fac K)) : ∃ l : List (Lbl K), val l = x := by
  induction x using CoprodI.induction_on with
  | one => exact ⟨[], rfl⟩
  | of i m =>
    cases i with
    | none => exact ⟨[.k m], by simp [val, evW, lev, ofK] <;> rfl⟩
    | some j =>
      have : m = 1 ∨ m = c2 := by
        revert m; change ∀ m : Multiplicative (ZMod 2), m = 1 ∨ m = c2; decide
      rcases this with rfl | rfl
      · exact ⟨[], by simp⟩
      · exact ⟨[.t j], by simp [val, evW, lev]⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', val_append l l'⟩

/-! ### Relator faces and K-faces -/

/-- A relator with its `K`-syllable subdivided into `κ`. -/
def word (hw : List (Fin 3)) (ε : Bool) (κ : List K) : List (Lbl K) :=
  if ε then hw.map Lbl.t ++ κ.map Lbl.k else κ.map Lbl.k ++ hw.reverse.map Lbl.t

/-- Readings of relator faces. -/
def RelGood {W : ℕ} (h : Fin W → List (Fin 3)) (g : Fin W → K) (l : List (Lbl K)) : Prop :=
  ∃ (j : Fin W) (ε : Bool) (κ : List K), κ.prod = (if ε then (g j)⁻¹ else g j) ∧
    l.IsRotated (word (h j) ε κ)

/-- Readings of trivial faces (value 1). -/
def KFace (l : List (Lbl K)) : Prop := l ≠ [] ∧ val l = 1

/-- The face predicate during the reductions. -/
def Good' {W : ℕ} (h : Fin W → List (Fin 3)) (g : Fin W → K) (l : List (Lbl K)) : Prop :=
  RelGood h g l ∨ KFace l

variable {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

theorem RelGood.rotated {l l' : List (Lbl K)} (hl : l.IsRotated l') (hg : RelGood h g l) :
    RelGood h g l' := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  exact ⟨j, ε, κ, hκ, hl.symm.trans hr⟩

theorem KFace.rotated {l l' : List (Lbl K)} (hl : l.IsRotated l') (hg : KFace l) : KFace l' := by
  obtain ⟨n, rfl⟩ := hl
  obtain ⟨hne, hv⟩ := hg
  refine ⟨by simpa using hne, ?_⟩
  obtain ⟨c, hc⟩ := val_rotate l n
  rw [hc, hv]; group

theorem Good'.rotated {l l' : List (Lbl K)} (hl : l.IsRotated l') (hg : Good' h g l) :
    Good' h g l' := hg.imp (RelGood.rotated hl) (KFace.rotated hl)

theorem rinv_word (hw : List (Fin 3)) (ε : Bool) (κ : List K) :
    rinv Lbl.inv (word hw ε κ) = word hw (!ε) (κ.reverse.map (·⁻¹)) := by
  cases ε <;> simp [word, rinv, List.map_reverse, Function.comp_def]

theorem prod_reverse_map_inv (κ : List K) : (κ.reverse.map (·⁻¹)).prod = κ.prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_reverse]

theorem RelGood.rinv {l : List (Lbl K)} (hg : RelGood h g l) : RelGood h g (rinv Lbl.inv l) := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  refine ⟨j, !ε, κ.reverse.map (·⁻¹), ?_, ?_⟩
  · rw [prod_reverse_map_inv, hκ]
    cases ε <;> simp
  · rw [← rinv_word]; exact IsRotated.rinv hr

theorem RelGood.ne_nil (hg1 : ∀ j, g j ≠ 1) {l : List (Lbl K)} (hg : RelGood h g l) : l ≠ [] := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hg
  rintro rfl
  have := hr.perm.length_eq
  have hκ0 : κ = [] := by cases ε <;> simp_all [word]
  subst hκ0
  cases ε <;> simp at hκ <;> first | exact hg1 j hκ | exact hg1 j hκ.symm

/-! ### The innermost pair -/

/-- `t i · Y · t i` with `Y` a `K`-run of value 1. -/
def Pattern (ω : List (Lbl K)) : Prop :=
  ∃ (P Y S : List (Lbl K)) (i : Fin 3), ω = P ++ Lbl.t i :: (Y ++ Lbl.t i :: S) ∧
    (∀ a ∈ Y, a.sym = none) ∧ val Y = 1

theorem split_first_t (ω : List (Lbl K)) :
    (∀ a ∈ ω, a.sym = none) ∨
      ∃ (Y : List (Lbl K)) (i : Fin 3) (ω' : List (Lbl K)), ω = Y ++ Lbl.t i :: ω' ∧
        (∀ a ∈ Y, a.sym = none) := by
  induction ω with
  | nil => left; simp
  | cons a ω ih =>
    cases a with
    | t i => right; exact ⟨[], i, ω, rfl, by simp⟩
    | k y =>
      rcases ih with h | ⟨Y, i, ω', rfl, hY⟩
      · left; intro b hb; rcases List.mem_cons.1 hb with rfl | hb; rfl; exact h b hb
      · right; refine ⟨Lbl.k y :: Y, i, ω', rfl, ?_⟩
        intro b hb; rcases List.mem_cons.1 hb with rfl | hb; rfl; exact hY b hb

/-- The value of a `K`-run as an element of `K`. -/
def kval : List (Lbl K) → K
  | [] => 1
  | .k y :: l => y * kval l
  | .t _ :: l => kval l

theorem val_of_K : ∀ {Y : List (Lbl K)}, (∀ a ∈ Y, a.sym = none) → val Y = ofK (kval Y)
  | [], _ => by simp [kval]
  | .k y :: l, hY => by
    rw [val_cons, val_of_K (fun a ha => hY a (List.mem_cons_of_mem _ ha))]
    simp only [kval, lev, map_mul]
  | .t i :: l, hY => absurd (hY _ List.mem_cons_self) (by simp)

theorem kval_eq_one {Y : List (Lbl K)} (hY : ∀ a ∈ Y, a.sym = none) : val Y = 1 ↔ kval Y = 1 := by
  rw [val_of_K hY]
  exact map_eq_one_iff _ ofK_injective

/-- Without the pattern, the word consolidates to a reduced syllable word with the same value. -/
theorem consolidate : ∀ (n : ℕ) (ω : List (Lbl K)), ω.length = n → ¬ Pattern ω →
    ∃ w : List (Syl (Fac K)), Reduced w ∧ prodW w = val ω ∧
      ((∃ i, Lbl.t i ∈ ω) → ∃ s ∈ w, s.1 ≠ none) ∧
      (∀ s ∈ w.head?, ∀ i, s.1 = some i → ∃ Y S, ω = Y ++ Lbl.t i :: S ∧
        (∀ a ∈ Y, a.sym = none) ∧ val Y = 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ω hn hP
    rcases split_first_t ω with hK | ⟨Y, i, ω', rfl, hY⟩
    · -- a `K`-run
      by_cases h1 : kval ω = 1
      · refine ⟨[], ⟨by simp, List.isChain_nil⟩, ?_, ?_, by simp⟩
        · rw [val_of_K hK, h1, map_one]; rfl
        · rintro ⟨i, hi⟩; exact absurd (hK _ hi) (by simp)
      · refine ⟨[⟨none, kval ω⟩], ⟨by simpa using h1, List.isChain_singleton _⟩, ?_, ?_, ?_⟩
        · rw [val_of_K hK]; simp [prodW, ofK] <;> rfl
        · rintro ⟨i, hi⟩; exact absurd (hK _ hi) (by simp)
        · simp
    · have hP' : ¬ Pattern ω' := by
        rintro ⟨P, Y', S, i', rfl, hY', hv⟩
        exact hP ⟨Y ++ Lbl.t i :: P, Y', S, i', by simp, hY', hv⟩
      obtain ⟨w', hred, hval, hC2, hhead⟩ := ih ω'.length (by simp at hn; omega) ω' rfl hP'
      -- prepend `t i`
      have hchain : ∀ s ∈ w'.head?, (⟨some i, c2⟩ : Syl (Fac K)).1 ≠ s.1 := by
        intro s hs he
        obtain ⟨Y', S, hω', hY', hv⟩ := hhead s hs i he.symm
        exact hP ⟨Y, Y', S, i, by rw [hω'], hY', hv⟩
      have hred1 : Reduced ((⟨some i, c2⟩ : Syl (Fac K)) :: w') := by
        refine ⟨?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · show c2 ≠ 1; decide
          · exact hred.1 s hs
        · cases w' with
          | nil => exact List.isChain_singleton _
          | cons s w'' =>
            rw [List.isChain_cons_cons]; exact ⟨hchain s rfl, hred.2⟩
      by_cases h1 : kval Y = 1
      · refine ⟨⟨some i, c2⟩ :: w', hred1, ?_, ?_, ?_⟩
        · rw [val_append, (kval_eq_one hY).2 h1, one_mul, val_cons, prodW_cons, hval]; rfl
        · intro _; exact ⟨_, List.mem_cons_self, by simp⟩
        · intro s hs i' hi'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
          subst hs
          simp only [Option.some.injEq] at hi'
          subst hi'
          exact ⟨Y, ω', rfl, hY, (kval_eq_one hY).2 h1⟩
      · refine ⟨⟨none, kval Y⟩ :: ⟨some i, c2⟩ :: w', ⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · intro s hs
          rcases List.mem_cons.1 hs with rfl | hs
          · exact h1
          · exact hred1.1 s hs
        · rw [List.isChain_cons_cons]; exact ⟨by simp, hred1.2⟩
        · rw [val_append, val_of_K hY, val_cons, prodW_cons, prodW_cons, hval]; rfl
        · intro _; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
        · intro s hs i' hi'
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs
          subst hs; simp at hi'

/-- **The innermost pair.** -/
theorem pattern_of_mem_K {ω : List (Lbl K)} {y : K} (hv : val ω = ofK y)
    (ht : ∃ i, Lbl.t i ∈ ω) : Pattern ω := by
  classical
  by_contra hP
  obtain ⟨w, hred, hval, hC2, -⟩ := consolidate _ ω rfl hP
  obtain ⟨s, hs, hsK⟩ := hC2 ht
  let ww : CoprodI.Word (Fac K) := ⟨w, hred.1, hred.2⟩
  have hprod : ww.prod = val ω := hval
  by_cases hy : y = 1
  · subst hy
    have : ww = CoprodI.Word.empty := by
      apply CoprodI.Word.equiv.symm.injective
      show ww.prod = CoprodI.Word.empty.prod
      rw [hprod, hv, map_one, CoprodI.Word.prod_empty]
    have hw : w = [] := congrArg CoprodI.Word.toList this
    rw [hw] at hs; exact absurd hs List.not_mem_nil
  · let ws : CoprodI.Word (Fac K) := ⟨[⟨none, y⟩], by simpa using hy, List.isChain_singleton _⟩
    have : ww = ws := by
      apply CoprodI.Word.equiv.symm.injective
      show ww.prod = ws.prod
      rw [hprod, hv]; simp [ws, CoprodI.Word.prod, ofK] <;> rfl
    have hw : w = [⟨none, y⟩] := congrArg CoprodI.Word.toList this
    rw [hw] at hs
    simp at hs
    exact hsK (by rw [hs])

end SmallCancel.FP
