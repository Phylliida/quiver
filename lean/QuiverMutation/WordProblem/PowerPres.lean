import QuiverMutation.WordProblem.Presentation
import QuiverMutation.WordProblem.Tietze

/-!
# Power compression of the Aanderaa–Cohen presentation (bit-size reduction, milestone B-W2)

`docs/bitsize/BLUEPRINT-BITS.md`, §2.4 (reduction R4).

The relators of `presRels mm` contain long powers `x^M`, `x^{M²}`, `y^M`, `y^{M²}` and
`t(c,0) = x^{-c} t x^c` with `c < M²`. Here new generators are appended (the old ones keep their
indices, `liftP = Fin.castAdd`):
* levels `x_e = x^{2^e}`, `y_e = y^{2^e}` for `1 ≤ e ≤ nE` (`x_0 = x`, `y_0 = y`), with defining relators
  `x_{e+1}⁻¹ x_e x_e`, `y_{e+1}⁻¹ y_e y_e`;
* `X_M = x^M`, `X_{M²} = x^{M²}`, `Y_M = y^M`, `Y_{M²} = y^{M²}`, defined by their binary words;
* a power `x^c` becomes `powW levX c`: one letter per binary digit of `c` (`Nat.bitIndices`).

Here `nE = log₂ cmax` with `cmax = max (M²) (max of the targets c)`, so every exponent that occurs has
its binary digits among the levels; there are no hypotheses on `mm`.

* `presRelsP mm` (computable), `presRelsP_length : 4 q + 2 nE + 6` relators;
* **`isTrivial_presRelsP_iff : IsTrivial (presRelsP mm) (liftWP mm w) ↔ IsTrivial (presRels mm) w`**
  (the generic Tietze lemma `isTrivial_tietze` with `π : x_e ↦ x^{2^e}`, …);
* **`isTrivial_commWordP`**: the halting problem of `mm` through the compressed presentation (the input
  word itself is not compressed).

Proof structure: an assignment `g` of the new generators is *power-consistent* (`PowCons`) if
`g (x_e) = g(x)^{2^e}`, `g (X_M) = g(x)^M`, … . For power-consistent `g`, every compressed relator
evaluates like the corresponding old relator under `g ∘ liftP` (`evalW_powW`, `evalW_tWordP`,
`quad_corr`). Both the generators of the new presented group (by the defining relators) and the
substitution `π` into the old one (by construction) are power-consistent.
-/

namespace WordProblem

/-- The largest element of a list of naturals (`0` for the empty list). -/
def lmaxN (l : List ℕ) : ℕ := l.foldr max 0

theorem le_lmaxN {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ lmaxN l := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [lmaxN, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

variable (mm : ModMachine)

/-! ### Generators -/

/-- The largest exponent that has to be written in binary. -/
def cmax : ℕ := max (mm.M ^ 2) (lmaxN (mm.quads.map fun q => q.2.2.1))

/-- The number of binary levels above `x` (resp. `y`). -/
def nE : ℕ := Nat.log 2 (cmax mm)

/-- The number of generators: the `q + 4` old ones, `2 nE` levels, `X_M, X_{M²}, Y_M, Y_{M²}`. -/
def kP : ℕ := mm.quads.length + 4 + (2 * nE mm + 4)

/-- An old generator. -/
def liftP (i : Fin (mm.quads.length + 4)) : Fin (kP mm) := Fin.castAdd (2 * nE mm + 4) i

/-- An old word. -/
def liftWP (w : Word (mm.quads.length + 4)) : Word (kP mm) := w.map fun p => (liftP mm p.1, p.2)

/-- Level `e` of `x` (`x_0 = x`; out-of-range levels are `x`, they are never used). -/
def levX (e : ℕ) : Fin (kP mm) :=
  if h : 1 ≤ e ∧ e ≤ nE mm then ⟨mm.quads.length + 4 + (e - 1), by unfold kP; omega⟩ else liftP mm gX

/-- Level `e` of `y`. -/
def levY (e : ℕ) : Fin (kP mm) :=
  if h : 1 ≤ e ∧ e ≤ nE mm then ⟨mm.quads.length + 4 + nE mm + (e - 1), by unfold kP; omega⟩
  else liftP mm gY

/-- `X_M = x^M`. -/
def gXM : Fin (kP mm) := ⟨mm.quads.length + 4 + 2 * nE mm, by unfold kP; omega⟩
/-- `X_{M²} = x^{M²}`. -/
def gXM2 : Fin (kP mm) := ⟨mm.quads.length + 4 + 2 * nE mm + 1, by unfold kP; omega⟩
/-- `Y_M = y^M`. -/
def gYM : Fin (kP mm) := ⟨mm.quads.length + 4 + 2 * nE mm + 2, by unfold kP; omega⟩
/-- `Y_{M²} = y^{M²}`. -/
def gYM2 : Fin (kP mm) := ⟨mm.quads.length + 4 + 2 * nE mm + 3, by unfold kP; omega⟩

/-! ### Words and relators -/

/-- `base^c` in binary: one letter `lev e` per binary digit `e` of `c`. -/
def powW (lev : ℕ → Fin (kP mm)) (c : ℕ) : Word (kP mm) := c.bitIndices.map fun e => (lev e, true)

/-- `t(α, β) = x^{-α} y^{-β} t y^β x^α` in binary. -/
def tWordP (α β : ℕ) : Word (kP mm) :=
  invWord (powW mm (levX mm) α) ++ invWord (powW mm (levY mm) β) ++ [(liftP mm gT, true)] ++
    powW mm (levY mm) β ++ powW mm (levX mm) α

/-- The compressed word for `θtgt q T0`. -/
def tgtTP (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (kP mm) :=
  match q.2.2.2 with
  | .right => tWordP mm q.2.2.1 0
  | .left => tWordP mm 0 q.2.2.1

/-- The compressed word for `θtgt q X`. -/
def tgtXP (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (kP mm) :=
  match q.2.2.2 with
  | .right => [(gXM2 mm, true)]
  | .left => [(liftP mm gX, true)]

/-- The compressed word for `θtgt q Y`. -/
def tgtYP (q : ℕ × ℕ × ℕ × Turing.Dir) : Word (kP mm) :=
  match q.2.2.2 with
  | .right => [(liftP mm gY, true)]
  | .left => [(gYM2 mm, true)]

/-- The three compressed relators of quadruple `j`. -/
def quadRelsP (j : Fin mm.quads.length) : List (Word (kP mm)) :=
  [conjW (liftP mm (gR j)) (tWordP mm (mm.quads[j.1]'j.2).1 (mm.quads[j.1]'j.2).2.1)
      (tgtTP mm (mm.quads[j.1]'j.2)),
   conjW (liftP mm (gR j)) [(gXM mm, true)] (tgtXP mm (mm.quads[j.1]'j.2)),
   conjW (liftP mm (gR j)) [(gYM mm, true)] (tgtYP mm (mm.quads[j.1]'j.2))]

/-- The defining relators of the new generators. -/
def defRelsP : List (Word (kP mm)) :=
  (List.range (nE mm)).map (fun e => [(levX mm (e + 1), false), (levX mm e, true), (levX mm e, true)]) ++
  (List.range (nE mm)).map (fun e => [(levY mm (e + 1), false), (levY mm e, true), (levY mm e, true)]) ++
  [(gXM mm, false) :: powW mm (levX mm) mm.M, (gXM2 mm, false) :: powW mm (levX mm) (mm.M ^ 2),
   (gYM mm, false) :: powW mm (levY mm) mm.M, (gYM2 mm, false) :: powW mm (levY mm) (mm.M ^ 2)]

/-- **The compressed Aanderaa–Cohen presentation** (computable in `mm`). -/
def presRelsP : List (Word (kP mm)) :=
  liftWP mm xyComm :: (defRelsP mm ++ (List.finRange mm.quads.length).flatMap (quadRelsP mm) ++
    (liftWP mm (kComm gT) :: (List.finRange mm.quads.length).map fun j => liftWP mm (kComm (gR j))))

theorem quadRelsP_length (j : Fin mm.quads.length) : (quadRelsP mm j).length = 3 := rfl

theorem presRelsP_length : (presRelsP mm).length = 4 * mm.quads.length + 2 * nE mm + 6 := by
  simp only [presRelsP, defRelsP, List.length_cons, List.length_append, List.length_map,
    List.length_range, List.length_flatMap, List.length_finRange, List.length_nil, quadRelsP_length,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-! ### Membership -/

theorem defRelsP_mem_presRelsP {r : Word (kP mm)} (h : r ∈ defRelsP mm) : r ∈ presRelsP mm :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem quadRelsP_mem {j : Fin mm.quads.length} {r : Word (kP mm)} (h : r ∈ quadRelsP mm j) :
    r ∈ presRelsP mm :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨j, List.mem_finRange j, h⟩)))

theorem mem_presRelsP_cases {r : Word (kP mm)} (hr : r ∈ presRelsP mm) :
    r = liftWP mm xyComm ∨ r ∈ defRelsP mm ∨ (∃ j, r ∈ quadRelsP mm j) ∨
      r = liftWP mm (kComm gT) ∨ ∃ j, r = liftWP mm (kComm (gR j)) := by
  simp only [presRelsP, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_map] at hr
  rcases hr with h | ((h | ⟨j, hj⟩) | h | ⟨j, hj⟩)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hj⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj.symm⟩)))

theorem M_le_cmax : mm.M ≤ cmax mm :=
  (Nat.le_self_pow (by norm_num) mm.M).trans (le_max_left _ _)

theorem M2_le_cmax : mm.M ^ 2 ≤ cmax mm := le_max_left _ _

theorem c_le_cmax {q : ℕ × ℕ × ℕ × Turing.Dir} (hq : q ∈ mm.quads) : q.2.2.1 ≤ cmax mm := by
  have h : q.2.2.1 ∈ mm.quads.map fun q => q.2.2.1 := List.mem_map.2 ⟨q, hq, rfl⟩
  exact (le_lmaxN h).trans (le_max_right _ _)

/-! ### Power-consistent assignments -/

section Eval

variable {mm} {H : Type*} [Group H]

/-- The levels of `g` are the binary powers of `g x`, `g y`. -/
def LevCons (g : Fin (kP mm) → H) : Prop :=
  (∀ e, e ≤ nE mm → g (levX mm e) = g (liftP mm gX) ^ (2 ^ e)) ∧
    ∀ e, e ≤ nE mm → g (levY mm e) = g (liftP mm gY) ^ (2 ^ e)

/-- `g` is power-consistent. -/
def PowCons (g : Fin (kP mm) → H) : Prop :=
  LevCons g ∧ g (gXM mm) = g (liftP mm gX) ^ mm.M ∧ g (gXM2 mm) = g (liftP mm gX) ^ (mm.M ^ 2) ∧
    g (gYM mm) = g (liftP mm gY) ^ mm.M ∧ g (gYM2 mm) = g (liftP mm gY) ^ (mm.M ^ 2)

theorem evalW_bin (g : Fin (kP mm) → H) (lev : ℕ → Fin (kP mm)) (a : H) :
    ∀ L : List ℕ, (∀ e ∈ L, g (lev e) = a ^ (2 ^ e)) →
      evalW g (L.map fun e => (lev e, true)) = a ^ (L.map fun e => 2 ^ e).sum
  | [], _ => by simp
  | e :: L, h => by
    rw [List.map_cons, evalW_cons, evalW_bin g lev a L fun e' he' => h e' (List.mem_cons_of_mem _ he'),
      h e List.mem_cons_self, List.map_cons, List.sum_cons, pow_add]
    rfl

omit [Group H] in
theorem le_nE_of_mem {c e : ℕ} (hc : c ≤ cmax mm) (he : e ∈ c.bitIndices) : e ≤ nE mm :=
  Nat.le_log_of_pow_le (by norm_num) ((Nat.two_pow_le_of_mem_bitIndices he).trans hc)

theorem evalW_powWX {g : Fin (kP mm) → H} (hg : LevCons g) {c : ℕ} (hc : c ≤ cmax mm) :
    evalW g (powW mm (levX mm) c) = g (liftP mm gX) ^ c := by
  rw [powW, evalW_bin g (levX mm) _ _ fun e he => hg.1 e (le_nE_of_mem hc he),
    Nat.twoPowSum_bitIndices]

theorem evalW_powWY {g : Fin (kP mm) → H} (hg : LevCons g) {c : ℕ} (hc : c ≤ cmax mm) :
    evalW g (powW mm (levY mm) c) = g (liftP mm gY) ^ c := by
  rw [powW, evalW_bin g (levY mm) _ _ fun e he => hg.2 e (le_nE_of_mem hc he),
    Nat.twoPowSum_bitIndices]

theorem evalW_liftWP (g : Fin (kP mm) → H) (w : Word (mm.quads.length + 4)) :
    evalW g (liftWP mm w) = evalW (fun i => g (liftP mm i)) w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    simp only [liftWP, List.map_cons, evalW_cons] at ih ⊢
    rw [ih]


theorem evalW_tWordP {g : Fin (kP mm) → H} (hg : LevCons g) {α β : ℕ} (hα : α ≤ cmax mm)
    (hβ : β ≤ cmax mm) :
    evalW g (tWordP mm α β) = evalW (fun i => g (liftP mm i)) (tWord mm.quads.length α β) := by
  rw [evalW_tWord, tWordP]
  simp only [evalW_append, evalW_invWord, evalW_powWX hg hα, evalW_powWY hg hβ, evalW_cons, evalW_nil,
    cond_true, mul_one, zpow_neg, zpow_natCast, mul_assoc]

/-- **Every compressed quadruple relator evaluates like the old one** (power-consistent `g`). -/
theorem quad_corr {g : Fin (kP mm) → H} (hg : PowCons g) (j : Fin mm.quads.length) :
    ∀ i : Fin 3, evalW (fun i => g (liftP mm i)) ((quadRels mm j)[i.1]'(by simp [quadRels])) =
      evalW g ((quadRelsP mm j)[i.1]'(by simp [quadRelsP])) := by
  obtain ⟨hL, hXM, hXM2, hYM, hYM2⟩ := hg
  have hq := List.getElem_mem (l := mm.quads) j.2
  set q := mm.quads[j.1]'j.2 with hqdef
  obtain ⟨a, b, c, D⟩ := q
  have hab := (mm.mem_quads _).1 hq
  have hc := c_le_cmax mm hq
  have hMc := M_le_cmax mm
  intro i
  fin_cases i
  · simp only [quadRels, quadRelsP, ← hqdef, List.getElem_cons_zero, evalW_conjW]
    simp only at hab hc
    rw [srcT, evalW_tWordP hL (by omega) (by omega)]
    cases D
    · simp only [tgtT, tgtTP]
      rw [evalW_tWordP hL (Nat.zero_le _) hc]
    · simp only [tgtT, tgtTP]
      rw [evalW_tWordP hL hc (Nat.zero_le _)]
  · simp only [quadRels, quadRelsP, ← hqdef, List.getElem_cons_succ, List.getElem_cons_zero,
      evalW_conjW]
    rw [srcX, evalW_replicate_true]
    simp only [evalW_cons, evalW_nil, cond_true, mul_one, hXM]
    cases D
    · simp [tgtX, tgtXP, evalW_cons]
    · simp [tgtX, tgtXP, evalW_replicate_true, hXM2]
  · simp only [quadRels, quadRelsP, ← hqdef, List.getElem_cons_succ, List.getElem_cons_zero,
      evalW_conjW]
    rw [srcY, evalW_replicate_true]
    simp only [evalW_cons, evalW_nil, cond_true, mul_one, hYM]
    cases D
    · simp [tgtY, tgtYP, evalW_replicate_true, hYM2]
    · simp [tgtY, tgtYP, evalW_cons]

end Eval

/-! ### The substitution `π` -/

/-- New generators as old words: old letters themselves, `x_e ↦ x^{2^e}`, `X_M ↦ x^M`, … -/
def piP (j : Fin (kP mm)) : Word (mm.quads.length + 4) :=
  if h : j.1 < mm.quads.length + 4 then [(⟨j.1, h⟩, true)]
  else if j.1 < mm.quads.length + 4 + nE mm then
    List.replicate (2 ^ (j.1 - (mm.quads.length + 4) + 1)) (gX, true)
  else if j.1 < mm.quads.length + 4 + 2 * nE mm then
    List.replicate (2 ^ (j.1 - (mm.quads.length + 4 + nE mm) + 1)) (gY, true)
  else if j.1 = mm.quads.length + 4 + 2 * nE mm then List.replicate mm.M (gX, true)
  else if j.1 = mm.quads.length + 4 + 2 * nE mm + 1 then List.replicate (mm.M ^ 2) (gX, true)
  else if j.1 = mm.quads.length + 4 + 2 * nE mm + 2 then List.replicate mm.M (gY, true)
  else List.replicate (mm.M ^ 2) (gY, true)

theorem liftP_val (i : Fin (mm.quads.length + 4)) : (liftP mm i).1 = i.1 := rfl

theorem piP_liftP (i : Fin (mm.quads.length + 4)) : piP mm (liftP mm i) = [(i, true)] := by
  simp [piP, liftP_val]

theorem levX_val {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ nE mm) :
    (levX mm e).1 = mm.quads.length + 4 + (e - 1) := by
  simp [levX, h1, h2]

theorem levY_val {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ nE mm) :
    (levY mm e).1 = mm.quads.length + 4 + nE mm + (e - 1) := by
  simp [levY, h1, h2]

theorem levX_zero : levX mm 0 = liftP mm gX := by simp [levX]
theorem levY_zero : levY mm 0 = liftP mm gY := by simp [levY]

theorem piP_levX {e : ℕ} (h : e ≤ nE mm) : piP mm (levX mm e) = List.replicate (2 ^ e) (gX, true) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [levX_zero, piP_liftP]; rfl
  · unfold piP
    rw [levX_val mm he h, dif_neg (by omega), if_pos (by omega)]
    congr 2; omega

theorem piP_levY {e : ℕ} (h : e ≤ nE mm) : piP mm (levY mm e) = List.replicate (2 ^ e) (gY, true) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [levY_zero, piP_liftP]; rfl
  · unfold piP
    rw [levY_val mm he h, dif_neg (by omega), if_neg (by omega), if_pos (by omega)]
    congr 2; omega

theorem piP_of_val4 {j : Fin (kP mm)} (h : j.1 = mm.quads.length + 4 + 2 * nE mm) :
    piP mm j = List.replicate mm.M (gX, true) := by
  unfold piP
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem piP_of_val5 {j : Fin (kP mm)} (h : j.1 = mm.quads.length + 4 + 2 * nE mm + 1) :
    piP mm j = List.replicate (mm.M ^ 2) (gX, true) := by
  unfold piP
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h]

theorem piP_of_val6 {j : Fin (kP mm)} (h : j.1 = mm.quads.length + 4 + 2 * nE mm + 2) :
    piP mm j = List.replicate mm.M (gY, true) := by
  unfold piP
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos h]

theorem piP_of_val7 {j : Fin (kP mm)} (h : j.1 = mm.quads.length + 4 + 2 * nE mm + 3) :
    piP mm j = List.replicate (mm.M ^ 2) (gY, true) := by
  unfold piP
  rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]

theorem piP_gXM : piP mm (gXM mm) = List.replicate mm.M (gX, true) := piP_of_val4 mm rfl
theorem piP_gXM2 : piP mm (gXM2 mm) = List.replicate (mm.M ^ 2) (gX, true) := piP_of_val5 mm rfl
theorem piP_gYM : piP mm (gYM mm) = List.replicate mm.M (gY, true) := piP_of_val6 mm rfl
theorem piP_gYM2 : piP mm (gYM2 mm) = List.replicate (mm.M ^ 2) (gY, true) := piP_of_val7 mm rfl

/-- Every new generator is an old one, a level, or one of `X_M, X_{M²}, Y_M, Y_{M²}`. -/
theorem gen_casesP (j : Fin (kP mm)) :
    (∃ i, j = liftP mm i) ∨ (∃ e, e ≤ nE mm ∧ j = levX mm e) ∨ (∃ e, e ≤ nE mm ∧ j = levY mm e) ∨
      j = gXM mm ∨ j = gXM2 mm ∨ j = gYM mm ∨ j = gYM2 mm := by
  obtain ⟨v, hv⟩ := j
  have hk : v < mm.quads.length + 4 + (2 * nE mm + 4) := hv
  by_cases h0 : v < mm.quads.length + 4
  · exact Or.inl ⟨⟨v, h0⟩, rfl⟩
  by_cases h1 : v < mm.quads.length + 4 + nE mm
  · refine Or.inr (Or.inl ⟨v - (mm.quads.length + 4) + 1, by omega, Fin.ext ?_⟩)
    rw [levX_val mm (by omega) (by omega)]; simp only; omega
  by_cases h2 : v < mm.quads.length + 4 + 2 * nE mm
  · refine Or.inr (Or.inr (Or.inl ⟨v - (mm.quads.length + 4 + nE mm) + 1, by omega, Fin.ext ?_⟩))
    rw [levY_val mm (by omega) (by omega)]; simp only; omega
  right; right; right
  by_cases h3 : v = mm.quads.length + 4 + 2 * nE mm
  · exact Or.inl (Fin.ext h3)
  by_cases h4 : v = mm.quads.length + 4 + 2 * nE mm + 1
  · exact Or.inr (Or.inl (Fin.ext h4))
  by_cases h5 : v = mm.quads.length + 4 + 2 * nE mm + 2
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h5)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp only [gYM2]; omega))))

/-! ### Both sides are power-consistent -/

section Cons

variable {H : Type*} [Group H]

/-- The substitution `π` into any assignment of the old generators is power-consistent. -/
theorem powCons_piP (g : Fin (mm.quads.length + 4) → H) : PowCons (fun j => evalW g (piP mm j)) := by
  have hx : evalW g (piP mm (liftP mm gX)) = g gX := by rw [piP_liftP]; simp
  have hy : evalW g (piP mm (liftP mm gY)) = g gY := by rw [piP_liftP]; simp
  refine ⟨⟨fun e he => ?_, fun e he => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [hx, piP_levX mm he, evalW_replicate_true]
  · simp only [hy, piP_levY mm he, evalW_replicate_true]
  · simp only [hx, piP_gXM, evalW_replicate_true]
  · simp only [hx, piP_gXM2, evalW_replicate_true]
  · simp only [hy, piP_gYM, evalW_replicate_true]
  · simp only [hy, piP_gYM2, evalW_replicate_true]

/-- The generators of the compressed presented group are power-consistent. -/
theorem powCons_of : PowCons (PresentedGroup.of (rels := relSet (presRelsP mm))) := by
  set g := PresentedGroup.of (rels := relSet (presRelsP mm))
  have hrel : ∀ r ∈ presRelsP mm, evalW g r = 1 := fun r hr =>
    (isTrivial_iff_evalW_of (presRelsP mm) r).1
      (Subgroup.subset_normalClosure (mk_mem_relSet hr))
  have hdef : ∀ r ∈ defRelsP mm, evalW g r = 1 := fun r hr => hrel r (defRelsP_mem_presRelsP mm hr)
  have hX : ∀ e, e ≤ nE mm → g (levX mm e) = g (liftP mm gX) ^ (2 ^ e) := by
    intro e
    induction e with
    | zero => intro _; rw [levX_zero]; simp
    | succ e ih =>
      intro he
      have h := hdef [(levX mm (e + 1), false), (levX mm e, true), (levX mm e, true)]
        (by simp only [defRelsP, List.mem_append, List.mem_map, List.mem_range]; left; left;
            exact ⟨e, by omega, rfl⟩)
      simp only [evalW_cons, evalW_nil, cond_false, cond_true, mul_one] at h
      rw [ih (by omega)] at h
      rw [pow_succ, pow_mul, sq]
      have := congrArg (fun z => g (levX mm (e + 1)) * z) h
      simp only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at this
      exact this.symm
  have hY : ∀ e, e ≤ nE mm → g (levY mm e) = g (liftP mm gY) ^ (2 ^ e) := by
    intro e
    induction e with
    | zero => intro _; rw [levY_zero]; simp
    | succ e ih =>
      intro he
      have h := hdef [(levY mm (e + 1), false), (levY mm e, true), (levY mm e, true)]
        (by simp only [defRelsP, List.mem_append, List.mem_map, List.mem_range]; left; right;
            exact ⟨e, by omega, rfl⟩)
      simp only [evalW_cons, evalW_nil, cond_false, cond_true, mul_one] at h
      rw [ih (by omega)] at h
      rw [pow_succ, pow_mul, sq]
      have := congrArg (fun z => g (levY mm (e + 1)) * z) h
      simp only [mul_one, ← mul_assoc, mul_inv_cancel, one_mul] at this
      exact this.symm
  have hL : LevCons g := ⟨hX, hY⟩
  have hM : ∀ (a : Fin (kP mm)) (w : Word (kP mm)), (a, false) :: w ∈ defRelsP mm →
      g a = evalW g w := by
    intro a w hw
    have h := hdef _ hw
    rw [evalW_cons] at h
    simp only [cond_false] at h
    exact (inv_mul_eq_one.1 h)
  refine ⟨hL, ?_, ?_, ?_, ?_⟩
  · rw [hM (gXM mm) (powW mm (levX mm) mm.M) (by simp [defRelsP]), evalW_powWX hL (M_le_cmax mm)]
  · rw [hM (gXM2 mm) (powW mm (levX mm) (mm.M ^ 2)) (by simp [defRelsP]),
      evalW_powWX hL (M2_le_cmax mm)]
  · rw [hM (gYM mm) (powW mm (levY mm) mm.M) (by simp [defRelsP]), evalW_powWY hL (M_le_cmax mm)]
  · rw [hM (gYM2 mm) (powW mm (levY mm) (mm.M ^ 2)) (by simp [defRelsP]),
      evalW_powWY hL (M2_le_cmax mm)]

end Cons

/-! ### The Tietze transformation -/

theorem substGen_liftW_piP (w : Word (mm.quads.length + 4)) : substGen (piP mm) (liftWP mm w) = w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨i, b⟩ := p
    simp only [liftWP, List.map_cons] at ih ⊢
    rw [substGen_cons, ih, piP_liftP]
    cases b <;> rfl

theorem quadRels_get_mem {j : Fin mm.quads.length} {r : Word (mm.quads.length + 4)}
    (h : r ∈ quadRels mm j) : ∃ i : Fin 3, r = (quadRels mm j)[i.1]'(by simp [quadRels]) := by
  simp only [quadRels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem quadRelsP_get_mem {j : Fin mm.quads.length} {r : Word (kP mm)}
    (h : r ∈ quadRelsP mm j) : ∃ i : Fin 3, r = (quadRelsP mm j)[i.1]'(by simp [quadRelsP]) := by
  simp only [quadRelsP, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- **The compressed presentation has the word problem of `presRels mm`** (on old words). -/
theorem isTrivial_presRelsP_iff (w : Word (mm.quads.length + 4)) :
    IsTrivial (presRelsP mm) (liftWP mm w) ↔ IsTrivial (presRels mm) w := by
  have hι : ∀ u : Word (mm.quads.length + 4),
      substGen (fun i => [(liftP mm i, true)]) u = liftWP mm u := fun u => substGen_single _ u
  set g' := PresentedGroup.of (rels := relSet (presRelsP mm))
  set g := PresentedGroup.of (rels := relSet (presRels mm))
  have hcons' := powCons_of mm
  have hrel' : ∀ r ∈ presRelsP mm, evalW g' r = 1 := fun r hr =>
    (isTrivial_iff_evalW_of (presRelsP mm) r).1 (Subgroup.subset_normalClosure (mk_mem_relSet hr))
  have hrel : ∀ r ∈ presRels mm, evalW g r = 1 := fun r hr =>
    (isTrivial_iff_evalW_of (presRels mm) r).1 (Subgroup.subset_normalClosure (mk_mem_relSet hr))
  have key := isTrivial_tietze (presRels mm) (presRelsP mm) (fun i => [(liftP mm i, true)]) (piP mm)
    ?h1 ?h2 ?h3 (liftWP mm w)
  · rwa [substGen_liftW_piP] at key
  case h1 =>
    intro r hr
    rw [hι, isTrivial_iff_evalW_of, evalW_liftWP]
    rcases mem_presRels_cases mm hr with rfl | ⟨j, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [← evalW_liftWP]; exact hrel' _ List.mem_cons_self
    · obtain ⟨i, rfl⟩ := quadRels_get_mem mm hj
      rw [quad_corr hcons' j i]
      exact hrel' _ (quadRelsP_mem mm (List.getElem_mem _))
    · rw [← evalW_liftWP]
      exact hrel' _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
    · rw [← evalW_liftWP]
      exact hrel' _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩))))
  case h2 =>
    intro r hr
    rw [isTrivial_iff_evalW_of, evalW_substGen]
    show evalW (fun j => evalW g (piP mm j)) r = 1
    have hc := powCons_piP mm g
    obtain ⟨⟨hX, hY⟩, hXM, hXM2, hYM, hYM2⟩ := hc
    simp only at hX hY hXM hXM2 hYM hYM2
    have hlift : ∀ u : Word (mm.quads.length + 4),
        evalW (fun j => evalW g (piP mm j)) (liftWP mm u) = evalW g u := by
      intro u
      rw [evalW_liftWP]
      congr 1
      funext i
      rw [piP_liftP]; simp
    rcases mem_presRelsP_cases mm hr with rfl | hd | ⟨j, hj⟩ | rfl | ⟨j, rfl⟩
    · rw [hlift]; exact hrel _ (xyComm_mem mm)
    · simp only [defRelsP, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      rcases hd with ((⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) | rfl | rfl | rfl | rfl)
      · simp only [evalW_cons, evalW_nil, cond_false, cond_true, mul_one]
        rw [hX (e + 1) (by omega), hX e (by omega), ← pow_add, ← two_mul, ← pow_succ']
        exact inv_mul_cancel _
      · simp only [evalW_cons, evalW_nil, cond_false, cond_true, mul_one]
        rw [hY (e + 1) (by omega), hY e (by omega), ← pow_add, ← two_mul, ← pow_succ']
        exact inv_mul_cancel _
      · rw [evalW_cons, evalW_powWX ⟨hX, hY⟩ (M_le_cmax mm)]
        simp only [cond_false, hXM, inv_mul_cancel]
      · rw [evalW_cons, evalW_powWX ⟨hX, hY⟩ (M2_le_cmax mm)]
        simp only [cond_false, hXM2, inv_mul_cancel]
      · rw [evalW_cons, evalW_powWY ⟨hX, hY⟩ (M_le_cmax mm)]
        simp only [cond_false, hYM, inv_mul_cancel]
      · rw [evalW_cons, evalW_powWY ⟨hX, hY⟩ (M2_le_cmax mm)]
        simp only [cond_false, hYM2, inv_mul_cancel]
    · obtain ⟨i, rfl⟩ := quadRelsP_get_mem mm hj
      rw [← quad_corr (powCons_piP mm g) j i]
      have e : (fun i => evalW g (piP mm (liftP mm i))) = g := by
        funext i; rw [piP_liftP]; simp
      rw [e]
      exact hrel _ (quadRels_mem mm j (List.getElem_mem _))
    · rw [hlift]; exact hrel _ (kComm_gT_mem mm)
    · rw [hlift]; exact hrel _ (kComm_gR_mem mm j)
  case h3 =>
    intro j
    rw [isTrivial_iff_evalW_of, evalW_append, hι]
    simp only [evalW_cons, evalW_nil, cond_false, mul_one]
    rw [mul_inv_eq_one, evalW_liftWP]
    obtain ⟨⟨hX, hY⟩, hXM, hXM2, hYM, hYM2⟩ := hcons'
    rcases gen_casesP mm j with ⟨i, rfl⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | rfl | rfl | rfl | rfl
    · rw [piP_liftP]; simp
    · rw [piP_levX mm he, evalW_replicate_true, hX e he]
    · rw [piP_levY mm he, evalW_replicate_true, hY e he]
    · rw [piP_gXM, evalW_replicate_true, hXM]
    · rw [piP_gXM2, evalW_replicate_true, hXM2]
    · rw [piP_gYM, evalW_replicate_true, hYM]
    · rw [piP_gYM2, evalW_replicate_true, hYM2]

/-- **The halting problem of `mm` through the compressed presentation.** -/
theorem isTrivial_commWordP (α β : ℕ) :
    IsTrivial (presRelsP mm) (liftWP mm (commWord mm.quads.length α β)) ↔
      ((α : ℤ), (β : ℤ)) ∈ mm.Halting :=
  (isTrivial_presRelsP_iff mm _).trans (isTrivial_commWord mm α β)

end WordProblem

/-
Axiom check (`lean/scratch-BF/AxiomsW2.lean`, 2026-11-30): `isTrivial_presRelsP_iff`,
`isTrivial_commWordP` depend on [propext, Classical.choice, Quot.sound]; `presRelsP_length` on
[propext, Quot.sound].
Smoke test (same file): for `StdSim.simStd Exec.antihydraTM`: `M = 11`, `cmax = 121`, `nE = 6`,
`kP = 62` generators, `186` relators (`= 4·42 + 2·6 + 6`), longest relator `20` letters (was `134`).
-/
