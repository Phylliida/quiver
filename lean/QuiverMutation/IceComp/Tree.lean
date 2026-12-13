import QuiverMutation.IceComp.EvalLemma
import Mathlib.GroupTheory.CoprodI

/-!
# The free product `Γ = *_i ℤ⁸`, its action, reduced syllable lists and views

`ICEC-PROOF.md` §4 (tree layer). `Γ := CoprodI (fun _ : Fin m => Multiplicative (Fin 8 → ℤ))` acts on
`V = ℤ^{8m}` by the block transvections `T_i(n) = tv i n` (`act`). Reduced syllable lists have unique
products (`lp_inj`: the normal form theorem, from Mathlib's `CoprodI.Word.equiv`). A *view* of the location
`g'H_j` from the block node `gH_i` is a decomposition `g⁻¹g' = T_i(n) · lp x · T_j(h)` with `x` reduced, not
starting with type `i` and not ending with type `j` (arm `n`, chord `x`, tail `h`); views are unique
(`vw_unique`). Lemma 4.1 along a good reduced word: `inv_word`.
-/

namespace IceComp

open Tang Matrix QuiverMutation Monoid

variable {m : ℕ}

/-- One factor `H_i = ℤ⁸` (written multiplicatively). -/
abbrev Hg := Multiplicative (Fin 8 → ℤ)

/-- The free product `Γ = *_{i<m} H_i`. -/
abbrev Gam (m : ℕ) := CoprodI (fun _ : Fin m => Hg)

/-- The syllable `T_i(n) ∈ Γ`. -/
def ofi (i : Fin m) (n : Fin 8 → ℤ) : Gam m :=
  CoprodI.of (M := fun _ : Fin m => Hg) (i := i) (Multiplicative.ofAdd n)

lemma ofi_add (i : Fin m) (n n' : Fin 8 → ℤ) : ofi i (n + n') = ofi i n * ofi i n' := by
  rw [ofi, ofi, ofi, ofAdd_add, map_mul]

lemma ofi_zero (i : Fin m) : ofi i 0 = (1 : Gam m) := by
  rw [ofi, ofAdd_zero, map_one]

lemma ofi_inv (i : Fin m) (n : Fin 8 → ℤ) : (ofi i n)⁻¹ = ofi i (-n) := by
  rw [ofi, ofi, ofAdd_neg, map_inv]

lemma ofi_comm (i : Fin m) (n n' : Fin 8 → ℤ) : ofi i n * ofi i n' = ofi i n' * ofi i n := by
  rw [← ofi_add, ← ofi_add, add_comm]

/-! ### Syllable lists -/

/-- A syllable `(i, n)`. -/
abbrev Syl (m : ℕ) := Fin m × (Fin 8 → ℤ)

/-- The product of a syllable list. -/
def lp (l : List (Syl m)) : Gam m := (l.map fun s => ofi s.1 s.2).prod

@[simp] lemma lp_nil : lp ([] : List (Syl m)) = 1 := rfl

@[simp] lemma lp_cons (s : Syl m) (l : List (Syl m)) : lp (s :: l) = ofi s.1 s.2 * lp l := by
  simp [lp]

lemma lp_append (l l' : List (Syl m)) : lp (l ++ l') = lp l * lp l' := by simp [lp]

/-- First type of a list. -/
def ft (x : List (Syl m)) : Option (Fin m) := x.head?.map Prod.fst

/-- Last type of a list. -/
def lt' (x : List (Syl m)) : Option (Fin m) := x.getLast?.map Prod.fst

/-- Reduced: no zero syllable, adjacent types differ. -/
def Red (l : List (Syl m)) : Prop := (∀ s ∈ l, s.2 ≠ 0) ∧ l.IsChain (fun s t => s.1 ≠ t.1)

lemma red_nil : Red ([] : List (Syl m)) := ⟨by simp, List.isChain_nil⟩

lemma red_cons {s : Syl m} {l : List (Syl m)} : Red (s :: l) ↔ s.2 ≠ 0 ∧ ft l ≠ some s.1 ∧ Red l := by
  unfold Red ft
  rw [List.isChain_cons, List.forall_mem_cons]
  have : (∀ y ∈ l.head?, s.1 ≠ y.1) ↔ l.head?.map Prod.fst ≠ some s.1 := by
    cases l with
    | nil => simp
    | cons t l => simp [eq_comm]
  rw [this]; tauto

lemma red_append {l l' : List (Syl m)} :
    Red (l ++ l') ↔ Red l ∧ Red l' ∧ ∀ s ∈ l.getLast?, ∀ t ∈ l'.head?, s.1 ≠ t.1 := by
  unfold Red
  rw [List.isChain_append, List.forall_mem_append]
  tauto

lemma red_concat {l : List (Syl m)} {s : Syl m} : Red (l ++ [s]) ↔ Red l ∧ s.2 ≠ 0 ∧ lt' l ≠ some s.1 := by
  rw [red_append]
  unfold lt'
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, (red_cons.1 h2).1, ?_⟩
    intro e
    obtain ⟨t, ht, hts⟩ := Option.map_eq_some_iff.1 e
    exact h3 t ht s rfl hts
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, red_cons.2 ⟨h2, by simp [ft], red_nil⟩, ?_⟩
    intro t ht u hu
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
    subst hu
    intro e
    exact h3 (by rw [ht]; simp [e])

lemma ft_append_of_ne_nil {l : List (Syl m)} (l' : List (Syl m)) (h : l ≠ []) : ft (l ++ l') = ft l := by
  cases l with
  | nil => exact absurd rfl h
  | cons s l => simp [ft]

lemma lt'_append_of_ne_nil (l : List (Syl m)) {l' : List (Syl m)} (h : l' ≠ []) :
    lt' (l ++ l') = lt' l' := by
  unfold lt'; rw [List.getLast?_append_of_ne_nil _ h]

@[simp] lemma ft_nil : ft ([] : List (Syl m)) = none := rfl
@[simp] lemma lt'_nil : lt' ([] : List (Syl m)) = none := rfl
@[simp] lemma ft_cons (s : Syl m) (l : List (Syl m)) : ft (s :: l) = some s.1 := rfl
@[simp] lemma lt'_concat (l : List (Syl m)) (s : Syl m) : lt' (l ++ [s]) = some s.1 := by
  simp [lt']
@[simp] lemma lt'_singleton (s : Syl m) : lt' [s] = some s.1 := rfl

/-- The Mathlib reduced word of a reduced list. -/
def toWord (l : List (Syl m)) (h : Red l) : CoprodI.Word (fun _ : Fin m => Hg) where
  toList := l.map fun s => ⟨s.1, Multiplicative.ofAdd s.2⟩
  ne_one := by
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    simpa using h.1 s hs
  chain_ne := (List.isChain_map _).2 h.2

lemma toWord_prod (l : List (Syl m)) (h : Red l) : (toWord l h).prod = lp l := by
  simp only [CoprodI.Word.prod, toWord, lp, List.map_map]; rfl

/-- **Normal form theorem**: a reduced list is determined by its product. -/
theorem lp_inj {l l' : List (Syl m)} (h : Red l) (h' : Red l') (e : lp l = lp l') : l = l' := by
  have hw : toWord l h = toWord l' h' :=
    CoprodI.Word.equiv.symm.injective (by
      show (toWord l h).prod = (toWord l' h').prod
      rw [toWord_prod, toWord_prod, e])
  have := congrArg CoprodI.Word.toList hw
  refine (List.map_injective_iff.2 ?_) this
  intro s t hst
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hst
  exact Prod.ext h1 (Multiplicative.ofAdd.injective (eq_of_heq h2))

/-! ### Inverse lists -/

/-- The list of the inverse. -/
def linv (l : List (Syl m)) : List (Syl m) := (l.map fun s => (s.1, -s.2)).reverse

@[simp] lemma linv_nil : linv ([] : List (Syl m)) = [] := rfl

lemma linv_cons (s : Syl m) (l : List (Syl m)) : linv (s :: l) = linv l ++ [(s.1, -s.2)] := by
  simp [linv]

lemma lp_linv (l : List (Syl m)) : lp (linv l) = (lp l)⁻¹ := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [linv_cons, lp_append, ih, lp_cons, lp_cons, lp_nil, mul_one, _root_.mul_inv_rev, ofi_inv]

lemma linv_eq_nil {l : List (Syl m)} : linv l = [] ↔ l = [] := by simp [linv]

lemma ft_linv (l : List (Syl m)) : ft (linv l) = lt' l := by
  simp [ft, lt', linv, List.head?_reverse, List.getLast?_map, Option.map_map]; rfl

lemma lt'_linv (l : List (Syl m)) : lt' (linv l) = ft l := by
  simp [ft, lt', linv, List.getLast?_reverse, List.head?_map, Option.map_map]; rfl

lemma red_linv {l : List (Syl m)} (h : Red l) : Red (linv l) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [linv, List.mem_reverse, List.mem_map] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    simpa using h.1 t ht
  · unfold linv
    rw [List.isChain_reverse, List.isChain_map]
    exact h.2.imp fun a b hab => Ne.symm hab

lemma mem_linv {l : List (Syl m)} {s : Syl m} (hs : s ∈ linv l) : (s.1, -s.2) ∈ l := by
  simp only [linv, List.mem_reverse, List.mem_map] at hs
  obtain ⟨t, ht, rfl⟩ := hs
  simpa using ht

/-! ### Peeling lemmas -/

/-- An optional trailing syllable. -/
def optc (x : List (Syl m)) (j : Fin m) (d : Fin 8 → ℤ) : List (Syl m) := if d = 0 then x else x ++ [(j, d)]

lemma lp_optc (x : List (Syl m)) (j : Fin m) (d : Fin 8 → ℤ) : lp (optc x j d) = lp x * ofi j d := by
  unfold optc; split_ifs with h
  · rw [h, ofi_zero, mul_one]
  · rw [lp_append]; simp

lemma red_optc {x : List (Syl m)} {j : Fin m} (d : Fin 8 → ℤ) (hx : Red x) (hl : lt' x ≠ some j) :
    Red (optc x j d) := by
  unfold optc; split_ifs with h
  · exact hx
  · exact red_concat.2 ⟨hx, h, hl⟩

/-- `lp x * T_j(d) = lp x'` with both chords not ending in type `j` forces `d = 0`, `x = x'`. -/
lemma tail_unique {x x' : List (Syl m)} {j : Fin m} {d : Fin 8 → ℤ} (hx : Red x) (hx' : Red x')
    (hl : lt' x ≠ some j) (hl' : lt' x' ≠ some j) (e : lp x * ofi j d = lp x') : d = 0 ∧ x = x' := by
  have h := lp_inj (red_optc d hx hl) hx' (by rw [lp_optc, e])
  unfold optc at h
  split_ifs at h with hd
  · exact ⟨hd, h⟩
  · exact absurd (by rw [← h]; simp) hl'

/-- `T_i(d) * lp x = lp x'` with both chords not starting in type `i` forces `d = 0`, `x = x'`. -/
lemma head_unique {x x' : List (Syl m)} {i : Fin m} {d : Fin 8 → ℤ} (hx : Red x) (hx' : Red x')
    (hf : ft x ≠ some i) (hf' : ft x' ≠ some i) (e : ofi i d * lp x = lp x') : d = 0 ∧ x = x' := by
  have e' : lp (linv x) * ofi i (-d) = lp (linv x') := by
    rw [lp_linv, lp_linv, ← e, _root_.mul_inv_rev, ofi_inv]
  have := tail_unique (red_linv hx) (red_linv hx') (by rwa [lt'_linv]) (by rwa [lt'_linv]) e'
  refine ⟨neg_eq_zero.1 this.1, ?_⟩
  have h2 := congrArg linv this.2
  simpa [linv, List.map_map, Function.comp_def] using h2

/-! ### Views -/

/-- Seen from the block node `gH_i`, the location `g'H_j` lies in arm `n`, with chord `x` and tail `h`. -/
def Vw (g g' : Gam m) (i j : Fin m) (n : Fin 8 → ℤ) (x : List (Syl m)) (h : Fin 8 → ℤ) : Prop :=
  Red x ∧ ft x ≠ some i ∧ lt' x ≠ some j ∧ (x = [] → j ≠ i) ∧ g⁻¹ * g' = ofi i n * lp x * ofi j h

/-- **Views are unique.** -/
theorem vw_unique {g g' : Gam m} {i j : Fin m} {n n' : Fin 8 → ℤ} {x x' : List (Syl m)} {h h' : Fin 8 → ℤ}
    (hv : Vw g g' i j n x h) (hv' : Vw g g' i j n' x' h') : n = n' ∧ x = x' ∧ h = h' := by
  obtain ⟨hr, hf, hl, hn, he⟩ := hv
  obtain ⟨hr', hf', hl', hn', he'⟩ := hv'
  -- `T_i(n - n') * (lp x * T_j(h - h')) = lp x'`
  have key : ofi i (n - n') * lp (optc x j (h - h')) = lp x' := by
    have : ofi i n * lp x * ofi j h * (ofi j h')⁻¹ = ofi i n' * lp x' := by
      rw [← he, he', mul_inv_cancel_right]
    rw [lp_optc, sub_eq_add_neg, ofi_add, ← ofi_inv, sub_eq_add_neg, ofi_add, ← ofi_inv]
    calc ofi i n * (ofi i n')⁻¹ * (lp x * (ofi j h * (ofi j h')⁻¹))
        = (ofi i n')⁻¹ * (ofi i n * lp x * ofi j h * (ofi j h')⁻¹) := by
          rw [ofi_inv, ← ofi_comm, ← ofi_inv]; group
      _ = lp x' := by rw [this]; group
  have hfo : ft (optc x j (h - h')) ≠ some i := by
    unfold optc; split_ifs
    · exact hf
    · by_cases hx : x = []
      · subst hx; simpa using (hn rfl)
      · rwa [ft_append_of_ne_nil _ hx]
  obtain ⟨h1, h2⟩ := head_unique (red_optc _ hr hl) hr' hfo hf' key
  refine ⟨sub_eq_zero.1 h1, ?_⟩
  unfold optc at h2
  split_ifs at h2 with hd
  · exact ⟨h2, sub_eq_zero.1 hd⟩
  · exact absurd (by rw [← h2]; simp) hl'

/-! ### The action of `Γ` on `V` -/

variable (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ)

/-- `T_i(n)` as a permutation of `V`. -/
def tvPerm (i : Fin m) (n : Fin 8 → ℤ) : Equiv.Perm (Vec m) where
  toFun := tv A L o i n
  invFun := tv A L o i (-n)
  left_inv z := by simp only [tv_tv, neg_add_cancel, tv_zero]
  right_inv z := by simp only [tv_tv, add_neg_cancel, tv_zero]

/-- `H_i → Perm V`. -/
def tvHom (i : Fin m) : Hg →* Equiv.Perm (Vec m) where
  toFun n := tvPerm A L o i (Multiplicative.toAdd n)
  map_one' := Equiv.ext fun z => tv_zero A L o i z
  map_mul' n n' := Equiv.ext fun z => (tv_tv A L o i _ _ z).symm

/-- The action `Γ → Perm V`. -/
def act : Gam m →* Equiv.Perm (Vec m) := CoprodI.lift (tvHom A L o)

lemma act_ofi (i : Fin m) (n : Fin 8 → ℤ) (z : Vec m) : act A L o (ofi i n) z = tv A L o i n z := by
  simp [act, ofi, tvHom, tvPerm]

lemma act_mul (g g' : Gam m) (z : Vec m) : act A L o (g * g') z = act A L o g (act A L o g' z) := by
  rw [map_mul, Equiv.Perm.mul_apply]

lemma act_one (z : Vec m) : act A L o 1 z = z := by rw [map_one, Equiv.Perm.one_apply]

lemma act_inv_apply (g : Gam m) (z : Vec m) : act A L o g⁻¹ (act A L o g z) = z := by
  rw [← act_mul, inv_mul_cancel, act_one]

/-- `ev` of a vector supported on block `i` vanishes. -/
lemma ev_onBlock_self (i : Fin m) (d : Fin 8 → ℤ) (a : Fin 8) : ev A L o i (onBlock i d) a = 0 := by
  have := ev_update_block A L o i (0 : Vec m) (onBlock i d) (fun q hq => by simp [onBlock, hq]) a
  rw [this]; simp [ev, omega]

/-- `T_j(h)` fixes the basis vectors of block `j`. -/
lemma tv_single_self (j : Fin m) (h : Fin 8 → ℤ) (b : Fin 8) :
    tv A L o j h (Pi.single (j, b) 1) = Pi.single (j, b) 1 := by
  have h0 : ∀ a, ev A L o j (Pi.single (j, b) 1) a = 0 := by
    intro a
    have e : (Pi.single (j, b) 1 : Vec m) = onBlock j (Pi.single b 1) := by
      funext q; obtain ⟨q1, q2⟩ := q
      by_cases hq : q1 = j
      · subst hq; by_cases hb : q2 = b
        · subst hb; simp [onBlock]
        · simp [onBlock, Pi.single_apply, hb]
      · simp [onBlock, Pi.single_apply, hq]
    rw [e]; exact ev_onBlock_self A L o j _ a
  funext q; simp [tv, h0]

lemma act_ofi_single (j : Fin m) (h : Fin 8 → ℤ) (b : Fin 8) :
    act A L o (ofi j h) (Pi.single (j, b) 1) = Pi.single (j, b) 1 := by
  rw [act_ofi, tv_single_self]

lemma act_lp (x : List (Syl m)) (z : Vec m) :
    act A L o (lp x) z = x.foldr (fun s z => tv A L o s.1 s.2 z) z := by
  induction x with
  | nil => simp [act_one]
  | cons s x ih => rw [lp_cons, act_mul, act_ofi, ih]; rfl

/-! ### Isometry -/

variable {A L o}

lemma P0_skew (hA : PairHyp A L) (ho : IsOrient o) (p q : Fin m × Fin 8) :
    P0 A L o q p = -P0 A L o p q := by
  obtain ⟨i, a⟩ := p; obtain ⟨j, b⟩ := q
  rw [P0_apply, P0_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬ j = i := Ne.symm hij
    rw [if_neg hij, if_neg hji, (ho i j hij).1, hA.symm i j, Mv_symm]; ring

lemma omega_onBlock_left (t : Fin m) (d : Fin 8 → ℤ) (z : Vec m) :
    omega (P0 A L o) (onBlock t d) z = ∑ b, d b * ev A L o t z b := by
  unfold omega
  rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [onBlock, if_true, ev, omega, single_one_dotProduct]
  · intro j _ hj; simp [onBlock, hj]
  · simp

lemma omega_tv (hA : PairHyp A L) (ho : IsOrient o) (i : Fin m) (n : Fin 8 → ℤ) (y z : Vec m) :
    omega (P0 A L o) (tv A L o i n y) (tv A L o i n z) = omega (P0 A L o) y z := by
  have hP : ∀ a b, P0 A L o b a = -P0 A L o a b := P0_skew hA ho
  rw [tv_eq_add, tv_eq_add, omega_add_left, omega_add_right, omega_add_right, omega_swap hP (onBlock i fun b => n b * ev A L o i z b) y,
    omega_onBlock_left, omega_onBlock_left, omega_onBlock_left]
  simp only [ev_onBlock_self, mul_zero, Finset.sum_const_zero, add_zero]
  have : ∑ b, n b * ev A L o i z b * ev A L o i y b = ∑ b, n b * ev A L o i y b * ev A L o i z b :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [this]; ring

/-- `Γ` acts by `ω`-isometries. -/
theorem omega_act (hA : PairHyp A L) (ho : IsOrient o) (g : Gam m) (y z : Vec m) :
    omega (P0 A L o) (act A L o g y) (act A L o g z) = omega (P0 A L o) y z := by
  induction g using CoprodI.induction_on generalizing y z with
  | one => simp [act_one]
  | of i n =>
    have := act_ofi A L o i (Multiplicative.toAdd n)
    simp only [ofi, ofAdd_toAdd] at this
    rw [this, this]; exact omega_tv hA ho i _ y z
  | mul g g' hg hg' => rw [act_mul, act_mul, hg, hg']

/-! ### Lemma 4.1 along a word -/

/-- The leading type of `lp x · e_v` (`j` if `x = []`). -/
def hd (j : Fin m) (x : List (Syl m)) : Fin m := (ft x).getD j

variable {V : ℤ}

/-- **Lemma 4.1** for `ζ = x₁⋯x_r e_{jb}` with `x` reduced, good, not ending in type `j`. -/
theorem inv_word (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) (j : Fin m) (b : Fin 8) :
    ∀ x : List (Syl m), Red x → (∀ s ∈ x, Good s.2) → lt' x ≠ some j →
      ∃ κ, Inv A L o (act A L o (lp x) (Pi.single (j, b) 1)) (hd j x) κ
  | [], _, _, _ => ⟨hh b, by simpa [hd, act_one] using inv_base ho hB j b⟩
  | s :: x, hr, hg, hl => by
    obtain ⟨hs0, hsf, hrx⟩ := red_cons.1 hr
    have hlx : lt' x ≠ some j := by
      cases x with
      | nil => simp
      | cons t x => rwa [show s :: t :: x = [s] ++ (t :: x) from rfl,
          lt'_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hl
    obtain ⟨κ, hκ⟩ := inv_word hA ho hB j b x hrx (fun t ht => hg t (List.mem_cons_of_mem _ ht)) hlx
    have hne : s.1 ≠ hd j x := by
      cases x with
      | nil => intro e; exact hl (by simp [hd] at e; simp [lt', e])
      | cons t x => intro e; exact hsf (by simp [hd] at e; simp [e])
    have := inv_step hA ho hB hκ hne (hg s List.mem_cons_self)
    rw [lp_cons, act_mul, act_ofi]
    exact ⟨_, this⟩

/-- A view with a good chord gives Lemma 4.1 data at the viewing block `i`. -/
theorem inv_of_vw (hA : PairHyp A L) (ho : IsOrient o) (hB : Big A L V) {g g' : Gam m} {i j : Fin m}
    {n : Fin 8 → ℤ} {x : List (Syl m)} {h : Fin 8 → ℤ} (hv : Vw g g' i j n x h) (hg : ∀ s ∈ x, Good s.2)
    (b : Fin 8) : i ≠ hd j x ∧ ∃ κ, Inv A L o (act A L o (lp x) (Pi.single (j, b) 1)) (hd j x) κ := by
  obtain ⟨hr, hf, hl, hn, -⟩ := hv
  refine ⟨?_, inv_word hA ho hB j b x hr hg hl⟩
  cases x with
  | nil => exact Ne.symm (hn rfl)
  | cons t x => intro e; exact hf (by simp [hd] at e; simp [e])

/-! ### Chords through a node -/

lemma lt'_linv_mem {x : List (Syl m)} {s : Syl m} (hs : s ∈ (linv x).getLast?) : ft x = some s.1 := by
  rw [← lt'_linv]; simp [lt', Option.mem_def.1 hs]

/-- **Chord through a node**: two locations in different arms `n ≠ n'` at `gH_i`. -/
theorem vw_through {g gy gz : Gam m} {i j l : Fin m} {n n' : Fin 8 → ℤ} {x x' : List (Syl m)}
    {h h' : Fin 8 → ℤ} (hy : Vw g gy i j n x h) (hz : Vw g gz i l n' x' h') (hn : n ≠ n') :
    Vw gy gz j l (-h) (linv x ++ (i, n' - n) :: x') h' := by
  obtain ⟨hr, hf, hl, hne, he⟩ := hy
  obtain ⟨hr', hf', hl', hne', he'⟩ := hz
  refine ⟨?_, ?_, ?_, by simp, ?_⟩
  · rw [red_append]
    refine ⟨red_linv hr, red_cons.2 ⟨sub_ne_zero.2 (Ne.symm hn), hf', hr'⟩, ?_⟩
    intro s hs t ht
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ht
    subst ht
    intro e; exact hf (by rw [lt'_linv_mem hs, e])
  · by_cases hx : x = []
    · subst hx; simpa [eq_comm] using hne rfl
    · rw [ft_append_of_ne_nil _ (by rwa [Ne, linv_eq_nil]), ft_linv]; exact hl
  · rw [show linv x ++ (i, n' - n) :: x' = (linv x ++ [(i, n' - n)]) ++ x' by simp]
    by_cases hx' : x' = []
    · subst hx'; simpa [eq_comm] using hne' rfl
    · rw [lt'_append_of_ne_nil _ hx']; exact hl'
  · rw [lp_append, lp_cons, lp_linv, sub_eq_neg_add, ofi_add, ← ofi_inv, ← ofi_inv]
    have : gy⁻¹ * gz = (g⁻¹ * gy)⁻¹ * (g⁻¹ * gz) := by group
    rw [this, he, he']; group

/-- **Back to the node**: a location `gH_i·` seen from a location in an arm at `gH_i`. -/
theorem vw_back {g ga : Gam m} {i j : Fin m} {n : Fin 8 → ℤ} {x : List (Syl m)} {h : Fin 8 → ℤ}
    (ha : Vw g ga i j n x h) (hv : Fin 8 → ℤ) : Vw ga (g * ofi i hv) j i (-h) (linv x) (hv - n) := by
  obtain ⟨hr, hf, hl, hne, he⟩ := ha
  refine ⟨red_linv hr, by rwa [ft_linv], by rwa [lt'_linv], fun h0 => ?_, ?_⟩
  · exact Ne.symm (hne (linv_eq_nil.1 h0))
  · rw [lp_linv, sub_eq_neg_add, ofi_add, ← ofi_inv, ← ofi_inv]
    have : ga⁻¹ * (g * ofi i hv) = (g⁻¹ * ga)⁻¹ * ofi i hv := by group
    rw [this, he]; group

lemma good_neg {n : Fin 8 → ℤ} (h : Good n) : Good (-n) := by
  refine ⟨neg_ne_zero.2 h.1, ?_⟩
  have h1 : n1 (-n) = n1 n := by simp [n1]
  have h2 : mu (-n) = -mu n := by simp [mu, Finset.sum_neg_distrib]
  rw [h1, h2, abs_neg]; exact h.2

lemma goodL_linv {x : List (Syl m)} (h : ∀ s ∈ x, Good s.2) : ∀ s ∈ linv x, Good s.2 := by
  intro s hs
  have := good_neg (h _ (mem_linv hs))
  simpa using this

lemma goodL_through {x x' : List (Syl m)} {i : Fin m} {d : Fin 8 → ℤ} (hx : ∀ s ∈ x, Good s.2)
    (hd : Good d) (hx' : ∀ s ∈ x', Good s.2) : ∀ s ∈ linv x ++ (i, d) :: x', Good s.2 := by
  intro s hs
  rcases List.mem_append.1 hs with hs | hs
  · exact goodL_linv hx s hs
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact hd
    · exact hx' s hs

end IceComp
