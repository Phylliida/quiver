import QuiverMutation.SimpleDesc.EvictSort

/-!
# LEVICT coordinate sorts, part 1: the coordinate calculus (`LEVICT-PROOF.md` §6, Lemmas 6.1, 6.4)

A *model* of a block `J` is a family of vectors `α : J → ℚ^r` (the roots) with offsets `c : J → ℚ`; the
functional with coordinates `l ∈ ℚ^r` is `coord l j = l·α_j + c_j`. In the finite types all offsets are `0`; in
the affine types the affine node has offset `−L` (`p_0 = −L − λ·θ`, `α_0 = −θ`).

* `coord_fire` (**Lemma 6.1**): if the Gram matrix of the `α` is `G`, a firing of any sign at `i` acts on
  coordinates by `l ↦ l − (coord l i) α_i` (`refl`); for words: `playG_coord`, and `regG_coord`
  (`l − l_E = Σ_i R_i(E) α_i`).
* `normId` (norm identity of Lemma 6.4): `‖l − l_E‖² = 2 pᵀR(E)`.
* `Reach` (a word takes `l` to `l'`) is reflexive, transitive, and symmetric when `‖α_i‖² = 2`; every permutation
  of the coordinates is reachable once the adjacent transpositions are (`reach_perm`).
* `endpoint_pd`, `endpoint_aff`: if a word takes `l` to `μ` with `coord μ ≤ 0`, then its fired total is the sorted
  total `R*(p)` and its endpoint is the final functional of every sort (`LEVICT-PROOF.md` Lemma 2.2; PD case
  `Evict.pd_pre_word`, affine case `Phase.pre_word`).
* `tot_pd`, `tot_aff` (**Lemma 6.4**): the total from coweights (`ω_j·α_i = δ_ij`), and in the affine case the
  coefficient of the null vector from the norm identity.
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite

set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}

/-! ### The dot product -/

/-- The dot product of `ℚ^r`. -/
def dot (x y : Fin r → ℚ) : ℚ := ∑ k, x k * y k

lemma dot_comm (x y : Fin r → ℚ) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_sub_left (x y z : Fin r → ℚ) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, sum_sub_distrib]

lemma dot_add_left (x y z : Fin r → ℚ) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

lemma dot_smul_left (a : ℚ) (x y : Fin r → ℚ) : dot (a • x) y = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum]

lemma dot_sub_right (x y z : Fin r → ℚ) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm y, dot_comm z]

lemma dot_add_right (x y z : Fin r → ℚ) : dot x (y + z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm y, dot_comm z]

lemma dot_smul_right (a : ℚ) (x y : Fin r → ℚ) : dot x (a • y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℚ) (y : Fin r → ℚ) :
    dot (∑ i ∈ s, f i) y = ∑ i ∈ s, dot (f i) y := by
  simp only [dot, Finset.sum_apply, sum_mul]
  rw [sum_comm]

lemma dot_sum_right {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℚ) (y : Fin r → ℚ) :
    dot y (∑ i ∈ s, f i) = ∑ i ∈ s, dot y (f i) := by
  rw [dot_comm, dot_sum_left]; simp only [dot_comm]

lemma dot_single_right (x : Fin r → ℚ) (a : Fin r) : dot x (Pi.single a 1) = x a := by
  simp [dot, Pi.single_apply]

lemma dot_single_left (x : Fin r → ℚ) (a : Fin r) : dot (Pi.single a 1) x = x a := by
  rw [dot_comm, dot_single_right]

lemma dot_self_nonneg (x : Fin r → ℚ) : 0 ≤ dot x x :=
  sum_nonneg fun k _ => mul_self_nonneg (x k)

lemma dot_self_eq_zero {x : Fin r → ℚ} (h : dot x x = 0) : x = 0 := by
  funext k
  have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (x k)).1 h k (mem_univ k)
  simpa using this

/-! ### Casting functionals -/

/-- A functional with integer values, as a rational functional. -/
def castF (p : J → ℤ) : J → ℚ := fun j => (p j : ℚ)

variable {G : Matrix J J ℤ}

lemma castF_fireG (p : J → ℤ) (i : J) : castF (fireG G p i) = fireG G (castF p) i := by
  funext j; simp [castF, fireG, zsmul_eq_mul]

lemma castF_single (i : J) (a : ℤ) : castF (Pi.single i a : J → ℤ) = Pi.single i (a : ℚ) := by
  funext j; by_cases h : j = i
  · subst h; simp [castF]
  · simp [castF, Pi.single_apply, h]

lemma castF_playG : ∀ (E : List J) (p : J → ℤ), castF (playG G p E) = playG G (castF p) E
  | [], _ => rfl
  | i :: E, p => by rw [playG_cons, playG_cons, castF_playG E, castF_fireG]

lemma castF_regG : ∀ (E : List J) (p : J → ℤ), castF (regG G p E) = regG G (castF p) E
  | [], _ => by funext j; simp [castF, regG]
  | i :: E, p => by
    simp only [regG]
    rw [← castF_fireG, ← castF_regG E]
    funext j
    simp only [castF, Pi.add_apply, Int.cast_add]
    congr 1
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]

/-- The final functional is determined by the fired total. -/
lemma playG_eq_sub {K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] :
    ∀ (u : List J) (p : J → K), playG G p u = fun j => p j - ∑ l, G j l • regG G p u l
  | [], p => by funext j; simp [regG]
  | i :: u, p => by
    funext j
    rw [playG_cons, playG_eq_sub u]
    simp only [regG, Pi.add_apply, smul_add, sum_add_distrib, fireG]
    have : ∑ l, G j l • (Pi.single i (p i) : J → K) l = G j i • p i := by
      rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
    rw [this]; abel

/-! ### Models -/

/-- A model: roots `α : J → ℚ^r` and offsets `c : J → ℚ`. -/
structure Model (J : Type*) (r : ℕ) where
  α : J → Fin r → ℚ
  c : J → ℚ

namespace Model

variable (M : Model J r)

/-- The functional with coordinates `l`. -/
def coord (l : Fin r → ℚ) : J → ℚ := fun j => dot l (M.α j) + M.c j

/-- The action of a firing at `i` on coordinates. -/
def refl (l : Fin r → ℚ) (i : J) : Fin r → ℚ := l - M.coord l i • M.α i

/-- The action of a word on coordinates. -/
def reflW (M : Model J r) : (Fin r → ℚ) → List J → Fin r → ℚ
  | l, [] => l
  | l, i :: E => reflW M (M.refl l i) E

/-- Some word takes `l` to `l'`. -/
def Reach (l l' : Fin r → ℚ) : Prop := ∃ E, M.reflW l E = l'

/-- `G` is the Gram matrix of the roots. -/
def IsGram (G : Matrix J J ℤ) : Prop := ∀ i j, (G i j : ℚ) = dot (M.α i) (M.α j)

variable {M}

/-- **Lemma 6.1 (firings in coordinates).** -/
lemma coord_fire (hM : M.IsGram G) (l : Fin r → ℚ) (i : J) :
    fireG G (M.coord l) i = M.coord (M.refl l i) := by
  funext j
  simp only [fireG, coord, refl, zsmul_eq_mul, hM j i, dot_sub_left, dot_smul_left, dot_comm (M.α j) (M.α i)]
  ring

lemma playG_coord (hM : M.IsGram G) : ∀ (E : List J) (l : Fin r → ℚ),
    playG G (M.coord l) E = M.coord (M.reflW l E)
  | [], _ => rfl
  | i :: E, l => by rw [playG_cons, coord_fire hM, playG_coord hM E]; rfl

lemma regG_coord (hM : M.IsGram G) : ∀ (E : List J) (l : Fin r → ℚ),
    l - M.reflW l E = ∑ i, regG G (M.coord l) E i • M.α i
  | [], l => by simp [reflW, regG]
  | i :: E, l => by
    have ih := regG_coord hM E (M.refl l i)
    simp only [reflW, regG, Pi.add_apply, add_smul, sum_add_distrib]
    rw [coord_fire hM, ← ih]
    have : ∑ k, (Pi.single i (M.coord l i) : J → ℚ) k • M.α k = M.coord l i • M.α i := by
      rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp
    rw [this, refl]; abel

/-- **Norm identity** (`LEVICT-PROOF.md` Lemma 6.4): `‖l − l_E‖² = 2 Σ_j (coord l)_j R_j(E)`. -/
lemma normId (hM : M.IsGram G) (h2 : ∀ i, dot (M.α i) (M.α i) = 2) : ∀ (E : List J) (l : Fin r → ℚ),
    dot (l - M.reflW l E) (l - M.reflW l E) = 2 * ∑ j, M.coord l j * regG G (M.coord l) E j
  | [], l => by simp [reflW, regG, dot]
  | i :: E, l => by
    have ih := normId hM h2 E (M.refl l i)
    have hR := regG_coord hM E (M.refl l i)
    set a := M.coord l i with ha
    set D := M.refl l i - M.reflW (M.refl l i) E with hD
    obtain ⟨R', hR'⟩ : ∃ R', R' = regG G (M.coord (M.refl l i)) E := ⟨_, rfl⟩
    rw [← hR'] at ih hR
    have hsplit : l - M.reflW l (i :: E) = a • M.α i + D := by
      simp only [reflW, D, refl, a]; abel
    have hcoord : ∀ j, M.coord (M.refl l i) j = M.coord l j - a * dot (M.α j) (M.α i) := by
      intro j; simp only [coord, refl, dot_sub_left, dot_smul_left, a, dot_comm (M.α i) (M.α j)]; ring
    have f3 : dot (M.α i) D = ∑ j, R' j * dot (M.α j) (M.α i) := by
      rw [hR, dot_sum_right]
      refine sum_congr rfl fun j _ => ?_
      rw [dot_smul_right, dot_comm]
    have f1 : dot (a • M.α i + D) (a • M.α i + D) =
        a * a * dot (M.α i) (M.α i) + 2 * a * dot (M.α i) D + dot D D := by
      rw [dot_add_left, dot_add_right, dot_add_right, dot_smul_left, dot_smul_left, dot_smul_right,
        dot_smul_right, dot_comm D (M.α i)]; ring
    have hs : ∑ j, M.coord (M.refl l i) j * R' j =
        ∑ j, M.coord l j * R' j - a * ∑ j, R' j * dot (M.α j) (M.α i) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [hcoord]; ring
    have f2 : dot D D = 2 * ∑ j, M.coord l j * R' j - 2 * a * ∑ j, R' j * dot (M.α j) (M.α i) := by
      rw [ih, hs]; ring
    have f4 : 2 * ∑ j, M.coord l j * regG G (M.coord l) (i :: E) j =
        2 * (a * a) + 2 * ∑ j, M.coord l j * R' j := by
      simp only [regG]
      rw [coord_fire hM, ← hR']
      have hii : ∑ j, M.coord l j * (Pi.single i (M.coord l i) : J → ℚ) j = a * a := by
        rw [sum_eq_single i (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]; simp [a]
      simp only [Pi.add_apply, mul_add, sum_add_distrib]
      rw [hii]
    rw [hsplit, f4, f1, f2, f3, h2 i]
    ring


/-! ### Reachability -/

lemma reflW_append (l : Fin r → ℚ) : ∀ E F : List J, M.reflW l (E ++ F) = M.reflW (M.reflW l E) F := by
  intro E
  induction E generalizing l with
  | nil => intro F; rfl
  | cons i E ih => intro F; exact ih _ F

lemma Reach.rfl' (l : Fin r → ℚ) : M.Reach l l := ⟨[], rfl⟩

lemma Reach.trans {l l' l'' : Fin r → ℚ} (h : M.Reach l l') (h' : M.Reach l' l'') : M.Reach l l'' := by
  obtain ⟨E, rfl⟩ := h
  obtain ⟨F, rfl⟩ := h'
  exact ⟨E ++ F, reflW_append l E F⟩

lemma Reach.single (l : Fin r → ℚ) (i : J) : M.Reach l (M.refl l i) := ⟨[i], rfl⟩

lemma refl_refl (h2 : ∀ i, dot (M.α i) (M.α i) = 2) (l : Fin r → ℚ) (i : J) : M.refl (M.refl l i) i = l := by
  have hc : M.coord (M.refl l i) i = -M.coord l i := by
    simp only [coord, refl, dot_sub_left, dot_smul_left, h2 i]; ring
  rw [refl, hc, refl]; funext k; simp

lemma reflW_reverse (h2 : ∀ i, dot (M.α i) (M.α i) = 2) :
    ∀ (E : List J) (l : Fin r → ℚ), M.reflW (M.reflW l E) E.reverse = l
  | [], _ => rfl
  | i :: E, l => by
    rw [List.reverse_cons, reflW_append]
    simp only [reflW]
    rw [reflW_reverse h2 E, refl_refl h2]

lemma Reach.symm (h2 : ∀ i, dot (M.α i) (M.α i) = 2) {l l' : Fin r → ℚ} (h : M.Reach l l') : M.Reach l' l := by
  obtain ⟨E, rfl⟩ := h
  exact ⟨E.reverse, reflW_reverse h2 E l⟩

/-- A root `u_a − u_b` with offset `0` acts as the transposition of the coordinates `a`, `b`. -/
lemma refl_eq_swap {i : J} {a b : Fin r} (hab : a ≠ b) (hα : M.α i = Pi.single a 1 - Pi.single b 1)
    (hc : M.c i = 0) (l : Fin r → ℚ) : M.refl l i = l ∘ Equiv.swap a b := by
  have hco : M.coord l i = l a - l b := by
    simp only [coord, hα, hc, dot_sub_right, dot_single_right, add_zero]
  funext x
  simp only [refl, hco, hα, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Equiv.swap_apply_def]
  by_cases hxa : x = a
  · subst hxa; simp [Pi.single_apply, hab]
  · by_cases hxb : x = b
    · subst hxb; simp [Pi.single_apply, hxa, Ne.symm hab]
    · simp [Pi.single_apply, hxa, hxb]

/-- A root `u_a + u_b` with offset `0`: `(l_a, l_b) ↦ (−l_b, −l_a)`. -/
lemma refl_eq_negswap {i : J} {a b : Fin r} (hab : a ≠ b) (hα : M.α i = Pi.single a 1 + Pi.single b 1)
    (hc : M.c i = 0) (l : Fin r → ℚ) :
    M.refl l i = fun x => if x = a then -l b else if x = b then -l a else l x := by
  have hco : M.coord l i = l a + l b := by
    simp only [coord, hα, hc, dot_add_right, dot_single_right, add_zero]
  funext x
  simp only [refl, hco, hα, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  by_cases hxa : x = a
  · subst hxa; simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [Pi.single_apply, hxa, hxb]

/-- **Lemma 6.2(a).** If all adjacent transpositions are reachable, every permutation of the coordinates is. -/
lemma reach_perm {n : ℕ} {M : Model J (n + 1)}
    (hsw : ∀ (a : Fin n) (l : Fin (n + 1) → ℚ), M.Reach l (l ∘ Equiv.swap a.castSucc a.succ))
    (π : Equiv.Perm (Fin (n + 1))) : ∀ l, M.Reach l (l ∘ π) := by
  have hmem : π ∈ Submonoid.closure (Set.range fun i : Fin n ↦ Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top π
  induction hmem using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hsw a
  | one => intro l; exact ⟨[], by simp [reflW]⟩
  | mul x y _ _ hx hy =>
    intro l
    have : l ∘ ⇑(x * y) = (l ∘ ⇑x) ∘ ⇑y := by rw [Equiv.Perm.coe_mul]; rfl
    rw [this]
    exact (hx l).trans (hy _)

/-- Conjugating a reachable map by a reachable invertible map. -/
lemma reach_conj {f g g' : (Fin r → ℚ) → (Fin r → ℚ)} (hf : ∀ l, M.Reach l (f l))
    (hg : ∀ l, M.Reach l (g l)) (hg' : ∀ l, M.Reach l (g' l)) (l : Fin r → ℚ) :
    M.Reach l (g' (f (g l))) :=
  ((hg l).trans (hf _)).trans (hg' _)

/-! ### Endpoints -/

/-- **Endpoint of a word, PD case.** If a word takes `l` (with `coord l = p`) to `μ` with `coord μ ≤ 0`, its total
`t` and endpoint `q` are the sorted total and the final functional of every sort; moreover `l − μ = Σ t_i α_i`
and `‖l − μ‖² = 2 pᵀt`. -/
theorem endpoint_pd (hG : GCM G) (hpd : PosDefZ G) (hconn : CutConn G univ) (hM : M.IsGram G)
    {p : J → ℤ} {l μ : Fin r → ℚ} (hp : castF p = M.coord l) (hR : M.Reach l μ) (hμ : ∀ j, M.coord μ j ≤ 0) :
    ∃ t q : J → ℤ, castF q = M.coord μ ∧ l - μ = ∑ i, (t i : ℚ) • M.α i ∧
      dot (l - μ) (l - μ) = 2 * ∑ j, (p j : ℚ) * t j ∧ EndTot G p t ∧
      ∀ w, Sorted G p w → regG G p w = t ∧ playG G p w = q := by
  obtain ⟨E, rfl⟩ := hR
  have h2 : ∀ i, dot (M.α i) (M.α i) = 2 := fun i => by rw [← hM i i, hG.diag i]; norm_num
  have hq : castF (playG G p E) = M.coord (M.reflW l E) := by
    rw [castF_playG, hp, playG_coord hM]
  have hq0 : ∀ j, playG G p E j ≤ 0 := fun j => by
    have := hμ j; rw [← hq] at this; simp only [castF] at this; exact_mod_cast this
  have ht : ∀ i, ((regG G p E i : ℤ) : ℚ) = regG G (M.coord l) E i := fun i => by
    rw [← hp, ← castF_regG]; rfl
  refine ⟨regG G p E, playG G p E, hq, ?_, ?_, ?_, fun w hw => ?_⟩
  · rw [regG_coord hM]; simp only [ht]
  · rw [normId hM h2]; simp only [ht, ← hp, castF]
  · have := Evict.pd_pre_word hG hpd hconn E p 0 ⟨[], ⟨trivial, hq0⟩, rfl⟩
    rwa [add_zero] at this
  · obtain ⟨h1, h2⟩ := Evict.pd_word_endpoint hG hpd hconn hq0 hw
    exact ⟨h1.symm, h2.symm⟩

/-- **Endpoint of a word, affine case** (negative level). -/
theorem endpoint_aff {d : J → ℤ} (hA : AffData G d) (hM : M.IsGram G)
    {p : J → ℤ} {l μ : Fin r → ℚ} (hp : castF p = M.coord l) (hlev : evG p d < 0) (hR : M.Reach l μ)
    (hμ : ∀ j, M.coord μ j ≤ 0) :
    ∃ t q : J → ℤ, castF q = M.coord μ ∧ l - μ = ∑ i, (t i : ℚ) • M.α i ∧
      dot (l - μ) (l - μ) = 2 * ∑ j, (p j : ℚ) * t j ∧ EndTot G p t ∧
      ∀ w, Sorted G p w → regG G p w = t ∧ playG G p w = q := by
  obtain ⟨E, rfl⟩ := hR
  have hG := hA.gcm
  have h2 : ∀ i, dot (M.α i) (M.α i) = 2 := fun i => by rw [← hM i i, hG.diag i]; norm_num
  have hq : castF (playG G p E) = M.coord (M.reflW l E) := by
    rw [castF_playG, hp, playG_coord hM]
  have hq0 : ∀ j, playG G p E j ≤ 0 := fun j => by
    have := hμ j; rw [← hq] at this; simp only [castF] at this; exact_mod_cast this
  have ht : ∀ i, ((regG G p E i : ℤ) : ℚ) = regG G (M.coord l) E i := fun i => by
    rw [← hp, ← castF_regG]; rfl
  have hend : EndTot G p (regG G p E) := by
    have := pre_word hA E p 0 hlev ⟨[], ⟨trivial, hq0⟩, rfl⟩
    rwa [add_zero] at this
  refine ⟨regG G p E, playG G p E, hq, ?_, ?_, hend, fun w hw => ?_⟩
  · rw [regG_coord hM]; simp only [ht]
  · rw [normId hM h2]; simp only [ht, ← hp, castF]
  · have h1 : regG G p w = regG G p E := endTot_unique hA hlev ⟨w, hw, rfl⟩ hend
    refine ⟨h1, ?_⟩
    rw [playG_eq_sub, playG_eq_sub, h1]

/-! ### Totals (Lemma 6.4) -/

/-- **Lemma 6.4(a)** in coordinates: with coweights `ω_j·α_i = δ_ij`, `t_j = ω_j·(l − μ)`. -/
lemma tot_pd {ω : J → Fin r → ℚ} (hω : ∀ i j, dot (ω j) (M.α i) = if i = j then 1 else 0)
    {t : J → ℤ} {v : Fin r → ℚ} (hv : v = ∑ i, (t i : ℚ) • M.α i) (j : J) : (t j : ℚ) = dot (ω j) v := by
  rw [hv, dot_sum_right]
  simp only [dot_smul_right, hω]
  simp

/-- **Lemma 6.4(b)** in coordinates: at the affine node `j₀` (`d j₀ = 1`, coweights `ω` of the finite part with
`ω j₀ = 0`, `ω_j·α_{j₀} = −d_j`), `t = w + t_{j₀} d` with `w_j = ω_j·(l − μ)` and
`t_{j₀} = (Σ_j p_j w_j − ½‖l − μ‖²)/L`, where `Σ_j d_j p_j = −L`, `L ≠ 0`. -/
lemma tot_aff {ω : J → Fin r → ℚ} {d : J → ℤ} {j₀ : J} (hd0 : d j₀ = 1) (hω0 : ω j₀ = 0)
    (hω : ∀ i j, i ≠ j₀ → j ≠ j₀ → dot (ω j) (M.α i) = if i = j then 1 else 0)
    (hωa : ∀ j, j ≠ j₀ → dot (ω j) (M.α j₀) = -d j)
    {t p : J → ℤ} {v : Fin r → ℚ} (hv : v = ∑ i, (t i : ℚ) • M.α i)
    (hn : dot v v = 2 * ∑ j, (p j : ℚ) * t j) {L : ℚ} (hL : L ≠ 0) (hlev : ∑ j, (d j : ℚ) * p j = -L) :
    (∀ j, (t j : ℚ) = dot (ω j) v + t j₀ * d j) ∧
      (t j₀ : ℚ) = (∑ j, (p j : ℚ) * dot (ω j) v - dot v v / 2) / L := by
  have hw : ∀ j, (t j : ℚ) = dot (ω j) v + t j₀ * d j := by
    intro j
    by_cases hj : j = j₀
    · subst hj; simp [hω0, dot, hd0]
    · rw [hv, dot_sum_right, ← add_sum_erase _ _ (mem_univ j₀)]
      simp only [dot_smul_right, hωa j hj]
      rw [sum_eq_single j]
      · rw [hω j j (by intro h; exact hj h) hj]; simp
      · intro b hb hbj
        rw [hω b j (ne_of_mem_erase hb) hj, if_neg hbj, mul_zero]
      · intro h; exact absurd (mem_erase.2 ⟨hj, mem_univ j⟩) h
  refine ⟨hw, ?_⟩
  have hsum : ∑ j, (p j : ℚ) * t j = ∑ j, (p j : ℚ) * dot (ω j) v - t j₀ * L := by
    have : ∑ j, (p j : ℚ) * t j = ∑ j, (p j : ℚ) * dot (ω j) v + t j₀ * ∑ j, (d j : ℚ) * p j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hw j]; ring
    rw [this, hlev]; ring
  rw [hn, hsum]
  field_simp
  ring

end Model

end QuiverMutation.SimpleDesc.EvictCoord
