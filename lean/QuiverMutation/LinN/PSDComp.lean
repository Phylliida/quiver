import QuiverMutation.LinN.RootCount
import QuiverMutation.UGStrategy

/-!
# Theorem N, Lemma 2.2 (tools): definite and semidefinite subsets, components, stutter plays

`docs/lean-ug/LINN-BLUEPRINT.md` §3. `A` is a symmetric GCM on a finite type `ι`; subsets are `Finset`s and
"definite on `D`" means on integer vectors supported in `D`.

* `PDon`, `PDon.mono`, `PDon.posDefZ` (the submatrix `subM A D` is positive definite).
* `pd_of_proper`: a vector vanishing somewhere on a connected positive semidefinite set `D` has `Q > 0` unless it
  is `0` (reduce-n-power §2: proper subsets of an affine component are positive definite), so `PDon A D'` for
  `D' ⊊ D` (`pdOn_of_ssubset`).
* Components `compOf A I σ`: reachability inside `I` through nonzero entries. `compOf_sub`, `compOf_closed` (no
  entries to the rest of `I`), `compOf_mono`, `compOf_eq` (members have the same component), `compOf_conn`
  (connected), `compOf_eq_of_sub` (a component of `F` inside `I ⊆ F` is a component of `I`).
* `stutter_play`: plays on a positive definite set interleaved with steps that do not move the pairings have at
  most `4r²` firings (Lemma 2.1).
-/

namespace QuiverMutation.LinN

open UGFinite Finset

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-- Positive definite on integer vectors supported in `D`. -/
def PDon (A : Matrix ι ι ℤ) (D : Finset ι) : Prop :=
  ∀ x : ι → ℤ, (∀ i, i ∉ D → x i = 0) → x ≠ 0 → 0 < Q A x x

lemma PDon.mono {D D' : Finset ι} (h : PDon A D) (hD : D' ⊆ D) : PDon A D' :=
  fun x hx hne => h x (fun i hi => hx i fun h' => hi (hD h')) hne

lemma PDon.psd {D : Finset ι} (h : PDon A D) : UGStrategy.PSDon A D := by
  intro x hx
  by_cases h0 : x = 0
  · subst h0; simp [Q]
  · exact (h x hx h0).le

/-- The submatrix on `D`. -/
def subM (A : Matrix ι ι ℤ) (D : Finset ι) : Matrix D D ℤ := fun a b => A a b

lemma gcm_subM (hA : GCM A) (D : Finset ι) : GCM (subM A D) :=
  ⟨fun i => hA.diag i, fun i j h => hA.off i j fun e => h (Subtype.ext e), fun i j => hA.symm i j⟩

/-- Extension by zero. -/
def extZ (D : Finset ι) (x : D → ℤ) : ι → ℤ := fun i => if h : i ∈ D then x ⟨i, h⟩ else 0

lemma sum_extZ (D : Finset ι) (f : ι → ℤ) (hf : ∀ i, i ∉ D → f i = 0) :
    ∑ i, f i = ∑ a : D, f a := by
  rw [← sum_subset (subset_univ D) (fun i _ hi => hf i hi), ← sum_coe_sort]

lemma Q_subM (D : Finset ι) (x : D → ℤ) : Q (subM A D) x x = Q A (extZ D x) (extZ D x) := by
  unfold Q
  rw [sum_extZ D _ (fun i hi => by simp [extZ, hi])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_extZ D _ (fun j hj => by simp [extZ, hj])]
  refine sum_congr rfl fun b _ => ?_
  simp [extZ, subM]

lemma PDon.posDefZ {D : Finset ι} (h : PDon A D) : PosDefZ (subM A D) := by
  intro x hx
  rw [Q_subM]
  refine h _ (fun i hi => by simp [extZ, hi]) fun h0 => hx ?_
  funext a
  have := congr_fun h0 a
  simpa [extZ] using this

/-! ### Proper subsets of connected semidefinite sets -/

lemma Q_abs_le' (hA : GCM A) (x : ι → ℤ) : Q A (fun i => |x i|) (fun i => |x i|) ≤ Q A x x := by
  unfold Q
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have : |x i| * |x i| = x i * x i := by rw [← abs_mul, abs_mul_self]
    have e : |x i| * A i i * |x i| = x i * A i i * x i := by
      rw [mul_comm (|x i|) (A i i), mul_assoc, this]; ring
    exact le_of_eq e
  · have h1 := hA.off i j hij
    have h2 : x i * x j ≤ |x i| * |x j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith

/-- On a semidefinite set, a vector of norm `0` is orthogonal to every vector supported there. -/
lemma Q_zero_of_psdOn (hA : GCM A) {D : Finset ι} (hpsd : UGStrategy.PSDon A D) {z : ι → ℤ}
    (hzD : ∀ i, i ∉ D → z i = 0) (hz : Q A z z = 0) {y : ι → ℤ} (hyD : ∀ i, i ∉ D → y i = 0) :
    Q A z y = 0 := by
  by_contra hne
  set t : ℤ := -(Q A y y + 1) * Q A z y
  have h := hpsd (t • z + y) (fun i hi => by simp [hzD i hi, hyD i hi])
  rw [Q_add_self hA, Q_smul_left, Q_smul_right, Q_smul_left, hz] at h
  have hy := hpsd y hyD
  have hsq : 0 < Q A z y * Q A z y := mul_self_pos.2 hne
  have : t * Q A z y = -(Q A y y + 1) * (Q A z y * Q A z y) := by simp only [t]; ring
  nlinarith

/-- **Proper subsets of a connected semidefinite set.** A nonzero vector supported in `D` and vanishing at some
point of `D` has positive norm. -/
theorem pd_of_proper (hA : GCM A) {D : Finset ι} (hc : Conn A D) (hpsd : UGStrategy.PSDon A D) {x : ι → ℤ}
    (hx : ∀ i, i ∉ D → x i = 0) (hz : ∃ d ∈ D, x d = 0) (hne : x ≠ 0) : 0 < Q A x x := by
  classical
  rcases (hpsd x hx).lt_or_eq with h | h
  · exact h
  exfalso
  set z : ι → ℤ := fun i => |x i| with hzdef
  have hzD : ∀ i, i ∉ D → z i = 0 := fun i hi => by simp [hzdef, hx i hi]
  have hz0 : Q A z z = 0 := le_antisymm (h ▸ Q_abs_le' hA x) (hpsd z hzD)
  have hrow : ∀ d ∈ D, ∑ j, A d j * z j = 0 := by
    intro d hd
    have := Q_zero_of_psdOn hA hpsd hzD hz0 (y := e d) (fun i hi => by
      simp only [e, Pi.single_apply]; split_ifs with h'; · exact absurd (h' ▸ hd) hi
      · rfl)
    rw [Q_symm hA, Q_e_left] at this
    exact this
  -- the zero set of `x` in `D` is all of `D`
  set V := D.filter (fun d => x d = 0)
  have hV : V = D := by
    by_contra hVD
    obtain ⟨d0, hd0, hd0z⟩ := hz
    obtain ⟨i, hiV, j, hjD, hjV, hij⟩ := hc V (filter_subset _ _) ⟨d0, mem_filter.2 ⟨hd0, hd0z⟩⟩ hVD
    obtain ⟨hiD, hiz⟩ := mem_filter.1 hiV
    have hterm : ∀ k, A i k * z k ≤ 0 := by
      intro k
      by_cases hk : k = i
      · subst hk; simp [hzdef, hiz]
      · exact mul_nonpos_of_nonpos_of_nonneg (hA.off i k (Ne.symm hk)) (abs_nonneg _)
    have hall := (sum_eq_zero_iff_of_nonpos fun k _ => hterm k).1 (hrow i hiD) j (mem_univ _)
    rcases mul_eq_zero.1 hall with h1 | h1
    · exact hij h1
    · exact hjV (mem_filter.2 ⟨hjD, abs_eq_zero.1 h1⟩)
  apply hne
  funext i
  by_cases hi : i ∈ D
  · rw [← hV] at hi; exact (mem_filter.1 hi).2
  · exact hx i hi

lemma pdOn_of_ssubset (hA : GCM A) {D D' : Finset ι} (hc : Conn A D) (hpsd : UGStrategy.PSDon A D)
    (hD : D' ⊆ D) (hne : D' ≠ D) : PDon A D' := by
  obtain ⟨d, hdD, hdD'⟩ : ∃ d ∈ D, d ∉ D' := by
    by_contra h; push Not at h; exact hne (Subset.antisymm hD h)
  intro x hx hx0
  exact pd_of_proper hA hc hpsd (fun i hi => hx i fun h' => hi (hD h')) ⟨d, hdD, hx d hdD'⟩ hx0

/-! ### Components -/

/-- Adjacency inside `I`. -/
def Rel (A : Matrix ι ι ℤ) (I : Finset ι) (a b : ι) : Prop := a ∈ I ∧ b ∈ I ∧ A a b ≠ 0

open Classical in
/-- The component of `σ` in `I`. -/
noncomputable def compOf (A : Matrix ι ι ℤ) (I : Finset ι) (σ : ι) : Finset ι :=
  I.filter fun τ => Relation.ReflTransGen (Rel A I) σ τ

lemma mem_compOf {I : Finset ι} {σ τ : ι} :
    τ ∈ compOf A I σ ↔ τ ∈ I ∧ Relation.ReflTransGen (Rel A I) σ τ := by
  classical
  unfold compOf; rw [mem_filter]

lemma compOf_sub (I : Finset ι) (σ : ι) : compOf A I σ ⊆ I := fun _ h => (mem_compOf.1 h).1

lemma self_mem_compOf {I : Finset ι} {σ : ι} (h : σ ∈ I) : σ ∈ compOf A I σ :=
  mem_compOf.2 ⟨h, Relation.ReflTransGen.refl⟩

lemma rel_symm (hA : GCM A) {I : Finset ι} {a b : ι} (h : Rel A I a b) : Rel A I b a :=
  ⟨h.2.1, h.1, by rw [hA.symm]; exact h.2.2⟩

lemma rtg_symm (hA : GCM A) {I : Finset ι} {a b : ι} (h : Relation.ReflTransGen (Rel A I) a b) :
    Relation.ReflTransGen (Rel A I) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (rel_symm hA hbc) ih

/-- No nonzero entry from a component to the rest of `I`. -/
lemma compOf_closed {I : Finset ι} {σ τ τ' : ι} (hτ : τ ∈ compOf A I σ) (hτ' : τ' ∈ I) (hA0 : A τ τ' ≠ 0) :
    τ' ∈ compOf A I σ := by
  obtain ⟨hτI, hp⟩ := mem_compOf.1 hτ
  exact mem_compOf.2 ⟨hτ', hp.tail ⟨hτI, hτ', hA0⟩⟩

lemma compOf_mono {I F : Finset ι} (hIF : I ⊆ F) (σ : ι) : compOf A I σ ⊆ compOf A F σ := by
  intro τ hτ
  obtain ⟨hτI, hp⟩ := mem_compOf.1 hτ
  refine mem_compOf.2 ⟨hIF hτI, ?_⟩
  exact Relation.ReflTransGen.mono (fun a b h => ⟨hIF h.1, hIF h.2.1, h.2.2⟩) hp

/-- Members of a component have that component. -/
lemma compOf_eq (hA : GCM A) {I : Finset ι} {σ τ : ι} (hτ : τ ∈ compOf A I σ) :
    compOf A I τ = compOf A I σ := by
  obtain ⟨-, hp⟩ := mem_compOf.1 hτ
  ext x
  simp only [mem_compOf]
  constructor
  · rintro ⟨hx, hq⟩; exact ⟨hx, hp.trans hq⟩
  · rintro ⟨hx, hq⟩; exact ⟨hx, (rtg_symm hA hp).trans hq⟩

/-- Components are connected. -/
lemma compOf_conn (hA : GCM A) {I : Finset ι} {σ : ι} : Conn A (compOf A I σ) := by
  classical
  intro V hV hVne hVD
  by_contra hno
  push Not at hno
  -- membership in `V` is constant along paths from `σ`
  have key : ∀ τ, Relation.ReflTransGen (Rel A I) σ τ → (τ ∈ V ↔ σ ∈ V) := by
    intro τ hp
    induction hp with
    | refl => exact Iff.rfl
    | @tail b c hb hbc ih =>
      have hbC : b ∈ compOf A I σ := mem_compOf.2 ⟨hbc.1, hb⟩
      have hcC : c ∈ compOf A I σ := mem_compOf.2 ⟨hbc.2.1, hb.tail hbc⟩
      rw [← ih]
      constructor
      · intro hc
        by_contra hb'
        exact (rel_symm hA hbc).2.2 (hno c hc b hbC hb')
      · intro hb'
        by_contra hc
        exact hbc.2.2 (hno b hb' c hcC hc)
  obtain ⟨v, hv⟩ := hVne
  have hσV : σ ∈ V := (key v (mem_compOf.1 (hV hv)).2).1 hv
  apply hVD
  refine Subset.antisymm hV fun τ hτ => (key τ (mem_compOf.1 hτ).2).2 hσV

/-- A component of `F` contained in `I ⊆ F` is the component of `I`. -/
lemma compOf_eq_of_sub {I F : Finset ι} (hIF : I ⊆ F) {σ : ι} (hD : compOf A F σ ⊆ I) :
    compOf A I σ = compOf A F σ := by
  refine Subset.antisymm (compOf_mono hIF σ) fun τ hτ => ?_
  obtain ⟨-, hp⟩ := mem_compOf.1 hτ
  have : ∀ x, Relation.ReflTransGen (Rel A F) σ x → x ∈ F → Relation.ReflTransGen (Rel A I) σ x := by
    intro x hpx
    induction hpx with
    | refl => intro _; exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      intro _
      have hbI : b ∈ I := hD (mem_compOf.2 ⟨hbc.1, hb⟩)
      have hcI : c ∈ I := hD (mem_compOf.2 ⟨hbc.2.1, hb.tail hbc⟩)
      exact (ih hbc.1).tail ⟨hbI, hcI, hbc.2.2⟩
  exact mem_compOf.2 ⟨hD hτ, this τ hp (mem_compOf.1 hτ).1⟩

/-! ### Stutter plays -/

/-- **Plays with stutters.** On a positive definite symmetric GCM of size `r`, a sequence whose steps either fire a
positive position or leave the pairings unchanged has at most `4r²` firing steps. -/
theorem stutter_play {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℤ} (hM : GCM M)
    (hpd : PosDefZ M) {P : ℕ → κ → ℤ} {a b : ℕ} (fires : ℕ → Option κ)
    (hstep : ∀ t, a ≤ t → t < b → ∀ σ, fires t = some σ → 0 < P t σ ∧ P (t + 1) = UGCharge.fire M (P t) σ)
    (hstut : ∀ t, a ≤ t → t < b → fires t = none → P (t + 1) = P t) :
    ((Ico a b).filter fun t => (fires t).isSome).card ≤ 4 * Fintype.card κ ^ 2 := by
  have key : ∀ t, a ≤ t → t ≤ b →
      N hM hpd (P t) + ((Ico a t).filter fun t => (fires t).isSome).card = N hM hpd (P a) := by
    intro t hat htb
    induction t, hat using Nat.le_induction with
    | base => simp
    | succ t hat ih =>
      have ih := ih (by omega)
      rw [Nat.Ico_succ_right_eq_insert_Ico hat, filter_insert]
      cases hf : fires t with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, if_false]
        rw [hstut t hat (by omega) hf]; exact ih
      | some σ =>
        obtain ⟨hpos, hP⟩ := hstep t hat (by omega) σ hf
        simp only [Option.isSome_some, if_true]
        rw [card_insert_of_notMem (by simp), hP]
        have := N_fire hM hpd (P t) hpos
        omega
  by_cases hab : a ≤ b
  · have := key b hab le_rfl
    have := N_le_sq hM hpd (P a)
    omega
  · rw [Ico_eq_empty (by omega)]; simp

end QuiverMutation.LinN
