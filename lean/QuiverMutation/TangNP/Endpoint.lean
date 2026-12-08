import QuiverMutation.TangNP.Tracked
import QuiverMutation.TangNP.PingPong

/-!
# The NO direction, generically (Tang §9)

Tang (hexagon:2611.00163), §9, "The exact cover condition", last two paragraphs: a successful word has a
representative made of an odd number of wrapped traversals; after cancelling equal consecutive
traversals, the first letter `S` has a nonzero defect on some constraint row unless `S` is an exact
cover, and the ping-pong sends that row outside the box, whereas at a permitted endpoint all normalized
defects are in `[-K, K]`.

* `reach_defect`: along `Reach`, every row's defect vector is `ε · L_w` of the initial one, `w` a word of
  `K`-subsets of length parity given by `ε`.
* `endpoint_shape`: a tracked state whose principal part is that of the target is the base of the second
  cube, `-MA ∅ ρ δ` with `Reach (-1) ρ`.
* **`no_direction`**: under the hypotheses on the initial and target row data (defects `λ ξ_r` in the box,
  target defects negated, and "all defects vanish at `S` ⇒ exact cover"), a word on the principal
  vertices from the source to a class-preserving relabelling of the target forces the cover.
-/

namespace TangNP

open QuiverMutation Matrix Tang

variable {m : ℕ} {D : Type*} [DecidableEq D]

/-- The defect vector of row data. -/
def dvec (h : ℤ) (ρ : RD m) : Finset (Fin m) → ℤ := fun R => ell h R ρ

/-- Equality on `K`-subsets. -/
def EqK (K : ℕ) (x y : Finset (Fin m) → ℤ) : Prop := ∀ R : Finset (Fin m), R.card = K → x R = y R

lemma Lmap_eqK {h : ℤ} {K : ℕ} {S : Finset (Fin m)} (hS : S.card = K) {x y : Finset (Fin m) → ℤ}
    (hxy : EqK K x y) : EqK K (Lmap h K S x) (Lmap h K S y) := by
  intro R hR
  simp only [Lmap, hxy R hR, hxy S hS]

lemma LW_eqK {h : ℤ} {K : ℕ} :
    ∀ (w : List (Finset (Fin m))), (∀ S ∈ w, S.card = K) → ∀ {x y : Finset (Fin m) → ℤ},
      EqK K x y → EqK K (LW h K w x) (LW h K w y)
  | [], _, _, _, hxy => hxy
  | S :: w, hw, x, y, hxy => by
    simp only [LW_cons]
    exact LW_eqK w (fun T hT => hw T (by simp [hT])) (Lmap_eqK (hw S (by simp)) hxy)

lemma Lmap_smul (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (c : ℤ) (x : Finset (Fin m) → ℤ) :
    Lmap h K S (c • x) = c • Lmap h K S x := by
  funext R; simp only [Lmap, Pi.smul_apply, smul_eq_mul]; ring

lemma LW_smul (h : ℤ) (K : ℕ) : ∀ (w : List (Finset (Fin m))) (c : ℤ) (x : Finset (Fin m) → ℤ),
    LW h K w (c • x) = c • LW h K w x
  | [], _, _ => rfl
  | S :: w, c, x => by simp only [LW_cons, Lmap_smul, LW_smul h K w]

/-- **Defects along `Reach`** (Tang's formula iterated). -/
theorem reach_defect {h : ℤ} {K : ℕ} {ρ₀ : D → RD m} {ε : ℤ} {ρ : D → RD m}
    (hR : Reach h K ρ₀ ε ρ) : ∃ w : List (Finset (Fin m)), (∀ S ∈ w, S.card = K) ∧
      ((ε = 1 ∧ w.length % 2 = 0) ∨ (ε = -1 ∧ w.length % 2 = 1)) ∧
      ∀ r, EqK K (dvec h (ρ r)) (ε • LW h K w (dvec h (ρ₀ r))) := by
  induction hR with
  | base => exact ⟨[], by simp, Or.inl ⟨rfl, rfl⟩, fun r R _ => by simp⟩
  | @step ε ρ S hS _ ih =>
    obtain ⟨w, hw, hpar, hdef⟩ := ih
    refine ⟨w ++ [S], ?_, ?_, ?_⟩
    · intro T hT; simp at hT; rcases hT with hT | rfl; exacts [hw T hT, hS]
    · rcases hpar with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
      · right; refine ⟨rfl, ?_⟩; simp; omega
      · left; refine ⟨by norm_num, ?_⟩; simp; omega
    · intro r R hRK
      simp only [dvec, LW_append, LW_cons, LW_nil, Pi.smul_apply, smul_eq_mul]
      rw [ell_Psi h hRK hS]
      have h1 := hdef r R hRK
      have h2 := hdef r S hS
      simp only [dvec, Pi.smul_apply, smul_eq_mul] at h1 h2
      rw [h1, h2]
      simp only [Lmap]; ring

/-- A tracked state with the principal part of the target is the second cube's base. -/
theorem endpoint_shape {h : ℤ} (hh : 1 ≤ h) {K : ℕ} (hK : 1 ≤ K) (hKm : 2 * K + 1 ≤ m)
    {ρ₀ : D → RD m} {E : Matrix (Old m D) (Old m D) ℤ} (hE : Tr h K ρ₀ E)
    (hP : princ E = -PA h K ∅) :
    ∃ (ρ : D → RD m) (δ : Matrix D D ℤ), Reach h K ρ₀ (-1) ρ ∧ E = -MA h K ∅ ρ δ := by
  -- the control-cube case
  have hcase : ∀ (ε : ℤ) (ρ : D → RD m) (δ : Matrix D D ℤ) (S : Finset (Fin m)),
      Reach h K ρ₀ ε ρ → E = ε • MA h K S ρ δ →
      ∃ (ρ : D → RD m) (δ : Matrix D D ℤ), Reach h K ρ₀ (-1) ρ ∧ E = -MA h K ∅ ρ δ := by
    intro ε ρ δ S hR hEq
    have hε := hR.sign
    have hPA : ε • PA h K S = -PA h K ∅ := by rw [← hP, hEq, princ_smul, princ_MA]
    have hq : ∀ i, ε * sg S i = 1 := by
      intro i
      have := congrFun (congrFun hPA (Sum.inl i)) (Sum.inr none)
      simp only [Matrix.smul_apply, Matrix.neg_apply, PA, oe, smul_eq_mul] at this
      have hsg : sg (∅ : Finset (Fin m)) i = -1 := by simp [sg]
      rw [hsg] at this
      have h2 : (2 * h) * (ε * sg S i - 1) = 0 := by linear_combination (-1 : ℤ) * this
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · linarith
    rcases hε with rfl | rfl
    · -- all controls mutated: wrong clone-to-`q` weight
      exfalso
      have hS : S = Finset.univ := by
        ext i; have := hq i; simp only [sg, one_mul] at this; split_ifs at this with hi <;> simp_all
      have := congrFun (congrFun hPA (Sum.inr (some 0))) (Sum.inr none)
      simp only [Matrix.smul_apply, Matrix.neg_apply, PA, ooA, smul_eq_mul, one_mul, hS,
        Finset.card_univ, Fintype.card_fin, Finset.card_empty, Nat.cast_zero, sub_zero] at this
      have h2 : (0 : ℤ) < h ^ 2 := by positivity
      have h3 : (2 * h ^ 2) * ((m : ℤ) - 2 * K) = 0 := by linear_combination this
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · omega
    · have hS : S = ∅ := by
        ext i; have := hq i; simp only [sg] at this; split_ifs at this with hi <;> simp_all
      subst hS
      exact ⟨ρ, δ, hR, by rw [hEq]; simp⟩
  obtain ⟨ε, ρ, δ, S, hR, hEq | ⟨T, hS, hEq⟩⟩ := hE
  · exact hcase ε ρ δ S hR hEq
  · have hε := hR.sign
    -- the cross-control weight vanishes, so `T` is a corner
    obtain ⟨a, ha⟩ := exists_mem (by omega : 0 < S.card)
    obtain ⟨b, hb⟩ := exists_not_mem (by omega : S.card < m)
    have hw : wt h T = 0 := by
      have := congrFun (congrFun hP (Sum.inl a)) (Sum.inl b)
      rw [hEq, princ_smul, princ_MAO] at this
      simp [PAout, PA, chi, ha, hb] at this
      rcases hε with rfl | rfl <;> simpa using this
    rw [wt_eq] at hw
    have hT : nT T = 0 := by
      rcases mul_eq_zero.1 hw with h1 | h1
      · have : h = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h1
        linarith
      · exact h1
    rcases nT_eq_zero T hT with rfl | rfl
    · exact hcase ε ρ δ S hR (by rw [hEq, MAO_empty h hS])
    · refine hcase (-ε) _ (-δ) S (Reach.step S hS hR) ?_
      rw [hEq, MAO_univ (by linarith) hS, smul_neg, neg_smul]

lemma MA_skew (h : ℤ) (K : ℕ) (S : Finset (Fin m)) (ρ : D → RD m) {δ : Matrix D D ℤ}
    (hδ : GIsSkew δ) : GIsSkew (MA h K S ρ δ) := by
  intro x y
  rcases x with x | r <;> rcases y with y | r'
  · exact PA_skew h K S x y
  · simp [MA]
  · simp [MA]
  · exact hδ r r'

/-- A relabelling that preserves the vertex classes (controls, clones, `q`, data). -/
structure ClassPres (τ : Equiv.Perm (Old m D)) : Prop where
  ctrl : ∀ i, ∃ i', τ (Sum.inl (Sum.inl i)) = Sum.inl (Sum.inl i')
  clone : ∀ j, ∃ j', τ (Sum.inl (Sum.inr (some j))) = Sum.inl (Sum.inr (some j'))
  q : τ (Sum.inl (Sum.inr none)) = Sum.inl (Sum.inr none)
  data : ∀ r, ∃ r', τ (Sum.inr r) = Sum.inr r'

/-- The class of a principal vertex: control, clone, or `q`. -/
def kd : V m → Fin 3
  | Sum.inl _ => 0
  | Sum.inr (some _) => 1
  | Sum.inr none => 2

lemma PA_empty_kind (h : ℤ) (K : ℕ) {x x' y y' : V m} (hx : kd x = kd x') (hy : kd y = kd y') :
    PA h K ∅ x y = PA h K ∅ x' y' := by
  rcases x with i | _ | j <;> rcases x' with i' | _ | j' <;> rcases y with k | _ | l <;>
    rcases y' with k' | _ | l' <;> simp [kd] at hx hy <;> simp [PA, ooA, oe, sg]

lemma ClassPres.V {τ : Equiv.Perm (Old m D)} (hτ : ClassPres τ) (x : V m) :
    ∃ x', τ (Sum.inl x) = Sum.inl x' ∧ kd x' = kd x := by
  rcases x with i | _ | j
  · obtain ⟨a, ha⟩ := hτ.ctrl i; exact ⟨Sum.inl a, ha, rfl⟩
  · exact ⟨Sum.inr none, hτ.q, rfl⟩
  · obtain ⟨a, ha⟩ := hτ.clone j; exact ⟨Sum.inr (some a), ha, rfl⟩

lemma princ_grelabel_PA {τ : Equiv.Perm (Old m D)} (hτ : ClassPres τ) (h : ℤ) (K : ℕ)
    (ρ : D → RD m) (δ : Matrix D D ℤ) :
    princ (grelabel τ (-MA h K ∅ ρ δ)) = -PA h K ∅ := by
  ext x y
  simp only [princ, grelabel, Matrix.submatrix_apply, Matrix.neg_apply]
  obtain ⟨x', hx', kx⟩ := hτ.V x
  obtain ⟨y', hy', ky⟩ := hτ.V y
  rw [hx', hy']
  exact congrArg Neg.neg (PA_empty_kind h K kx ky)

/-- **The NO direction** (Tang §9), generic in the data. -/
theorem no_direction {h : ℤ} (hh : 3 ≤ h) {K : ℕ} (hK : 1 ≤ K) (hKm : 2 * K + 1 ≤ m)
    (hc : (2 : ℤ) * K + 2 ≤ 4 * h ^ 2 - 2) {ρ₀ ρY : D → RD m} {lam : ℤ} (hlam : lam ≠ 0)
    {ξ : D → Finset (Fin m) → ℤ} (hξ0 : ∀ r, EqK K (dvec h (ρ₀ r)) (lam • ξ r))
    (hξbox : ∀ r R, R.card = K → |ξ r R| ≤ K)
    (hY : ∀ r, EqK K (dvec h (ρY r)) (-dvec h (ρ₀ r)))
    {Cover : Prop} (hcov : ∀ S : Finset (Fin m), S.card = K → (∀ r, ξ r S = 0) → Cover)
    {τ : Equiv.Perm (Old m D)} (hτ : ClassPres τ) (w : List (V m))
    (hrun : run (MA h K ∅ ρ₀ 0) w = grelabel τ (-MA h K ∅ ρY 0)) : Cover := by
  set E := grelabel τ (-MA h K ∅ ρY 0) with hEdef
  have hPE : princ E = -PA h K ∅ := princ_grelabel_PA hτ h K ρY 0
  have hnb : ¬ Big h (princ E) := by
    rw [hPE, show -PA h K ∅ = (-1 : ℤ) • PA h K ∅ by simp, big_smul h (Or.inr rfl)]
    exact not_big_PA h (by linarith) K ∅
  have htr0 : Tr h K ρ₀ (MA h K ∅ ρ₀ 0) := ⟨1, ρ₀, 0, ∅, Reach.base, Or.inl (by simp)⟩
  have hsk0 : GIsSkew (MA h K ∅ ρ₀ 0) := MA_skew h K ∅ ρ₀ (fun _ _ => by simp)
  have htrE := tracked_closed hh hK (by omega) hnb w.length w _ le_rfl htr0 hsk0 hrun
  obtain ⟨ρ, δ, hR, hEq⟩ := endpoint_shape (by linarith) hK hKm htrE hPE
  -- the rows of the endpoint are permuted target rows
  choose πc hπc using hτ.ctrl
  choose πd hπd using hτ.data
  obtain ⟨j₀, hj₀⟩ := hτ.clone 0
  have hπinj : Function.Injective πc := by
    intro i i' he
    have : τ (Sum.inl (Sum.inl i)) = τ (Sum.inl (Sum.inl i')) := by rw [hπc, hπc, he]
    simpa using τ.injective this
  have hrow : ∀ r (x : V m), E (Sum.inr r) (Sum.inl x) = -rowA h ∅ (ρ r) x := by
    intro r x; rw [hEq]; rfl
  have hU : ∀ r i, (ρ r).U i = (ρY (πd r)).U (πc i) := by
    intro r i
    have := hrow r (Sum.inl i)
    rw [hEdef] at this
    simp only [grelabel, Matrix.submatrix_apply, Matrix.neg_apply, hπd, hπc] at this
    simp [MA, rowA, sg] at this; linarith
  have hcc : ∀ r, (ρ r).c = (ρY (πd r)).c := by
    intro r
    have := hrow r (Sum.inr (some 0))
    rw [hEdef] at this
    simp only [grelabel, Matrix.submatrix_apply, Matrix.neg_apply, hπd, hj₀] at this
    simp [MA, rowA, zA, cS] at this; linarith
  have hdd : ∀ r, (ρ r).d = (ρY (πd r)).d := by
    intro r
    have := hrow r (Sum.inr none)
    rw [hEdef] at this
    simp only [grelabel, Matrix.submatrix_apply, Matrix.neg_apply, hπd, hτ.q] at this
    simp [MA, rowA, zA, QS] at this; linarith
  set πe : Fin m ↪ Fin m := ⟨πc, hπinj⟩
  have hdv : ∀ r R, dvec h (ρ r) R = dvec h (ρY (πd r)) (R.map πe) := by
    intro r R
    simp only [dvec, ell, hcc, hdd, hU, Finset.sum_map]
    rfl
  -- defects along the successful word
  obtain ⟨w₁, hw₁, hpar, hdef⟩ := reach_defect hR
  have hodd : w₁.length % 2 = 1 := by
    rcases hpar with ⟨h1, _⟩ | ⟨_, h2⟩
    · norm_num at h1
    · exact h2
  have hbox : ∀ r R, R.card = K → |LW h K w₁ (ξ r) R| ≤ K := by
    intro r R hR
    have e1 := hdef r R hR
    have e2 := LW_eqK (h := h) w₁ hw₁ (hξ0 r) R hR
    rw [LW_smul] at e2
    have hRe : (R.map πe).card = K := by rw [Finset.card_map]; exact hR
    have e3 : dvec h (ρ r) R = -(lam * ξ (πd r) (R.map πe)) := by
      rw [hdv, hY _ _ hRe, Pi.neg_apply, hξ0 _ _ hRe]; rfl
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [e2, e3] at e1
    have : LW h K w₁ (ξ r) R = ξ (πd r) (R.map πe) := by
      have : lam * (LW h K w₁ (ξ r) R - ξ (πd r) (R.map πe)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 hlam
      · linarith
    rw [this]; exact hξbox _ _ hRe
  obtain ⟨w₂, hred, hpar₂, hw₂, hLW⟩ := reduce_word h K w₁.length w₁ le_rfl hw₁
  rcases w₂ with _ | ⟨S₁, w₃⟩
  · simp at hpar₂; omega
  by_contra hncov
  have : ¬ ∀ r, ξ r S₁ = 0 := fun hall => hncov (hcov S₁ (hw₂ S₁ (by simp)) hall)
  push Not at this
  obtain ⟨r, hr⟩ := this
  obtain ⟨R, hR, hgt⟩ := pingpong hK (by omega) hc (fun R hR => hξbox r R hR) S₁ w₃
    (hw₂ S₁ (by simp)) (fun T hT => hw₂ T (by simp [hT])) hred hr
  rw [hLW] at hgt
  linarith [hbox r R hR]

end TangNP
