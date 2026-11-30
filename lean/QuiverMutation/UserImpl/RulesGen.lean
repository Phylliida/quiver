import QuiverMutation.UserImpl.RulesProgram
import QuiverMutation.UserImpl.RuleInv
import QuiverMutation.UserImpl.RulesFlip

/-!
# A rule-parameterized program, and the prefix rules J, b and path shadow (WP1 and WP6)

`TERMINATION-LEAN-BLUEPRINT.md`.
* `loopBodyG U ψ cap mmax R`: the main loop with an arbitrary stopping rule `R` (checked after the cap, before
  the move), and its run predicate `AdjGRunsTo`.
  * `gen_sim`: it follows the original loop, or has returned `False` at a visited family where `R` holds.
  * `adjG_true` (YES soundness) and `adjG_iff_of_noFire` (same answers when `R` is silent on visited families).
* The prefix rules (`PROVER-INSIGHTS.md` R4.1, R5.1), on strict height-lower sets `S` of positions, with `v` the
  family on `S` in state order:
  * `JFires`: `J(v) ≤ 0`;
  * `BFires`: `b(v) < 0`;
  * `PSFires`: `|S| ≥ 2`, `b(v) ≥ 0` and `Σh² + w·Σ_{a<b} h_a h_b < J(v)` with `w = m(1+m)^{|S|-2}`,
    `m = ⌊√b⌋`.
* `silent_no_vanishing` (**WP6**): along an infinite run of linearly independent families with positive heights and
  `χ(γ,γ) = 1`, if J, b and path shadow never fire then the heights stay bounded away from `0` (`Z = ∅`).
-/

namespace QuiverMutation.UserImpl

open Matrix QuiverMutation.InfRun

variable {n : ℕ}

/-! ### The program with an arbitrary stopping rule -/

open Classical in
/-- One iteration of the main loop with the stopping rule `R`. -/
noncomputable def loopBodyG (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ)
    (R : (Fin n → Vec n) → Prop) : LoopState n → LoopState n
  | .run C =>
    if CapHit cap C then .done false
    else if R C then .done false
    else match adjStep U ψ C with
      | none => .done (adjFinal U C mmax)
      | some r => .run r.2
  | .done b => .done b

/-- The program with stopping rule `R` returns `b`. -/
def AdjGRunsTo (U : Mat n) (ψ : Fin n → ℝ) (cap : Option ℕ) (mmax : ℕ) (R : (Fin n → Vec n) → Prop)
    (b : Bool) : Prop :=
  ∃ k, (loopBodyG U ψ cap mmax R)^[k] (.run (initFamily ψ)) = .done b

section Gen

variable {U : Mat n} {ψ : Fin n → ℝ} {cap : Option ℕ} {mmax : ℕ} {R : (Fin n → Vec n) → Prop}

lemma gen_sim : ∀ k,
    (loopBodyG U ψ cap mmax R)^[k] (.run (initFamily ψ)) = (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) ∨
      ((loopBodyG U ψ cap mmax R)^[k] (.run (initFamily ψ)) = .done false ∧ ∃ C, Visited U ψ C ∧ R C)
  | 0 => Or.inl rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rcases gen_sim k with h | ⟨h, hC⟩
    · rw [h]
      cases h' : (loopBody U ψ cap mmax)^[k] (.run (initFamily ψ)) with
      | done b => exact Or.inl rfl
      | run C =>
        have hv := run_visited h'
        by_cases hc : CapHit cap C
        · left; simp only [loopBodyG, loopBody, if_pos hc]
        · by_cases hr : R C
          · right
            exact ⟨by simp only [loopBodyG, if_neg hc, if_pos hr], C, hv, hr⟩
          · left
            simp only [loopBodyG, loopBody, if_neg hc, if_neg hr]
            cases adjStep U ψ C <;> rfl
    · rw [h]; exact Or.inr ⟨rfl, hC⟩

/-- **YES soundness** for any stopping rule. -/
theorem adjG_true (h : AdjGRunsTo U ψ cap mmax R true) : AdjRunsTo U ψ cap mmax true := by
  obtain ⟨k, hk⟩ := h
  rcases gen_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) (R := R) k with h' | ⟨h', -⟩
  · exact ⟨k, h'.symm.trans hk⟩
  · rw [h'] at hk; cases hk

/-- **Same answers** when the rule never holds at a visited family. -/
theorem adjG_iff_of_noFire (hno : ∀ C, Visited U ψ C → ¬ R C) (b : Bool) :
    AdjGRunsTo U ψ cap mmax R b ↔ AdjRunsTo U ψ cap mmax b := by
  constructor
  · rintro ⟨k, hk⟩
    rcases gen_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) (R := R) k with h' | ⟨-, C, hv, hr⟩
    · exact ⟨k, h'.symm.trans hk⟩
    · exact absurd hr (hno C hv)
  · rintro ⟨k, hk⟩
    rcases gen_sim (U := U) (ψ := ψ) (cap := cap) (mmax := mmax) (R := R) k with h' | ⟨-, C, hv, hr⟩
    · exact ⟨k, h'.trans hk⟩
    · exact absurd hr (hno C hv)

end Gen

/-! ### The prefix rules -/

/-- `S` is a strict lower set of heights. -/
def HeightLower (ψ : Fin n → ℝ) (C : Fin n → Vec n) (S : Finset (Fin n)) : Prop :=
  ∀ a ∈ S, ∀ b ∉ S, ev ψ (C a) < ev ψ (C b)

/-- The path-shadow weight `w = m(1+m)^{k-2}`, `m = ⌊√b⌋`. -/
noncomputable def psW (b : ℝ) (k : ℕ) : ℝ :=
  (Nat.sqrt ⌊b⌋.toNat : ℝ) * (1 + (Nat.sqrt ⌊b⌋.toNat : ℝ)) ^ (k - 2)

lemma psW_nonneg (b : ℝ) (k : ℕ) : 0 ≤ psW b k := by unfold psW; positivity

/-- The path-shadow bound `Σh² + w Σ_{a<b} h_a h_b`. -/
noncomputable def psLhs (ψ : Fin n → ℝ) {k : ℕ} (v : Fin k → Vec n) (w : ℝ) : ℝ :=
  (∑ a, hts ψ v a ^ 2) + w * ∑ a, ∑ b, if a < b then hts ψ v a * hts ψ v b else 0

/-- Rule J. -/
def JFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ S : Finset (Fin n), HeightLower ψ C S ∧ S.Nonempty ∧ jval U ψ (subFam C S rfl) ≤ 0

/-- The `b < 0` clause. -/
def BFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ S : Finset (Fin n), HeightLower ψ C S ∧ bval U (subFam C S rfl) < 0

/-- Rule path shadow. -/
def PSFires (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  ∃ S : Finset (Fin n), HeightLower ψ C S ∧ 2 ≤ S.card ∧ 0 ≤ bval U (subFam C S rfl) ∧
    psLhs ψ (subFam C S rfl) (psW (bval U (subFam C S rfl)) S.card) < jval U ψ (subFam C S rfl)

/-! ### WP6: silent prefix rules exclude vanishing heights -/

/-- `J`, `b` and the path-shadow bound only depend on `S` and the family through `subFam`; transport along a
proof of `S.card = z`. -/
lemma subFam_cast (C : Fin n → Vec n) (S : Finset (Fin n)) {z : ℕ} (h : S.card = z) :
    HEq (subFam C S h) (subFam C S rfl) := by
  subst h; rfl

lemma jval_subFam_eq (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) (S : Finset (Fin n)) {z : ℕ}
    (h : S.card = z) : jval U ψ (subFam C S h) = jval U ψ (subFam C S rfl) := by
  subst h; rfl

lemma bval_subFam_eq (U : Mat n) (C : Fin n → Vec n) (S : Finset (Fin n)) {z : ℕ}
    (h : S.card = z) : bval U (subFam C S h) = bval U (subFam C S rfl) := by
  subst h; rfl

lemma psLhs_subFam_eq (ψ : Fin n → ℝ) (C : Fin n → Vec n) (S : Finset (Fin n)) {z : ℕ}
    (h : S.card = z) (w : ℝ) : psLhs ψ (subFam C S h) w = psLhs ψ (subFam C S rfl) w := by
  subst h; rfl

/-- A bound on the path-shadow quantity when all heights are in `(0, ε]`. -/
lemma psLhs_le {k : ℕ} (ψ : Fin n → ℝ) (v : Fin k → Vec n) {w ε : ℝ} (hw : 0 ≤ w)
    (hpos : ∀ a, 0 < hts ψ v a) (hε : ∀ a, hts ψ v a ≤ ε) :
    psLhs ψ v w ≤ (k + w * k ^ 2) * ε ^ 2 := by
  unfold psLhs
  have h1 : ∑ a, hts ψ v a ^ 2 ≤ k * ε ^ 2 := by
    calc ∑ a, hts ψ v a ^ 2 ≤ ∑ _a : Fin k, ε ^ 2 :=
          Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (hpos a).le (hε a) 2
      _ = k * ε ^ 2 := by simp
  have h2 : ∑ a, ∑ b, (if a < b then hts ψ v a * hts ψ v b else 0) ≤ (k : ℝ) ^ 2 * ε ^ 2 := by
    calc ∑ a, ∑ b, (if a < b then hts ψ v a * hts ψ v b else 0) ≤ ∑ _a : Fin k, ∑ _b : Fin k, ε ^ 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          split_ifs
          · rw [sq]; exact mul_le_mul (hε a) (hε b) (hpos b).le ((hpos a).le.trans (hε a))
          · positivity
      _ = (k : ℝ) ^ 2 * ε ^ 2 := by simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

/-- The single-vector `J`: with `χ(γ, γ) = 1`, `J = h²`. -/
lemma jval_single (U : Mat n) (ψ : Fin n → ℝ) (v : Fin 1 → Vec n) (h1 : bil U (v 0) (v 0) = 1) :
    jval U ψ v = hts ψ v 0 ^ 2 := by
  have hG : gramR U v = 1 := by
    ext a b
    fin_cases a; fin_cases b
    simp [gramR_apply, h1]
  unfold jval
  rw [hG, inv_one, one_mulVec]
  simp [dotProduct, sq]

/-- **WP6.** Along an infinite run with positive heights, linearly independent families and `χ(γ, γ) = 1`, if
the rules J, b and path shadow never fire then the heights stay bounded away from `0`. -/
theorem silent_no_vanishing {S : Mat n} {ψ : Fin n → ℝ} (U : Mat n) {Γ : ℕ → Fin n → Vec n}
    (hrun : IsRun S ψ Γ) (hpos : ∀ t k, 0 < ev ψ (Γ t k)) (hind : ∀ t, LinearIndependent ℤ (Γ t))
    (hdiag : ∀ t k, bil U (Γ t k) (Γ t k) = 1)
    (hsil : ∀ t, ¬ JFires U ψ (Γ t) ∧ ¬ BFires U ψ (Γ t) ∧ ¬ PSFires U ψ (Γ t)) :
    ∃ c : ℝ, 0 < c ∧ ∃ T, ∀ t, T ≤ t → ∀ k, c ≤ ev ψ (Γ t k) := by
  obtain ⟨z, c₀, T, hT, hc₀, hconst, hvan⟩ := run_jval_bval_const U hrun hpos hind
  -- the vanishing set is a strict lower set
  have hlower : ∀ t, T ≤ t → HeightLower ψ (Γ t) (Zset ψ (Γ t) c₀) := by
    intro t ht a ha b hb
    obtain ⟨-, hhalf, -⟩ := hconst t ht
    simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have := hhalf a ha; push Not at hb; linarith
  rcases Nat.eq_zero_or_pos z with hz | hz
  · -- no vanishing heights
    refine ⟨c₀, hc₀, T, fun t ht k => ?_⟩
    obtain ⟨htc, -, -⟩ := hconst t ht
    by_contra hlt; push Not at hlt
    have hk : k ∈ Zset ψ (Γ t) c₀ := by simp [Zset, hlt]
    rw [Finset.card_eq_zero.1 (htc.trans hz)] at hk
    exact absurd hk (Finset.notMem_empty k)
  exfalso
  -- `J` of the vanishing prefix is a positive constant `J₀`, and `b` a nonnegative constant `b₀`
  set J₀ := jval U ψ (subFam (Γ T) _ hT)
  set b₀ := bval U (subFam (Γ T) _ hT)
  have hJt : ∀ t, T ≤ t → jval U ψ (subFam (Γ t) (Zset ψ (Γ t) c₀) rfl) = J₀ := by
    intro t ht
    obtain ⟨htc, -, hJ, -⟩ := hconst t ht
    rw [← jval_subFam_eq U ψ (Γ t) _ htc]; exact hJ
  have hbt : ∀ t, T ≤ t → bval U (subFam (Γ t) (Zset ψ (Γ t) c₀) rfl) = b₀ := by
    intro t ht
    obtain ⟨htc, -, -, hb⟩ := hconst t ht
    rw [← bval_subFam_eq U (Γ t) _ htc]; exact hb
  have hne : ∀ t, T ≤ t → (Zset ψ (Γ t) c₀).Nonempty := fun t ht =>
    Finset.card_pos.1 (by rw [(hconst t ht).1]; exact hz)
  have hJ0 : 0 < J₀ := by
    have := (hsil T).1
    simp only [JFires, not_exists, not_and, not_le] at this
    rw [← hJt T le_rfl]; exact this _ (hlower T le_rfl) (hne T le_rfl)
  have hb0 : 0 ≤ b₀ := by
    have := (hsil T).2.1
    simp only [BFires, not_exists, not_and, not_lt] at this
    rw [← hbt T le_rfl]; exact this _ (hlower T le_rfl)
  -- heights on the vanishing prefix
  have hhts : ∀ t (a : Fin (Zset ψ (Γ t) c₀).card),
      hts ψ (subFam (Γ t) (Zset ψ (Γ t) c₀) rfl) a = ev ψ (Γ t ((Zset ψ (Γ t) c₀).orderEmbOfFin rfl a)) :=
    fun t a => hts_apply _ _ _
  have hmem : ∀ t (a : Fin (Zset ψ (Γ t) c₀).card),
      ev ψ (Γ t ((Zset ψ (Γ t) c₀).orderEmbOfFin rfl a)) < c₀ := by
    intro t a
    have := (Zset ψ (Γ t) c₀).orderEmbOfFin_mem rfl a
    simpa [Zset] using this
  rcases Nat.lt_or_ge z 2 with hz2 | hz2
  · -- one vanishing particle: `J = h² → 0`
    have hz1 : z = 1 := by omega
    obtain ⟨T', hT'⟩ := hvan (Real.sqrt (J₀ / 2)) (by positivity)
    set t := max T T'
    obtain ⟨htc, -, -⟩ := hconst t (le_max_left _ _)
    have hc1 : (Zset ψ (Γ t) c₀).card = 1 := htc.trans hz1
    set a0 : Fin (Zset ψ (Γ t) c₀).card := ⟨0, by omega⟩
    have hJeq : jval U ψ (subFam (Γ t) (Zset ψ (Γ t) c₀) hc1) =
        hts ψ (subFam (Γ t) (Zset ψ (Γ t) c₀) hc1) 0 ^ 2 :=
      jval_single U ψ _ (hdiag t _)
    have hJ := hJt t (le_max_left _ _)
    rw [← jval_subFam_eq U ψ (Γ t) _ hc1, hJeq, hts_apply] at hJ
    set k0 := (Zset ψ (Γ t) c₀).orderEmbOfFin hc1 0
    have hk0 : ev ψ (Γ t k0) < c₀ := by
      have := (Zset ψ (Γ t) c₀).orderEmbOfFin_mem hc1 0
      simp only [Zset, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    have hsmall := hT' t (le_max_right _ _) k0 hk0
    have hp := hpos t k0
    have : ev ψ (Γ t k0) ^ 2 < J₀ / 2 := by
      calc ev ψ (Γ t k0) ^ 2 < Real.sqrt (J₀ / 2) ^ 2 := pow_lt_pow_left₀ hsmall hp.le (by norm_num)
        _ = J₀ / 2 := Real.sq_sqrt (by positivity)
    simp only [subFam] at hJ
    linarith
  · -- at least two: path shadow's bound tends to `0` but stays `≥ J₀`
    set w := psW b₀ z
    have hw : 0 ≤ w := psW_nonneg _ _
    set K : ℝ := z + w * z ^ 2
    have hK : 0 < K := by positivity
    obtain ⟨T', hT'⟩ := hvan (Real.sqrt (J₀ / (2 * K))) (by positivity)
    set t := max T T'
    obtain ⟨htc, -, -⟩ := hconst t (le_max_left _ _)
    have hsilPS := (hsil t).2.2
    simp only [PSFires, not_exists, not_and, not_lt] at hsilPS
    have h1 := hsilPS _ (hlower t (le_max_left _ _)) (by rw [htc]; exact hz2)
      (by rw [hbt t (le_max_left _ _)]; exact hb0)
    rw [hbt t (le_max_left _ _), hJt t (le_max_left _ _),
      show psW b₀ (Zset ψ (Γ t) c₀).card = w by rw [htc]] at h1
    -- bound the left side
    set ε := Real.sqrt (J₀ / (2 * K))
    have hbound := psLhs_le ψ (subFam (Γ t) (Zset ψ (Γ t) c₀) rfl) (w := w) (ε := ε) hw
      (fun a => by rw [hhts]; exact hpos t _)
      (fun a => by rw [hhts]; exact (hT' t (le_max_right _ _) _ (hmem t a)).le)
    have hcardR : ((Zset ψ (Γ t) c₀).card : ℝ) = z := by exact_mod_cast htc
    rw [hcardR] at hbound
    have hε2 : ε ^ 2 = J₀ / (2 * K) := Real.sq_sqrt (by positivity)
    rw [hε2] at hbound
    have : (K : ℝ) * (J₀ / (2 * K)) = J₀ / 2 := by field_simp
    nlinarith

/-! ### The full rule set -/

/-- All stopping rules: R1, Tri, Pair (`RuleFires`), Flip, J, the `b < 0` clause and path shadow. -/
def AllRules (U : Mat n) (ψ : Fin n → ℝ) (C : Fin n → Vec n) : Prop :=
  RuleFires U ψ C ∨ FlipFires U ψ C ∨ JFires U ψ C ∨ BFires U ψ C ∨ PSFires U ψ C

/-- **YES soundness of the full program.** -/
theorem allRules_true {U : Mat n} {ψ : Fin n → ℝ} {cap : Option ℕ} {mmax : ℕ}
    (h : AdjGRunsTo U ψ cap mmax (AllRules U ψ) true) : AdjRunsTo U ψ cap mmax true :=
  adjG_true h

/-- **Soundness of the full rule set at a run ending obtuse**, given the soundness of the prefix rules (WP4,
from the obtuse shadow): no rule fires at a visited family of a run that ends at an obtuse visited family with
positive heights. -/
theorem allRules_contra {U : Mat n} (hU : IsUnitri U) {ψ : Fin n → ℝ} {C CT : Fin n → Vec n}
    (hv : Visited U ψ C) (hr : AllRules U ψ C) (hvT : Visited U ψ CT)
    (hgT : IsUnitri (QuiverMutation.AdjDescent.gram U CT))
    (hobT : ∀ a b, a < b → bil U (CT a) (CT b) ≤ 0) (hposT : ∀ a, 0 < ev ψ (CT a))
    (hprefix : ¬ JFires U ψ C ∧ ¬ BFires U ψ C ∧ ¬ PSFires U ψ C) : False := by
  rcases hr with h | h | h | h | h
  · exact ruleFires_contra hU hv h hvT hgT hobT hposT
  · exact flipFires_contra hU hv h hvT hgT hobT hposT
  · exact hprefix.1 h
  · exact hprefix.2.1 h
  · exact hprefix.2.2 h

end QuiverMutation.UserImpl
