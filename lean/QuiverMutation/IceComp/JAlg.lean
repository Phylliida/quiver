import QuiverMutation.IceComp.JNF
import QuiverMutation.IceComp.Rel

/-!
# The word problem of `J` relative to `WP(G)` (`ICEC-PROOF.md` Lemma 8.2)

`J = F / K`, `K = ⟨⟨R_J⟩⟩`. A word is processed letter by letter keeping a reduced alternating form
`g₀ s_{d₁} g₁ ⋯ s_{d_l} g_l` as a stack (`B₀`-syllables represented by a `G`-word and a vector); every letter
costs one `WP(G)` query (is the top syllable in `⟨d⟩`?), the end one more (is `g₀ = 1`?).
Correctness: `valA` (the value in `J`) follows the input (`valA_jstep`), reducedness is kept, and a reduced
nonempty stack is never trivial in `J` (`JNF.Wp_len` through `ρ̄₂ : J → Perm Ξ`).
-/

namespace IceComp

open QuiverMutation Tang

variable {k : ℕ} (R : List (WordProblem.Word k))

/-- `K = ⟨⟨R_J⟩⟩`. -/
abbrev KJ : Subgroup (FreeGroup (Ltr k)) := Subgroup.normalClosure (RJset R)

/-- `J = F / K`. -/
abbrev JQ := FreeGroup (Ltr k) ⧸ KJ R

/-- The quotient map `F → J`. -/
def mkJ (g : FreeGroup (Ltr k)) : JQ R := QuotientGroup.mk g

lemma mkJ_mul (g h : FreeGroup (Ltr k)) : mkJ R (g * h) = mkJ R g * mkJ R h := rfl

lemma mkJ_inv (g : FreeGroup (Ltr k)) : mkJ R g⁻¹ = (mkJ R g)⁻¹ := rfl

lemma mkJ_eq_one_iff (g : FreeGroup (Ltr k)) : mkJ R g = 1 ↔ g ∈ KJ R := QuotientGroup.eq_one_iff g

lemma mkJ_RJ {r : LW k} (hr : r ∈ RJ R) : mkJ R (FreeGroup.mk r) = 1 :=
  (mkJ_eq_one_iff R _).2 (Subgroup.subset_normalClosure ⟨r, hr, rfl⟩)

/-- A letter in `J`. -/
def sJ (q : Ltr k) : JQ R := mkJ R (FreeGroup.of q)

lemma sJ_sq (q : Ltr k) : sJ R q * sJ R q = 1 := by
  have h := mkJ_RJ R (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨q, mem_allL q, rfl⟩)))
  rw [mk_cons] at h
  exact h

lemma sJ_inv (q : Ltr k) : (sJ R q)⁻¹ = sJ R q := inv_eq_of_mul_eq_one_right (sJ_sq R q)

/-- `d ∈ J`. -/
def DJ (d : DI k) : JQ R := mkJ R (FreeGroup.mk (dw d))

lemma DJ_eq (d : DI k) : DJ R d = sJ R (d, false) * sJ R (d, true) := by
  rw [DJ, dw, mk_cons]; rfl

/-- `d_ω`. -/
def xJ (ω : Fin (k + 2)) : JQ R := DJ R (Sum.inl ω)

lemma xJ_comm (ω : Fin (k + 2)) (d : DI k) : Commute (xJ R ω) (DJ R d) := by
  have h := mkJ_RJ R (r := commA (dw (Sum.inl ω)) (dw d)) (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨ω, List.mem_finRange _, List.mem_map.2 ⟨d, mem_allD d, rfl⟩⟩)))
  rw [mk_commA, mkJ_mul, mkJ_mul, mkJ_mul, mkJ_inv, mkJ_inv] at h
  have : xJ R ω * DJ R d * (xJ R ω)⁻¹ * (DJ R d)⁻¹ = 1 := h
  show xJ R ω * DJ R d = DJ R d * xJ R ω
  calc xJ R ω * DJ R d = (xJ R ω * DJ R d * (xJ R ω)⁻¹ * (DJ R d)⁻¹) * (DJ R d * xJ R ω) := by group
    _ = DJ R d * xJ R ω := by rw [this, one_mul]

/-- `ι : G → J`. -/
noncomputable def iJ : GP R →* JQ R :=
  QuotientGroup.lift (Subgroup.normalClosure (WordProblem.relSet R)) ((QuotientGroup.mk' (KJ R)).comp (iota k))
    (by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨r, hr, rfl⟩
      show QuotientGroup.mk (iota k (FreeGroup.mk r)) = (1 : JQ R)
      rw [← mk_subst]
      exact mkJ_RJ R (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩)))

/-- `G`-words in `G`. -/
def mkG (u : WordProblem.Word k) : GP R := QuotientGroup.mk (FreeGroup.mk u)

lemma iJ_mkG (u : WordProblem.Word k) : iJ R (mkG R u) = mkJ R (FreeGroup.mk (subst u)) := by
  rw [mk_subst]; rfl

lemma iJ_of (i : Fin k) : iJ R (QuotientGroup.mk (FreeGroup.of i)) = DJ R (Sum.inr i) * (xJ R (i.addNat 2))⁻¹ := by
  show mkJ R (iota k (FreeGroup.of i)) = _
  rw [iota, FreeGroup.lift_apply_of, alw, mk_append, mk_invA, mkJ_mul, mkJ_inv]; rfl

lemma xJ_comm_iJ (ω : Fin (k + 2)) (g : GP R) : Commute (xJ R ω) (iJ R g) := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  induction f using FreeGroup.induction_on with
  | C1 => rw [QuotientGroup.mk_one, map_one]; exact Commute.one_right _
  | of i =>
    rw [iJ_of]
    exact (xJ_comm R ω _).mul_right (xJ_comm R ω (Sum.inl (i.addNat 2))).inv_right
  | inv_of i ih => rw [QuotientGroup.mk_inv, map_inv]; exact ih.inv_right
  | mul x y hx hy => rw [QuotientGroup.mk_mul, map_mul]; exact hx.mul_right hy

/-- `∏_ω d_ω^{v_ω}`. -/
def DVJ (v : Fin (k + 2) → ℤ) : JQ R := ((List.finRange (k + 2)).map fun ω => xJ R ω ^ v ω).prod

lemma commute_prod {M : Type*} [Monoid M] {x : M} : ∀ l : List M, (∀ y ∈ l, Commute x y) → Commute x l.prod
  | [], _ => Commute.one_right _
  | y :: l, h => by
    rw [List.prod_cons]
    exact (h y (by simp)).mul_right (commute_prod l fun z hz => h z (by simp [hz]))

lemma DVJ_comm_xJ (v : Fin (k + 2) → ℤ) (ω : Fin (k + 2)) : Commute (xJ R ω) (DVJ R v) :=
  commute_prod _ fun y hy => by
    obtain ⟨ω', -, rfl⟩ := List.mem_map.1 hy
    exact (xJ_comm R ω (Sum.inl ω')).zpow_right _

lemma DVJ_comm (v : Fin (k + 2) → ℤ) (y : JQ R) (hy : ∀ ω, Commute (xJ R ω) y) : Commute (DVJ R v) y := by
  refine (commute_prod _ fun z hz => ?_).symm
  obtain ⟨ω', -, rfl⟩ := List.mem_map.1 hz
  exact ((hy ω').zpow_left _).symm

lemma DVJ_add (v v' : Fin (k + 2) → ℤ) : DVJ R (v + v') = DVJ R v * DVJ R v' := by
  unfold DVJ
  induction (List.finRange (k + 2)) with
  | nil => simp
  | cons ω l ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.prod_cons, ih,
      Pi.add_apply, zpow_add]
    have hc : Commute (xJ R ω ^ v' ω) (l.map fun ω => xJ R ω ^ v ω).prod :=
      (commute_prod _ fun y hy => by
        obtain ⟨ω', -, rfl⟩ := List.mem_map.1 hy
        exact ((xJ_comm R ω (Sum.inl ω')).zpow_right _)).zpow_left _
    simp only [mul_assoc]
    congr 1
    exact hc.left_comm _

lemma DVJ_zero : DVJ R 0 = 1 := by
  unfold DVJ; simp

lemma DVJ_single (ω : Fin (k + 2)) (m : ℤ) : DVJ R (m • Pi.single ω (1 : ℤ)) = xJ R ω ^ m := by
  have key : ∀ l : List (Fin (k + 2)), (l.map fun ω' => xJ R ω' ^ ((m • Pi.single ω (1 : ℤ) : Fin (k + 2) → ℤ) ω')).prod =
      xJ R ω ^ (m * (l.count ω : ℤ)) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.count_cons]
      by_cases h : a = ω
      · subst h; simp [← zpow_add]; ring_nf
      · have : (m • Pi.single ω (1 : ℤ) : Fin (k + 2) → ℤ) a = 0 := by simp [Pi.single_apply, h]
        rw [this, zpow_zero, one_mul]; simp [h]
  rw [DVJ, key, List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange _)]; simp

/-- `B₀ → J`. -/
noncomputable def PhiY (y : YP R) : JQ R := iJ R y.1 * DVJ R y.2

lemma PhiY_comm (v : Fin (k + 2) → ℤ) (g : GP R) : Commute (DVJ R v) (iJ R g) :=
  DVJ_comm R v _ fun ω => xJ_comm_iJ R ω g

lemma PhiY_lperm (h : GP R) (e : Fin (k + 2) → ℤ) (y : YP R) :
    PhiY R (lperm h e y) = PhiY R (h, e) * PhiY R y := by
  simp only [PhiY, lperm_apply, map_mul, DVJ_add]
  have c : Commute (DVJ R e) (iJ R y.1 * DVJ R y.2) :=
    (PhiY_comm R e y.1).mul_right (DVJ_comm R e _ fun ω => DVJ_comm_xJ R y.2 ω)
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, c.eq]

lemma PhiY_one : PhiY R (1, 0) = 1 := by simp [PhiY, DVJ_zero]

lemma PhiY_dpow (d : DI k) (m : ℤ) : PhiY R (dpow R d m) = DJ R d ^ m := by
  simp only [dpow, lpw, lperm_apply, mul_one, zero_add, PhiY, map_zpow, DVJ_single]
  rcases d with ω | i
  · simp [dg, dom, xJ]
  · show iJ R (QuotientGroup.mk (FreeGroup.of i)) ^ m * xJ R (i.addNat 2) ^ m = _
    rw [iJ_of]
    have hc : Commute (DJ R (Sum.inr i)) (xJ R (i.addNat 2))⁻¹ := (xJ_comm R _ _).symm.inv_right
    rw [hc.mul_zpow, mul_assoc, inv_zpow', ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- `s_d (d^n) s_d = d^{-n}` in `J`. -/
lemma sJ_DJ_sJ (d : DI k) (n : ℤ) : sJ R (d, false) * DJ R d ^ n * sJ R (d, false) = DJ R d ^ (-n) := by
  have h1 := sJ_sq R (d, false)
  have h2 := sJ_sq R (d, true)
  have hinv := sJ_inv R (d, false)
  have key : sJ R (d, false) * DJ R d * (sJ R (d, false))⁻¹ = (DJ R d)⁻¹ := by
    rw [DJ_eq, hinv, mul_inv_rev, sJ_inv, sJ_inv]
    calc sJ R (d, false) * (sJ R (d, false) * sJ R (d, true)) * sJ R (d, false)
        = (sJ R (d, false) * sJ R (d, false)) * sJ R (d, true) * sJ R (d, false) := by group
      _ = sJ R (d, true) * sJ R (d, false) := by rw [h1, one_mul]
  have := conj_zpow (a := sJ R (d, false)) (b := DJ R d) (i := n)
  rw [key, inv_zpow', hinv] at this
  rw [← this]

/-! ### The action of `J` on normal forms -/

/-- `ρ̄₂ : J → Perm Ξ`. -/
noncomputable def rhoJ : JQ R →* Equiv.Perm (Xi R) := QuotientGroup.lift (KJ R) (rho2 R) (K_le_ker2 R)

lemma rhoJ_mkJ (g : FreeGroup (Ltr k)) : rhoJ R (mkJ R g) = rho2 R g := rfl

lemma rhoJ_sJ (d : DI k) : rhoJ R (sJ R (d, false)) = Sd2 R d := by
  rw [sJ, rhoJ_mkJ, rho2, FreeGroup.lift_apply_of]; rfl

lemma rhoJ_iJ (g : GP R) : rhoJ R (iJ R g) = lpX R g 0 := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective g
  show rho2 R (iota k f) = gperm2 R (QuotientGroup.mk f)
  exact DFunLike.congr_fun (rho2_iota R) f

lemma rhoJ_DVJ (v : Fin (k + 2) → ℤ) : rhoJ R (DVJ R v) = lpX R 1 v := by
  have key : ∀ l : List (Fin (k + 2)), rhoJ R ((l.map fun ω => xJ R ω ^ v ω).prod) =
      lpX R 1 ((l.map fun ω => v ω • Pi.single ω (1 : ℤ)).sum) := by
    intro l
    induction l with
    | nil => simp [lpX_one]
    | cons ω l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, List.map_cons, List.sum_cons, map_zpow]
      have hx : rhoJ R (xJ R ω) = lpX R 1 (Pi.single ω 1) := by
        rw [xJ, DJ, rhoJ_mkJ, rho2_dw]; rfl
      have hz : ∀ n : ℤ, lpX R 1 (Pi.single ω 1) ^ n = lpX R 1 (n • Pi.single ω (1 : ℤ)) := by
        let φ : Multiplicative (Fin (k + 2) → ℤ) →* Equiv.Perm (Xi R) :=
          { toFun := fun e => lpX R 1 (Multiplicative.toAdd e)
            map_one' := lpX_one
            map_mul' := fun a b => by
              show lpX R 1 (Multiplicative.toAdd a + Multiplicative.toAdd b) =
                lpX R 1 (Multiplicative.toAdd a) * lpX R 1 (Multiplicative.toAdd b)
              rw [lpX_mul, one_mul, add_comm] }
        intro n
        have := map_zpow φ (Multiplicative.ofAdd (Pi.single ω (1 : ℤ))) n
        simpa [φ] using this.symm
      rw [hx, hz, lpX_mul, one_mul, add_comm]
  rw [DVJ, key]
  congr 1
  rw [← Fin.sum_univ_def]
  funext x
  simp [Finset.sum_apply, Pi.single_apply]

lemma rhoJ_PhiY (y : YP R) : rhoJ R (PhiY R y) = lpX R y.1 y.2 := by
  rw [PhiY, map_mul, rhoJ_iJ, rhoJ_DVJ, lpX_mul, mul_one, add_zero]

/-! ### The stack algorithm -/

/-- `B₀`-syllables: a `G`-word and a vector. -/
abbrev Rep (k : ℕ) := WordProblem.Word k × (Fin (k + 2) → ℤ)

/-- States: top syllable, stack `[(d_l, g_{l-1}), …, (d_1, g_0)]`, final answer. -/
abbrev JSt (k : ℕ) := Rep k × List (DI k × Rep k) × Bool

/-- `e_{dom d}`. -/
def eV (d : DI k) : Fin (k + 2) → ℤ := Pi.single (dom d) 1

/-- The `G`-letter of `d` (`[]` for `d_ω`, `a_i^{±1}` for `d'_i`). -/
def letW : DI k → Bool → WordProblem.Word k
  | Sum.inl _, _ => []
  | Sum.inr i, b => [(i, b)]

/-- The `G`-word of `d^m`. -/
def powW (d : DI k) (m : ℤ) : WordProblem.Word k :=
  (List.range m.natAbs).flatMap fun _ => letW d (decide (0 ≤ m))

/-- `d^m` as a syllable. -/
def dRep (d : DI k) (m : ℤ) : Rep k := (powW d m, m • eV d)

/-- Product of syllables. -/
def mulRep (r r' : Rep k) : Rep k := (r.1 ++ r'.1, r.2 + r'.2)

/-- The query word `u a^{-n}` for "is `(u, v) ∈ ⟨d⟩`". -/
def qW (d : DI k) (r : Rep k) : WordProblem.Word k := r.1 ++ powW d (-(r.2 (dom d)))

/-- The vector part of `(u, v) ∈ ⟨d⟩`. -/
def vok (d : DI k) (r : Rep k) : Prop := r.2 = r.2 (dom d) • eV d

instance (d : DI k) (r : Rep k) : Decidable (vok d r) := by unfold vok; infer_instance

/-- Right multiplication by `s_d`, given the answer to `qW d (top)`. -/
def sstep (d : DI k) (s : JSt k) (ans : Bool) : JSt k :=
  if s.2.1.head?.map Prod.fst = some d ∧ vok d s.1 ∧ ans = true then
    (mulRep (s.2.1.head?.getD (d, ([], 0))).2 (dRep d (-(s.1.2 (dom d)))), s.2.1.tail, s.2.2)
  else (([], 0), (d, s.1) :: s.2.1, s.2.2)

/-- One step: a letter (`σ_d` or `σ'_d = s_d d`), or the final query (`none`). -/
def jstep (s : JSt k) (c : Option (Ltr k)) (ans : Bool) : JSt k :=
  match c with
  | none => (s.1, s.2.1, ans)
  | some q => if q.2 then (mulRep (sstep q.1 s ans).1 (dRep q.1 1), (sstep q.1 s ans).2) else sstep q.1 s ans

/-- The query of a step. -/
def jquery (s : JSt k) (c : Option (Ltr k)) : WordProblem.Word k :=
  match c with
  | none => s.1.1
  | some q => qW q.1 s.1

/-- The letters to process. -/
def jls (w : LW k) : List (Option (Ltr k)) := w.map (fun q => some q.1) ++ [none]

/-- The initial state. -/
def jinit : JSt k := (([], 0), [], false)

/-- Acceptance: empty stack, trivial top syllable. -/
def jacc (s : JSt k) : Bool := decide (s.2.1 = [] ∧ s.1.2 = 0 ∧ s.2.2 = true)

/-! ### Semantics -/

/-- The `B₀`-element of a syllable. -/
def absR (r : Rep k) : YP R := (mkG R r.1, r.2)

/-- The abstract stack. -/
def absS (st : List (DI k × Rep k)) : List (DI k × YP R) := st.map fun p => (p.1, absR R p.2)

/-- The value in `J` of `g₀ s_{d₁} ⋯ g_{l-1} s_{d_l}`. -/
noncomputable def WJ : List (DI k × YP R) → JQ R
  | [] => 1
  | (d, g) :: st => WJ st * PhiY R g * sJ R (d, false)

/-- The value in `J` of a state. -/
noncomputable def valA (s : JSt k) : JQ R := WJ R (absS R s.2.1) * PhiY R (absR R s.1)

lemma rhoJ_WJ : ∀ st : List (DI k × YP R), rhoJ R (WJ R st) = Wp R st
  | [] => map_one _
  | (d, g) :: st => by rw [WJ, Wp, map_mul, map_mul, rhoJ_WJ st, rhoJ_PhiY, rhoJ_sJ]

lemma mkG_nil : mkG R ([] : WordProblem.Word k) = 1 := rfl

lemma mkG_append (u u' : WordProblem.Word k) : mkG R (u ++ u') = mkG R u * mkG R u' := by
  show (QuotientGroup.mk (FreeGroup.mk (u ++ u')) : GP R) = _
  rw [mk_append]; rfl

lemma PhiY_mulRep (r r' : Rep k) : PhiY R (absR R (mulRep r r')) = PhiY R (absR R r) * PhiY R (absR R r') := by
  have : absR R (mulRep r r') = lperm (absR R r).1 (absR R r).2 (absR R r') := by
    simp only [absR, mulRep, lperm_apply, mkG_append]
    exact Prod.ext rfl (add_comm _ _)
  rw [this, PhiY_lperm]

lemma mk_powW (d : DI k) (m : ℤ) : mkG R (powW d m) = dg R d ^ m := by
  have key : ∀ (b : Bool) (n : ℕ), mkG R ((List.range n).flatMap fun _ => letW d b) =
      (mkG R (letW d b)) ^ n := by
    intro b n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.flatMap_append, mkG_append, ih]; simp [pow_succ]
  rw [powW, key]
  rcases d with ω | i
  · simp only [letW, dg]
    rw [mkG_nil, one_pow, one_zpow]
  · simp only [letW, dg]
    by_cases hm : 0 ≤ m
    · rw [decide_eq_true hm]
      show (QuotientGroup.mk (FreeGroup.of i) : GP R) ^ m.natAbs = _
      rw [← zpow_natCast, Int.natCast_natAbs, abs_of_nonneg hm]
    · rw [decide_eq_false hm]
      show (QuotientGroup.mk (FreeGroup.of i)⁻¹ : GP R) ^ m.natAbs = _
      rw [QuotientGroup.mk_inv, inv_pow, ← zpow_natCast, Int.natCast_natAbs, abs_of_neg (not_le.1 hm), zpow_neg, inv_inv]

lemma absR_dRep (d : DI k) (m : ℤ) : absR R (dRep d m) = dpow R d m := by
  simp [absR, dRep, dpow, lpw, lperm_apply, mk_powW, eV]

lemma absR_nil : absR R (([], 0) : Rep k) = (1, 0) := by
  show (mkG R [], (0 : Fin (k + 2) → ℤ)) = (1, 0); rw [mkG_nil]

lemma isTrivial_iff (u : WordProblem.Word k) : WordProblem.IsTrivial R u ↔ mkG R u = 1 :=
  (QuotientGroup.eq_one_iff _).symm

/-- The query decides membership in `⟨d⟩`. -/
lemma tl_absR_iff (d : DI k) (r : Rep k) :
    tl R d (absR R r) = (1, 0) ↔ vok d r ∧ WordProblem.IsTrivial R (qW d r) := by
  rw [isTrivial_iff, qW, mkG_append, mk_powW, vok]
  simp only [tl, lpw, absR, lperm_apply, Prod.mk.injEq, eV]
  have hv : r.2 + (-(r.2 (dom d))) • Pi.single (dom d) 1 = 0 ↔ r.2 = r.2 (dom d) • Pi.single (dom d) 1 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
  rw [hv]
  have hg : dg R d ^ (-(r.2 (dom d))) * mkG R r.1 = 1 ↔ mkG R r.1 * dg R d ^ (-(r.2 (dom d))) = 1 := by
    rw [mul_eq_one_iff_eq_inv, mul_eq_one_iff_eq_inv]
    exact ⟨fun h => by rw [h, inv_inv], fun h => by rw [h, inv_inv]⟩
  rw [hg, and_comm]

variable {R}

open Classical in
/-- One `s_d`-step: value and reducedness. -/
lemma sstep_spec (d : DI k) (s : JSt k) (hred : Red2 R (absS R s.2.1)) :
    valA R (sstep d s (decide (WordProblem.IsTrivial R (qW d s.1)))) = valA R s * sJ R (d, false) ∧
    Red2 R (absS R (sstep d s (decide (WordProblem.IsTrivial R (qW d s.1)))).2.1) ∧
    (sstep d s (decide (WordProblem.IsTrivial R (qW d s.1)))).2.2 = s.2.2 := by
  obtain ⟨cur, st, bit⟩ := s
  by_cases hp : st.head?.map Prod.fst = some d ∧ vok d cur ∧ WordProblem.IsTrivial R (qW d cur)
  · obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨⟨d', g'⟩, st', rfl⟩ : ∃ p st', st = p :: st' := by
      cases st with
      | nil => simp at h1
      | cons p st' => exact ⟨p, st', rfl⟩
    simp at h1; subst h1
    have htl : tl R d' (absR R cur) = (1, 0) := (tl_absR_iff R d' cur).2 ⟨h2, h3⟩
    have hs' : sstep d' (cur, (d', g') :: st', bit) (decide (WordProblem.IsTrivial R (qW d' cur))) =
        (mulRep g' (dRep d' (-(cur.2 (dom d')))), st', bit) := by
      rw [sstep, if_pos ⟨by simp, h2, by simpa using h3⟩]; rfl
    simp only at hs' ⊢
    rw [hs']
    refine ⟨?_, Red2_tail (by simpa [absS] using hred), rfl⟩
    have hcur : PhiY R (absR R cur) = DJ R d' ^ (cur.2 (dom d')) := by
      rw [tl_eq_one htl, PhiY_dpow]; rfl
    simp only [valA, absS, List.map_cons, WJ, PhiY_mulRep, absR_dRep, PhiY_dpow, hcur]
    rw [← sJ_DJ_sJ R d' (cur.2 (dom d'))]
    simp only [mul_assoc]
  · have hs' : sstep d (cur, st, bit) (decide (WordProblem.IsTrivial R (qW d cur))) =
        (([], 0), (d, cur) :: st, bit) := by
      rw [sstep, if_neg]; simpa using hp
    simp only at hs' ⊢
    rw [hs']
    refine ⟨?_, ?_, rfl⟩
    · simp only [valA, absS, List.map_cons, WJ, absR_nil, PhiY_one, mul_one]
    · simp only [absS, List.map_cons]
      match st, hred, hp with
      | [], _, _ => trivial
      | (d', g') :: st', hred, hp =>
        refine ⟨?_, by simpa [absS] using hred⟩
        rintro ⟨rfl, htl⟩
        obtain ⟨h2, h3⟩ := (tl_absR_iff R d cur).1 htl
        exact hp ⟨by simp, h2, h3⟩

open Classical in
/-- One letter. -/
lemma jstep_spec (q : Ltr k) (s : JSt k) (hred : Red2 R (absS R s.2.1)) :
    valA R (jstep s (some q) (decide (WordProblem.IsTrivial R (jquery s (some q))))) = valA R s * sJ R q ∧
    Red2 R (absS R (jstep s (some q) (decide (WordProblem.IsTrivial R (jquery s (some q))))).2.1) := by
  obtain ⟨d, b⟩ := q
  have e : jquery s (some (d, b)) = qW d s.1 := rfl
  rw [e]
  obtain ⟨h1, h2, -⟩ := sstep_spec d s hred
  cases b
  · exact ⟨h1, h2⟩
  · refine ⟨?_, h2⟩
    show WJ R (absS R (sstep d s _).2.1) * PhiY R (absR R (mulRep (sstep d s _).1 (dRep d 1))) = _
    rw [PhiY_mulRep, absR_dRep, PhiY_dpow, zpow_one, ← mul_assoc]
    change valA R (sstep d s _) * DJ R d = _
    rw [h1, DJ_eq, mul_assoc, ← mul_assoc (sJ R (d, false)), sJ_sq, one_mul]

/-- The letters of a word in `J`. -/
lemma mkJ_word (w : LW k) : mkJ R (FreeGroup.mk w) = (w.map fun q => sJ R q.1).prod := by
  induction w with
  | nil => rfl
  | cons q w ih =>
    rw [mk_cons, mkJ_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    obtain ⟨q, b⟩ := q
    cases b
    · show mkJ R (FreeGroup.of q)⁻¹ = sJ R q
      rw [mkJ_inv]; exact sJ_inv R q
    · rfl

variable (R)

open Classical in
/-- The oracle: triviality in `G`. -/
noncomputable def Ot (u : WordProblem.Word k) : Bool := decide (WordProblem.IsTrivial R u)

lemma fold_spec : ∀ (l : List (Ltr k)) (s : JSt k), Red2 R (absS R s.2.1) →
    valA R ((l.map some).foldl (fun s c => jstep s c (Ot R (jquery s c))) s) = valA R s * (l.map (sJ R)).prod ∧
    Red2 R (absS R ((l.map some).foldl (fun s c => jstep s c (Ot R (jquery s c))) s).2.1)
  | [], s, h => by simp [h]
  | q :: l, s, h => by
    obtain ⟨h1, h2⟩ := jstep_spec q s h
    have e : Ot R (jquery s (some q)) = @decide (WordProblem.IsTrivial R (jquery s (some q)))
        (Classical.propDecidable _) := rfl
    simp only [List.map_cons, List.foldl_cons, List.prod_cons]
    rw [e]
    obtain ⟨h3, h4⟩ := fold_spec l _ h2
    exact ⟨by rw [h3, h1, mul_assoc], h4⟩

/-- **Correctness of the stack algorithm**: it accepts `w` iff `w ∈ K`, i.e. `w = 1` in `J`. -/
theorem jalg_correct (w : LW k) :
    jacc (ofold (Ot R) (fun _ s c => jquery s c) (fun _ s c ans => jstep s c ans) w jinit (jls w)) = true ↔
      FreeGroup.mk w ∈ KJ R := by
  set F := fun (s : JSt k) (c : Option (Ltr k)) => jstep s c (Ot R (jquery s c))
  have hls : jls w = (w.map Prod.fst).map some ++ [none] := by simp [jls]
  have hof : ofold (Ot R) (fun _ s c => jquery s c) (fun _ s c ans => jstep s c ans) w jinit (jls w) =
      F (((w.map Prod.fst).map some).foldl F jinit) none := by
    rw [ofold, hls, List.foldl_append]; rfl
  rw [hof]
  set S := ((w.map Prod.fst).map some).foldl F jinit
  obtain ⟨hval, hred⟩ := fold_spec R (w.map Prod.fst) jinit trivial
  have hv1 : valA R jinit = 1 := by
    simp only [valA, jinit, absS, List.map_nil, WJ, absR_nil, PhiY_one, mul_one]
  rw [hv1, one_mul] at hval
  have hw : valA R S = mkJ R (FreeGroup.mk w) := by rw [hval, mkJ_word, List.map_map]; rfl
  show decide (S.2.1 = [] ∧ S.1.2 = 0 ∧ Ot R (jquery S none) = true) = true ↔ _
  rw [decide_eq_true_iff, ← mkJ_eq_one_iff, ← hw]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have ht : mkG R S.1.1 = 1 := (isTrivial_iff R _).1 (by simpa [Ot, jquery] using h3)
    simp only [valA, h1, absS, List.map_nil, WJ, PhiY, absR, ht, map_one, h2, DVJ_zero, mul_one]
  · intro h1
    have hr := congrArg (rhoJ R) h1
    rw [map_one, valA, map_mul, rhoJ_WJ, rhoJ_PhiY] at hr
    set c := absR R S.1
    let ξ0 : Xi R := ⟨((1, 0), []), trivial⟩
    have he := congrArg (fun σ : Equiv.Perm (Xi R) => (σ ξ0).1.2.length) hr
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at he
    have hlen := Wp_len (absS R S.2.1) hred (lpX R c.1 c.2 ξ0) (by
      intro d g st' _ h
      simp [ξ0, lpX_apply] at h)
    rw [hlen] at he
    have hst : S.2.1 = [] := by
      have : (absS R S.2.1).length = 0 := by simpa [ξ0, lpX_apply] using he
      simpa [absS] using this
    rw [hst] at hr
    have hc := congrArg (fun σ : Equiv.Perm (Xi R) => (σ ξ0).1.1) hr
    simp only [absS, List.map_nil, Wp, one_mul, Equiv.Perm.one_apply, lpX_apply, ξ0, lperm_apply, mul_one,
      zero_add] at hc
    have hc1 : mkG R S.1.1 = 1 := congrArg Prod.fst hc
    have hc2 : S.1.2 = 0 := congrArg Prod.snd hc
    refine ⟨hst, hc2, ?_⟩
    simp only [jquery, Ot, decide_eq_true_iff]
    exact (isTrivial_iff R _).2 hc1

end IceComp
