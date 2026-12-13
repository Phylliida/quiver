import QuiverMutation.Tang.MembershipJ

/-!
# Ping-pong decoding (`ICEC-PROOF.md` Lemma 7.3)

Letters `q` of an arbitrary alphabet are sent to `γ_{idx q} = U^j V U^{-j}` (`Tang.gmat`), `idx` injective with
values `≥ 1`. In the coordinates `p = v₀ − 4jv₁` (`Tang.pc`), `γ_j^{±1}` fixes `p` and adds `±4p` to `v₁`.

* `py_word`: for a nonempty reduced word `(q, b) :: L`, the vector `φ(w) d` (`d = (1,1)ᵀ`) lies in the region
  `PY (idx q) b` (`p ≠ 0`, `±p v₁ > 0`, `|v₁| ≥ 3|p|`);
* `lw_ne_smul`: hence `φ(w) d` is never a multiple of `d`;
* `prep`: the resulting faithful `Γ(4)` representation (`Tang.RepJ`), and
* **`stab_dv`**: `φ(a) d = c • d ⇒ a = 1` (the decoding fact behind the trivial stabilizer of `X`).
-/

namespace IceComp

open Matrix Tang

/-- `d = (1, 1)ᵀ`. -/
def dv : Fin 2 → ℤ := ![1, 1]

/-- The matrix of a signed letter with index `j`: `γ_j` or `γ_j⁻¹ = adj γ_j`. -/
def lm (j : ℤ) (b : Bool) : Matrix (Fin 2) (Fin 2) ℤ := if b then gmat j else adj2 (gmat j)

/-- The sign attached to a letter direction. -/
def bs (b : Bool) : ℤ := if b then 1 else -1

lemma bs_sq (b : Bool) : bs b * bs b = 1 := by cases b <;> rfl

lemma abs_bs (b : Bool) : |bs b| = 1 := by cases b <;> rfl

lemma lm_pc (j : ℤ) (b : Bool) (v : Fin 2 → ℤ) : pc j (lm j b *ᵥ v) = pc j v := by
  cases b
  · exact pc_adj j v
  · exact pc_gmat j v

lemma lm_snd (j : ℤ) (b : Bool) (v : Fin 2 → ℤ) : (lm j b *ᵥ v) 1 = v 1 + 4 * (bs b * pc j v) := by
  cases b
  · simp only [lm, bs, Bool.false_eq_true, if_false, snd_adj]; ring
  · simp only [lm, bs, if_true, snd_gmat]; ring

/-- The ping-pong region of the letter `(j, b)`. -/
def PY (j : ℤ) (b : Bool) (v : Fin 2 → ℤ) : Prop :=
  pc j v ≠ 0 ∧ 0 < bs b * pc j v * v 1 ∧ 3 * |pc j v| ≤ |v 1|

lemma arith_out (p w : ℤ) (hp : p ≠ 0) (h : |w| ≤ |p|) : 0 < p * (w + 4 * p) ∧ 3 * |p| ≤ |w + 4 * p| := by
  rcases abs_le.1 h with ⟨h1, h2⟩
  rcases lt_or_gt_of_ne hp with hn | hn
  · rw [abs_of_neg hn] at h1 h2 ⊢
    have : w + 4 * p < 0 := by linarith
    rw [abs_of_neg this]
    constructor <;> nlinarith
  · rw [abs_of_pos hn] at h1 h2 ⊢
    have : 0 < w + 4 * p := by linarith
    rw [abs_of_pos this]
    constructor <;> nlinarith

lemma arith_in (p w : ℤ) (h1 : 0 < p * w) (h2 : 3 * |p| ≤ |w|) :
    0 < p * (w + 4 * p) ∧ 3 * |p| ≤ |w + 4 * p| := by
  rcases lt_trichotomy p 0 with hn | hn | hn
  · have hw : w < 0 := by nlinarith
    rw [abs_of_neg hn, abs_of_neg hw] at h2
    have : w + 4 * p < 0 := by linarith
    rw [abs_of_neg hn, abs_of_neg this]
    constructor <;> nlinarith
  · subst hn; simp at h1
  · have hw : 0 < w := by nlinarith
    rw [abs_of_pos hn, abs_of_pos hw] at h2
    have : 0 < w + 4 * p := by linarith
    rw [abs_of_pos hn, abs_of_pos this]
    constructor <;> nlinarith

lemma pc_ne_zero_of_far {j : ℤ} {v : Fin 2 → ℤ} (hv : v ≠ 0) (hfar : ¬ |pc j v| < |v 1|) : pc j v ≠ 0 := by
  intro h0
  rw [h0, abs_zero, not_lt] at hfar
  have h1 : v 1 = 0 := abs_nonpos_iff.1 hfar
  apply hv
  funext i
  fin_cases i
  · simp only [pc] at h0; simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]; rw [h1] at h0; linarith
  · exact h1

lemma py_of (j : ℤ) (b : Bool) (v : Fin 2 → ℤ) (hp : pc j v ≠ 0)
    (h : 0 < (bs b * pc j v) * (v 1 + 4 * (bs b * pc j v)) ∧
      3 * |bs b * pc j v| ≤ |v 1 + 4 * (bs b * pc j v)|) : PY j b (lm j b *ᵥ v) := by
  refine ⟨by rw [lm_pc]; exact hp, ?_, ?_⟩
  · rw [lm_pc, lm_snd]; linarith [h.1]
  · rw [lm_pc, lm_snd]; rw [abs_mul, abs_bs, one_mul] at h; exact h.2

/-- Entering the region from outside the near set of `j`. -/
lemma py_out {j : ℤ} {v : Fin 2 → ℤ} (hv : v ≠ 0) (hfar : ¬ |pc j v| < |v 1|) (b : Bool) :
    PY j b (lm j b *ᵥ v) := by
  have hp := pc_ne_zero_of_far hv hfar
  refine py_of j b v hp (arith_out _ _ ?_ ?_)
  · intro h; rcases mul_eq_zero.1 h with h | h
    · cases b <;> simp [bs] at h
    · exact hp h
  · rw [abs_mul, abs_bs, one_mul]; exact le_of_not_gt hfar

/-- Staying in the region under the same letter. -/
lemma py_in {j : ℤ} {b : Bool} {v : Fin 2 → ℤ} (h : PY j b v) : PY j b (lm j b *ᵥ v) := by
  refine py_of j b v h.1 (arith_in _ _ ?_ ?_)
  · linarith [h.2.1]
  · rw [abs_mul, abs_bs, one_mul]; exact h.2.2

lemma py_near {j : ℤ} {b : Bool} {v : Fin 2 → ℤ} (h : PY j b v) : |pc j v| < |v 1| := by
  have := abs_pos.2 h.1
  linarith [h.2.2]

lemma py_ne_zero {j : ℤ} {b : Bool} {v : Fin 2 → ℤ} (h : PY j b v) : v ≠ 0 := by
  rintro rfl
  exact h.1 (by simp [pc])

lemma dv_ne_zero : dv ≠ 0 := fun h => by simpa [dv] using congrFun h 0

lemma dv_far {j : ℤ} (hj : 1 ≤ j) : ¬ |pc j dv| < |dv 1| := by
  simp only [pc, dv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [abs_one, abs_of_neg (by linarith)]
  linarith

variable {A : Type} (idx : A → ℤ)

/-- The matrix of a word. -/
def lw (w : List (A × Bool)) : Matrix (Fin 2) (Fin 2) ℤ := (w.map fun q => lm (idx q.1) q.2).prod

lemma lw_cons (q : A × Bool) (w : List (A × Bool)) : lw idx (q :: w) = lm (idx q.1) q.2 * lw idx w := by
  simp [lw]

variable {idx}

/-- **Ping-pong**: a nonempty reduced word sends `d` into the region of its first letter. -/
theorem py_word (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) :
    ∀ (q : A × Bool) (L : List (A × Bool)), FreeGroup.IsReduced (q :: L) →
      PY (idx q.1) q.2 (lw idx (q :: L) *ᵥ dv)
  | q, [], _ => by
    rw [lw_cons, show lw idx [] = 1 from rfl, mul_one]
    exact py_out dv_ne_zero (dv_far (hpos q.1)) q.2
  | q, q' :: L, h => by
    rw [FreeGroup.isReduced_cons_cons] at h
    have ih := py_word hinj hpos q' L h.2
    rw [lw_cons idx q, ← mulVec_mulVec]
    by_cases hq : q.1 = q'.1
    · have hb := h.1 hq
      rw [hq, hb]
      exact py_in ih
    · apply py_out (py_ne_zero ih)
      intro hnear
      exact hq (hinj (near_unique hnear (py_near ih)))

/-- A nonempty reduced word never sends `d` to a multiple of `d`. -/
theorem lw_ne_smul (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) {L : List (A × Bool)}
    (hL : FreeGroup.IsReduced L) (hne : L ≠ []) (c : ℤ) : lw idx L *ᵥ dv ≠ c • dv := by
  obtain ⟨q, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  intro h
  have hP := py_word hinj hpos q L' hL
  rw [h] at hP
  obtain ⟨hp, -, h3⟩ := hP
  have hj := hpos q.1
  simp only [pc, dv, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, mul_one] at hp h3
  have e : c - 4 * idx q.1 * c = c * (1 - 4 * idx q.1) := by ring
  rw [e, abs_mul, abs_of_neg (by linarith : (1 : ℤ) - 4 * idx q.1 < 0)] at h3
  rw [e] at hp
  have hc : c ≠ 0 := fun hc => hp (by rw [hc, zero_mul])
  have := abs_pos.2 hc
  nlinarith

/-- The generators in `SL(2, ℤ)`. -/
def pgen (q : A) : SpecialLinearGroup (Fin 2) ℤ := toSL (gmat (idx q)) (det_gmat _)

lemma coe_lift_mk (L : List (A × Bool)) :
    ((FreeGroup.lift (pgen (idx := idx)) (FreeGroup.mk L) : SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = lw idx L := by
  induction L with
  | nil => rw [show FreeGroup.mk ([] : List (A × Bool)) = 1 from rfl, map_one]; rfl
  | cons q L ih =>
    rw [mk_cons, map_mul, Matrix.SpecialLinearGroup.coe_mul, ih, lw_cons]
    congr 1
    rcases q with ⟨g, b⟩
    cases b
    · rw [mk_false, map_inv, FreeGroup.lift_apply_of, Matrix.SpecialLinearGroup.coe_inv,
        ← adj2_eq_adjugate]
      rfl
    · rw [show FreeGroup.mk [(g, true)] = FreeGroup.of g from rfl, FreeGroup.lift_apply_of]
      rfl

lemma pgen_mem_gamma4 (q : A) : pgen (idx := idx) q ∈ CongruenceSubgroup.Gamma 4 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [pgen, toSL, gmat, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  have h16 : (16 : ZMod 4) = 0 := by decide
  have h64 : (64 : ZMod 4) = 0 := by decide
  have h4 : (4 : ZMod 4) = 0 := by decide
  push_cast
  simp [h16, h64, h4]

theorem lift_pgen_injective [DecidableEq A] (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) :
    Function.Injective (FreeGroup.lift (pgen (idx := idx))) := by
  refine (injective_iff_map_eq_one _).2 fun a ha => ?_
  rw [← FreeGroup.mk_toWord (x := a)] at ha
  have hm := congrArg (fun g : SpecialLinearGroup (Fin 2) ℤ => (g : Matrix (Fin 2) (Fin 2) ℤ)) ha
  simp only [coe_lift_mk, Matrix.SpecialLinearGroup.coe_one] at hm
  by_contra hne
  apply lw_ne_smul hinj hpos FreeGroup.isReduced_toWord
    (fun h => hne (FreeGroup.toWord_eq_nil_iff.1 h)) 1
  rw [hm, one_mulVec, one_smul]

/-- The faithful `Γ(4)` letter representation `q ↦ γ_{idx q}`. -/
def prep [DecidableEq A] (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) : RepJ A where
  mat q := gmat (idx q)
  det _ := det_gmat _
  inj := lift_pgen_injective hinj hpos
  gamma4 q := pgen_mem_gamma4 q

lemma prep_wmat [DecidableEq A] (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) (w : List (A × Bool)) :
    (prep hinj hpos).wmat w = lw idx w := rfl

/-- **Decoding** (Lemma 7.3): `φ(a) d = c • d` forces `a = 1`. -/
theorem stab_dv [DecidableEq A] (hinj : Function.Injective idx) (hpos : ∀ q, 1 ≤ idx q) (a : FreeGroup A) (c : ℤ)
    (h : ((prep hinj hpos).phi a : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ dv = c • dv) : a = 1 := by
  rw [← FreeGroup.mk_toWord (x := a), ← RepJ.wmat_eq_phi, prep_wmat] at h
  by_contra hne
  exact lw_ne_smul hinj hpos FreeGroup.isReduced_toWord
    (fun h' => hne (FreeGroup.toWord_eq_nil_iff.1 h')) c h

end IceComp
