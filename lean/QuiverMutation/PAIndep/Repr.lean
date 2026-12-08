import QuiverMutation.PAIndep.Bound
import Mathlib.Logic.Godel.GodelBetaFunction
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Halting
import Mathlib.Data.Nat.Basic

/-!
# Σ₁ representability of computable functions and predicates

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 9.

* `Rep f`: a standard Σ₁ formula with free variables among `x₀, x₁` defines the graph `f x₀ = x₁`;
* `rep_of_primrec`: every `Nat.Primrec` function is representable (induction on `Nat.Primrec`; primitive
  recursion through Gödel's β-function `Nat.beta`/`Nat.unbeta` of Mathlib);
* `sigma1_of_computable`: every computable binary predicate on `ℕ` is defined by a standard Σ₁ formula
  (Kleene normal form: `Nat.Partrec.Code.evaln` is primitive recursive, `Code.evaln_complete`).
All statements are semantic (truth in `ℕ`); no PA derivations are needed here.
-/

namespace PAIndep

open Function

/-! ### Renaming variables -/

namespace Tm

/-- Rename all variables. -/
def rename (σ : ℕ → ℕ) : Tm → Tm
  | var i => var (σ i)
  | zero => zero
  | succ t => succ (t.rename σ)
  | add t u => add (t.rename σ) (u.rename σ)
  | mul t u => mul (t.rename σ) (u.rename σ)

theorem val_rename (σ : ℕ → ℕ) (ρ : ℕ → ℕ) : ∀ t : Tm, (t.rename σ).val ρ = t.val (ρ ∘ σ)
  | var i => rfl
  | zero => rfl
  | succ t => by simp [rename, val_rename σ ρ t]
  | add t u => by simp [rename, val_rename σ ρ t, val_rename σ ρ u]
  | mul t u => by simp [rename, val_rename σ ρ t, val_rename σ ρ u]

theorem vars_rename (σ : ℕ → ℕ) : ∀ t : Tm, (t.rename σ).vars = t.vars.map σ
  | var i => rfl
  | zero => rfl
  | succ t => by simp [rename, vars, vars_rename σ t]
  | add t u => by simp [rename, vars, vars_rename σ t, vars_rename σ u]
  | mul t u => by simp [rename, vars, vars_rename σ t, vars_rename σ u]

end Tm

namespace Fm

/-- Rename all variables (free and bound). -/
def rename (σ : ℕ → ℕ) : Fm → Fm
  | eq t u => eq (t.rename σ) (u.rename σ)
  | lt t u => lt (t.rename σ) (u.rename σ)
  | imp p q => imp (p.rename σ) (q.rename σ)
  | neg p => neg (p.rename σ)
  | all x p => all (σ x) (p.rename σ)

theorem sat_rename {σ : ℕ → ℕ} (hσ : Injective σ) : ∀ (p : Fm) (ρ : ℕ → ℕ), (p.rename σ).sat ρ ↔ p.sat (ρ ∘ σ)
  | eq t u, ρ => by simp [rename, Tm.val_rename]
  | lt t u, ρ => by simp [rename, Tm.val_rename]
  | imp p q, ρ => by simp only [rename, sat_imp, sat_rename hσ p ρ, sat_rename hσ q ρ]
  | neg p, ρ => by simp only [rename, sat_neg, sat_rename hσ p ρ]
  | all x p, ρ => by
      simp only [rename, sat_all, sat_rename hσ p]
      exact forall_congr' fun v => by rw [Function.update_comp_eq_of_injective _ hσ]

theorem freeVars_rename {σ : ℕ → ℕ} (hσ : Injective σ) :
    ∀ (p : Fm) {v : ℕ}, v ∈ (p.rename σ).freeVars → ∃ u ∈ p.freeVars, σ u = v
  | eq t u, v, h => by
      simp only [rename, freeVars, Tm.vars_rename, List.mem_append, List.mem_map] at h
      rcases h with ⟨u', hu, rfl⟩ | ⟨u', hu, rfl⟩ <;> exact ⟨u', by simp [freeVars, hu], rfl⟩
  | lt t u, v, h => by
      simp only [rename, freeVars, Tm.vars_rename, List.mem_append, List.mem_map] at h
      rcases h with ⟨u', hu, rfl⟩ | ⟨u', hu, rfl⟩ <;> exact ⟨u', by simp [freeVars, hu], rfl⟩
  | imp p q, v, h => by
      simp only [rename, freeVars, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨u, hu, rfl⟩ := freeVars_rename hσ p h; exact ⟨u, by simp [freeVars, hu], rfl⟩
      · obtain ⟨u, hu, rfl⟩ := freeVars_rename hσ q h; exact ⟨u, by simp [freeVars, hu], rfl⟩
  | neg p, v, h => freeVars_rename hσ p h
  | all x p, v, h => by
      simp only [rename, freeVars, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨u, hu, rfl⟩ := freeVars_rename hσ p h.1
      refine ⟨u, ?_, rfl⟩
      simp only [freeVars, List.mem_filter, decide_eq_true_eq]
      exact ⟨hu, fun hux => h.2 (by rw [hux])⟩

end Fm

theorem Sigma1.rename {σ : ℕ → ℕ} (hσ : Injective σ) {p : Fm} (hp : Sigma1 p) : Sigma1 (p.rename σ) := by
  induction hp with
  | eq t u => exact .eq _ _
  | lt t u => exact .lt _ _
  | neq t u => exact .neq _ _
  | nlt t u => exact .nlt _ _
  | and _ _ ih1 ih2 => exact .and ih1 ih2
  | or _ _ ih1 ih2 => exact .or ih1 ih2
  | ex x _ ih => exact .ex _ ih
  | ball x t hxt _ ih =>
    refine .ball (σ x) (t.rename σ) ?_ ih
    rw [Tm.vars_rename]
    intro h
    obtain ⟨u, hu, hux⟩ := List.mem_map.1 h
    exact hxt (hσ hux ▸ hu)

/-! ### Placing a binary formula at two given variables -/

/-- A permutation of `ℕ` with `0 ↦ a`, `1 ↦ b` (for `a ≠ b`). -/
def perm2 (a b : ℕ) : Equiv.Perm ℕ := (Equiv.swap 0 a).trans (Equiv.swap (Equiv.swap 0 a 1) b)

theorem perm2_zero {a b : ℕ} (hab : a ≠ b) : perm2 a b 0 = a := by
  simp only [perm2, Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem perm2_one (a b : ℕ) : perm2 a b 1 = b := by
  simp only [perm2, Equiv.trans_apply, Equiv.swap_apply_left]

/-- `f` is represented: a standard Σ₁ formula defines `f x₀ = x₁` (semantically, in `ℕ`). -/
def Rep (f : ℕ → ℕ) : Prop :=
  ∃ G : Fm, Sigma1 G ∧ ∀ ρ : ℕ → ℕ, G.sat ρ ↔ f (ρ 0) = ρ 1

/-- A represented graph, placed at the variables `a` (input) and `b` (output). -/
theorem Rep.place {f : ℕ → ℕ} (h : Rep f) {a b : ℕ} (hab : a ≠ b) :
    ∃ G : Fm, Sigma1 G ∧ ∀ ρ : ℕ → ℕ, G.sat ρ ↔ f (ρ a) = ρ b := by
  obtain ⟨G, hG, hsat⟩ := h
  have hinj : Injective (perm2 a b) := (perm2 a b).injective
  refine ⟨G.rename (perm2 a b), hG.rename hinj, fun ρ => ?_⟩
  rw [Fm.sat_rename hinj, hsat]
  simp [perm2_zero hab, perm2_one]

/-! ### Pairing and the β-function -/

/-- `c = pair a b`. -/
def PairF (a b c : Tm) : Fm :=
  Fm.or (Fm.and (.lt a b) (.eq c (.add (.mul b b) a)))
    (Fm.and (.neg (.lt a b)) (.eq c (.add (.add (.mul a a) a) b)))

theorem sigma1_PairF (a b c : Tm) : Sigma1 (PairF a b c) :=
  .or (.and (.lt _ _) (.eq _ _)) (.and (.nlt _ _) (.eq _ _))

theorem sat_PairF (a b c : Tm) (ρ : ℕ → ℕ) :
    (PairF a b c).sat ρ ↔ c.val ρ = Nat.pair (a.val ρ) (b.val ρ) := by
  unfold PairF Nat.pair
  by_cases h : a.val ρ < b.val ρ <;> simp [h]

/-- Terms whose variables are all `< 100`. -/
def Small (t : Tm) : Prop := ∀ w ∈ t.vars, w < 100

theorem Small.val_update {t : Tm} (ht : Small t) {x : ℕ} (hx : 100 ≤ x) (ρ : ℕ → ℕ) (v : ℕ) :
    t.val (update ρ x v) = t.val ρ :=
  Tm.val_update_of_not_mem (fun h => absurd (ht x h) (by omega)) v

/-- `v = β(s, i)` (Gödel's β-function `Nat.beta`), with auxiliary variables `100, 101, 102`. -/
def BetaF (s i v : Tm) : Fm :=
  let M : Tm := .add (.mul (.succ i) (.var 101)) (.succ .zero)
  Fm.ex 100 (Fm.ex 101 (Fm.and (PairF (.var 100) (.var 101) s)
    (Fm.ex 102 (Fm.and (.eq (.var 100) (.add (.mul (.var 102) M) v)) (.lt v M)))))

theorem sigma1_BetaF (s i v : Tm) : Sigma1 (BetaF s i v) :=
  .ex _ (.ex _ (.and (sigma1_PairF _ _ _) (.ex _ (.and (.eq _ _) (.lt _ _)))))

theorem sat_BetaF {s i v : Tm} (hs : Small s) (hi : Small i) (hv : Small v) (ρ : ℕ → ℕ) :
    (BetaF s i v).sat ρ ↔ v.val ρ = Nat.beta (s.val ρ) (i.val ρ) := by
  simp only [BetaF, Fm.sat_ex, Fm.sat_and, sat_PairF, Fm.sat_eq, Fm.sat_lt, Tm.val_add, Tm.val_mul,
    Tm.val_succ, Tm.val_var, Tm.val_zero]
  simp only [hs.val_update (by norm_num : 100 ≤ 101),
    hs.val_update (le_refl 100), hi.val_update (by norm_num : 100 ≤ 102),
    hi.val_update (by norm_num : 100 ≤ 101), hi.val_update (le_refl 100),
    hv.val_update (by norm_num : 100 ≤ 102), hv.val_update (by norm_num : 100 ≤ 101),
    hv.val_update (le_refl 100), update_apply]
  simp only [show (100 : ℕ) ≠ 102 by norm_num, show (100 : ℕ) ≠ 101 by norm_num,
    show (101 : ℕ) ≠ 102 by norm_num, if_true, if_false, zero_add]
  unfold Nat.beta
  constructor
  · rintro ⟨A, B, hp, Q, hA, hlt⟩
    rw [hp, Nat.unpair_pair]
    simp only
    rw [hA, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · intro h
    refine ⟨(s.val ρ).unpair.1, (s.val ρ).unpair.2, (Nat.pair_unpair _).symm,
      (s.val ρ).unpair.1 / ((i.val ρ + 1) * (s.val ρ).unpair.2 + 1), ?_, ?_⟩
    · rw [h]; exact (Nat.div_add_mod' _ _).symm
    · rw [h]; exact Nat.mod_lt _ (Nat.succ_pos _)

/-! ### Representability of primitive recursive functions: the easy cases -/

theorem rep_zero : Rep fun _ => 0 :=
  ⟨.eq (.var 1) .zero, .eq _ _, fun ρ => by simp [eq_comm]⟩

theorem rep_succ : Rep Nat.succ :=
  ⟨.eq (.var 1) (.succ (.var 0)), .eq _ _, fun ρ => by simp [eq_comm]⟩

theorem rep_left : Rep fun n => n.unpair.1 := by
  refine ⟨Fm.ex 2 (PairF (.var 1) (.var 2) (.var 0)), .ex _ (sigma1_PairF _ _ _), fun ρ => ?_⟩
  simp only [Fm.sat_ex, sat_PairF, Tm.val_var, update_apply]
  simp only [show (0 : ℕ) ≠ 2 by norm_num, show (1 : ℕ) ≠ 2 by norm_num, if_true, if_false]
  constructor
  · rintro ⟨r, hr⟩; rw [hr, Nat.unpair_pair]
  · intro h; exact ⟨(ρ 0).unpair.2, by rw [← h, Nat.pair_unpair]⟩

theorem rep_right : Rep fun n => n.unpair.2 := by
  refine ⟨Fm.ex 2 (PairF (.var 2) (.var 1) (.var 0)), .ex _ (sigma1_PairF _ _ _), fun ρ => ?_⟩
  simp only [Fm.sat_ex, sat_PairF, Tm.val_var, update_apply]
  simp only [show (0 : ℕ) ≠ 2 by norm_num, show (1 : ℕ) ≠ 2 by norm_num, if_true, if_false]
  constructor
  · rintro ⟨r, hr⟩; rw [hr, Nat.unpair_pair]
  · intro h; exact ⟨(ρ 0).unpair.1, by rw [← h, Nat.pair_unpair]⟩

theorem rep_pair {f g : ℕ → ℕ} (hf : Rep f) (hg : Rep g) : Rep fun n => Nat.pair (f n) (g n) := by
  obtain ⟨Gf, hGf, hf⟩ := hf.place (a := 0) (b := 2) (by norm_num)
  obtain ⟨Gg, hGg, hg⟩ := hg.place (a := 0) (b := 3) (by norm_num)
  refine ⟨Fm.ex 2 (Fm.ex 3 (Fm.and Gf (Fm.and Gg (PairF (.var 2) (.var 3) (.var 1))))),
    .ex _ (.ex _ (.and hGf (.and hGg (sigma1_PairF _ _ _)))), fun ρ => ?_⟩
  simp only [Fm.sat_ex, Fm.sat_and, hf, hg, sat_PairF, Tm.val_var, update_apply]
  simp only [show (0 : ℕ) ≠ 2 by norm_num, show (0 : ℕ) ≠ 3 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
    show (1 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 3 by norm_num, if_true, if_false]
  constructor
  · rintro ⟨u, w, hu, hw, h⟩; rw [h, hu, hw]
  · intro h; exact ⟨f (ρ 0), g (ρ 0), rfl, rfl, h.symm⟩

theorem rep_comp {f g : ℕ → ℕ} (hf : Rep f) (hg : Rep g) : Rep fun n => f (g n) := by
  obtain ⟨Gg, hGg, hg⟩ := hg.place (a := 0) (b := 2) (by norm_num)
  obtain ⟨Gf, hGf, hf⟩ := hf.place (a := 2) (b := 1) (by norm_num)
  refine ⟨Fm.ex 2 (Fm.and Gg Gf), .ex _ (.and hGg hGf), fun ρ => ?_⟩
  simp only [Fm.sat_ex, Fm.sat_and, hf, hg, update_apply]
  simp only [show (0 : ℕ) ≠ 2 by norm_num, show (1 : ℕ) ≠ 2 by norm_num, if_true, if_false]
  constructor
  · rintro ⟨z, hz, h⟩; rw [hz]; exact h
  · intro h; exact ⟨g (ρ 0), rfl, h⟩

@[simp] theorem small_var {n : ℕ} (h : n < 100) : Small (.var n) := by simp [Small, Tm.vars, h]
@[simp] theorem small_zero : Small .zero := by simp [Small, Tm.vars]
@[simp] theorem small_succ {t : Tm} (h : Small t) : Small (.succ t) := by simpa [Small, Tm.vars] using h

/-! ### Primitive recursion -/

/-- The course of values of a primitive recursion. -/
def precSeq (f g : ℕ → ℕ) (z : ℕ) : ℕ → ℕ
  | 0 => f z
  | i + 1 => g (Nat.pair z (Nat.pair i (precSeq f g z i)))

theorem precSeq_eq (f g : ℕ → ℕ) (z : ℕ) : ∀ i,
    precSeq f g z i = Nat.rec (motive := fun _ => ℕ) (f z) (fun y IH => g (Nat.pair z (Nat.pair y IH))) i
  | 0 => rfl
  | i + 1 => by simp only [precSeq, precSeq_eq f g z i]

theorem rep_prec {f g : ℕ → ℕ} (hf : Rep f) (hg : Rep g) :
    Rep (Nat.unpaired fun z n => n.rec (f z) fun y IH => g (Nat.pair z (Nat.pair y IH))) := by
  obtain ⟨Gf, hGf, hf⟩ := hf.place (a := 2) (b := 6) (by norm_num)
  obtain ⟨Gg, hGg, hg⟩ := hg.place (a := 9) (b := 7) (by norm_num)
  let Step : Fm := Fm.ex 6 (Fm.ex 7 (Fm.ex 8 (Fm.ex 9 (Fm.and (BetaF (.var 4) (.var 5) (.var 6))
    (Fm.and (PairF (.var 5) (.var 6) (.var 8)) (Fm.and (PairF (.var 2) (.var 8) (.var 9))
      (Fm.and Gg (BetaF (.var 4) (.succ (.var 5)) (.var 7)))))))))
  let Base : Fm := Fm.ex 6 (Fm.and (BetaF (.var 4) .zero (.var 6)) Gf)
  let G : Fm := Fm.ex 2 (Fm.ex 3 (Fm.ex 4 (Fm.and (PairF (.var 2) (.var 3) (.var 0))
    (Fm.and Base (Fm.and (Fm.bAll 5 (.var 3) Step) (BetaF (.var 4) (.var 3) (.var 1)))))))
  have hS : Sigma1 Step := .ex _ (.ex _ (.ex _ (.ex _ (.and (sigma1_BetaF _ _ _) (.and (sigma1_PairF _ _ _)
    (.and (sigma1_PairF _ _ _) (.and hGg (sigma1_BetaF _ _ _))))))))
  have hB : Sigma1 Base := .ex _ (.and (sigma1_BetaF _ _ _) hGf)
  have hG : Sigma1 G := .ex _ (.ex _ (.ex _ (.and (sigma1_PairF _ _ _) (.and hB
    (.and (.ball 5 (.var 3) (by simp [Tm.vars]) hS) (sigma1_BetaF _ _ _))))))
  have b1 : ∀ ρ, (BetaF (.var 4) (.var 5) (.var 6)).sat ρ ↔ ρ 6 = Nat.beta (ρ 4) (ρ 5) := fun ρ =>
    sat_BetaF (by simp) (by simp) (by simp) ρ
  have b2 : ∀ ρ, (BetaF (.var 4) (.succ (.var 5)) (.var 7)).sat ρ ↔ ρ 7 = Nat.beta (ρ 4) (ρ 5 + 1) :=
    fun ρ => sat_BetaF (by simp) (by simp) (by simp) ρ
  have b3 : ∀ ρ, (BetaF (.var 4) .zero (.var 6)).sat ρ ↔ ρ 6 = Nat.beta (ρ 4) 0 := fun ρ =>
    sat_BetaF (by simp) (by simp) (by simp) ρ
  have b4 : ∀ ρ, (BetaF (.var 4) (.var 3) (.var 1)).sat ρ ↔ ρ 1 = Nat.beta (ρ 4) (ρ 3) := fun ρ =>
    sat_BetaF (by simp) (by simp) (by simp) ρ
  have hStep : ∀ ρ : ℕ → ℕ, Step.sat ρ ↔
      Nat.beta (ρ 4) (ρ 5 + 1) = g (Nat.pair (ρ 2) (Nat.pair (ρ 5) (Nat.beta (ρ 4) (ρ 5)))) := by
    intro ρ
    simp only [Step, Fm.sat_ex, Fm.sat_and, b1, b2, sat_PairF, hg, Tm.val_var, update_apply,
      Nat.reduceEqDiff, ↓reduceIte]
    constructor
    · rintro ⟨u, w, c1, c2, hu, hc1, hc2, hgw, hw⟩
      rw [← hw, ← hgw, hc2, hc1, hu]
    · intro h
      exact ⟨_, _, _, _, rfl, rfl, rfl, h.symm, rfl⟩
  have hBase : ∀ ρ : ℕ → ℕ, Base.sat ρ ↔ Nat.beta (ρ 4) 0 = f (ρ 2) := by
    intro ρ
    simp only [Base, Fm.sat_ex, Fm.sat_and, b3, hf, update_apply, Nat.reduceEqDiff, ↓reduceIte]
    constructor
    · rintro ⟨u, hu, hfu⟩; rw [← hu, hfu]
    · intro h; exact ⟨_, rfl, h.symm⟩
  refine ⟨G, hG, fun ρ => ?_⟩
  have key : G.sat ρ ↔ ∃ z n s, ρ 0 = Nat.pair z n ∧ Nat.beta s 0 = f z ∧
      (∀ i, i < n → Nat.beta s (i + 1) = g (Nat.pair z (Nat.pair i (Nat.beta s i)))) ∧
      ρ 1 = Nat.beta s n := by
    simp only [G, Fm.sat_ex, Fm.sat_and, sat_PairF, hBase, Fm.sat_bAll, hStep, b4, Tm.val_var,
      update_apply, Nat.reduceEqDiff, ↓reduceIte]
  rw [key]
  simp only [Nat.unpaired]
  constructor
  · rintro ⟨z, n, s, hx, h0, hs, hy⟩
    have hseq : ∀ i, i ≤ n → Nat.beta s i = precSeq f g z i := by
      intro i hi
      induction i with
      | zero => exact h0
      | succ i ih => rw [hs i (by omega), ih (by omega)]; rfl
    rw [hx, Nat.unpair_pair, hy, hseq n le_rfl, precSeq_eq]
  · intro h
    let z := (ρ 0).unpair.1
    let n := (ρ 0).unpair.2
    let l : List ℕ := List.ofFn fun j : Fin (n + 1) => precSeq f g z j
    have hβ : ∀ i, i ≤ n → Nat.beta (Nat.unbeta l) i = precSeq f g z i := by
      intro i hi
      have hlen : i < l.length := by simp only [l, List.length_ofFn]; omega
      rw [show i = (⟨i, hlen⟩ : Fin l.length).1 from rfl, Nat.beta_unbeta_coe l ⟨i, hlen⟩]
      exact List.getElem_ofFn ..
    refine ⟨z, n, Nat.unbeta l, (Nat.pair_unpair _).symm, hβ 0 (Nat.zero_le _), fun i hi => ?_, ?_⟩
    · rw [hβ (i + 1) hi, hβ i hi.le]; rfl
    · rw [hβ n le_rfl, precSeq_eq, ← h]

/-- **Representability of primitive recursive functions.** -/
theorem rep_of_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) : Rep f := by
  induction hf with
  | zero => exact rep_zero
  | succ => exact rep_succ
  | left => exact rep_left
  | right => exact rep_right
  | pair _ _ ih1 ih2 => exact rep_pair ih1 ih2
  | comp _ _ ih1 ih2 => exact rep_comp ih1 ih2
  | prec _ _ ih1 ih2 => exact rep_prec ih1 ih2

/-! ### Closing off extra free variables with `∃` -/

/-- Existential closure over a list of variables. -/
def exClose : List ℕ → Fm → Fm
  | [], p => p
  | v :: L, p => Fm.ex v (exClose L p)

theorem sigma1_exClose {p : Fm} (hp : Sigma1 p) : ∀ L, Sigma1 (exClose L p)
  | [] => hp
  | _ :: L => .ex _ (sigma1_exClose hp L)

theorem sat_exClose {p : Fm} {P : ℕ → ℕ → Prop} (hp : ∀ ρ, p.sat ρ ↔ P (ρ 0) (ρ 1)) :
    ∀ L : List ℕ, (∀ v ∈ L, v ≠ 0 ∧ v ≠ 1) → ∀ ρ, (exClose L p).sat ρ ↔ P (ρ 0) (ρ 1)
  | [], _, ρ => hp ρ
  | v :: L, hL, ρ => by
      have hv := hL v List.mem_cons_self
      simp only [exClose, Fm.sat_ex, sat_exClose hp L (fun w hw => hL w (List.mem_cons_of_mem _ hw))]
      simp only [update_of_ne hv.1.symm, update_of_ne hv.2.symm]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

theorem freeVars_exClose {p : Fm} : ∀ (L : List ℕ) {v : ℕ}, v ∈ (exClose L p).freeVars →
    v ∈ p.freeVars ∧ v ∉ L
  | [], v, h => ⟨h, by simp⟩
  | w :: L, v, h => by
      simp only [exClose, Fm.ex, Fm.freeVars, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := freeVars_exClose L h.1
      exact ⟨h1, by simp [h2, h.2]⟩

/-- A Σ₁ formula whose truth depends only on `x₀, x₁` can be closed to have free variables among them. -/
theorem close_sigma1 {G : Fm} (hG : Sigma1 G) {P : ℕ → ℕ → Prop} (hsat : ∀ ρ, G.sat ρ ↔ P (ρ 0) (ρ 1)) :
    ∃ G' : Fm, Sigma1 G' ∧ (∀ v ∈ G'.freeVars, v = 0 ∨ v = 1) ∧ ∀ ρ, G'.sat ρ ↔ P (ρ 0) (ρ 1) := by
  let L := G.freeVars.filter fun v => decide (v ≠ 0 ∧ v ≠ 1)
  have hL : ∀ v ∈ L, v ≠ 0 ∧ v ≠ 1 := fun v hv => by simpa [L] using (List.mem_filter.1 hv).2
  refine ⟨exClose L G, sigma1_exClose hG L, fun v hv => ?_, sat_exClose hsat L hL⟩
  obtain ⟨h1, h2⟩ := freeVars_exClose L hv
  by_contra hne
  have hne' : v ≠ 0 ∧ v ≠ 1 := by omega
  exact h2 (List.mem_filter.2 ⟨h1, by simpa using hne'⟩)

/-! ### Computable predicates are Σ₁ -/

/-- **Kleene normal form**: every computable binary predicate on `ℕ` is defined by a standard Σ₁ formula
with free variables among `x₀, x₁`. -/
theorem sigma1_of_computablePred {P : ℕ → ℕ → Prop} (hP : ComputablePred fun p : ℕ × ℕ => P p.1 p.2) :
    ∃ G : Fm, Sigma1 G ∧ (∀ v ∈ G.freeVars, v = 0 ∨ v = 1) ∧ ∀ ρ, G.sat ρ ↔ P (ρ 0) (ρ 1) := by
  obtain ⟨D, hc⟩ := hP
  let c : ℕ → ℕ := fun m => bif @decide (P m.unpair.1 m.unpair.2) (D (m.unpair.1, m.unpair.2)) then 1 else 0
  have hcc : Computable c :=
    Computable.cond (hc.comp Computable.unpair) (Computable.const 1) (Computable.const 0)
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hcc.partrec)
  let E : ℕ → ℕ := fun q => Encodable.encode (Nat.Partrec.Code.evaln q.unpair.1 e q.unpair.2)
  have hE : Nat.Primrec E := by
    have h1 : Primrec fun q : ℕ => ((q.unpair.1, e), q.unpair.2) :=
      (Primrec.pair (Primrec.fst.comp Primrec.unpair) (Primrec.const e)).pair
        (Primrec.snd.comp Primrec.unpair)
    exact Primrec.nat_iff.1 (Primrec.encode.comp (Nat.Partrec.Code.primrec_evaln.comp h1))
  obtain ⟨GE, hGE, hGEs⟩ := (rep_of_primrec hE).place (a := 4) (b := 5) (by norm_num)
  have key : ∀ n s : ℕ, P n s ↔ ∃ k, E (Nat.pair k (Nat.pair n s)) = 2 := by
    intro n s
    have hc1 : P n s → c (Nat.pair n s) = 1 := fun h => by
      have h' : P (Nat.unpair (Nat.pair n s)).1 (Nat.unpair (Nat.pair n s)).2 := by
        rw [Nat.unpair_pair]; exact h
      have hd : @decide _ (D ((Nat.pair n s).unpair.1, (Nat.pair n s).unpair.2)) = true :=
        @decide_eq_true _ (D _) h'
      simp only [c, hd, cond_true]
    have hc0 : ¬ P n s → c (Nat.pair n s) = 0 := fun h => by
      have h' : ¬ P (Nat.unpair (Nat.pair n s)).1 (Nat.unpair (Nat.pair n s)).2 := by
        rw [Nat.unpair_pair]; exact h
      have hd : @decide _ (D ((Nat.pair n s).unpair.1, (Nat.pair n s).unpair.2)) = false :=
        @decide_eq_false _ (D _) h'
      simp only [c, hd, cond_false]
    constructor
    · intro h
      have h1 : (1 : ℕ) ∈ e.eval (Nat.pair n s) := by
        rw [he]; simp [hc1 h]
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 h1
      exact ⟨k, by simp only [E, Nat.unpair_pair, Option.mem_def.1 hk]; rfl⟩
    · rintro ⟨k, hk⟩
      simp only [E, Nat.unpair_pair] at hk
      have hk' : Nat.Partrec.Code.evaln k e (Nat.pair n s) = some 1 := by
        cases hev : Nat.Partrec.Code.evaln k e (Nat.pair n s) with
        | none => rw [hev] at hk; simp at hk
        | some y => rw [hev] at hk; simp at hk; rw [hk]
      have h1 : (1 : ℕ) ∈ e.eval (Nat.pair n s) :=
        Nat.Partrec.Code.evaln_complete.2 ⟨k, Option.mem_def.2 hk'⟩
      rw [he] at h1
      simp only [PFun.coe_val, Part.mem_some_iff] at h1
      by_contra hn
      rw [hc0 hn] at h1
      exact absurd h1 (by norm_num)
  let G0 : Fm := Fm.ex 2 (Fm.ex 3 (Fm.ex 4 (Fm.ex 5 (Fm.and (PairF (.var 0) (.var 1) (.var 3))
    (Fm.and (PairF (.var 2) (.var 3) (.var 4)) (Fm.and GE (.eq (.var 5) (Tm.num 2))))))))
  have hG0 : Sigma1 G0 := .ex _ (.ex _ (.ex _ (.ex _ (.and (sigma1_PairF _ _ _)
    (.and (sigma1_PairF _ _ _) (.and hGE (.eq _ _)))))))
  refine close_sigma1 hG0 fun ρ => ?_
  rw [key]
  simp only [G0, Fm.sat_ex, Fm.sat_and, sat_PairF, hGEs, Fm.sat_eq, Tm.val_var, Tm.val_num, update_apply,
    Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · rintro ⟨k, m, q, w, hm, hq, hEq, hw⟩
    exact ⟨k, by rw [← hw, ← hEq, hq, hm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, _, _, _, rfl, rfl, rfl, hk⟩

end PAIndep
