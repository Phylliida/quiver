import QuiverMutation.FPSTDec.GridQuiver
import QuiverMutation.FPSTDec.Order

/-!
# The order `o(B₀)` of the square grid

Notes: `docs/formalization-survey/fpdec/THEOREM-S-PLAN.md` §E; astraprover's proof
(`docs/prover-prompts-2026-12-08/P1-PROOF.md` §3).

`run p q c0 hs G m` applies `m` batches of classes `c0, c0 + 1, …` (type `hs`) to a grid function. With
`a = p + 1`, `b = q + 1`, `n = a + b`:
* `run_fwd_end` (`M_{0,a} = -R_i` on `P`), `run_bwd_end` (backward runs of length `b` give `-R_j`), `run_neg`,
  `run_Ri`/`run_Rj` (stage shifts), `run_undo` (inverse runs), **`run_n`** (`M_{0,n} = R = R_j R_i` on `P`),
  `run_ln`, **`run_neg_coord`** (for `0 < r < n` a negative coordinate).
* `floop`: the loop `f = R_i ∘ M_{0,a}` at `B₀ = gridBs p q 0`; `floop_neg` (`f = -id` on `P`);
  **`sigP_one_iff`**: `f^k = id` on `P` iff `condAB a b k`.
* `condAB_iff`: `condAB a b k ↔ ordAB a b ∣ k`, where `ordAB a b = b + 2` (`a = 2`), `a + 2` (`b = 2`),
  `2 (a + b) / gcd(a, b)` otherwise.
* **`hasOrd_grid`**: `HasOrd (gridBs p q 0) (ordAB (p + 1) (q + 1))` (at least two vertices).
-/

namespace QuiverMutation.FPSTDec

open QuiverMutation

section run

variable (p q : ℕ)

/-- Box support. -/
abbrev Supp (G : GV) : Prop := ∀ v, ¬ InBox p q v → G v = 0

/-- Runs of batches. -/
def run (c0 : ℕ) (hs : Bool) (G : GV) : ℕ → GV
  | 0 => G
  | m + 1 => bat p q (c0 + m) hs (run c0 hs G m)

@[simp] lemma run_zero (c0 : ℕ) (hs : Bool) (G : GV) : run p q c0 hs G 0 = G := rfl

lemma run_succ (c0 : ℕ) (hs : Bool) (G : GV) (m : ℕ) :
    run p q c0 hs G (m + 1) = bat p q (c0 + m) hs (run p q c0 hs G m) := rfl

lemma run_one (c0 : ℕ) (hs : Bool) (G : GV) : run p q c0 hs G 1 = bat p q c0 hs G := rfl

lemma run_true_eq_fwd (c0 : ℕ) (G : GV) : ∀ m, run p q c0 true G m = fwd p q c0 G m
  | 0 => rfl
  | m + 1 => by rw [run_succ, run_true_eq_fwd c0 G m]; rfl

lemma bat_supp (c : ℕ) (hs : Bool) (G : GV) : Supp p q (bat p q c hs G) := fun v hv => by
  simp [bat, hv]

lemma run_supp (c0 : ℕ) (hs : Bool) (G : GV) (hG : Supp p q G) : ∀ m, Supp p q (run p q c0 hs G m)
  | 0 => hG
  | _ + 1 => bat_supp p q _ _ _

lemma bat_congr {c c' : ℕ} (h : c % 2 = c' % 2) (hs : Bool) : bat p q c hs = bat p q c' hs := by
  funext G v; simp only [bat, h]

lemma run_congr {c0 c1 : ℕ} (h : c0 % 2 = c1 % 2) (hs : Bool) (G : GV) :
    ∀ m, run p q c0 hs G m = run p q c1 hs G m
  | 0 => rfl
  | m + 1 => by
    rw [run_succ, run_succ, run_congr h hs G m, bat_congr p q (c := c0 + m) (c' := c1 + m) (by omega)]

lemma run_add (c0 : ℕ) (hs : Bool) (G : GV) (m1 : ℕ) :
    ∀ m2, run p q c0 hs G (m1 + m2) = run p q (c0 + m1) hs (run p q c0 hs G m1) m2
  | 0 => rfl
  | m2 + 1 => by rw [← add_assoc, run_succ, run_succ, run_add c0 hs G m1 m2, add_assoc]

lemma fh_neg (b : Bool) (z : ℤ) : fh b (-z) = -fh (!b) z := by cases b <;> simp [fh]

lemma bat_neg (c : ℕ) (hs : Bool) (G : GV) : bat p q c hs (-G) = -bat p q c (!hs) G := by
  funext v; simp only [bat, Pi.neg_apply, fh_neg, Bool.not_not]; split_ifs <;> ring

lemma run_neg (c0 : ℕ) (hs : Bool) (G : GV) : ∀ m, run p q c0 hs (-G) m = -run p q c0 (!hs) G m
  | 0 => rfl
  | m + 1 => by rw [run_succ, run_succ, run_neg c0 hs G m, bat_neg]

lemma bat_cls {c : ℕ} {hs : Bool} {G : GV} {i j : ℕ} (hv : InBox p q (i, j)) (hc : (i + j) % 2 = c % 2) :
    bat p q c hs G (i, j) = -G (i, j) := by
  simp only [bat, if_pos hv]; rw [if_pos hc]

lemma bat_ncls {c : ℕ} {hs : Bool} {G : GV} {i j : ℕ} (hv : InBox p q (i, j)) (hc : (i + j) % 2 ≠ c % 2) :
    bat p q c hs G (i, j) = G (i, j) + fh hs (G (i - 1, j)) + fh hs (G (i + 1, j)) +
      fh (!hs) (G (i, j - 1)) + fh (!hs) (G (i, j + 1)) := by
  simp only [bat, if_pos hv]; rw [if_neg hc]

lemma bat_nbr (c : ℕ) (hs : Bool) (G : GV) (hG : Supp p q G) (w : ℕ × ℕ) (hw : (w.1 + w.2) % 2 = c % 2) :
    bat p q c hs G w = -G w := by
  by_cases h : InBox p q w
  · exact bat_cls p q h hw
  · rw [bat_supp p q c hs G w h, hG w h, neg_zero]

lemma bat_undo (c : ℕ) (G : GV) (hG : Supp p q G) : bat p q c false (bat p q c true G) = G := by
  funext v
  obtain ⟨i, j⟩ := v
  by_cases hv : InBox p q (i, j)
  · have hv' := hv
    obtain ⟨h1, h2, h3, h4⟩ := hv'
    simp only at h1 h2 h3 h4
    by_cases hc : (i + j) % 2 = c % 2
    · rw [bat_cls p q hv hc, bat_cls p q hv hc, neg_neg]
    · have e1 := bat_nbr p q c true G hG (i - 1, j) (by simp only; omega)
      have e2 := bat_nbr p q c true G hG (i + 1, j) (by simp only; omega)
      have e3 := bat_nbr p q c true G hG (i, j - 1) (by simp only; omega)
      have e4 := bat_nbr p q c true G hG (i, j + 1) (by simp only; omega)
      rw [bat_ncls p q hv hc, e1, e2, e3, e4, bat_ncls p q hv hc]
      simp only [fh, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false, neg_neg]
      ring
  · rw [bat_supp p q c false _ _ hv, hG _ hv]

/-- Inverse runs: the batches of a run undone in reverse order. -/
lemma run_undo (G : GV) (hG : Supp p q G) : ∀ s c c', (c' + 1) % 2 = (c + s) % 2 →
    run p q c' false (run p q c true G s) s = G
  | 0, _, _, _ => rfl
  | s + 1, c, c', h => by
    rw [run_succ p q c true G s, add_comm s 1, run_add, run_one,
      bat_congr p q (c := c') (c' := c + s) (by omega), bat_undo p q _ _ (run_supp p q c true G hG s)]
    exact run_undo G hG s c (c' + 1) (by omega)

lemma run_tr (c0 : ℕ) (G : GV) : ∀ s, run p q c0 false G s = tr (run q p c0 true (tr G) s)
  | 0 => rfl
  | s + 1 => by rw [run_succ, run_tr c0 G s, bat_transpose, tr_tr, run_succ]

lemma inBox_Ri_not {v : ℕ × ℕ} (h : ¬ InBox p q v) : ¬ InBox p q (Ri p v) := fun h' => h (inBox_Ri.mp h')
lemma inBox_Rj_not {v : ℕ × ℕ} (h : ¬ InBox p q v) : ¬ InBox p q (Rj q v) := fun h' => h (inBox_Rj.mp h')

lemma supp_Ri {G : GV} (hG : Supp p q G) : Supp p q (G ∘ Ri p) := fun _ hv => hG _ (inBox_Ri_not p q hv)
lemma supp_Rj {G : GV} (hG : Supp p q G) : Supp p q (G ∘ Rj q) := fun _ hv => hG _ (inBox_Rj_not p q hv)

lemma supp_neg {G : GV} (hG : Supp p q G) : Supp p q (-G) := fun v hv => by simp [hG v hv]

/-- `M_{0,a} = -R_i` on `P` (any start class). -/
theorem run_fwd_end (c0 : ℕ) (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v) :
    run p q c0 true G (p + 1) = -(G ∘ Ri p) := by
  funext v
  by_cases hv : InBox p q v
  · obtain ⟨r, j⟩ := v
    rw [run_true_eq_fwd, fwd_end p q c0 G hG hnn r j hv]; rfl
  · rw [run_supp p q c0 true G hG _ v hv]; simp [hG _ (inBox_Ri_not p q hv)]

/-- Backward runs of length `b`: `-R_j` on `P` (any start class). -/
theorem run_bwd_end (c0 : ℕ) (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v) :
    run p q c0 false G (q + 1) = -(G ∘ Rj q) := by
  rw [run_tr, run_fwd_end q p c0 (tr G) (tr_supp hG) (fun v => hnn _)]
  funext v; rfl

theorem run_Ri (c0 : ℕ) (hs : Bool) (G : GV) (hG : Supp p q G) :
    ∀ m, run p q c0 hs (G ∘ Ri p) m = run p q (c0 + p + 1) hs G m ∘ Ri p
  | 0 => rfl
  | m + 1 => by
    rw [run_succ, run_Ri c0 hs G hG m, bat_Ri p q _ hs _ (run_supp p q _ hs G hG m), run_succ,
      show c0 + m + p + 1 = c0 + p + 1 + m by omega]

theorem run_Rj (c0 : ℕ) (hs : Bool) (G : GV) (hG : Supp p q G) :
    ∀ m, run p q c0 hs (G ∘ Rj q) m = run p q (c0 + q + 1) hs G m ∘ Rj q
  | 0 => rfl
  | m + 1 => by
    rw [run_succ, run_Rj c0 hs G hG m, bat_Rj p q _ hs _ (run_supp p q _ hs G hG m), run_succ,
      show c0 + m + q + 1 = c0 + q + 1 + m by omega]

lemma supp_Ri_iter : ∀ (k : ℕ) {G : GV}, Supp p q G → Supp p q (G ∘ (Ri p)^[k])
  | 0, _, hG => hG
  | k + 1, G, hG => by
    rw [Function.iterate_succ, ← Function.comp_assoc]; exact supp_Ri p q (supp_Ri_iter k hG)

theorem run_Ri_iter (c0 : ℕ) (hs : Bool) : ∀ (k : ℕ) (G : GV), Supp p q G → ∀ m,
    run p q c0 hs (G ∘ (Ri p)^[k]) m = run p q (c0 + k * (p + 1)) hs G m ∘ (Ri p)^[k]
  | 0, G, _, m => by simp
  | k + 1, G, hG, m => by
    rw [Function.iterate_succ, ← Function.comp_assoc, run_Ri p q c0 hs _ (supp_Ri_iter p q k hG) m]
    have := run_Ri_iter (c0 + p + 1) hs k G hG m
    rw [this, show c0 + p + 1 + k * (p + 1) = c0 + (k + 1) * (p + 1) by ring]
    rfl

/-- **`M_{0,n} = R` on `P`.** -/
theorem run_n (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v) :
    run p q 0 true G (p + 1 + (q + 1)) = G ∘ (Rj q ∘ Ri p) := by
  rw [run_add, run_fwd_end p q 0 G hG hnn, zero_add, show -(G ∘ Ri p) = (-G) ∘ Ri p from rfl,
    run_Ri p q _ true _ (supp_neg p q hG), run_neg, Bool.not_true, run_bwd_end p q _ G hG hnn]
  funext v; simp

theorem run_ln (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v) : ∀ l r,
    run p q 0 true G (l * (p + 1 + (q + 1)) + r) = run p q 0 true G r ∘ (Rj q ∘ Ri p)^[l]
  | 0, r => by simp
  | l + 1, r => by
    rw [show (l + 1) * (p + 1 + (q + 1)) + r = (p + 1 + (q + 1)) + (l * (p + 1 + (q + 1)) + r) by ring,
      run_add, run_n p q G hG hnn, zero_add, show G ∘ (Rj q ∘ Ri p) = (G ∘ Rj q) ∘ Ri p from rfl,
      run_Ri p q _ true _ (supp_Rj p q hG), run_Rj p q _ true _ hG,
      run_congr p q (c0 := p + 1 + (q + 1) + p + 1 + q + 1) (c1 := 0) (by omega), run_ln G hG hnn l r,
      Function.iterate_succ]
    rfl

theorem run_false_neg (c0 : ℕ) (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v)
    (hpos : ∀ v, InBox p q v → 0 < G v) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q)
    (s : ℕ) (hs0 : 0 < s) (hs : s ≤ q + 1) : ∃ v, InBox p q v ∧ run p q c0 false G s v < 0 := by
  obtain ⟨v, hv, hneg⟩ := fwd_neg q p c0 (tr G) (tr_supp hG) (fun v => hnn _)
    (fun v hv => hpos _ (inBox_swap.mp hv)) hq hp (by rwa [mul_comm]) s hs0 hs
  exact ⟨(v.2, v.1), inBox_swap.mpr (by simpa using hv), by rw [run_tr, run_true_eq_fwd]; exact hneg⟩

lemma Rj_Rj {v : ℕ × ℕ} (h : v.2 ≤ q + 1) : Rj q (Rj q v) = v := by
  obtain ⟨v1, v2⟩ := v; simp only at h; unfold Rj; ext <;> simp; omega

/-- **Negative coordinates**: for `0 < r < n`, `M_{0,r}` sends a strictly positive vector outside `P`. -/
theorem run_neg_coord (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v)
    (hpos : ∀ v, InBox p q v → 0 < G v) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q)
    (r : ℕ) (hr0 : 0 < r) (hrn : r < p + 1 + (q + 1)) : ∃ v, InBox p q v ∧ run p q 0 true G r v < 0 := by
  by_cases hr : r ≤ p + 1
  · obtain ⟨v, hv, h⟩ := fwd_neg p q 0 G hG hnn hpos hp hq h2 r hr0 hr
    exact ⟨v, hv, by rw [run_true_eq_fwd]; exact h⟩
  · set s := p + 1 + (q + 1) - r with hs_def
    have hs : r + s = p + 1 + (q + 1) := by omega
    have e1 := run_n p q G hG hnn
    rw [← hs, run_add, zero_add] at e1
    have e2 := run_undo p q (run p q 0 true G r) (run_supp p q 0 true G hG r) s r (p + q + 3) (by omega)
    rw [e1, show G ∘ (Rj q ∘ Ri p) = (G ∘ Rj q) ∘ Ri p from rfl, run_Ri p q _ false _ (supp_Rj p q hG),
      run_Rj p q _ false _ hG] at e2
    obtain ⟨v, hv, hneg⟩ := run_false_neg p q (p + q + 3 + p + 1 + q + 1) G hG hnn hpos hp hq h2 s
      (by omega) (by omega)
    refine ⟨Ri p (Rj q v), inBox_Ri.mpr (inBox_Rj.mpr hv), ?_⟩
    have hv' := hv; obtain ⟨_, h12, _, h22⟩ := hv'
    rw [← e2]
    simp only [Function.comp]
    rw [Ri_Ri p (show (Rj q v).1 ≤ p + 1 by unfold Rj; simp only; omega), Rj_Rj q (show v.2 ≤ q + 1 by omega)]
    exact hneg

end run

/-! ### Box maps -/

section boxmaps

variable (p q : ℕ)

lemma Ri_iter : ∀ (k : ℕ) (v : ℕ × ℕ), v.1 ≤ p + 1 →
    (Ri p)^[k] v = (if k % 2 = 1 then p + 1 - v.1 else v.1, v.2)
  | 0, v, _ => by simp
  | k + 1, v, hv => by
    rw [Function.iterate_succ_apply', Ri_iter k v hv]
    unfold Ri; ext <;> simp only <;> split_ifs <;> omega

lemma R_iter : ∀ (l : ℕ) (v : ℕ × ℕ), v.1 ≤ p + 1 → v.2 ≤ q + 1 →
    (Rj q ∘ Ri p)^[l] v = (if l % 2 = 1 then p + 1 - v.1 else v.1, if l % 2 = 1 then q + 1 - v.2 else v.2)
  | 0, v, _, _ => by simp
  | l + 1, v, h1, h2 => by
    rw [Function.iterate_succ_apply', R_iter l v h1 h2]
    unfold Ri Rj; ext <;> simp only [Function.comp] <;> split_ifs <;> omega

/-- The combined box map. -/
def Tm (e1 e2 : Prop) [Decidable e1] [Decidable e2] (v : ℕ × ℕ) : ℕ × ℕ :=
  (if e1 then p + 1 - v.1 else v.1, if e2 then q + 1 - v.2 else v.2)

lemma boxmap (k l : ℕ) (v : ℕ × ℕ) (hv : InBox p q v) :
    (Rj q ∘ Ri p)^[l] ((Ri p)^[k] v) = Tm p q ((k + l) % 2 = 1) (l % 2 = 1) v := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  rw [Ri_iter p k v (by omega), R_iter p q l _ (by simp only; split_ifs <;> omega) (by simp only; omega)]
  unfold Tm; ext <;> simp only <;> split_ifs <;> omega

lemma Tm_box (e1 e2 : Prop) [Decidable e1] [Decidable e2] {v : ℕ × ℕ} (hv : InBox p q v) : InBox p q (Tm p q e1 e2 v) := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  unfold Tm InBox; split_ifs <;> simp only <;> omega

lemma Tm_Tm (e1 e2 : Prop) [Decidable e1] [Decidable e2] {v : ℕ × ℕ} (hv : InBox p q v) : Tm p q e1 e2 (Tm p q e1 e2 v) = v := by
  obtain ⟨h1, h2, h3, h4⟩ := hv
  unfold Tm; ext <;> simp only <;> split_ifs <;> omega

end boxmaps

/-! ### The loop `f = R_i ∘ M_{0,a}` -/

section loop

variable (p q : ℕ)

/-- The stage lists `0, 1, …, m - 1`. -/
def stages (m : ℕ) : List (Fin (p * q)) := (List.range m).flatMap (cls p q)

lemma stages_succ (m : ℕ) : stages p q (m + 1) = stages p q m ++ cls p q m := by
  simp [stages, List.range_succ, List.flatMap_append]

theorem mutateSeq_stages : ∀ m, mutateSeq (stages p q m) (gridBs p q 0) = gridBs p q m
  | 0 => rfl
  | m + 1 => by rw [stages_succ, mutateSeq_append, mutateSeq_stages m, mut_stage]

theorem tropSeq_stages (x : Fin (p * q) → ℤ) :
    ∀ m, tropSeq (gridBs p q 0) (stages p q m) x = ofG p q (run p q 0 true (toG p q x) m)
  | 0 => by simp [stages]
  | m + 1 => by
    rw [stages_succ, tropSeq_append, mutateSeq_stages, tropSeq_stages x m, trop_stage,
      toG_ofG p q _ (run_supp p q 0 true _ (toG_supp p q x) m), run_succ, zero_add]

/-- The grid form of the loop. -/
def fG (H : GV) : GV := run p q 0 true H (p + 1) ∘ Ri p

lemma supp_fG (H : GV) : Supp p q (fG p q H) := supp_Ri p q (bat_supp p q _ _ _)

/-- The loop `f = R_i ∘ M_{0,a}` at `B₀`. -/
def floop (x : Fin (p * q) → ℤ) : Fin (p * q) → ℤ :=
  tropSeq (gridBs p q 0) (stages p q (p + 1)) x ∘ (RiP p q).symm

theorem floop_pathMap : PathMap (gridBs p q 0) (gridBs p q 0) (floop p q)
    ((Equiv.Perm.sign (RiP p q) : ℤ) * (-1) ^ (stages p q (p + 1)).length) :=
  ⟨stages p q (p + 1), RiP p q, by rw [mutateSeq_stages, relabel_Ri, zero_add], fun _ => rfl, rfl⟩

lemma floop_eq (x : Fin (p * q) → ℤ) : floop p q x = ofG p q (fG p q (toG p q x)) := by
  funext k
  simp only [floop, Function.comp, tropSeq_stages, RiP_symm, ofG, crd_RiP, fG]

lemma floop_iter : ∀ (k : ℕ) (x : Fin (p * q) → ℤ), (floop p q)^[k] x = ofG p q ((fG p q)^[k] (toG p q x))
  | 0, x => by simp
  | k + 1, x => by
    rw [Function.iterate_succ_apply', floop_iter k x, floop_eq, Function.iterate_succ_apply']
    congr 2
    apply toG_ofG
    cases k with
    | zero => exact toG_supp p q x
    | succ k => rw [Function.iterate_succ_apply']; exact supp_fG p q _

theorem fG_iter (G : GV) (hG : Supp p q G) :
    ∀ k, (fG p q)^[k] G = run p q 0 true G (k * (p + 1)) ∘ (Ri p)^[k]
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', fG_iter G hG k, fG,
      run_Ri_iter p q 0 true k _ (run_supp p q 0 true G hG _) (p + 1), zero_add]
    have := run_add p q 0 true G (k * (p + 1)) (p + 1)
    rw [zero_add] at this
    rw [← this, Function.iterate_succ, Nat.succ_mul]
    rfl

theorem fG_iter_formula (G : GV) (hG : Supp p q G) (hnn : ∀ v, 0 ≤ G v) (k : ℕ) :
    (fG p q)^[k] G = run p q 0 true G (k * (p + 1) % (p + 1 + (q + 1))) ∘
      ((Rj q ∘ Ri p)^[k * (p + 1) / (p + 1 + (q + 1))] ∘ (Ri p)^[k]) := by
  have h := run_ln p q G hG hnn (k * (p + 1) / (p + 1 + (q + 1))) (k * (p + 1) % (p + 1 + (q + 1)))
  rw [Nat.div_add_mod'] at h
  rw [fG_iter p q G hG k, h]
  rfl

lemma toG_nn {x : Fin (p * q) → ℤ} (hx : NN x) : ∀ v, 0 ≤ toG p q x v := fun v => by
  unfold toG; split_ifs
  · exact hx _
  · exact le_rfl

theorem floop_neg : SigP (-1) (floop p q) := by
  intro x hx
  rw [floop_eq, fG, run_fwd_end p q 0 _ (toG_supp p q x) (toG_nn p q hx)]
  funext k
  have hb := crd_box p q k
  simp only [ofG, Function.comp, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
  rw [Ri_Ri p (by unfold InBox at hb; omega), toG_crd]

end loop

/-! ### Arithmetic -/

/-- The criterion for `f^k = id` on `P` (`a = p + 1`, `b = q + 1`, `l = k a / (a + b)`). -/
def condAB (a b k : ℕ) : Prop :=
  (a + b) ∣ k * a ∧ ((k + k * a / (a + b)) % 2 = 0 ∨ a = 2) ∧ ((k * a / (a + b)) % 2 = 0 ∨ b = 2)

/-- The order `o(B₀)` (P1-PROOF §3): `b + 2` if `a = 2`, `a + 2` if `b = 2`, else `2 (a + b) / gcd(a, b)`. -/
def ordAB (a b : ℕ) : ℕ := if a = 2 then b + 2 else if b = 2 then a + 2 else 2 * ((a + b) / Nat.gcd a b)

section loop2

variable (p q : ℕ)

theorem sigP_one_iff (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q) (k : ℕ) :
    SigP 1 ((floop p q)^[k]) ↔ condAB (p + 1) (q + 1) k := by
  constructor
  · intro hS
    by_contra hc
    by_cases hd : (p + 1 + (q + 1)) ∣ k * (p + 1)
    · -- the permutation part is not the identity
      have hpar : ¬ (((k + k * (p + 1) / (p + 1 + (q + 1))) % 2 = 0 ∨ p + 1 = 2) ∧
          ((k * (p + 1) / (p + 1 + (q + 1))) % 2 = 0 ∨ q + 1 = 2)) := fun h => hc ⟨hd, h⟩
      have hr : k * (p + 1) % (p + 1 + (q + 1)) = 0 := Nat.mod_eq_zero_of_dvd hd
      set l := k * (p + 1) / (p + 1 + (q + 1)) with hl
      have h11 : InBox p q (1, 1) := ⟨le_rfl, hp, le_rfl, hq⟩
      by_cases hA : (k + l) % 2 = 0 ∨ p + 1 = 2
      · have hB : ¬ ((l % 2 = 0) ∨ q + 1 = 2) := fun hB => hpar ⟨hA, hB⟩
        let x : Fin (p * q) → ℤ := fun k0 => ((crd p q k0).2 : ℤ)
        have hx : NN x := fun k0 => by positivity
        have := congrFun (hS x hx) (ofBox p q (1, 1) h11)
        rw [floop_iter, fG_iter_formula p q _ (toG_supp p q x) (toG_nn p q hx), hr, run_zero] at this
        simp only [ofG, Function.comp, crd_ofBox, Pi.smul_apply, smul_eq_mul, one_mul] at this
        rw [boxmap p q k l (1, 1) h11] at this
        have hT := Tm_box p q ((k + l) % 2 = 1) (l % 2 = 1) h11
        simp only [toG, dif_pos hT, crd_ofBox, x] at this
        unfold Tm at this
        split_ifs at this <;> simp only at this <;> omega
      · let x : Fin (p * q) → ℤ := fun k0 => ((crd p q k0).1 : ℤ)
        have hx : NN x := fun k0 => by positivity
        have := congrFun (hS x hx) (ofBox p q (1, 1) h11)
        rw [floop_iter, fG_iter_formula p q _ (toG_supp p q x) (toG_nn p q hx), hr, run_zero] at this
        simp only [ofG, Function.comp, crd_ofBox, Pi.smul_apply, smul_eq_mul, one_mul] at this
        rw [boxmap p q k l (1, 1) h11] at this
        have hT := Tm_box p q ((k + l) % 2 = 1) (l % 2 = 1) h11
        simp only [toG, dif_pos hT, crd_ofBox, x] at this
        unfold Tm at this
        split_ifs at this <;> simp only at this <;> omega
    · -- a negative coordinate
      let x : Fin (p * q) → ℤ := fun _ => 1
      have hx : NN x := fun _ => zero_le_one
      have hpos : ∀ v, InBox p q v → 0 < toG p q x v := fun v hv => by simp [toG, hv, x]
      set r := k * (p + 1) % (p + 1 + (q + 1)) with hr
      set l := k * (p + 1) / (p + 1 + (q + 1)) with hl
      have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
      obtain ⟨v, hv, hneg⟩ := run_neg_coord p q (toG p q x) (toG_supp p q x) (toG_nn p q hx) hpos hp hq h2
        r hr0 (Nat.mod_lt _ (by omega))
      have hw := Tm_box p q ((k + l) % 2 = 1) (l % 2 = 1) hv
      have := congrFun (hS x hx) (ofBox p q _ hw)
      rw [floop_iter, fG_iter_formula p q _ (toG_supp p q x) (toG_nn p q hx)] at this
      simp only [ofG, Function.comp, crd_ofBox, Pi.smul_apply, smul_eq_mul, one_mul] at this
      rw [boxmap p q k l _ hw, Tm_Tm p q _ _ hv] at this
      rw [← hr, show x (ofBox p q _ hw) = 1 from rfl] at this
      omega
  · rintro ⟨hd, hA, hB⟩ x hx
    have hr : k * (p + 1) % (p + 1 + (q + 1)) = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [floop_iter, fG_iter_formula p q _ (toG_supp p q x) (toG_nn p q hx), hr, run_zero]
    funext k0
    have hb := crd_box p q k0
    simp only [ofG, Function.comp, Pi.smul_apply, smul_eq_mul, one_mul]
    rw [boxmap p q k _ _ hb]
    have : Tm p q ((k + k * (p + 1) / (p + 1 + (q + 1))) % 2 = 1)
        (k * (p + 1) / (p + 1 + (q + 1)) % 2 = 1) (crd p q k0) = crd p q k0 := by
      obtain ⟨h1, h2', h3, h4⟩ := hb
      unfold Tm
      ext <;> simp only <;> split_ifs <;> omega
    rw [this, toG_crd]

end loop2

theorem condAB_iff (a b k : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (h22 : ¬ (a = 2 ∧ b = 2)) :
    condAB a b k ↔ ordAB a b ∣ k := by
  unfold condAB ordAB
  by_cases ha2 : a = 2
  · subst ha2
    have hb2 : b ≠ 2 := fun h => h22 ⟨rfl, h⟩
    simp only [if_true, hb2, or_false, or_true, true_and]
    constructor
    · rintro ⟨hd, he⟩
      obtain ⟨l, hl⟩ := hd
      have hl' : k * 2 / (2 + b) = l := by rw [hl]; exact Nat.mul_div_cancel_left l (by omega)
      rw [hl'] at he
      obtain ⟨u, rfl⟩ : 2 ∣ l := Nat.dvd_of_mod_eq_zero he
      exact ⟨u, by rw [add_comm b 2]; linarith⟩
    · rintro ⟨t, rfl⟩
      refine ⟨⟨2 * t, by ring⟩, ?_⟩
      rw [show (b + 2) * t * 2 = (2 + b) * (2 * t) by ring, Nat.mul_div_cancel_left _ (by omega)]
      omega
  · simp only [ha2, if_false, or_false]
    by_cases hb2 : b = 2
    · subst hb2
      simp only [if_true, or_true, and_true]
      constructor
      · rintro ⟨hd, he⟩
        obtain ⟨l, hl⟩ := hd
        have hl' : k * a / (a + 2) = l := by rw [hl]; exact Nat.mul_div_cancel_left l (by omega)
        rw [hl'] at he
        have hlk : l ≤ k := by nlinarith
        obtain ⟨m, hm⟩ : 2 ∣ k + l := Nat.dvd_of_mod_eq_zero he
        refine ⟨m - l, ?_⟩
        zify [hlk, show l ≤ m by omega] at hl hm ⊢
        have : 2 * (((a : ℤ) + 2) * (m - l)) = 2 * k := by linear_combination hl - ((a : ℤ) + 2) * hm
        linarith
      · rintro ⟨t, rfl⟩
        refine ⟨⟨a * t, by ring⟩, ?_⟩
        rw [show (a + 2) * t * a = (a + 2) * (a * t) by ring, Nat.mul_div_cancel_left _ (by omega)]
        have : (a + 2) * t + a * t = 2 * ((a + 1) * t) := by ring
        omega
    · simp only [hb2, if_false, or_false]
      set g := Nat.gcd a b with hg
      have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      have hgab : g ∣ a + b := Nat.dvd_add (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
      obtain ⟨m, hm⟩ := hgab
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
      rw [← hg] at ha'
      have hmdiv : (a + b) / g = m := by rw [hm]; exact Nat.mul_div_cancel_left m hg0
      rw [hmdiv]
      have hcop : Nat.Coprime m a' := by
        have h := Nat.coprime_div_gcd_div_gcd (m := a + b) (n := a) (by
          rw [Nat.gcd_self_add_left, Nat.gcd_comm]; exact hg0)
        rw [Nat.gcd_self_add_left, Nat.gcd_comm, ← hg, hm, ha', Nat.mul_div_cancel_left _ hg0,
          Nat.mul_div_cancel_left _ hg0] at h
        exact h
      constructor
      · rintro ⟨hd, he1, he2⟩
        obtain ⟨l, hl⟩ := hd
        have hl' : k * a / (a + b) = l := by rw [hl]; exact Nat.mul_div_cancel_left l (by omega)
        rw [hl'] at he1 he2
        obtain ⟨l', rfl⟩ : 2 ∣ l := Nat.dvd_of_mod_eq_zero he2
        obtain ⟨k', rfl⟩ : 2 ∣ k := by omega
        have h1 : m * l' = k' * a' := by
          rw [hm, ha'] at hl
          have : g * (2 * (m * l')) = g * (2 * (k' * a')) := by
            rw [show g * (2 * (m * l')) = g * m * (2 * l') by ring, ← hl]; ring
          have := Nat.eq_of_mul_eq_mul_left hg0 this
          omega
        have : m ∣ k' * a' := ⟨l', h1.symm⟩
        obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right this
        exact ⟨t, by rw [ht]; ring⟩
      · rintro ⟨t, rfl⟩
        have hka : 2 * m * t * a = (a + b) * (2 * t * a') := by rw [hm, ha']; ring
        refine ⟨⟨2 * t * a', hka⟩, ?_⟩
        rw [hka, Nat.mul_div_cancel_left _ (by omega)]
        refine ⟨by rw [show 2 * m * t + 2 * t * a' = 2 * (m * t + t * a') by ring]; exact Nat.mul_mod_right 2 _,
          by rw [show 2 * t * a' = 2 * (t * a') by ring]; exact Nat.mul_mod_right 2 _⟩

theorem ordAB_pos (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : 0 < ordAB a b := by
  unfold ordAB
  split_ifs
  · omega
  · omega
  · have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (by omega)
    have := Nat.div_pos (Nat.le_trans (Nat.gcd_le_left b (by omega)) (Nat.le_add_right a b)) hg0
    omega

/-- **The order of the square grid** (P1-PROOF §3): for a grid with at least two vertices,
`o(B₀) = 2 (a + b) / gcd(a, b)` (`a, b ≥ 3`), `a + 2` (`b = 2`), `b + 2` (`a = 2`), where `a = p + 1`,
`b = q + 1`. -/
theorem hasOrd_grid (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (h2 : 2 ≤ p * q) :
    HasOrd (gridBs p q 0) (ordAB (p + 1) (q + 1)) := by
  have hne : ¬ (p + 1 = 2 ∧ q + 1 = 2) := by
    rintro ⟨h1, h1'⟩
    have : p = 1 := by omega
    have : q = 1 := by omega
    subst_vars; simp at h2
  refine ⟨ordAB_pos _ _ (by omega) (by omega), floop p q, _, floop_pathMap p q, floop_neg p q, ?_, ?_⟩
  · rw [sigP_one_iff p q hp hq h2, condAB_iff _ _ _ (by omega) (by omega) hne]
  · intro j hj0 hjk h
    rw [sigP_one_iff p q hp hq h2, condAB_iff _ _ _ (by omega) (by omega) hne] at h
    exact absurd (Nat.le_of_dvd hj0 h) (by omega)

end QuiverMutation.FPSTDec
