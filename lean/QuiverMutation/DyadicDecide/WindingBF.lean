import QuiverMutation.DyadicDecide.Winding

/-!
# Python's Bellman–Ford in `winding_order` (DYAD3)

`Wind.bfLoop` (`Winding.lean`): in-place passes over the constraint list `(u, v, w)` (`Y_v ≤ Y_u + w`) from
`Y = 0`, rounds `it = 0, …, n`, stop at the first pass without change, `none` if round `n` still changes.

`bfLoop_some`: if some `Z` satisfies all constraints, then `bfLoop cons (m + 2) 0 0 = some Y` with `Y` satisfying
all constraints. Proof: every value of `Y` is the weight of a walk of constraints (`Wk`); after `r` passes `Y`
is at most the weight of every walk with `≤ r` steps (in-place passes are at least as fast as Jacobi passes);
closed walks weigh `≥ 0` (by `Z`), so every walk can be shortened to a vertex-simple one (`≤ n − 1` steps)
without increasing its weight. Hence pass `n` changes nothing.
-/

namespace QuiverMutation.Dyadic.Wind

variable {n : ℕ}

/-- The fold function of `bfPass`. -/
def bfStepF (yc : (Fin n → ℤ) × Bool) (c : Fin n × Fin n × ℤ) : (Fin n → ℤ) × Bool :=
  if yc.1 c.1 + c.2.2 < yc.1 c.2.1 then (Function.update yc.1 c.2.1 (yc.1 c.1 + c.2.2), true) else yc

lemma bfPass_eq (cons : List (Fin n × Fin n × ℤ)) (Y : Fin n → ℤ) :
    bfPass cons Y = cons.foldl bfStepF (Y, false) := rfl

lemma bfStepF_of_lt {Y : Fin n → ℤ} {b : Bool} {c : Fin n × Fin n × ℤ} (h : Y c.1 + c.2.2 < Y c.2.1) :
    bfStepF (Y, b) c = (Function.update Y c.2.1 (Y c.1 + c.2.2), true) := by
  unfold bfStepF; exact if_pos h

lemma bfStepF_of_not_lt {Y : Fin n → ℤ} {b : Bool} {c : Fin n × Fin n × ℤ} (h : ¬ Y c.1 + c.2.2 < Y c.2.1) :
    bfStepF (Y, b) c = (Y, b) := by
  unfold bfStepF; exact if_neg h

lemma bfStepF_le (yc : (Fin n → ℤ) × Bool) (c : Fin n × Fin n × ℤ) (v : Fin n) :
    (bfStepF yc c).1 v ≤ yc.1 v := by
  unfold bfStepF
  split_ifs with h
  · rcases eq_or_ne v c.2.1 with rfl | hv
    · simp only [Function.update_self]; exact h.le
    · simp [Function.update_of_ne hv]
  · exact le_rfl

lemma foldl_le (L : List (Fin n × Fin n × ℤ)) (yc : (Fin n → ℤ) × Bool) (v : Fin n) :
    (L.foldl bfStepF yc).1 v ≤ yc.1 v := by
  induction L generalizing yc with
  | nil => exact le_rfl
  | cons c L ih => exact (ih _).trans (bfStepF_le yc c v)

lemma foldl_jacobi (L : List (Fin n × Fin n × ℤ)) (yc : (Fin n → ℤ) × Bool) :
    ∀ c ∈ L, (L.foldl bfStepF yc).1 c.2.1 ≤ yc.1 c.1 + c.2.2 := by
  induction L generalizing yc with
  | nil => simp
  | cons d L ih =>
    intro c hc
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hc with rfl | hc
    · refine (foldl_le L _ _).trans ?_
      unfold bfStepF
      split_ifs with h
      · simp
      · exact not_lt.1 h
    · exact (ih _ c hc).trans (by linarith [bfStepF_le yc d c.1])

lemma foldl_flag_true (L : List (Fin n × Fin n × ℤ)) (Y : Fin n → ℤ) :
    (L.foldl bfStepF (Y, true)).2 = true := by
  induction L generalizing Y with
  | nil => rfl
  | cons c L ih =>
    rw [List.foldl_cons]
    by_cases hc : Y c.1 + c.2.2 < Y c.2.1
    · rw [bfStepF_of_lt hc]; exact ih _
    · rw [bfStepF_of_not_lt hc]; exact ih _

/-- A pass whose flag stays `false` changes nothing and certifies every constraint. -/
lemma foldl_flag_false (L : List (Fin n × Fin n × ℤ)) (Y : Fin n → ℤ)
    (h : (L.foldl bfStepF (Y, false)).2 = false) :
    (L.foldl bfStepF (Y, false)).1 = Y ∧ ∀ c ∈ L, Y c.2.1 ≤ Y c.1 + c.2.2 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.foldl_cons] at h ⊢
    by_cases hc : Y c.1 + c.2.2 < Y c.2.1
    · rw [bfStepF_of_lt hc, foldl_flag_true] at h; exact absurd h (by simp)
    · rw [bfStepF_of_not_lt hc] at h ⊢
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact not_lt.1 hc
      · exact h2 d hd

/-- A pass with flag `true` strictly decreases some value. -/
lemma foldl_flag_dec (L : List (Fin n × Fin n × ℤ)) (yc : (Fin n → ℤ) × Bool)
    (h : (L.foldl bfStepF yc).2 = true) : yc.2 = true ∨ ∃ v, (L.foldl bfStepF yc).1 v < yc.1 v := by
  induction L generalizing yc with
  | nil => left; exact h
  | cons c L ih =>
    rw [List.foldl_cons] at h ⊢
    rcases ih _ h with h1 | ⟨v, hv⟩
    · unfold bfStepF at h1 ⊢
      split_ifs at h1 ⊢ with hc
      · right
        refine ⟨c.2.1, lt_of_le_of_lt (foldl_le L _ _) ?_⟩
        simp only [Function.update_self]; exact hc
      · left; exact h1
    · right; exact ⟨v, lt_of_lt_of_le hv (bfStepF_le yc c v)⟩

/-! ### Walks of constraints -/

/-- A walk of constraints, vertices listed from the end: `Wk cons L y` (`L = [v_k, …, v_0]`, weight `y`). -/
inductive Wk (cons : List (Fin n × Fin n × ℤ)) : List (Fin n) → ℤ → Prop
  | single (v : Fin n) : Wk cons [v] 0
  | step {u v : Fin n} {L : List (Fin n)} {y w : ℤ} : Wk cons (u :: L) y → (u, v, w) ∈ cons →
      Wk cons (v :: u :: L) (y + w)

variable {cons : List (Fin n × Fin n × ℤ)}

lemma Wk.ne_nil {L : List (Fin n)} {y : ℤ} (h : Wk cons L y) : L ≠ [] := by
  cases h <;> simp

/-- Weight bound from a feasible potential. -/
lemma Wk.pot {Z : Fin n → ℤ} (hZ : ∀ c ∈ cons, Z c.2.1 ≤ Z c.1 + c.2.2) {L : List (Fin n)} {y : ℤ}
    (h : Wk cons L y) : Z (L.head h.ne_nil) ≤ Z (L.getLast h.ne_nil) + y := by
  induction h with
  | single v => simp
  | @step u v L y w h hc ih =>
    have := hZ _ hc
    simp only [List.head_cons, List.getLast_cons_cons] at ih ⊢
    linarith

/-- Composition at a common vertex. -/
lemma Wk.comp {x : Fin n} {R : List (Fin n)} {y1 : ℤ} (h1 : Wk cons (x :: R) y1) :
    ∀ (A : List (Fin n)) {y2 : ℤ}, Wk cons (A ++ [x]) y2 → Wk cons (A ++ x :: R) (y1 + y2)
  | [], y2, h2 => by
    cases h2 with
    | single => simpa using h1
  | [a], y2, h2 => by
    cases h2 with
    | @step u v L y w h hc =>
      cases h with
      | single => simpa using Wk.step h1 hc
  | a :: b :: A, y2, h2 => by
    cases h2 with
    | @step u v L y w h hc =>
      have := Wk.comp h1 (b :: A) h
      have h' := Wk.step this hc
      simpa [add_assoc] using h'

/-- Decomposition at a vertex. -/
lemma Wk.split {x : Fin n} {R : List (Fin n)} :
    ∀ (A : List (Fin n)) {y : ℤ}, Wk cons (A ++ x :: R) y →
      ∃ y1 y2, Wk cons (x :: R) y1 ∧ Wk cons (A ++ [x]) y2 ∧ y = y1 + y2
  | [], y, h => ⟨y, 0, by simpa using h, Wk.single x, by simp⟩
  | [a], y, h => by
    cases h with
    | @step u v L y w h hc => exact ⟨y, w, h, by simpa using Wk.step (Wk.single x) hc, by simp⟩
  | a :: b :: A, y, h => by
    cases h with
    | @step u v L y w h hc =>
      obtain ⟨y1, y2, h1, h2, rfl⟩ := Wk.split (b :: A) h
      exact ⟨y1, y2 + w, h1, by simpa using Wk.step h2 hc, by ring⟩

lemma Wk.head_eq {A : List (Fin n)} {x : Fin n} {R : List (Fin n)} (hne : A ++ x :: R ≠ [])
    (hne' : A ++ x :: (R : List (Fin n)) ≠ []) : (A ++ x :: R).head hne = (A ++ x :: R).head hne' := rfl

/-- **Shortening**: with a feasible potential, every walk is no lighter than a vertex-simple walk with the same
end vertex. -/
lemma Wk.shorten {Z : Fin n → ℤ} (hZ : ∀ c ∈ cons, Z c.2.1 ≤ Z c.1 + c.2.2) :
    ∀ (L : List (Fin n)) (y : ℤ) (v : Fin n), Wk cons (v :: L) y →
      ∃ L' y', Wk cons (v :: L') y' ∧ y' ≤ y ∧ (v :: L').Nodup := by
  intro L
  induction hL : L.length using Nat.strong_induction_on generalizing L with
  | _ N ih =>
  intro y v h
  by_cases hnd : (v :: L).Nodup
  · exact ⟨L, y, h, le_rfl, hnd⟩
  obtain ⟨A, M, Zs, x, hdec⟩ := dup_decomp hnd
  rw [hdec] at h
  obtain ⟨y1, y2, h1, h2, rfl⟩ := Wk.split A h
  obtain ⟨y3, y4, h3, h4, rfl⟩ := Wk.split (x :: M) (by simpa using h1)
  have hy4 : 0 ≤ y4 := by have := h4.pot hZ; simp at this; linarith
  have h5 := Wk.comp h3 A h2
  cases A with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hdec
    obtain ⟨hvx, hLe⟩ := hdec
    subst hLe
    rw [← hvx] at h5
    obtain ⟨L', y', h', hle, hnd'⟩ := ih Zs.length (by simp at hL; omega) Zs rfl _ v (by simpa using h5)
    exact ⟨L', y', h', by linarith, hnd'⟩
  | cons a A' =>
    simp only [List.cons_append, List.cons.injEq] at hdec
    obtain ⟨hva, hLe⟩ := hdec
    subst hLe
    rw [← hva] at h5
    obtain ⟨L', y', h', hle, hnd'⟩ := ih (A' ++ x :: Zs).length (by simp at hL ⊢; omega) _ rfl _ v
      (by simpa using h5)
    exact ⟨L', y', h', by linarith, hnd'⟩

/-! ### Passes from `0` -/

/-- Every value is the weight of a walk ending there. -/
def Realized (cons : List (Fin n × Fin n × ℤ)) (Y : Fin n → ℤ) : Prop := ∀ v, ∃ L, Wk cons (v :: L) (Y v)

lemma foldl_realized (L : List (Fin n × Fin n × ℤ)) (hL : ∀ c ∈ L, c ∈ cons) (yc : (Fin n → ℤ) × Bool)
    (h : Realized cons yc.1) : Realized cons (L.foldl bfStepF yc).1 := by
  induction L generalizing yc with
  | nil => exact h
  | cons c L ih =>
    rw [List.foldl_cons]
    refine ih (fun d hd => hL d (List.mem_cons_of_mem _ hd)) _ ?_
    obtain ⟨Y, b⟩ := yc
    by_cases hc : Y c.1 + c.2.2 < Y c.2.1
    · rw [bfStepF_of_lt hc]
      intro v
      rcases eq_or_ne v c.2.1 with rfl | hv
      · obtain ⟨L0, h0⟩ := h c.1
        refine ⟨c.1 :: L0, ?_⟩
        simp only [Function.update_self]
        exact Wk.step h0 (hL c (List.mem_cons_self ..))
      · simp only [Function.update_of_ne hv]; exact h v
    · rw [bfStepF_of_not_lt hc]; exact h

/-- The values after `r` passes from `0`. -/
def iterP (cons : List (Fin n × Fin n × ℤ)) : ℕ → Fin n → ℤ
  | 0 => fun _ => 0
  | r + 1 => (bfPass cons (iterP cons r)).1

lemma iterP_le_zero (r : ℕ) (v : Fin n) : iterP cons r v ≤ 0 := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (foldl_le cons _ v).trans ih

lemma iterP_realized (r : ℕ) : Realized cons (iterP cons r) := by
  induction r with
  | zero => exact fun v => ⟨[], Wk.single v⟩
  | succ r ih => exact foldl_realized cons (fun _ h => h) _ ih

/-- After `r` passes, `Y v` is at most the weight of every walk to `v` with `≤ r` steps. -/
lemma iterP_upper : ∀ (r : ℕ) (L : List (Fin n)) (y : ℤ) (v : Fin n), Wk cons (v :: L) y → L.length ≤ r →
    iterP cons r v ≤ y := by
  intro r
  induction r with
  | zero =>
    intro L y v h hL
    cases h with
    | single => exact le_rfl
    | step _ _ => simp at hL
  | succ r ih =>
    intro L y v h hL
    cases h with
    | single => exact iterP_le_zero _ _
    | @step u _ L0 y0 w h0 hc =>
      have hj := foldl_jacobi cons (iterP cons r, false) _ hc
      have := ih L0 y0 u h0 (by simp at hL; omega)
      exact hj.trans (by simpa using this)

/-- With a feasible potential, pass `m + 1` (on `m + 1` vertices) changes nothing. -/
lemma iterP_stable {m : ℕ} {cons : List (Fin (m + 1) × Fin (m + 1) × ℤ)} {Z : Fin (m + 1) → ℤ}
    (hZ : ∀ c ∈ cons, Z c.2.1 ≤ Z c.1 + c.2.2) : iterP cons (m + 1) = iterP cons m := by
  funext v
  refine le_antisymm (foldl_le cons _ v) ?_
  obtain ⟨L, hL⟩ := iterP_realized (cons := cons) (m + 1) v
  obtain ⟨L', y', h', hle, hnd⟩ := Wk.shorten hZ L _ v hL
  have hlen := hnd.length_le_card
  simp only [Fintype.card_fin, List.length_cons] at hlen
  exact (iterP_upper m L' y' v h' (by omega)).trans hle

/-- **Python's Bellman–Ford succeeds** on a feasible system (`m + 1` vertices, rounds `0, …, m + 1`). -/
theorem bfLoop_some {m : ℕ} {cons : List (Fin (m + 1) × Fin (m + 1) × ℤ)} {Z : Fin (m + 1) → ℤ}
    (hZ : ∀ c ∈ cons, Z c.2.1 ≤ Z c.1 + c.2.2) :
    ∃ Y, bfLoop cons (m + 2) 0 (fun _ => 0) = some Y ∧ ∀ c ∈ cons, Y c.2.1 ≤ Y c.1 + c.2.2 := by
  have key : ∀ d it, it + d = m → ∃ Y, bfLoop cons (d + 2) it (iterP cons it) = some Y ∧
      ∀ c ∈ cons, Y c.2.1 ≤ Y c.1 + c.2.2 := by
    intro d
    induction d with
    | zero =>
      intro it hit
      simp only [add_zero] at hit
      subst hit
      rw [bfLoop]
      by_cases hf : (bfPass cons (iterP cons it)).2 = false
      · rw [if_pos hf]
        refine ⟨_, rfl, ?_⟩
        rw [bfPass_eq] at hf ⊢
        rw [(foldl_flag_false cons _ hf).1]; exact (foldl_flag_false cons _ hf).2
      · exfalso
        have ht : (bfPass cons (iterP cons it)).2 = true := by simpa using hf
        rw [bfPass_eq] at ht
        rcases foldl_flag_dec cons _ ht with h | ⟨v, hv⟩
        · exact absurd h (by simp)
        · have := congrFun (iterP_stable hZ) v
          simp only [iterP, bfPass_eq] at this
          simp only at hv; omega
    | succ d ih =>
      intro it hit
      rw [show d + 1 + 2 = (d + 2) + 1 by ring, bfLoop]
      by_cases hf : (bfPass cons (iterP cons it)).2 = false
      · rw [if_pos hf]
        refine ⟨_, rfl, ?_⟩
        rw [bfPass_eq] at hf ⊢
        rw [(foldl_flag_false cons _ hf).1]; exact (foldl_flag_false cons _ hf).2
      · rw [if_neg hf, if_neg (by omega)]
        exact ih (it + 1) (by omega)
  simpa [iterP] using key m 0 (by simp)

end QuiverMutation.Dyadic.Wind
