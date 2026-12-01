import QuiverMutation.SmallCancel.FreeProd.Blocks

/-!
# Every relator face of a minimal diagram has at least 7 corners (free products, part 3)

`docs/small-cancellation/DESIGN-DIAGRAMS.md`, §8. `FinalFP` collects the properties of a minimal diagram: faces
are relator faces, the outer face reads `K`-letters, no vertex of degree 1, no vertex of degree 2 between two
consecutive `K`-darts of a relator face, and no cancelling pair along a `t`-edge.

* `window_match`: along a run of `L + 1` darts through vertices of degree 2, the symbols of the two faces give
  the same window of `strW` (one of them reversed), so window injectivity identifies relator, orientation
  (opposite) and position;
* `no_long_run`: hence such a run does not exist (same face: `ε = !ε`; different faces: a cancelling pair);
* **`corners_seven_FP`**.
-/

namespace SmallCancel.FP

open SmallCancel SmallCancel.Diagram Monoid Equiv

set_option linter.unusedSectionVars false

variable {K : Type} [Group K] {E : Type*} [Fintype E] [DecidableEq E]
variable {W : ℕ} {h : Fin W → List (Fin 3)} {g : Fin W → K}

/-- The window certificate in the form used by the diagrams. -/
structure WinHyp (h : Fin W → List (Fin 3)) (n L : ℕ) : Prop where
  len : ∀ j, (h j).length = n
  pos : 0 < n
  L2 : 2 ≤ L
  inj : ∀ (k₁ k₂ : Fin W) (ε₁ ε₂ : Bool) (p₁ p₂ : ℕ), p₁ < n + 1 → p₂ < n + 1 →
    win (strW (h k₁) ε₁) L p₁ = win (strW (h k₂) ε₂) L p₂ → k₁ = k₂ ∧ ε₁ = ε₂ ∧ p₁ = p₂
  bound : 6 * (L + 1) < n + 1

/-- The properties of a minimal diagram. -/
structure FinalFP (h : Fin W → List (Fin 3)) (g : Fin W → K) (D : Diag E (Lbl K)) : Prop where
  inv' : Inv Lbl.inv (Good' h g) D D.o
  rel : ∀ z C, Cyc D.φ z C → ¬ ghost D.φ z → ¬ D.φ.SameCycle D.o z → RelGood h g ((z :: C).map D.lab)
  outerK : ∀ d, D.φ.SameCycle D.o d → (D.lab d).sym = none
  leaf : ∀ d, ¬ ghost D.φ d → (D.φ * rev : Perm (E × Bool)) d ≠ d
  kdeg : ∀ d, ¬ ghost D.φ d → ¬ D.φ.SameCycle D.o d → (D.lab d).sym = none →
    (D.lab (D.φ d)).sym = none → deg D.φ (rev d) ≠ 2
  red : ∀ e X Y, (D.lab e).sym ≠ none → Cyc D.φ e X → Cyc D.φ (rev e) Y →
    ¬ D.φ.SameCycle e (rev e) → ¬ D.φ.SameCycle D.o e → ¬ D.φ.SameCycle D.o (rev e) →
    ¬ ghost D.φ e → val ((X ++ Y).map D.lab) ≠ 1

theorem take_reverse_rotate {α : Type*} (S : List α) {q m : ℕ} (hq : q < S.length) (hm : m ≤ S.length) :
    ((S.rotate q).take m).reverse = (S.reverse.rotate (S.length - q + (S.length - m))).take m := by
  set T := S.rotate q
  have hT : T.length = S.length := List.length_rotate _ _
  have h1 : T.reverse = S.reverse.rotate (S.length - q) := by
    rw [List.reverse_rotate, Nat.mod_eq_of_lt hq]
  have h2 : T.reverse = (T.drop m).reverse ++ (T.take m).reverse := by
    conv_lhs => rw [← List.take_append_drop m T]
    rw [List.reverse_append]
  have h3 : (T.reverse.rotate (S.length - m)).take m = (T.take m).reverse := by
    rw [h2, show S.length - m = ((T.drop m).reverse).length by simp [hT],
      List.rotate_append_length_eq, List.take_left' (by simp [hT]; omega)]
  rw [← h3, h1, List.rotate_rotate]

/-- Reading data for a given witness. -/
theorem reading_data_of (hg1 : ∀ j, g j ≠ 1) {l : List (Lbl K)} {j : Fin W} {ε : Bool} {κ : List K}
    (hκ : κ.prod = (if ε then (g j)⁻¹ else g j)) (hr : l.IsRotated (word (h j) ε κ)) :
    ∃ r, 0 < κ.length ∧ r < (h j).length + κ.length ∧ (word (h j) ε κ).rotate r = l := by
  obtain ⟨r, hr⟩ := hr.symm
  have hk : 0 < κ.length := by
    rcases κ with _ | ⟨y, κ⟩
    · cases ε <;> simp at hκ <;> first | exact absurd hκ.symm (hg1 j) | exact absurd hκ (hg1 j) |
        exact absurd (inv_eq_one.1 hκ.symm) (hg1 j)
    · simp
  have hℓ : 0 < (word (h j) ε κ).length := by rw [length_word]; omega
  refine ⟨r % (word (h j) ε κ).length, hk, ?_, by rw [List.rotate_mod]; exact hr⟩
  rw [← length_word]; exact Nat.mod_lt _ hℓ

/-- Reading data of a relator face: its reading is a rotation of a subdivided relator. -/
theorem reading_data (hg1 : ∀ j, g j ≠ 1) {l : List (Lbl K)} (hl : RelGood h g l) :
    ∃ (j : Fin W) (ε : Bool) (κ : List K) (r : ℕ), κ.prod = (if ε then (g j)⁻¹ else g j) ∧
      0 < κ.length ∧ r < (h j).length + κ.length ∧ (word (h j) ε κ).rotate r = l := by
  obtain ⟨j, ε, κ, hκ, hr⟩ := hl
  obtain ⟨r, hr⟩ := hr.symm
  have hk : 0 < κ.length := by
    rcases κ with _ | ⟨y, κ⟩
    · cases ε <;> simp at hκ <;> first | exact absurd hκ.symm (hg1 j) | exact absurd hκ (hg1 j) |
        exact absurd (inv_eq_one.1 hκ.symm) (hg1 j)
    · simp
  have hℓ : 0 < (word (h j) ε κ).length := by rw [length_word]; omega
  refine ⟨j, ε, κ, r % (word (h j) ε κ).length, hκ, hk, ?_, by rw [List.rotate_mod]; exact hr⟩
  rw [← length_word]; exact Nat.mod_lt _ hℓ

/-- The symbols of the first `m` darts of a relator face are a window of `strW`. -/
theorem face_syms {n : ℕ} (hn : 0 < n) {D : Diag E (Lbl K)} {e : E × Bool} {F : List (E × Bool)}
    (hF : Cyc D.φ e F) {m : ℕ} (hm : m ≤ F.length + 1) (hmN : m ≤ n + 1)
    (hnoKK : ∀ u, u + 1 < m → ¬ (D.lab ((D.φ ^ u) e)).sym = none ∨
      ¬ (D.lab ((D.φ ^ (u + 1)) e)).sym = none)
    {hw : List (Fin 3)} (hhw : hw.length = n) {ε : Bool} {κ : List K} {r : ℕ} (hk : 0 < κ.length)
    (hr : r < hw.length + κ.length) (hwr : (word hw ε κ).rotate r = (e :: F).map D.lab) :
    ((e :: F).take m).map (fun d => (D.lab d).sym) =
      ((strW hw ε).rotate (bp hw.length κ.length ε r)).take m := by
  have hℓ : F.length + 1 = hw.length + κ.length := by
    have := congrArg List.length hwr; simp [length_word] at this; omega
  have hget : ∀ u, u < F.length + 1 → ((word hw ε κ).rotate r)[u]? = some (D.lab ((D.φ ^ u) e)) := by
    intro u hu
    rw [hwr, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hu), hF.getElem_pow]; rfl
  have hst := sym_take hw (by omega) ε κ hk hr (m := m) (by
    intro u hu
    rw [hget u (by omega), hget (u + 1) (by omega)]
    simpa using hnoKK u hu) (by omega) (by omega)
  rw [← hst, hwr, ← List.map_take, List.map_map]
  rfl

/-- **Window match.** -/
theorem window_match {n L : ℕ} (hW : WinHyp h n L) {D : Diag E (Lbl K)}
    (hlab : ∀ d, D.lab (rev d) = Lbl.inv (D.lab d)) {e g₀ : E × Bool} {F G : List (E × Bool)}
    (hF : Cyc D.φ e F) (hG : Cyc D.φ g₀ G) (hmF : L + 1 ≤ F.length + 1) (hmG : L + 1 ≤ G.length + 1)
    (hrev : ∀ u ≤ L, (D.φ ^ u) g₀ = rev ((D.φ ^ (L - u)) e))
    (hnoKK : ∀ u, u + 1 < L + 1 → ¬ (D.lab ((D.φ ^ u) e)).sym = none ∨
      ¬ (D.lab ((D.φ ^ (u + 1)) e)).sym = none)
    {j₁ : Fin W} {ε₁ : Bool} {κ₁ : List K} {r₁ : ℕ} (hk₁ : 0 < κ₁.length)
    (hr₁ : r₁ < (h j₁).length + κ₁.length) (hw₁ : (word (h j₁) ε₁ κ₁).rotate r₁ = (e :: F).map D.lab)
    {j₂ : Fin W} {ε₂ : Bool} {κ₂ : List K} {r₂ : ℕ} (hk₂ : 0 < κ₂.length)
    (hr₂ : r₂ < (h j₂).length + κ₂.length) (hw₂ : (word (h j₂) ε₂ κ₂).rotate r₂ = (g₀ :: G).map D.lab) :
    j₁ = j₂ ∧ ε₁ = !ε₂ ∧ bp (h j₁).length κ₁.length ε₁ r₁ =
      ((n + 1) - bp (h j₂).length κ₂.length ε₂ r₂ + ((n + 1) - (L + 1))) % (n + 1) := by
  have hN : 6 * (L + 1) < n + 1 := hW.bound
  have hmN : L + 1 ≤ n + 1 := by omega
  -- symbols along the run in `f` and in `g`
  obtain ⟨Sg, hSg⟩ : ∃ Sg, Sg = ((e :: F).take (L + 1)).map (fun d => (D.lab d).sym) := ⟨_, rfl⟩
  have hSg₁ := face_syms hW.pos hF hmF hmN hnoKK (hW.len j₁) hk₁ hr₁ hw₁
  have hnoKK₂ : ∀ u, u + 1 < L + 1 → ¬ (D.lab ((D.φ ^ u) g₀)).sym = none ∨
      ¬ (D.lab ((D.φ ^ (u + 1)) g₀)).sym = none := by
    intro u hu
    rw [hrev u (by omega), hrev (u + 1) (by omega), hlab, hlab, Lbl.sym_inv, Lbl.sym_inv]
    rcases hnoKK (L - (u + 1)) (by omega) with h1 | h1
    · right; exact h1
    · left; rw [show L - (u + 1) + 1 = L - u by omega] at h1; exact h1
  have hSg₂ := face_syms hW.pos hG hmG hmN hnoKK₂ (hW.len j₂) hk₂ hr₂ hw₂
  have hrevSg : ((g₀ :: G).take (L + 1)).map (fun d => (D.lab d).sym) = Sg.reverse := by
    rw [hSg]
    apply List.ext_getElem (by simp; omega)
    intro u h1 h2
    simp only [List.length_map, List.length_take, List.length_cons] at h1
    rw [List.getElem_map, List.getElem_take, hG.getElem_pow, hrev u (by omega), hlab, Lbl.sym_inv,
      List.getElem_reverse, List.getElem_map, List.getElem_take, hF.getElem_pow]
    congr 3
    simp only [List.length_map, List.length_take, List.length_cons]
    rw [show min (L + 1) (F.length + 1) - 1 - u = L - u by omega]
  -- convert to windows
  set S₂ := strW (h j₂) ε₂
  have hS₂ : S₂.length = n + 1 := by rw [length_strW, hW.len]
  have hq₂ : bp (h j₂).length κ₂.length ε₂ r₂ < S₂.length := by
    rw [hS₂, ← hW.len j₂]; exact bp_lt hr₂
  have hSg' : Sg = ((strW (h j₂) (!ε₂)).rotate ((n + 1) - bp (h j₂).length κ₂.length ε₂ r₂ +
      ((n + 1) - (L + 1)))).take (L + 1) := by
    rw [← List.reverse_reverse Sg, ← hrevSg, hSg₂, take_reverse_rotate S₂ hq₂ (by omega), strW_not, hS₂]
  have hq₁ : bp (h j₁).length κ₁.length ε₁ r₁ < n + 1 := by rw [← hW.len j₁]; exact bp_lt hr₁
  have hwin₁ : Sg.take L = win (strW (h j₁) ε₁) L (bp (h j₁).length κ₁.length ε₁ r₁) := by
    rw [hSg, hSg₁, List.take_take, min_eq_left (by omega)]; rfl
  have hwin₂ : Sg.take L = win (strW (h j₂) (!ε₂)) L (((n + 1) - bp (h j₂).length κ₂.length ε₂ r₂ +
      ((n + 1) - (L + 1))) % (n + 1)) := by
    rw [hSg', List.take_take, min_eq_left (by omega), win, ← List.rotate_mod]
    rw [length_strW, hW.len]
  exact hW.inj j₁ j₂ ε₁ (!ε₂) _ _ hq₁ (Nat.mod_lt _ (by omega)) (hwin₁.symm.trans hwin₂)

theorem block_start_self {hw : List (Fin 3)} {ε : Bool} {κ : List K} {c : ℕ}
    (hc : c < hw.length + κ.length) (hC : ¬ (word hw ε κ)[c]?.map Lbl.sym = some none) :
    (ε = true → c < hw.length) ∧ (ε = false → κ.length ≤ c) := by
  cases ε
  · refine ⟨by simp, fun _ => ?_⟩
    by_contra hk
    apply hC
    simp only [word, Bool.false_eq_true, if_false]
    rw [List.getElem?_append_left (by simp; omega)]
    simp [List.getElem?_map, show c < κ.length by omega]
  · refine ⟨fun _ => ?_, by simp⟩
    by_contra hn
    apply hC
    simp only [word, if_true]
    rw [List.getElem?_append_right (by simp; omega)]
    simp [List.getElem?_map, show c - hw.length < κ.length by omega]

theorem block_start_succ {hw : List (Fin 3)} {ε : Bool} {κ : List K} {c : ℕ}
    (hc : c < hw.length + κ.length) (hC : ¬ (word hw ε κ)[c]?.map Lbl.sym = some none) :
    (ε = true → (c + 1) % (hw.length + κ.length) ≤ hw.length) ∧
      (ε = false → (c + 1) % (hw.length + κ.length) = 0 ∨
        κ.length ≤ (c + 1) % (hw.length + κ.length)) := by
  have hs := block_start_self hc hC
  by_cases hl : c + 1 = hw.length + κ.length
  · rw [hl, Nat.mod_self]; exact ⟨fun _ => Nat.zero_le _, fun _ => Or.inl rfl⟩
  · rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun he => ?_, fun he => Or.inr ?_⟩
    · have := hs.1 he; omega
    · have := hs.2 he; omega

theorem mod_helper {N A B c : ℕ} (hA : A < 2 * N) (hsum : A + B + c = 2 * N) :
    (N - A % N) % N = (B % N + c) % N := by
  rw [Nat.mod_add_mod]
  have hN : 0 < N := by omega
  have h1 := Nat.mod_add_div A N
  have hq : A / N < 2 := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hA)
  have hr := Nat.mod_lt A hN
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.lt_succ_iff.1 hq) with h0 | h0
  · rw [h0, mul_zero, add_zero] at h1
    rw [show B + c = (N - A % N) + N * 1 by omega, Nat.add_mul_mod_self_left]
  · rw [h0, mul_one] at h1
    rw [show B + c = N - A % N by omega]

/-- **No long run**: in a minimal diagram, `L` consecutive darts of a relator face cannot all have heads of
degree 2. -/
theorem no_long_run {n L : ℕ} (hW : WinHyp h n L) (hg1 : ∀ j, g j ≠ 1) {D : Diag E (Lbl K)}
    (hD : FinalFP h g D) {e : E × Bool} {F : List (E × Bool)} (hF : Cyc D.φ e F) (hl : ¬ ghost D.φ e)
    (ho : ¬ D.φ.SameCycle D.o e) (hmF : L + 1 ≤ F.length + 1)
    (hrun : ∀ j < L, deg D.φ (rev ((D.φ ^ j) e)) = 2) : False := by
  have hlab : ∀ d, D.lab (rev d) = Lbl.inv (D.lab d) := hD.inv'.2.1
  have hN : 6 * (L + 1) < n + 1 := hW.bound
  have hL2 := hW.L2
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = rev ((D.φ ^ L) e) := ⟨_, rfl⟩
  have hrr : ∀ u ≤ L, (D.φ ^ u) g₀ = rev ((D.φ ^ (L - u)) e) := by rw [hg₀]; exact run_rev hrun
  have hesc : ∀ k, D.φ.SameCycle e ((D.φ ^ k) e) := fun k => ⟨k, by simp⟩
  have hlive : ∀ k, ¬ ghost D.φ ((D.φ ^ k) e) := fun k h =>
    hl ((ghost_comp (compSetoid_of_sameCycle (hesc k))).2 h)
  have hnotout : ∀ k, ¬ D.φ.SameCycle D.o ((D.φ ^ k) e) := fun k h => ho (h.trans (hesc k).symm)
  have hnoKK : ∀ u, u + 1 < L + 1 → ¬ (D.lab ((D.φ ^ u) e)).sym = none ∨
      ¬ (D.lab ((D.φ ^ (u + 1)) e)).sym = none := by
    intro u hu
    by_contra hc
    push_neg at hc
    exact hD.kdeg _ (hlive u) (hnotout u) hc.1
      (by rw [← Perm.mul_apply, ← pow_succ']; exact hc.2) (hrun u (by omega))
  obtain ⟨G, hG⟩ := exists_cyc D.φ g₀
  have hg₀l : ¬ ghost D.φ g₀ := fun hgh => hlive L ((ghost_iff_rev _).2 (hg₀ ▸ hgh))
  have hmG : L + 1 ≤ G.length + 1 := by
    by_contra hcon
    have h1 := hrr (G.length + 1) (by omega)
    rw [hG.pow_period, hg₀] at h1
    have := hF.pow_inj (i := L) (j := L - (G.length + 1)) (by omega) (by omega) (rev_injective h1)
    omega
  by_cases hgo : D.φ.SameCycle D.o g₀
  · -- the run lies along the outer face: two consecutive `K`-darts
    have h1 : (D.lab g₀).sym = none := hD.outerK _ hgo
    have h2 : (D.lab ((D.φ ^ 1) g₀)).sym = none := hD.outerK _ (hgo.trans ⟨1, by simp⟩)
    rw [hrr 1 (by omega), hlab, Lbl.sym_inv] at h2
    rw [hg₀, hlab, Lbl.sym_inv] at h1
    rcases hnoKK (L - 1) (by omega) with h | h
    · exact h h2
    · rw [show L - 1 + 1 = L by omega] at h; exact h h1
  obtain ⟨j₁, ε₁, κ₁, hκ₁, hr₁⟩ := hD.rel e F hF hl ho
  obtain ⟨r₁, hk₁, hr₁', hw₁⟩ := reading_data_of hg1 hκ₁ hr₁
  by_cases hfg : D.φ.SameCycle e g₀
  · -- the same face, read in both orientations
    have hrot : (g₀ :: G).IsRotated (e :: F) := hF.isRotated_of_mem ((hF.sameCycle_iff).1 hfg) hG
    obtain ⟨r₂, hk₂, hr₂', hw₂⟩ := reading_data_of hg1 hκ₁ ((hrot.map D.lab).trans hr₁)
    obtain ⟨-, hε, -⟩ := window_match hW hlab hF hG hmF hmG hrr hnoKK hk₁ hr₁' hw₁ hk₂ hr₂' hw₂
    cases ε₁ <;> simp at hε
  obtain ⟨j₂, ε₂, κ₂, hκ₂, hr₂⟩ := hD.rel g₀ G hG hg₀l hgo
  obtain ⟨r₂, hk₂, hr₂', hw₂⟩ := reading_data_of hg1 hκ₂ hr₂
  obtain ⟨hj, hε, hq⟩ := window_match hW hlab hF hG hmF hmG hrr hnoKK hk₁ hr₁' hw₁ hk₂ hr₂' hw₂
  subst hj
  -- a `t`-dart of the run
  obtain ⟨u, hu, hC⟩ : ∃ u, u ≤ 1 ∧ ¬ (D.lab ((D.φ ^ u) e)).sym = none := by
    rcases hnoKK 0 (by omega) with h | h
    · exact ⟨0, by omega, h⟩
    · exact ⟨1, le_rfl, by simpa using h⟩
  set ec := (D.φ ^ u) e with hec
  have hrev_ec : (D.φ ^ (L - u)) g₀ = rev ec := by
    rw [hrr (L - u) (by omega), show L - (L - u) = u by omega]
  obtain ⟨X, hX⟩ := exists_cyc D.φ ec
  obtain ⟨Y, hY⟩ := exists_cyc D.φ (rev ec)
  have hgec : D.φ.SameCycle g₀ (rev ec) := hrev_ec ▸ ⟨(L - u : ℕ), by simp⟩
  refine hD.red ec X Y hC hX hY (fun hs => hfg ((hesc u).trans (hs.trans hgec.symm)))
    (hnotout u) (fun hs => hgo (hs.trans hgec.symm)) (hlive u) ?_
  -- the values of the two readings
  set n₁ := (h j₁).length
  have hn₁ : n₁ = n := hW.len j₁
  set N := n + 1
  have hℓ₁ : F.length + 1 = n₁ + κ₁.length := by
    have := congrArg List.length hw₁; simp [length_word] at this; omega
  have hℓ₂ : G.length + 1 = (h j₁).length + κ₂.length := by
    have := congrArg List.length hw₂; simp [length_word] at this; omega
  have hget₁ : ∀ v, v < F.length + 1 → ((word (h j₁) ε₁ κ₁).rotate r₁)[v]? =
      some (D.lab ((D.φ ^ v) e)) := by
    intro v hv
    rw [hw₁, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hv), hF.getElem_pow]; rfl
  have hget₂ : ∀ v, v < G.length + 1 → ((word (h j₁) ε₂ κ₂).rotate r₂)[v]? =
      some (D.lab ((D.φ ^ v) g₀)) := by
    intro v hv
    rw [hw₂, List.getElem?_map, List.getElem?_eq_getElem (by simpa using hv), hG.getElem_pow]; rfl
  have hbp₁ := bp_window (h j₁) (by omega) ε₁ κ₁ hk₁ hr₁' (m := L + 1) (by
    intro v hv
    rw [hget₁ v (by omega), hget₁ (v + 1) (by omega)]
    simpa using hnoKK v hv) (by omega)
  have hnoKK₂ : ∀ v, v + 1 < L + 1 → ¬ (D.lab ((D.φ ^ v) g₀)).sym = none ∨
      ¬ (D.lab ((D.φ ^ (v + 1)) g₀)).sym = none := by
    intro v hv
    rw [hrr v (by omega), hrr (v + 1) (by omega), hlab, hlab, Lbl.sym_inv, Lbl.sym_inv]
    rcases hnoKK (L - (v + 1)) (by omega) with h1 | h1
    · right; exact h1
    · left; rw [show L - (v + 1) + 1 = L - v by omega] at h1; exact h1
  have hbp₂ := bp_window (h j₁) (by omega) ε₂ κ₂ hk₂ hr₂' (m := L + 1) (by
    intro v hv
    rw [hget₂ v (by omega), hget₂ (v + 1) (by omega)]
    simpa using hnoKK₂ v hv) (by omega)
  -- reading of `f` from `φ ec`
  obtain ⟨B₁, hB₁, hB₁e⟩ := hF.rotate_pow (k := u + 1) (by omega)
  obtain ⟨X', hX', hX'e⟩ := hX.next
  have hφec : D.φ ec = (D.φ ^ (u + 1)) e := by rw [hec, pow_succ', Perm.mul_apply]
  rw [hφec] at hX' hX'e
  have hXB : X' = B₁ := hX'.unique hB₁
  have e1 : X ++ [ec] = (e :: F).rotate (u + 1) := by rw [← hX'e, hXB, hB₁e]
  have hval₁ : val (X.map D.lab) * lev (D.lab ec) =
      val ((word (h j₁) ε₁ κ₁).rotate (r₁ + (u + 1))) := by
    calc val (X.map D.lab) * lev (D.lab ec) = val ((X ++ [ec]).map D.lab) := by
          rw [List.map_append, val_append]; simp [val, evW]
      _ = val (((e :: F).rotate (u + 1)).map D.lab) := by rw [e1]
      _ = _ := by rw [List.map_rotate, ← hw₁, List.rotate_rotate]
  -- reading of `g` from `rev ec`
  obtain ⟨B₂, hB₂, hB₂e⟩ := hG.rotate_pow (k := L - u) (by omega)
  rw [hrev_ec] at hB₂ hB₂e
  have hYB : Y = B₂ := hY.unique hB₂
  have hval₂ : lev (D.lab (rev ec)) * val (Y.map D.lab) =
      val ((word (h j₁) ε₂ κ₂).rotate (r₂ + (L - u))) := by
    calc lev (D.lab (rev ec)) * val (Y.map D.lab) = val ((rev ec :: Y).map D.lab) := by
          rw [List.map_cons, val_cons]
      _ = val (((g₀ :: G).rotate (L - u)).map D.lab) := by rw [hYB, hB₂e]
      _ = _ := by rw [List.map_rotate, ← hw₂, List.rotate_rotate]
  -- block-aligned values
  set y₁ : K := if ε₁ then (g j₁)⁻¹ else g j₁
  set y₂ : K := if ε₂ then (g j₁)⁻¹ else g j₁
  have hlen₁ : (word (h j₁) ε₁ κ₁).length = n₁ + κ₁.length := length_word _ _ _
  have hlen₂ : (word (h j₁) ε₂ κ₂).length = n₁ + κ₂.length := length_word _ _ _
  have hC₁ : ¬ (word (h j₁) ε₁ κ₁)[(r₁ + u) % (n₁ + κ₁.length)]?.map Lbl.sym = some none := by
    rw [← hlen₁, add_comm r₁, ← List.getElem?_rotate (by rw [hlen₁]; omega), hget₁ u (by omega)]
    simpa using hC
  have hbs₁ := block_start_succ (Nat.mod_lt _ (by omega)) hC₁
  have hidx₁ : ((r₁ + u) % (n₁ + κ₁.length) + 1) % (n₁ + κ₁.length) =
      (r₁ + (u + 1)) % (n₁ + κ₁.length) := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; rfl
  rw [hidx₁] at hbs₁
  have hV₁ : val ((word (h j₁) ε₁ κ₁).rotate (r₁ + (u + 1))) =
      val ((word (h j₁) ε₁ [y₁]).rotate ((bp n₁ κ₁.length ε₁ r₁ + (u + 1)) % (n₁ + 1))) := by
    rw [← List.rotate_mod, hlen₁, val_rotate_block (h j₁) ε₁ κ₁ y₁ hκ₁ hk₁ (Nat.mod_lt _ (by omega))
      hbs₁, hbp₁ (u + 1) (by omega)]
  have hC₂ : ¬ (word (h j₁) ε₂ κ₂)[(r₂ + (L - u)) % (n₁ + κ₂.length)]?.map Lbl.sym = some none := by
    rw [← hlen₂, add_comm r₂, ← List.getElem?_rotate (by rw [hlen₂]; omega),
      hget₂ (L - u) (by omega), hrev_ec, hlab]
    simpa [Lbl.sym_inv] using hC
  have hbs₂ := block_start_self (Nat.mod_lt _ (by omega)) hC₂
  have hV₂ : val ((word (h j₁) ε₂ κ₂).rotate (r₂ + (L - u))) =
      val ((word (h j₁) ε₂ [y₂]).rotate ((bp n₁ κ₂.length ε₂ r₂ + (L - u)) % (n₁ + 1))) := by
    rw [← List.rotate_mod, hlen₂, val_rotate_block (h j₁) ε₂ κ₂ y₂ hκ₂ hk₂ (Nat.mod_lt _ (by omega))
      ⟨fun he => le_of_lt (hbs₂.1 he), fun he => Or.inr (hbs₂.2 he)⟩, hbp₂ (L - u) (by omega)]
  -- the second relator is the inverse of the first
  have hW₂ : word (h j₁) ε₂ [y₂] = rinv Lbl.inv (word (h j₁) ε₁ [y₁]) := by
    rw [rinv_word]
    have hε' : ε₂ = !ε₁ := by rw [hε]; simp
    subst hε'
    cases ε₁ <;> simp [y₁, y₂]
  set a := (bp n₁ κ₂.length ε₂ r₂ + (L - u)) % (n₁ + 1)
  have ha : a < n₁ + 1 := Nat.mod_lt _ (by omega)
  have hlenW₁ : (word (h j₁) ε₁ [y₁]).length = n₁ + 1 := by rw [length_word, List.length_singleton]
  have hrot2 : (word (h j₁) ε₂ [y₂]).rotate a =
      rinv Lbl.inv ((word (h j₁) ε₁ [y₁]).rotate (n₁ + 1 - a)) := by
    rw [hW₂, rinv_rotate _ _ (by rw [hlenW₁]; omega), hlenW₁, show n₁ + 1 - (n₁ + 1 - a) = a by omega]
  have hq₂ : bp n₁ κ₂.length ε₂ r₂ < n₁ + 1 := bp_lt hr₂'
  have hmod : (n₁ + 1 - a) % (n₁ + 1) = ((bp n₁ κ₁.length ε₁ r₁ + (u + 1)) % (n₁ + 1)) % (n₁ + 1) := by
    rw [Nat.mod_mod]
    have hq' : bp n₁ κ₁.length ε₁ r₁ = (n₁ + 1 - bp n₁ κ₂.length ε₂ r₂ + (n₁ + 1 - (L + 1))) %
        (n₁ + 1) := by rw [hq, hn₁]
    rw [hq']
    exact mod_helper (by omega) (by omega)
  have hrot1 : (word (h j₁) ε₁ [y₁]).rotate (n₁ + 1 - a) =
      (word (h j₁) ε₁ [y₁]).rotate ((bp n₁ κ₁.length ε₁ r₁ + (u + 1)) % (n₁ + 1)) := by
    rw [← List.rotate_mod, hlenW₁, hmod, ← hlenW₁, List.rotate_mod]
  set V := val ((word (h j₁) ε₁ [y₁]).rotate ((bp n₁ κ₁.length ε₁ r₁ + (u + 1)) % (n₁ + 1)))
  have hx : val (X.map D.lab) = V * (lev (D.lab ec))⁻¹ := by
    rw [← hV₁, ← hval₁]; group
  have hy : val (Y.map D.lab) = lev (D.lab ec) * V⁻¹ := by
    have h1 : lev (D.lab (rev ec)) = (lev (D.lab ec))⁻¹ := by rw [hlab, lev_inv]
    rw [h1, hV₂, hrot2, val_rinv, hrot1] at hval₂
    calc val (Y.map D.lab) = lev (D.lab ec) * ((lev (D.lab ec))⁻¹ * val (Y.map D.lab)) := by group
      _ = _ := by rw [hval₂]
  rw [List.map_append, val_append, hx, hy]
  group

open Classical in
/-- **Every relator face of a minimal diagram has at least 7 corners.** -/
theorem corners_seven_FP {n L : ℕ} (hW : WinHyp h n L) (hg1 : ∀ j, g j ≠ 1) {D : Diag E (Lbl K)}
    (hD : FinalFP h g D) {z : E × Bool} (hz : ¬ ghost D.φ z) (hzo : ¬ D.φ.SameCycle D.o z) :
    7 ≤ corners D.φ z := by
  obtain ⟨F, hF⟩ := exists_cyc D.φ z
  set nf := F.length + 1 with hnf
  have hnf1 : n + 1 ≤ nf := by
    obtain ⟨j, ε, κ, hκ, hr⟩ := hD.rel z F hF hz hzo
    obtain ⟨r, hk, -, hw⟩ := reading_data_of hg1 hκ hr
    have := congrArg List.length hw
    simp [length_word, hW.len] at this; omega
  have hN := hW.bound
  have hW6 : 6 * L < nf := by omega
  have hL1 : 1 ≤ L := by have := hW.L2; omega
  set P : ℕ → Prop := fun i => 3 ≤ deg D.φ (rev ((D.φ ^ i) z)) with hP
  have hlive : ∀ k, ¬ ghost D.φ ((D.φ ^ k) z) := fun k h =>
    hz ((ghost_comp (compSetoid_of_sameCycle (⟨k, by simp⟩ : D.φ.SameCycle z ((D.φ ^ k) z)))).2 h)
  have hwin : ∀ i < nf, ∃ j < L, P (i + j) := by
    intro i hi
    by_contra hcon
    push_neg at hcon
    obtain ⟨B, hB, hBe⟩ := hF.rotate_pow (k := i) hi
    have hBlen : B.length = F.length := by
      have := congrArg List.length hBe; simpa using this
    have hpow : ∀ j, (D.φ ^ j) ((D.φ ^ i) z) = (D.φ ^ (i + j)) z := by
      intro j; rw [← Perm.mul_apply, ← pow_add, add_comm]
    have hzi : D.φ.SameCycle z ((D.φ ^ i) z) := ⟨i, by simp⟩
    refine no_long_run hW hg1 hD hB (hlive i) (fun h => hzo (h.trans hzi.symm)) (by omega) ?_
    intro j hj
    rw [hpow]
    have h2 : 2 ≤ deg D.φ (rev ((D.φ ^ (i + j)) z)) :=
      two_le_deg (hD.leaf _ (fun h => hlive (i + j) ((ghost_iff_rev _).2 h)))
    have h3 := hcon j hj
    simp only [hP, not_le] at h3
    omega
  have hcls : cls (Perm.SameCycle.setoid D.φ) z = (Finset.range nf).image fun i => (D.φ ^ i) z := by
    ext w
    rw [mem_cls, Finset.mem_image]
    show D.φ.SameCycle z w ↔ _
    rw [hF.sameCycle_iff, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, ?_, (hF.getElem_pow i hi).symm⟩
      rw [Finset.mem_range]; simp only [List.length_cons] at hi; omega
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      have hi' : i < (z :: F).length := by simp only [List.length_cons]; omega
      exact ⟨i, hi', hF.getElem_pow i hi'⟩
  have hK : corners D.φ z = ((Finset.range nf).filter P).card := by
    unfold corners
    rw [hcls, Finset.filter_image, Finset.card_image_of_injOn]
    intro i hi j hj hij
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
    exact hF.pow_inj hi.1 hj.1 hij
  have hper : ∀ i, (if P (i + nf) then 1 else 0) = (if P i then 1 else 0) := by
    intro i
    simp only [hP]
    rw [pow_add, Perm.mul_apply, hF.pow_period]
  have hcount : nf ≤ L * ((Finset.range nf).filter P).card := by
    calc nf = ∑ _i ∈ Finset.range nf, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range nf, ∑ j ∈ Finset.range L, if P (i + j) then 1 else 0 := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨j, hj, hPj⟩ := hwin i (Finset.mem_range.1 hi)
          exact le_trans (by simp [hPj]) (Finset.single_le_sum (f := fun j => if P (i + j) then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj))
      _ = ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range nf, if P (i + j) then 1 else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range nf, if P i then 1 else 0 :=
          Finset.sum_congr rfl fun j _ =>
            sum_shift_periodic (f := fun i => if P i then 1 else 0) hper j
      _ = L * ((Finset.range nf).filter P).card := by
          rw [Finset.sum_const, Finset.card_range, ← Finset.sum_filter, Finset.sum_const]
          simp only [smul_eq_mul, mul_one]
  rw [hK]
  by_contra hlt
  push_neg at hlt
  have : L * ((Finset.range nf).filter P).card ≤ L * 6 := Nat.mul_le_mul_left _ (by omega)
  omega

end SmallCancel.FP
