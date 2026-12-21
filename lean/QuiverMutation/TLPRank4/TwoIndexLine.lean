import QuiverMutation.TLPRank4.Jump

/-!
# Two-index words in arbitrary rank, I: the line semantics (TLP5, M1)

[P10-PROOF, "Acceleration for words on two indices in arbitrary rank"]. The words on two letters
`f, s` are the walks on the line of alternating centres `c t` (`lineP`): at position `t` the letter
`c t` moves forward, the other letter `c (t - 1) = c (t + 1)` moves back. Every realization of a word
keeps the exterior heights; the heights of the two centres at position `t` are `(a, b)` (first and
second centre).

* `EqOnArr.sol_iff`, `sol_cob`: the difference system of a word depends on the gauge only on the
  arrows, and a coboundary of the gauge is a shift of the heights.
* `cenH`, `LEdge`, `LEnd`, `WSol`: the line form of `Sol` (forward letter: `(a, b) ↦ (b, y)` with
  `a ≤ y ≤ a + 1`; backward letter: `(a, b) ↦ (x, a)` with `b - 1 ≤ x ≤ b`), `IsLine.sol_iff_wsol`.
* `wsol_of_fun` (**realization**): a function `h` of the slots with the edge constraints at all
  positions of `[L, R]`, the vertical constraints `0 ≤ h (t + 2) - h t ≤ 1` and the end constraints
  at `q` realizes every walk inside `[L, R]` ending at `q`.
* `wsol_fwdw`, `wsol_bwdw`: a realization of a monotone pass is such a function on its interval;
  `wsol_append`: a realization of `u ++ w` contains one of `w` from the end of `u`.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### The difference system: gauge on arrows, coboundaries -/

lemma EqOnArr.edgeOK_iff {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    (p : Fin n → ℤ) : EdgeOK B g p ↔ EdgeOK B g' p := by
  unfold EdgeOK
  exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hij => by rw [h i j hij]

lemma EqOnArr.endOK_iff {B : Mat n} {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    (p : Fin n → ℤ) : EndOK B g p ↔ EndOK B g' p := by
  unfold EndOK
  exact forall_congr' fun i => forall_congr' fun k => forall_congr' fun j =>
    imp_congr_right fun hik => imp_congr_right fun hkj => by rw [h i k hik, h k j hkj]

theorem EqOnArr.sol_iff : ∀ (w : List (Fin n)) {B : Mat n} (_ : IsSkew B)
    {g g' : Fin n → Fin n → ℤ}, EqOnArr B g g' → ∀ p, (Sol B g w p ↔ Sol B g' w p)
  | [], B, _, g, g', h, p => by simp only [Sol, h.edgeOK_iff, h.endOK_iff]
  | k :: w, B, hB, g, g', h, p => by
    have ih := EqOnArr.sol_iff w (mutate_isSkew hB) (h.fstep hB k)
    simp only [Sol, h.edgeOK_iff, ih]

lemma edgeOK_cob {B : Mat n} {g : Fin n → Fin n → ℤ} {q p : Fin n → ℤ} :
    EdgeOK B (cob g q) p ↔ EdgeOK B g (p + q) := by
  unfold EdgeOK cob
  simp only [Pi.add_apply]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma endOK_cob {B : Mat n} {g : Fin n → Fin n → ℤ} {q p : Fin n → ℤ} :
    EndOK B (cob g q) p ↔ EndOK B g (p + q) := by
  unfold EndOK cob
  simp only [Pi.add_apply]
  refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun j =>
    imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith

lemma update_add (p q : Fin n → ℤ) (k : Fin n) (y : ℤ) :
    Function.update p k y + q = Function.update (p + q) k (y + q k) := by
  funext v
  by_cases hv : v = k
  · subst hv; simp
  · simp [Function.update_of_ne hv]

/-- **A coboundary of the gauge is a shift of the heights.** -/
theorem sol_cob : ∀ (w : List (Fin n)) (B : Mat n) (g : Fin n → Fin n → ℤ) (q p : Fin n → ℤ),
    Sol B (cob g q) w p ↔ Sol B g w (p + q)
  | [], B, g, q, p => by simp only [Sol, edgeOK_cob, endOK_cob]
  | k :: w, B, g, q, p => by
    simp only [Sol, edgeOK_cob, fstep_cob, sol_cob w, update_add]
    refine and_congr_right fun _ => ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y + q k, ?_, ?_, h3⟩,
      fun ⟨y, h1, h2, h3⟩ => ⟨y - q k, ?_, ?_, by rwa [sub_add_cancel]⟩⟩
    · simp only [Pi.add_apply]; linarith
    · simp only [Pi.add_apply]; linarith
    · simp only [Pi.add_apply] at h1; linarith
    · simp only [Pi.add_apply] at h2; linarith

/-! ### Walks on the line -/

section Walks

variable (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n)

/-- Heights `a` at the first centre and `b` at the second centre of position `t`, `0` elsewhere. -/
def cenH (t a b : ℤ) : Fin n → ℤ := fun v => if v = c t then a else if v = c (t + 1) then b else 0

/-- The edge constraints at position `t` with centre heights `(a, b)`. -/
def LEdge (t a b : ℤ) : Prop := EdgeOK (Bt t) (Gt t) (cenH c t a b)

/-- The two-path (end) constraints at position `t`. -/
def LEnd (t a b : ℤ) : Prop := EndOK (Bt t) (Gt t) (cenH c t a b)

/-- **The line form of the difference system of a word**: the letter `c t` moves forward and
replaces `(a, b)` by `(b, y)`, `a ≤ y ≤ a + 1`; any other letter moves back and replaces `(a, b)`
by `(x, a)`, `b - 1 ≤ x ≤ b`. -/
def WSol : ℤ → ℤ → ℤ → List (Fin n) → Prop
  | t, a, b, [] => LEdge Bt Gt c t a b ∧ LEnd Bt Gt c t a b
  | t, a, b, l :: w => LEdge Bt Gt c t a b ∧
      if l = c t then ∃ y, a ≤ y ∧ y ≤ a + 1 ∧ WSol (t + 1) b y w
      else ∃ x, b - 1 ≤ x ∧ x ≤ b ∧ WSol (t - 1) x a w

/-- The position after one letter. -/
def wstep (t : ℤ) (l : Fin n) : ℤ := if l = c t then t + 1 else t - 1

/-- The final position of a walk. -/
def wend : ℤ → List (Fin n) → ℤ
  | t, [] => t
  | t, l :: w => wend (wstep c t l) w

/-- The walk stays in `[L, R]`. -/
def WIn (L R : ℤ) : ℤ → List (Fin n) → Prop
  | t, [] => L ≤ t ∧ t ≤ R
  | t, l :: w => L ≤ t ∧ t ≤ R ∧ WIn L R (wstep c t l) w

/-- The forward pass `c t, c (t + 1), …` of length `m`. -/
def fwdw : ℤ → ℕ → List (Fin n)
  | _, 0 => []
  | t, m + 1 => c t :: fwdw (t + 1) m

/-- The backward pass `c (t - 1), c (t - 2), …` of length `m`. -/
def bwdw : ℤ → ℕ → List (Fin n)
  | _, 0 => []
  | t, m + 1 => c (t - 1) :: bwdw (t - 1) m

/-- The monotone pass from `t` to `t'`. -/
def pathw (t t' : ℤ) : List (Fin n) :=
  if t ≤ t' then fwdw c t (t' - t).toNat else bwdw c t (t - t').toNat

/-- **The test words**: from `0` to `A`, then to `B`. -/
def testW (A B : ℤ) : List (Fin n) := pathw c 0 A ++ pathw c A B

/-- **Realization by a function of the slots.** -/
theorem wsol_of_fun (h : ℤ → ℤ) {L R q : ℤ}
    (hE : ∀ t, L ≤ t → t ≤ R → LEdge Bt Gt c t (h t) (h (t + 1)))
    (hV : ∀ t, L ≤ t → t + 1 ≤ R → 0 ≤ h (t + 2) - h t ∧ h (t + 2) - h t ≤ 1)
    (hN : LEnd Bt Gt c q (h q) (h (q + 1))) :
    ∀ (w : List (Fin n)) (t : ℤ), WIn c L R t w → wend c t w = q →
      WSol Bt Gt c t (h t) (h (t + 1)) w
  | [], t, hin, he => by
    simp only [wend] at he; subst he
    exact ⟨hE t hin.1 hin.2, hN⟩
  | l :: w, t, ⟨h1, h2, hin⟩, he => by
    simp only [wend] at he
    refine ⟨hE t h1 h2, ?_⟩
    unfold wstep at hin he
    split_ifs with hl
    · rw [if_pos hl] at hin he
      have ih := wsol_of_fun h hE hV hN w (t + 1) hin he
      have hx : L ≤ t + 1 := by
        cases w with
        | nil => exact hin.1
        | cons _ _ => exact hin.1
      have hx' : t + 1 ≤ R := by
        cases w with
        | nil => exact hin.2
        | cons _ _ => exact hin.2.1
      have := hV t h1 hx'
      refine ⟨h (t + 2), by linarith [this.1], by linarith [this.2], ?_⟩
      rwa [show t + 1 + 1 = t + 2 by ring] at ih
    · rw [if_neg hl] at hin he
      have ih := wsol_of_fun h hE hV hN w (t - 1) hin he
      have hx : L ≤ t - 1 := by
        cases w with
        | nil => exact hin.1
        | cons _ _ => exact hin.1
      have := hV (t - 1) hx (by linarith)
      rw [show t - 1 + 2 = t + 1 by ring] at this
      refine ⟨h (t - 1), by linarith [this.2], by linarith [this.1], ?_⟩
      rwa [sub_add_cancel] at ih

/-- A realization of `u ++ w` contains a realization of `w` from the end of `u`. -/
theorem wsol_append : ∀ (u w : List (Fin n)) (t a b : ℤ), WSol Bt Gt c t a b (u ++ w) →
    ∃ a' b', WSol Bt Gt c (wend c t u) a' b' w
  | [], w, t, a, b, h => ⟨a, b, h⟩
  | l :: u, w, t, a, b, ⟨_, h⟩ => by
    simp only [wend, wstep]
    split_ifs at h ⊢ with hl
    · obtain ⟨y, -, -, h⟩ := h; exact wsol_append u w _ _ _ h
    · obtain ⟨x, -, -, h⟩ := h; exact wsol_append u w _ _ _ h

lemma wend_fwdw : ∀ (m : ℕ) (t : ℤ), wend c t (fwdw c t m) = t + m
  | 0, t => by simp [fwdw, wend]
  | m + 1, t => by
    show wend c (wstep c t (c t)) (fwdw c (t + 1) m) = _
    rw [show wstep c t (c t) = t + 1 by simp [wstep], wend_fwdw m]; push_cast; ring

/-- **A realization of a forward pass is a function of the slots.** -/
theorem wsol_fwdw : ∀ (m : ℕ) (t a b : ℤ), WSol Bt Gt c t a b (fwdw c t m) →
    ∃ h : ℤ → ℤ, h t = a ∧ h (t + 1) = b ∧
      (∀ s, t ≤ s → s ≤ t + m → LEdge Bt Gt c s (h s) (h (s + 1))) ∧
      (∀ s, t ≤ s → s + 1 ≤ t + m → 0 ≤ h (s + 2) - h s ∧ h (s + 2) - h s ≤ 1) ∧
      LEnd Bt Gt c (t + m) (h (t + m)) (h (t + m + 1))
  | 0, t, a, b, ⟨h1, h2⟩ => by
    refine ⟨fun s => if s = t then a else b, by simp, by simp, fun s hs1 hs2 => ?_,
      fun s hs1 hs2 => by push_cast at hs2; omega, ?_⟩
    · push_cast at hs2
      have : s = t := by omega
      subst this; simpa using h1
    · simpa using h2
  | m + 1, t, a, b, ⟨h1, h2⟩ => by
    rw [if_pos rfl] at h2
    obtain ⟨y, hy1, hy2, h3⟩ := h2
    obtain ⟨h', e1, e2, hE, hV, hN⟩ := wsol_fwdw m (t + 1) b y h3
    refine ⟨fun s => if s = t then a else h' s, by simp, ?_, fun s hs1 hs2 => ?_,
      fun s hs1 hs2 => ?_, ?_⟩
    · simp only [show t + 1 ≠ t by omega, if_false]; exact e1
    · push_cast at hs2
      by_cases hs : s = t
      · subst hs; simp only [if_true, show s + 1 ≠ s by omega, if_false, e1]; exact h1
      · simp only [if_neg hs, show s + 1 ≠ t by omega, if_false]
        exact hE s (by omega) (by push_cast; omega)
    · push_cast at hs2
      by_cases hs : s = t
      · subst hs
        simp only [if_true, show s + 2 ≠ s by omega, if_false]
        rw [show s + 2 = s + 1 + 1 by ring, e2]; constructor <;> linarith
      · simp only [if_neg hs, show s + 2 ≠ t by omega, if_false]
        exact hV s (by omega) (by push_cast; omega)
    · simp only [show t + ((m + 1 : ℕ) : ℤ) ≠ t by push_cast; omega,
        show t + ((m + 1 : ℕ) : ℤ) + 1 ≠ t by push_cast; omega, if_false]
      have := hN
      rwa [show t + 1 + (m : ℤ) = t + ((m + 1 : ℕ) : ℤ) by push_cast; ring] at this

end Walks

section LineWalks

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n}

lemma wend_bwdw : ∀ (m : ℕ) (t : ℤ), c (t - 1) ≠ c t → (∀ s, c (s - 1) ≠ c s) →
    wend c t (bwdw c t m) = t - m
  | 0, t, _, _ => by simp [bwdw, wend]
  | m + 1, t, h, hall => by
    simp only [bwdw, wend, wstep, if_neg h]
    rw [wend_bwdw m (t - 1) (hall _) hall]; push_cast; ring

/-- **A realization of a backward pass is a function of the slots.** -/
theorem wsol_bwdw (hc : ∀ s, c (s - 1) ≠ c s) : ∀ (m : ℕ) (t a b : ℤ),
    WSol Bt Gt c t a b (bwdw c t m) →
    ∃ h : ℤ → ℤ, h t = a ∧ h (t + 1) = b ∧
      (∀ s, t - m ≤ s → s ≤ t → LEdge Bt Gt c s (h s) (h (s + 1))) ∧
      (∀ s, t - m ≤ s → s + 1 ≤ t → 0 ≤ h (s + 2) - h s ∧ h (s + 2) - h s ≤ 1) ∧
      LEnd Bt Gt c (t - m) (h (t - m)) (h (t - m + 1))
  | 0, t, a, b, ⟨h1, h2⟩ => by
    refine ⟨fun s => if s = t then a else b, by simp, by simp, fun s hs1 hs2 => ?_,
      fun s hs1 hs2 => by push_cast at hs1; omega, ?_⟩
    · push_cast at hs1
      have : s = t := by omega
      subst this; simpa using h1
    · simpa using h2
  | m + 1, t, a, b, ⟨h1, h2⟩ => by
    rw [if_neg (hc t)] at h2
    obtain ⟨x, hx1, hx2, h3⟩ := h2
    obtain ⟨h', e1, e2, hE, hV, hN⟩ := wsol_bwdw hc m (t - 1) x a h3
    rw [sub_add_cancel] at e2
    refine ⟨fun s => if s = t + 1 then b else h' s, ?_, by simp, fun s hs1 hs2 => ?_,
      fun s hs1 hs2 => ?_, ?_⟩
    · simp only [show t ≠ t + 1 by omega, if_false]; exact e2
    · push_cast at hs1
      by_cases hs : s = t
      · subst hs; simp only [show s ≠ s + 1 by omega, if_false, if_true, e2]; exact h1
      · simp only [show s ≠ t + 1 by omega, show s + 1 ≠ t + 1 by omega, if_false]
        exact hE s (by push_cast; omega) (by omega)
    · push_cast at hs1
      by_cases hs : s = t - 1
      · subst hs
        simp only [show t - 1 ≠ t + 1 by omega, show t - 1 + 2 = t + 1 by ring, if_true,
          if_false, e1]
        constructor <;> linarith
      · simp only [show s ≠ t + 1 by omega, show s + 2 ≠ t + 1 by omega, if_false]
        exact hV s (by push_cast; omega) (by omega)
    · have e3 : t - ((m + 1 : ℕ) : ℤ) = t - 1 - m := by push_cast; ring
      rw [e3]
      simp only [show t - 1 - (m : ℤ) ≠ t + 1 by omega,
        show t - 1 - (m : ℤ) + 1 ≠ t + 1 by omega, if_false]
      exact hN

end LineWalks

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
include L

lemma prev_ne (s : ℤ) : c (s - 1) ≠ c s := by
  have := L.ne (s - 1); rwa [sub_add_cancel, ne_comm] at this

lemma cover {l : Fin n} (hl : l = c 0 ∨ l = c 1) (t : ℤ) : l = c t ∨ l = c (t + 1) := by
  have h0 := L.c_cases t 0
  have h1 := L.c_cases t 1
  rcases hl with rfl | rfl
  · rcases h0 with h | h <;> simp [h]
  · rcases h1 with h | h <;> simp [h]

lemma cenH_fwd (t a b y : ℤ) :
    Function.update (cenH c t a b) (c t) y = cenH c (t + 1) b y := by
  funext v
  have h2 := L.c_succ_succ t
  have hne := L.ne t
  unfold cenH
  by_cases hv : v = c t
  · subst hv; simp [Ne.symm hne, h2]
  · rw [Function.update_of_ne hv, if_neg hv, h2, if_neg hv]

lemma cenH_bwd (t a b y : ℤ) :
    Function.update (cenH c t a b) (c (t - 1)) y + ind (c (t - 1)) (-1) =
      cenH c (t - 1) (y - 1) a := by
  funext v
  have e : c (t + 1) = c (t - 1) := L.c_succ_eq t
  have hne : c (t - 1) ≠ c t := L.prev_ne t
  unfold cenH ind
  simp only [Pi.add_apply, sub_add_cancel]
  by_cases hv : v = c (t - 1)
  · subst hv; simp [hne]; ring
  · rw [Function.update_of_ne hv, if_neg hv, if_neg hv, e, if_neg hv, add_zero]

/-- **`Sol` along the line is `WSol`** (for words on the two centres). -/
theorem sol_iff_wsol : ∀ (w : List (Fin n)) (t a b : ℤ), (∀ l ∈ w, l = c 0 ∨ l = c 1) →
    (Sol (Bt t) (Gt t) w (cenH c t a b) ↔ WSol Bt Gt c t a b w)
  | [], t, a, b, _ => Iff.rfl
  | l :: w, t, a, b, hw => by
    have hw' : ∀ l' ∈ w, l' = c 0 ∨ l' = c 1 := fun l' h => hw l' (List.mem_cons_of_mem _ h)
    simp only [Sol, WSol]
    refine and_congr_right fun _ => ?_
    split_ifs with hl
    · subst hl
      have hval : cenH c t a b (c t) = a := by simp [cenH]
      rw [hval]
      refine exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ => ?_
      rw [← L.step t, L.cenH_fwd t a b y]
      rw [(L.gstep t).symm.sol_iff w (L.skew (t + 1))]
      exact sol_iff_wsol w (t + 1) b y hw'
    · have hl' : l = c (t - 1) := by
        rcases L.cover (hw l (List.mem_cons_self ..)) t with h | h
        · exact absurd h hl
        · rw [h, L.c_succ_eq]
      subst hl'
      have hval : cenH c t a b (c (t - 1)) = b := by
        unfold cenH; rw [if_neg (L.prev_ne t), if_pos (L.c_succ_eq t).symm]
      rw [hval]
      have hB : mutate (c (t - 1)) (Bt t) = Bt (t - 1) := by
        rw [L.step' t, mutate_mutate]
      have hG : EqOnArr (Bt (t - 1)) (fstep (Bt t) (c (t - 1)) (Gt t))
          (cob (Gt (t - 1)) (ind (c (t - 1)) (-1))) := by
        have e1 := (L.gstep (t - 1)).fstep (L.skew (t - 1 + 1)) (c (t - 1))
        rw [sub_add_cancel, hB] at e1
        have e2 := fstep_fstep (L.skew (t - 1)) (L.ref (t - 1)) (c (t - 1))
        rw [L.step' t] at e1 ⊢
        exact e1.trans e2
      constructor
      · rintro ⟨y, h1, h2, h3⟩
        refine ⟨y - 1, by linarith, by linarith, ?_⟩
        rw [hB, hG.sol_iff w (L.skew (t - 1)), sol_cob, L.cenH_bwd] at h3
        exact (sol_iff_wsol w (t - 1) (y - 1) a hw').1 h3
      · rintro ⟨x, h1, h2, h3⟩
        refine ⟨x + 1, by linarith, by linarith, ?_⟩
        rw [hB, hG.sol_iff w (L.skew (t - 1)), sol_cob, L.cenH_bwd, add_sub_cancel_right]
        exact (sol_iff_wsol w (t - 1) x a hw').2 h3

end IsLine

end QuiverMutation.TLP
