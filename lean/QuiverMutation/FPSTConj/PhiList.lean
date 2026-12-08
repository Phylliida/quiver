import QuiverMutation.FPSTConj.Embed
import QuiverMutation.FPSTConj.Phi

/-!
# `Q(D)` of a scannable divide and the fence quiver of its braid word

* `ScanDivide.shape`: a valid scannable divide has the event shape required by `phi_qequiv`.
* `ScanDivide.phi1`: FPST's plabic fence word of `D` with the parity rule (caps `σ_l`; nodes `σ_l τ_l` at odd,
  `τ_l σ_l` at even levels); `quiver_qequiv_phi1`: `Q(D) ≃ Q(Φ₁(D))` (corrected FPST Rem. 12.3).
* `ScanDivide.beta`: the braid word `β(D) = left·bulk·right·klub` (FPST Def. 11.3) as a `σ`-word;
  `quiver_qequiv_beta`: `Q(D)` is mutation equivalent to the fence quiver of `β(D)` (FPST Lemma 12.6 + Prop. 6.12).
-/

namespace QuiverMutation.FPSTConj

namespace ScanDivide

variable (D : ScanDivide)

lemma ev_lvl_mem {x : ℕ} (hx : x < D.N) : (D.ev x).lvl ∈ D.L ++ D.w ++ D.R := by
  unfold ev N at *
  split_ifs with h1 h2
  · simp only [List.mem_append]; left; left
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]; exact List.getElem_mem h1
  · simp only [List.mem_append]; left; right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _
  · simp only [List.mem_append]; right
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact List.getElem_mem _

lemma ev_lvl_beyond {x : ℕ} (hx : D.N ≤ x) : (D.ev x).lvl = 0 := by
  unfold ev N at *
  rw [if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma ev_L {x : ℕ} (hx : x < D.L.length) : D.ev x = ⟨false, D.L[x]⟩ := by
  unfold ev; rw [if_pos hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; rfl

lemma ev_w {t : ℕ} (ht : t < D.w.length) : D.ev (D.L.length + t) = ⟨true, D.w[t]⟩ := by
  unfold ev; rw [if_neg (by omega), if_pos (by omega), List.getD_eq_getElem?_getD]
  simp [List.getElem?_eq_getElem ht]

lemma ev_R {t : ℕ} (ht : t < D.R.length) : D.ev (D.L.length + D.w.length + t) = ⟨false, D.R[t]⟩ := by
  unfold ev; rw [if_neg (by omega), if_neg (by omega), List.getD_eq_getElem?_getD,
    show D.L.length + D.w.length + t - D.L.length - D.w.length = t by omega]
  simp [List.getElem?_eq_getElem ht]

/-- A valid scannable divide has the shape of `Shape`. -/
theorem shape {k : ℕ} (hv : D.Valid k) : Shape D.ev D.N D.L.length D.R.length where
  le := by unfold N; omega
  cap_iff x hx := by
    have := (ev_node_iff D x); unfold N at hx
    constructor
    · intro h; rw [h] at this; simp at this; unfold N; omega
    · intro h; cases hn : (D.ev x).node
      · rfl
      · rw [hn] at this; simp at this; unfold N at h; omega
  left x y hxy hy := by
    rw [ev_L D (by omega), ev_L D hy]
    have := List.pairwise_iff_getElem.1 hv.2.1 x y (by omega) hy hxy
    dsimp only; exact Or.inl this
  right x y hx hxy hy := by
    unfold N at hx hy
    obtain ⟨s, rfl⟩ : ∃ s, x = D.L.length + D.w.length + s := ⟨x - D.L.length - D.w.length, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, y = D.L.length + D.w.length + t := ⟨y - D.L.length - D.w.length, by omega⟩
    rw [ev_R D (by omega), ev_R D (by omega)]
    have := List.pairwise_iff_getElem.1 hv.2.2 s t (by omega) (by omega) (by omega)
    dsimp only; exact Or.inl this

/-- The two letters of a node at level `l` (parity rule). -/
def nodePair (l : ℕ) : List Ltr := [firstL ⟨true, l⟩, secondL ⟨true, l⟩ 0 0]

/-- The plabic fence word `Φ₁(D)` (caps `σ_l`; nodes by the parity rule). -/
def phi1 : List Ltr := D.L.map (fun l => ⟨true, l⟩) ++ D.w.flatMap nodePair ++ D.R.map (fun l => ⟨true, l⟩)

/-- Position in the doubled word of position `i` of `Φ₁(D)`. -/
def sig (i : ℕ) : ℕ :=
  if i < D.L.length then 2 * i else if i < D.L.length + 2 * D.w.length then i + D.L.length
  else 2 * i - 2 * D.w.length

lemma sig_strictMono : StrictMono D.sig := by
  intro i j hij; unfold sig; split_ifs <;> omega

lemma flatMap_nodePair_length (w : List ℕ) : (w.flatMap nodePair).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [List.flatMap_cons, List.length_append, ih]; simp [nodePair]; ring

lemma phi1_length : D.phi1.length = D.L.length + 2 * D.w.length + D.R.length := by
  simp only [phi1, List.length_append, List.length_map, flatMap_nodePair_length]

lemma getD_flatMap_pair (w : List ℕ) (t r : ℕ) (ht : t < w.length) (hr : r < 2) (d : Ltr) :
    (w.flatMap nodePair).getD (2 * t + r) d = (nodePair w[t]).getD r d := by
  induction w generalizing t with
  | nil => simp at ht
  | cons l w ih =>
    rcases t with _ | t
    · interval_cases r <;> simp [nodePair]
    · rw [List.flatMap_cons, show 2 * (t + 1) + r = (2 * t + r) + 2 by ring]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [nodePair])]
      have := ih t (by simpa using ht)
      rw [List.getD_eq_getElem?_getD] at this
      simp only [nodePair, List.length_cons, List.length_nil] at this ⊢
      rw [show 2 * t + r + 2 - 2 = 2 * t + r by omega, this]
      rfl

lemma secondL_node_indep (l x M : ℕ) : secondL ⟨true, l⟩ x M = secondL ⟨true, l⟩ 0 0 := by
  simp [secondL]

lemma toW_phi1 (M : ℕ) {i : ℕ} (hi : i < D.phi1.length) : toW D.phi1 i = dbl D.ev M (D.sig i) := by
  rw [phi1_length] at hi
  unfold toW phi1 sig
  by_cases h1 : i < D.L.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_left (by simpa using h1),
      dbl_even, ev_L D h1]
    simp [firstL, List.getElem?_eq_getElem h1]
  · rw [if_neg h1]
    by_cases h2 : i < D.L.length + 2 * D.w.length
    · rw [if_pos h2]
      obtain ⟨t, r, hr, rfl⟩ : ∃ t r, r < 2 ∧ i = D.L.length + (2 * t + r) :=
        ⟨(i - D.L.length) / 2, (i - D.L.length) % 2, by omega, by omega⟩
      have ht : t < D.w.length := by omega
      rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by simp),
        List.getElem?_append_left (by rw [List.length_map, flatMap_nodePair_length]; omega)]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      rw [← List.getD_eq_getElem?_getD, getD_flatMap_pair _ t r ht hr]
      interval_cases r
      · rw [show D.L.length + (2 * t + 0) + D.L.length = 2 * (D.L.length + t) by ring, dbl_even, ev_w D ht]
        simp [nodePair]
      · rw [show D.L.length + (2 * t + 1) + D.L.length = 2 * (D.L.length + t) + 1 by ring, dbl_odd, ev_w D ht,
          secondL_node_indep]
        simp [nodePair]
    · rw [if_neg h2]
      obtain ⟨t, rfl⟩ : ∃ t, i = D.L.length + 2 * D.w.length + t := ⟨i - D.L.length - 2 * D.w.length, by omega⟩
      have ht : t < D.R.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by
          simp only [List.length_append, List.length_map, flatMap_nodePair_length]; omega),
        show 2 * (D.L.length + 2 * D.w.length + t) - 2 * D.w.length = 2 * (D.L.length + D.w.length + t) by omega,
        dbl_even, ev_R D ht]
      simp only [List.length_append, List.length_map, flatMap_nodePair_length,
        show D.L.length + 2 * D.w.length + t - (D.L.length + 2 * D.w.length) = t by omega, List.getElem?_map,
        List.getElem?_eq_getElem ht, Option.map_some, Option.getD_some, firstL]
      rfl

lemma lvl_le {k : ℕ} (hv : D.Valid k) (x : ℕ) : (D.ev x).lvl + 2 ≤ k + 2 := by
  by_cases hx : x < D.N
  · have := hv.1 _ (D.ev_lvl_mem hx); omega
  · rw [D.ev_lvl_beyond (by omega)]; omega

lemma sig_miss {y : ℕ} (hy : ∀ i, D.sig i ≠ y) :
    y % 2 = 1 ∧ (y / 2 < D.L.length ∨ D.L.length + D.w.length ≤ y / 2) := by
  unfold sig at hy
  by_contra hc
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · -- even positions are hit
    by_cases h1 : y / 2 < D.L.length
    · exact hy (y / 2) (by rw [if_pos h1]; omega)
    · by_cases h2 : y / 2 < D.L.length + D.w.length
      · exact hy (y - D.L.length) (by rw [if_neg (by omega), if_pos (by omega)]; omega)
      · exact hy (y / 2 + D.w.length) (by rw [if_neg (by omega), if_neg (by omega)]; omega)
  · have h3 : D.L.length ≤ y / 2 ∧ y / 2 < D.L.length + D.w.length := by omega
    exact hy (y - D.L.length) (by rw [if_neg (by omega), if_pos (by omega)]; omega)

/-- **Corrected FPST Remark 12.3** (list form): `Q(D)` is a relabelling of the quiver of the plabic fence `Φ₁(D)`. -/
theorem quiver_qequiv_phi1 {k : ℕ} (hv : D.Valid k) : QEquiv D.quiver (FQ D.phi1) := by
  have hM : ∀ x < D.N, (D.ev x).lvl + 2 ≤ k + 2 := fun x _ => D.lvl_le hv x
  have h1 := phi_qequiv (M := k + 2) (D.shape hv) hM
  have hiso : ∀ y, (∀ i, D.sig i ≠ y) → ∀ x, x ≠ y →
      (dbl D.ev (k + 2) x).lvl + 2 ≤ (dbl D.ev (k + 2) y).lvl ∨
        (dbl D.ev (k + 2) y).lvl + 2 ≤ (dbl D.ev (k + 2) x).lvl := by
    intro y hy x hxy
    obtain ⟨hodd, hcap⟩ := D.sig_miss hy
    have hcn : (D.ev (y / 2)).node = false := by
      cases hn : (D.ev (y / 2)).node
      · rfl
      · have := (D.ev_node_iff (y / 2)).1 hn; omega
    rw [dbl_lvl_dummy hM ⟨hodd, hcn⟩]
    by_cases hxd : x % 2 = 1 ∧ (D.ev (x / 2)).node = false
    · rw [dbl_lvl_dummy hM hxd]; omega
    · rw [dbl_lvl, if_neg hxd]; have := D.lvl_le hv (x / 2); omega
  have hN : ∀ i, i < D.phi1.length ↔ D.sig i < 2 * D.N := by
    intro i; rw [phi1_length]; unfold sig N; split_ifs <;> omega
  have h2 := qequiv_emb (D.sig_strictMono) hiso hN
  have h3 := qequiv_congr (w := dbl D.ev (k + 2) ∘ D.sig) (w' := toW D.phi1) (N := D.phi1.length)
    (fun i hi => D.toW_phi1 (k + 2) hi)
  exact h1.trans (h2.trans h3)

/-- The braid word `β(D) = left · bulk · right · klub` (FPST Def. 11.3) as a `σ`-word. -/
def beta : List Ltr := (D.L ++ D.w ++ D.R ++ D.w.reverse).map (fun l => ⟨true, l⟩)

lemma filter_nodePair_sig (w : List ℕ) :
    (w.flatMap nodePair).filter (fun a => a.sig) = w.map (fun l => ⟨true, l⟩) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.map_cons]
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [nodePair, firstL, secondL, h]

lemma filter_nodePair_tau (w : List ℕ) :
    (w.flatMap nodePair).filter (fun a => !a.sig) = w.map (fun l => ⟨false, l⟩) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.flatMap_cons, List.filter_append, ih, List.map_cons]
    rcases Nat.mod_two_eq_zero_or_one l with h | h <;> simp [nodePair, firstL, secondL, h]

lemma bwwL_phi1 : bwwL D.phi1 = D.beta := by
  unfold bwwL phi1 beta
  simp only [List.filter_append, filter_nodePair_sig, filter_nodePair_tau]
  rw [List.filter_eq_self.2 (by simp), List.filter_eq_self.2 (by simp), List.filter_eq_nil_iff.2 (by simp),
    List.filter_eq_nil_iff.2 (by simp)]
  simp [List.map_reverse, Function.comp_def]

/-- `Q(D)` is mutation equivalent to the fence quiver of the braid word `β(D)` (FPST Prop. 6.12 + Lemma 12.6;
Casals' quiver of the positive braid word `β(D)`). -/
theorem quiver_qequiv_beta {k : ℕ} (hv : D.Valid k) : QEquiv D.quiver (FQ D.beta) := by
  rw [← bwwL_phi1]
  exact (D.quiver_qequiv_phi1 hv).trans (qequiv_bww _)

end ScanDivide

end QuiverMutation.FPSTConj
