import QuiverMutation.TLPSurf.DGaugeFlip
import QuiverMutation.TLPSurf.Deg

/-!
# Type D: the pairwise test and its sufficiency (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Model and degrees",
"Test and sufficiency": "As in type A, extend by taking the maximum height of an initial lift below
the point in question. ... The flip calculations now give a proper move at every requested label
and a linearly proper class at every step."

* `mD_lift_mono`, `mD_lift_succ`: `mD z ·` along lifts (monotone, `+1` per period).
* `phatD n T₀ p y = max_i (p i - mD (T₀ i) y)`, `phatD_lch` (`P = p̂ + cnt` is monotone with
  increments `≤ 1` along lifted chains), `phatD_eq` (`= p` on the labels when the test passes).
* `arrow_lch`: every arrow lies in a face, so its two lifts form a lifted chain; `phatD_arrow`: the
  degrees `mD + δp̂` lie in `{0,1}` on all arrows of every triangulation.
* `typeD_step`: the family of all tagged triangulations with degrees `mD + δp̂` is closed under flips
  with a legal sign; `tlpOnline_of_hdegD` (**sufficiency, online**).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

set_option maxHeartbeats 4000000 in
/-- `mD z ·` is antitone along lifts: `x + s ≤ y + t` (distinct) gives
`mD z y + cnt s ≤ mD z x + cnt t`. -/
lemma mD_lift_mono (hn : 0 < n) {z x y : DArc} (hz : Num n z) (hx : Num n x) (hy : Num n y)
    {s t : ℕ} (hs : Sh n s) (ht : Sh n t) (h1 : x.a + s ≤ y.a + t) (h2 : x.b + s ≤ y.b + t)
    (h3 : ¬ (x.a + s = y.a + t ∧ x.b + s = y.b + t)) :
    mD n z y + cnt n s ≤ mD n z x + cnt n t := by
  obtain ⟨z1, z2, z3⟩ := hz; obtain ⟨x1, x2, x3⟩ := hx; obtain ⟨y1, y2, y3⟩ := hy
  rcases mD_cases (n := n) z x with ⟨e, c1⟩ | ⟨e, c1⟩ | ⟨e, c1⟩ <;>
  rcases mD_cases (n := n) z y with ⟨f, d1⟩ | ⟨f, d1⟩ | ⟨f, d1⟩ <;>
  rcases cnt_cases hn hs with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
  rcases cnt_cases hn ht with ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ <;>
  rw [e, f, e1, f1] <;> omega

set_option maxHeartbeats 4000000 in
/-- One period: `y + t ≤ x + s + n` (not equal) gives `mD z x + cnt t ≤ mD z y + cnt s + 1`. -/
lemma mD_lift_succ (hn : 0 < n) {z x y : DArc} (hz : Num n z) (hx : Num n x) (hy : Num n y)
    {s t : ℕ} (hs : Sh n s) (ht : Sh n t) (h1 : y.a + t ≤ x.a + s + n) (h2 : y.b + t ≤ x.b + s + n)
    (h3 : ¬ (y.a + t = x.a + s + n ∧ y.b + t = x.b + s + n)) :
    mD n z x + cnt n t ≤ mD n z y + cnt n s + 1 := by
  obtain ⟨z1, z2, z3⟩ := hz; obtain ⟨x1, x2, x3⟩ := hx; obtain ⟨y1, y2, y3⟩ := hy
  rcases mD_cases (n := n) z x with ⟨e, c1⟩ | ⟨e, c1⟩ | ⟨e, c1⟩ <;>
  rcases mD_cases (n := n) z y with ⟨f, d1⟩ | ⟨f, d1⟩ | ⟨f, d1⟩ <;>
  rcases cnt_cases hn hs with ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ | ⟨e0, e1⟩ <;>
  rcases cnt_cases hn ht with ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ | ⟨f0, f1⟩ <;>
  rw [e, f, e1, f1] <;> omega

variable (n) in
/-- **The monotone periodic extension** of heights `p` on the arcs of `T₀` [P10-PROOF, type D, Test
and sufficiency]: `p̂(y) = max_i (p i - mD (T₀ i) y)`. -/
noncomputable def phatD (T₀ : Fin m → DArc) (p : Fin m → ℤ) (y : DArc) : ℤ :=
  if h : Nonempty (Fin m) then
    Finset.univ.sup' (Finset.univ_nonempty_iff.2 h) (fun i => p i - mD n (T₀ i) y)
  else 0

lemma le_phatD (T₀ : Fin m → DArc) (p : Fin m → ℤ) (y : DArc) (i : Fin m) :
    p i - mD n (T₀ i) y ≤ phatD n T₀ p y := by
  unfold phatD
  rw [dif_pos ⟨i⟩]
  exact Finset.le_sup' (fun i => p i - mD n (T₀ i) y) (Finset.mem_univ i)

lemma phatD_le {T₀ : Fin m → DArc} {p : Fin m → ℤ} {y : DArc} {c : ℤ} (hm : Nonempty (Fin m))
    (h : ∀ i, p i - mD n (T₀ i) y ≤ c) : phatD n T₀ p y ≤ c := by
  unfold phatD
  rw [dif_pos hm]
  exact Finset.sup'_le _ _ (fun i _ => h i)

/-- **`P = p̂ + cnt` along a lifted chain**: `P(x, s) ≤ P(y, t) ≤ P(x, s) + 1`. -/
lemma phatD_lch (hn : 0 < n) {T₀ : Fin m → DArc} (hT₀ : ∀ i, Num n (T₀ i)) (p : Fin m → ℤ)
    (hm : Nonempty (Fin m)) {x y : DArc} (hx : Num n x) (hy : Num n y) {s t : ℕ} (hs : Sh n s)
    (ht : Sh n t) (h : LCh n x s y t) :
    phatD n T₀ p x + cnt n s ≤ phatD n T₀ p y + cnt n t ∧
      phatD n T₀ p y + cnt n t ≤ phatD n T₀ p x + cnt n s + 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  constructor
  · have : phatD n T₀ p x ≤ phatD n T₀ p y + cnt n t - cnt n s := phatD_le hm (fun i => by
      have := mD_lift_mono hn (hT₀ i) hx hy hs ht h1 h2 h5
      have := le_phatD (n := n) T₀ p y i
      linarith)
    linarith
  · have : phatD n T₀ p y ≤ phatD n T₀ p x + cnt n s + 1 - cnt n t := phatD_le hm (fun i => by
      have := mD_lift_succ hn (hT₀ i) hx hy hs ht h3 h4 h6
      have := le_phatD (n := n) T₀ p x i
      linarith)
    linarith

variable (n) in
/-- **The pairwise test** (D2): `p i - p j ≤ mD (T i) (T j)`. -/
def TestD (T : Fin m → DArc) (p : Fin m → ℤ) : Prop := ∀ i j, p i - p j ≤ mD n (T i) (T j)

/-- On the labels `p̂ = p` when the test passes. -/
lemma phatD_eq {T : Fin m → DArc} {p : Fin m → ℤ} (ht : TestD n T p) (j : Fin m) :
    phatD n T p (T j) = p j := by
  apply le_antisymm
  · exact phatD_le ⟨j⟩ (fun i => by have := ht i j; linarith)
  · have := le_phatD (n := n) T p (T j) j
    rw [mD_self] at this; linarith

/-! ### Arrows lie in faces -/

lemma fw_nonneg (T : Fin m → DArc) (F : ℕ × ℕ × Option ℕ) (i j : Fin m) : 0 ≤ fw n T F i j := by
  unfold fw ind; split_ifs <;> norm_num

lemma edge_n_folded {T : Fin m → DArc} (hn : 2 ≤ n) {u : ℕ} (h : EdgeL n T (u, some (u + n))) :
    IsFolded n T := by
  rcases h with h | ⟨i, hi⟩
  · simp only [Option.some.injEq] at h; omega
  · obtain ⟨h1, s, hs, e1, e2⟩ := sits_fin hi
    by_contra hF
    exact h1 ⟨show (T i).b = (T i).a + n by omega, hF⟩

lemma spoke_not_folded {T : Fin m → DArc} {p : ℕ} (h : EdgeL n T (p, none)) : ¬ IsFolded n T := by
  rcases h with h | ⟨i, hi⟩
  · simp at h
  · exact (sits_spoke hi).1.2

/-- **An arrow lies in a face**: its two labels have lifts forming a lifted chain (in either
direction). -/
theorem arrow_lch {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {i j : Fin m}
    (h : 0 < polyD n T i j) :
    ∃ s t, Sh n s ∧ Sh n t ∧ (LCh n (T i) s (T j) t ∨ LCh n (T j) t (T i) s) := by
  obtain ⟨F, hF, hpos⟩ : ∃ F ∈ faceSet n T, 0 < fw n T F i j := by
    by_contra hc
    push Not at hc
    have : polyD n T i j ≤ 0 := by
      unfold polyD
      apply Finset.sum_nonpos
      intro F hF
      have := hc F hF
      have := fw_nonneg (n := n) T F j i
      linarith
    linarith
  unfold faceSet at hF; rw [Finset.mem_filter] at hF
  obtain ⟨u, v, w⟩ := F
  obtain ⟨-, f1, f2, euv, euw, evw⟩ := hF
  simp only at f1 f2 euv euw evw
  have hv := (euv.fin_lt hT)
  have hW : (wst n u w = u + n ∧ wst n v w = v + n ∧ v < u + n) ∨
      (wst n u w = wst n v w ∧ v < wst n u w ∧ wst n u w ≤ u + n) := by
    rcases w with _ | w'
    · left
      refine ⟨rfl, rfl, ?_⟩
      have hF := spoke_not_folded euw
      by_contra hc
      exact hF (edge_n_folded hn (show EdgeL n T (u, some (u + n)) by
        rwa [show v = u + n by omega] at euv))
    · right
      have := (euw.fin_lt hT)
      exact ⟨rfl, f2 w' rfl, by unfold wst; simp only [Option.getD_some]; omega⟩
  unfold fw at hpos
  simp only at hpos
  have three : ∀ P Q R : Prop, 0 < ind P + ind Q + ind R → P ∨ Q ∨ R := by
    intro P Q R h
    by_contra hc
    push Not at hc
    rw [ind_neg hc.1, ind_neg hc.2.1, ind_neg hc.2.2] at h
    norm_num at h
  rcases three _ _ _ hpos with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨s, hs, e1, e2⟩ := sits_coord hi
    obtain ⟨t, ht, f1', f2'⟩ := sits_coord hj
    simp only [wst, Option.getD_some] at e2
    exact ⟨s, t, hs, ht, Or.inl (by unfold LCh; omega)⟩
  · obtain ⟨s, hs, e1, e2⟩ := sits_coord hi
    obtain ⟨t, ht, f1', f2'⟩ := sits_coord hj
    exact ⟨s, t, hs, ht, Or.inl (by unfold LCh; omega)⟩
  · obtain ⟨s, hs, e1, e2⟩ := sits_coord hi
    obtain ⟨t, ht, f1', f2'⟩ := sits_coord hj
    simp only [wst, Option.getD_some] at f2'
    exact ⟨s, t, hs, ht, Or.inr (by unfold LCh; omega)⟩

/-- **Face condition** [P10-PROOF, type D, (D1)]: on every arrow of every tagged triangulation the
degrees `mD + δp̂` lie in `{0,1}`. -/
theorem phatD_arrow {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {T₀ : Fin m → DArc}
    (hT₀ : ∀ i, Num n (T₀ i)) (p : Fin m → ℤ) {i j : Fin m} (h : 0 < polyD n T i j) :
    0 ≤ mDg n T i j + phatD n T₀ p (T j) - phatD n T₀ p (T i) ∧
      mDg n T i j + phatD n T₀ p (T j) - phatD n T₀ p (T i) ≤ 1 := by
  have hn0 : 0 < n := by omega
  obtain ⟨s, t, hs, ht, hl | hl⟩ := arrow_lch hT hn h
  · have e := (mD_chain hn0 (num_of hT i) (num_of hT j) hs ht hl).1
    have := phatD_lch hn0 hT₀ p ⟨i⟩ (num_of hT i) (num_of hT j) hs ht hl
    unfold mDg; rw [e]; constructor <;> linarith
  · have e := (mD_chain hn0 (num_of hT j) (num_of hT i) ht hs hl).2
    have := phatD_lch hn0 hT₀ p ⟨i⟩ (num_of hT j) (num_of hT i) ht hs hl
    unfold mDg; rw [e]; constructor <;> linarith

/-! ### The family of tagged triangulations with heights `p̂` -/

/-- Labelled tagged triangulations of the once-punctured `n`-gon. -/
abbrev DTri (n m : ℕ) := {T : Fin m → DArc // IsDTri n T}

/-- The flip on `DTri`. -/
noncomputable def DTri.flip (hn : 2 ≤ n) (x : DTri n m) (k : Fin m) : DTri n m :=
  ⟨dflip n x.1 k, isDTri_dflip x.2 hn k⟩

variable (n) in
/-- Degrees `mD + δp̂` of a tagged triangulation. -/
noncomputable def hdegD (T₀ : Fin m → DArc) (p : Fin m → ℤ) (x : DTri n m) (i j : Fin m) : ℤ :=
  mDg n x.1 i j + phatD n T₀ p (x.1 j) - phatD n T₀ p (x.1 i)

/-- **Every flip is legal with the sign given by `p̂`** [P10-PROOF, type D, Flips: "Every case admits
a choice of sign if the two old and new arc heights come from a monotone function with the period
rule"]. -/
theorem typeD_step (hn : 2 ≤ n) {T₀ : Fin m → DArc} (hT₀ : ∀ i, Num n (T₀ i)) (p : Fin m → ℤ)
    (x : DTri n m) (k : Fin m) :
    ∃ s : ℤ, (s = 0 ∨ s = 1) ∧ ∀ i j, 0 < polyD n (x.flip hn k).1 i j →
      0 ≤ hdegD n T₀ p (x.flip hn k) i j ∧
        dstep (polyD n x.1) k (hdegD n T₀ p x) s i j = hdegD n T₀ p (x.flip hn k) i j := by
  obtain ⟨T, hT⟩ := x
  have hn0 : 0 < n := by omega
  obtain ⟨c, s1, s2, hs1, hs2, hc, hl⟩ := gauge_dflip hT hn k
  set T' := dflip n T k with hT'
  have hTT' : IsDTri n T' := isDTri_dflip hT hn k
  set q : Fin m → ℤ := fun i => phatD n T₀ p (T i) with hq
  refine ⟨phatD n T₀ p (T' k) - phatD n T₀ p (T k) - c, ?_, fun i j hij => ⟨?_, ?_⟩⟩
  · rcases hl with ⟨e, hl⟩ | ⟨e, hl⟩
    · have := phatD_lch hn0 hT₀ p ⟨k⟩ (num_of hT k) (num_of hTT' k) hs1 hs2 hl
      rw [e]; omega
    · have := phatD_lch hn0 hT₀ p ⟨k⟩ (num_of hTT' k) (num_of hT k) hs2 hs1 hl
      rw [e]; omega
  · exact (phatD_arrow hTT' hn hT₀ p hij).1
  · have hij' : 0 < mutate k (polyD n T) i j := by rw [← polyD_dflip hT hn k]; exact hij
    have e := dstep_of_gcert (polyD_isSkew n T) hc q (phatD n T₀ p (T' k) - phatD n T₀ p (T k) - c)
      i j hij'
    have hq' : Function.update q k (q k + (phatD n T₀ p (T' k) - phatD n T₀ p (T k) - c) + c) =
        fun i => phatD n T₀ p (T' i) := by
      funext i
      by_cases hi : i = k
      · subst hi; rw [Function.update_self, hq]; ring
      · rw [Function.update_of_ne hi, hT', dflip_apply_ne T hi]
    rw [hq'] at e
    unfold hdegD
    exact e

/-- **Sufficiency, online** [P10-PROOF, type D, Test and sufficiency]: a totally proper order with
degrees `mD + δp̂` is online TLP. -/
theorem tlpOnline_of_hdegD (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {T₀ : Fin m → DArc}
    (hT₀ : ∀ i, Num n (T₀ i)) (p : Fin m → ℤ) {o : Equiv.Perm (Fin m)}
    (ho : TotallyProper (polyD n T) o) (hd : HasCut (polyD n T) o (hdegD n T₀ p ⟨T, hT⟩)) :
    TLPOnline (polyD n T) o :=
  family_tlpOnline (Bx := fun x : DTri n m => polyD n x.1) (Dx := hdegD n T₀ p)
    (nxt := DTri.flip hn) (fun x => polyD_isSkew n x.1) (fun x k => polyD_dflip x.2 hn k)
    (typeD_step hn hT₀ p) (x := ⟨T, hT⟩) ho hd

end QuiverMutation.TLP.Punctured
