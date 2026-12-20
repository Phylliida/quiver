import QuiverMutation.TLPSurf.DGauge

/-!
# Neighbours of a flipped label and gauge certificates (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips": "We check
exchange matrices and degrees together."

* `nbr_ac`: for a label `k` on the diagonal `ac` of a quadrilateral `a < b < c < d` (`d = ∞`
  allowed), `polyD T i k = [i on ab] + [i on cd] - [i on bc] - [i on ad]`.
* `nbr_S1`: for a radius `k` of a folded pair with base face `(A, b, A + n)`,
  `polyD T i k = [i on Ab] - [i on b(A+n)]`.
* `gcert_ac`, `gcert_S1`: the gauge certificates of these two flips with reference degrees `mD`
  (`c = cnt sx - cnt sy`), and the lifted chain from the old to the new arc.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

/-- The arrows at `k` come from the faces with a `k`-side. -/
lemma polyD_ik (T : Fin m → DArc) (k i : Fin m) :
    polyD n T i k = ∑ F ∈ (faceSet n T).filter (KSide n T k), (fw n T F i k - fw n T F k i) := by
  rw [polyD_split k i k, (rem_k k i).1, zero_add]

variable (n) in
/-- Reference degrees of a labelled triangulation. -/
noncomputable def mDg (T : Fin m → DArc) (i j : Fin m) : ℤ := mD n (T i) (T j)

/-- The second coordinate of a lifted chord (`u + n` at the puncture). -/
def wst (n u : ℕ) (w : Option ℕ) : ℕ := w.getD (u + n)

lemma sits_coord {T : Fin m → DArc} {j : Fin m} {u : ℕ} {w : Option ℕ}
    (h : Sits n T j (u, w)) : ∃ t, Sh n t ∧ (T j).a + t = u ∧ (T j).b + t = wst n u w := by
  rcases w with _ | v
  · obtain ⟨h1, t, ht, e⟩ := sits_spoke h
    have : (T j).b = (T j).a + n := h1.1
    exact ⟨t, ht, e.symm, by unfold wst; simp only [Option.getD_none]; omega⟩
  · obtain ⟨-, t, ht, e1, e2⟩ := sits_fin h
    exact ⟨t, ht, e1.symm, by unfold wst; simp only [Option.getD_some]; omega⟩

lemma num_of {T : Fin m → DArc} (hT : IsDTri n T) (i : Fin m) : Num n (T i) := by
  have := valid_coord hT i; exact ⟨this.1, this.2.1, this.2.2.1⟩

lemma num_of_valid {y : DArc} (hy : DValid n y) : Num n y := by
  unfold DValid at hy; unfold Num; omega

/-! ### Configuration ac -/

section AC

variable {T : Fin m → DArc} (hT : IsDTri n T) {a b c : ℕ} {d : Option ℕ}
  (hq : QuadD n T a b c d) (ha : n ≤ a) (ha3 : a < 3 * n) (hc : c < a + n)
  (hd : ∀ w, d = some w → w ≤ a + n)
  {k : Fin m} (hk : ¬ IsRad n (T k)) {sx : ℕ} (hsx : sx = n ∨ sx = 2 * n ∨ sx = 3 * n)
  (hxa : (T k).a + sx = a) (hxc : (T k).b + sx = c)
include hT hq ha ha3 hc hd hk hsx hxa hxc

set_option maxHeartbeats 1000000 in
/-- **Neighbours of the diagonal `ac`**. -/
theorem nbr_ac (i : Fin m) :
    polyD n T i k = ind (Sits n T i (a, some b)) + ind (Sits n T i (c, d)) -
      (ind (Sits n T i (b, some c)) + ind (Sits n T i (a, d))) := by
  have hq0 := hq
  obtain ⟨h1, h2, h3, eab, ebc, ecd, ead⟩ := hq
  have ck := valid_coord hT k
  have hks : ¬ SpokeLab n T (T k) := fun h => hk h.1
  have hX : Sits n T k (a, some c) := by
    have := sits_of_fin hks (s := sx) (by unfold Sh; omega); rwa [hxa, hxc] at this
  have nab : ¬ Sits n T k (a, some b) := fun hs => by
    have := sits_same hT hX hs; simp at this; omega
  have nbc : ¬ Sits n T k (b, some c) := fun hs => sits_two hT hX hs h1 (by omega)
  have ncd : ¬ Sits n T k (c, d) := fun hs => by
    rcases d with _ | w
    · exact hks (sits_spoke hs).1
    · exact sits_two hT hX hs (by omega) (by omega)
  have nad : ¬ Sits n T k (a, d) := fun hs => by
    have := sits_same hT hX hs; subst this; have := h3 c rfl; omega
  have fF1 : IsFace n T (a, b, some c) :=
    ⟨h1, fun w hw => (Option.some.inj hw) ▸ h2, eab, Or.inr ⟨k, hX⟩, ebc⟩
  have fF2 : IsFace n T (a, c, d) := ⟨lt_trans h1 h2, h3, Or.inr ⟨k, hX⟩, ead, ecd⟩
  obtain ⟨ta1, ta2, ta3⟩ := normT_cases (n := n) (u := a) (by omega)
  have hL := sum_two_faces hT fF1 fF2 (by simp only; omega) (by simp only; omega) (by simp only; omega)
    (by simp only; omega) (fun w hw => by simp at hw; omega) (fun w hw => hd w hw)
    (by unfold normF; simp only [ne_eq, Prod.mk.injEq]; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT hX (t := normT n a) ta1 ta2)))
    (by unfold normF KSide; simp only
        exact Or.inl (sits_sub hT hX (t := normT n a) ta1 ta2))
    (fun F hF hK => by
      obtain ⟨t, ht, hpos⟩ := kside_shift hT hF hK hX (by simp only; omega) (by simp only; omega)
      have hfF := hF
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT hF ht
      rcases face_ac hT hq0 hG (by simpa using hpos) with hG' | hG'
      · exact Or.inl (eq_normF hfF.1.1 (by omega) hG')
      · exact Or.inr (eq_normF hfF.1.1 (by omega) hG')) i k
  rw [polyD_ik, hL]
  unfold fw
  simp only [hX, nab, nbc, ncd, nad, and_true, and_false, true_and, false_and]
  have z : ind False = 0 := ind_neg id
  rw [z]
  ring

omit hT hq ha ha3 hc hd hk hsx hxa hxc in
lemma pos_ind4 {P Q R S : Prop} (h : 0 < ind P + ind Q - (ind R + ind S)) : P ∨ Q := by
  by_contra hc
  push Not at hc
  rw [ind_neg hc.1, ind_neg hc.2] at h
  have := ind_nonneg R; have := ind_nonneg S
  linarith

omit hT hq ha ha3 hc hd hk hsx hxa hxc in
lemma neg_ind4 {P Q R S : Prop} (h : 0 < -(ind P + ind Q - (ind R + ind S))) : R ∨ S := by
  by_contra hc
  push Not at hc
  rw [ind_neg hc.1, ind_neg hc.2] at h
  have := ind_nonneg P; have := ind_nonneg Q
  linarith

variable {y : DArc} (hyv : DValid n y) {sy : ℕ} (hsy : Sh n sy) (hya : y.a + sy = b)
  (hyb : y.b + sy = wst n b d)
include hyv hsy hya hyb

set_option maxHeartbeats 2000000 in
/-- **The gauge certificate of the flip `ac ↦ bd`** [P10-PROOF, type D, Flips, case 1/2]: with
reference degrees `mD`, the new height is `q' k = q k + s + cnt sx - cnt sy`, and the lifts satisfy
`ac ≤ bd ≤ T(ac)`. -/
theorem gcert_ac :
    GCert (polyD n T) k (mDg n T) (mDg n (Function.update T k y)) (cnt n sx - cnt n sy) ∧
      LCh n (T k) sx y sy := by
  have hn : 0 < n := by omega
  have nbr := nbr_ac hT hq ha ha3 hc hd hk hsx hxa hxc
  obtain ⟨h1, h2, h3, -, -, -, -⟩ := hq
  have hsx' : Sh n sx := by unfold Sh; omega
  have hupd : ∀ i, i ≠ k → Function.update T k y i = T i := fun i hi => Function.update_of_ne hi _ _
  have hTk' : Function.update T k y k = y := Function.update_self _ _ _
  have nk := num_of hT k
  have ny := num_of_valid hyv
  have hWd : (wst n a d = a + n ∧ wst n b d = b + n ∧ wst n c d = c + n) ∨
      (c < wst n a d ∧ wst n a d ≤ a + n ∧ wst n b d = wst n a d ∧ wst n c d = wst n a d) := by
    rcases d with _ | w
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; exact ⟨h3 w rfl, hd w rfl, rfl, rfl⟩
  have hnk : ∀ j, 0 < polyD n T j k → j ≠ k := by
    rintro j hj rfl; rw [polyD_self] at hj; exact lt_irrefl _ hj
  have hnk' : ∀ j, 0 < polyD n T k j → j ≠ k := by
    rintro j hj rfl; rw [polyD_self] at hj; exact lt_irrefl _ hj
  have kin : ∀ j, 0 < polyD n T j k → Sits n T j (a, some b) ∨ Sits n T j (c, d) := by
    intro j hj; rw [nbr j] at hj; exact pos_ind4 hj
  have kout : ∀ j, 0 < polyD n T k j → Sits n T j (b, some c) ∨ Sits n T j (a, d) := by
    intro j hj; rw [polyD_isSkew n T j k, nbr j] at hj; exact neg_ind4 hj
  have hab : ∀ j, Sits n T j (a, some b) → ∃ t, Sh n t ∧ (T j).a + t = a ∧ (T j).b + t = b := by
    intro j hs; obtain ⟨t, ht, e1, e2⟩ := sits_coord hs; exact ⟨t, ht, e1, e2⟩
  have hbc : ∀ j, Sits n T j (b, some c) → ∃ t, Sh n t ∧ (T j).a + t = b ∧ (T j).b + t = c := by
    intro j hs; obtain ⟨t, ht, e1, e2⟩ := sits_coord hs; exact ⟨t, ht, e1, e2⟩
  have hcd : ∀ j, Sits n T j (c, d) → ∃ t, Sh n t ∧ (T j).a + t = c ∧ (T j).b + t = wst n c d :=
    fun j hs => sits_coord hs
  have had : ∀ j, Sits n T j (a, d) → ∃ t, Sh n t ∧ (T j).a + t = a ∧ (T j).b + t = wst n a d :=
    fun j hs => sits_coord hs
  have ch := fun {x y : DArc} (hx : Num n x) (hy : Num n y) {s t : ℕ} (hs : Sh n s) (ht : Sh n t)
    (h : LCh n x s y t) => mD_chain hn hx hy hs ht h
  refine ⟨⟨fun i j hi hj => ?_, fun j hj => ?_, fun i hi => ?_, fun i j hi hj hik hkj => ?_,
    fun i j hi hj hki hjk => ?_⟩, ?_⟩
  · unfold mDg; rw [hupd i hi, hupd j hj]
  · unfold mDg; rw [hTk', hupd j (hnk j hj)]
    have nj := num_of hT j
    rcases kin j hj with hs | hs
    · obtain ⟨t, ht, e1, e2⟩ := hab j hs
      rw [(ch nj nk ht hsx' (by unfold LCh; omega)).1, (ch nj ny ht hsy (by unfold LCh; omega)).2]
      ring
    · obtain ⟨t, ht, e1, e2⟩ := hcd j hs
      rw [(ch nk nj hsx' ht (by unfold LCh; omega)).2, (ch ny nj hsy ht (by unfold LCh; omega)).1]
      ring
  · unfold mDg; rw [hTk', hupd i (hnk' i hi)]
    have ni := num_of hT i
    rcases kout i hi with hs | hs
    · obtain ⟨t, ht, e1, e2⟩ := hbc i hs
      rw [(ch nk ni hsx' ht (by unfold LCh; omega)).1, (ch ni ny ht hsy (by unfold LCh; omega)).1]
      ring
    · obtain ⟨t, ht, e1, e2⟩ := had i hs
      rw [(ch nk ni hsx' ht (by unfold LCh; omega)).1, (ch ni ny ht hsy (by unfold LCh; omega)).1]
      ring
  · unfold mDg
    have ni := num_of hT i; have nj := num_of hT j
    rcases kin i hik with hs | hs <;> rcases kout j hkj with hs' | hs'
    · obtain ⟨t, ht, e1, e2⟩ := hab i hs; obtain ⟨t', ht', f1, f2⟩ := hbc j hs'
      rw [(ch ni nk ht hsx' (by unfold LCh; omega)).1, (ch nk nj hsx' ht' (by unfold LCh; omega)).1,
        (ch ni nj ht ht' (by unfold LCh; omega)).1]; ring
    · obtain ⟨t, ht, e1, e2⟩ := hab i hs; obtain ⟨t', ht', f1, f2⟩ := had j hs'
      rw [(ch ni nk ht hsx' (by unfold LCh; omega)).1, (ch nk nj hsx' ht' (by unfold LCh; omega)).1,
        (ch ni nj ht ht' (by unfold LCh; omega)).1]; ring
    · obtain ⟨t, ht, e1, e2⟩ := hcd i hs; obtain ⟨t', ht', f1, f2⟩ := hbc j hs'
      rw [(ch nk ni hsx' ht (by unfold LCh; omega)).2, (ch nk nj hsx' ht' (by unfold LCh; omega)).1,
        (ch nj ni ht' ht (by unfold LCh; omega)).2]; ring
    · obtain ⟨t, ht, e1, e2⟩ := hcd i hs; obtain ⟨t', ht', f1, f2⟩ := had j hs'
      rw [(ch nk ni hsx' ht (by unfold LCh; omega)).2, (ch nk nj hsx' ht' (by unfold LCh; omega)).1,
        (ch nj ni ht' ht (by unfold LCh; omega)).2]; ring
  · unfold mDg; rw [hTk', hupd i hi, hupd j hj]
    have ni := num_of hT i; have nj := num_of hT j
    rcases kout i hki with hs | hs <;> rcases kin j hjk with hs' | hs'
    · obtain ⟨t, ht, e1, e2⟩ := hbc i hs; obtain ⟨t', ht', f1, f2⟩ := hab j hs'
      rw [(ch ni ny ht hsy (by unfold LCh; omega)).1, (ch nj ny ht' hsy (by unfold LCh; omega)).2,
        (ch nj ni ht' ht (by unfold LCh; omega)).2]; ring
    · obtain ⟨t, ht, e1, e2⟩ := hbc i hs; obtain ⟨t', ht', f1, f2⟩ := hcd j hs'
      rw [(ch ni ny ht hsy (by unfold LCh; omega)).1, (ch ny nj hsy ht' (by unfold LCh; omega)).1,
        (ch ni nj ht ht' (by unfold LCh; omega)).1]; ring
    · obtain ⟨t, ht, e1, e2⟩ := had i hs; obtain ⟨t', ht', f1, f2⟩ := hab j hs'
      rw [(ch ni ny ht hsy (by unfold LCh; omega)).1, (ch nj ny ht' hsy (by unfold LCh; omega)).2,
        (ch nj ni ht' ht (by unfold LCh; omega)).2]; ring
    · obtain ⟨t, ht, e1, e2⟩ := had i hs; obtain ⟨t', ht', f1, f2⟩ := hcd j hs'
      rw [(ch ni ny ht hsy (by unfold LCh; omega)).1, (ch ny nj hsy ht' (by unfold LCh; omega)).1,
        (ch ni nj ht ht' (by unfold LCh; omega)).1]; ring
  · unfold LCh; omega

end AC

/-! ### Configuration S1 (a radius of the folded pair) -/

section S1

variable {T : Fin m → DArc} (hT : IsDTri n T) {k : Fin m} (hk : IsRad n (T k)) (hF : IsFolded n T)
  {A b : ℕ} (hA : A = (T k).a + n) (h1 : A < b) (h2 : b < A + n) (eAb : EdgeL n T (A, some b))
  (ebA : EdgeL n T (b, some (A + n)))
include hT hk hF hA h1 h2 eAb ebA

set_option maxHeartbeats 1000000 in
/-- **Neighbours of a radius of the folded pair**: `polyD T i k = [i on Ab] - [i on b(A+n)]`. -/
theorem nbr_S1 (i : Fin m) :
    polyD n T i k = ind (Sits n T i (A, some b)) - ind (Sits n T i (b, some (A + n))) := by
  have ck := valid_coord hT k
  have hkb : (T k).b = (T k).a + n := hk
  have hks : ¬ SpokeLab n T (T k) := fun h => h.2 hF
  have hkbase : Sits n T k (A, some (A + n)) := by
    have := sits_of_fin hks (s := n) (by unfold Sh; omega)
    rwa [hkb, show (T k).a + n + n = A + n by omega, ← hA] at this
  have nA : ¬ Sits n T k (A, some b) := by
    intro h; obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h; unfold Sh at hs0; omega
  have nB : ¬ Sits n T k (b, some (A + n)) := by
    intro h; obtain ⟨-, s0, hs0, e1, e2⟩ := sits_fin h; unfold Sh at hs0; omega
  have fFb : IsFace n T (A, b, some (A + n)) :=
    ⟨h1, fun w hw => (Option.some.inj hw) ▸ h2, eAb, Or.inr ⟨k, hkbase⟩, ebA⟩
  obtain ⟨ta1, ta2, ta3⟩ := normT_cases (n := n) (u := A) (by omega)
  have hL := sum_one_face hT (P := KSide n T k) fFb (by simp only; omega) (by simp only; omega)
    (fun w hw => by simp only [Option.some.injEq] at hw ⊢; omega)
    (by unfold normF KSide; simp only
        exact Or.inr (Or.inl (sits_sub hT hkbase (t := normT n A) ta1 ta2)))
    (fun F hF' hK => by
      obtain ⟨t1, ht1', hpos⟩ := kside_shift hT hF' hK hkbase (by simp only; omega)
        (by simp only; omega)
      have hfF := hF'
      unfold faceSet faceBox at hfF; rw [Finset.mem_filter] at hfF
      simp only [Finset.mem_product, Finset.mem_range] at hfF
      obtain ⟨hG, -⟩ := isFace_fadd_of_mem hT hF' ht1'
      have := face_base hT hF h1 h2 eAb ebA hG (by simpa using hpos)
      exact eq_normF hfF.1.1 (by omega) this) i k
  rw [polyD_ik, hL]
  unfold fw
  simp only [hkbase, nA, nB, and_true, and_false, true_and, false_and]
  have z : ind False = 0 := ind_neg id
  rw [z]
  ring

variable {t : ℕ} (ht : t = n ∨ t = 2 * n) (ht1 : t ≤ b) (ht2 : b < t + n)
include ht ht1 ht2

set_option maxHeartbeats 2000000 in
/-- **The gauge certificate of flipping a radius of the folded pair** [P10-PROOF, type D, Flips,
case 3, reversed]: the new spoke at `b` (tag of the retained radius) has `q' k = q k + s + 1 - cnt t`;
the lifts satisfy `r_a ≤ r_b ≤ T r_a`. -/
theorem gcert_S1 :
    GCert (polyD n T) k (mDg n T)
      (mDg n (Function.update T k ⟨b - t, b - t + n, !(T k).t⟩)) (cnt n n - cnt n t) ∧
      LCh n (T k) n ⟨b - t, b - t + n, !(T k).t⟩ t := by
  have hn : 0 < n := by omega
  have nbr := nbr_S1 hT hk hF hA h1 h2 eAb ebA
  set y : DArc := ⟨b - t, b - t + n, !(T k).t⟩ with hy
  have hsx' : Sh n n := by unfold Sh; omega
  have hsy : Sh n t := by unfold Sh; omega
  have hupd : ∀ i, i ≠ k → Function.update T k y i = T i := fun i hi => Function.update_of_ne hi _ _
  have hTk' : Function.update T k y k = y := Function.update_self _ _ _
  have nk := num_of hT k
  have hkb : (T k).b = (T k).a + n := hk
  have ny : Num n y := by unfold Num; simp only [hy]; omega
  have hya : y.a + t = b := by simp only [hy]; omega
  have hyb : y.b + t = b + n := by simp only [hy]; omega
  have hnk : ∀ j, 0 < polyD n T j k → j ≠ k := by
    rintro j hj rfl; rw [polyD_self] at hj; exact lt_irrefl _ hj
  have hnk' : ∀ j, 0 < polyD n T k j → j ≠ k := by
    rintro j hj rfl; rw [polyD_self] at hj; exact lt_irrefl _ hj
  have kin : ∀ j, 0 < polyD n T j k → Sits n T j (A, some b) := by
    intro j hj; rw [nbr j] at hj
    by_contra hc; rw [ind_neg hc] at hj; have := ind_nonneg (Sits n T j (b, some (A + n))); linarith
  have kout : ∀ j, 0 < polyD n T k j → Sits n T j (b, some (A + n)) := by
    intro j hj; rw [polyD_isSkew n T j k, nbr j] at hj
    by_contra hc; rw [ind_neg hc] at hj; have := ind_nonneg (Sits n T j (A, some b)); linarith
  have hab : ∀ j, Sits n T j (A, some b) → ∃ t, Sh n t ∧ (T j).a + t = A ∧ (T j).b + t = b := by
    intro j hs; obtain ⟨t, ht, e1, e2⟩ := sits_coord hs; exact ⟨t, ht, e1, e2⟩
  have hba : ∀ j, Sits n T j (b, some (A + n)) →
      ∃ t, Sh n t ∧ (T j).a + t = b ∧ (T j).b + t = A + n := by
    intro j hs; obtain ⟨t, ht, e1, e2⟩ := sits_coord hs; exact ⟨t, ht, e1, e2⟩
  have ch := fun {x y : DArc} (hx : Num n x) (hy : Num n y) {s t : ℕ} (hs : Sh n s) (ht : Sh n t)
    (h : LCh n x s y t) => mD_chain hn hx hy hs ht h
  refine ⟨⟨fun i j hi hj => ?_, fun j hj => ?_, fun i hi => ?_, fun i j hi hj hik hkj => ?_,
    fun i j hi hj hki hjk => ?_⟩, ?_⟩
  · unfold mDg; rw [hupd i hi, hupd j hj]
  · unfold mDg; rw [hTk', hupd j (hnk j hj)]
    have nj := num_of hT j
    obtain ⟨t', ht', e1, e2⟩ := hab j (kin j hj)
    rw [(ch nj nk ht' hsx' (by unfold LCh; omega)).1, (ch nj ny ht' hsy (by unfold LCh; omega)).2]
    ring
  · unfold mDg; rw [hTk', hupd i (hnk' i hi)]
    have ni := num_of hT i
    obtain ⟨t', ht', e1, e2⟩ := hba i (kout i hi)
    rw [(ch nk ni hsx' ht' (by unfold LCh; omega)).1, (ch ni ny ht' hsy (by unfold LCh; omega)).1]
    ring
  · unfold mDg
    have ni := num_of hT i; have nj := num_of hT j
    obtain ⟨t', ht', e1, e2⟩ := hab i (kin i hik)
    obtain ⟨t'', ht'', f1, f2⟩ := hba j (kout j hkj)
    rw [(ch ni nk ht' hsx' (by unfold LCh; omega)).1, (ch nk nj hsx' ht'' (by unfold LCh; omega)).1,
      (ch ni nj ht' ht'' (by unfold LCh; omega)).1]; ring
  · unfold mDg; rw [hTk', hupd i hi, hupd j hj]
    have ni := num_of hT i; have nj := num_of hT j
    obtain ⟨t', ht', e1, e2⟩ := hba i (kout i hki)
    obtain ⟨t'', ht'', f1, f2⟩ := hab j (kin j hjk)
    rw [(ch ni ny ht' hsy (by unfold LCh; omega)).1, (ch nj ny ht'' hsy (by unfold LCh; omega)).2,
      (ch nj ni ht'' ht' (by unfold LCh; omega)).2]; ring
  · unfold LCh; omega

end S1

end QuiverMutation.TLP.Punctured
