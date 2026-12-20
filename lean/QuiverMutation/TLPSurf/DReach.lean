import QuiverMutation.TLPSurf.DSuff

/-!
# Type D: reaching a folded fan, and the reference order (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Flips": "Every
triangulation can be brought to a folded pair by deleting spokes ... Interval flips can then make the
remaining triangulation a fan at the starting vertex of the interval. This gives a path of `n - 2`
peripheral arcs with two leaves attached at the last arc, an orientation of `D_n`. ... Start on the
folded fan, where every cut assignment on the tree gives that cyclic class ... Use the globally
monotone floor function and reverse the indicated flips."

* `dflipSeq`: flips along a word.
* `exists_folded`: flipping spokes reaches the folded form (`folded_of_spoke_flip`: a spoke flipped
  into a radius folds).
* `exists_fan_at`: in the form folded at `a`, flipping a longest arc not starting at `a` produces an
  arc starting at `a`; hence a folded fan at `a` (all labels start at `a`) is reached.
* `fan_arrow`, `fanD_topological`: the arrows of a folded fan increase the second coordinate; a
  topological order is totally proper with reference degrees `mD = 0`.
* `exists_refD`: every tagged triangulation has a totally proper order with degrees `mD + δq`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

variable (n) in
/-- Flips along a word. -/
noncomputable def dflipSeq (T : Fin m → DArc) (ks : List (Fin m)) : Fin m → DArc :=
  ks.foldl (fun T k => dflip n T k) T

@[simp] lemma dflipSeq_nil (T : Fin m → DArc) : dflipSeq n T [] = T := rfl

@[simp] lemma dflipSeq_cons (T : Fin m → DArc) (k : Fin m) (ks : List (Fin m)) :
    dflipSeq n T (k :: ks) = dflipSeq n (dflip n T k) ks := rfl

lemma dflipSeq_append (T : Fin m → DArc) (ks ls : List (Fin m)) :
    dflipSeq n T (ks ++ ls) = dflipSeq n (dflipSeq n T ks) ls := by
  unfold dflipSeq; rw [List.foldl_append]

lemma isDTri_dflipSeq (hn : 2 ≤ n) : ∀ (ks : List (Fin m)) (T : Fin m → DArc), IsDTri n T →
    IsDTri n (dflipSeq n T ks)
  | [], _, h => h
  | k :: ks, T, h => isDTri_dflipSeq hn ks _ (isDTri_dflip h hn k)

lemma dflipSeq_reverse (hn : 2 ≤ n) : ∀ (ks : List (Fin m)) (T : Fin m → DArc), IsDTri n T →
    dflipSeq n (dflipSeq n T ks) ks.reverse = T
  | [], _, _ => rfl
  | k :: ks, T, hT => by
    rw [List.reverse_cons, dflipSeq_append, dflipSeq_cons T k ks,
      dflipSeq_reverse hn ks _ (isDTri_dflip hT hn k)]
    simp only [dflipSeq_cons, dflipSeq_nil]
    exact dflip_dflip hT hn k

lemma dflipSeq_apply_of_not_mem : ∀ (ks : List (Fin m)) (T : Fin m → DArc) {i : Fin m},
    i ∉ ks → dflipSeq n T ks i = T i
  | [], _, _, _ => rfl
  | k :: ks, T, i, hi => by
    rw [dflipSeq_cons, dflipSeq_apply_of_not_mem ks _ (fun h => hi (List.mem_cons_of_mem _ h))]
    exact dflip_apply_ne T (fun e => hi (e ▸ List.mem_cons_self))

lemma polyD_dflipSeq (hn : 2 ≤ n) : ∀ (ks : List (Fin m)) {T : Fin m → DArc}, IsDTri n T →
    polyD n (dflipSeq n T ks) = mutateSeq ks (polyD n T)
  | [], _, _ => rfl
  | k :: ks, T, hT => by
    rw [dflipSeq_cons, polyD_dflipSeq hn ks (isDTri_dflip hT hn k), polyD_dflip hT hn k]
    rfl

/-! ### Reaching the folded form -/

/-- **A spoke flipped into a radius folds the triangulation** (two spokes ↦ folded pair). -/
lemma folded_of_spoke_flip {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {k : Fin m}
    (hk : IsRad n (T k)) (hF : ¬ IsFolded n T) (hy : IsRad n (dflip n T k k)) :
    IsFolded n (dflip n T k) := by
  obtain ⟨y, hfd⟩ := exists_flipData hT hn k
  have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
  have hT' := isDTri_dflip hT hn k
  rw [hdf] at hy hT' ⊢
  rw [Function.update_self] at hy
  obtain ⟨r, hr, hra⟩ : ∃ r, IsRad n (T r) ∧ (T r).a ≠ (T k).a := by
    rcases rad_pair hT hk with ⟨j, hj⟩ | h
    · exfalso
      apply hF
      refine ⟨(T k).a, ?_⟩
      have hkb : (T k).b = (T k).a + n := hk
      rcases Bool.eq_false_or_eq_true (T k).t with h | h
      · exact ⟨⟨j, by rw [hj, h, hkb]; rfl⟩, ⟨k, darc_eq rfl hkb h⟩⟩
      · exact ⟨⟨k, darc_eq rfl hkb h⟩, ⟨j, by rw [hj, h, hkb]; rfl⟩⟩
    · exact h
  have hrk : r ≠ k := fun e => hra (by rw [e])
  have htag : (T r).t = (T k).t := rad_tag_eq hT hr hk hra
  have hyt : y.t ≠ (T k).t := by
    have := hfd.incomp
    unfold DIncomp at this
    rcases this with ⟨-, -, -, h⟩ | ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact absurd hk h
    · exact absurd hy h
    · exact absurd hy h
  have hc := hT'.comp k r
  rw [Function.update_self, Function.update_of_ne hrk] at hc
  have hya : y.a = (T r).a := by
    by_contra hne
    exact hc (Or.inl ⟨hy, hr, hne, by rw [htag]; exact hyt⟩)
  have hyb : y.b = y.a + n := hy
  have hrb : (T r).b = (T r).a + n := hr
  have e1 : Function.update T k y r = T r := Function.update_of_ne hrk _ _
  have e2 : Function.update T k y k = y := Function.update_self _ _ _
  refine ⟨(T r).a, ?_⟩
  rcases Bool.eq_false_or_eq_true (T r).t with h | h
  · refine ⟨⟨k, ?_⟩, ⟨r, ?_⟩⟩
    · rw [e2]; refine darc_eq hya (by rw [hyb, hya]) ?_
      rw [h] at htag; rw [← htag] at hyt; simpa using hyt
    · rw [e1]; exact darc_eq rfl hrb h
  · refine ⟨⟨r, ?_⟩, ⟨k, ?_⟩⟩
    · rw [e1]; exact darc_eq rfl hrb h
    · rw [e2]; refine darc_eq hya (by rw [hyb, hya]) ?_
      rw [h] at htag; rw [← htag] at hyt; simpa using hyt

/-- **Flipping spokes reaches the folded form.** -/
theorem exists_folded (hn : 2 ≤ n) : ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
    (Finset.univ.filter (fun i => IsRad n (T i))).card ≤ N → ∃ ks, IsFolded n (dflipSeq n T ks) := by
  intro N
  induction N with
  | zero =>
    intro T hT hN
    obtain ⟨k, hk⟩ := exists_rad hT (by omega)
    have : k ∈ Finset.univ.filter (fun i => IsRad n (T i)) := by simp [hk]
    have := Finset.card_pos.2 ⟨k, this⟩
    omega
  | succ N ih =>
    intro T hT hN
    by_cases hF : IsFolded n T
    · exact ⟨[], hF⟩
    obtain ⟨k, hk⟩ := exists_rad hT (by omega)
    by_cases hy : IsRad n (dflip n T k k)
    · exact ⟨[k], folded_of_spoke_flip hT hn hk hF hy⟩
    · have hsub : Finset.univ.filter (fun i => IsRad n (dflip n T k i)) ⊂
          Finset.univ.filter (fun i => IsRad n (T i)) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k, by simp [hk], by simp [hy]⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hik : i = k
          · subst hik; exact absurd hi hy
          · rwa [dflip_apply_ne T hik] at hi
      have := Finset.card_lt_card hsub
      obtain ⟨ks, hks⟩ := ih (dflip n T k) (isDTri_dflip hT hn k) (by omega)
      exact ⟨k :: ks, hks⟩

/-! ### Reaching a folded fan -/

/-- **A folded fan at `a` is reached** by flipping, repeatedly, a longest arc not starting at `a`. -/
theorem exists_fan_at (hn : 2 ≤ n) {a : ℕ} : ∀ (N : ℕ) (T : Fin m → DArc), IsDTri n T →
    Folded n T a → (Finset.univ.filter (fun i => (T i).a ≠ a)).card ≤ N →
    ∃ ks, Folded n (dflipSeq n T ks) a ∧ ∀ i, (dflipSeq n T ks i).a = a := by
  intro N
  induction N with
  | zero =>
    intro T hT hF hN
    refine ⟨[], hF, fun i => ?_⟩
    simp only [dflipSeq_nil]
    by_contra hi
    have : i ∈ Finset.univ.filter (fun i => (T i).a ≠ a) := by simp [hi]
    have := Finset.card_pos.2 ⟨i, this⟩
    omega
  | succ N ih =>
    intro T hT hF hN
    by_cases hall : ∀ i, (T i).a = a
    · exact ⟨[], hF, hall⟩
    push Not at hall
    set S := Finset.univ.filter (fun i => (T i).a ≠ a) with hS
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hall; exact ⟨i, by simp [hS, hi]⟩
    obtain ⟨k, hkS, hmax⟩ := S.exists_max_image (fun i => (T i).b - (T i).a) hSne
    have hka : (T k).a ≠ a := by simpa [hS] using hkS
    have hmax' : ∀ l, (T l).a ≠ a → (T l).b - (T l).a ≤ (T k).b - (T k).a :=
      fun l hl => hmax l (by simp [hS, hl])
    have ck := valid_coord hT k
    have haF : a < n := by
      obtain ⟨⟨i0, hi0⟩, -⟩ := hF
      have := (hT.valid i0).1; rw [hi0] at this; exact this
    have hk : ¬ IsRad n (T k) := fun h => hka (folded_rad hT hF h)
    have hFT : IsFolded n T := ⟨a, hF⟩
    obtain ⟨a₀, b₀, c₀, d₀, hq, ha, hd4, hx⟩ := exists_quad_per hT hk
    have hkb := ck.2.2.2.2 hk
    have hkn : (T k).b < (T k).a + n := by
      have := ck.2.2.1; by_contra h; exact hk ((ck.2.2.2.1).1 (by omega))
    rcases d₀ with _ | w
    · exact absurd hFT (spoke_not_folded hq.2.2.2.2.2.1)
    have hw := (hq.2.2.2.2.2.2.fin_lt hT)
    have hlt := hq.2.2.1 w rfl
    have h1 := hq.1
    have h2 := hq.2.1
    -- the edge `(a₀, w)` contains the lift of `T k`; it is a label
    have ead := hq.2.2.2.2.2.2
    rcases hx with ⟨hxa, hxc⟩ | ⟨hxb, hxd⟩
    · exfalso
      rcases ead with h | ⟨l, hl⟩
      · simp only [Option.some.injEq] at h; omega
      · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
        have cl := valid_coord hT l
        unfold Sh at hs
        have hla : (T l).a = (T k).a := by omega
        have := hmax' l (by rw [hla]; exact hka)
        omega
    · simp only [Option.some.injEq] at hxd
      rcases ead with h | ⟨l, hl⟩
      · simp only [Option.some.injEq] at h; omega
      obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
      have cl := valid_coord hT l
      have hla : (T l).a = a := by
        by_contra hla
        have := hmax' l hla
        unfold Sh at hs
        omega
      obtain ⟨y, t, hfd, hyr, ht, hya, hyc⟩ := flipData_fin_bd hT hq ha (by omega) (by omega) hk
        (sx := 2 * n) (by omega) hxb hxd
      have hdf : dflip n T k = Function.update T k y := by unfold dflip; rw [dflipArc_eq hT hfd]
      have hyv := hfd.valid
      have hy_a : y.a = a := by
        unfold DValid at hyv; unfold Sh at hs; omega
      have hupd : ∀ i, i ≠ k → dflip n T k i = T i := fun i hi => dflip_apply_ne T hi
      have hF' : Folded n (dflip n T k) a := by
        obtain ⟨⟨i0, hi0⟩, ⟨j0, hj0⟩⟩ := hF
        have hi0k : i0 ≠ k := by rintro rfl; exact hk (by rw [hi0]; rfl)
        have hj0k : j0 ≠ k := by rintro rfl; exact hk (by rw [hj0]; rfl)
        exact ⟨⟨i0, by rw [hupd i0 hi0k, hi0]⟩, ⟨j0, by rw [hupd j0 hj0k, hj0]⟩⟩
      have hsub : Finset.univ.filter (fun i => (dflip n T k i).a ≠ a) ⊂ S := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨k, hkS, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          rw [hdf, Function.update_self, hy_a]
        · intro i hi
          simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          by_cases hik : i = k
          · subst hik; rw [hdf, Function.update_self] at hi; exact absurd hy_a hi
          · rwa [hupd i hik] at hi
      have := Finset.card_lt_card hsub
      obtain ⟨ks, hks1, hks2⟩ := ih (dflip n T k) (isDTri_dflip hT hn k) hF' (by omega)
      exact ⟨k :: ks, hks1, hks2⟩

/-! ### The folded fan -/

/-- An arrow lies in a face with positive weight. -/
lemma exists_face_pos {T : Fin m → DArc} {i j : Fin m} (h : 0 < polyD n T i j) :
    ∃ F ∈ faceSet n T, 0 < fw n T F i j := by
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

/-- **The arrows of a folded fan increase the second coordinate.** -/
theorem fan_arrow {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {a : ℕ} (hF : IsFolded n T)
    (hall : ∀ i, (T i).a = a) {i j : Fin m} (h : 0 < polyD n T i j) : (T i).b < (T j).b := by
  obtain ⟨F, hF', hpos⟩ := exists_face_pos h
  unfold faceSet at hF'; rw [Finset.mem_filter] at hF'
  obtain ⟨u, v, w⟩ := F
  obtain ⟨-, f1, f2, euv, euw, evw⟩ := hF'
  simp only at f1 f2 euv euw evw
  rcases w with _ | w
  · exact absurd hF (spoke_not_folded euw)
  have hw' := f2 w rfl
  have huv := euv.fin_lt hT
  have huw := euw.fin_lt hT
  unfold fw at hpos
  simp only at hpos
  have three : ∀ P Q R : Prop, 0 < ind P + ind Q + ind R → P ∨ Q ∨ R := by
    intro P Q R h
    by_contra hc
    push Not at hc
    rw [ind_neg hc.1, ind_neg hc.2.1, ind_neg hc.2.2] at h
    norm_num at h
  have ci := valid_coord hT i; have cj := valid_coord hT j
  have hai := hall i; have haj := hall j
  rcases three _ _ _ hpos with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
  · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi
    obtain ⟨-, t, ht, f1', f2'⟩ := sits_fin hj
    unfold Sh at hs ht
    omega
  · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi
    obtain ⟨-, t, ht, f1', f2'⟩ := sits_fin hj
    unfold Sh at hs ht
    omega
  · obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hi
    obtain ⟨-, t, ht, f1', f2'⟩ := sits_fin hj
    unfold Sh at hs ht
    omega

/-- **A folded fan has a totally proper topological order with reference degrees `mD = 0`.** -/
theorem fanD_topological {T : Fin m → DArc} (hT : IsDTri n T) (hn : 2 ≤ n) {a : ℕ}
    (hF : IsFolded n T) (hall : ∀ i, (T i).a = a) :
    ∃ o : Equiv.Perm (Fin m), TotallyProper (polyD n T) o ∧
      ∀ i j, 0 < polyD n T i j → cutDeg o i j = 0 ∧ mDg n T i j = 0 := by
  set key : Fin m → ℕ := fun i => 2 * (T i).b + (if (T i).t then 1 else 0) with hkey
  have hinj : Function.Injective key := by
    intro i j e
    simp only [hkey] at e
    apply hT.inj
    have hb : (T i).b = (T j).b := by split_ifs at e <;> omega
    have ht : (T i).t = (T j).t := by
      rcases Bool.eq_false_or_eq_true (T i).t with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (T j).t with h2 | h2 <;> simp [h1, h2] at e ⊢ <;> omega
    exact darc_eq (by rw [hall i, hall j]) hb ht
  have harr : ∀ i j, 0 < polyD n T i j → key i < key j := by
    intro i j h
    have := fan_arrow hT hn hF hall h
    simp only [hkey]
    split_ifs <;> omega
  refine ⟨ofKey _ hinj, neville_rem_1_2 (polyD_isSkew n T) (fun v w h => ?_), fun i j h => ?_⟩
  · rw [opos_ofKey_lt_iff]; exact harr v w h
  · refine ⟨?_, ?_⟩
    · unfold cutDeg
      rw [if_neg]
      rw [not_lt, le_iff_lt_or_eq]
      left; rw [opos_ofKey_lt_iff]; exact harr i j h
    · have hb := fan_arrow hT hn hF hall h
      unfold mDg mD
      rw [if_pos ⟨by rw [hall i, hall j], hb.le, fun h' => absurd h'.2 hb.ne⟩]

/-! ### The reference order -/

lemma nxtSeqD_val (hn : 2 ≤ n) : ∀ (ks : List (Fin m)) (x : DTri n m),
    (nxtSeq (DTri.flip hn) x ks).1 = dflipSeq n x.1 ks
  | [], _ => rfl
  | k :: ks, x => by
    simp only [nxtSeq, List.foldl_cons] at *
    exact nxtSeqD_val hn ks (DTri.flip hn x k)

/-- **A totally proper reference order for every tagged triangulation**, with degrees `mD + δq`. -/
theorem exists_refD (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) :
    ∃ (o : Equiv.Perm (Fin m)) (q : Fin m → ℤ), TotallyProper (polyD n T) o ∧
      HasCut (polyD n T) o (fun i j => mDg n T i j + q j - q i) := by
  obtain ⟨ks1, hF1⟩ := exists_folded hn _ T hT le_rfl
  set T1 := dflipSeq n T ks1
  have hT1 : IsDTri n T1 := isDTri_dflipSeq hn ks1 T hT
  obtain ⟨a, ha⟩ := hF1
  obtain ⟨ks2, hF2, hall⟩ := exists_fan_at hn _ T1 hT1 ha le_rfl
  set ks := ks1 ++ ks2
  set T₀ := dflipSeq n T ks
  have e0 : T₀ = dflipSeq n T1 ks2 := dflipSeq_append T ks1 ks2
  have hT₀ : IsDTri n T₀ := isDTri_dflipSeq hn ks T hT
  rw [← e0] at hF2 hall
  obtain ⟨o₀, ho₀, hc₀⟩ := fanD_topological hT₀ hn ⟨a, hF2⟩ hall
  have hnum : ∀ i, Num n (T₀ i) := num_of hT₀
  have htest : TestD n T₀ 0 := fun i j => by simp only [Pi.zero_apply, sub_self]; exact mD_nonneg _ _
  have hd₀ : HasCut (polyD n T₀) o₀ (hdegD n T₀ 0 ⟨T₀, hT₀⟩) := by
    intro i j hij
    unfold hdegD
    simp only
    rw [phatD_eq htest, phatD_eq htest, (hc₀ i j hij).1, (hc₀ i j hij).2]
    simp
  obtain ⟨o, -, ho, hd⟩ := family_run (Bx := fun x : DTri n m => polyD n x.1) (Dx := hdegD n T₀ 0)
    (nxt := DTri.flip hn) (fun x => polyD_isSkew n x.1) (fun x k => polyD_dflip x.2 hn k)
    (typeD_step hn hnum 0) ks.reverse ⟨T₀, hT₀⟩ o₀ ho₀ hd₀
  have e : (nxtSeq (DTri.flip hn) (⟨T₀, hT₀⟩ : DTri n m) ks.reverse).1 = T := by
    rw [nxtSeqD_val]; exact dflipSeq_reverse hn ks T hT
  refine ⟨o, fun i => phatD n T₀ 0 (T i), ?_, ?_⟩
  · rw [← e]; exact ho
  · intro i j hij
    rw [← e] at hij
    have := hd i j hij
    rw [this]
    unfold hdegD
    rw [e]

end QuiverMutation.TLP.Punctured
