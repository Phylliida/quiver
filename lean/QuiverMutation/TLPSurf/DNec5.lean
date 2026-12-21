import QuiverMutation.TLPSurf.DNec4

/-!
# Type D necessity, part 5: configurations reached by words (TLPSURF, M2)

* `fanL_edge`, `fanR_edge`: after a left (right) fan at `t` keeping `g`, every peripheral arc starting
  (ending) at `t` that does not cross `g` is a label (maximality).
* `test_by_word`: an inequality between the heights of two labels holds if it holds for every height
  vector with degrees in `{0,1}` after some word avoiding them.
* `exists_left_config`, `exists_right_config`: words avoiding `e`, `f` reaching a fan at `t`.
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

lemma folded_lt {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (hF : Folded n T t) : t < n := by
  obtain ⟨⟨r, hr⟩, -⟩ := hF; have := (hT.valid r).1; rw [hr] at this; exact this

/-- **Fan arcs at the left end are labels.** -/
theorem fanL_edge {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (hF : Folded n T t) {g : Fin m}
    (hg : ¬ IsRad n (T g)) (hgt : (T g).a ≠ t) (hgood : ∀ i, GoodL n t T g i) {b : ℕ}
    (hb1 : t + 2 ≤ b) (hb2 : b < t + n) (hz : ¬ PCross n ⟨t, b, false⟩ (T g)) :
    ∃ l, T l = ⟨t, b, false⟩ := by
  have ht := folded_lt hT hF
  have nz : DValid n ⟨t, b, false⟩ := ⟨ht, Or.inl ⟨hb1, hb2, rfl⟩⟩
  apply hT.maximal _ nz
  intro i hd
  have pg := per_facts hT hg
  have ng := noin_of_folded hT hF hg
  have hzr : ¬ IsRad n ⟨t, b, false⟩ := by unfold IsRad; simp only; omega
  unfold DIncomp at hd
  rcases hd with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hi, hin⟩ | ⟨-, hi, hc⟩
  · exact hzr h
  · exact hzr h
  · have := folded_rad hT hF hi; unfold Inside at hin; simp only at hin; omega
  · rcases hgood i with h | h | h | h
    · unfold PCross Cross at hc; simp only at hc; have := per_facts hT hi; omega
    · subst h; exact hz hc
    · exact hi h
    · have pi := per_facts hT hi; have ni := noin_of_folded hT hF hi
      apply hz
      unfold InsideW wL wR at h; unfold PCross Cross at hc ⊢; unfold Inside at ni ng
      simp only at *
      split_ifs at h <;> omega

/-- **Fan arcs at the right end are labels.** -/
theorem fanR_edge {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (hF : Folded n T t) {g : Fin m}
    (hg : ¬ IsRad n (T g)) (hgt : wR n t (T g) ≠ t + 2 * n) (hgood : ∀ i, GoodR n t T g i)
    {z : DArc} (hzv : z.a < n ∧ z.a + 2 ≤ z.b ∧ z.b < z.a + n) (hzf : z.t = false)
    (hzt : wR n t z = t + 2 * n) (hzi : ¬ Inside n t z) (hz : ¬ PCross n z (T g)) :
    ∃ l, T l = z := by
  have ht := folded_lt hT hF
  have nz : DValid n z := ⟨hzv.1, Or.inl ⟨hzv.2.1, hzv.2.2, hzf⟩⟩
  apply hT.maximal _ nz
  intro i hd
  have pg := per_facts hT hg
  have ng := noin_of_folded hT hF hg
  have hzr : ¬ IsRad n z := by unfold IsRad; omega
  unfold DIncomp at hd
  rcases hd with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hi, hin⟩ | ⟨-, hi, hc⟩
  · exact hzr h
  · exact hzr h
  · have := folded_rad hT hF hi; rw [this] at hin; exact hzi hin
  · rcases hgood i with h | h | h | h
    · have pi := per_facts hT hi; have ni := noin_of_folded hT hF hi
      unfold wR at h hzt; unfold PCross Cross at hc; unfold Inside at ni hzi
      split_ifs at h hzt <;> omega
    · subst h; exact hz hc
    · exact hi h
    · have pi := per_facts hT hi; have ni := noin_of_folded hT hF hi
      apply hz
      unfold InsideW wL wR at h; unfold wR at hgt hzt; unfold PCross Cross at hc ⊢
      unfold Inside at ni ng hzi
      split_ifs at h hgt hzt <;> omega

lemma sits_at {T : Fin m → DArc} {i : Fin m} (hs : ¬ SpokeLab n T (T i)) {s A B : ℕ} (hsh : Sh n s)
    (h1 : (T i).a + s = A) (h2 : (T i).b + s = B) : Sits n T i (A, some B) := by
  rw [← h1, ← h2]; exact sits_of_fin hs hsh

/-- **Inequalities through a word** avoiding the two labels. -/
lemma test_by_word (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {o : Equiv.Perm (Fin m)}
    (htlp : TLP (polyD n T) o) {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) (ks : List (Fin m))
    {e f : Fin m} (he : e ∉ ks) (hf : f ∉ ks) {c : ℤ}
    (H : ∀ p' : Fin m → ℤ, (∀ i j, 0 < polyD n (dflipSeq n T ks) i j →
      0 ≤ mDg n (dflipSeq n T ks) i j + p' j - p' i ∧
        mDg n (dflipSeq n T ks) i j + p' j - p' i ≤ 1) → p' e - p' f ≤ c) :
    p e - p f ≤ c := by
  obtain ⟨p', h1, h2, h3⟩ := nec_word hn hT htlp hd ks he hf
  have := H p' h3; rw [h1, h2] at this; exact this

/-- Hypotheses for folding at `t` keeping `e`, `f`. -/
def KeepAt (n t : ℕ) (x : DArc) : Prop := ¬ Cont n t x ∧ (IsRad n x → x.a = t)

/-- **A left fan at `t` keeping `g ∈ {e, f}`, reached by a word avoiding `e`, `f`.** -/
theorem exists_left_config (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (ht : t < n)
    {e f g : Fin m} (hge : g = e ∨ g = f) (hg : ¬ IsRad n (T g)) (he : KeepAt n t (T e))
    (hf : KeepAt n t (T f)) (hgood : ∀ i, (i = e ∨ i = f) → (T i).a = t ∨ i = g ∨ IsRad n (T i)) :
    ∃ ks : List (Fin m), e ∉ ks ∧ f ∉ ks ∧ IsDTri n (dflipSeq n T ks) ∧
      Folded n (dflipSeq n T ks) t ∧ dflipSeq n T ks e = T e ∧ dflipSeq n T ks f = T f ∧
      ∀ i, GoodL n t (dflipSeq n T ks) g i := by
  obtain ⟨ks1, hk1, hF1⟩ := exists_fold_at hn ht hT (fun i => i = e ∨ i = f) (fun i hi => by
    rcases hi with rfl | rfl; exacts [he, hf])
  set T1 := dflipSeq n T ks1
  have hT1 := isDTri_dflipSeq hn ks1 T hT
  have he1 : e ∉ ks1 := fun h => hk1 e h (Or.inl rfl)
  have hf1 : f ∉ ks1 := fun h => hk1 f h (Or.inr rfl)
  have ee1 : T1 e = T e := dflipSeq_apply_of_not_mem ks1 T he1
  have ef1 : T1 f = T f := dflipSeq_apply_of_not_mem ks1 T hf1
  have eg1 : T1 g = T g := by rcases hge with rfl | rfl; exacts [ee1, ef1]
  obtain ⟨ks2, hk2, hF2, hg2, hgood2⟩ := left_fan hn g _ T1 hT1 hF1 (by rw [eg1]; exact hg) le_rfl
    (fun i => i = e ∨ i = f) (fun i hi => by
      have := hgood i hi
      unfold GoodL
      rcases hi with rfl | rfl
      · rw [ee1]; rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rw [ef1]; rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
  have he2 : e ∉ ks2 := fun h => hk2 e h (Or.inl rfl)
  have hf2 : f ∉ ks2 := fun h => hk2 f h (Or.inr rfl)
  refine ⟨ks1 ++ ks2, fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.1 h with h | h; exacts [he1 h, he2 h]
  · rcases List.mem_append.1 h with h | h; exacts [hf1 h, hf2 h]
  · exact isDTri_dflipSeq hn _ T hT
  · rw [dflipSeq_append]; exact hF2
  · rw [dflipSeq_append, dflipSeq_apply_of_not_mem ks2 _ he2]; exact ee1
  · rw [dflipSeq_append, dflipSeq_apply_of_not_mem ks2 _ hf2]; exact ef1
  · rw [dflipSeq_append]; exact hgood2

/-- **A right fan at `t` keeping `g ∈ {e, f}`, reached by a word avoiding `e`, `f`.** -/
theorem exists_right_config (hn : 2 ≤ n) {T : Fin m → DArc} (hT : IsDTri n T) {t : ℕ} (ht : t < n)
    {e f g : Fin m} (hge : g = e ∨ g = f) (hg : ¬ IsRad n (T g)) (he : KeepAt n t (T e))
    (hf : KeepAt n t (T f))
    (hgood : ∀ i, (i = e ∨ i = f) → wR n t (T i) = t + 2 * n ∨ i = g ∨ IsRad n (T i)) :
    ∃ ks : List (Fin m), e ∉ ks ∧ f ∉ ks ∧ IsDTri n (dflipSeq n T ks) ∧
      Folded n (dflipSeq n T ks) t ∧ dflipSeq n T ks e = T e ∧ dflipSeq n T ks f = T f ∧
      ∀ i, GoodR n t (dflipSeq n T ks) g i := by
  obtain ⟨ks1, hk1, hF1⟩ := exists_fold_at hn ht hT (fun i => i = e ∨ i = f) (fun i hi => by
    rcases hi with rfl | rfl; exacts [he, hf])
  set T1 := dflipSeq n T ks1
  have hT1 := isDTri_dflipSeq hn ks1 T hT
  have he1 : e ∉ ks1 := fun h => hk1 e h (Or.inl rfl)
  have hf1 : f ∉ ks1 := fun h => hk1 f h (Or.inr rfl)
  have ee1 : T1 e = T e := dflipSeq_apply_of_not_mem ks1 T he1
  have ef1 : T1 f = T f := dflipSeq_apply_of_not_mem ks1 T hf1
  have eg1 : T1 g = T g := by rcases hge with rfl | rfl; exacts [ee1, ef1]
  obtain ⟨ks2, hk2, hF2, hg2, hgood2⟩ := right_fan hn g _ T1 hT1 hF1 (by rw [eg1]; exact hg) le_rfl
    (fun i => i = e ∨ i = f) (fun i hi => by
      have := hgood i hi
      unfold GoodR
      rcases hi with rfl | rfl
      · rw [ee1]; rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rw [ef1]; rcases this with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
  have he2 : e ∉ ks2 := fun h => hk2 e h (Or.inl rfl)
  have hf2 : f ∉ ks2 := fun h => hk2 f h (Or.inr rfl)
  refine ⟨ks1 ++ ks2, fun h => ?_, fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.1 h with h | h; exacts [he1 h, he2 h]
  · rcases List.mem_append.1 h with h | h; exacts [hf1 h, hf2 h]
  · exact isDTri_dflipSeq hn _ T hT
  · rw [dflipSeq_append]; exact hF2
  · rw [dflipSeq_append, dflipSeq_apply_of_not_mem ks2 _ he2]; exact ee1
  · rw [dflipSeq_append, dflipSeq_apply_of_not_mem ks2 _ hf2]; exact ef1
  · rw [dflipSeq_append]; exact hgood2

end QuiverMutation.TLP.Punctured
