import QuiverMutation.QP.Brk

/-!
# First- and last-letter decompositions

Every `f ∈ 𝔪` decomposes uniquely as `f = Σ_a a · stripL a f = Σ_a stripR a f · a`. For mutually inverse
substitutions `x, y` this gives the matrix identities `C N = 1` (`stripL_identity`) and `M D = 1`
(`stripR_identity`) used in the proof of DWZ Lemma 5.3 (here without Neumann series).
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace CPA

variable {Q : Quiv V}

lemma cons_take_one (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : (q.cons a h).take 1 = Path.ofArr a :=
  Path.ext rfl (by simp [Path.take, Path.mid, Path.cons, Path.ofArr]) (by simp [Path.cons, Path.ofArr])

lemma cons_drop_one (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : (q.cons a h).drop 1 = q :=
  Path.ext (by simp [Path.drop, Path.mid, Path.cons, h]) rfl (by simp [Path.cons])

lemma ofArr_comp (a : Q.Arr) (q : Path Q) (h : Q.tl a = q.hd) : (Path.ofArr a).comp q h = q.cons a h :=
  Path.ext rfl rfl rfl

/-- `stripL` as a linear map. -/
noncomputable def stripLLin (p : Path Q) : CPA Q k →ₗ[k] CPA Q k where
  toFun := stripL p
  map_add' f g := by ext q; simp only [stripL, coeff_add]; split_ifs <;> simp
  map_smul' c f := by ext q; simp only [stripL, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

lemma coeff_stripL_ofArr (a : Q.Arr) (f : CPA Q k) (q : Path Q) :
    (stripL (Path.ofArr a) f).coeff q = if h : Q.tl a = q.hd then f.coeff (q.cons a h) else 0 := by
  show (if h : Q.tl a = q.hd then f.coeff ((Path.ofArr a).comp q h) else 0) = _
  split_ifs with h
  · rw [ofArr_comp]
  · rfl

/-- First-letter decomposition. -/
lemma eq_sum_arr_mul_stripL {f : CPA Q k} (hf : f ∈ (M 1 : Submodule k (CPA Q k))) :
    f = ∑ a, arr a * stripL (Path.ofArr a) f := by
  have hP : (pathsEq 1 : Finset (Path Q)) = univ.image Path.ofArr := by
    ext p
    simp only [mem_pathsEq, mem_image, mem_univ, true_and]
    constructor
    · intro h; obtain ⟨a, rfl⟩ := Path.eq_ofArr_of_len_one h; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; rfl
  conv_lhs => rw [eq_sum_single_mul_stripL hf, hP, Finset.sum_image (fun a _ b _ h => Path.ofArr_injective h)]
  rfl

lemma stripL_arr_mul (a b : Q.Arr) {g : CPA Q k} (hg : ev (Q.tl b) * g = g) :
    stripL (Path.ofArr a) (arr b * g) = if b = a then g else 0 := by
  ext q
  rw [coeff_stripL_ofArr]
  split_ifs with h1 h2 h2
  · subst h2
    rw [arr, coeff_single_mul, Path.len_ofArr, cons_take_one, if_pos rfl, cons_drop_one]
  · rw [arr, coeff_single_mul, Path.len_ofArr, cons_take_one, if_neg (fun h => h2 (Path.ofArr_injective h).symm),
      coeff_zero]
  · subst h2
    rw [← hg, coeff_ev_mul, if_neg (fun h => h1 h.symm)]
  · rfl

lemma ev_mul_stripL (a : Q.Arr) (f : CPA Q k) : ev (Q.tl a) * stripL (Path.ofArr a) f = stripL (Path.ofArr a) f := by
  ext q; rw [coeff_ev_mul]; split_ifs with h1
  · rfl
  · rw [coeff_stripL_ofArr, dif_neg (fun h => h1 h.symm)]

lemma stripL_mul_ev {j : V} (a : Q.Arr) {f : CPA Q k} (hf : f * ev j = f) :
    stripL (Path.ofArr a) f * ev j = stripL (Path.ofArr a) f := by
  ext q; rw [coeff_mul_ev]; split_ifs with h1
  · rfl
  · rw [coeff_stripL_ofArr]; split_ifs with h2
    · rw [← hf, coeff_mul_ev, if_neg (by simpa [Path.cons] using h1)]
    · rfl

lemma stripL_eq_zero_of_hd {i : V} (a : Q.Arr) {f : CPA Q k} (hf : ev i * f = f) (ha : Q.hd a ≠ i) :
    stripL (Path.ofArr a) f = 0 := by
  ext q; rw [coeff_stripL_ofArr, coeff_zero]; split_ifs with h
  · rw [← hf, coeff_ev_mul, if_neg (by simpa [Path.cons] using ha)]
  · rfl

/-- The right strip: `stripR p f` at `q` is the coefficient of `q p` in `f`. -/
def stripR (p : Path Q) (f : CPA Q k) : CPA Q k :=
  ⟨fun q => if h : q.tl = p.hd then f.coeff (q.comp p h) else 0⟩

/-- `stripR` as a linear map. -/
noncomputable def stripRLin (p : Path Q) : CPA Q k →ₗ[k] CPA Q k where
  toFun := stripR p
  map_add' f g := by ext q; simp only [stripR, coeff_add]; split_ifs <;> simp
  map_smul' c f := by ext q; simp only [stripR, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

lemma coeff_stripR (p : Path Q) (f : CPA Q k) (q : Path Q) :
    (stripR p f).coeff q = if h : q.tl = p.hd then f.coeff (q.comp p h) else 0 := rfl

/-- Last-letter decomposition. -/
lemma eq_sum_stripR_mul_arr {f : CPA Q k} (hf : f ∈ (M 1 : Submodule k (CPA Q k))) :
    f = ∑ a, stripR (Path.ofArr a) f * arr a := by
  ext r
  rw [coeff_sum]
  simp only [arr, coeff_mul_single, Path.len_ofArr]
  rcases Nat.eq_zero_or_pos r.len with h0 | hpos
  · rw [hf r (by omega)]
    exact (Finset.sum_eq_zero fun a _ => by rw [if_neg (by omega)]).symm
  · have hl : (r.drop (r.len - 1)).len = 1 := by rw [Path.len_drop]; omega
    obtain ⟨a0, ha0⟩ := Path.eq_ofArr_of_len_one hl
    rw [Finset.sum_eq_single a0]
    · rw [if_pos ⟨hpos, ha0⟩, coeff_stripR, dif_pos (by rw [← ha0]; rfl)]
      congr 1
      symm
      refine Path.ext rfl ?_ ?_
      · show Q.tl a0 = r.tl
        exact (congrArg Path.tl ha0).symm
      · show r.w.take (r.len - 1) ++ [a0] = r.w
        have := congrArg Path.w ha0
        simp only [Path.drop_w, Path.ofArr] at this
        rw [← this, List.take_append_drop]
    · intro b _ hb; rw [if_neg]; rintro ⟨_, h⟩; exact hb (Path.ofArr_injective (h.symm.trans ha0))
    · simp

lemma stripR_mul_arr (a b : Q.Arr) {g : CPA Q k} (hg : g * ev (Q.hd b) = g) :
    stripR (Path.ofArr a) (g * arr b) = if b = a then g else 0 := by
  ext q
  rw [coeff_stripR]
  split_ifs with h1 h2 h2
  · subst h2
    have hd : (q.comp (Path.ofArr b) h1).drop q.len = Path.ofArr b := Path.drop_comp q _ h1
    have ht : (q.comp (Path.ofArr b) h1).take q.len = q := Path.take_comp q _ h1
    rw [arr, coeff_mul_single, Path.len_ofArr, Path.len_comp, Path.len_ofArr, Nat.add_sub_cancel,
      if_pos ⟨by omega, hd⟩, ht]
  · rw [arr, coeff_mul_single, Path.len_ofArr, Path.len_comp, Path.len_ofArr, if_neg, coeff_zero]
    rintro ⟨_, h⟩
    rw [Nat.add_sub_cancel, Path.drop_comp] at h
    exact h2 (Path.ofArr_injective h).symm
  · subst h2
    rw [← hg, coeff_mul_ev, if_neg (show ¬ q.tl = Q.hd b from h1)]
  · rfl

lemma stripR_mul_ev (a : Q.Arr) (f : CPA Q k) : stripR (Path.ofArr a) f * ev (Q.hd a) = stripR (Path.ofArr a) f := by
  ext q; rw [coeff_mul_ev]; split_ifs with h1
  · rfl
  · rw [coeff_stripR, dif_neg (show ¬ q.tl = (Path.ofArr a).hd from h1)]

lemma ev_mul_stripR {i : V} (a : Q.Arr) {f : CPA Q k} (hf : ev i * f = f) :
    ev i * stripR (Path.ofArr a) f = stripR (Path.ofArr a) f := by
  ext q; rw [coeff_ev_mul]; split_ifs with h1
  · rfl
  · rw [coeff_stripR]; split_ifs with h2
    · rw [← hf, coeff_ev_mul, if_neg (by simpa using h1)]
    · rfl

lemma stripR_eq_zero_of_tl {j : V} (a : Q.Arr) {f : CPA Q k} (hf : f * ev j = f) (ha : Q.tl a ≠ j) :
    stripR (Path.ofArr a) f = 0 := by
  ext q; rw [coeff_stripR, coeff_zero]; split_ifs with h
  · rw [← hf, coeff_mul_ev, if_neg (by simpa using ha)]
  · rfl

end CPA

namespace SubstData

variable {Q Q' : Quiv V}

/-- The matrix identity `C N = 1` for mutually inverse substitutions (first letters). -/
theorem stripL_identity (x : SubstData Q Q' k) (y : SubstData Q' Q k) (hxy : SubstData.comp x y = SubstData.id Q' k)
    (a'' a' : Q'.Arr) :
    ∑ a, stripL (Path.ofArr a'') (x.x a) * x.hom (stripL (Path.ofArr a) (y.x a')) =
      if a'' = a' then ev (Q'.tl a') else 0 := by
  have h1 : (arr a' : CPA Q' k) = x.hom (y.x a') := (congrArg (fun z => SubstData.x z a') hxy).symm
  rw [eq_sum_arr_mul_stripL (y.mem a'), map_sum] at h1
  simp only [map_mul, hom_arr] at h1
  conv_rhs at h1 => arg 2; ext a; rw [eq_sum_arr_mul_stripL (x.mem a), Finset.sum_mul]
  rw [Finset.sum_comm] at h1
  simp only [mul_assoc, ← Finset.mul_sum] at h1
  have h2 := congrArg (stripLLin (k := k) (Path.ofArr a'')) h1
  simp only [stripLLin, LinearMap.coe_mk, AddHom.coe_mk] at h2
  rw [← arr_mul_ev a', stripL_arr_mul _ _ (by rw [ev_mul_ev, if_pos rfl])] at h2
  have h3 : stripL (Path.ofArr a'') (∑ b, arr b * ∑ a, stripL (Path.ofArr b) (x.x a) *
      x.hom (stripL (Path.ofArr a) (y.x a'))) = ∑ a, stripL (Path.ofArr a'') (x.x a) *
      x.hom (stripL (Path.ofArr a) (y.x a')) := by
    have hlin : ∀ (F : Q'.Arr → CPA Q' k), stripL (Path.ofArr a'') (∑ b, F b) =
        ∑ b, stripL (Path.ofArr a'') (F b) := fun F => map_sum (stripLLin (k := k) (Path.ofArr a'')) F _
    rw [hlin, Finset.sum_eq_single a'']
    · show stripL _ _ = _
      rw [stripL_arr_mul _ _ ?_, if_pos rfl]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, ev_mul_stripL]
    · intro b _ hb
      show stripL _ _ = _
      rw [stripL_arr_mul _ _ ?_, if_neg hb]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [← mul_assoc, ev_mul_stripL]
    · simp
  rw [h3] at h2
  rw [← h2]
  exact if_congr eq_comm rfl rfl

/-- The matrix identity `M D = 1` for mutually inverse substitutions (last letters). -/
theorem stripR_identity (x : SubstData Q Q' k) (y : SubstData Q' Q k) (hxy : SubstData.comp x y = SubstData.id Q' k)
    (b' b'' : Q'.Arr) :
    ∑ b, x.hom (stripR (Path.ofArr b) (y.x b')) * stripR (Path.ofArr b'') (x.x b) =
      if b' = b'' then ev (Q'.hd b') else 0 := by
  have h1 : (arr b' : CPA Q' k) = x.hom (y.x b') := (congrArg (fun z => SubstData.x z b') hxy).symm
  rw [eq_sum_stripR_mul_arr (y.mem b'), map_sum] at h1
  simp only [map_mul, hom_arr] at h1
  conv_rhs at h1 => arg 2; ext b; rw [eq_sum_stripR_mul_arr (x.mem b), Finset.mul_sum]
  rw [Finset.sum_comm] at h1
  simp only [← mul_assoc, ← Finset.sum_mul] at h1
  have h2 := congrArg (stripRLin (k := k) (Path.ofArr b'')) h1
  simp only [stripRLin, LinearMap.coe_mk, AddHom.coe_mk] at h2
  rw [← ev_mul_arr b', stripR_mul_arr _ _ (by rw [ev_mul_ev, if_pos rfl])] at h2
  have h3 : stripR (Path.ofArr b'') (∑ c, (∑ b, x.hom (stripR (Path.ofArr b) (y.x b')) *
      stripR (Path.ofArr c) (x.x b)) * arr c) = ∑ b, x.hom (stripR (Path.ofArr b) (y.x b')) *
      stripR (Path.ofArr b'') (x.x b) := by
    have hlin : ∀ (F : Q'.Arr → CPA Q' k), stripR (Path.ofArr b'') (∑ c, F c) =
        ∑ c, stripR (Path.ofArr b'') (F c) := fun F => map_sum (stripRLin (k := k) (Path.ofArr b'')) F _
    rw [hlin, Finset.sum_eq_single b'']
    · show stripR _ _ = _
      rw [stripR_mul_arr _ _ ?_, if_pos rfl]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, stripR_mul_ev]
    · intro c _ hc
      show stripR _ _ = _
      rw [stripR_mul_arr _ _ ?_, if_neg hc]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ => by rw [mul_assoc, stripR_mul_ev]
    · simp
  rw [h3] at h2
  exact h2.symm

end SubstData

end QuiverMutation.QP
