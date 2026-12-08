import QuiverMutation.QP.Embed

/-!
# Normal form with respect to a pair of arrows (DWZ I, (4.5))

Fix two distinct arrows `a, b`. Every potential `T` is cyclically equivalent to its push-forward
`T₀ = pushF (rho a b) T` along the rotation choice "rotate the first `a` to the front, otherwise rotate some `b` to
the back", and `T₀ = a · stripA T₀ + stripB T₀ · b + avoidPart T₀` exactly (`decomp_eq`), where `avoidPart T₀`
involves neither `a` nor `b`. This is the normal form used in DWZ's proof of Lemma 4.7/4.8.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace Path

variable {Q : Quiv V}

lemma take_one_eq_ofArr_iff {q : Path Q} {a : Q.Arr} : q.take 1 = ofArr a ↔ ∃ w, q.w = a :: w := by
  constructor
  · intro h
    have hw := congrArg Path.w h
    simp only [take_w, ofArr] at hw
    rcases hq : q.w with _ | ⟨c, w⟩
    · rw [hq] at hw; simp at hw
    · rw [hq] at hw; simp at hw; exact ⟨w, by rw [hw]⟩
  · rintro ⟨w, hw⟩
    have hv := q.valid
    rw [hw] at hv
    refine Path.ext hv.1.symm ?_ (by simp [hw, ofArr])
    simp only [take_tl, mid, ofArr]
    rw [hw]; simp

lemma comp_ofArr_drop {q : Path Q} {a : Q.Arr} (h : q.take 1 = ofArr a) :
    ∃ h' : (ofArr a).tl = (q.drop 1).hd, (ofArr a).comp (q.drop 1) h' = q := by
  have h' : (ofArr a).tl = (q.drop 1).hd := by rw [← h]; rfl
  refine ⟨h', ?_⟩
  obtain ⟨w, hw⟩ := take_one_eq_ofArr_iff.mp h
  have hv := q.valid
  rw [hw] at hv
  exact Path.ext hv.1 rfl (by simp [comp, ofArr, hw])

lemma drop_last_eq_ofArr_iff {q : Path Q} {b : Q.Arr} :
    (1 ≤ q.len ∧ q.drop (q.len - 1) = ofArr b) ↔ ∃ w, q.w = w ++ [b] := by
  constructor
  · rintro ⟨h1, h⟩
    have hw := congrArg Path.w h
    simp only [drop_w, ofArr] at hw
    refine ⟨q.w.take (q.len - 1), ?_⟩
    rw [← hw, List.take_append_drop]
  · rintro ⟨w, hw⟩
    have hlen : q.len = w.length + 1 := by simp [len, hw]
    refine ⟨by omega, ?_⟩
    have hv := (q.drop (q.len - 1)).valid
    have hdw : (q.drop (q.len - 1)).w = [b] := by
      simp only [drop_w, hw, hlen, Nat.add_sub_cancel]; simp
    rw [hdw] at hv
    obtain ⟨h1, h2⟩ := hv
    simp only [isPath_nil] at h2
    exact Path.ext h1.symm h2.symm hdw

lemma comp_take_ofArr {q : Path Q} {b : Q.Arr} (h : 1 ≤ q.len ∧ q.drop (q.len - 1) = ofArr b) :
    ∃ h' : (q.take (q.len - 1)).tl = (ofArr b).hd, (q.take (q.len - 1)).comp (ofArr b) h' = q := by
  have h' : (q.take (q.len - 1)).tl = (ofArr b).hd := by rw [← h.2]; rfl
  refine ⟨h', ?_⟩
  obtain ⟨w, hw⟩ := drop_last_eq_ofArr_iff.mp h
  have htl : Q.tl b = q.tl := by have := congrArg Path.tl h.2; simpa [ofArr] using this.symm
  have hlen : q.len = w.length + 1 := by simp [len, hw]
  refine Path.ext rfl htl ?_
  simp only [comp_w, take_w, ofArr, hw, hlen, Nat.add_sub_cancel]
  simp

end Path

section Rho

variable {Q : Quiv V} (a b : Q.Arr)

/-- The rotation choice: rotate the first occurrence of `a` to the front; otherwise rotate an occurrence of `b`
to the back. -/
noncomputable def rho (p : Path Q) : Path Q :=
  if a ∈ p.w then rot^[p.w.idxOf a] p else if b ∈ p.w then rot^[p.w.idxOf b + 1] p else p

lemma rho_mem_orbit (p : Path Q) : rho a b p ∈ p.orbit := by
  unfold rho
  split_ifs
  · exact mem_orbit.mpr ⟨_, rfl⟩
  · exact mem_orbit.mpr ⟨_, rfl⟩
  · exact self_mem_orbit p

lemma rho_deg {G : Type} [AddCommGroup G] (d : Q.Arr → G) (p : Path Q) : (rho a b p).deg d = p.deg d := by
  have h := rho_mem_orbit a b p
  obtain ⟨n, hn⟩ := mem_orbit.mp h
  rw [← hn]
  clear hn h
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', deg_rot]; exact ih

lemma mem_rho_iff (p : Path Q) (c : Q.Arr) : c ∈ (rho a b p).w ↔ c ∈ p.w := by
  by_cases hp : p.IsCyc
  · obtain ⟨n, hn⟩ := mem_orbit.mp (rho_mem_orbit a b p)
    rw [← hn, iterate_w hp, List.mem_rotate]
  · have : rho a b p = p := by
      unfold rho
      split_ifs
      · exact iterate_of_not hp _
      · exact iterate_of_not hp _
      · rfl
    rw [this]

lemma rho_head {p : Path Q} (hp : p.IsCyc) (ha : a ∈ p.w) : ∃ w, (rho a b p).w = a :: w := by
  simp only [rho, if_pos ha]
  rw [iterate_w hp]
  have hi : p.w.idxOf a < p.w.length := List.idxOf_lt_length_of_mem ha
  rw [List.rotate_eq_drop_append_take hi.le, List.drop_eq_getElem_cons hi, List.getElem_idxOf hi]
  exact ⟨_, rfl⟩

lemma rho_last {p : Path Q} (hp : p.IsCyc) (ha : a ∉ p.w) (hb : b ∈ p.w) : ∃ w, (rho a b p).w = w ++ [b] := by
  simp only [rho, if_neg ha, if_pos hb]
  rw [iterate_w hp]
  have hi : p.w.idxOf b < p.w.length := List.idxOf_lt_length_of_mem hb
  rw [List.rotate_eq_drop_append_take (by omega), List.take_succ_eq_append_getElem hi, List.getElem_idxOf hi]
  exact ⟨_, (List.append_assoc _ _ _).symm⟩

end Rho

namespace CPA

variable {Q : Quiv V} (a b : Q.Arr)

/-- `(stripA T)_q = T_{a q}`. -/
def stripA (T : CPA Q k) : CPA Q k :=
  ⟨fun q => if h : Q.tl a = q.hd then T.coeff ((Path.ofArr a).comp q h) else 0⟩

/-- `(stripB T)_q = T_{q b}` for paths `q` not containing `a`. -/
def stripB (T : CPA Q k) : CPA Q k :=
  ⟨fun q => if h : q.tl = Q.hd b ∧ a ∉ q.w then T.coeff (q.comp (Path.ofArr b) h.1) else 0⟩

/-- The part of `T` involving neither `a` nor `b`. -/
def avoidPart (T : CPA Q k) : CPA Q k := ⟨fun q => if a ∉ q.w ∧ b ∉ q.w then T.coeff q else 0⟩

/-- `T` involves no arrow satisfying `A`. -/
def Avoids (A : Q.Arr → Prop) (T : CPA Q k) : Prop := ∀ p, T.coeff p ≠ 0 → ∀ c ∈ p.w, ¬ A c

lemma avoids_avoidPart (T : CPA Q k) : Avoids (fun c => c = a ∨ c = b) (avoidPart a b T) := by
  intro p hp c hc hcab
  simp only [avoidPart] at hp
  split_ifs at hp with h
  · rcases hcab with rfl | rfl
    · exact h.1 hc
    · exact h.2 hc
  · exact hp rfl

/-- Support of the push-forward along `rho`: paths containing `a` start with `a`, paths containing `b` but not
`a` end with `b`. -/
lemma pushF_rho_support {T : CPA Q k} (hT : T.IsPot) {q : Path Q} (hq : (pushF (rho a b) T).coeff q ≠ 0) :
    (a ∈ q.w → ∃ w, q.w = a :: w) ∧ (a ∉ q.w → b ∈ q.w → ∃ w, q.w = w ++ [b]) := by
  obtain ⟨p, hp, hpT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  simp only [mem_filter] at hp
  have hpc := hT p hpT
  rw [← hp.2]
  refine ⟨fun ha => rho_head a b hpc ((mem_rho_iff a b p a).mp ha), fun ha hb => ?_⟩
  exact rho_last a b hpc (fun h => ha ((mem_rho_iff a b p a).mpr h)) ((mem_rho_iff a b p b).mp hb)

/-- **Normal form (DWZ (4.5))**: `T₀ = a · stripA T₀ + stripB T₀ · b + avoidPart T₀` for `T₀ = pushF (rho a b) T`. -/
theorem decomp_eq (hab : a ≠ b) {T : CPA Q k} (hT : T.IsPot) :
    pushF (rho a b) T = arr a * stripA a (pushF (rho a b) T) + stripB a b (pushF (rho a b) T) * arr b +
      avoidPart a b (pushF (rho a b) T) := by
  set T₀ := pushF (rho a b) T
  ext q
  rw [coeff_add, coeff_add, arr, coeff_single_mul, arr, coeff_mul_single]
  simp only [Path.len_ofArr, avoidPart, stripA, stripB]
  have hsupp := fun hq => pushF_rho_support a b hT (q := q) hq
  by_cases ha : a ∈ q.w
  · have t3 : (if a ∉ q.w ∧ b ∉ q.w then T₀.coeff q else 0) = 0 := if_neg (fun h => h.1 ha)
    rw [t3, add_zero]
    have t2 : (if 1 ≤ q.len ∧ q.drop (q.len - 1) = Path.ofArr b then
        (if h : (q.take (q.len - 1)).tl = Q.hd b ∧ a ∉ (q.take (q.len - 1)).w then
          T₀.coeff ((q.take (q.len - 1)).comp (Path.ofArr b) h.1) else 0) else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso
        obtain ⟨w, hw⟩ := Path.drop_last_eq_ofArr_iff.mp h1
        have hlen : q.len = w.length + 1 := by simp [Path.len, hw]
        apply h2.2
        simp only [Path.take_w, hw, hlen, Nat.add_sub_cancel, List.take_left']
        rw [hw] at ha
        simp only [List.mem_append, List.mem_singleton] at ha
        rcases ha with ha | ha
        · simpa using ha
        · exact absurd ha hab
      · rfl
      · rfl
    rw [t2, add_zero]
    by_cases hst : q.take 1 = Path.ofArr a
    · obtain ⟨h', hc⟩ := Path.comp_ofArr_drop hst
      rw [if_pos hst, dif_pos (show Q.tl a = (q.drop 1).hd from h'), hc]
    · rw [if_neg hst]
      by_contra hne
      obtain ⟨w, hw⟩ := (hsupp hne).1 ha
      exact hst (Path.take_one_eq_ofArr_iff.mpr ⟨w, hw⟩)
  · have t1 : (if q.take 1 = Path.ofArr a then
        (if h : Q.tl a = (q.drop 1).hd then T₀.coeff ((Path.ofArr a).comp (q.drop 1) h) else 0) else 0) = 0 := by
      rw [if_neg]
      intro hst
      obtain ⟨w, hw⟩ := Path.take_one_eq_ofArr_iff.mp hst
      exact ha (by rw [hw]; simp)
    rw [t1, zero_add]
    by_cases hb : b ∈ q.w
    · have t3 : (if a ∉ q.w ∧ b ∉ q.w then T₀.coeff q else 0) = 0 := if_neg (fun h => h.2 hb)
      rw [t3, add_zero]
      by_cases hend : 1 ≤ q.len ∧ q.drop (q.len - 1) = Path.ofArr b
      · obtain ⟨h', hc⟩ := Path.comp_take_ofArr hend
        have hna : a ∉ (q.take (q.len - 1)).w := fun h => ha (List.mem_of_mem_take h)
        rw [if_pos hend, dif_pos ⟨h', hna⟩, hc]
      · rw [if_neg hend]
        by_contra hne
        obtain ⟨w, hw⟩ := (hsupp hne).2 ha hb
        exact hend (Path.drop_last_eq_ofArr_iff.mpr ⟨w, hw⟩)
    · have t3 : (if a ∉ q.w ∧ b ∉ q.w then T₀.coeff q else 0) = T₀.coeff q := if_pos ⟨ha, hb⟩
      have t2 : (if 1 ≤ q.len ∧ q.drop (q.len - 1) = Path.ofArr b then
          (if h : (q.take (q.len - 1)).tl = Q.hd b ∧ a ∉ (q.take (q.len - 1)).w then
            T₀.coeff ((q.take (q.len - 1)).comp (Path.ofArr b) h.1) else 0) else 0) = 0 := by
        rw [if_neg]
        intro hend
        obtain ⟨w, hw⟩ := Path.drop_last_eq_ofArr_iff.mp hend
        exact hb (by rw [hw]; simp)
      rw [t3, t2, zero_add]

/-! ### Properties of the parts -/

lemma pushF_mem {ρ : Path Q → Path Q} (hρ : ∀ p, ρ p ∈ p.orbit) {n : ℕ} {T : CPA Q k}
    (hT : T ∈ (M n : Submodule k (CPA Q k))) : pushF ρ T ∈ (M n : Submodule k (CPA Q k)) := by
  intro q hq
  refine Finset.sum_eq_zero fun p hp => hT p ?_
  simp only [mem_filter] at hp
  rw [← len_of_mem_orbit (hρ p), hp.2]; exact hq

lemma stripA_mem {n : ℕ} {T : CPA Q k} (hT : T ∈ (M (n + 1) : Submodule k (CPA Q k))) :
    stripA a T ∈ (M n : Submodule k (CPA Q k)) := by
  intro q hq
  simp only [stripA]
  split_ifs with h
  · exact hT _ (by simp [Path.len_comp]; omega)
  · rfl

lemma stripB_mem {n : ℕ} {T : CPA Q k} (hT : T ∈ (M (n + 1) : Submodule k (CPA Q k))) :
    stripB a b T ∈ (M n : Submodule k (CPA Q k)) := by
  intro q hq
  simp only [stripB]
  split_ifs with h
  · exact hT _ (by simp [Path.len_comp]; omega)
  · rfl

lemma avoidPart_mem {n : ℕ} {T : CPA Q k} (hT : T ∈ (M n : Submodule k (CPA Q k))) :
    avoidPart a b T ∈ (M n : Submodule k (CPA Q k)) := by
  intro q hq
  simp only [avoidPart]
  split_ifs
  · exact hT q hq
  · rfl

lemma avoidPart_isPot {T : CPA Q k} (hT : T.IsPot) : (avoidPart a b T).IsPot := by
  intro q hq
  simp only [avoidPart] at hq
  split_ifs at hq
  · exact hT q hq
  · exact absurd rfl hq

lemma stripA_corner {T : CPA Q k} (hT : T.IsPot) : IsCorner (Q.tl a) (Q.hd a) (stripA a T) := by
  intro q hq
  simp only [stripA] at hq
  split_ifs at hq with h
  · have := (hT _ hq).1
    simp only [Path.comp_hd, Path.comp_tl, Path.ofArr] at this
    exact ⟨h.symm, this.symm⟩
  · exact absurd rfl hq

lemma stripB_corner {T : CPA Q k} (hT : T.IsPot) : IsCorner (Q.tl b) (Q.hd b) (stripB a b T) := by
  intro q hq
  simp only [stripB] at hq
  split_ifs at hq with h
  · have := (hT _ hq).1
    simp only [Path.comp_hd, Path.comp_tl, Path.ofArr] at this
    exact ⟨this, h.1⟩
  · exact absurd rfl hq

variable {G : Type} [AddCommGroup G]

lemma stripA_homog {d : Q.Arr → G} {g : G} {T : CPA Q k} (hT : IsHomog d g T) :
    IsHomog d (g - d a) (stripA a T) := by
  intro q hq
  simp only [stripA] at hq
  split_ifs at hq with h
  · have := hT _ hq
    rw [Path.deg_comp, Path.deg_ofArr] at this
    rw [← this]; abel
  · exact absurd rfl hq

lemma stripB_homog {d : Q.Arr → G} {g : G} {T : CPA Q k} (hT : IsHomog d g T) :
    IsHomog d (g - d b) (stripB a b T) := by
  intro q hq
  simp only [stripB] at hq
  split_ifs at hq with h
  · have := hT _ hq
    rw [Path.deg_comp, Path.deg_ofArr] at this
    rw [← this]; abel
  · exact absurd rfl hq

lemma avoidPart_homog {d : Q.Arr → G} {g : G} {T : CPA Q k} (hT : IsHomog d g T) :
    IsHomog d g (avoidPart a b T) := by
  intro q hq
  simp only [avoidPart] at hq
  split_ifs at hq
  · exact hT q hq
  · exact absurd rfl hq

lemma stripB_not_mem {T : CPA Q k} {q : Path Q} (hq : (stripB a b T).coeff q ≠ 0) : a ∉ q.w := by
  simp only [stripB] at hq
  split_ifs at hq with h
  · exact h.2
  · exact absurd rfl hq

/-- The push-forward vanishes at `q` if `T` vanishes on the orbit of `q`. -/
lemma pushF_coeff_eq_zero {ρ : Path Q → Path Q} (hρ : ∀ p, ρ p ∈ p.orbit) {T : CPA Q k} {q : Path Q}
    (h : ∀ p ∈ q.orbit, T.coeff p = 0) : (pushF ρ T).coeff q = 0 := by
  refine Finset.sum_eq_zero fun p hp => h p ?_
  simp only [mem_filter] at hp
  rw [← hp.2, orbit_eq_of_mem (hρ p)]; exact self_mem_orbit p

lemma mem_orbit_w {q p : Path Q} (hq : q.IsCyc) (hp : p ∈ q.orbit) : ∃ n, p.w = q.w.rotate n := by
  obtain ⟨n, rfl⟩ := mem_orbit.mp hp
  exact ⟨n, iterate_w hq n⟩

end CPA

/-- Potentials on a quiver without loops lie in `𝔪²`. -/
lemma CPA.IsPot.mem_M_two {Q : Quiv V} (hQ : Q.NoLoops) {S : CPA Q k} (hS : S.IsPot) :
    S ∈ (M 2 : Submodule k (CPA Q k)) := by
  intro p hp
  by_contra hne
  have hc := hS p hne
  have h1 : p.len = 1 := by have := hc.2; omega
  obtain ⟨a, rfl⟩ := Path.eq_ofArr_of_len_one h1
  exact hQ a hc.1

end QuiverMutation.QP
