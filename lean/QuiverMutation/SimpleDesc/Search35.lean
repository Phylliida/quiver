import QuiverMutation.SimpleDesc.Aff
import QuiverMutation.SimpleDesc.Step
import QuiverMutation.SimpleDesc.SData

/-!
# SDESC: the partner search on an affine component (Lemma 3.5)

`SDESC-PROOF.md` Lemma 3.5. If the component `C` of the pivot `x` in the eligible labels is an affine block with
primitive null vector `d` and `‖d‖₁ ≤ CAP + 1`, the search returns `z = d − e_x` (`search_affine`). Ingredients:

* `stepZ_spec`, `stepZ_of`: one addition of the search (which label is added);
* `affine_step`: the invariant `0 ≤ z ≤ d − e_x`, `supp z ⊆ C`, `(z, z) = 2` is preserved, and the search stops
  exactly at `z = d − e_x`.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite Matrix

variable {n : ℕ}

/-! ### One addition, precisely -/

lemma stepZ_spec {A : Mat n} {V : Fin n → Bool} {i : Fin n} {z z' : Vec n} (hs : stepZ A V i z = some z') :
    ∃ j, V j = true ∧ (z ᵥ* A) j = -1 ∧ z' = z + ev j ∧
      (j = i → ∀ j', V j' = true → j' ≠ i → (z ᵥ* A) j' ≠ -1) := by
  unfold stepZ at hs
  simp only at hs
  split_ifs at hs with hc
  simp only [Option.some.injEq] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, forall_const, List.any_eq_true, true_and] at hc
  obtain ⟨-, j₁, hj₁V, hj₁⟩ := hc
  rcases hf : (List.finRange n).find? (fun j => V j && decide (j ≠ i) && decide ((z ᵥ* A) j = -1)) with
    _ | j
  · rw [hf] at hs
    simp only [Option.getD_none] at hs
    have hnone := List.find?_eq_none.1 hf
    have hj₁i : j₁ = i := by
      by_contra hne
      have := hnone j₁ (List.mem_finRange _)
      simp [hj₁V, hne, hj₁] at this
    subst hj₁i
    refine ⟨j₁, hj₁V, hj₁, hs.symm, fun _ j' hj' hne he => ?_⟩
    have := hnone j' (List.mem_finRange _)
    simp [hj', hne, he] at this
  · rw [hf] at hs
    simp only [Option.getD_some] at hs
    have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨j, this.1.1, this.2, hs.symm, fun h => absurd h this.1.2⟩

lemma stepZ_of {A : Mat n} {V : Fin n → Bool} {i : Fin n} {z : Vec n}
    (hall : ∀ j, V j = true → -1 ≤ (z ᵥ* A) j) (hex : ∃ j, V j = true ∧ (z ᵥ* A) j = -1) :
    ∃ z', stepZ A V i z = some z' := by
  unfold stepZ
  simp only
  rw [if_pos]
  · exact ⟨_, rfl⟩
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, forall_const, List.any_eq_true, true_and]
  refine ⟨fun j => ?_, hex⟩
  by_cases h : V j = true
  · exact Or.inr (hall j h)
  · exact Or.inl (by simpa using h)

lemma stepZ_none {A : Mat n} {V : Fin n → Bool} {i : Fin n} {z : Vec n} {j : Fin n} (hj : V j = true)
    (hlt : (z ᵥ* A) j < -1) : stepZ A V i z = none := by
  unfold stepZ
  simp only
  rw [if_neg]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, forall_const, not_and, not_forall]
  intro h
  rcases h j with h1 | h1
  · rw [hj] at h1; exact absurd h1 (by simp)
  · omega

/-! ### The invariant on an affine component -/

section Affine

variable {G : Mat n} (hG : GCM G) {C : Finset (Fin n)} {d : Vec n} (hA : AffB G C d) {x : Fin n}
  (hx : x ∈ C)
include hG hA hx

/-- The search invariant. -/
def SInv (G : Mat n) (C : Finset (Fin n)) (d : Vec n) (x : Fin n) (z : Vec n) : Prop :=
  (∀ c, 0 ≤ z c) ∧ (∀ c, z c ≤ d c - ev x c) ∧ (∀ c, c ∉ C → z c = 0) ∧ Q G z z = 2

omit hG hA hx in
lemma gv_single' (j c : Fin n) : gv G (ev j) c = G c j := gv_single j c

omit hA hx in
lemma Q_add_ev {z : Vec n} (j : Fin n) : Q G (z + ev j) (z + ev j) = Q G z z + 2 * gv G z j + 2 := by
  unfold ev
  rw [Q_add_self hG, Q_symm hG z (Pi.single j 1), Q_ev_left hG, Q_ev_left hG, gv_single, hG.diag]

omit hA hx in
/-- Pairings with labels outside `C` vanish (no edges leave a component). -/
lemma gv_out {X : Finset (Fin n)} (hC : C = comp G X x) {z : Vec n} (hz : ∀ c, c ∉ C → z c = 0) {j : Fin n}
    (hjX : j ∈ X) (hjC : j ∉ C) : gv G z j = 0 := by
  unfold gv
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ C
  · have : G c j = 0 := by
      by_contra h
      exact hjC (hC ▸ comp_closed (hC ▸ hc) hjX h)
    rw [hG.symm, this, zero_mul]
  · rw [hz c hc, mul_zero]

omit hx in
lemma gv_d_out {X : Finset (Fin n)} (hC : C = comp G X x) {j : Fin n} (hjX : j ∈ X) (hjC : j ∉ C) :
    gv G d j = 0 := by
  unfold gv
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ C
  · have : G c j = 0 := by
      by_contra h
      exact hjC (hC ▸ comp_closed (hC ▸ hc) hjX h)
    rw [hG.symm, this, zero_mul]
  · rw [hA.supp c hc, mul_zero]

/-- On `C`, all pairings are `≥ −2`, and `−2` occurs only at `z = d − e_x`. -/
lemma ge_neg_two {z : Vec n} (hz : SInv G C d x z) {j : Fin n} (hj : j ∈ C) :
    -2 ≤ gv G z j ∧ (gv G z j = -2 → z = d - ev x) := by
  obtain ⟨h0, hle, hs, hn⟩ := hz
  have hsj : ∀ c, c ∉ C → (z + ev j) c = 0 := fun c hc => by
    have : c ≠ j := fun e => hc (e ▸ hj)
    simp [hs c hc, ev, Pi.single_apply, this]
  have hpsd := hA.psd _ hsj
  rw [Q_add_ev hG j, hn] at hpsd
  refine ⟨by omega, fun h2 => ?_⟩
  have hQ0 : Q G (z + ev j) (z + ev j) = 0 := by rw [Q_add_ev hG j, hn, h2]; norm_num
  obtain ⟨m, hm⟩ := hA.gen _ hsj (rowsum_zero_of_psd hG hA.psd hsj hQ0)
  have hxm := congrFun hm x
  have hjm := congrFun hm j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hxm hjm
  have ejj : ev j j = 1 := by simp [ev]
  rw [ejj] at hjm
  have hdx := hA.pos x hx
  have hdj := hA.pos j hj
  have exx : ev x x = 1 := by simp [ev]
  have hzx : z x ≤ d x - 1 := by have := hle x; rw [exx] at this; exact this
  have hzj := h0 j
  have hm1 : 1 ≤ m := by
    by_contra hm1; push_neg at hm1
    have : m * d j ≤ 0 := by nlinarith
    omega
  by_cases hjx : j = x
  · subst hjx
    rw [ejj] at hxm
    have hm2 : m ≤ 1 := by
      by_contra h; push_neg at h
      have : 2 * d j ≤ m * d j := by nlinarith
      omega
    have hm1' : m = 1 := by omega
    subst hm1'
    funext c
    have := congrFun hm c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] at this
    simp only [Pi.sub_apply]; linarith
  · have e : ev j x = 0 := by simp [ev, Pi.single_apply, Ne.symm hjx]
    rw [e, add_zero] at hxm
    have : d x ≤ m * d x := by nlinarith
    omega

/-- **The search step on an affine component.** -/
lemma affine_step {X : Finset (Fin n)} (hC : C = comp G X x) {z : Vec n} (hz : SInv G C d x z)
    (hne : z ≠ d - ev x) :
    (∀ j ∈ X, -1 ≤ gv G z j) ∧ (∃ j ∈ C, gv G z j = -1) ∧
      (∀ j ∈ X, gv G z j = -1 → j ≠ x → SInv G C d x (z + ev j)) ∧
      (gv G z x = -1 → (∀ j ∈ X, j ≠ x → gv G z j ≠ -1) → SInv G C d x (z + ev x)) := by
  obtain ⟨h0, hle, hs, hn⟩ := hz
  have hz' : SInv G C d x z := ⟨h0, hle, hs, hn⟩
  have hge : ∀ j ∈ C, -1 ≤ gv G z j := fun j hj => by
    obtain ⟨a, b⟩ := ge_neg_two hG hA hx hz' hj
    by_contra h; push_neg at h
    exact hne (b (by omega))
  have hall : ∀ j ∈ X, -1 ≤ gv G z j := fun j hjX => by
    by_cases hj : j ∈ C
    · exact hge j hj
    · rw [gv_out hG hC hs hjX hj]; norm_num
  -- `w = d − z`, `Σ_C w_j (z, e_j) = (w, z) = −2`
  set w : Vec n := d - z
  have hw0 : ∀ c, 0 ≤ w c := fun c => by
    have := hle c; have : (0 : ℤ) ≤ ev x c := by unfold ev; by_cases h : c = x <;> simp [Pi.single_apply, h]
    simp only [w, Pi.sub_apply]; linarith
  have hws : ∀ c, c ∉ C → w c = 0 := fun c hc => by simp [w, hA.supp c hc, hs c hc]
  have hdz : Q G z d = 0 := by
    rw [Q_eq_sum_gv hG]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c ∈ C
    · rw [hA.null c hc, mul_zero]
    · rw [hs c hc, zero_mul]
  have hwz : Q G w z = -2 := by
    simp only [w]; rw [Affine.Q_sub_left, Q_symm hG d z, hdz, hn]; norm_num
  have hsum : ∑ j ∈ C, w j * gv G z j = -2 := by
    rw [← hwz, Q_eq_sum_gv hG]
    exact (Finset.sum_subset (subset_univ C) (f := fun j => w j * gv G z j)
      (fun c _ hc => by simp only; rw [hws c hc, zero_mul]))
  have hCX : C ⊆ X := hC ▸ comp_subset G X x
  have hgw_le : ∀ j ∈ C, gv G w j ≤ 2 * w j := fun j hj => by
    unfold gv
    rw [← Finset.sum_erase_add _ _ (mem_univ j), hG.diag]
    have : ∑ c ∈ univ.erase j, G j c * w c ≤ 0 := Finset.sum_nonpos fun c hc =>
      mul_nonpos_of_nonpos_of_nonneg (hG.off j c (Ne.symm (mem_erase.1 hc).1)) (hw0 c)
    linarith
  have hgw : ∀ j ∈ C, gv G w j = -gv G z j := fun j hj => by
    have := hA.null j hj
    unfold gv at this ⊢
    simp only [w, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, this]; ring
  have hstep : ∀ j ∈ C, gv G z j = -1 → z j + 1 ≤ d j - ev x j →
      SInv G C d x (z + ev j) := fun j hj h1 h2 => by
    refine ⟨fun c => ?_, fun c => ?_, fun c hc => ?_, ?_⟩
    · have := h0 c; have : (0 : ℤ) ≤ ev j c := by unfold ev; by_cases h : c = j <;> simp [Pi.single_apply, h]
      simp only [Pi.add_apply]; linarith
    · by_cases hcj : c = j
      · subst hcj
        have e : ev c c = 1 := by simp [ev]
        simp only [Pi.add_apply, e]; exact h2
      · have e : ev j c = 0 := by simp [ev, Pi.single_apply, hcj]
        simp only [Pi.add_apply, e, add_zero]; exact hle c
    · have hcj : c ≠ j := fun e => hc (e ▸ hj)
      simp [hs c hc, ev, Pi.single_apply, hcj]
    · rw [Q_add_ev hG j, hn, h1]; norm_num
  refine ⟨hall, ?_, fun j hjX h1 hjx => ?_, fun h1 honly => ?_⟩
  · by_contra hno
    push_neg at hno
    have : 0 ≤ ∑ j ∈ C, w j * gv G z j := Finset.sum_nonneg fun j hj => by
      have := hge j hj; have := hno j hj
      exact mul_nonneg (hw0 j) (by omega)
    omega
  · have hjC : j ∈ C := by
      by_contra hjC; rw [gv_out hG hC hs hjX hjC] at h1; norm_num at h1
    have h3 := hgw_le j hjC
    rw [hgw j hjC, h1] at h3
    refine hstep j hjC h1 ?_
    simp only [w, Pi.sub_apply] at h3
    have e : ev x j = 0 := by simp [ev, Pi.single_apply, hjx]
    rw [e]; omega
  · -- only `x` is a minimizer: `w_x ≥ 2`
    have hsplit := Finset.sum_erase_add C (fun j => w j * gv G z j) hx
    have hrest : 0 ≤ ∑ j ∈ C.erase x, w j * gv G z j := Finset.sum_nonneg fun j hj => by
      obtain ⟨hjx, hjC⟩ := mem_erase.1 hj
      have := hge j hjC; have := honly j (hCX hjC) hjx
      exact mul_nonneg (hw0 j) (by omega)
    beta_reduce at hsplit
    have hwx : 2 ≤ w x := by rw [hsum, h1] at hsplit; linarith
    have hwx' : w x = d x - z x := rfl
    refine hstep x hx h1 ?_
    have e : ev x x = 1 := by simp [ev]
    rw [e]; linarith

/-- At `z = d − e_x` the search stops (`(z, e_x) = −2`) and the radical check passes. -/
lemma final_state {X : Finset (Fin n)} (hC : C = comp G X x) :
    gv G (d - ev x) x = -2 ∧ ∀ j ∈ X, gv G (ev x + (d - ev x)) j ≤ 0 := by
  have hgd : ∀ j ∈ X, gv G d j = 0 := fun j hjX => by
    by_cases hj : j ∈ C
    · exact hA.null j hj
    · exact gv_d_out hG hA hC hjX hj
  have hx' : x ∈ X := (by rw [hC]; exact comp_subset G X x : C ⊆ X) hx
  refine ⟨?_, fun j hj => ?_⟩
  · have : gv G (d - ev x) x = gv G d x - gv G (ev x) x := by
      unfold gv; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [this, hgd x hx', gv_single', hG.diag]; norm_num
  · rw [add_sub_cancel, hgd j hj]

end Affine

/-! ### The concrete search -/

section Concrete

variable {κ : Cfg} {E : Mat n} {h : Vec n} {x y : Fin n} {G : Mat n} (hG : GCM G)
  (hGA : ∀ a b, elig κ E h x y a = true → elig κ E h x y b = true → G a b = symA E a b)
include hG hGA

/-- On vectors supported in the component, the search pairings are the `G`-pairings. -/
lemma vecMul_eq_gv {d : Vec n} (hA : AffB G (comp G (univ.filter fun j => elig κ E h x y j = true) x) d)
    {z : Vec n} (hz : ∀ c, c ∉ comp G (univ.filter fun j => elig κ E h x y j = true) x → z c = 0)
    {j : Fin n} (hj : elig κ E h x y j = true) : (z ᵥ* symA E) j = gv G z j := by
  unfold gv
  simp only [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ comp G (univ.filter fun j => elig κ E h x y j = true) x
  · have hcV : elig κ E h x y c = true := (mem_filter.1 (comp_subset _ _ _ hc)).2
    rw [← hGA c j hcV hj, hG.symm c j]; ring
  · rw [hz c hc]; ring

/-- **Lemma 3.5.** If the component of `x` in the eligible labels is an affine block with primitive null vector
`d` and `‖d‖₁ ≤ CAP + 1`, the search returns `d − e_x`. -/
theorem search_affine (hVx : elig κ E h x y x = true) {d : Vec n}
    (hA : AffB G (comp G (univ.filter fun j => elig κ E h x y j = true) x) d)
    (hcap : ∑ c, d c ≤ (κ.cap : ℤ) + 1) : search κ E h x y = some (d - ev x) := by
  set X := univ.filter fun j => elig κ E h x y j = true with hXdef
  set C := comp G X x with hCdef
  have hxX : x ∈ X := mem_filter.2 ⟨mem_univ _, hVx⟩
  have hxC : x ∈ C := mem_comp_self hxX
  have hCX : C ⊆ X := comp_subset _ _ _
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases hc : c ∈ C
    · exact (hA.pos c hc).le
    · rw [hA.supp c hc]
  -- a neighbour of `x` in `C`
  have hCne : C ≠ {x} := by
    intro he
    have := hA.null x hxC
    unfold gv at this
    rw [Finset.sum_eq_single x (fun c _ hc => by rw [hA.supp c (by rw [he]; simpa using hc), mul_zero])
      (by simp), hG.diag] at this
    have := hA.pos x hxC; omega
  obtain ⟨j₁, hjx, l, hl, hGl⟩ := hA.conn {x} (by simpa using hxC) (singleton_nonempty x) (Ne.symm hCne)
  rw [mem_singleton] at hjx
  rw [hjx] at hGl
  rw [mem_sdiff, mem_singleton] at hl
  have hlV : elig κ E h x y l = true := (mem_filter.1 (hCX hl.1)).2
  have hAl : symA E x l < 0 := by
    rw [← hGA x l hVx hlV]; exact lt_of_le_of_ne (hG.off x l (Ne.symm hl.2)) hGl
  -- the invariant along the loop
  have hz0 : ∀ z : Vec n, SInv G C d x z → (∀ c, c ∉ C → z c = 0) := fun z hz => hz.2.2.1
  have hsum_le : ∀ z : Vec n, SInv G C d x z → ∑ c, z c ≤ ∑ c, (d c - ev x c) :=
    fun z hz => Finset.sum_le_sum fun c _ => hz.2.1 c
  have heq : ∀ z : Vec n, SInv G C d x z → ∑ c, (d c - ev x c) ≤ ∑ c, z c → z = d - ev x := by
    intro z hz hle
    have h0 : ∑ c, ((d c - ev x c) - z c) = 0 := by
      have := hsum_le z hz; rw [Finset.sum_sub_distrib]; omega
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by have := hz.2.1 c; omega)).1 h0
    funext c; have := this c (mem_univ c); simp only [Pi.sub_apply]; omega
  have hloop : ∀ (m : ℕ) (z : Vec n), SInv G C d x z → ∑ c, (d c - ev x c) - ∑ c, z c ≤ m →
      searchLoop (symA E) (elig κ E h x y) x m z = d - ev x := by
    intro m
    induction m with
    | zero =>
      intro z hz hm
      simp only [searchLoop]
      exact heq z hz (by push_cast at hm; linarith)
    | succ m ih =>
      intro z hz hm
      simp only [searchLoop]
      by_cases hzd : z = d - ev x
      · have hfs := final_state hG hA hxC hCdef
        have hpx : (z ᵥ* symA E) x = -2 := by
          rw [vecMul_eq_gv hG hGA hA (hz0 z hz) hVx, hzd]; exact hfs.1
        rw [stepZ_none hVx (by rw [hpx]; norm_num)]; exact hzd
      · obtain ⟨hall, ⟨j, hjC, hj1⟩, hc, hd⟩ := affine_step hG hA hxC hCdef hz hzd
        have hall' : ∀ j, elig κ E h x y j = true → -1 ≤ (z ᵥ* symA E) j := fun j hj => by
          rw [vecMul_eq_gv hG hGA hA (hz0 z hz) hj]; exact hall j (mem_filter.2 ⟨mem_univ _, hj⟩)
        have hjV : elig κ E h x y j = true := (mem_filter.1 (hCX hjC)).2
        obtain ⟨z', hz'⟩ := stepZ_of hall' ⟨j, hjV, by rw [vecMul_eq_gv hG hGA hA (hz0 z hz) hjV]; exact hj1⟩
        rw [hz']
        obtain ⟨j', hj'V, hj'1, rfl, hj'x⟩ := stepZ_spec hz'
        rw [vecMul_eq_gv hG hGA hA (hz0 z hz) hj'V] at hj'1
        have hinv : SInv G C d x (z + ev j') := by
          by_cases hjx : j' = x
          · subst hjx
            refine hd hj'1 fun k hkX hkx => ?_
            have hk := (mem_filter.1 hkX).2
            have := hj'x rfl k hk hkx
            rwa [vecMul_eq_gv hG hGA hA (hz0 z hz) hk] at this
          · exact hc j' (mem_filter.2 ⟨mem_univ _, hj'V⟩) hj'1 hjx
        refine ih _ hinv ?_
        have : ∑ c, (z + ev j') c = ∑ c, z c + 1 := by
          simp only [Pi.add_apply, Finset.sum_add_distrib]; simp [ev]
        rw [this]; push_cast at hm ⊢; linarith
  -- the start
  have hinit : SInv G C d x (ev l) := by
    refine ⟨fun c => by unfold ev; by_cases h : c = l <;> simp [Pi.single_apply, h], fun c => ?_,
      fun c hc => by have : c ≠ l := fun e => hc (e ▸ hl.1); simp [ev, Pi.single_apply, this], ?_⟩
    · by_cases hcl : c = l
      · subst hcl; simp [ev, Pi.single_apply, hl.2]; exact hA.pos c hl.1
      · by_cases hcx : c = x
        · subst hcx; simp [ev, Pi.single_apply, hcl]; exact hA.pos c hxC
        · simp [ev, Pi.single_apply, hcl, hcx]; exact hdn c
    · unfold ev; rw [Q_ev_left hG, gv_single, hG.diag]
  unfold search
  simp only
  rw [if_pos hVx]
  rcases hf : (List.finRange n).find? (fun j => elig κ E h x y j && decide (j ≠ x) && decide (symA E x j < 0))
    with _ | j₀
  · have := List.find?_eq_none.1 hf l (List.mem_finRange _)
    simp [hlV, hl.2, hAl] at this
  · have h0 := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h0
    obtain ⟨⟨hj₀V, hj₀x⟩, hj₀A⟩ := h0
    have hj₀C : j₀ ∈ C := comp_closed hxC (mem_filter.2 ⟨mem_univ _, hj₀V⟩)
      (by rw [hGA x j₀ hVx hj₀V]; omega)
    have hinit' : SInv G C d x (ev j₀) := by
      refine ⟨fun c => by unfold ev; by_cases h : c = j₀ <;> simp [Pi.single_apply, h], fun c => ?_,
        fun c hc => by have : c ≠ j₀ := fun e => hc (e ▸ hj₀C); simp [ev, Pi.single_apply, this], ?_⟩
      · by_cases hcl : c = j₀
        · subst hcl; simp [ev, Pi.single_apply, hj₀x]; exact hA.pos c hj₀C
        · by_cases hcx : c = x
          · subst hcx; simp [ev, Pi.single_apply, hcl]; exact hA.pos c hxC
          · simp [ev, Pi.single_apply, hcl, hcx]; exact hdn c
      · unfold ev; rw [Q_ev_left hG, gv_single, hG.diag]
    have hz := hloop κ.cap (ev j₀) hinit' (by
      have e1 : ∑ c, (d c - ev x c) = ∑ c, d c - 1 := by rw [Finset.sum_sub_distrib]; simp [ev]
      have e2 : ∑ c, ev j₀ c = 1 := by simp [ev]
      rw [e1, e2]; linarith)
    simp only
    rw [hz]
    have hfs := final_state hG hA hxC hCdef
    have hdz : ∀ c, c ∉ C → (d - ev x) c = 0 := fun c hc => by
      have : c ≠ x := fun e => hc (e ▸ hxC); simp [hA.supp c hc, ev, Pi.single_apply, this]
    have hdz' : ∀ c, c ∉ C → (d - ev x + ev x) c = 0 := fun c hc => by
      simp [hA.supp c hc]
    rw [if_pos]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
      Bool.not_eq_true', forall_const]
    refine ⟨by rw [vecMul_eq_gv hG hGA hA hdz hVx]; exact hfs.1, fun j => ?_⟩
    by_cases hj : elig κ E h x y j = true
    · right
      rw [vecMul_eq_gv hG hGA hA hdz' hj, add_comm]
      exact hfs.2 j (mem_filter.2 ⟨mem_univ _, hj⟩)
    · left; simpa using hj

end Concrete

end QuiverMutation.SimpleDesc
