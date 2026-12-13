import QuiverMutation.SimpleDesc.Search35
import QuiverMutation.Affine.Classes

/-!
# SDESC: the classification-free bound on null vectors (Lemma 3.5, last part)

`SDESC-PROOF.md` Lemma 3.5: for an affine block `J` with primitive null vector `d`, `‖d‖₁ ≤ 2(|J|+1)³ + 1`.
The greedy chain of the search (`chain_exists`) visits `‖d‖₁ − 1` norm-2 vectors `0 ≤ z ≤ d − e_x` with distinct
coordinate sums; they are pairwise incongruent modulo `ℚd`, so the cubic count `Affine.card_classes_le` applies.
`affBound_free`: the instance `K = μ = 2(n+1)³ + 1`, `CAP = 2(n+1)³`.
-/

namespace QuiverMutation.SimpleDesc

open Finset UGFinite Matrix

variable {n : ℕ}

/-- The bound on affine null vectors needed by the rule `κ`: `‖d‖₁ ≤ K`, `‖d‖₁ ≤ CAP + 1`, entries `≤ μ`. -/
def AffBound (n : ℕ) (κ : Cfg) (μ : ℤ) : Prop :=
  ∀ (G : Mat n) (J : Finset (Fin n)) (d : Vec n), GCM G → AffB G J d → J.Nonempty →
    ∑ c, d c ≤ κ.K ∧ ∑ c, d c ≤ (κ.cap : ℤ) + 1 ∧ ∀ c, d c ≤ μ

section
variable {G : Mat n} (hG : GCM G) {J : Finset (Fin n)} {d : Vec n} (hA : AffB G J d)
include hG hA

lemma comp_self {x : Fin n} (hx : x ∈ J) : J = comp G J x :=
  Subset.antisymm (subset_comp hA.conn (Subset.refl J) hx) (comp_subset _ _ _)

/-- **The greedy chain.** -/
lemma chain_exists {x : Fin n} (hx : x ∈ J) :
    ∀ k : ℕ, 1 ≤ k → (k : ℤ) + 1 ≤ ∑ c, d c → ∃ z, SInv G J d x z ∧ ∑ c, z c = k := by
  have hC := comp_self hG hA hx
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases hc : c ∈ J
    · exact (hA.pos c hc).le
    · rw [hA.supp c hc]
  intro k hk1 hk
  induction k, hk1 using Nat.le_induction with
  | base =>
    -- a neighbour of `x`
    have hJne : J ≠ {x} := by
      intro he
      have := hA.null x hx
      unfold gv at this
      rw [Finset.sum_eq_single x (fun c _ hc => by rw [hA.supp c (by rw [he]; simpa using hc), mul_zero])
        (by simp), hG.diag] at this
      have := hA.pos x hx; omega
    obtain ⟨j₁, hjx, l, hl, hGl⟩ := hA.conn {x} (by simpa using hx) (singleton_nonempty x) (Ne.symm hJne)
    rw [mem_singleton] at hjx
    rw [mem_sdiff, mem_singleton] at hl
    refine ⟨ev l, ⟨fun c => by unfold ev; by_cases h : c = l <;> simp [Pi.single_apply, h], fun c => ?_,
      fun c hc => by have : c ≠ l := fun e => hc (e ▸ hl.1); simp [ev, Pi.single_apply, this], ?_⟩,
      by simp [ev]⟩
    · by_cases hcl : c = l
      · subst hcl; simp [ev, Pi.single_apply, hl.2]; exact hA.pos c hl.1
      · by_cases hcx : c = x
        · subst hcx; simp [ev, Pi.single_apply, hcl]; exact hA.pos c hx
        · simp [ev, Pi.single_apply, hcl, hcx]; exact hdn c
    · unfold ev; rw [Q_ev_left hG, gv_single, hG.diag]
  | succ k hk1 ih =>
    obtain ⟨z, hz, hzs⟩ := ih (by push_cast at hk; linarith)
    have hne : z ≠ d - ev x := by
      intro he
      have : ∑ c, z c = ∑ c, d c - 1 := by
        rw [he]; simp only [Pi.sub_apply]; rw [Finset.sum_sub_distrib]; simp [ev]
      push_cast at hk; omega
    obtain ⟨-, ⟨j, hjC, hj1⟩, hc, hd⟩ := affine_step hG hA hx hC hz hne
    have hsucc : ∀ j', SInv G J d x (z + ev j') → ∃ z', SInv G J d x z' ∧ ∑ c, z' c = ((k + 1 : ℕ) : ℤ) :=
      fun j' h => ⟨z + ev j', h, by simp only [Pi.add_apply, Finset.sum_add_distrib, hzs]; simp [ev]⟩
    by_cases hother : ∃ j' ∈ J, j' ≠ x ∧ gv G z j' = -1
    · obtain ⟨j', hj'J, hj'x, hj'1⟩ := hother
      exact hsucc j' (hc j' hj'J hj'1 hj'x)
    · push_neg at hother
      have hjx : j = x := by by_contra h; exact hother j hjC h hj1
      subst hjx
      exact hsucc j (hd hj1 fun k hk hkx => hother k hk hkx)

/-- **Lemma 3.5 (bound).** `‖d‖₁ ≤ 2(|J| + 1)³ + 1`. -/
theorem sum_null_le (hJne : J.Nonempty) : ∑ c, d c ≤ 2 * ((J.card : ℤ) + 1) ^ 3 + 1 := by
  classical
  obtain ⟨x, hx⟩ := hJne
  set D := ∑ c, d c
  have hD2 : 2 ≤ D := by
    -- `D ≥ d_x + d_l ≥ 2` for a neighbour `l` (or use the chain at `k = 1`)
    by_contra h; push_neg at h
    have hdn : ∀ c, 0 ≤ d c := fun c => by
      by_cases hc : c ∈ J
      · exact (hA.pos c hc).le
      · rw [hA.supp c hc]
    have h1 : d x ≤ D := Finset.single_le_sum (fun c _ => hdn c) (mem_univ x)
    have hx1 := hA.pos x hx
    -- then `d = e_x` on `J`: impossible since `(G d)_x = 2`
    have hdx : d x = 1 := by omega
    have hrest : ∀ c, c ≠ x → d c = 0 := fun c hc => by
      have := Finset.add_sum_erase univ d (mem_univ x)
      have h2 : ∑ c' ∈ univ.erase x, d c' = 0 := by omega
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => hdn c')).1 h2 c (mem_erase.2 ⟨hc, mem_univ c⟩)
    have := hA.null x hx
    unfold gv at this
    rw [Finset.sum_eq_single x (fun c _ hc => by rw [hrest c hc, mul_zero]) (by simp), hG.diag, hdx] at this
    omega
  -- the chain
  have hch : ∀ k : ℕ, ∃ z : Vec n, (1 ≤ k ∧ (k : ℤ) + 1 ≤ D) → SInv G J d x z ∧ ∑ c, z c = k := by
    intro k
    by_cases hk : 1 ≤ k ∧ (k : ℤ) + 1 ≤ D
    · obtain ⟨z, hz⟩ := chain_exists hG hA hx k hk.1 hk.2
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using hch
  set M := (D - 1).toNat
  have hM : (M : ℤ) = D - 1 := Int.toNat_of_nonneg (by omega)
  set ks := Icc 1 M
  -- transport to the subtype
  let tr : Vec n → (J → ℤ) := fun v a => v a
  set T := (ks.image f).image tr
  have hfk : ∀ k ∈ ks, SInv G J d x (f k) ∧ ∑ c, f k c = k := fun k hk => by
    rw [mem_Icc] at hk; exact hf k ⟨hk.1, by omega⟩
  have hinj_f : Set.InjOn f ks := fun k hk k' hk' h => by
    have := (hfk k hk).2; rw [h, (hfk k' hk').2] at this; exact_mod_cast this.symm
  have htr_inj : Set.InjOn tr (ks.image f) := by
    intro u hu w hw h
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hu
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hw
    funext c
    by_cases hc : c ∈ J
    · exact congrFun h ⟨c, hc⟩
    · rw [(hfk k hk).1.2.2.1 c hc, (hfk k' hk').1.2.2.1 c hc]
  have hTcard : T.card = M := by
    rw [card_image_of_injOn htr_inj, card_image_of_injOn hinj_f]; simp [ks]
  -- the block as a matrix on the subtype
  let GJ : Matrix J J ℤ := fun a b => G a b
  let dJ : J → ℤ := fun a => d a
  have sum_J : ∀ F : Fin n → ℤ, (∀ c, c ∉ J → F c = 0) → ∑ c, F c = ∑ a : J, F a := fun F hF => by
    rw [← Finset.sum_subset (subset_univ J) (fun c _ hc => hF c hc), Finset.sum_coe_sort J F]
  have hext : ∀ u : J → ℤ, ∃ v : Vec n, (∀ c, c ∉ J → v c = 0) ∧ tr v = u := fun u => by
    refine ⟨fun c => if h : c ∈ J then u ⟨c, h⟩ else 0, fun c hc => by simp [hc], ?_⟩
    funext a; simp [tr, a.2]
  have hQtr : ∀ v : Vec n, (∀ c, c ∉ J → v c = 0) → Q GJ (tr v) (tr v) = Q G v v := fun v hv => by
    unfold Q
    rw [sum_J (fun i => ∑ j, v i * G i j * v j) (fun c hc => by simp [hv c hc])]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_J (fun j => v a * G a j * v j) (fun c hc => by simp [hv c hc])]
  have hGJ : GCM GJ :=
    { diag := fun a => hG.diag a
      off := fun a b hab => hG.off a b (fun e => hab (Subtype.ext e))
      symm := fun a b => hG.symm a b }
  have hAff : Affine.AffData GJ dJ :=
    { gcm := hGJ
      psd := fun u => by
        obtain ⟨v, hv, rfl⟩ := hext u
        rw [hQtr v hv]; exact hA.psd v hv
      pos := fun a => hA.pos a a.2
      null := fun a => by
        have := hA.null a a.2
        unfold gv at this
        rw [sum_J (fun c => G a c * d c) (fun c hc => by simp [hA.supp c hc])] at this
        exact this
      proper := fun u hu ⟨a, ha⟩ => by
        obtain ⟨v, hv, rfl⟩ := hext u
        rw [hQtr v hv]
        rcases (hA.psd v hv).lt_or_eq with h | h
        · exact h
        exfalso
        obtain ⟨m, hm⟩ := hA.gen v hv (rowsum_zero_of_psd hG hA.psd hv h.symm)
        have hva : v a = 0 := ha
        have hmv := congrFun hm a
        simp only [Pi.smul_apply, smul_eq_mul] at hmv
        have hda := hA.pos a a.2
        have hm0 : m = 0 := by
          rw [hva] at hmv
          rcases mul_eq_zero.1 hmv.symm with h | h
          · exact h
          · omega
        apply hu
        funext b
        show v b = 0
        rw [hm, hm0]; simp }
  have hTQ : ∀ u ∈ T, Q GJ u u = 2 := fun u hu => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    rw [hQtr _ (hfk k hk).1.2.2.1]; exact (hfk k hk).1.2.2.2
  have hTinc : ∀ u ∈ T, ∀ w ∈ T, u ≠ w → ¬ Affine.Cong dJ u w := by
    intro u hu w hw huw ⟨a, m, ha, hcong⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hv
    obtain ⟨v', hv', rfl⟩ := mem_image.1 hw
    obtain ⟨k', hk', rfl⟩ := mem_image.1 hv'
    obtain ⟨⟨h0, hle, hs, -⟩, -⟩ := hfk k hk
    obtain ⟨⟨h0', hle', hs', -⟩, -⟩ := hfk k' hk'
    set u := f k - f k'
    have hus : ∀ c, c ∉ J → u c = 0 := fun c hc => by simp [u, hs c hc, hs' c hc]
    have hfull : a • u = m • d := by
      funext c
      by_cases hc : c ∈ J
      · have := congrFun hcong ⟨c, hc⟩
        simpa [tr, u, dJ] using this
      · simp [hus c hc, hA.supp c hc]
    have hnull : ∀ j ∈ J, gv G u j = 0 := fun j hj => by
      have h1 : a * gv G u j = m * gv G d j := by
        rw [← gv_smul, ← gv_smul, hfull]
      rw [hA.null j hj, mul_zero] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h ha
      · exact h
    obtain ⟨m', hm'⟩ := hA.gen u hus hnull
    have hux := congrFun hm' x
    simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hux
    have exx : ev x x = 1 := by simp [ev]
    have b1 := hle x; have b2 := hle' x; rw [exx] at b1 b2
    have b3 := h0 x; have b4 := h0' x
    have hdx := hA.pos x hx
    have hm'0 : m' = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have : m' * d x ≤ -d x := by nlinarith
        omega
      · have : d x ≤ m' * d x := by nlinarith
        omega
    have : f k = f k' := by
      funext c; have := congrFun hm' c
      simp only [u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hm'0, zero_mul] at this; omega
    exact huw (by rw [this])
  have hcl := Affine.card_classes_le hAff T hTQ hTinc
  rw [hTcard, Fintype.card_coe] at hcl
  have : (M : ℤ) ≤ 2 * ((J.card : ℤ) + 1) ^ 3 := by exact_mod_cast hcl
  linarith

end

/-- **The classification-free instance** `K = μ = 2(n+1)³ + 1`, `CAP = 2(n+1)³` satisfies the bound. -/
theorem affBound_free (n : ℕ) : AffBound n (Cfg.free n) (Kc n) := by
  intro G J d hG hA hJne
  have h1 := sum_null_le hG hA hJne
  have hJ : (J.card : ℤ) ≤ n := by
    have := card_le_univ J; rw [Fintype.card_fin] at this; exact_mod_cast this
  have h2 : 2 * ((J.card : ℤ) + 1) ^ 3 + 1 ≤ Kc n := by
    unfold Kc
    have : ((J.card : ℤ) + 1) ^ 3 ≤ ((n : ℤ) + 1) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  have hdn : ∀ c, 0 ≤ d c := fun c => by
    by_cases hc : c ∈ J
    · exact (hA.pos c hc).le
    · rw [hA.supp c hc]
  refine ⟨by simp only [Cfg.free]; linarith, ?_, fun c => ?_⟩
  · simp only [Cfg.free, capC]; push_cast; unfold Kc at h2; linarith
  · have := Finset.single_le_sum (fun c _ => hdn c) (mem_univ c); linarith

end QuiverMutation.SimpleDesc
