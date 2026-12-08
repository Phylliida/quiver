import QuiverMutation.SignCoh.Lead

/-!
# The leading Hamiltonian `κ` (MI.md §A)

For an additive weight `f`, `d ≥ 1` and `Φ ∈ G B S` with `S ⊆ {f ≥ d}`, `kap f d Φ` is the unique `h` with
`(f-degree-d part of U_m) = E_m h` for all `m` (`hpart_eq_euler_kap`). It is additive (`kap_mul`), invariant under
conjugation (`kap_conj`), vanishes only on `G B (S ∩ {f ≥ d+1})` (`isGElt_geS_of_kap_eq_zero`) and
`kap f d (exp {h,·}) = h` for `h` homogeneous of `f`-degree `d` (`kap_expG`).
-/

namespace QuiverMutation.SignCoh

open MvPowerSeries Finset

variable {n : ℕ}

/-- `S ∩ {f ≥ d}`. -/
def geS (S : Set (Fin n →₀ ℕ)) (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) : Set (Fin n →₀ ℕ) :=
  {a | a ∈ S ∧ d ≤ f a}

lemma AddClosed.geS {S : Set (Fin n →₀ ℕ)} (hS : AddClosed S) (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) :
    AddClosed (geS S f d) := fun a b ha hb => ⟨hS a b ha.1 hb.1, by rw [map_add]; have := ha.2; omega⟩

lemma geS_ge {S : Set (Fin n →₀ ℕ)} {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} : ∀ a ∈ geS S f d, d ≤ f a :=
  fun _ ha => ha.2

lemma IsGElt.mono {B : Mat n} {S T : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ) (hST : S ⊆ T) :
    IsGElt B T Φ := ⟨h.unip, h.mult, h.tfix, h.poisson, fun m a ha hc => hST (h.supp m a ha hc)⟩

lemma IsGElt.geS_of {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ : OpFam n} (h : IsGElt B S Φ)
    {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hdeg : ∀ m, DegGe f d (Φ m 1 - 1)) : IsGElt B (geS S f d) Φ :=
  ⟨h.unip, h.mult, h.tfix, h.poisson, fun m a ha hc => ⟨h.supp m a ha hc, hdeg m a (by
    classical
    rw [map_sub, coeff_one, if_neg ha, sub_zero]; exact hc)⟩⟩

/-- The leading Hamiltonian in `f`-degree `d`. -/
noncomputable def kap (f : (Fin n →₀ ℕ) →+ ℕ) (d : ℕ) (Φ : OpFam n) : PS n :=
  hamOf fun m => hpart f d (Φ m 1)

lemma hamOf_add (W W' : Wt n → PS n) : hamOf (W + W') = hamOf W + hamOf W' := by
  ext a; simp only [coeff_hamOf, Pi.add_apply, map_add, mul_add, sum_add_distrib, add_div]

lemma hamOf_euler (h : PS n) (h0 : coeff 0 h = 0) : hamOf (fun m => euler m h) = h := by
  ext a
  rw [coeff_hamOf]
  by_cases ha : a = 0
  · subst ha; simp [h0]
  have hpos : (∑ i, (a i : ℚ) ^ 2) ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hall; push_neg at hall; exact ha (Finsupp.ext hall)
    exact (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩).ne'
  rw [div_eq_iff hpos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_euler, pair_single]; push_cast; ring

namespace IsGElt

variable {B : Mat n} {S : Set (Fin n →₀ ℕ)} {Φ Ψ Ψ' : OpFam n} {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ}

theorem hpart_eq_euler_kap (h : IsGElt B S Φ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d) (m : Wt n) :
    hpart f d (Φ m 1) = euler m (kap f d Φ) := by
  let W : Wt n →+ PS n := AddMonoidHom.mk' (fun m => hpart f d (Φ m 1)) (h.lead_add hS hd)
  refine ham_lemma W (h.lead_closed hS hd) (fun m => ?_) m
  show coeff 0 (hpart f d (Φ m 1)) = 0
  rw [coeff_hpart, map_zero, if_neg (by omega)]

lemma coeff_kap_ne_zero (h : IsGElt B S Φ) (hd : 1 ≤ d) {a : Fin n →₀ ℕ} (ha : coeff a (kap f d Φ) ≠ 0) :
    f a = d ∧ a ∈ S := by
  rw [kap, coeff_hamOf] at ha
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 ha).1
  have h2 := right_ne_zero_of_mul hi
  rw [coeff_hpart] at h2
  split_ifs at h2 with hfa
  · refine ⟨hfa, h.supp _ a ?_ h2⟩
    rintro rfl; rw [map_zero] at hfa; omega
  · exact absurd rfl h2

lemma kap_coeff_zero (h : IsGElt B S Φ) (hd : 1 ≤ d) : coeff 0 (kap f d Φ) = 0 := by
  by_contra hne
  have := (h.coeff_kap_ne_zero hd hne).1
  rw [map_zero] at this; omega

lemma hpart_mul (hΦ : IsGElt B S Φ) (hΨ : IsGElt B S Ψ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d)
    (m : Wt n) : hpart f d (Φ m (Ψ m 1)) = hpart f d (Φ m 1) + hpart f d (Ψ m 1) := by
  have e : Φ m (Ψ m 1) = Φ m 1 + (Ψ m 1 - 1) - (1 - Φ m) (Ψ m 1 - 1) := by
    simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]; abel
  rw [e, hpart_sub, hpart_add, hpart_eq_zero_of_degGe
    ((hΦ.raise_f hS m (hΨ.degGe_U hS m)).mono (by omega)), hpart_sub, hpart_one hd]
  simp

theorem kap_mul (hΦ : IsGElt B S Φ) (hΨ : IsGElt B S Ψ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d) :
    kap f d (Φ * Ψ) = kap f d Φ + kap f d Ψ := by
  rw [kap, kap, kap, ← hamOf_add]
  congr 1; ext1 m
  simp only [Pi.mul_apply, Module.End.mul_apply, Pi.add_apply]
  exact hΦ.hpart_mul hΨ hS hd m

theorem isGElt_geS_of_kap_eq_zero (h : IsGElt B S Φ) (hS : ∀ a ∈ S, d ≤ f a) (hd : 1 ≤ d)
    (h0 : kap f d Φ = 0) : IsGElt B (geS S f (d + 1)) Φ := by
  refine h.geS_of fun m => degGe_succ_of_hpart (h.degGe_U hS m) ?_
  rw [hpart_sub, hpart_one hd, sub_zero, h.hpart_eq_euler_kap hS hd, h0, map_zero]

/-- Conjugation invariance: `κ(Ψ Φ Ψ⁻¹) = κ(Φ)`. -/
theorem kap_conj {T : Set (Fin n →₀ ℕ)} (hΦ : IsGElt B T Φ) (hT : ∀ a ∈ T, d ≤ f a) (hd : 1 ≤ d)
    (hΨ : IsGElt B S Ψ) (hΨ' : IsGElt B S Ψ') (hS : ∀ a ∈ S, 1 ≤ f a)
    (hinv : ∀ m F, Ψ m (Ψ' m F) = F) : kap f d (Ψ * Φ * Ψ') = kap f d Φ := by
  rw [kap, kap]
  congr 1; ext1 m
  simp only [Pi.mul_apply, Module.End.mul_apply]
  set X := Ψ' m 1
  have hX : DegGe f 1 (X - 1) := hΨ'.degGe_U hS m
  have h1 : DegGe f (d + 1) ((Φ m X - X) - (Φ m 1 - 1)) := by
    have e : (Φ m X - X) - (Φ m 1 - 1) = Φ m (X - 1) - (X - 1) := by rw [map_sub]; abel
    rw [e]; simpa [add_comm] using hΦ.raise_f' hT m hX
  have h2 : DegGe f d (Φ m X - X) := by simpa using hΦ.raise_f' hT m (DegGe.of_zero (f := f) X)
  have h3 : DegGe f (d + 1) (Ψ m (Φ m X - X) - (Φ m X - X)) := hΨ.raise_f' hS m h2
  have e : Ψ m (Φ m X) - 1 = (Ψ m (Φ m X - X) - (Φ m X - X)) + ((Φ m X - X) - (Φ m 1 - 1)) + (Φ m 1 - 1) := by
    rw [map_sub, hinv]; abel
  have key : hpart f d (Ψ m (Φ m X) - 1) = hpart f d (Φ m 1 - 1) := by
    rw [e, hpart_add, hpart_add, hpart_eq_zero_of_degGe h3, hpart_eq_zero_of_degGe h1]; simp
  rw [hpart_sub, hpart_sub, hpart_one hd] at key
  simpa using key

end IsGElt

/-! ### `κ` of an exponential -/

lemma ham_pow_degGe_f (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} {h : PS n} (hh : DegGe f d h)
    (m : Wt n) (k : ℕ) : DegGe f (k * d) ((ham B h m ^ k) 1) := by
  induction k with
  | zero => simpa using DegGe.of_zero (f := f) (1 : PS n)
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ham_apply, Nat.succ_mul, add_comm]
    exact DegGe.wbr B 0 m hh ih

lemma hpart_expG_one (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {h : PS n}
    (hhom : ∀ a, coeff a h ≠ 0 → f a = d) (m : Wt n) : hpart f d (expG B h m 1) = euler m h := by
  classical
  have hh : DegGe f d h := fun a ha => (hhom a ha).ge
  ext c
  rw [coeff_hpart]
  split_ifs with hfc
  · have hc0 : c ≠ 0 := by rintro rfl; rw [map_zero] at hfc; omega
    have htd : 1 ≤ tdeg c := by
      by_contra h0
      exact hc0 ((Finsupp.degree_eq_zero_iff c).1 (by simp only [tdeg] at h0 ⊢; omega))
    rw [expG, opExp_apply, coeff_dsum, Finset.sum_eq_single 1]
    · simp [ham_apply, wbr_one_right]
    · intro k _ hk1
      rcases Nat.lt_or_ge k 2 with hk | hk
      · have : k = 0 := by omega
        subst this; simp [coeff_one, hc0]
      · rw [coeff_smul]
        have := ham_pow_degGe_f B hh m k c
        by_cases hz : coeff c ((ham B h m ^ k) 1) = 0
        · rw [hz, mul_zero]
        · have := this hz
          exfalso; nlinarith
    · intro h1; exact absurd (mem_range.2 (by omega)) h1
  · rw [coeff_euler]
    by_cases hz : coeff c h = 0
    · rw [hz, mul_zero]
    · exact absurd (hhom c hz) hfc

/-- `κ(exp {h,·}) = h` for `h` homogeneous of `f`-degree `d`. -/
theorem kap_expG (B : Mat n) {f : (Fin n →₀ ℕ) →+ ℕ} {d : ℕ} (hd : 1 ≤ d) {h : PS n}
    (h0 : coeff 0 h = 0) (hhom : ∀ a, coeff a h ≠ 0 → f a = d) : kap f d (expG B h) = h := by
  rw [kap]
  simp_rw [hpart_expG_one B hd hhom]
  exact hamOf_euler h h0

end QuiverMutation.SignCoh
