import QuiverMutation.Positivity.PosRay

/-!
# Positivity of a pushed-forward abelian element from its rays

If `H ∈ G(pullB B v, T)` has all its exponents mapping into the ray of a primitive `w`, and each ray `r` of `T`
(of low degree) carries a positive logarithm (in the degrees that matter after pushing forward), then `π_* H` is
positive modulo degree `> d`.
-/

namespace QuiverMutation.Positivity

open MvPowerSeries Finset QuiverMutation.SignCoh

variable {n : ℕ}

lemma AddClosed.nsmul_mem {T : Set (Fin n →₀ ℕ)} (hT : AddClosed T) {r : Fin n →₀ ℕ} (hr : r ∈ T) :
    ∀ s : ℕ, 1 ≤ s → s • r ∈ T
  | 0, h => absurd h (by omega)
  | 1, _ => by simpa using hr
  | s + 2, _ => by
    rw [show s + 2 = (s + 1) + 1 from rfl, add_smul, one_smul]
    exact hT _ _ (AddClosed.nsmul_mem hT hr (s + 1) (by omega)) hr

lemma posRay_sum {ι : Type*} (R : Finset ι) (w : Fin n →₀ ℕ) (c : ι → ℕ → ℕ) (N : ℕ) :
    ∑ r ∈ R, posRay w (c r) N = posRay w (fun s => ∑ r ∈ R, c r s) N := by
  simp only [posRay]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_div, Nat.cast_sum]

/-- A finite sum of positive logs on rays of multiples of `w` is a positive log on the ray of `w`. -/
lemma sum_posRay_dir {ι : Type*} (R : Finset ι) (w : Fin n →₀ ℕ) (m : ι → ℕ) (hm : ∀ r ∈ R, 1 ≤ m r)
    (c : ι → ℕ → ℕ) (N : ι → ℕ) : ∃ (c' : ℕ → ℕ) (N' : ℕ), ∑ r ∈ R, posRay (m r • w) (c r) (N r) = posRay w c' N' := by
  classical
  set M := ∑ r ∈ R, N r * m r
  refine ⟨fun s => ∑ r ∈ R, (fun u => if u ≤ N r * m r then (fun u => if m r ∣ u then m r * c r (u / m r) else 0) u
    else 0) s, M, ?_⟩
  rw [← posRay_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [posRay_dir_smul w (c r) (N r) (hm r hr), posRay_trunc]
  exact Finset.single_le_sum (f := fun r => N r * m r) (fun _ _ => Nat.zero_le _) hr

variable {j k : ℕ} {v : Fin j → (Fin k →₀ ℕ)} (hv : ∀ a, v a ≠ 0) {B : Mat k} (hB : IsSkew B)

include hB in
/-- **Positivity of `π_* H` from its rays.** -/
theorem posMod_pushU_of_rays {T : Set (Fin j →₀ ℕ)} (hT : AddClosed T) (hT0 : (0 : Fin j →₀ ℕ) ∉ T)
    (hTsat : ∀ r : Fin j →₀ ℕ, ∀ s : ℕ, 1 ≤ s → s • r ∈ T → r ∈ T)
    {w : Fin k →₀ ℕ} (hw : IsPrim w) (hTw : ∀ x ∈ T, Par w (pushE v x)) (H : G (pullB B v) T hT) {d : ℕ}
    (hray : ∀ r ∈ T, IsPrim r → tdeg (pushE v r) ≤ d → ∃ (c : ℕ → ℕ) (N : ℕ), ∀ s : ℕ, 1 ≤ s →
      tdeg (pushE v (s • r)) ≤ d → coeff (s • r) (logG (pullB B v) H.1.val) = coeff (s • r) (posRay r c N)) :
    PosMod hB d w (pushU hv hB hT H) := by
  classical
  choose! c N hcN using hray
  have hB'' := isSkew_pullB (v := v) hB
  obtain ⟨hl0, hls, _⟩ := log_exists hB'' hT H.2
  set L := logG (pullB B v) H.1.val
  set R := (lowExps j d).filter (fun r => r ∈ T ∧ IsPrim r ∧ tdeg (pushE v r) ≤ d)
  set F := ∑ r ∈ R, posRay r (c r) (N r)
  -- Claim 1: `L` and `F` agree on exponents of low pushed degree
  have claim1 : ∀ x, tdeg (pushE v x) ≤ d → coeff x L = coeff x F := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      rw [hl0, map_sum]
      exact (Finset.sum_eq_zero fun r _ => posRay_coeff_zero _ _ _).symm
    have hF : ∀ r ∈ R, ∀ r₀, IsPrim r₀ → ∀ s : ℕ, x = s • r₀ → r ≠ r₀ → coeff x (posRay r (c r) (N r)) = 0 := by
      intro r hr r₀ hr₀ s hs hne
      by_contra hc
      obtain ⟨s', hs', hxs⟩ := posRay_supp (c r) (N r) hc
      apply hne
      have hrR := (Finset.mem_filter.1 hr).2
      refine prim_unique hrR.2.1 hr₀ ?_
      have h1 : Par r x := by rw [hxs]; exact par_smul r s'
      have h2 : Par x r₀ := by
        rw [hs]
        exact par_symm' (par_smul r₀ s)
      have hs0 : x ≠ 0 := hx0
      exact par_trans hs0 h1 h2
    by_cases hxT : x ∈ T
    · obtain ⟨r₀, hr₀, s, hs⟩ := exists_prim hx0
      have hs1 : 1 ≤ s := by
        rcases Nat.eq_zero_or_pos s with h | h
        · subst h; simp at hs; exact absurd hs hx0
        · exact h
      have hr₀T : r₀ ∈ T := hTsat r₀ s hs1 (hs ▸ hxT)
      have hdeg : tdeg (pushE v r₀) ≤ d := by
        refine le_trans ?_ hx
        rw [hs, map_nsmul, map_nsmul, smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ hs1
      have hr₀R : r₀ ∈ R := Finset.mem_filter.2 ⟨mem_lowExps.2 ((tdeg_le_pushE hv r₀).trans hdeg),
        hr₀T, hr₀, hdeg⟩
      rw [map_sum, Finset.sum_eq_single r₀ (fun r hr hne => hF r hr r₀ hr₀ s hs hne)
        (fun h => absurd hr₀R h), hs]
      exact hcN r₀ hr₀T hr₀ hdeg s hs1 (hs ▸ hx)
    · have h1 : coeff x L = 0 := by
        by_contra h; exact hxT (hls x hx0 h)
      rw [h1, map_sum]
      refine (Finset.sum_eq_zero fun r hr => ?_).symm
      by_contra hc
      obtain ⟨s', hs', hxs⟩ := posRay_supp (c r) (N r) hc
      exact hxT (hxs ▸ AddClosed.nsmul_mem hT (Finset.mem_filter.1 hr).2.1 s' (Nat.pos_of_ne_zero hs'))
  -- Claim 2: the pushforwards agree up to degree `d`
  have claim2 : EqUpTo d (pushPS hv L) (pushPS hv F) := by
    intro b hb
    rw [coeff_pushPS, coeff_pushPS]
    refine Finset.sum_congr rfl fun x hx => claim1 x ?_
    rw [(mem_fib hv).1 hx]; exact hb
  -- Claim 3: `π_* F` is a positive log on the ray of `w`
  have hm : ∀ r ∈ R, ∃ m : ℕ, 1 ≤ m ∧ pushE v r = m • w := by
    intro r hr
    have hrR := (Finset.mem_filter.1 hr).2
    have hne : pushE v r ≠ 0 := fun h => hrR.2.1.1 ((pushE_eq_zero_iff hv r).1 h)
    obtain ⟨m, hm⟩ := hw.2 _ hne (hTw r hrR.1)
    refine ⟨m, ?_, hm⟩
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hm; exact absurd hm hne
    · exact h
  choose! m hm1 hmw using hm
  have hpush : pushPS hv F = ∑ r ∈ R, posRay (m r • w) (c r) (N r) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [pushPS_posRay hv (Finset.mem_filter.1 hr).2.2.1.1, hmw r hr]
  obtain ⟨c', N', hc'⟩ := sum_posRay_dir R w m hm1 c N
  -- conclusion
  have hlogU : logG B (pushU hv hB hT H).val = pushPS hv L := by
    rw [pushU_val]
    exact logG_expG hB (addClosed_image hT) (pushLog_coeff_zero hv hB hT H.2) (pushLog_supp hv hB hT H.2)
  have hmem : pushU hv hB hT H ∈ G B (Sall k) AddClosed.sall :=
    G_mono _ _ (by
      rintro a ⟨x, hxT, rfl⟩
      exact fun h => hT0 (((pushE_eq_zero_iff hv x).1 h) ▸ hxT)) (pushU_mem hv hB hT H)
  refine posMod_of_eqUpTo hB hmem (c := c') (N := N') ?_
  rw [hlogU, ← hc', ← hpush]
  exact claim2

end QuiverMutation.Positivity
