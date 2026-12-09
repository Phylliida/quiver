import QuiverMutation.SignCohSym.Facet

/-!
# The admissible region (Nakanishi III, Cor. 6.21) for skew-symmetrizable seeds, from the cone lemma

[N3] T. Nakanishi, *Cluster algebras and scattering diagrams, Part III. Cluster scattering diagrams*,
arXiv:2111.00800, Cor. 6.21 (`3cor:mi1`): for a cluster scattering diagram `𝔇_s`, a primitive `n = Σ a_i e_i ∈ N⁺`
with `n ≠ e_1, …, e_r`, and a general point `z ∈ n^⊥`: if the wall element `g_z(𝔇_s)` is nontrivial then for every
`k` the number
`b'_k = -a_k + Σ_j [-b_kj]_+ a_j` (if `⟨e_k, z⟩ ≥ 0`), `b'_k = -a_k + Σ_j [b_kj]_+ a_j` (if `⟨e_k, z⟩ ≤ 0`)
is `≥ 0` (Nakanishi's `b_kj = {δ_k e_k, e_j}` is our exchange matrix `B` with `δ_k = 1/d_k`, `{·,·} = ω = Om d B`).
Nakanishi writes that no direct proof is known; here it is a direct consequence of the cone lemma (Theorem MI (i),
`logG_AsS_supp`, `logG_AbS_supp`): at `z` with `z(e_k) < 0` the wall element is the middle factor of
`g_s Ψ⁻¹ ∈ G(N⁺_s ∩ N⁺_{μ_k^+ s})`, and at `z(e_k) > 0` that of `Ψ⁻¹ g_s ∈ G(N⁺_s ∩ N⁺_{μ_k^- s})`.

The point `z` is a functional with values in any linearly ordered abelian group `Γ` (e.g. `ℝ`); "general in `n^⊥`"
means: `z(n) = 0` and `z(a) = 0` for nonzero `a ∈ ℕ^r` only on the ray of `n` (`Par n a`). We state the result for
every nonzero `n ∈ ℕ^r` off the coordinate rays (for primitive `n` this is `n ≠ e_k`).
-/

namespace QuiverMutation.SignCohSym

open QuiverMutation QuiverMutation.SignCoh MvPowerSeries

variable {n : ℕ} {B : Mat n} {d : Fin n → ℤ}
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- A homogeneous linear inequality `a_k ≤ Σ c_i a_i` passes to every point on the ray of `a`. -/
lemma le_of_par {v a : Fin n →₀ ℕ} (hpar : Par v a) (ha0 : a ≠ 0) (c : Fin n → ℤ) (k : Fin n)
    (h : (a k : ℤ) ≤ ∑ i, c i * a i) : (v k : ℤ) ≤ ∑ i, c i * v i := by
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra hc; push Not at hc; exact ha0 (Finsupp.ext hc)
  have hpos : (0 : ℤ) < a j := by have := Nat.pos_of_ne_zero hj; exact_mod_cast this
  have hv : ∀ i, (a j : ℤ) * v i = v j * a i := fun i => by
    have := hpar j i; linarith
  have key : (a j : ℤ) * v k ≤ (a j : ℤ) * ∑ i, c i * v i := by
    rw [hv k, Finset.mul_sum]
    have : ∀ i, (a j : ℤ) * (c i * v i) = v j * (c i * a i) := fun i => by
      rw [mul_left_comm, hv i]; ring
    simp only [this, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact le_of_mul_le_mul_left key hpos

lemma pp_eq_sum' (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) :
    pp B k a = ∑ i, (if i = k then 0 else pos (B k i)) * (a i : ℤ) := rfl

lemma pm_eq_sum' (B : Mat n) (k : Fin n) (a : Fin n →₀ ℕ) :
    pm B k a = ∑ i, (if i = k then 0 else pos (-B k i)) * (a i : ℤ) := rfl

/-- A nontrivial unit of `G B T` has a point of `T`. -/
lemma exists_mem_of_ne_one {Ω : Mat n} {T : Set (Fin n →₀ ℕ)} {hT : AddClosed T} {u : (OpFam n)ˣ}
    (hu : u ∈ G Ω T hT) (hne : u ≠ 1) : ∃ a, a ∈ T := by
  by_contra h
  push_neg at h
  exact hne (units_eq_one_of_empty (G_mono _ _ (fun a ha => absurd ha (h a)) hu))

/-- **Nakanishi III, Cor. 6.21 (admissible region)**, for every skew-symmetrizable seed (`B` with symmetrizer `d`),
as a consequence of the cone lemma: if `n ≠ 0` lies on no coordinate ray, `z` is general in `n^⊥` and the wall element
`W_s(z) = (g_s)_0^z` is nontrivial, then for every `k`:
`z(e_k) ≥ 0 → n_k ≤ Σ_{j≠k} [-b_kj]_+ n_j` and `z(e_k) ≤ 0 → n_k ≤ Σ_{j≠k} [b_kj]_+ n_j`. -/
theorem admissible_region (hB : IsSkew (Om d B)) (hd : ∀ i, 0 < d i) {v : Fin n →₀ ℕ}
    (hvk : ∀ k, ¬ Par (eb k) v) {z : Fin n → Γ}
    (hgen : ∀ a, a ≠ 0 → zval z a = 0 → Par v a) (hW : WzS d hB z ≠ 1) (k : Fin n) :
    (0 ≤ zval z (eb k) → (v k : ℤ) ≤ pm B k v) ∧ (zval z (eb k) ≤ 0 → (v k : ℤ) ≤ pp B k v) := by
  have hzk : zval z (eb k) ≠ 0 := fun h0 =>
    hvk k (par_symm (hgen (eb k) (eb_ne_zero k) h0))
  rcases lt_or_gt_of_ne hzk with hneg | hpos
  · refine ⟨fun h => absurd h (not_le.2 hneg), fun _ => ?_⟩
    have hx := AsS_mem_coneP hB hd k
    have hW' : WzS d hB z = zeroPart (Om d B) (coneP B k) (AddClosed.coneP B k) z (AsS d hB k) := by
      rw [WzS_eq_zeroPart_AsS hB hd k z hneg, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB
        (AddClosed.coneP B k) zero_not_mem_coneP (fun a ha => sk_sub_sall k ha.1) z hx]
    have hm := zeroPart_mem (AddClosed.coneP B k) zero_not_mem_coneP hB z hx
    rw [← hW'] at hm
    obtain ⟨a, ⟨haP, haz⟩⟩ := exists_mem_of_ne_one hm hW
    have ha0 : a ≠ 0 := haP.1.1
    have := le_of_par (hgen a ha0 haz) ha0 _ k (by rw [← pp_eq_sum']; exact haP.2)
    rwa [← pp_eq_sum'] at this
  · refine ⟨fun _ => ?_, fun h => absurd h (not_le.2 hpos)⟩
    have hx := AbS_mem_coneM hB hd k
    have hW' : WzS d hB z = zeroPart (Om d B) (coneM B k) (AddClosed.coneM B k) z (AbS d hB k) := by
      rw [WzS_eq_zeroPart_AbS hB hd k z hpos, ← zeroPart_mono AddClosed.sall zero_not_mem_sall hB
        (AddClosed.coneM B k) zero_not_mem_coneM (fun a ha => sk_sub_sall k ha.1) z hx]
    have hm := zeroPart_mem (AddClosed.coneM B k) zero_not_mem_coneM hB z hx
    rw [← hW'] at hm
    obtain ⟨a, ⟨haM, haz⟩⟩ := exists_mem_of_ne_one hm hW
    have ha0 : a ≠ 0 := haM.1.1
    have := le_of_par (hgen a ha0 haz) ha0 _ k (by rw [← pm_eq_sum']; exact haM.2)
    rwa [← pm_eq_sum'] at this

end QuiverMutation.SignCohSym
