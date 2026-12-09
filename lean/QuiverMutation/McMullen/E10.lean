import QuiverMutation.McMullen.Equality
import QuiverMutation.LinAlg.Berkowitz

/-!
# `E₁₀` attains Lehmer's number, in every orientation

**Theorem (`rho_eq_lehmer_of_isE10`).** If `B` is skew-symmetric of type `E₁₀` (Cartan matrix that of
`T(1,2,6)` after relabelling), then `λ_L` is a root of the Coxeter polynomial and every complex root has modulus
`≤ λ_L`: the spectral radius is exactly `λ_L`. Together with `rho_gt_lehmer` this is the equality case of
McMullen's theorem (Publ. IHÉS 95 (2002), Thm 1.1 with Thm 1.5 and §7: `λ_Lehmer = λ(w)` for the Coxeter elements
of `E₁₀ = Y_{2,3,7}`).

Proof. `coxPoly(t) = det(tU + Uᵀ)` (`eval_coxPoly_eq_det`, applied to the upper-ization). Relabelled by `e`, this
matrix has diagonal `t + 1` and, along each edge `{a, b}` of the tree, entries `-t` (towards the vertex later in
the order) and `-1`. Conjugating by `diag(t^{h_a})` for a potential `h` on the tree (`hpot`) turns every
orientation into the reference one (`det_Mr`), whose Coxeter polynomial is Lehmer's polynomial by the Berkowitz
algorithm (`berk_Qref`, kernel computation). So `coxPoly(t) = L(t)` for `t ≠ 0` (`coxPoly_eval_of_isE10`). The
spectral data of the (connected, wild) quiver give a real root `ρ > 1` dominating all roots; it is a root of
`L`, hence `ρ = λ_L` by `lehmer_unique`.
-/

namespace QuiverMutation

namespace McMullen

open Matrix LPattern

variable {n : ℕ}

/-! ### The reference orientation -/

/-- `T(1,2,6)` with arrows from smaller to larger labels. -/
def Qref : Mat 10 := fun a b => if a < b then -B_T126 a b else if b < a then B_T126 a b else 0

lemma Qref_skew : IsSkew Qref := by decide

lemma cartan_Qref : ∀ a b, cartan Qref a b = B_T126 a b := by unfold cartan; decide

lemma berk_Qref : LinAlg.berk 10 (coxeter Qref) = [1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1] := by decide +kernel

lemma coxPoly_Qref_eval (t : ℝ) : (coxPoly ℝ Qref).eval t = lehmerPoly t := by
  have hc : ∀ k, (coxeter Qref).charpoly.coeff k = (LinAlg.berk 10 (coxeter Qref)).getD k 0 :=
    fun k => (LinAlg.berk_getD _ k).symm
  have hdeg : (coxeter Qref).charpoly.natDegree < 11 := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; norm_num
  rw [coxPoly, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ hdeg]
  simp only [hc, berk_Qref, Finset.sum_range_succ, Finset.sum_range_zero]
  simp [lehmerPoly]
  ring

/-! ### Entries of `tU + Uᵀ` -/

lemma amat_upperize_apply {B : Mat n} (hskew : IsSkew B) (t : ℝ) (i j : Fin n) :
    WildPSD.Amat (toReal (companion (upperize B))) t i j =
      if i = j then t + 1 else (cartan B i j : ℝ) * (if i < j then t else 1) := by
  simp only [WildPSD.Amat, add_apply, smul_apply, transpose_apply, smul_eq_mul, toReal, map_apply,
    Int.coe_castRingHom, companion, upperize, cartan]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : ¬ j = i := Ne.symm hij
    have habs : |((B j i : ℤ) : ℝ)| = |((B i j : ℤ) : ℝ)| := by
      rw [show ((B j i : ℤ) : ℝ) = -((B i j : ℤ) : ℝ) by exact_mod_cast hskew i j, abs_neg]
    rcases lt_or_gt_of_ne hij with h | h
    · have h' : ¬ j < i := not_lt.2 h.le
      simp only [hij, hji, h, h', if_true, if_false]
      push_cast; ring
    · have h' : ¬ i < j := not_lt.2 h.le
      simp only [hij, hji, h, h', if_true, if_false]
      push_cast; rw [habs]; ring

/-- `tU + Uᵀ` relabelled to `T(1,2,6)`, for the vertex order `r`. -/
def Mr {m : ℕ} (r : Fin 10 → Fin m) (t : ℝ) : Matrix (Fin 10) (Fin 10) ℝ := fun a b =>
  if a = b then t + 1 else (B_T126 a b : ℝ) * (if r a < r b then t else 1)

lemma det_amat_eq_Mr {B : Mat n} (hskew : IsSkew B) (e : Fin 10 ≃ Fin n)
    (he : ∀ a b, cartan B (e a) (e b) = B_T126 a b) (t : ℝ) :
    (WildPSD.Amat (toReal (companion (upperize B))) t).det = (Mr e t).det := by
  rw [← det_submatrix_equiv_self e]
  congr 1
  ext a b
  rw [submatrix_apply, amat_upperize_apply hskew, he]
  simp only [Mr, e.injective.eq_iff]

/-! ### Changing the orientation by a diagonal conjugation -/

/-- `[P]` as an integer. -/
def ind (P : Prop) [Decidable P] : ℤ := if P then 1 else 0

/-- A potential on `T(1,2,6)`: `h_c = h_p - [r c < r p]` along each edge `p → c` (`p < c`). -/
def hpot {m : ℕ} (r : Fin 10 → Fin m) : Fin 10 → ℤ :=
  ![0, -ind (r 1 < r 0), -ind (r 2 < r 0), -ind (r 2 < r 0) - ind (r 3 < r 2), -ind (r 4 < r 0),
    -ind (r 4 < r 0) - ind (r 5 < r 4),
    -ind (r 4 < r 0) - ind (r 5 < r 4) - ind (r 6 < r 5),
    -ind (r 4 < r 0) - ind (r 5 < r 4) - ind (r 6 < r 5) - ind (r 7 < r 6),
    -ind (r 4 < r 0) - ind (r 5 < r 4) - ind (r 6 < r 5) - ind (r 7 < r 6) - ind (r 8 < r 7),
    -ind (r 4 < r 0) - ind (r 5 < r 4) - ind (r 6 < r 5) - ind (r 7 < r 6) - ind (r 8 < r 7) - ind (r 9 < r 8)]

lemma T126_edges : ∀ a b : Fin 10, a < b → B_T126 a b ≠ 0 →
    (a, b) ∈ [(0, 1), (0, 2), (0, 4), (2, 3), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)] := by decide

lemma T126_off : ∀ a b : Fin 10, a ≠ b → B_T126 a b = 0 ∨ B_T126 a b = -1 := by decide

lemma hpot_edge {m : ℕ} (r : Fin 10 → Fin m) {a b : Fin 10} (hab : a < b) (hB : B_T126 a b ≠ 0) :
    hpot r b = hpot r a - ind (r b < r a) := by
  have := T126_edges a b hab hB
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hpot]

lemma conj_entry {m : ℕ} (r : Fin 10 → Fin m) (hr : Function.Injective r) {t : ℝ} (ht : t ≠ 0)
    (a b : Fin 10) : t ^ hpot r a * Mr r t a b * t ^ (-hpot r b) = Mr (fun x : Fin 10 => x) t a b := by
  have key : ∀ k : ℤ, hpot r a - hpot r b = k → t ^ hpot r a * Mr r t a b * t ^ (-hpot r b) =
      t ^ k * Mr r t a b := fun k hk => by
    rw [mul_comm (t ^ hpot r a), mul_assoc, ← zpow_add₀ ht, mul_comm, show hpot r a + -hpot r b = k by omega]
  by_cases hab : a = b
  · subst hab
    rw [key 0 (by ring), zpow_zero, one_mul]
    simp [Mr]
  rcases T126_off a b hab with hB | hB
  · simp [Mr, hab, hB]
  have hrab : r a ≠ r b := hr.ne hab
  rcases lt_or_gt_of_ne hab with h | h
  · have he := hpot_edge r h (by rw [hB]; norm_num)
    rw [key (ind (r b < r a)) (by rw [he]; ring)]
    simp only [Mr, if_neg hab, hB, if_pos h]
    by_cases hlt : r a < r b
    · rw [if_pos hlt, show ind (r b < r a) = 0 from if_neg (not_lt.2 hlt.le)]; simp
    · have hgt : r b < r a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hrab)
      rw [if_neg hlt, show ind (r b < r a) = 1 from if_pos hgt]; simp
  · have hB' : B_T126 b a = -1 := by rw [T126_symm]; exact hB
    have he := hpot_edge r h (by rw [hB']; norm_num)
    rw [key (-ind (r a < r b)) (by rw [he]; ring)]
    simp only [Mr, if_neg hab, hB, if_neg (not_lt.2 h.le)]
    by_cases hlt : r a < r b
    · rw [if_pos hlt, show ind (r a < r b) = 1 from if_pos hlt]
      field_simp
    · rw [if_neg hlt, show ind (r a < r b) = 0 from if_neg hlt]; simp

lemma det_Mr {m : ℕ} (r : Fin 10 → Fin m) (hr : Function.Injective r) {t : ℝ} (ht : t ≠ 0) :
    (Mr r t).det = (Mr (fun x : Fin 10 => x) t).det := by
  have hconj : diagonal (fun a => t ^ hpot r a) * Mr r t * diagonal (fun a => t ^ (-hpot r a)) =
      Mr (fun x : Fin 10 => x) t := by
    ext a b
    rw [mul_diagonal, diagonal_mul]
    exact conj_entry r hr ht a b
  rw [← hconj, det_mul, det_mul, det_diagonal, det_diagonal]
  have h1 : (∏ a, t ^ hpot r a) * (∏ a, t ^ (-hpot r a)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun a _ => by rw [← zpow_add₀ ht, add_neg_cancel, zpow_zero]
  symm
  calc (∏ a, t ^ hpot r a) * (Mr r t).det * (∏ a, t ^ (-hpot r a))
      = ((∏ a, t ^ hpot r a) * (∏ a, t ^ (-hpot r a))) * (Mr r t).det := by ring
    _ = (Mr r t).det := by rw [h1, one_mul]

/-- **The Coxeter polynomial of every `E₁₀` quiver is Lehmer's polynomial** (as functions on `t ≠ 0`). -/
theorem coxPoly_eval_of_isE10 {B : Mat n} (hskew : IsSkew B) (hE : IsE10 B) {t : ℝ} (ht : t ≠ 0) :
    (coxPoly ℝ B).eval t = lehmerPoly t := by
  obtain ⟨e, he⟩ := hE
  rw [← coxPoly_upperize, eval_coxPoly_eq_det (upperize_skew hskew) (upperize_upper B),
    det_amat_eq_Mr hskew e he, det_Mr e e.injective ht,
    ← coxPoly_Qref_eval, ← coxPoly_upperize, eval_coxPoly_eq_det (upperize_skew Qref_skew) (upperize_upper Qref),
    det_amat_eq_Mr Qref_skew (Equiv.refl _) (fun a b => cartan_Qref a b)]
  rfl

/-! ### Connectivity and the spectral radius -/

lemma upperize_ne_zero {B : Mat n} {i j : Fin n} (hij : i ≠ j) (h : B i j ≠ 0) : upperize B i j ≠ 0 := by
  simp only [upperize]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [if_pos hlt]; exact abs_ne_zero.2 h
  · rw [if_neg (not_lt.2 hgt.le), if_pos hgt]; exact neg_ne_zero.2 (abs_ne_zero.2 h)

lemma isConnected_of_isE10 {B : Mat n} (hE : IsE10 B) : IsConnected (upperize B) := by
  obtain ⟨e, he⟩ := hE
  have hstep : ∀ a b : Fin 10, B_T126 a b = -1 → Adj (upperize B) (e a) (e b) := fun a b hab => by
    have hne : a ≠ b := fun h => by subst h; rw [T126_diag] at hab; norm_num at hab
    have hc := he a b
    rw [hab] at hc
    refine upperize_ne_zero (e.injective.ne hne) fun h0 => ?_
    simp only [cartan, if_neg (e.injective.ne hne), h0, abs_zero, neg_zero] at hc
    norm_num at hc
  have h : ∀ a b : Fin 10, B_T126 a b = -1 → Relation.ReflTransGen (Adj (upperize B)) (e a) (e b) :=
    fun a b hab => Relation.ReflTransGen.single (hstep a b hab)
  have hpath : ∀ a : Fin 10, Relation.ReflTransGen (Adj (upperize B)) (e 0) (e a) ∧
      Relation.ReflTransGen (Adj (upperize B)) (e a) (e 0) := by
    intro a
    fin_cases a
    · exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    · exact ⟨h 0 1 (by decide), h 1 0 (by decide)⟩
    · exact ⟨h 0 2 (by decide), h 2 0 (by decide)⟩
    · exact ⟨(h 0 2 (by decide)).trans (h 2 3 (by decide)), (h 3 2 (by decide)).trans (h 2 0 (by decide))⟩
    · exact ⟨h 0 4 (by decide), h 4 0 (by decide)⟩
    · exact ⟨(h 0 4 (by decide)).trans (h 4 5 (by decide)), (h 5 4 (by decide)).trans (h 4 0 (by decide))⟩
    · exact ⟨((h 0 4 (by decide)).trans (h 4 5 (by decide))).trans (h 5 6 (by decide)),
        (h 6 5 (by decide)).trans ((h 5 4 (by decide)).trans (h 4 0 (by decide)))⟩
    · exact ⟨(((h 0 4 (by decide)).trans (h 4 5 (by decide))).trans (h 5 6 (by decide))).trans
          (h 6 7 (by decide)),
        (h 7 6 (by decide)).trans ((h 6 5 (by decide)).trans ((h 5 4 (by decide)).trans (h 4 0 (by decide))))⟩
    · exact ⟨((((h 0 4 (by decide)).trans (h 4 5 (by decide))).trans (h 5 6 (by decide))).trans
          (h 6 7 (by decide))).trans (h 7 8 (by decide)),
        (h 8 7 (by decide)).trans ((h 7 6 (by decide)).trans ((h 6 5 (by decide)).trans
          ((h 5 4 (by decide)).trans (h 4 0 (by decide)))))⟩
    · exact ⟨(((((h 0 4 (by decide)).trans (h 4 5 (by decide))).trans (h 5 6 (by decide))).trans
          (h 6 7 (by decide))).trans (h 7 8 (by decide))).trans (h 8 9 (by decide)),
        (h 9 8 (by decide)).trans ((h 8 7 (by decide)).trans ((h 7 6 (by decide)).trans ((h 6 5 (by decide)).trans
          ((h 5 4 (by decide)).trans (h 4 0 (by decide))))))⟩
  intro i j
  have hi := (hpath (e.symm i)).2
  have hj := (hpath (e.symm j)).1
  rw [Equiv.apply_symm_apply] at hi hj
  exact hi.trans hj

/-- **`E₁₀` attains Lehmer's number.** For `B` of type `E₁₀` (any orientation), `λ_L` is a root of the Coxeter
polynomial and every complex root has modulus at most `λ_L`. -/
theorem rho_eq_lehmer_of_isE10 {B : Mat n} (hskew : IsSkew B) (hE : IsE10 B) :
    (coxPoly ℝ B).IsRoot lehmer ∧ ∀ μ : ℂ, (coxPoly ℂ B).IsRoot μ → ‖μ‖ ≤ lehmer := by
  have hroot : (coxPoly ℝ B).IsRoot lehmer := by
    rw [Polynomial.IsRoot, coxPoly_eval_of_isE10 hskew hE lehmer_pos.ne', lehmerPoly_lehmer]
  refine ⟨hroot, fun μ hμ => ?_⟩
  set Q := upperize B
  have hskQ : IsSkew Q := upperize_skew hskew
  have hup : UpperLabelled Q := upperize_upper B
  have hEQ : IsE10 Q := by
    obtain ⟨e, he⟩ := hE
    exact ⟨e, fun a b => by rw [cartan_upperize]; exact he a b⟩
  have hwild : IsWild Q := by
    refine ⟨lehmer, ?_, ?_⟩
    · rw [coxPoly_upperize]; exact isRoot_complex_of_real hroot
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos lehmer_pos]; exact one_lt_lehmer
  obtain ⟨sd⟩ := spectralData_nonempty hskQ hup (isConnected_of_isE10 hE) hwild
  have hρ : sd.ρ = lehmer := by
    refine lehmer_unique sd.one_lt ?_
    have := sd.isRoot
    rwa [Polynomial.IsRoot, coxPoly_eval_of_isE10 hskQ hEQ (by linarith [sd.one_lt])] at this
  rw [← hρ]
  exact sd.maximal μ (by rw [coxPoly_upperize]; exact hμ)

/-- **McMullen's theorem for quivers, with the equality case.** For a connected skew-symmetric `B` with indefinite
Cartan form (any orientation, multiple arrows allowed), the Coxeter polynomial has a real root `≥ λ_L`
(`rho_ge_lehmer`), and all its roots have modulus `≤ λ_L` if and only if `B` is of type `E₁₀`. -/
theorem lehmer_attained_iff {B : Mat n} (hskew : IsSkew B) (hconn : IsConnected B)
    (hnot : ∃ v : Vec n, bil (cartan B) v v < 0) :
    (∀ μ : ℂ, (coxPoly ℂ B).IsRoot μ → ‖μ‖ ≤ lehmer) ↔ IsE10 B := by
  constructor
  · intro hle
    by_contra hne
    obtain ⟨r, hr, hroot⟩ := rho_gt_lehmer hskew hconn hnot hne
    have := hle r (isRoot_complex_of_real hroot)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [one_lt_lehmer])] at this
    linarith
  · exact fun hE => (rho_eq_lehmer_of_isE10 hskew hE).2

/-- **Spectral radius form of the equality case**: for a connected wild upper labelled quiver,
`ρ = λ_L` if and only if the quiver is of type `E₁₀` (and `ρ ≥ λ_L` always, `SpectralData.rho_ge_lehmer`). -/
theorem SpectralData.rho_eq_lehmer_iff {B : Mat n} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (sd : SpectralData B) : sd.ρ = lehmer ↔ IsE10 B := by
  rw [← lehmer_attained_iff hskew hconn (not_psd_of_spectralData hskew hup sd)]
  constructor
  · intro h μ hμ; rw [← h]; exact sd.maximal μ hμ
  · intro h
    refine le_antisymm ?_ (SpectralData.rho_ge_lehmer hskew hup sd)
    have := h sd.ρ (isRoot_complex_of_real sd.isRoot)
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [sd.one_lt])] at this

end McMullen

end QuiverMutation
