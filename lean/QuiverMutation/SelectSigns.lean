import QuiverMutation.SelectLambda
import QuiverMutation.SelectExists
import QuiverMutation.OracleData
import QuiverMutation.CertStage

/-!
# Exact Perron signs at an order, and the Perron-rule linear extension

At an order `o` of `B'` with transport data from an acyclic connected wild `B⁰`, the Perron vector of `o`
(the kernel of `X_O + ρ X_Oᵀ`, `PerronFlip.lean`) is computed from the input alone:
* `Φ_in = reflProd (U + Uᵀ)` for `U = U(B', o)` (`phiIn`) and the coefficients `B_k` of `adj(XI − Φ_in)`
  (`LinAlg.adjC`);
* a row `r` of `adj(ρI − Φ_in)` with a nonzero entry (`goodRow`, by exact zero tests);
* `z = U^{-T} λ` for that row `λ` (`zPoly`, integer polynomials in `ρ`, with `U⁻¹ = companionInv`);
* the signs of `z(ρ)` by the existing exact sign procedure `Exact.signOf` at `t = ρ` (`q = 1`) with the
  bracket `[0, rowS Φ_in]` (`sgnAt`; its hypotheses are `seed_oracle_inputs`).
`perronSign_spec`: `perronSign B' o d` is the sign vector of a nonzero Perron vector of `o` for `ρ`. Nothing
here is noncomputable.

`perronExt B' o₀ s` is a linear extension of the Perron-rule orientation (`o₀` with the arrows between vertices
of opposite sign reversed): Bellman–Ford (`Sel.bfIter`) on `1 ≤ Y_j − Y_i ≤ n` and `Sel.sortBy`.
`perronExt_sameOr`: if some order realizes that orientation, `perronExt` induces the same orientation.
-/

namespace QuiverMutation

namespace Sel

open Matrix

variable {n : ℕ}

/-! ### Exact signs of polynomials in `ρ` -/

/-- The Coxeter matrix `Φ_in = reflProd (U + Uᵀ)` of the order `o` of `B'`. -/
def phiIn (B' : Mat n) (o : Equiv.Perm (Fin n)) : Mat n :=
  reflProd (companionAt B' o + (companionAt B' o)ᵀ) simple

/-- **The exact sign of `G(ρ)`** for an integer coefficient list `G`, where `ρ` is the spectral radius read
off the integer matrix `A = Φ_in`: `Exact.signOf` with `q = 1`, `S = rowS A` and the bracket `[0, S]`. -/
def sgnAt (A : Mat n) (G : List ℤ) : SignType :=
  Exact.signOf (LinAlg.berk n A) n 1 (rowS A : ℚ) 0 (rowS A : ℚ) (1 * n - 1) G

/-- `sgnAt` is exact at a transported order. -/
theorem sgnAt_spec {B0 : Mat n} (sd : SpectralData B0) {L U : Mat n}
    (hgram : Lᵀ * companion B0 * L = U) (hU : IsUnitri U)
    (hcox : coxeter B0 * L = L * reflProd (U + Uᵀ) simple) (G : List ℤ) :
    sgnAt (reflProd (U + Uᵀ) simple) G = SignType.sign (LP.eval sd.ρ G) := by
  obtain ⟨hmon, hdeg, hρ, hdom, ⟨w, hw0, hw⟩, hS1, hc, ht⟩ :=
    seed_oracle_inputs sd hgram hU hcox (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hρ0 : 0 < sd.ρ := by linarith [sd.one_lt]
  exact Exact.signOf_spec one_pos hmon hdeg hρ hdom hρ0 (pow_one _) _ hw0 hw hS1 hc le_rfl
    (by push_cast; exact hρ0.le) ht le_rfl G (M := 0) (by rw [pow_zero, one_mul])

/-! ### The Perron vector at an order -/

/-- The coefficient list of the entry `(r, a)` of `adj(XI − Φ)` from the coefficients `Bs`. -/
def adjEntry (Bs : List (Mat n)) (r a : Fin n) : List ℤ :=
  Exact.sumL (fun k => Exact.mono k ((Bs.getD k 0) r a)) Bs.length

/-- The coefficient list of `z_i = (X⁻ᵀ λ)_i` for the row `λ = adj(XI − Φ)_{r ·}` and `X⁻¹ = Ci`. -/
def zPoly (Bs : List (Mat n)) (Ci : Mat n) (r i : Fin n) : List ℤ :=
  Exact.sumL (fun k => Exact.mono k (∑ a, Ci a i * (Bs.getD k 0) r a)) Bs.length

lemma eval_adjEntry (A : Mat n) (μ : ℝ) (r a : Fin n) :
    LP.eval μ (adjEntry (LinAlg.adjC n A).val r a) = adjugate (scalar (Fin n) μ - toReal A) r a := by
  rw [adjugate_scalar_sub_eq, adjEntry, Exact.eval_sumL]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Exact.eval_mono]; rfl

lemma eval_zPoly (A Ci : Mat n) (μ : ℝ) (r i : Fin n) :
    LP.eval μ (zPoly (LinAlg.adjC n A).val Ci r i) =
      ∑ a, (Ci a i : ℝ) * adjugate (scalar (Fin n) μ - toReal A) r a := by
  simp_rw [adjugate_scalar_sub_eq, Finset.mul_sum]
  rw [zPoly, Exact.eval_sumL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Exact.eval_mono]
  simp only [algebraMap_int_eq, eq_intCast]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The first row of `adj(ρI − A)` with a nonzero entry (exact zero tests; `d` if there is none). -/
def goodRow (A : Mat n) (d : Fin n) : Fin n :=
  ((List.finRange n).find? fun r =>
    (List.finRange n).any fun a => sgnAt A (adjEntry (LinAlg.adjC n A).val r a) != 0).getD d

/-- **The exact Perron signs at the order `o`** (`d` is a default vertex). -/
def perronSign (B' : Mat n) (o : Equiv.Perm (Fin n)) (d : Fin n) (x : Fin n) : SignType :=
  sgnAt (phiIn B' o) (zPoly (LinAlg.adjC n (phiIn B' o)).val (companionInv (relabel o B'))
    (goodRow (phiIn B' o) d) (o.symm x))

/-- **`perronSign` is the sign vector of a nonzero Perron vector** of `o` for `ρ`, at any order with transport
data from an acyclic connected wild `B⁰`. -/
theorem perronSign_spec {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (hconn : IsConnected B0) (hwild : IsWild B0) (sd : SpectralData B0) {B' : Mat n}
    {o : Equiv.Perm (Fin n)} {L : Mat n} (hL : IsTransport B0 (companionAt B' o) L) (d : Fin n) :
    ∃ z : Fin n → ℝ, IsPerronVec B' o sd.ρ z ∧ z ≠ 0 ∧ ∀ x, perronSign B' o d x = SignType.sign (z x) := by
  set U := companionAt B' o with hUdef
  have hU : IsUnitri U := companion_isUnitri _
  set c := reflProd (U + Uᵀ) simple with hcdef
  have hcox : coxeter B0 * L = L * c := by
    have := coxeter_conj_of_gram (companion_isUnitri B0) hU hL.1
    show reflProd (cartan B0) simple * _ = _
    rwa [cartan_eq_companion_add hskew hup]
  have hphi : phiIn B' o = c := rfl
  have hsgn := sgnAt_spec sd hL.1 hU hcox
  set M := scalar (Fin n) sd.ρ - toReal c
  -- the row
  obtain ⟨⟨rp, ap, hap⟩, -⟩ := exists_nonzero_rows hskew hup hconn hwild sd hL.1 hU hcox
  set r := goodRow c d with hrdef
  have hr : ∃ a, adjugate M r a ≠ 0 := by
    have hfind : ((List.finRange n).find? fun r =>
        (List.finRange n).any fun a => sgnAt c (adjEntry (LinAlg.adjC n c).val r a) != 0).isSome := by
      rw [List.find?_isSome]
      refine ⟨rp, List.mem_finRange _, ?_⟩
      rw [List.any_eq_true]
      refine ⟨ap, List.mem_finRange _, ?_⟩
      rw [hsgn, eval_adjEntry, bne_iff_ne, ne_eq, sign_eq_zero_iff]
      exact hap
    obtain ⟨r', hr'⟩ := Option.isSome_iff_exists.1 hfind
    have hrr : r = r' := by rw [hrdef, goodRow, hr']; rfl
    have hp := List.find?_some hr'
    rw [List.any_eq_true] at hp
    obtain ⟨a, -, ha⟩ := hp
    rw [hsgn, eval_adjEntry, bne_iff_ne, ne_eq, sign_eq_zero_iff] at ha
    exact ⟨a, hrr ▸ ha⟩
  -- the left eigenvector `λ` and `z = U⁻ᵀ λ`
  set lam : Fin n → ℝ := fun a => adjugate M r a
  obtain ⟨-, -, -, -, ⟨w, hw0, hw⟩, -⟩ :=
    seed_oracle_inputs sd hL.1 hU hcox (q := 1) one_pos (t := sd.ρ) (pow_one _)
  have hdet : M.det = 0 := CertStage.det_eq_zero_of_eig hw hw0
  have heig : ∀ v : Fin n → ℝ, lam ⬝ᵥ (toReal c *ᵥ v) = sd.ρ * (lam ⬝ᵥ v) :=
    fun v => CertStage.adj_row_eig hdet r v
  set Ci := companionInv (relabel o B')
  have hCi : Ci * U = 1 := companionInv_mul _
  set zp : Fin n → ℝ := (toReal Ci)ᵀ *ᵥ lam
  have hUz : (toReal U)ᵀ *ᵥ zp = lam := by
    rw [mulVec_mulVec, ← transpose_mul, ← toReal_mul, hCi]
    simp [toReal]
  have hz : ∀ v : Fin n → ℝ, chiR U zp v = lam ⬝ᵥ v := by
    intro v
    simp only [chiR]
    rw [dotProduct_mulVec, ← mulVec_transpose, hUz]
  have hP := isPerronVec_of_chi heig hz
  refine ⟨fun x => zp (o.symm x), hP, ?_, fun x => ?_⟩
  · intro h0
    obtain ⟨a, ha⟩ := hr
    apply ha
    have hzp : zp = 0 := by
      funext i
      have := congrFun h0 (o i)
      simpa using this
    have : lam = 0 := by rw [← hUz, hzp, mulVec_zero]
    exact congrFun this a
  · show sgnAt c _ = _
    rw [hsgn, eval_zPoly]
    congr 1

/-! ### A linear extension of the Perron-rule orientation -/

/-- The Perron-rule orientation from `o₀` and signs `s`: `i` comes before `j` iff `o₀` puts `i` first and the
signs agree, or `o₀` puts `j` first and the signs differ. -/
def before (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) (i j : Fin n) : Prop :=
  (opos o0 i < opos o0 j ↔ s i = s j)

instance (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) (i j : Fin n) : Decidable (before o0 s i j) := by
  unfold before; infer_instance

lemma before_swap {o0 : Equiv.Perm (Fin n)} {s : Fin n → SignType} {i j : Fin n} (hij : i ≠ j) :
    before o0 s j i ↔ ¬ before o0 s i j := by
  have hne : opos o0 i ≠ opos o0 j := fun h => hij (opos_injective o0 h)
  unfold before
  have e1 : opos o0 j < opos o0 i ↔ ¬ opos o0 i < opos o0 j := by omega
  rw [e1, eq_comm]
  tauto

/-- The weights `Y_j ≤ Y_i + n` (`i` before `j`), `Y_j ≤ Y_i − 1` (`j` before `i`). -/
def extW (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) (i j : Fin n) : ℤ :=
  if before o0 s i j then n else -1

/-- **A linear extension of the Perron-rule orientation** (computable). -/
def perronExt (B' : Mat n) (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType) : Equiv.Perm (Fin n) :=
  sortBy (bfIter B' (extW o0 s) (n * n) 0)

/-- **Every order realizing the Perron-rule orientation induces the same orientation as `perronExt`.** -/
theorem perronExt_sameOr {B' : Mat n} (hB' : IsSkew B') (o0 : Equiv.Perm (Fin n)) (s : Fin n → SignType)
    {o : Equiv.Perm (Fin n)} (ho : ∀ v w, B' v w ≠ 0 → (opos o v < opos o w ↔ before o0 s v w)) :
    SameOr B' o (perronExt B' o0 s) := by
  set w := extW o0 s
  set Ys : Fin n → ℤ := fun v => (opos o v : ℤ) - n
  have hfeas : ∀ i j, B' i j ≠ 0 → Ys j ≤ Ys i + w i j := by
    intro i j hij
    have hne : opos o i ≠ opos o j := fun h => ne_of_joined hB' hij (opos_injective o h)
    have hi := opos_lt o i; have hj := opos_lt o j
    simp only [Ys, w, extW]
    split_ifs with hb
    · have := (ho i j hij).2 hb; omega
    · have : ¬ opos o i < opos o j := fun h => hb ((ho i j hij).1 h)
      omega
  have hle : ∀ j, Ys j ≤ (0 : Fin n → ℤ) j := fun j => by
    have := opos_lt o j; simp only [Ys, Pi.zero_apply]; omega
  have hsum : ∑ j, ((0 : Fin n → ℤ) j - Ys j) ≤ ((n * n : ℕ) : ℤ) := by
    calc ∑ j, ((0 : Fin n → ℤ) j - Ys j) ≤ ∑ _j : Fin n, (n : ℤ) :=
          Finset.sum_le_sum fun j _ => by simp only [Ys, Pi.zero_apply]; omega
      _ = ((n * n : ℕ) : ℤ) := by simp
  have hbf := bfIter_feasible B' w hfeas (n * n) 0 hle hsum
  set Yb := bfIter B' w (n * n) 0
  have hlt : ∀ v u, B' v u ≠ 0 → before o0 s v u → opos (perronExt B' o0 s) v < opos (perronExt B' o0 s) u := by
    intro v u hvu hb
    have huv : B' u v ≠ 0 := by rw [hB']; exact neg_ne_zero.2 hvu
    have hnb : ¬ before o0 s u v := (before_swap (ne_of_joined hB' hvu).symm).1 hb
    have := hbf u v huv
    simp only [w, extW, if_neg hnb] at this
    exact opos_sortBy_lt (show Yb v < Yb u by omega)
  intro v u hvu
  have hne := ne_of_joined hB' hvu
  have huv : B' u v ≠ 0 := by rw [hB']; exact neg_ne_zero.2 hvu
  rw [ho v u hvu]
  constructor
  · exact hlt v u hvu
  · intro h
    by_contra hb
    have := hlt u v huv ((before_swap hne).2 hb)
    omega

end Sel

end QuiverMutation
