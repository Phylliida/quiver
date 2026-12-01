import QuiverMutation.Lin28.LocalPE
import QuiverMutation.Lin28.LocalDihedral

/-!
# Log 28, local layer with the inputs (I1)–(I3) discharged

The local lemmas of `Local.lean` and `LocalHeights.lean` take the geometric inputs as hypotheses: dominance (I1)
as `μ_p h(x) ≤ h(y)`, the PE bound (I2) as `P_K < 2310`, the imaginary direction (I3) as `P_K(v) ≤ μ_q P_K(u)` or
`P_K(δ) ≤ 0`. Here they are restated in the Accel setting only (`B` skew, a target chamber `w₀` with
`PosSys B φ = WPos B w₀`), with the pattern realized by target-positive roots (`PatRoots`):
* (I1) `dominance_height` (`LocalDihedral.lean`, already unconditional) gives `sign_reversal_height_wired` and
  `same_bin_pairing_wired`;
* (I2) `pe_bound` (`LocalPE.lean`) gives `PK_lt_wired` and `phase_reset_contraction_wired`;
* (I3) `imaginary_direction` with (I2) gives `imaginary_direction_wired`, hence `FK_sign_reversal_wired`
  (`q = p² − 2`) and `FK_compression_short_wired` (`q = 2`).
The pairings of a root `y` with the pattern are `pairs B σ y i = ⟨y, σ_i⟩`, and `P_K(y) = PK K v (pairs B σ y)`.
-/

namespace QuiverMutation.Lin28

open Matrix

variable {n : ℕ} {κ : Type*}

/-- The pattern `K` is realized by target-positive roots `σ_i` whose Gram matrix is `G` on `K`. -/
structure PatRoots (B : Mat n) (φ : Fin n → ℝ) (σ : κ → Vec n) (G : Matrix κ κ ℤ) (K : Finset κ) : Prop where
  pos : ∀ i ∈ K, σ i ∈ PosSys B φ
  gram : ∀ i ∈ K, ∀ j ∈ K, G i j = bil (cartan B) (σ i) (σ j)

lemma one_le_muP {p : ℝ} (hp : 2 ≤ p) : 1 ≤ muP p := by
  unfold muP; have := Real.sqrt_nonneg (p ^ 2 - 4); linarith

lemma muP_two : muP ((2 : ℤ) : ℝ) = 1 := by norm_num [muP]

lemma bil_sub_left (S : Mat n) (a b c : Vec n) : bil S (a - b) c = bil S a c - bil S b c := by
  simp [bil, sub_dotProduct]

section Wired

variable {B : Mat n} (hB : IsSkew B) {φ : Fin n → ℝ} {w0 : Mat n} (hw0 : IsW (cartan B) w0)
  (hP : PosSys B φ = WPos B w0)

/-! ### (I1) dominance -/

include hB hw0 hP in
/-- **§1 Sign reversal**, (I1) discharged: `p h(x) − h(y) < h(y)/4` for `p = ⟨y, x⟩ ≥ 3`, `h(x) < h(y)`. -/
theorem sign_reversal_height_wired {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hp : 3 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y) :
    (bil (cartan B) y x : ℝ) * ev φ x - ev φ y < ev φ y / 4 :=
  sign_reversal_height (by exact_mod_cast hp) hx.2 (dominance_height hB hw0 hP hx hy hne (by omega) hxy)

include hB hw0 hP in
/-- **§1 Pairings inside one bin are `1` or `2`**, (I1) discharged: `⟨y, x⟩ ≥ 3`, `h(x) < h(y)` give
`h(y) > 2h(x)`. -/
theorem same_bin_pairing_wired {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hp : 3 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y) : 2 * ev φ x < ev φ y :=
  same_bin_pairing (by exact_mod_cast hp) hx.2 (dominance_height hB hw0 hP hx hy hne (by omega) hxy)

/-! ### (I2) the PE bound -/

include hB hw0 hP in
/-- **§3 `P_K < 2310`**, (I2) discharged: for pairings `p` of a root `y ∈ P` with `h(y) ≥ max_K h(σ_i)`. -/
theorem PK_lt_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} (hPat : PatOK G K v)
    (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {p : κ → ℤ} {y : Vec n} (hy : y ∈ PosSys B φ)
    (htall : ∀ i ∈ K, ev φ (σ i) ≤ ev φ y) (hp : ∀ i ∈ K, p i = bil (cartan B) y (σ i)) :
    PK K v p < 2310 := by
  have h := PK_lt_of_tall hB hw0 hP hPat hR.pos hR.gram hK hy htall
  have e : PK K v p = PK K v (pairs B σ y) :=
    Finset.sum_congr rfl fun i hi => by rw [hp i hi]; rfl
  rwa [e]

include hB hw0 hP in
/-- **§3 The contraction for a phase**, (I2) discharged: a run on `[s, e)` in which every node of `K` fires,
ending at the pairings of a root `y ∈ P` with `h(y) ≥ max_K h(σ_i)`, lowers `F_K` by at least `1/7200`. -/
theorem phase_reset_contraction_wired [Fintype κ] [DecidableEq κ] {σ : κ → Vec n} {G : Matrix κ κ ℤ}
    {K : Finset κ} {v : κ → ℤ} {p : ℕ → κ → ℤ} {jj : ℕ → Option κ} {aa : ℕ → ℤ} {s e : ℕ} (hPat : PatOK G K v)
    (hR : PatRoots B φ σ G K) (hr : KRun G K p jj aa s e)
    (hfire : ∀ i ∈ K, ∃ t, s ≤ t ∧ t < e ∧ jj t = some i) (hK : K.Nonempty) {y : Vec n}
    (hy : y ∈ PosSys B φ) (htall : ∀ i ∈ K, ev φ (σ i) ≤ ev φ y)
    (hpe : ∀ i ∈ K, p e i = bil (cartan B) y (σ i)) :
    1 / 7200 ≤ FK (PK K v (p s)) - FK (PK K v (p e)) :=
  phase_reset_contraction hPat hr hfire hK (PK_lt_wired hB hw0 hP hPat hR hK hy htall hpe)

/-! ### (I3) the imaginary direction -/

include hB hw0 hP in
/-- **§5.2 The imaginary-direction comparison**, (I2) and (I3) discharged: for `x, y ∈ P`, `x ≠ y`,
`α = ⟨y, x⟩ ≥ 2`, `h(x) < h(y)`: `P_K(y) ≤ μ_α P_K(x)`, i.e. `⟨y − μ_α x, z_K⟩ ≤ 0`. -/
theorem imaginary_direction_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ} {M : ℤ}
    (hR : PatRoots B φ σ G K) (hoff : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → G i j ≤ 0) (hW : UGCharge.Witness G K v M)
    (hK : K.Nonempty) {x y : Vec n} (hx : x ∈ PosSys B φ) (hy : y ∈ PosSys B φ) (hne : x ≠ y)
    (hα : 2 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y) :
    (PK K v (pairs B σ y) : ℝ) ≤ muP (bil (cartan B) y x) * PK K v (pairs B σ x) := by
  have h := imaginary_direction hB hw0 hP (generic_of_chamber hB hw0 hP) hx hy hne hα hxy
    (z := zK K v σ) (H := ev φ (zK K v σ)) fun ρ hρ => pe_bound hB hw0 hP hR.pos hR.gram hoff hW hK hρ.1
  rw [PK_pairs, PK_pairs]
  linarith

include hB hw0 hP in
/-- **§5.3 Sign reversal**, (I1)–(I3) discharged: replacing `y` by the target-positive root `y' = px − y`
(`p = ⟨y, x⟩ ≥ 3`, `h(x) < h(y)`) raises `F_K` by at most `12`. -/
theorem FK_sign_reversal_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {x y : Vec n} (hx : x ∈ PosSys B φ)
    (hy : y ∈ PosSys B φ) (hne : x ≠ y) (hp : 3 ≤ bil (cartan B) y x) (hxy : ev φ x < ev φ y)
    (hy' : 0 < ev φ (bil (cartan B) y x • x - y)) :
    FK (PK K v (pairs B σ (bil (cartan B) y x • x - y))) - FK (PK K v (pairs B σ y)) ≤ 12 := by
  have hS := isCartanLike_cartan hB
  have hroot : IsRealRoot (cartan B) (bil (cartan B) y x • x - y) := by
    have h1 := ((hx.1.reflMat_isW hS).isRealRoot hy.1).neg hS
    rwa [reflMat_mulVec, bil_comm hS x y, neg_sub] at h1
  have hy'P : bil (cartan B) y x • x - y ∈ PosSys B φ := ⟨hroot, hy'⟩
  have hev : ev φ (bil (cartan B) y x • x - y) = bil (cartan B) y x * ev φ x - ev φ y := by
    rw [sub_eq_add_neg, ev_add, ev_neg, ev_smul]; ring
  have hsr := sign_reversal_height_wired hB hw0 hP hx hy hne hp hxy
  have hlt : ev φ (bil (cartan B) y x • x - y) < ev φ y := by
    rw [hev]; have := hy.2; linarith
  have hne' : bil (cartan B) y x • x - y ≠ y := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have hq : bil (cartan B) y (bil (cartan B) y x • x - y) =
      bil (cartan B) y x * bil (cartan B) y x - 2 := by
    have h2 := hy.1.bil_self hS
    unfold bil at h2 ⊢
    simp only [mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [h2]
  have hq2 : 2 ≤ bil (cartan B) y (bil (cartan B) y x • x - y) := by rw [hq]; nlinarith
  have hid := imaginary_direction_wired hB hw0 hP hR hPat.off hPat.wit hK hy'P hy hne' hq2 hlt
  exact FK_sign_reversal (one_le_muP (by exact_mod_cast hq2)) hid

include hB hw0 hP in
/-- **§5.4 Compression, the short position**, (I2) and (I3) discharged: for `x, y ∈ P` with `⟨y, x⟩ = 2`,
`h(x) < h(y)` and `k ≥ 0`, the root `a = x − k(y − x)` has `F_K(a) ≤ F_K(x)`. -/
theorem FK_compression_short_wired {σ : κ → Vec n} {G : Matrix κ κ ℤ} {K : Finset κ} {v : κ → ℤ}
    (hPat : PatOK G K v) (hR : PatRoots B φ σ G K) (hK : K.Nonempty) {x y : Vec n} (hx : x ∈ PosSys B φ)
    (hy : y ∈ PosSys B φ) (hne : x ≠ y) (h2 : bil (cartan B) y x = 2) (hxy : ev φ x < ev φ y) {k : ℤ}
    (hk : 0 ≤ k) : FK (PK K v (pairs B σ (x - k • (y - x)))) ≤ FK (PK K v (pairs B σ x)) := by
  have hid := imaginary_direction_wired hB hw0 hP hR hPat.off hPat.wit hK hx hy hne (by omega) hxy
  rw [h2, muP_two, one_mul, PK_pairs, PK_pairs] at hid
  have hd : bil (cartan B) (y - x) (zK K v σ) ≤ 0 := by
    rw [bil_sub_left]
    have : (bil (cartan B) y (zK K v σ) : ℝ) ≤ bil (cartan B) x (zK K v σ) := hid
    have : bil (cartan B) y (zK K v σ) ≤ bil (cartan B) x (zK K v σ) := by exact_mod_cast this
    omega
  rw [PK_pairs, PK_pairs, bil_sub_smul_left]
  exact FK_compression_short hk hd

end Wired

end QuiverMutation.Lin28
