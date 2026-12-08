import QuiverMutation.Laurent.Main

/-!
# The coefficient-free specialisation `y = 1` (Laurent phenomenon, part 8)

The **coefficient-free** cluster pattern at `B⁰` (no frozen variables) has seeds `(B, x)` with
`B = mutateSeq ks B⁰` and exchange relation

  `x_k x'_k = ∏_i x_i^{[b_ik]₊} + ∏_i x_i^{[−b_ik]₊}`,

starting from `(B⁰, (x_1, …, x_n))`. We realise it inside `Amb n = ℚ(x, y)` as the `CSeed` pattern
from `((B⁰; 0), x)` (`cfClusOf`): with bottom half `C = 0` the exchange binomial `CSeed.exch` has no
`y` (`cfClusOf_append_singleton_x`). We show:

* `cf_specialise`: every coefficient-free cluster variable is the image under `y ↦ 1` (`rho`) of
  the corresponding principal-coefficient cluster variable (viewed in `ℤ[x^{±1}; y]`, which is
  legitimate by the Laurent phenomenon `laurent_phenomenon`);
* `cf_laurent_phenomenon`: every coefficient-free cluster variable lies in
  `ℤ[x_1^{±1}, …, x_n^{±1}]` (`laurentRingX n`) — the Laurent phenomenon of [FZ I, Thm 3.1] with
  trivial coefficients.

The nonvanishing needed to divide by the specialised cluster variables comes from the augmentation
`x, y ↦ 1`, which is positive on all cluster variables.

[FZ I] S. Fomin, A. Zelevinsky, *Cluster algebras I*, arXiv:math/0104151, Thm 3.1.
-/

namespace QuiverMutation.Laurent

open QuiverMutation QuiverMutation.FK AddMonoidAlgebra

variable {n : ℕ}

/-! ### The coefficient-free pattern -/

/-- The seed of the coefficient-free pattern at `B⁰` reached along `ks`: the `CSeed` pattern from
`((B⁰; 0), (x_1, …, x_n))` (all coefficient exponents zero). -/
noncomputable def cfClusOf (B0 : Mat n) (ks : List (Fin n)) : CSeed n :=
  ks.foldl (fun t k => t.mutate k) ⟨⟨B0, 0⟩, xinit⟩

/-- The cluster variables of the coefficient-free cluster algebra at `B⁰`. -/
def IsCFClusterVar (B0 : Mat n) (z : Amb n) : Prop :=
  ∃ (ks : List (Fin n)) (l : Fin n), z = (cfClusOf B0 ks).x l

lemma cfClusOf_append_singleton (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    cfClusOf B0 (ks ++ [k]) = (cfClusOf B0 ks).mutate k := by
  simp [cfClusOf, List.foldl_append]

lemma seed_mutate_C_zero {s : Seed n} (h : s.C = 0) (k : Fin n) : (s.mutate k).C = 0 := by
  ext r t
  simp [Seed.mutate, h, pos]

lemma foldl_C_zero : ∀ (ks : List (Fin n)) (t : Seed n), t.C = 0 →
    (ks.foldl (fun t k => t.mutate k) t).C = 0
  | [], _, h => h
  | k :: ks, _, h => foldl_C_zero ks _ (seed_mutate_C_zero h k)

lemma cfClusOf_B (B0 : Mat n) (ks : List (Fin n)) : (cfClusOf B0 ks).s.B = mutateSeq ks B0 := by
  rw [cfClusOf, foldl_cseed_s, foldl_seed_B]

lemma cfClusOf_C (B0 : Mat n) (ks : List (Fin n)) : (cfClusOf B0 ks).s.C = 0 := by
  rw [cfClusOf, foldl_cseed_s]; exact foldl_C_zero ks _ rfl

/-- The coefficient-free exchange relation:
`x_k(ks ++ [k]) = (∏ x_i^{[b_ik]₊} + ∏ x_i^{[−b_ik]₊}) / x_k` with `B = mutateSeq ks B⁰`. -/
theorem cfClusOf_append_singleton_x (B0 : Mat n) (ks : List (Fin n)) (k : Fin n) :
    (cfClusOf B0 (ks ++ [k])).x = Function.update (cfClusOf B0 ks).x k
      ((∏ i, (cfClusOf B0 ks).x i ^ pos (mutateSeq ks B0 i k) +
        ∏ i, (cfClusOf B0 ks).x i ^ pos (-mutateSeq ks B0 i k)) / (cfClusOf B0 ks).x k) := by
  rw [cfClusOf_append_singleton]
  simp only [CSeed.mutate, CSeed.exch, cfClusOf_B, cfClusOf_C, Matrix.zero_apply, neg_zero]
  have h0 : (fun _ : Fin n => pos 0) = (0 : Fin n → ℤ) := by funext j; simp [pos]
  rw [h0, ymon_zero, one_mul, one_mul]

/-! ### `ℤ[x^{±1}]` and the specialisation `y ↦ 1` -/

/-- `ℤ[x_1^{±1}, …, x_n^{±1}]`. -/
abbrev XZ (n : ℕ) := AddMonoidAlgebra ℤ (Fin n → ℤ)

/-- `a ↦ (a, 0)`. -/
def xincl : (Fin n → ℤ) →+ PExp n := AddMonoidHom.inl _ _

/-- The embedding `ℤ[x^{±1}] → ℚ(x, y)`. -/
noncomputable def iX : XZ n →+* Amb n := iS.comp (mapDomainRingHom ℤ xincl)

/-- **The subring `ℤ[x_1^{±1}, …, x_n^{±1}]` of `ℚ(x, y)`.** -/
noncomputable def laurentRingX (n : ℕ) : Subring (Amb n) := (iX (n := n)).range

/-- The specialisation `y ↦ 1`: `x^a y^h ↦ x^a`. -/
noncomputable def rho : SZ n →+* XZ n := mapDomainRingHom ℤ (AddMonoidHom.fst _ _)

/-- The augmentation `x ↦ 1` of `ℤ[x^{±1}]`. -/
noncomputable def augX : XZ n →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (Fin n → ℤ) 1).toRingHom

lemma rho_single (e : PExp n) (c : ℤ) : rho (single e c) = single e.1 c := by
  simp [rho]

lemma augX_single (a : Fin n → ℤ) (c : ℤ) : augX (single a c) = c := by
  simp [augX, AddMonoidAlgebra.lift_single]

lemma augX_rho (g : SZ n) : augX (rho g) = aug g := by
  induction g using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single e c => rw [rho_single, augX_single, aug_single]

lemma rho_yS (α : Fin n → ℕ) : rho (yS α) = 1 := by
  rw [yS, tsz, rho_single]; rfl

lemma aug_yS (α : Fin n → ℕ) : aug (yS α) = 1 := by
  rw [yS, tsz, aug_single]

lemma iX_ne_zero_of_aug {g : SZ n} (h : aug g ≠ 0) : iX (rho g) ≠ 0 := by
  intro h0
  have hinj : Function.Injective (iX (n := n)) := fun a b h =>
    mapDomain_injective (f := (xincl (n := n))) (fun a b hab => congrArg Prod.fst hab)
      (iS_injective h)
  have : rho g = 0 := hinj (by rw [map_zero]; exact h0)
  apply h
  rw [← augX_rho, this, map_zero]

lemma iX_single (a : Fin n → ℤ) (c : ℤ) : iX (single a c) = iS (single (a, 0) c) := by
  simp [iX, xincl]

/-! ### The comparison -/

/-- The exchange numerator of a seed whose cluster comes from `ℤ[x^{±1}; y]`, computed in `SZ`. -/
noncomputable def exchSZ (s : Seed n) (g : Fin n → SZ n) (k : Fin n) : SZ n :=
  yS (fun j => (pos (s.C j k)).toNat) * ∏ i, g i ^ (pos (s.B i k)).toNat +
    yS (fun j => (pos (-s.C j k)).toNat) * ∏ i, g i ^ (pos (-s.B i k)).toNat

lemma zpow_pos_eq (w : Amb n) (z : ℤ) : w ^ pos z = w ^ (pos z).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (by unfold pos; omega)]

lemma ymon_pos_eq (c : Fin n → ℤ) :
    ymon (fun j => pos (c j)) = iS (yS (fun j => (pos (c j)).toNat)) := by
  rw [iS_yS]; congr 1; funext j; rw [Int.toNat_of_nonneg (by unfold pos; omega)]

lemma iS_exchSZ (t : CSeed n) (g : Fin n → SZ n) (hg : ∀ i, iS (g i) = t.x i) (k : Fin n) :
    iS (exchSZ t.s g k) = t.exch k := by
  simp only [exchSZ, CSeed.exch, map_add, map_mul, map_prod, map_pow, hg]
  rw [ymon_pos_eq, ymon_pos_eq (fun j => -t.s.C j k)]
  simp only [zpow_pos_eq]

/-- **The coefficient-free cluster variables are the principal-coefficient cluster variables at
`y = 1`**: for every seed `ks` and `l` there is `g ∈ ℤ[x^{±1}; y]` representing the principal
cluster variable `x_{l;ks}` whose specialisation `rho g` (`y ↦ 1`) represents the coefficient-free
cluster variable; moreover the augmentation of `g` is positive. -/
theorem cf_specialise {B0 : Mat n} (hB0 : IsSkew B0) (ks : List (Fin n)) (l : Fin n) :
    ∃ g : SZ n, iS g = (clusOf B0 ks).x l ∧ iX (rho g) = (cfClusOf B0 ks).x l ∧ 0 < aug g := by
  induction ks using List.reverseRecOn generalizing l with
  | nil =>
    refine ⟨tsz (Pi.single l 1, 0), ?_, ?_, ?_⟩
    · rw [iS_tsz]; rfl
    · rw [tsz, rho_single, iX_single]
      show iS (tsz _) = _
      rw [iS_tsz]; rfl
    · rw [tsz, aug_single]; exact one_pos
  | append_singleton ks k ih =>
    choose g hg1 hg2 hg3 using ih
    by_cases hl : l = k
    · subst hl
      obtain ⟨g', hg'⟩ := laurent_phenomenon hB0 ⟨ks ++ [l], l, rfl⟩
      have hx0 : (clusOf B0 ks).x l ≠ 0 := clusOf_x_ne_zero hB0 ks l
      set s := seedOf B0 ks
      have hs : (clusOf B0 ks).s = s := clusOf_s B0 ks
      -- `g' g_l = E` in `SZ`
      have key : g' * g l = exchSZ s g l := by
        apply iS_injective
        rw [map_mul, hg', hg1, ← hs, iS_exchSZ _ g hg1, clusOf_append_singleton]
        simp only [CSeed.mutate, Function.update_self]
        field_simp
      have haug : 0 < aug g' := by
        have h1 := congrArg aug key
        have hE : 0 < aug (exchSZ s g l) := by
          simp only [exchSZ, map_add, map_mul, map_prod, map_pow, aug_yS, one_mul]
          have : ∀ m : Fin n → ℕ, 0 < ∏ i, aug (g i) ^ m i := fun m =>
            Finset.prod_pos fun i _ => pow_pos (hg3 i) _
          exact add_pos (this _) (this _)
        rw [map_mul] at h1
        have := hg3 l
        nlinarith
      refine ⟨g', hg', ?_, haug⟩
      have h2 := congrArg (fun F => iX (rho F)) key
      simp only [map_mul] at h2
      have hcf0 : iX (rho (g l)) ≠ 0 := iX_ne_zero_of_aug (hg3 l).ne'
      rw [cfClusOf_append_singleton_x, Function.update_self, ← hg2 l, eq_div_iff hcf0, h2]
      simp only [exchSZ, map_add, map_mul, map_prod, map_pow, rho_yS, one_mul, hg2, zpow_pos_eq,
        seedOf_B, s]
    · refine ⟨g l, ?_, ?_, hg3 l⟩
      · rw [hg1, clusOf_append_singleton]
        simp only [CSeed.mutate, Function.update_of_ne hl]
      · rw [hg2, cfClusOf_append_singleton]
        simp only [CSeed.mutate, Function.update_of_ne hl]

/-- **The Laurent phenomenon for the coefficient-free cluster algebra** ([FZ I, Thm 3.1] with
trivial coefficients): for every skew-symmetric `B⁰`, every cluster variable of the
coefficient-free cluster algebra at `B⁰` lies in `ℤ[x_1^{±1}, …, x_n^{±1}]`. -/
theorem cf_laurent_phenomenon {B0 : Mat n} (hB0 : IsSkew B0) {z : Amb n}
    (hz : IsCFClusterVar B0 z) : z ∈ laurentRingX n := by
  obtain ⟨ks, l, rfl⟩ := hz
  obtain ⟨g, -, hg, -⟩ := cf_specialise hB0 ks l
  exact ⟨rho g, hg⟩

end QuiverMutation.Laurent
