import QuiverMutation.Skew.RootsS
import Mathlib.Data.Int.CardIntervalMod

/-!
# Unfolding a symmetrizable Cartan matrix; Kac's theorem for symmetrizable GCMs (SKEW, M0)

Let `IsSymz d B`, `A = cartan B`. The **unfolding** has the vertex set `UV d = Σ i, Fin d_i` (the orbit
`O_i = ℤ/d_i` of `i`) and the symmetric generalized Cartan matrix `Atil d B`:

* `2` on the diagonal and `0` between distinct vertices of one orbit;
* between `(i, x)` and `(j, y)` with `i ≠ j`: `-m_ij` if `x ≡ y (mod gcd(d_i, d_j))`, else `0`, where
  `m_ij = |d_i b_ij| / lcm(d_i, d_j)` (an integer: `|d_i b_ij| = |d_j b_ji|` is divisible by `d_i` and by `d_j`).

Every vertex of `O_i` has `Σ_{w ∈ O_j} Ã_{vw} = a_ij` (`rowSum_Atil`), and the rotation `(i, x) ↦ (i, x + 1)`
is a symmetry (`Atil_rot`). Hence `φ(x)_{(j,y)} = x_j` intertwines the simple reflection `s_i` of `A` with the
product of the (commuting) simple reflections of `Ã` over `O_i` (`orbProd_phi`). For a real root
`β = w e_i` of `A`, `φ(β) = Σ_{v ∈ O_i} w̃ e_v` is a sum of real roots of the symmetric GCM `Ã`, which are
positive or negative by the library's `Kac.realRoot_sign`, and all of the same sign by the rotation symmetry.

* **`realRootS_sign`**: every real root of the symmetrizable GCM `cartan B` is `≥ 0` or `≤ 0` (Kac,
  *Infinite dimensional Lie algebras*, Prop. 5.1 / Lemma 1.3 for symmetrizable `A`).
-/

namespace QuiverMutation.Skew

open Matrix QuiverMutation.SignCohSym Finset

variable {n : ℕ}

section Unfold

variable (d : Fin n → ℤ) (B : Mat n)

/-- `d_i` as a natural number. -/
abbrev dn (i : Fin n) : ℕ := (d i).toNat

/-- The vertex set of the unfolding. -/
abbrev UV := Σ i : Fin n, Fin (dn d i)

/-- `gcd(d_i, d_j)`. -/
def gc (i j : Fin n) : ℕ := Nat.gcd (dn d i) (dn d j)

/-- The multiplicity `m_ij = |d_i b_ij| / lcm(d_i, d_j)`. -/
def mlt (i j : Fin n) : ℤ := |d i * B i j| / (Nat.lcm (dn d i) (dn d j) : ℤ)

/-- The unfolded symmetric generalized Cartan matrix. -/
def Atil : Matrix (UV d) (UV d) ℤ := fun v w =>
  if v = w then 2 else if v.1 = w.1 then 0
  else if (v.2 : ℕ) ≡ (w.2 : ℕ) [MOD gc d v.1 w.1] then -mlt d B v.1 w.1 else 0

variable {d B}

lemma dn_pos (h : IsSymz d B) (i : Fin n) : 0 < dn d i := by
  have := h.pos i; simp only [dn]; omega

lemma dn_cast (h : IsSymz d B) (i : Fin n) : (dn d i : ℤ) = d i := by
  have := h.pos i; simp only [dn]; omega

lemma gc_comm (i j : Fin n) : gc d i j = gc d j i := Nat.gcd_comm _ _

lemma abs_d_mul (h : IsSymz d B) (i j : Fin n) : |d i * B i j| = |d j * B j i| := by
  rw [h.2 i j, abs_neg]

lemma mlt_comm (h : IsSymz d B) (i j : Fin n) : mlt d B i j = mlt d B j i := by
  rw [mlt, mlt, abs_d_mul h, Nat.lcm_comm]

lemma mlt_nonneg (i j : Fin n) : 0 ≤ mlt d B i j := Int.ediv_nonneg (abs_nonneg _) (by positivity)

/-- `m_ij · (d_j / gcd(d_i, d_j)) = |b_ij|`. -/
lemma mlt_mul (h : IsSymz d B) (i j : Fin n) :
    mlt d B i j * ((dn d j / gc d i j : ℕ) : ℤ) = |B i j| := by
  have hi := dn_pos h i
  have hj := dn_pos h j
  set g := gc d i j with hg
  set l := Nat.lcm (dn d i) (dn d j) with hl
  have hgl : g * l = dn d i * dn d j := Nat.gcd_mul_lcm _ _
  have hgj : g ∣ dn d j := Nat.gcd_dvd_right _ _
  -- `l ∣ |d_i b_ij|`
  have hM : ((l : ℕ) : ℤ) ∣ |d i * B i j| := by
    have h1 : ((dn d i : ℕ) : ℤ) ∣ |d i * B i j| := by
      rw [dn_cast h, abs_mul, abs_of_pos (h.pos i)]; exact Dvd.intro _ rfl
    have h2 : ((dn d j : ℕ) : ℤ) ∣ |d i * B i j| := by
      rw [abs_d_mul h, dn_cast h, abs_mul, abs_of_pos (h.pos j)]; exact Dvd.intro _ rfl
    rw [Int.natCast_dvd] at h1 h2 ⊢
    exact Nat.lcm_dvd h1 h2
  obtain ⟨m, hm⟩ := hM
  have hmlt : mlt d B i j = m := by
    rw [mlt, ← hl, hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.lcm_pos hi hj).ne')]
  obtain ⟨q, hq⟩ := hgj
  have hqd : dn d j / g = q := by
    rw [hq]; exact Nat.mul_div_cancel_left q (Nat.gcd_pos_of_pos_left _ hi)
  rw [hmlt, hqd]
  -- `m q g l = |d_i b_ij| d_j = d_i |b_ij| d_j`, and `g l = d_i d_j`
  have key : (m * q) * ((dn d i : ℤ) * (dn d j : ℤ)) = |B i j| * ((dn d i : ℤ) * (dn d j : ℤ)) := by
    have e1 : ((dn d i : ℤ) * (dn d j : ℤ)) = (g : ℤ) * (l : ℤ) := by exact_mod_cast hgl.symm
    have e2 : (dn d j : ℤ) = (g : ℤ) * q := by exact_mod_cast hq
    have e3 : (l : ℤ) * m = (dn d i : ℤ) * |B i j| := by
      rw [← hm, dn_cast h, abs_mul, abs_of_pos (h.pos i)]
    calc (m * q) * ((dn d i : ℤ) * (dn d j : ℤ)) = (l * m) * ((g : ℤ) * q) := by rw [e1]; ring
      _ = |B i j| * ((dn d i : ℤ) * (dn d j : ℤ)) := by rw [e3, ← e2]; ring
  have hpos : (0 : ℤ) < (dn d i : ℤ) * (dn d j : ℤ) := by positivity
  exact mul_right_cancel₀ hpos.ne' key

lemma Atil_symm (h : IsSymz d B) (v w : UV d) : Atil d B w v = Atil d B v w := by
  unfold Atil
  by_cases hvw : v = w
  · subst hvw; rfl
  · rw [if_neg (Ne.symm hvw), if_neg hvw]
    by_cases h1 : v.1 = w.1
    · rw [if_pos h1.symm, if_pos h1]
    · rw [if_neg (Ne.symm h1), if_neg h1]
      have hg : gc d w.1 v.1 = gc d v.1 w.1 := gc_comm _ _
      have hm : mlt d B w.1 v.1 = mlt d B v.1 w.1 := mlt_comm h _ _
      rw [hg, hm]
      exact if_congr ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩ rfl rfl

lemma Atil_diag (v : UV d) : Atil d B v v = 2 := by simp [Atil]

lemma Atil_off_nonpos (v w : UV d) (hvw : v ≠ w) : Atil d B v w ≤ 0 := by
  unfold Atil
  rw [if_neg hvw]
  split_ifs
  · exact le_rfl
  · exact neg_nonpos.mpr (mlt_nonneg _ _)
  · exact le_rfl

lemma Atil_orbit (v w : UV d) (hvw : v ≠ w) (h1 : v.1 = w.1) : Atil d B v w = 0 := by
  simp [Atil, hvw, h1]

/-- Row sums over an orbit: `Σ_{y} Ã_{(i,x),(j,y)} = a_ij`. -/
lemma rowSum_Atil (h : IsSymz d B) (v : UV d) (j : Fin n) :
    ∑ y : Fin (dn d j), Atil d B v ⟨j, y⟩ = cartan B v.1 j := by
  obtain ⟨i, x⟩ := v
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single x]
    · simp [Atil, cartan]
    · intro y _ hyx
      have hne : (⟨i, x⟩ : UV d) ≠ ⟨i, y⟩ := fun h' => hyx (by cases h'; rfl)
      exact Atil_orbit _ _ hne rfl
    · simp
  · have hne : ∀ y : Fin (dn d j), (⟨i, x⟩ : UV d) ≠ ⟨j, y⟩ := fun y h' => hij (congrArg Sigma.fst h')
    simp only [Atil, hne, if_false, hij, cartan]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    -- the number of `y < d_j` with `y ≡ x (mod g)` is `d_j / g`
    have hg : 0 < gc d i j := Nat.gcd_pos_of_pos_left _ (dn_pos h i)
    have hcard : (Finset.univ.filter fun y : Fin (dn d j) => (x : ℕ) ≡ (y : ℕ) [MOD gc d i j]).card =
        dn d j / gc d i j := by
      have hc := Nat.count_modEq_card (b := dn d j) hg (x : ℕ)
      have hmod : dn d j % gc d i j = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
      rw [hmod] at hc
      simp only [Nat.not_lt_zero, if_false, add_zero] at hc
      rw [← hc, Nat.count_eq_card_filter_range]
      rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩]
      congr 1
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy.symm⟩
      · rintro ⟨hm, hm'⟩; exact ⟨⟨m, hm⟩, hm'.symm, rfl⟩
    rw [hcard, mul_neg, ← mlt_mul h i j, mul_comm]

end Unfold

section FinVersion

variable {d : Fin n → ℤ} {B : Mat n}

/-- The number of vertices of the unfolding. -/
abbrev NN (d : Fin n → ℤ) : ℕ := Fintype.card (UV d)

/-- A labelling of the unfolding by `Fin (NN d)`. -/
noncomputable def eqv (d : Fin n → ℤ) : UV d ≃ Fin (NN d) := Fintype.equivFin _

/-- The unfolded GCM on `Fin (NN d)`. -/
noncomputable def At (d : Fin n → ℤ) (B : Mat n) : Mat (NN d) := fun a b =>
  Atil d B ((eqv d).symm a) ((eqv d).symm b)

/-- The orbit (vertex of `B`) of a vertex of the unfolding. -/
noncomputable def orb (a : Fin (NN d)) : Fin n := ((eqv d).symm a).1

/-- `φ(x)_{(j, y)} = x_j`. -/
noncomputable def phi (x : Vec n) : Vec (NN d) := fun a => x (orb a)

lemma isCartanLike_At (h : IsSymz d B) : IsCartanLike (At d B) where
  symm _ _ := Atil_symm h _ _
  diag _ := Atil_diag _

lemma At_neg (a b : Fin (NN d)) (hab : a ≠ b) : At d B a b ≤ 0 :=
  Atil_off_nonpos _ _ (fun h' => hab ((eqv d).symm.injective h'))

lemma At_orbit {a b : Fin (NN d)} (hab : a ≠ b) (h1 : orb a = orb b) : At d B a b = 0 :=
  Atil_orbit _ _ (fun h' => hab ((eqv d).symm.injective h')) h1

lemma phi_sub (x y : Vec n) : phi (d := d) (x - y) = phi x - phi y := rfl

lemma phi_smul (c : ℤ) (x : Vec n) : phi (d := d) (c • x) = c • phi x := rfl

lemma At_mulVec_phi (h : IsSymz d B) (x : Vec n) (a : Fin (NN d)) :
    (At d B *ᵥ phi x) a = (cartan B *ᵥ x) (orb a) := by
  simp only [mulVec, dotProduct, At, phi, orb]
  rw [← Equiv.sum_comp (eqv d) (fun b => Atil d B ((eqv d).symm a) ((eqv d).symm b) * x ((eqv d).symm b).1)]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ∑ y, Atil d B ((eqv d).symm a) ⟨j, y⟩ * x j = _
  rw [← Finset.sum_mul, rowSum_Atil h]

/-- The vertices of the orbit `O_i`, as a list. -/
noncomputable def Lst (d : Fin n → ℤ) (i : Fin n) : List (Fin (NN d)) :=
  (List.finRange (NN d)).filter fun a => decide (orb a = i)

lemma nodup_Lst (i : Fin n) : (Lst d i).Nodup := (List.nodup_finRange _).filter _

lemma mem_Lst {i : Fin n} {a : Fin (NN d)} : a ∈ Lst d i ↔ orb a = i := by
  simp [Lst]

/-- The product of the simple reflections of `Ã` over a nodup list `L ⊆ O_i`. -/
lemma prod_sub_phi (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    ∀ L : List (Fin (NN d)), L.Nodup → (∀ a ∈ L, orb a = i) →
      Kac.prod (At d B) L *ᵥ phi x = phi x - (cartan B *ᵥ x) i • ∑ a ∈ L.toFinset, simple a := by
  intro L
  induction L with
  | nil => intros; simp [Kac.prod]
  | cons a L ih =>
    intro hnd hmem
    have haL : a ∉ L := (List.nodup_cons.mp hnd).1
    have hL := ih (List.nodup_cons.mp hnd).2 (fun b hb => hmem b (List.mem_cons_of_mem a hb))
    rw [Kac.prod_cons, ← mulVec_mulVec, hL, Kac.r_mulVec, List.toFinset_cons,
      Finset.sum_insert (by simpa using haL)]
    have hpair : (At d B *ᵥ (phi x - (cartan B *ᵥ x) i • ∑ b ∈ L.toFinset, simple b)) a =
        (cartan B *ᵥ x) i := by
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, At_mulVec_phi h, hmem a (by simp)]
      have h0 : (At d B *ᵥ ∑ b ∈ L.toFinset, simple b) a = 0 := by
        rw [Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun b hb => ?_
        have hbL : b ∈ L := List.mem_toFinset.mp hb
        have hab : a ≠ b := fun e => haL (e ▸ hbL)
        have hcol : (At d B *ᵥ simple b) a = At d B a b := by
          simp [simple, mulVec, dotProduct, Pi.single_apply]
        rw [hcol]
        exact At_orbit hab (by rw [hmem a (by simp), hmem b (List.mem_cons_of_mem a hbL)])
      rw [h0, smul_zero, sub_zero]
    rw [hpair]
    ext c; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Finset.sum_apply]
    ring

lemma toFinset_Lst (i : Fin n) : (Lst d i).toFinset = Finset.univ.filter fun a => orb a = i := by
  ext a; simp [mem_Lst]

lemma phi_simple (i : Fin n) : phi (d := d) (simple i) = ∑ a ∈ (Lst d i).toFinset, simple a := by
  ext a
  rw [Finset.sum_apply, toFinset_Lst]
  simp only [phi, simple, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  simp

/-- The orbit product intertwines: `s̃_{O_i} φ(x) = φ(s_i x)`. -/
theorem orbProd_phi (h : IsSymz d B) (i : Fin n) (x : Vec n) :
    Kac.prod (At d B) (Lst d i) *ᵥ phi x = phi (rS B i *ᵥ x) := by
  rw [prod_sub_phi h i x _ (nodup_Lst i) (fun a ha => mem_Lst.mp ha), rS_mulVec, phi_sub, phi_smul,
    phi_simple]

/-- The lift of a word in the simple reflections of `A`. -/
noncomputable def liftW (d : Fin n → ℤ) (l : List (Fin n)) : List (Fin (NN d)) := l.flatMap (Lst d)

theorem prod_liftW_phi (h : IsSymz d B) (l : List (Fin n)) (x : Vec n) :
    Kac.prod (At d B) (liftW d l) *ᵥ phi x = phi (Kac.prod (cartan B) l *ᵥ x) := by
  induction l generalizing x with
  | nil => simp [liftW, Kac.prod]
  | cons a l ih =>
    rw [liftW, List.flatMap_cons, Kac.prod_append, ← mulVec_mulVec, ← liftW, ih, orbProd_phi h,
      Kac.prod_cons, mulVec_mulVec]

end FinVersion

section Rotation

variable {d : Fin n → ℤ} {B : Mat n}

/-- The rotation `(i, x) ↦ (i, x + 1 mod d_i)` of every orbit. -/
def rho (d : Fin n → ℤ) : UV d ≃ UV d := Equiv.sigmaCongrRight fun i => finRotate (dn d i)

lemma finRotate_val {m : ℕ} (x : Fin m) : ((finRotate m x : Fin m) : ℕ) = ((x : ℕ) + 1) % m := by
  cases m with
  | zero => exact x.elim0
  | succ k => rw [finRotate_apply, Fin.val_add]; simp [Nat.add_mod]

lemma rho_fst (v : UV d) : (rho d v).1 = v.1 := rfl

lemma rho_snd_val (v : UV d) : ((rho d v).2 : ℕ) = ((v.2 : ℕ) + 1) % dn d v.1 := finRotate_val _

lemma modEq_rot {a b da db g : ℕ} (hga : g ∣ da) (hgb : g ∣ db) :
    (a + 1) % da ≡ (b + 1) % db [MOD g] ↔ a ≡ b [MOD g] := by
  have ha : (a + 1) % da ≡ a + 1 [MOD g] := (Nat.mod_modEq (a + 1) da).of_dvd hga
  have hb : (b + 1) % db ≡ b + 1 [MOD g] := (Nat.mod_modEq (b + 1) db).of_dvd hgb
  constructor
  · intro hab; exact Nat.ModEq.add_right_cancel' 1 ((ha.symm.trans hab).trans hb)
  · intro hab; exact (ha.trans (hab.add_right 1)).trans hb.symm

lemma Atil_rho (v w : UV d) : Atil d B (rho d v) (rho d w) = Atil d B v w := by
  have hm : ((rho d v).2 : ℕ) ≡ ((rho d w).2 : ℕ) [MOD gc d v.1 w.1] ↔
      (v.2 : ℕ) ≡ (w.2 : ℕ) [MOD gc d v.1 w.1] := by
    rw [rho_snd_val, rho_snd_val]; exact modEq_rot (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  simp only [Atil, (rho d).injective.eq_iff, rho_fst]
  exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl (if_congr hm rfl rfl))

/-- The rotation on `Fin (NN d)`. -/
noncomputable def Rr (d : Fin n → ℤ) : Equiv.Perm (Fin (NN d)) := (eqv d).symm.trans ((rho d).trans (eqv d))

lemma Rr_eqv (v : UV d) : Rr d (eqv d v) = eqv d (rho d v) := by simp [Rr]

lemma orb_Rr (a : Fin (NN d)) : orb (Rr d a) = orb a := by simp [orb, Rr, rho_fst]

lemma orb_Rr_symm (a : Fin (NN d)) : orb ((Rr d).symm a) = orb a := by
  conv_rhs => rw [← (Rr d).apply_symm_apply a]
  rw [orb_Rr]

lemma At_Rr (a b : Fin (NN d)) : At d B (Rr d a) (Rr d b) = At d B a b := by
  simp [At, Rr, Atil_rho]

/-- The permutation of coordinates induced by the rotation. -/
noncomputable def Pvec (x : Vec (NN d)) : Vec (NN d) := fun a => x ((Rr d).symm a)

lemma Pvec_simple (a : Fin (NN d)) : Pvec (simple a) = simple (Rr d a) := by
  ext b; simp only [Pvec, simple, Pi.single_apply, Equiv.symm_apply_eq]

lemma At_mulVec_Pvec (y : Vec (NN d)) (a : Fin (NN d)) :
    (At d B *ᵥ Pvec y) (Rr d a) = (At d B *ᵥ y) a := by
  simp only [mulVec, dotProduct, Pvec]
  rw [← Equiv.sum_comp (Rr d)]
  simp only [Equiv.symm_apply_apply, At_Rr]

lemma r_Pvec (a : Fin (NN d)) (y : Vec (NN d)) :
    Kac.r (At d B) (Rr d a) *ᵥ Pvec y = Pvec (Kac.r (At d B) a *ᵥ y) := by
  rw [Kac.r_mulVec, Kac.r_mulVec, At_mulVec_Pvec, ← Pvec_simple]
  ext b; simp [Pvec]

lemma prod_map_Pvec (L : List (Fin (NN d))) (y : Vec (NN d)) :
    Kac.prod (At d B) (L.map (Rr d)) *ᵥ Pvec y = Pvec (Kac.prod (At d B) L *ᵥ y) := by
  induction L generalizing y with
  | nil => simp [Kac.prod]
  | cons a L ih => rw [List.map_cons, Kac.prod_cons, Kac.prod_cons, ← mulVec_mulVec, ← mulVec_mulVec, ih, r_Pvec]

lemma prod_Lst_Rr (h : IsSymz d B) (i : Fin n) :
    Kac.prod (At d B) ((Lst d i).map (Rr d)) = Kac.prod (At d B) (Lst d i) := by
  have hperm : List.Perm ((Lst d i).map (Rr d)) (Lst d i) := by
    refine List.perm_of_nodup_nodup_toFinset_eq ((nodup_Lst i).map (Rr d).injective) (nodup_Lst i) ?_
    ext a
    simp only [List.mem_toFinset, List.mem_map, mem_Lst]
    constructor
    · rintro ⟨b, hb, rfl⟩; rw [orb_Rr]; exact hb
    · intro ha; exact ⟨(Rr d).symm a, by rw [orb_Rr_symm]; exact ha, by simp⟩
  unfold Kac.prod
  refine List.Perm.prod_eq' (hperm.map _) ?_
  rw [List.pairwise_map, List.pairwise_map]
  refine (nodup_Lst i).imp_of_mem fun {a b} ha hb hab => ?_
  have hab' : Rr d a ≠ Rr d b := fun e => hab ((Rr d).injective e)
  have h0 : At d B (Rr d a) (Rr d b) = 0 :=
    At_orbit hab' (by rw [orb_Rr, orb_Rr, mem_Lst.mp ha, mem_Lst.mp hb])
  exact Kac.comm_of_zero (isCartanLike_At h) hab' h0

lemma prod_liftW_Rr (h : IsSymz d B) (l : List (Fin n)) :
    Kac.prod (At d B) ((liftW d l).map (Rr d)) = Kac.prod (At d B) (liftW d l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [liftW, List.flatMap_cons, List.map_append, Kac.prod_append, Kac.prod_append, ← liftW, ih,
      prod_Lst_Rr h]

lemma liftW_Pvec (h : IsSymz d B) (l : List (Fin n)) (y : Vec (NN d)) :
    Kac.prod (At d B) (liftW d l) *ᵥ Pvec y = Pvec (Kac.prod (At d B) (liftW d l) *ᵥ y) := by
  rw [← prod_map_Pvec, prod_liftW_Rr h]

lemma nonneg_Pvec (x : Vec (NN d)) : Nonneg (Pvec x) ↔ Nonneg x := by
  constructor
  · intro hx a; have := hx (Rr d a); simpa [Pvec] using this
  · intro hx a; exact hx _

lemma nonpos_Pvec (x : Vec (NN d)) : Nonpos (Pvec x) ↔ Nonpos x := by
  constructor
  · intro hx a; have := hx (Rr d a); simpa [Pvec] using this
  · intro hx a; exact hx _

lemma orb_eqv (w : UV d) : orb (eqv d w) = w.1 := by simp [orb]

end Rotation

/-- **Kac's theorem for symmetrizable GCMs**: every real root of `cartan B`, for skew-symmetrizable `B`, is
nonnegative or nonpositive (Kac, *Infinite dimensional Lie algebras*, §5.1; the symmetric case is the library's
`Kac.realRoot_sign`, to which this reduces by unfolding). -/
theorem realRootS_sign {d : Fin n → ℤ} {B : Mat n} (h : IsSymz d B) {v : Vec n}
    (hv : IsRealRoot (cartan B) v) : Nonneg v ∨ Nonpos v := by
  obtain ⟨l, i, rfl⟩ : ∃ (l : List (Fin n)) (i : Fin n), v = Kac.prod (cartan B) l *ᵥ simple i := by
    induction hv with
    | simple i => exact ⟨[], i, by simp [Kac.prod]⟩
    | reflect j _ ih =>
      obtain ⟨l, i, rfl⟩ := ih
      exact ⟨j :: l, i, by rw [Kac.prod_cons, ← mulVec_mulVec]; rfl⟩
  set W := Kac.prod (At d B) (liftW d l) with hW
  have hphi : phi (d := d) (Kac.prod (cartan B) l *ᵥ simple i) =
      ∑ a ∈ (Lst d i).toFinset, W *ᵥ simple a := by
    rw [← prod_liftW_phi h, phi_simple, Matrix.mulVec_sum]
  have hsign : ∀ a, Nonneg (W *ᵥ simple a) ∨ Nonpos (W *ᵥ simple a) := fun a =>
    Kac.realRoot_sign (isCartanLike_At h) At_neg (Kac.prod_isRealRoot _ a)
  have hrot : ∀ a, W *ᵥ simple (Rr d a) = Pvec (W *ᵥ simple a) := fun a => by
    rw [← Pvec_simple, hW, liftW_Pvec h]
  have hi0 : 0 < dn d i := dn_pos h i
  set a0 := eqv d ⟨i, ⟨0, hi0⟩⟩ with ha0
  -- every vertex of the orbit has the sign of `a0`
  have htrans : ∀ w : UV d, w.1 = i →
      (Nonneg (W *ᵥ simple (eqv d w)) ↔ Nonneg (W *ᵥ simple a0)) ∧
      (Nonpos (W *ᵥ simple (eqv d w)) ↔ Nonpos (W *ᵥ simple a0)) := by
    rintro ⟨j, ⟨k, hk⟩⟩ hj
    simp only at hj
    subst hj
    induction k with
    | zero => exact ⟨Iff.rfl, Iff.rfl⟩
    | succ k ih =>
      have hk' : k < dn d j := by omega
      have hstep : eqv d ⟨j, ⟨k + 1, hk⟩⟩ = Rr d (eqv d ⟨j, ⟨k, hk'⟩⟩) := by
        rw [Rr_eqv]
        congr 1
        show (⟨j, ⟨k + 1, hk⟩⟩ : UV d) = ⟨j, finRotate (dn d j) ⟨k, hk'⟩⟩
        congr 1
        ext
        rw [finRotate_val]
        exact (Nat.mod_eq_of_lt hk).symm
      rw [hstep, hrot, nonneg_Pvec, nonpos_Pvec]
      exact ih hk'
  have hall : ∀ a ∈ (Lst d i).toFinset,
      (Nonneg (W *ᵥ simple a) ↔ Nonneg (W *ᵥ simple a0)) ∧
      (Nonpos (W *ᵥ simple a) ↔ Nonpos (W *ᵥ simple a0)) := by
    intro a ha
    have ha' : orb a = i := mem_Lst.mp (List.mem_toFinset.mp ha)
    have := htrans ((eqv d).symm a) ha'
    simpa using this
  -- read off the coordinates of `v` through `φ`
  have hcoord : ∀ j, (Kac.prod (cartan B) l *ᵥ simple i) j =
      ∑ a ∈ (Lst d i).toFinset, (W *ᵥ simple a) (eqv d ⟨j, ⟨0, dn_pos h j⟩⟩) := by
    intro j
    have := congrFun hphi (eqv d ⟨j, ⟨0, dn_pos h j⟩⟩)
    rw [Finset.sum_apply] at this
    rw [← this]
    simp [phi, orb_eqv]
  rcases hsign a0 with hpos | hneg
  · left; intro j
    rw [hcoord]
    exact Finset.sum_nonneg fun a ha => ((hall a ha).1.mpr hpos) _
  · right; intro j
    rw [hcoord]
    exact Finset.sum_nonpos fun a ha => ((hall a ha).2.mpr hneg) _

end QuiverMutation.Skew
