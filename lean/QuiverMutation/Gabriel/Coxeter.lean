import QuiverMutation.Gabriel.Reflection
import QuiverMutation.Kac
import QuiverMutation.CKFin.Finite

/-!
# Admissible sink sequences and the Coxeter transformation (GAB)

For a skew-symmetric acyclic `B` we build a periodic **admissible sink sequence** (`SinkSeq`): quivers
`Q t` and vertices `ks t` with `Q 0 = B`, `ks t` a sink of `Q t`, `Q (t+1)` the reflection of `Q t` at
`ks t` (`IsSinkRefl`), period `n`, each block of `n` consecutive steps visiting every vertex once
([BGP, §1]: `c = s_{k_n} ⋯ s_{k_1}` is a Coxeter transformation). On dimension vectors one step is the
simple reflection `r_{ks t}` of `cartan B` (`reflVec_eq_r`).

`exists_not_nonneg`: if `cartan B` is positive definite, the vector process `x, r x, r r x, …` leaves
`ℕⁿ` for every `x ≥ 0`, `x ≠ 0` ([BGP, Lemma 2.3]; proof: finite orbit by `CKFin.finite_of_posDefOn`,
a positive sum over a period would be fixed by `c`, and `c`-fixed vectors are radical).
`eq_simple_of_exit`: for positive definite forms, a root `x ≥ 0` whose reflection `r_v x` is not `≥ 0`
is `e_v`.
-/

namespace QuiverMutation.Gabriel

open Matrix

variable {n : ℕ}

/-! ### Reflection at a sink for skew matrices -/

/-- Negate row and column `v` (reflection of a skew quiver at a sink or source). -/
def negRC (v : Fin n) (Q : Mat n) : Mat n :=
  fun i j => (if i = v then -1 else 1) * (if j = v then -1 else 1) * Q i j

lemma negRC_isSkew {Q : Mat n} (hQ : IsSkew Q) (v : Fin n) : IsSkew (negRC v Q) := fun i j => by
  simp only [negRC, hQ i j]; ring

lemma cartan_negRC (Q : Mat n) (v : Fin n) : cartan (negRC v Q) = cartan Q := by
  funext i j
  simp only [cartan, negRC]
  split_ifs <;> simp [abs_mul]

lemma negRC_ne_ne {Q : Mat n} {v i j : Fin n} (hi : i ≠ v) (hj : j ≠ v) : negRC v Q i j = Q i j := by
  simp [negRC, hi, hj]

lemma negRC_v_ne {Q : Mat n} {v j : Fin n} (hj : j ≠ v) : negRC v Q v j = -Q v j := by
  simp [negRC, hj]

lemma negRC_ne_v {Q : Mat n} {v i : Fin n} (hi : i ≠ v) : negRC v Q i v = -Q i v := by
  simp [negRC, hi]

lemma negRC_v_v {Q : Mat n} {v : Fin n} : negRC v Q v v = Q v v := by
  simp [negRC]

lemma isSinkRefl_negRC {Q : Mat n} (hQ : IsSkew Q) {v : Fin n} (hv : ∀ j, Q v j ≤ 0) :
    IsSinkRefl v Q (negRC v Q) where
  sinkB j := Int.toNat_of_nonpos (hv j)
  srcR j := by
    apply Int.toNat_of_nonpos
    by_cases hj : j = v
    · subst hj; rw [negRC_v_v]; have := hQ j j; omega
    · rw [negRC_ne_v hj]; have h1 := hv j; have h2 := hQ j v; linarith
  outR j := by
    by_cases hj : j = v
    · subst hj; rw [negRC_v_v]
    · rw [negRC_v_ne hj, hQ j v, neg_neg]
  same i j hi hj := by rw [negRC_ne_ne hi hj]

/-- At a sink of a skew quiver, `reflVec` is the simple reflection of the Cartan matrix. -/
lemma reflVec_eq_r {Q : Mat n} (hQ : IsSkew Q) {v : Fin n} (hv : ∀ j, Q v j ≤ 0) (x : Vec n) :
    reflVec Q v x = Kac.r (cartan Q) v *ᵥ x := by
  rw [Kac.r_mulVec]
  funext j
  by_cases hj : j = v
  · subst hj
    have hsplit : ∀ i, cartan Q j i * x i = (if i = j then 2 * x j else 0) - ((Q i j).toNat : ℤ) * x i :=
      fun i => by
        by_cases hi : i = j
        · subst hi
          have : Q i i = 0 := by have := hQ i i; omega
          simp [cartan, this]
        · simp only [cartan, if_neg (Ne.symm hi), if_neg hi]
          have h1 : Q j i ≤ 0 := hv i
          have h2 : Q i j = -Q j i := hQ j i
          rw [abs_of_nonpos h1, h2, Int.toNat_of_nonneg (by linarith)]
          ring
    rw [reflVec_self]
    simp only [Pi.sub_apply, Pi.smul_apply, simple, Pi.single_eq_same, smul_eq_mul, mul_one]
    change _ = x j - ∑ i, cartan Q j i * x i
    rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
    simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · rw [reflVec_ne Q hj]
    simp [simple, Pi.single_eq_of_ne hj]

/-! ### Admissible sink sequences -/

/-- A periodic admissible sequence of sink reflections starting at `B`. -/
structure SinkSeq (B : Mat n) where
  Q : ℕ → Mat n
  ks : ℕ → Fin n
  Q0 : Q 0 = B
  skew : ∀ t, IsSkew (Q t)
  sink : ∀ t j, Q t (ks t) j ≤ 0
  next : ∀ t, Q (t + 1) = negRC (ks t) (Q t)
  period : ∀ t, ks (t + n) = ks t
  Qper : ∀ t, Q (t + n) = Q t
  cover : ∀ v, ∃ t < n, ks t = v
  inj : ∀ s t, s < n → t < n → ks s = ks t → s = t

namespace SinkSeq

variable {B : Mat n} (sq : SinkSeq B)

lemma step (t : ℕ) : IsSinkRefl (sq.ks t) (sq.Q t) (sq.Q (t + 1)) := by
  rw [sq.next t]; exact isSinkRefl_negRC (sq.skew t) (sq.sink t)

lemma cartan_eq (t : ℕ) : cartan (sq.Q t) = cartan B := by
  induction t with
  | zero => rw [sq.Q0]
  | succ t ih => rw [sq.next, cartan_negRC, ih]

lemma reflVec_eq (t : ℕ) (x : Vec n) :
    reflVec (sq.Q t) (sq.ks t) x = Kac.r (cartan B) (sq.ks t) *ᵥ x := by
  rw [reflVec_eq_r (sq.skew t) (sq.sink t), sq.cartan_eq]

lemma Q_toNat_zero (B' : Mat n) (h : B' = B) : ∀ i j, (B' i j).toNat = (B i j).toNat := by
  subst h; intro i j; rfl

end SinkSeq

/-! ### Existence for acyclic quivers -/

section Exists

variable {B : Mat n}

/-- The sign of vertex `i` after `m` steps of the current round (reflected vertices get `-1`). -/
def sgn (σ : Equiv.Perm (Fin n)) (m : ℕ) (i : Fin n) : ℤ :=
  if n - m ≤ ((σ.symm i : Fin n) : ℕ) then -1 else 1

lemma sgn_zero (σ : Equiv.Perm (Fin n)) (i : Fin n) : sgn σ 0 i = 1 :=
  if_neg (by have := (σ.symm i).2; omega)

/-- The quiver after `t` steps. -/
def seqQ (B : Mat n) (σ : Equiv.Perm (Fin n)) (t : ℕ) : Mat n :=
  fun i j => sgn σ (t % n) i * sgn σ (t % n) j * B i j

/-- The vertex reflected at step `t`. -/
def seqK (σ : Equiv.Perm (Fin n)) (hn : 0 < n) (t : ℕ) : Fin n :=
  σ ⟨n - 1 - t % n, by have := Nat.mod_lt t hn; omega⟩

lemma seqK_of_lt (σ : Equiv.Perm (Fin n)) (hn : 0 < n) {t : ℕ} (ht : t < n) :
    seqK σ hn t = σ ⟨n - 1 - t, by omega⟩ := by
  unfold seqK
  congr 1
  ext
  simp [Nat.mod_eq_of_lt ht]

lemma succ_mod_cases (hn : 0 < n) (t : ℕ) :
    (t % n + 1 < n ∧ (t + 1) % n = t % n + 1) ∨ (t % n + 1 = n ∧ (t + 1) % n = 0) := by
  have hlt := Nat.mod_lt t hn
  have hdiv := Nat.div_add_mod t n
  rcases Nat.lt_or_ge (t % n + 1) n with h | h
  · left
    refine ⟨h, ?_⟩
    have : t + 1 = n * (t / n) + (t % n + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  · right
    refine ⟨by omega, ?_⟩
    have : t + 1 = n * (t / n + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]

lemma sgn_succ (σ : Equiv.Perm (Fin n)) (hn : 0 < n) (t : ℕ) (a : Fin n) :
    sgn σ ((t + 1) % n) a = (if a = seqK σ hn t then -1 else 1) * sgn σ (t % n) a *
      (if t % n + 1 = n then -1 else 1) := by
  have hm := Nat.mod_lt t hn
  have hP := (σ.symm a).2
  have ha : a = seqK σ hn t ↔ ((σ.symm a : Fin n) : ℕ) = n - 1 - t % n := by
    unfold seqK
    constructor
    · rintro rfl; simp
    · intro h; rw [← Equiv.apply_symm_apply σ a]; congr 1; exact Fin.ext h
  unfold sgn
  simp only [ha]
  rcases succ_mod_cases hn t with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]
    split_ifs <;> first | omega | norm_num
  · rw [h2]
    split_ifs <;> first | omega | norm_num

def sinkSeq_of_upper (hB : IsSkew B) (hn : 0 < n) (σ : Equiv.Perm (Fin n))
    (hup : UpperLabelled (relabel σ B)) : SinkSeq B where
  Q := seqQ B σ
  ks := seqK σ hn
  Q0 := by
    funext i j
    simp only [seqQ, Nat.zero_mod, sgn_zero, one_mul]
  skew t i j := by simp only [seqQ, hB i j]; ring
  sink t j := by
    have hup' : ∀ a b : Fin n, a < b → 0 ≤ B (σ a) (σ b) := fun a b h => hup a b h
    have hm := Nat.mod_lt t hn
    set p : Fin n := ⟨n - 1 - t % n, by omega⟩ with hp
    have hk : seqK σ hn t = σ p := rfl
    simp only [seqQ, hk]
    have hs1 : sgn σ (t % n) (σ p) = 1 := by
      unfold sgn; rw [Equiv.symm_apply_apply, if_neg (by simp [hp]; omega)]
    rw [hs1, one_mul]
    obtain ⟨b, rfl⟩ := σ.surjective j
    rcases lt_trichotomy b p with h | h | h
    · have hs : sgn σ (t % n) (σ b) = 1 := by
        unfold sgn; rw [Equiv.symm_apply_apply, if_neg]
        rw [Fin.lt_def] at h; simp only [hp] at h; omega
      rw [hs, one_mul]
      have := hup' b p h
      rw [hB]; linarith
    · subst h
      rw [show ∀ c, B c c = 0 from fun c => by have := hB c c; omega, mul_zero]
    · have hs : sgn σ (t % n) (σ b) = -1 := by
        unfold sgn; rw [Equiv.symm_apply_apply, if_pos]
        rw [Fin.lt_def] at h; simp only [hp] at h; omega
      rw [hs]
      have := hup' p b h
      linarith
  next t := by
    funext i j
    simp only [seqQ, negRC, sgn_succ σ hn t i, sgn_succ σ hn t j]
    set c : ℤ := if t % n + 1 = n then -1 else 1 with hc
    have hcc : c * c = 1 := by rw [hc]; split_ifs <;> norm_num
    set ei : ℤ := if i = seqK σ hn t then -1 else 1
    set ej : ℤ := if j = seqK σ hn t then -1 else 1
    linear_combination ei * sgn σ (t % n) i * ej * sgn σ (t % n) j * B i j * hcc
  period t := by simp [seqK, Nat.add_mod_right]
  Qper t := by funext i j; simp [seqQ, Nat.add_mod_right]
  cover v := by
    have hv := (σ.symm v).2
    refine ⟨n - 1 - ((σ.symm v : Fin n) : ℕ), by omega, ?_⟩
    rw [seqK_of_lt σ hn (by omega)]
    have : (⟨n - 1 - (n - 1 - ((σ.symm v : Fin n) : ℕ)), by omega⟩ : Fin n) = σ.symm v :=
      Fin.ext (by simp only; omega)
    rw [this, Equiv.apply_symm_apply]
  inj s t hs ht h := by
    rw [seqK_of_lt σ hn hs, seqK_of_lt σ hn ht] at h
    have := congrArg Fin.val (σ.injective h)
    simp only at this
    omega

/-- **Every skew-symmetric acyclic quiver has a periodic admissible sink sequence.** -/
theorem exists_sinkSeq (hB : IsSkew B) (ha : IsAcyclic B) (hn : 0 < n) : Nonempty (SinkSeq B) := by
  obtain ⟨σ, hσ⟩ := ha
  exact ⟨sinkSeq_of_upper hB hn σ hσ⟩

end Exists

/-! ### The vector process -/

section Process

variable (S : Mat n) (ks : ℕ → Fin n)

/-- `x, r_{ks 0} x, r_{ks 1} r_{ks 0} x, …`. -/
def xs (x : Vec n) : ℕ → Vec n
  | 0 => x
  | t + 1 => Kac.r S (ks t) *ᵥ xs x t

@[simp] lemma xs_zero (x : Vec n) : xs S ks x 0 = x := rfl
@[simp] lemma xs_succ (x : Vec n) (t : ℕ) : xs S ks x (t + 1) = Kac.r S (ks t) *ᵥ xs S ks x t := rfl

variable {S}

lemma bil_xs (hS : IsCartanLike S) (x : Vec n) (t : ℕ) : bil S (xs S ks x t) (xs S ks x t) = bil S x x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [xs_succ, Kac.r, bil_reflSimple hS, ih]

/-- Reflections at vertices outside `l` do not change coordinate `a`. -/
lemma prod_mulVec_apply_of_notMem (l : List (Fin n)) {a : Fin n} (ha : a ∉ l) (y : Vec n) :
    (Kac.prod S l *ᵥ y) a = y a := by
  induction l with
  | nil => simp [Kac.prod_nil]
  | cons b l ih =>
    rw [Kac.prod_cons, ← mulVec_mulVec, Kac.r_mulVec]
    have hb : a ≠ b := fun h => ha (h ▸ List.mem_cons_self)
    simp only [Pi.sub_apply, Pi.smul_apply, simple, Pi.single_eq_of_ne hb, smul_zero, sub_zero]
    exact ih (fun h => ha (List.mem_cons_of_mem _ h))

/-- **Fixed vectors of a product of distinct simple reflections are orthogonal to them.** -/
lemma radical_of_fixed (hS : IsCartanLike S) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ y : Vec n, Kac.prod S l *ᵥ y = y → ∀ a ∈ l, (S *ᵥ y) a = 0 := by
  intro l
  induction l with
  | nil => intro _ _ _ a ha; simp at ha
  | cons b l ih =>
    intro hnd y hy
    rw [List.nodup_cons] at hnd
    set z := Kac.prod S l *ᵥ y with hz
    have hy' : Kac.r S b *ᵥ z = y := by rw [hz, mulVec_mulVec, ← Kac.prod_cons]; exact hy
    have hzb : z b = y b := prod_mulVec_apply_of_notMem l hnd.1 y
    have hSz : (S *ᵥ z) b = 0 := by
      have := congrFun hy' b
      rw [Kac.r_mulVec] at this
      simp only [Pi.sub_apply, Pi.smul_apply, simple, Pi.single_eq_same, smul_eq_mul, mul_one] at this
      linarith
    have hzy : z = y := by
      rw [← hy', Kac.r_mulVec, hSz, zero_smul, sub_zero]
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [← hzy]; exact hSz
    · exact ih hnd.2 y (by rw [← hz, hzy]) a ha

end Process

section PD

variable {S : Mat n} (hS : IsCartanLike S) (hpd : ∀ y : Vec n, y ≠ 0 → 0 < bil S y y)
variable (ks : ℕ → Fin n) (hper : ∀ t, ks (t + n) = ks t) (hcov : ∀ v, ∃ t < n, ks t = v)
  (hinj : ∀ s t, s < n → t < n → ks s = ks t → s = t)

/-- The Coxeter transformation of one period. -/
def cox (S : Mat n) (ks : ℕ → Fin n) : Mat n := Kac.prod S ((List.range n).map ks).reverse

lemma xs_add (x : Vec n) (t : ℕ) : ∀ s, xs S ks x (t + s) = Kac.prod S (((List.range s).map
    fun i => ks (t + i)).reverse) *ᵥ xs S ks x t
  | 0 => by simp [Kac.prod_nil]
  | s + 1 => by
    rw [← add_assoc, xs_succ, xs_add x t s, List.range_succ, List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, Kac.prod_cons, mulVec_mulVec]

include hper in
lemma xs_period (x : Vec n) (m : ℕ) : xs S ks x ((m + 1) * n) = cox S ks *ᵥ xs S ks x (m * n) := by
  rw [show (m + 1) * n = m * n + n by ring, xs_add]
  have hsh : ∀ m i, ks (m * n + i) = ks i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih => rw [show (m + 1) * n + i = (m * n + i) + n by ring, hper, ih]
  have hl : List.map (fun i => ks (m * n + i)) (List.range n) = List.map ks (List.range n) :=
    List.map_congr_left fun i _ => hsh m i
  rw [hl]
  rfl

include hinj hcov in
lemma cox_list_nodup_mem : ((List.range n).map ks).reverse.Nodup ∧
    ∀ v, v ∈ ((List.range n).map ks).reverse := by
  refine ⟨List.nodup_reverse.2 ?_, fun v => ?_⟩
  · refine List.Nodup.map_on (fun s hs t ht h => hinj s t ?_ ?_ h) List.nodup_range
    · simpa using hs
    · simpa using ht
  · obtain ⟨t, ht, rfl⟩ := hcov v
    simp only [List.mem_reverse, List.mem_map, List.mem_range]
    exact ⟨t, ht, rfl⟩

include hS hpd hper hcov hinj in
/-- **[BGP, Lemma 2.3]** For a positive definite form, the vector process leaves `ℕⁿ`. -/
theorem exists_not_nonneg (x : Vec n) (hx0 : Nonneg x) (hx : x ≠ 0) :
    ∃ t, ¬ Nonneg (xs S ks x t) := by
  by_contra hall
  push Not at hall
  set y : ℕ → Vec n := fun m => xs S ks x (m * n) with hy
  have hfin : {z : Vec n | CKFin.SuppIn Finset.univ z ∧ bil S z z ≤ bil S x x}.Finite :=
    CKFin.finite_of_posDefOn Finset.univ S (fun i j => (hS.symm i j).symm) (fun z _ hz => hpd z hz) _
  have hmem : ∀ m, y m ∈ {z : Vec n | CKFin.SuppIn Finset.univ z ∧ bil S z z ≤ bil S x x} :=
    fun m => ⟨fun i hi => absurd (Finset.mem_univ i) hi, by rw [hy, bil_xs ks hS]⟩
  obtain ⟨m1, m2, hne, heq⟩ : ∃ m1 m2, m1 ≠ m2 ∧ y m1 = y m2 := by
    by_contra h
    push Not at h
    exact Set.infinite_of_injective_forall_mem (fun a b hab => by_contra fun hne => h a b hne hab) hmem hfin
  wlog hlt : m1 < m2 generalizing m1 m2
  · exact this m2 m1 hne.symm heq.symm (by omega)
  have hstep : ∀ m, y (m + 1) = cox S ks *ᵥ y m := fun m => xs_period ks hper x m
  have hshift : ∀ j, y (m1 + j) = y (m2 + j) := by
    intro j
    induction j with
    | zero => exact heq
    | succ j ih => rw [← add_assoc, ← add_assoc, hstep, hstep, ih]
  set p := m2 - m1 with hp
  set Y : Vec n := ∑ j ∈ Finset.range p, y (m1 + j) with hY
  have hYfix : cox S ks *ᵥ Y = Y := by
    rw [hY, mulVec_sum]
    have e1 : ∀ j, cox S ks *ᵥ y (m1 + j) = y (m1 + j + 1) := fun j => (hstep _).symm
    simp only [e1]
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    rw [hq, Finset.sum_range_succ, Finset.sum_range_succ']
    have h1 : y (m1 + q + 1) = y (m1 + 0) := by
      rw [add_zero, show m1 + q + 1 = m2 by omega]; exact heq.symm
    rw [h1]
    congr 1
  have hYnn : ∀ i, y m1 i ≤ Y i := by
    intro i
    rw [hY, Finset.sum_apply]
    have hp0 : 0 ∈ Finset.range p := Finset.mem_range.2 (by omega)
    rw [← Finset.add_sum_erase _ _ hp0]
    simp only [add_zero]
    have : 0 ≤ ∑ j ∈ (Finset.range p).erase 0, y (m1 + j) i :=
      Finset.sum_nonneg fun j _ => hall _ i
    linarith
  have hy1 : y m1 ≠ 0 := by
    intro h0
    have := bil_xs ks hS x (m1 * n)
    have e : y m1 = xs S ks x (m1 * n) := rfl
    rw [← e, h0] at this
    have := hpd x hx
    simp [bil] at *
    linarith
  have hYne : Y ≠ 0 := by
    intro h0
    apply hy1
    funext i
    have h1 := hYnn i
    have h2 := hall (m1 * n) i
    rw [h0] at h1
    simp only [Pi.zero_apply] at h1 ⊢
    exact le_antisymm h1 h2
  have hrad := radical_of_fixed hS _ (cox_list_nodup_mem ks hcov hinj).1 Y hYfix
  have hbil : bil S Y Y = 0 := by
    simp only [bil, dotProduct]
    exact Finset.sum_eq_zero fun i _ => by rw [hrad i ((cox_list_nodup_mem ks hcov hinj).2 i), mul_zero]
  exact absurd hbil (ne_of_gt (hpd Y hYne))

end PD

section Exit

variable {S : Mat n} (hS : IsCartanLike S) (hpd : ∀ y : Vec n, y ≠ 0 → 0 < bil S y y)
  (hoff : ∀ i j, i ≠ j → S i j ≤ 0)

lemma bil_add_smul_simple (x : Vec n) (c : ℤ) (v : Fin n) :
    bil S (x + c • simple v) (x + c • simple v) =
      bil S x x + c * bil S x (simple v) + c * bil S (simple v) x + c * c * bil S (simple v) (simple v) := by
  simp only [bil, add_dotProduct, dotProduct_add, mulVec_add, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

include hS hpd hoff in
/-- **First exit of a root.** For a positive definite symmetric generalized Cartan matrix, if `x ≥ 0` has
`(x, x) = 2` and `r_v x` is not `≥ 0`, then `x = e_v`. -/
theorem eq_simple_of_exit (x : Vec n) (hx : Nonneg x) (h2 : bil S x x = 2) (v : Fin n)
    (hz : ¬ Nonneg (Kac.r S v *ᵥ x)) : x = simple v := by
  have hr : ∀ j, (Kac.r S v *ᵥ x) j = x j - (S *ᵥ x) v * simple v j := fun j => by
    rw [Kac.r_mulVec]; simp
  set c := (Kac.r S v *ᵥ x) v with hcdef
  have hc : c < 0 := by
    by_contra hc
    push Not at hc
    apply hz
    intro j
    by_cases hj : j = v
    · subst hj; exact hc
    · rw [hr, simple, Pi.single_eq_of_ne hj, mul_zero, sub_zero]; exact hx j
  set x' : Vec n := x - x v • simple v with hx'
  have hx'v : x' v = 0 := by simp [hx', simple]
  have hx'j : ∀ j, j ≠ v → x' j = x j := fun j hj => by simp [hx', simple, Pi.single_eq_of_ne hj]
  have hdec : Kac.r S v *ᵥ x = x' + c • simple v := by
    funext j
    by_cases hj : j = v
    · subst hj
      simp only [Pi.add_apply, Pi.smul_apply, hx'v, simple, Pi.single_eq_same, smul_eq_mul, mul_one,
        zero_add, hcdef]
    · rw [hr, simple, Pi.single_eq_of_ne hj, mul_zero, sub_zero]
      simp [hx'j j hj, simple, Pi.single_eq_of_ne hj]
  have hbz : bil S (Kac.r S v *ᵥ x) (Kac.r S v *ᵥ x) = 2 := by rw [Kac.r, bil_reflSimple hS, h2]
  have hSx' : bil S (simple v) x' ≤ 0 := by
    rw [bil_simple_left]
    simp only [mulVec, dotProduct]
    refine Finset.sum_nonpos fun j _ => ?_
    by_cases hj : j = v
    · subst hj; rw [hx'v, mul_zero]
    · rw [hx'j j hj]; exact mul_nonpos_of_nonpos_of_nonneg (hoff v j (Ne.symm hj)) (hx j)
  rw [hdec, bil_add_smul_simple, bil_comm hS x' (simple v), bil_simple_simple hS] at hbz
  by_cases h0 : x' = 0
  · have hxv : x = x v • simple v := by
      funext j
      have := congrFun h0 j
      simp only [hx', Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at this
      simp only [Pi.smul_apply]
      linarith
    have hsm : bil S (x v • simple v) (x v • simple v) = x v * x v * bil S (simple v) (simple v) := by
      simp only [bil, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hxv, hsm, bil_simple_simple hS] at h2
    have hv1 : x v = 1 := by nlinarith [hx v]
    rw [hxv, hv1, one_smul]
  · have h1 : 1 ≤ bil S x' x' := hpd x' h0
    nlinarith

end Exit

end QuiverMutation.Gabriel
