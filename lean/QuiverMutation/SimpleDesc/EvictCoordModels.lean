import QuiverMutation.SimpleDesc.EvictCoordBasic

/-!
# LEVICT coordinate sorts, part 2: the models (`LEVICT-PROOF.md` §6, "Models", Lemma 6.2)

Integer roots `αZ : J → ℤ^r` with Gram matrix `gramZ αZ`. From coweights (`ω_j·α_i = δ_ij`) we get positive
definiteness (`posDefZ_of_coweight`), and in the affine case affine data (`affData_of_coweight`).
Models (coordinates `u_0, …, u_{r−1}`):
* `aZ m` — `A_m`: `J = Fin m`, `r = m + 1`, `α_i = u_i − u_{i+1}`;
* `dZ k` — `D_{k+2}`: `J = Fin (k+2)`, `r = k + 2`, `α_i = u_i − u_{i+1}` (`i ≤ k`), `α_{k+1} = u_k + u_{k+1}`;
* `atZ n` — `Ã_n`: `J = Option (Fin n)`, `r = n + 1`, finite part `A_n`, `α_none = u_n − u_0` (`= −θ`);
* `dtZ k` — `D̃_{k+2}`: `J = Option (Fin (k+2))`, `r = k + 2`, finite part `D_{k+2}`, `α_none = −u_0 − u_1`.
The affine node `none` carries the offset `−L` (`cAff L`).
-/

namespace QuiverMutation.SimpleDesc.EvictCoord

open Finset Affine Phase UGFinite

set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}

/-! ### Integer roots -/

/-- The Gram matrix of integer roots. -/
def gramZ (αZ : J → Fin r → ℤ) : Matrix J J ℤ := fun i j => ∑ k, αZ i k * αZ j k

/-- The rational model of integer roots with offsets `c`. -/
def ofZ (αZ : J → Fin r → ℤ) (c : J → ℚ) : Model J r := ⟨fun j k => (αZ j k : ℚ), c⟩

lemma isGram_ofZ (αZ : J → Fin r → ℤ) (c : J → ℚ) : (ofZ αZ c).IsGram (gramZ αZ) := by
  intro i j; simp [gramZ, ofZ, dot]

lemma gramZ_symm (αZ : J → Fin r → ℤ) (i j : J) : gramZ αZ i j = gramZ αZ j i := by
  simp only [gramZ, mul_comm]

lemma Q_gramZ (αZ : J → Fin r → ℤ) (x y : J → ℤ) :
    Q (gramZ αZ) x y = ∑ k, (∑ i, x i * αZ i k) * (∑ j, y j * αZ j k) := by
  simp only [Q, gramZ, mul_sum, sum_mul]
  have : ∀ i, ∑ j, ∑ k, x i * (αZ i k * αZ j k) * y j = ∑ k, ∑ j, x i * αZ i k * (y j * αZ j k) := by
    intro i; rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl fun i _ => this i, sum_comm]
  exact sum_congr rfl fun k _ => sum_comm

/-- Coweights: `ω_j·α_i = δ_ij`. -/
def IsCoweight (αZ : J → Fin r → ℤ) (ω : J → Fin r → ℚ) : Prop :=
  ∀ i j, dot (ω j) (fun k => (αZ i k : ℚ)) = if i = j then 1 else 0

/-- A vanishing integer combination of roots, seen by a coweight-like vector. -/
lemma dot_comb (αZ : J → Fin r → ℤ) (w : Fin r → ℚ) (x : J → ℤ) :
    dot w (fun k => ((∑ i, x i * αZ i k : ℤ) : ℚ)) = ∑ i, (x i : ℚ) * dot w (fun k => (αZ i k : ℚ)) := by
  simp only [dot, Int.cast_sum, Int.cast_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

lemma posDefZ_of_coweight {αZ : J → Fin r → ℤ} {ω : J → Fin r → ℚ} (hω : IsCoweight αZ ω) :
    PosDefZ (gramZ αZ) := by
  intro x hx
  rw [Q_gramZ]
  rcases (sum_nonneg fun k _ => mul_self_nonneg (∑ i, x i * αZ i k) :
    0 ≤ ∑ k, (∑ i, x i * αZ i k) * (∑ i, x i * αZ i k)).lt_or_eq with h | h
  · exact h
  · exfalso
    have hk : ∀ k, ∑ i, x i * αZ i k = 0 := fun k => by
      have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (∑ i, x i * αZ i k)).1 h.symm k
        (mem_univ k)
      exact mul_self_eq_zero.1 this
    apply hx; funext j
    have := dot_comb αZ (ω j) x
    have hs : ∑ i, (x i : ℚ) * dot (ω j) (fun k => (αZ i k : ℚ)) = x j := by
      rw [sum_eq_single j (fun b _ hb => by rw [hω b j, if_neg hb, mul_zero]) (by simp), hω j j, if_pos rfl,
        mul_one]
    have h0 : dot (ω j) (fun k => ((∑ i, x i * αZ i k : ℤ) : ℚ)) = 0 := by simp [hk, dot]
    rw [hs, h0] at this
    exact_mod_cast this.symm

/-- Affine data from coweights of the finite part (`j₀` the affine node, `d` the null vector). -/
lemma affData_of_coweight {αZ : J → Fin r → ℤ} {ω : J → Fin r → ℚ} {d : J → ℤ} {j₀ : J}
    (hdiag : ∀ i, gramZ αZ i i = 2) (hoff : ∀ i j, i ≠ j → gramZ αZ i j ≤ 0)
    (hpos : ∀ j, 0 < d j) (hd0 : d j₀ = 1) (hnull : ∀ k, ∑ j, d j * αZ j k = 0)
    (hω : ∀ i j, i ≠ j₀ → j ≠ j₀ → dot (ω j) (fun k => (αZ i k : ℚ)) = if i = j then 1 else 0)
    (hωa : ∀ j, j ≠ j₀ → dot (ω j) (fun k => (αZ j₀ k : ℚ)) = -d j) :
    AffData (gramZ αZ) d := by
  refine ⟨⟨hdiag, hoff, gramZ_symm αZ⟩, fun x => ?_, hpos, fun i => ?_, fun x hx hz => ?_⟩
  · rw [Q_gramZ]; exact sum_nonneg fun k _ => mul_self_nonneg _
  · simp only [gramZ, sum_mul]
    rw [sum_comm]
    have : ∀ k, ∑ j, αZ i k * αZ j k * d j = αZ i k * ∑ j, d j * αZ j k := fun k => by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    simp only [this, hnull, mul_zero, sum_const_zero]
  · rw [Q_gramZ]
    rcases (sum_nonneg fun k _ => mul_self_nonneg (∑ i, x i * αZ i k) :
      0 ≤ ∑ k, (∑ i, x i * αZ i k) * (∑ i, x i * αZ i k)).lt_or_eq with h | h
    · exact h
    · exfalso
      have hk : ∀ k, ∑ i, x i * αZ i k = 0 := fun k => by
        have := (sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (∑ i, x i * αZ i k)).1 h.symm k
          (mem_univ k)
        exact mul_self_eq_zero.1 this
      -- `x = x_{j₀} d`
      have hxd : ∀ j, x j = x j₀ * d j := by
        intro j
        by_cases hj : j = j₀
        · subst hj; rw [hd0, mul_one]
        · have := dot_comb αZ (ω j) x
          have h0 : dot (ω j) (fun k => ((∑ i, x i * αZ i k : ℤ) : ℚ)) = 0 := by simp [hk, dot]
          rw [h0, ← add_sum_erase _ _ (mem_univ j₀), hωa j hj] at this
          rw [sum_eq_single j (fun b hb hbj => by rw [hω b j (ne_of_mem_erase hb) hj, if_neg hbj, mul_zero])
            (fun h => absurd (mem_erase.2 ⟨hj, mem_univ j⟩) h), hω j j hj hj, if_pos rfl] at this
          have : (x j : ℚ) = x j₀ * d j := by linarith
          exact_mod_cast this
      obtain ⟨i, hi⟩ := hz
      have h1 := hxd i
      rw [hi] at h1
      have hx0 : x j₀ = 0 := by
        rcases mul_eq_zero.1 h1.symm with h | h
        · exact h
        · exact absurd h (hpos i).ne'
      exact hx (funext fun j => by rw [hxd j, hx0, zero_mul]; rfl)


/-! ### Connectivity along a walk -/

lemma cutConn_of_walk {G : Matrix J J ℤ} (hsym : ∀ a b, G a b = G b a) (f : ℕ → J) (N : ℕ)
    (hsurj : ∀ j, ∃ k ≤ N, f k = j) (hadj : ∀ k < N, G (f k) (f (k + 1)) ≠ 0) : CutConn G univ := by
  intro A _ hne hA
  obtain ⟨a, ha⟩ := hne
  obtain ⟨b, hb⟩ : ∃ b, b ∉ A := by
    by_contra h; push_neg at h; exact hA (eq_univ_of_forall h)
  by_contra hno
  push_neg at hno
  have hstep : ∀ k < N, (f k ∈ A ↔ f (k + 1) ∈ A) := by
    intro k hk
    constructor
    · intro h; by_contra h'; exact hadj k hk (hno _ h _ (by simp [h']))
    · intro h; by_contra h'; exact hadj k hk (by rw [hsym]; exact hno _ h _ (by simp [h']))
  have hall : ∀ k ≤ N, (f k ∈ A ↔ f 0 ∈ A) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [← hstep k (by omega)]; exact ih (by omega)
  obtain ⟨ka, hka, rfl⟩ := hsurj a
  obtain ⟨kb, hkb, rfl⟩ := hsurj b
  exact hb ((hall kb hkb).2 ((hall ka hka).1 ha))

/-! ### Roots of the form `±u_a ± u_b` -/

lemma castZ_ss (a b : Fin r) :
    (fun k => ((Pi.single a 1 - Pi.single b 1 : Fin r → ℤ) k : ℚ)) = Pi.single a 1 - Pi.single b 1 := by
  funext k; simp only [Pi.sub_apply, Int.cast_sub, Pi.single_apply]; split_ifs <;> simp

lemma castZ_sa (a b : Fin r) :
    (fun k => ((Pi.single a 1 + Pi.single b 1 : Fin r → ℤ) k : ℚ)) = Pi.single a 1 + Pi.single b 1 := by
  funext k; simp only [Pi.add_apply, Int.cast_add, Pi.single_apply]; split_ifs <;> simp

lemma sumZ_ss (a b : Fin r) (y : Fin r → ℤ) : ∑ k, (Pi.single a 1 - Pi.single b 1 : Fin r → ℤ) k * y k = y a - y b := by
  simp [sub_mul, sum_sub_distrib, Pi.single_apply]

lemma sumZ_sa (a b : Fin r) (y : Fin r → ℤ) : ∑ k, (Pi.single a 1 + Pi.single b 1 : Fin r → ℤ) k * y k = y a + y b := by
  simp [add_mul, sum_add_distrib, Pi.single_apply]

lemma dot_ss (x : Fin r → ℚ) (a b : Fin r) : dot x (Pi.single a 1 - Pi.single b 1) = x a - x b := by
  rw [dot_sub_right, dot_single_right, dot_single_right]

lemma dot_sa (x : Fin r → ℚ) (a b : Fin r) : dot x (Pi.single a 1 + Pi.single b 1) = x a + x b := by
  rw [dot_add_right, dot_single_right, dot_single_right]

/-- Telescoping: `Σ_i (u_i − u_{i+1}) = u_0 − u_n`. -/
lemma sum_chain (n : ℕ) :
    ∑ i : Fin n, (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (n + 1) → ℤ) =
      Pi.single 0 1 - Pi.single (Fin.last n) 1 := by
  funext t
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, Fin.val_last]
  rw [Fin.sum_univ_eq_sum_range (fun i => (if t.val = i then (1 : ℤ) else 0) - if t.val = i + 1 then 1 else 0) n]
  exact Finset.sum_range_sub' _ n

/-! ### `A_m` -/

/-- Roots of `A_m`: `α_i = u_i − u_{i+1}`. -/
def aZ (m : ℕ) : Fin m → Fin (m + 1) → ℤ := fun i => Pi.single i.castSucc 1 - Pi.single i.succ 1

/-- Coweights of `A_m`: `ω_j = u_0 + ⋯ + u_j`. -/
def ωA (m : ℕ) : Fin m → Fin (m + 1) → ℚ := fun j k => if k.val ≤ j.val then 1 else 0

lemma coweight_A (m : ℕ) : IsCoweight (aZ m) (ωA m) := by
  intro i j
  simp only [aZ, castZ_ss, dot_ss, ωA, Fin.val_castSucc, Fin.val_succ]
  by_cases h : i = j
  · subst h; simp
  · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
    rw [if_neg h]; split_ifs <;> (try norm_num) <;> omega

lemma gram_A (m : ℕ) (i j : Fin m) :
    gramZ (aZ m) i j = if i = j then 2 else if i.val = j.val + 1 ∨ j.val = i.val + 1 then -1 else 0 := by
  rw [gramZ]; simp only [aZ]; rw [sumZ_ss]
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

lemma gcm_A (m : ℕ) : GCM (gramZ (aZ m)) :=
  ⟨fun i => by rw [gram_A]; simp, fun i j h => by rw [gram_A, if_neg h]; split_ifs <;> norm_num,
    gramZ_symm _⟩

lemma cutConn_A (m : ℕ) : CutConn (gramZ (aZ m)) univ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · intro A _ hne _; obtain ⟨a, _⟩ := hne; exact a.elim0
  refine cutConn_of_walk (gramZ_symm _) (fun k => ⟨min k (m - 1), by omega⟩) (m - 1)
    (fun j => ⟨j.val, by omega, Fin.ext (by show min j.val (m - 1) = j.val; omega)⟩) (fun k hk => ?_)
  rw [gram_A, if_neg (by intro h; rw [Fin.mk.injEq] at h; omega),
    if_pos (by show min k (m - 1) = min (k + 1) (m - 1) + 1 ∨ min (k + 1) (m - 1) = min k (m - 1) + 1; omega)]
  norm_num

/-- The model of `A_m` (offsets `0`). -/
def mA (m : ℕ) : Model (Fin m) (m + 1) := ofZ (aZ m) 0

lemma reach_A (m : ℕ) (π : Equiv.Perm (Fin (m + 1))) (l : Fin (m + 1) → ℚ) : (mA m).Reach l (l ∘ π) := by
  refine Model.reach_perm (fun a l => ?_) π l
  have := (mA m).refl_eq_swap (i := a) (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne)
    (by funext k; exact congrFun (castZ_ss _ _) k) rfl l
  rw [← this]; exact Model.Reach.single l a


/-! ### Translation moves -/

namespace Model

variable {M : Model J r}

/-- `x` is a move: `l ↦ l + x` is reachable from every point. -/
def IsMove (M : Model J r) (x : Fin r → ℚ) : Prop := ∀ l, M.Reach l (l + x)

lemma isMove_zero : M.IsMove 0 := fun l => by rw [add_zero]; exact Reach.rfl' l

lemma IsMove.add {x y : Fin r → ℚ} (hx : M.IsMove x) (hy : M.IsMove y) : M.IsMove (x + y) := fun l => by
  have := (hx l).trans (hy (l + x)); rwa [add_assoc] at this

lemma IsMove.neg (h2 : ∀ i, dot (M.α i) (M.α i) = 2) {x : Fin r → ℚ} (hx : M.IsMove x) : M.IsMove (-x) :=
  fun l => by
    have := (hx (l + -x)).symm h2; rwa [neg_add_cancel_right] at this

lemma IsMove.nsmul {x : Fin r → ℚ} (hx : M.IsMove x) : ∀ k : ℕ, M.IsMove (k • x)
  | 0 => by rw [zero_smul]; exact isMove_zero
  | k + 1 => by rw [succ_nsmul]; exact (IsMove.nsmul hx k).add hx

lemma IsMove.zsmul (h2 : ∀ i, dot (M.α i) (M.α i) = 2) {x : Fin r → ℚ} (hx : M.IsMove x) (k : ℤ) :
    M.IsMove (k • x) := by
  rcases Int.eq_nat_or_neg k with ⟨k, rfl | rfl⟩
  · rw [natCast_zsmul]; exact hx.nsmul k
  · rw [neg_smul, natCast_zsmul]; exact (hx.nsmul k).neg h2

lemma IsMove.sum {ι : Type*} (s : Finset ι) {x : ι → Fin r → ℚ} (hx : ∀ i ∈ s, M.IsMove (x i)) :
    M.IsMove (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact isMove_zero
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (hx a (mem_insert_self a s)).add (ih fun i hi => hx i (mem_insert_of_mem hi))

/-- Moves are transported by reachable additive bijections. -/
lemma IsMove.map {g h : (Fin r → ℚ) → (Fin r → ℚ)} (hadd : ∀ a b, g (a + b) = g a + g b)
    (hgh : ∀ l, g (h l) = l) (hg : ∀ l, M.Reach l (g l)) (hh : ∀ l, M.Reach l (h l)) {x : Fin r → ℚ}
    (hx : M.IsMove x) : M.IsMove (g x) := fun l => by
  have := ((hh l).trans (hx (h l))).trans (hg _)
  rwa [hadd, hgh] at this

/-- Moves are transported by reachable coordinate permutations. -/
lemma IsMove.perm {n : ℕ} {M : Model J (n + 1)} (hp : ∀ (π : Equiv.Perm (Fin (n + 1))) l, M.Reach l (l ∘ π))
    (π : Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) → ℚ} (hx : M.IsMove x) : M.IsMove (x ∘ π) :=
  hx.map (g := fun l => l ∘ π) (h := fun l => l ∘ π.symm) (fun _ _ => rfl)
    (fun l => by funext k; simp) (hp π) (hp π.symm)

end Model

/-! ### `Ã_n` -/

/-- Offsets of an affine model: `−L` at the affine node `none`. -/
def cAff {F : Type*} (L : ℚ) : Option F → ℚ
  | none => -L
  | some _ => 0

/-- Roots of `Ã_n`: finite part `A_n`, affine root `α_none = u_n − u_0 = −θ`. -/
def atZ (n : ℕ) : Option (Fin n) → Fin (n + 1) → ℤ
  | some i => aZ n i
  | none => Pi.single (Fin.last n) 1 - Pi.single 0 1

/-- Coweights of the finite part of `Ã_n` (normalized to coordinate sum `0`). -/
def ωAt (n : ℕ) : Option (Fin n) → Fin (n + 1) → ℚ
  | some j => fun k => (if k.val ≤ j.val then 1 else 0) - ((j.val : ℚ) + 1) / (n + 1)
  | none => 0

/-- The null vector of `Ã_n` (all marks `1`). -/
def dAt (n : ℕ) : Option (Fin n) → ℤ := fun _ => 1

lemma gram_At_some (n : ℕ) (i j : Fin n) : gramZ (atZ n) (some i) (some j) = gramZ (aZ n) i j := rfl

lemma gram_At_none_some (n : ℕ) (i : Fin n) :
    gramZ (atZ n) none (some i) = -(if i.val + 1 = n then 1 else 0) - (if i.val = 0 then 1 else 0) := by
  rw [gramZ]; simp only [atZ]; rw [sumZ_ss]
  simp only [aZ, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_zero,
    Fin.val_last]
  have := i.isLt
  split_ifs <;> first | contradiction | omega

lemma gram_At_none (n : ℕ) (hn : 1 ≤ n) : gramZ (atZ n) none none = 2 := by
  rw [gramZ]; simp only [atZ]; rw [sumZ_ss]
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_zero, Fin.val_last]
  split_ifs <;> first | contradiction | omega

lemma affData_At (n : ℕ) (hn : 1 ≤ n) : AffData (gramZ (atZ n)) (dAt n) := by
  refine affData_of_coweight (ω := ωAt n) (j₀ := none) ?_ ?_ (fun _ => one_pos) rfl ?_ ?_ ?_
  · rintro (_ | i)
    · exact gram_At_none n hn
    · rw [gram_At_some]; exact (gcm_A n).diag i
  · rintro (_ | i) (_ | j) h
    · exact absurd rfl h
    · rw [gram_At_none_some]; split_ifs <;> omega
    · rw [gramZ_symm, gram_At_none_some]; split_ifs <;> omega
    · rw [gram_At_some]; exact (gcm_A n).off i j (fun e => h (by rw [e]))
  · intro t
    have h := congrFun (sum_chain n) t
    simp only [Finset.sum_apply] at h
    rw [Fintype.sum_option]
    simp only [dAt, one_mul, atZ, aZ]
    rw [h]; simp
  · rintro (_ | i) (_ | j) hi hj
    · exact absurd rfl hi
    · exact absurd rfl hi
    · exact absurd rfl hj
    · simp only [atZ, aZ, castZ_ss, dot_ss, ωAt, Fin.val_castSucc, Fin.val_succ, Option.some.injEq]
      by_cases h : i = j
      · subst h; simp
      · have : i.val ≠ j.val := fun h' => h (Fin.ext h')
        rw [if_neg h]; split_ifs <;> (try ring_nf) <;> omega
  · rintro (_ | j) hj
    · exact absurd rfl hj
    · simp only [atZ, castZ_ss, dot_ss, ωAt, Fin.val_last, Fin.val_zero, dAt]
      rw [if_neg (by omega), if_pos (by omega)]; ring

/-- The model of `Ã_n` at level `−L`. -/
def mAt (n : ℕ) (L : ℚ) : Model (Option (Fin n)) (n + 1) := ofZ (atZ n) (cAff L)

lemma two_At (n : ℕ) (hn : 1 ≤ n) (L : ℚ) (i : Option (Fin n)) : dot ((mAt n L).α i) ((mAt n L).α i) = 2 := by
  have := isGram_ofZ (atZ n) (cAff L) i i
  rw [(affData_At n hn).gcm.diag i] at this
  rw [mAt, ← this]; norm_num

lemma reach_At_perm (n : ℕ) (L : ℚ) (π : Equiv.Perm (Fin (n + 1))) (l : Fin (n + 1) → ℚ) :
    (mAt n L).Reach l (l ∘ π) := by
  refine Model.reach_perm (fun a l => ?_) π l
  have := (mAt n L).refl_eq_swap (i := some a) (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne)
    (by funext k; exact congrFun (castZ_ss _ _) k) rfl l
  rw [← this]; exact Model.Reach.single l (some a)

/-- The basic translation of `Ã_n`: `l ↦ l + L(u_0 − u_n)` (fire the affine node, then swap `0, n`). -/
lemma move_At_basic (n : ℕ) (hn : 1 ≤ n) (L : ℚ) :
    (mAt n L).IsMove (L • (Pi.single 0 1 - Pi.single (Fin.last n) 1)) := by
  intro l
  have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by rw [Ne, Fin.ext_iff]; simp; omega
  have hco : (mAt n L).coord l none = l (Fin.last n) - l 0 - L := by
    simp only [Model.coord, mAt, ofZ, atZ, castZ_ss, dot_ss, cAff]; ring
  have := (Model.Reach.single (M := mAt n L) l none).trans (reach_At_perm n L (Equiv.swap 0 (Fin.last n)) _)
  convert this using 1
  funext k
  simp only [Model.refl, hco, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  simp only [mAt, ofZ, atZ, castZ_ss, Pi.sub_apply, Equiv.swap_apply_def]
  by_cases hk0 : k = 0
  · subst hk0; simp [Pi.single_apply, h0, h0.symm]; ring
  · by_cases hkn : k = Fin.last n
    · subst hkn; simp [Pi.single_apply, h0, h0.symm, hk0]; ring
    · simp [Pi.single_apply, hk0, hkn]

/-- **Lemma 6.2(c) for `Ã_n`.** Translations by `L k`, `Σ k = 0`, are reachable. -/
lemma move_At (n : ℕ) (hn : 1 ≤ n) (L : ℚ) (k : Fin (n + 1) → ℤ) (hk : ∑ a, k a = 0) :
    (mAt n L).IsMove (L • fun t => (k t : ℚ)) := by
  have h2 := two_At n hn L
  have hw : ∀ a, (mAt n L).IsMove (L • (Pi.single a 1 - Pi.single (Fin.last n) 1)) := by
    intro a
    by_cases ha : a = Fin.last n
    · subst ha; rw [sub_self, smul_zero]; exact Model.isMove_zero
    · have := (move_At_basic n hn L).perm (reach_At_perm n L) (Equiv.swap 0 a)
      convert this using 1
      funext t
      have h0 : (0 : Fin (n + 1)) ≠ Fin.last n := by rw [Ne, Fin.ext_iff]; simp; omega
      simp only [Function.comp_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, Equiv.swap_apply_def]
      by_cases ht : t = 0
      · subst ht; by_cases ha0 : a = 0
        · subst ha0; simp [h0]
        · simp [ha0, Ne.symm ha0, h0, ha]
      · by_cases hta : t = a
        · subst hta; simp [ht, ha, h0]
        · simp [ht, hta]
  have hdec : (L • fun t => (k t : ℚ)) = ∑ a, k a • (L • (Pi.single a 1 - Pi.single (Fin.last n) 1)) := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
    simp only [Pi.single_apply, smul_eq_mul, zsmul_eq_mul]
    have hk' : ∑ a, (k a : ℚ) = 0 := by exact_mod_cast hk
    have e1 : ∑ a, (k a : ℚ) * (L * ((if t = a then 1 else 0) - if t = Fin.last n then 1 else 0)) =
        ∑ a, (if t = a then L * k a else 0) - (L * if t = Fin.last n then 1 else 0) * ∑ a, (k a : ℚ) := by
      rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun a _ => ?_; split_ifs <;> ring
    rw [e1, sum_ite_eq, if_pos (mem_univ _), hk']; ring
  rw [hdec]
  exact Model.IsMove.sum _ fun a _ => (hw a).zsmul h2 (k a)

end QuiverMutation.SimpleDesc.EvictCoord
