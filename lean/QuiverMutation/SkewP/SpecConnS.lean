import QuiverMutation.SkewP.SpecUnfoldS

/-!
# The unfolded quiver is connected when the symmetrizer is primitive (SKEWP, M3)

Let `IsSymz d B`, `B` connected, and `gcd_i d_i = 1`. Then `Bt d B` is connected (`isConnected_Bt`).

Proof. Fix `v₀ = (i₀, 0)` and let `Z_j = {z ∈ ℤ | (j, z mod d_j) is reachable from v₀}`.
* An edge `j – k` of `B` joins `(j, z mod d_j)` and `(k, z mod d_k)` (both residues are `≡ z` modulo
  `gcd(d_j, d_k)`), so a path of `B` from `i₀` to `j` gives `Z_{i₀} = Z_j`.
* `Z_j` is closed under adding multiples of `d_j` (the residue does not change). Hence `Z_{i₀}` is closed under
  adding multiples of every `d_j`; it contains `0`, and `1 = Σ c_j d_j` (Bezout), so `Z_{i₀} = ℤ`. Thus every
  vertex `(j, y)` is reachable.
-/

namespace QuiverMutation.SkewP

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- Bezout over a finite family. -/
lemma exists_sum_eq_gcd (d : Fin n → ℤ) (s : Finset (Fin n)) : ∃ c : Fin n → ℤ, ∑ j ∈ s, c j * d j = s.gcd d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨c, hc⟩ := ih
    set g := s.gcd d
    refine ⟨fun j => if j = a then Int.gcdA (d a) g else Int.gcdB (d a) g * c j, ?_⟩
    have hB : (Finset.gcd (insert a s) d) = d a * Int.gcdA (d a) g + g * Int.gcdB (d a) g := by
      rw [Finset.gcd_insert, ← Int.coe_gcd, Int.gcd_eq_gcd_ab]
    rw [hB, Finset.sum_insert has]
    beta_reduce
    rw [if_pos rfl]
    have hs : ∑ x ∈ s, (if x = a then Int.gcdA (d a) g else Int.gcdB (d a) g * c x) * d x =
        g * Int.gcdB (d a) g := by
      rw [← hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hja : j ≠ a := fun e => has (e ▸ hj)
      rw [if_neg hja]; ring
    rw [hs]; ring

/-- A set of integers containing `0` and closed under adding multiples of every `d_j` is everything, when
`gcd d = 1`. -/
lemma all_of_closed (hg : Finset.univ.gcd d = 1) {Z : Set ℤ} (h0 : (0 : ℤ) ∈ Z)
    (hcl : ∀ z ∈ Z, ∀ (j : Fin n) (t : ℤ), z + t * d j ∈ Z) (z : ℤ) : z ∈ Z := by
  classical
  obtain ⟨c, hc⟩ := exists_sum_eq_gcd d Finset.univ
  rw [hg] at hc
  have key : ∀ s : Finset (Fin n), ∑ j ∈ s, (z * c j) * d j ∈ Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h0
    | @insert a s has ih => rw [Finset.sum_insert has, add_comm]; exact hcl _ ih a _
  have := key Finset.univ
  have e : ∑ j, (z * c j) * d j = z := by
    rw [show (∑ j, (z * c j) * d j) = z * ∑ j, c j * d j by rw [Finset.mul_sum]; congr 1; ext j; ring, hc,
      mul_one]
  rwa [e] at this

/-- The residue of `z` modulo `d_j`, as a vertex of the orbit `O_j`. -/
def res (h : IsSymz d B) (j : Fin n) (z : ℤ) : Fin (dn d j) :=
  ⟨(z % d j).toNat, by
    have hd := h.pos j
    have h1 := Int.emod_nonneg z hd.ne'
    have h2 := Int.emod_lt_of_pos z hd
    have := dn_cast h j
    omega⟩

lemma res_cast (h : IsSymz d B) (j : Fin n) (z : ℤ) : ((res h j z : ℕ) : ℤ) = z % d j := by
  have := Int.emod_nonneg z (h.pos j).ne'
  simp only [res]; omega

lemma res_add (h : IsSymz d B) (j : Fin n) (z t : ℤ) : res h j (z + t * d j) = res h j z := by
  apply Fin.ext
  have e1 := res_cast h j (z + t * d j)
  have e2 := res_cast h j z
  rw [Int.add_mul_emod_self_right] at e1
  omega

lemma res_val (h : IsSymz d B) (j : Fin n) (y : Fin (dn d j)) : res h j (y : ℤ) = y := by
  apply Fin.ext
  have e := res_cast h j (y : ℤ)
  have hy : ((y : ℕ) : ℤ) < d j := by have := y.2; rw [← dn_cast h j]; exact_mod_cast this
  rw [Int.emod_eq_of_lt (by positivity) hy] at e
  exact_mod_cast e

/-- Adjacency in the unfolded quiver. -/
lemma adj_Bt (h : IsSymz d B) {j k : Fin n} (hjk : j ≠ k) (hB : B j k ≠ 0) (x : Fin (dn d j))
    (y : Fin (dn d k)) (hxy : (x : ℕ) ≡ (y : ℕ) [MOD gc d j k]) :
    Adj (Bt d B) ((eL d).symm ⟨j, x⟩) ((eL d).symm ⟨k, y⟩) := by
  have hm : mlt d B j k ≠ 0 := fun e => hB (by
    have := mlt_mul h j k; rw [e, zero_mul] at this; exact abs_eq_zero.1 this.symm)
  have hA : Atil d B ⟨j, x⟩ ⟨k, y⟩ ≠ 0 := by
    have hne : (⟨j, x⟩ : UV d) ≠ ⟨k, y⟩ := fun e => hjk (congrArg Sigma.fst e)
    simp only [Atil, if_neg hne, if_neg hjk, if_pos hxy]
    exact neg_ne_zero.2 hm
  have hob : ob (d := d) ((eL d).symm ⟨j, x⟩) = j := by simp [ob]
  have hob' : ob (d := d) ((eL d).symm ⟨k, y⟩) = k := by simp [ob]
  unfold Adj Bt
  rw [hob, hob']
  simp only [Equiv.apply_symm_apply]
  rcases lt_or_gt_of_ne hjk with hl | hl
  · rw [if_pos hl]; exact neg_ne_zero.2 hA
  · rw [if_neg (not_lt.2 hl.le), if_pos hl]; exact hA

lemma adj_Bt_symm (h : IsSymz d B) {a b : Fin (NL d)} (hab : Adj (Bt d B) a b) : Adj (Bt d B) b a := by
  unfold Adj at *; rw [Bt_skew h]; exact neg_ne_zero.2 hab

lemma adj_symm_of (h : IsSymz d B) {i j : Fin n} (hij : Adj B i j) : Adj B j i := by
  unfold Adj at *
  intro e; apply hij
  have := h.2 i j; rw [e, mul_zero, neg_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (h.pos i).ne'

/-- **The unfolding of a connected `B` with primitive symmetrizer is connected.** -/
theorem isConnected_Bt (h : IsSymz d B) (hconn : IsConnected B) (hg : Finset.univ.gcd d = 1) :
    IsConnected (Bt d B) := by
  classical
  -- reachability from a base vertex
  intro a b
  set i0 := ob (d := d) a with hi0
  set v0 : Fin (NL d) := (eL d).symm ⟨i0, res h i0 0⟩
  let R := Relation.ReflTransGen (Adj (Bt d B)) v0
  let Z : Fin n → Set ℤ := fun j => {z | R ((eL d).symm ⟨j, res h j z⟩)}
  -- an edge of `B` transfers membership
  have hedge : ∀ j k, Adj B j k → ∀ z ∈ Z j, z ∈ Z k := by
    intro j k hjk z hz
    have hne : j ≠ k := by rintro rfl; exact hjk (h.diag j)
    refine Relation.ReflTransGen.tail hz (adj_Bt h hne hjk _ _ ?_)
    rw [← Int.natCast_modEq_iff, res_cast, res_cast]
    have hgj : ((gc d j k : ℕ) : ℤ) ∣ d j := by rw [← dn_cast h j]; exact_mod_cast Nat.gcd_dvd_left _ _
    have hgk : ((gc d j k : ℕ) : ℤ) ∣ d k := by rw [← dn_cast h k]; exact_mod_cast Nat.gcd_dvd_right _ _
    show (z % d j) % _ = (z % d k) % _
    rw [Int.emod_emod_of_dvd z hgj, Int.emod_emod_of_dvd z hgk]
  -- paths of `B` transfer membership both ways
  have hpath : ∀ j k, Relation.ReflTransGen (Adj B) j k → ∀ z, (z ∈ Z j ↔ z ∈ Z k) := by
    intro j k hp
    induction hp with
    | refl => exact fun z => Iff.rfl
    | tail _ hbc ih =>
      exact fun z => (ih z).trans ⟨hedge _ _ hbc z, hedge _ _ (adj_symm_of h hbc) z⟩
  have hZ0 : (0 : ℤ) ∈ Z i0 := Relation.ReflTransGen.refl
  have hcl : ∀ z ∈ Z i0, ∀ (j : Fin n) (t : ℤ), z + t * d j ∈ Z i0 := by
    intro z hz j t
    have hzj : z ∈ Z j := (hpath i0 j (hconn i0 j) z).1 hz
    have : z + t * d j ∈ Z j := by
      show R _; rw [res_add]; exact hzj
    exact (hpath i0 j (hconn i0 j) _).2 this
  have hall : ∀ c : Fin (NL d), R c := by
    intro c
    have hy : ((eL d c).2 : ℤ) ∈ Z (eL d c).1 :=
      (hpath i0 _ (hconn i0 _) _).1 (all_of_closed hg hZ0 hcl _)
    have hR : R ((eL d).symm ⟨(eL d c).1, res h (eL d c).1 ((eL d c).2 : ℤ)⟩) := hy
    rw [res_val, Sigma.eta, Equiv.symm_apply_apply] at hR
    exact hR
  exact (Relation.ReflTransGen.symmetric (fun x y hxy => adj_Bt_symm h hxy) (hall a)).trans (hall b)

end QuiverMutation.SkewP
