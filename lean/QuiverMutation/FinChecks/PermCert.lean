import Mathlib

/-!
# The permutation certificates of the 27-vertex platform (wiki CONSTRUCTIONS "27-vertex F₂×F₂ platform")

`docs/kernel-descent/perm_certificates_check.py` (`prover-logs/improved-gadget-3.txt` lines ~19200 and
~22600).  Permutations of `{1, …, n}` are represented by their value tables `Fin n → Fin n` (point `k` is
`k − 1`), composed right to left (`pmul p q = p ∘ q`), as in the script; `isPerm` checks bijectivity and
`pinv` is the inverse table.  These are the exact permutation computations of the script; their use in the
platform argument (leaf relations, normal forms) is [paper] and not formalized here.

* Eight-point model `T ↦ (7 8)`, `G ↦ (1 2 3 7)(4 5 6 8)`: `K = {1, c, d, cd}` (`g₁ = t g t⁻¹`,
  `c = [g, g₁] = (2 5)(7 8)`, `d = [g₁, c] = (1 4)(2 5)(3 6)(7 8)`) is a Klein four-group, normal in `⟨t, g⟩`,
  fixed pointwise by conjugation with `t` and with `s = (1 3)(4 6)`; conjugation by `g` fixes `d` and maps
  `c ↦ cd`; `s t s⁻¹ = t`, `s g s⁻¹ = g⁻¹`.
* Four-point certificate `T ↦ (1 2 3 4)`, `G ↦ (1 2 4 3)`, `G_i = Tⁱ G T⁻ⁱ`: `G_{i+1} G_{i−1} = 1`,
  `G_{i+1}² G_{i−1}² = 1`; the images of `w`, `θ(w)`, `r`, `θ(Gr)Gr` are `(1 4 2)`, `(1 2 3)`, `(1 3)(2 4)`,
  `(1 4)(2 3)` (in particular nontrivial).
-/

namespace FinChecks

/-- Permutation tables. -/
abbrev PT (n : ℕ) := Fin n → Fin n

def pmul {n : ℕ} (p q : PT n) : PT n := fun i => p (q i)
def pinv {n : ℕ} (p : PT n) : PT n := fun i => ((List.finRange n).find? fun j => p j = i).getD i
def pid {n : ℕ} : PT n := id
def ppow {n : ℕ} (p : PT n) : ℕ → PT n
  | 0 => pid
  | k + 1 => pmul (ppow p k) p
def pcomm {n : ℕ} (x y : PT n) : PT n := pmul (pmul (pmul x y) (pinv x)) (pinv y)
def pconj {n : ℕ} (z x : PT n) : PT n := pmul (pmul z x) (pinv z)
def isPerm {n : ℕ} (p : PT n) : Prop := Function.Bijective p

instance {n : ℕ} (p : PT n) : Decidable (isPerm p) := by unfold isPerm; infer_instance

section Eight

def t8 : PT 8 := ![0, 1, 2, 3, 4, 5, 7, 6]
def g8 : PT 8 := ![1, 2, 6, 4, 5, 7, 0, 3]
def s8 : PT 8 := ![2, 1, 0, 5, 4, 3, 6, 7]
def g8₁ : PT 8 := pconj t8 g8
def c8 : PT 8 := pcomm g8 g8₁
def d8 : PT 8 := pcomm g8₁ c8

theorem perms8 : isPerm t8 ∧ isPerm g8 ∧ isPerm s8 ∧ pmul t8 (pinv t8) = pid ∧ pmul g8 (pinv g8) = pid ∧
    pmul s8 (pinv s8) = pid ∧ pmul (pinv g8) g8 = pid := by decide +kernel

/-- The identity of `S₈`. -/
def k1 : PT 8 := pid
/-- `K = {1, c, d, cd}`: `c = (2 5)(7 8)`, `d = (1 4)(2 5)(3 6)(7 8)`, `cd = (1 4)(3 6)`. -/
def kc : PT 8 := ![0, 4, 2, 3, 1, 5, 7, 6]
def kd : PT 8 := ![3, 4, 5, 0, 1, 2, 7, 6]
def kcd : PT 8 := ![3, 1, 5, 0, 4, 2, 6, 7]

theorem g8₁_eq : g8₁ = ![1, 2, 7, 4, 5, 6, 3, 0] := by decide +kernel
theorem c8_eq : c8 = kc := by unfold c8; rw [g8₁_eq]; decide +kernel
theorem d8_eq : d8 = kd := by unfold d8; rw [g8₁_eq, c8_eq]; decide +kernel
theorem cd8_eq : pmul c8 d8 = kcd := by rw [c8_eq, d8_eq]; decide +kernel

/-- `K` is a Klein four-group (multiplication table; all elements are involutions; distinct). -/
theorem K8_klein : pmul k1 k1 = k1 ∧ pmul k1 kc = kc ∧ pmul k1 kd = kd ∧ pmul k1 kcd = kcd ∧ pmul kc k1 = kc ∧ pmul kc kc = k1 ∧ pmul kc kd = kcd ∧ pmul kc kcd = kd ∧ pmul kd k1 = kd ∧ pmul kd kc = kcd ∧ pmul kd kd = k1 ∧ pmul kd kcd = kc ∧ pmul kcd k1 = kcd ∧ pmul kcd kc = kd ∧ pmul kcd kd = kc ∧ pmul kcd kcd = k1 ∧ [k1, kc, kd, kcd].Nodup := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Conjugation by `t` fixes `K` pointwise; by `g` it fixes `d` and maps `c ↦ cd` (so `K ⊴ ⟨t, g⟩`). -/
theorem K8_conj_t : pconj t8 k1 = k1 ∧ pconj t8 kc = kc ∧ pconj t8 kd = kd ∧ pconj t8 kcd = kcd := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem K8_conj_g : pconj g8 k1 = k1 ∧ pconj g8 kc = kcd ∧ pconj g8 kd = kd ∧ pconj g8 kcd = kc := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `s = (1 3)(4 6)` fixes `t`, inverts `g` and fixes `K` pointwise. -/
theorem s8_props : pconj s8 t8 = t8 ∧ pconj s8 g8 = pinv g8 ∧ pconj s8 k1 = k1 ∧ pconj s8 kc = kc ∧ pconj s8 kd = kd ∧ pconj s8 kcd = kcd := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `[g, g₁] = c ∈ K`. -/
theorem comm_mem_K8 : pcomm g8 g8₁ = kc := c8_eq

end Eight

section Four

def T4p : PT 4 := ![1, 2, 3, 0]
def G4p : PT 4 := ![1, 3, 0, 2]
def Gi4 (i : ℕ) : PT 4 := pconj (ppow T4p i) G4p

theorem leaf_relations : ∀ i : Fin 4, pmul (Gi4 (i + 1)) (Gi4 (i + 3)) = pid ∧
    pmul (pmul (Gi4 (i + 1)) (Gi4 (i + 1))) (pmul (Gi4 (i + 3)) (Gi4 (i + 3))) = pid := by decide +kernel

/-- `w = [α([T⁴, G]), T G T⁻¹]` with `α : T ↦ GT, G ↦ G⁻¹`. -/
def w4 : PT 4 := pcomm (pcomm (ppow (pmul G4p T4p) 4) (pinv G4p)) (pconj T4p G4p)
/-- `θ(w)` with `θ : T ↦ T⁻¹, G ↦ G⁻¹`. -/
def thw4 : PT 4 :=
  pcomm (pcomm (ppow (pmul (pinv G4p) (pinv T4p)) 4) G4p) (pconj (pinv T4p) (pinv G4p))
def r4 : PT 4 := pmul w4 (pinv thw4)
def root4 : PT 4 := pmul (pmul (pinv G4p) (pmul thw4 (pinv w4))) (pmul G4p r4)

theorem four_point_certificate : w4 = ![3, 0, 2, 1] ∧ thw4 = ![1, 2, 0, 3] ∧
    r4 = ![2, 3, 0, 1] ∧ root4 = ![3, 2, 1, 0] ∧ root4 ≠ pid := by
  decide +kernel

end Four

end FinChecks
