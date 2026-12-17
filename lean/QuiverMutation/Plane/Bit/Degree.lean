import QuiverMutation.Plane.Bit.Driver
/-! Syntactic polynomial certification of the *actual* bill. Evaluate the
same expression in graded bounds. Equality to `cell` is checked by `rfl`;
the degree computation and the estimate use no tactic-side arithmetic. -/
namespace QuiverMutation.Plane.Bit
namespace Grade
structure G where
  fn : ℕ → ℕ → ℕ
  deg : ℕ
  ok : ∀ n s z : ℕ, 1 ≤ z → n ≤ z → s ≤ z → fn n s ≤ fn 1 1 * z^deg

def X : G := ⟨fun n _ => n,1,fun n s z _ h _ => by simpa using h⟩
def Y : G := ⟨fun _ s => s,1,fun n s z _ _ h => by simpa using h⟩
instance (k : ℕ) : OfNat G k := ⟨⟨fun _ _ => k,0,by simp⟩⟩
instance : Add G where
  add a b := ⟨fun n s => a.fn n s+b.fn n s,max a.deg b.deg,by
    intro n s z hz hn hs
    rw [Nat.add_mul]
    exact Nat.add_le_add ((a.ok n s z hz hn hs).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hz (le_max_left _ _)))) ((b.ok n s z hz hn hs).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hz (le_max_right _ _))))⟩
instance : Mul G where
  mul a b := ⟨fun n s => a.fn n s*b.fn n s,a.deg+b.deg,by
    intro n s z hz hn hs
    refine (Nat.mul_le_mul (a.ok n s z hz hn hs) (b.ok n s z hz hn hs)).trans ?_
    rw [pow_add];exact le_of_eq (by ring)⟩
instance : Pow G ℕ where
  pow a k := ⟨fun n s => a.fn n s^k,a.deg*k,by
    intro n s z hz hn hs
    have e := Nat.pow_le_pow_left (a.ok n s z hz hn hs) k
    rwa [mul_pow,←pow_mul] at e⟩

def ePhiE (n s : G) : G := n * (n + s + 2)
def aS (n s : G) : G := n * (n + s + 3) + 1
def bB (n s : G) : G := (n * (n + s + 3) + 2) * n
def cMut (n : G) : G := 16 * n * n
def cAnc (n : G) : G := 2 * n ^ 3 + 3 * n ^ 2 + 2 * n
def cSrc (n : G) : G := cAnc n + n + n * (2 * n + 1)
def cPick (n : G) : G := 2 * n + n * (cAnc n + 2 * n + 2)
def cCheck (n : G) : G := n * (cAnc n + n + 2) + 2 * n * n
def fuel (n : G) : G := n ^ 3 + 1
def cRound (n : G) : G := cPick n + (n + 1) * (cSrc n + cMut n) + cMut n
def cExt (n : G) : G := (n + 2) * (fuel n * cRound n) + 3 * n + cCheck n
def boxExp (n s : G) : G :=
  let d := (1+n+(s+1))*(2*n)
  let h := d*(5*n)
  let m := 2*n+h*(3*n)
  d + (s+1)*n + (1+(n+d)+m)*2
def normExp (n s : G) : G := n+(1+(n+(s+(n+bB n s))))
def widthPoly (n s : G) : G :=
  (boxExp n s+1) + (normExp n s+1) + (aS n s+1) * (n*(n*n))
def sweepPoly (n s : G) : G := (1+n*(n*widthPoly n s+1)) * (n*n+1)
def charW (n s : G) : G := n+1+bB n s
def derivW (n s : G) : G := (n+1)+(n+1)+bB n s
def work (n s : G) : G := n+s+boxExp n s+1
def probeW (w : G) : G := 6*w+6
def W (n s : G) : G := charW n s + derivW n s + (n*n+normExp n s) +
   (n*(n*n)+(probeW (work n s)+normExp n s))
def xBits (s a : G) : G := s+a*s
def loopW (n s a : G) : G := 2+a+s+xBits s a+(xBits s a)*n + (2+a+(1+2*a)*n)+3
def exactW (n s a k : G) : G :=
  12 + s + a + k + n + (s+1)*(a+k+8) + loopW n s a
def exactBlock (n s a k : G) : G := 64*(n+s+4)^3 * (8*(exactW n s a k+2))^3
def exactBill (n s a : G) : G := (loopW n s a+2) * exactBlock n s a (loopW n s a)
def block (n s : G) : G :=
  128 * (n+4)^5 * (W n s+1) * (n+s+W n s+widthPoly n s+aS n s+10)^2
def bill (n s : G) : G := exactBill n (W n s) (aS n s)
def crossBill (D n w C : G) : G := D + ((w+7)*C + 5*(n*C))
def paid (D n w C : G) : G := D + n*(n*C) + (2*C+n*crossBill D n w C)
def descendBill (n s : G) : G :=
  let D := block n s
  let C := D + bill n s
  D + (n*C + (sweepPoly n s * paid D n (work n s) C + D))
def buildBill (D n s : G) : G := D + (384 * (n+1)^8 * (ePhiE n s+2)^2 +
    576 * (n+1)^8 * (ePhiE n s+2)^2)
def onBill (n s : G) : G :=
  let b := bill n s
  buildBill (block n s) n s + (block n s + (b + (b + (n*b + (b + descendBill n s)))))
def inputW (n s : G) : G := 2*n+s+4
def momentW (N s : G) : G := s + (N+1)*(s+N)
def perLevel (N s : G) : G := momentW N s + N + 2
def berkW (N s n : G) : G := 1 + n*perLevel N s
def laurentW (n s : G) : G := berkW n (inputW n s) n
def scans (n s : G) : G := 128*(n+3)^5*(n+s+laurentW n s+4)^2
def levelBill (k L : G) : G := 32 * (k+3)^5 * (2*L+4)^4
def detBill (n L : G) : G := (n+1)*levelBill n L
def colBill (n s : G) : G := let w := laurentW n s; detBill n w + exactBill n w (aS n s)
def findBill (n s : G) : G :=
  scans n s + (detBill n (laurentW n s) + n * colBill n s)
def treeBlock (n s : G) : G := 32*(n+2)^4*(n+s+3)^2
def treeBill (n s : G) : G := let d := treeBlock n s; n*(n*(d+2*n*d))
def detW (n s : G) : G := n*n+s*n
def ratW (n s : G) : G := n+s+detW n s
def pivotBill (n e : G) : G := 256*(n+2)^4*(4*(e+2)+n)^3
def gameWord (n : G) : G := (8+4*n)^2
def partBill (n s : G) : G := scans n s + (treeBill n s + (n*pivotBill n (2*(ratW n (s+1)+1)) +
  ((findBill n s + onBill n s) + cExt n * gameWord n)))
def splitBill (n s : G) : G := 32*(n+2)^5 * (s+n+3)^2
def cell (n s : G) : G := splitBill n s + partBill n s

end Grade
open Grade (X Y)
set_option maxRecDepth 8000 in
lemma graded (i j) : (Grade.cell X Y).fn i j = cell i j := rfl
end QuiverMutation.Plane.Bit

namespace QuiverMutation.Plane
open Bit

/-- The leading constant in our coarse majorization (twice the total
coefficient mass of the one-component budget). -/
def bitFactor : ℕ := 128576567597543894407548489978958997499002840992

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem cell_degree {i j z : ℕ} (hz : 1 ≤ z) (hi : i ≤ z) (hj : j ≤ z) :
    cell i j ≤ cell 1 1 * z ^ 66 := by
  have h := (Grade.cell Grade.X Grade.Y).ok i j z hz hi hj
  rw [graded,graded,show (Grade.cell Grade.X Grade.Y).deg = 66 by rfl] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
lemma factor_eq : cell 1 1 + cell 1 1 = bitFactor := by decide +kernel

theorem directC_bit_bound {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    (directC B).cost ≤ bitFactor * (n+(maxAbs B).size+3)^67 := by
  let z := n+(maxAbs B).size+3
  have hz : 1 ≤ z := by unfold z;omega
  have hn : n ≤ z := by unfold z;omega
  have hs : (maxAbs B).size ≤ z := by unfold z;omega
  apply (components_cost (fun _ _ hi hj => cell_degree hz hi hj) n B hb hn hs).trans
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [←Nat.add_mul,factor_eq]
  change z*(bitFactor*z^66) ≤ bitFactor*z^67
  rw [mul_comm z, mul_assoc, pow_succ _ 66]

/-- End-to-end correctness and bit-tick bound, *including* negative inputs.
This concerns the instrumented algorithm and its documented charges, not
an instruction count for the Lean interpreter or `plane.py`. -/
theorem direct_in_P {n : ℕ} {B : Mat n} (hb : IsSkew B) :
    ((directC B).val = true ↔ MutationAcyclic B) ∧
    (directC B).cost ≤ (n+(maxAbs B).size+3)^169 := by
  refine ⟨directC_iff hb,(directC_bit_bound hb).trans ?_⟩
  have h : bitFactor ≤ 3^102 := by decide +kernel
  have hh : 3 ≤ n+(maxAbs B).size+3 := by omega
  rw [show (169:ℕ) = 102+67 from rfl,pow_add]
  exact Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_left hh _))
end QuiverMutation.Plane
