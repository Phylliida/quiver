import QuiverMutation.TwoPages.Reader

/-! ## Operand sizes and charges for the grid reader

The estimates hold before interpreting any sign, in particular on a
negative input, a failed trial or a failed quotient search. The width
covers both offset polynomials as well as the cleared grid denominator.
-/
namespace QuiverMutation.TwoPages
open Plane Plane.Bit Plane.Laurent Costed Exact Matrix Dyadic
variable {n s w k : ℕ} {p : Poly} {v : Vec n}

lemma scale_span (h : Span k p) {c : ℤ} (hc : near w c) : Span (k+w) (LP.scale c p) := by
  refine ⟨by rw [length_scale];exact h.len.trans (Nat.le_add_right ..),?_⟩
  rw [lnorm_scale,add_comm k,pow_add]
  exact mul_le_mul hc h.mag (Exact.lnorm_nonneg p) (by positivity)

lemma shift_span (h : Span k p) : Span (k+2) (0::0::p) := by
  refine ⟨by simpa using h.len,?_⟩
  simpa [lnorm_cons] using (h.mono (by omega : k ≤ k+2)).mag

lemma rank_near (n : ℕ) : near (n+2) ((n:ℤ)+2) := by
  rw [near,abs_of_nonneg (by positivity)]
  exact_mod_cast (Nat.lt_two_pow_self (n:=n+2)).le

lemma trial_span (B : Mat n) (o : Equiv.Perm (Fin n)) (a i : Fin n) (j : Fin (n+1)) :
    Span (n*n + normExp n (maxAbs B).size + (n+6)) (polys (companionAt B o) a j i) := by
  let h := sgnR (companionAt B o) (kernelPoly (companionAt B o) a a)
  let c : ℤ := if h = -1 then -1 else 1
  have r := rank_near n
  have l : near (n+2) ((n:ℤ)+1-j.val) := by unfold near;rw [abs_le];have := (abs_le.mp r).2;omega
  have u : near (n+2) ((j.val:ℤ)+1) := by unfold near;rw [abs_le];have := (abs_le.mp r).2;omega
  have v := (kernel_span B o a i).sign c (by unfold c;split <;> norm_num)
  let k := n*n + normExp n (maxAbs B).size
  have right := ((scale_span v l).mono (show k+(n+2) ≤ k+(n+2)+2 by omega)).add
    (shift_span (scale_span v u))
  have left := scale_span (kernel_span B o i a) r
  exact ((left.mono (show k+(n+2) ≤ k+(n+2)+2+1 by omega)).add right).mono
    (show k+(n+2)+2+1+1 ≤ k+(n+6) by omega)

lemma arg_span (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (j : Fin (n+1))
    (hv : fits (probeW (work n (maxAbs B).size)) v) :
    let s := (maxAbs B).size
    Span (n*n+normExp n s+(n+6)+probeW (work n s)+n) (argument (polys (companionAt B o) a j) v) :=
  Span.sum (fun i => scale_span (trial_span B o a i j) (hv i))

lemma const_span {c : ℤ} (hk : 1 ≤ k) (h : near k c) : Span k [c] :=
  ⟨hk,by simpa [lnorm] using (show |c| ≤ (2:ℤ)^k from h)⟩

lemma all_span (h : Span (n*n+normExp n s+(n+6)+probeW (work n s)+n) p) :
    Span (spanW n s) p ∧ Span (spanW n s) (lowerP n s p) ∧ Span (spanW n s) (upperP n s p) := by
  have e : near (boxExp n s) (cap n s:ℤ) := by simp [near,cap]
  have b := rank_near n
  let z := W n s + (n*n+normExp n s+(n+6)+probeW (work n s)+n)+(n+2)+boxExp n s
  have h' : Span z p := h.mono (by unfold z;omega)
  exact ⟨h'.mono (Nat.le_succ _),
    ((scale_span h e).mono (by unfold z;omega : _ ≤ z)).add
      (const_span (by unfold z;omega) (b.neg.mono (by unfold z;omega))),
    (h'.sign _ (by norm_num : |(-1:ℤ)|=1)).add
      (const_span (by unfold z;omega) ((b.mul e).mono (by unfold z;omega)))⟩

/-- A common upper charge for both kinds of calls. Exact bisection is
charged separately for each of the two comparisons in the long path. -/
def probeBill (n s : ℕ) := scratch n s + 2*exactBill n (spanW n s) (SelC.aS n s)

structure Affordable (q : Reader n) (w C : ℕ) : Prop where
  sign : Cheap q.sign w C
  test : ∀ x, fits (probeW w) x → (q.test x).cost ≤ C

lemma probe_cost (B : Mat n) (o : Equiv.Perm (Fin n)) {p : Poly}
    (h : Span (spanW n (maxAbs B).size) p) :
    let s := (maxAbs B).size
    (query s (data (companionAt B o)) p).cost ≤ exactBill n (spanW n s) (SelC.aS n s) :=
  query_cost ((char_span B o).mono (by unfold spanW W;omega)) h (Bit.radius B o)

theorem device_cost (B : Mat n) (o : Equiv.Perm (Fin n)) (a : Fin n) (j : Fin (n+1)) :
    let s := (maxAbs B).size
    Affordable (device (companionAt B o) s a j) (work n s) (probeBill n s) := by
  intro s
  constructor <;> intro v hv
  · have h := probe_cost B o (all_span (arg_span B o a j hv)).1
    simp only [device,reader,read_of,cost_bind,cost_tick,probeBill]
    exact Nat.add_le_add_left (h.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) _
  · obtain ⟨h,l,u⟩ := all_span (arg_span B o a j hv)
    simp only [device,reader,read_of,cost_bind,cost_tick,probeBill]
    apply Nat.add_le_add_left
    rw [two_mul,magnitude];split <;> simp only [cost_bind,cost_pure,add_zero]
    · exact (probe_cost B o h).trans (Nat.le_add_right _ _)
    · exact Nat.add_le_add (probe_cost B o l) (probe_cost B o u)
end QuiverMutation.TwoPages
