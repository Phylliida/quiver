import QuiverMutation.Plane.Bit.Probe
/-! Joint degree and bit bounds for every Berkowitz level. The bound is
additive in recursion depth, *not* multiplicative. No spectral hypotheses. -/
namespace QuiverMutation.Plane.Bit
open Laurent Dyadic Exact Matrix
variable {n N s u v : ℕ} {p q : Poly}
structure Span (s : ℕ) (p : Poly) : Prop where
  len : p.length ≤ s
  mag : lnorm p ≤ (2:ℤ)^s

lemma Span.mono (hp : Span u p) (le : u ≤ v) : Span v p :=
  ⟨hp.len.trans le,hp.mag.trans (pow_le_pow_right₀ (by norm_num) le)⟩
lemma Span.mul (hp : Span u p) (hq : Span v q) : Span (u+v) (LP.mul p q) := by
  refine ⟨(length_mul p q).trans (Nat.add_le_add hp.len hq.len),(lnorm_mul p q).trans ?_⟩
  rw [pow_add];exact mul_le_mul hp.mag hq.mag (Exact.lnorm_nonneg _) (by positivity)
lemma Span.add (hp : Span s p) (hq : Span s q) : Span (s+1) (LP.add p q) := by
  refine ⟨by rw [length_add];exact (max_le hp.len hq.len).trans (by omega),(lnorm_add _ _).trans ?_⟩
  rw [pow_succ];linarith [hp.mag,hq.mag]
lemma Span.sign (hp : Span s p) (c : ℤ) (hc : |c| = 1) : Span s (LP.scale c p) := by
  exact ⟨by rw [length_scale];exact hp.len,by rw [lnorm_scale,hc,one_mul];exact hp.mag⟩
lemma Span.nil (s : ℕ) : Span s [] := ⟨Nat.zero_le _,by simp [lnorm]⟩
lemma Span.one (h : 1 ≤ s) : Span s [1] := ⟨h,by simpa [lnorm] using (one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2) (n:=s))⟩
lemma Span.drop (hp : Span s p) (k : ℕ) : Span s (p.drop k) := by
  have e : lnorm (p.take k) + lnorm (p.drop k) = lnorm p := by
    unfold lnorm;rw [← List.sum_append,←List.map_append,List.take_append_drop]
  exact ⟨by rw [List.length_drop];exact (Nat.sub_le _ _).trans hp.len,
    by linarith [hp.mag,Exact.lnorm_nonneg (p.take k)]⟩

lemma Span.fold {α : Type} (xs : List α) (f : α → Poly) (h : ∀ i ∈ xs, Span s (f i)) :
    Span (s+xs.length) ((xs.map f).foldr LP.add []) := by
  induction xs with
  | nil => exact Span.nil _
  | cons i is ih =>
    rw [List.length_cons,←Nat.add_assoc,List.map_cons,List.foldr_cons]
    exact ((h i (by simp)).mono (Nat.le_add_right _ _)).add (ih (fun j m => h j (by simp [m])))
lemma Span.sum {f : Fin n → Poly} (h : ∀ i, Span s (f i)) : Span (s+n) (sumF f) := by
  have p := Span.fold (List.finRange n) f (fun i _ => h i)
  rw [List.length_finRange,List.foldr_map] at p;exact p
lemma Span.psum {f : ℕ → Poly} (h : ∀ i < n, Span s (f i)) : Span (s+n) (Laurent.psum f n) := by
  have p := Span.fold (List.range n) f (fun i hi => h i (List.mem_range.mp hi))
  rw [List.length_range] at p;exact p

def Short (s : ℕ) (M : PMat n) := ∀ i j, Span s (M i j)

lemma iter_span {A : PMat n} (h : Short s A) {v : Fin n → Poly} (hv : ∀ i, Span s (v i))
    (k : ℕ) (i : Fin n) : Span (s + k*(s+n)) (iterateV A v k i) := by
  induction k generalizing i with
  | zero => simpa [iterateV] using hv i
  | succ k ih =>
    rw [iterateV,timesV,collect_eq]
    exact (Span.sum (fun j => (h i j).mul (ih j))).mono (by rw [Nat.succ_mul];omega)

def momentW (N s : ℕ) := s + (N+1)*(s+N)
lemma moment_span {A : PMat n} (h : Short s A) {v r : Fin n → Poly} (hv : ∀ i, Span s (v i))
    (hr : ∀ i, Span s (r i)) (hn : n ≤ N) {k : ℕ} (hk : k ≤ N) : Span (momentW N s) (pmoment A r v k) := by
  rw [pmoment];apply (Span.sum (fun j => (hr j).mul (iter_span h hv k j))).mono
  have le : k*(s+n) ≤ N*(s+N) := by gcongr
  unfold momentW;rw [Nat.succ_mul];omega

def perLevel (N s : ℕ) := momentW N s + N + 2
def berkW (N s n : ℕ) := 1 + n*perLevel N s

lemma berk_span (hn : n ≤ N) {A : PMat n} (h : Short s A) (k : ℕ) :
    Span (berkW N s n) ((berkP n A).getD k []) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact Span.one (by simp [berkW])
    | succ k => simp [berkP,List.getD_eq_getElem?_getD];exact Span.nil _
  | succ n ih =>
    rw [berkP]
    by_cases hk : k < n+2
    · rw [LinAlg.getD_range_map _ _ _ _ hk]
      let M := A.submatrix Fin.succ Fin.succ
      have hm : Short s M := fun i j => h i.succ j.succ
      have prev := ih (by omega) hm
      have first : Span (berkW N s n) (([] :: berkP n M).getD k []) := by
        cases k with
        | zero => exact Span.nil _
        | succ k => rw [List.getD_cons_succ];exact prev _
      have le : s ≤ momentW N s := Nat.le_add_right _ _
      have mom (l) (hl : l < n-k) := moment_span hm (fun i => h i.succ 0)
        (fun j => h 0 j.succ) (by omega : n ≤ N) (by omega : l ≤ N)
      have rem := Span.psum (n := n-k) (fun l hl => (prev (l+k+1)).mul (mom l hl))
      let W := berkW N s n + momentW N s + N
      have mid := (((h 0 0).mul (prev k)).mono (by unfold W;omega : s+berkW N s n ≤ W)).add
        (rem.mono (by unfold W;omega))
      apply ((first.mono (by unfold W;omega : berkW N s n ≤ W+1)).add (mid.sign (-1) (by norm_num))).mono
      unfold W berkW perLevel;rw [Nat.succ_mul];omega
    · rw [List.getD_eq_default _ _ (by simp;omega)];exact Span.nil _

lemma det_span {A : PMat n} (h : Short s A) : Span (berkW n s n) (detP A) :=
  (berk_span le_rfl h 0).sign _ (by simp [abs_pow])
lemma adj_span {A : PMat n} (h : Short s A) (pos : 1 ≤ s) (i j : Fin n) : Span (berkW n s n) (adjP A i j) := by
  apply det_span;intro a b
  by_cases e : a = j
  · subst a;rw [updateRow_self];split
    · exact Span.one pos
    · exact Span.nil _
  · rw [updateRow_ne e];exact h _ _
end QuiverMutation.Plane.Bit
