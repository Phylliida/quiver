import QuiverMutation.Seven.Wheel.Walk

/-! # Finding an obstructing interval of a bad rim

For a good sector the prefix edge sum plus the two bits carried by
the current spoke has constant parity. There is no need to count spokes. -/
namespace QuiverMutation.Seven.Wheel
open FiniteType
variable {n d p q : ℕ} {B S M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

structure Hub (M T : Mat n) (k : Fin n) : Prop where
  sk : IsSkew M
  cp : IsQuasiCartanCompanion T M
  ps : IsPSD T
  one : corank T = 1
  rule : ∀ {l} (g : ℕ → Fin n), Arc M k g l → Rule T M (rim k g l)

lemma hub_move (sk : IsSkew B) (s : Thin B S) (one : corank S = 1) (k : Fin n) :
    Hub (mutate k B) (compMut S B k) k := by
  obtain ⟨cp,ps,r⟩ := transport_one sk s.adm s.sym s.psd one k
  exact ⟨mutate_isSkew sk,cp,ps,r,fun _ a => a.step sk s.adm s.sym⟩

structure Gap (M : Mat n) (k : Fin n) (f : ℕ → Fin n) (d p q : ℕ) : Prop where
  lt : p < q
  stop : q ≤ d
  left : M k (f p) ≠ 0
  right : M k (f q) ≠ 0
  mid : ∀ i, p < i → i < q → M k (f i) = 0

lemma Gap.arc (w : Tour M T k f d) (a : Gap M k f d p q) (short : q+2 ≤ d+p) :
    Arc M k (fun i => f (p+i)) (q-p) := by
  have u := a.lt; have v := a.stop
  refine ⟨by omega,fun i l => w.away _ (by omega),?_,?_,?_,by simpa using a.left,
    by rw [Nat.add_sub_of_le u.le];exact a.right,?_⟩
  · intro i j l h;exact w.inj _ _ (by omega) (by omega) (by omega)
  · intro i h;exact w.edge _ (by omega)
  · intro i j l h;exact w.gap _ _ (by omega) (by omega) (by omega)
  · intro i m l;exact a.mid _ (by omega) (by omega)

lemma gap_sum (T : Mat n) (f : ℕ → Fin n) (h : p ≤ q) :
    edgeSum T f q = edgeSum T f p + edgeSum T (fun i => f (p+i)) (q-p) := by
  have z := Finset.sum_range_add (fun i => ind (T (f i) (f (i+1)))) p (q-p)
  rw [Nat.add_sub_of_le h] at z;exact z

def Circuit (M : Mat n) (k : Fin n) (f : ℕ → Fin n) (p q : ℕ) :=
  (0 < M k (f p) ∧ M k (f q) < 0 ∧ ∀ i, p ≤ i → i < q → 0 < M (f i) (f (i+1))) ∨
  (M k (f p) < 0 ∧ 0 < M k (f q) ∧ ∀ i, p ≤ i → i < q → M (f i) (f (i+1)) < 0)

lemma Gap.equation (b : Hub M T k) (w : Tour M T k f d) (a : Gap M k f d p q)
    (short : q+2 ≤ d+p) :
    Odd (ind (T k (f p)) + edgeSum T (fun i => f (p+i)) (q-p) + ind (T k (f q))) ↔ Circuit M k f p q := by
  have z := b.rule _ (a.arc w short)
  have u := a.lt
  have seq (P : ℤ → Prop) : (∀ i < q-p, P (M (f (p+i)) (f (p+(i+1))))) ↔
      ∀ i, p ≤ i → i < q → P (M (f i) (f (i+1))) := by
    refine ⟨fun h i l r => ?_,fun h i l => h _ (by omega) (by omega)⟩
    have t := h (i-p) (by omega);rwa [←Nat.add_assoc,Nat.add_sub_of_le l] at t
  unfold Rule IsFwd IsBwd at z
  rw [rim_count,rim_edges (0 < ·),rim_edges (· < 0),Nat.add_sub_of_le u.le,add_zero,b.cp.1 (f q) k,
    b.sk k (f q),seq (0 < ·),seq (· < 0),neg_pos,neg_neg_iff_pos] at z
  unfold Circuit;rw [z];tauto

lemma prev_gap (start : M k (f 0) ≠ 0) (pos : 0 < q) (le : q ≤ d) (stop : M k (f q) ≠ 0) :
    ∃ p, Gap M k f d p q := by
  let P := fun i => M k (f i) ≠ 0
  let p := Nat.findGreatest P (q-1)
  have u : p ≤ q-1 := Nat.findGreatest_le (P:=P) _
  exact ⟨p,by omega,le,Nat.findGreatest_spec (P:=P) (Nat.zero_le (q-1)) start,stop,fun i h l =>
    not_not.mp (Nat.findGreatest_is_greatest (P:=P) h (show i ≤ q-1 by omega))⟩

def mark (M T : Mat n) (k : Fin n) (f : ℕ → Fin n) (p : ℕ) :=
  (edgeSum T f p + ind (T k (f p)) + ind (M k (f p))) % 2

lemma Tour.obstructing (w : Tour M T k f d) (b : Hub M T k) (start : 0 < M k (f 0))
    (neg : ∃ i < d, M k (f i) < 0) :
    ∃ p q, Gap M k f d p q ∧ EastWest M k (f p) (f q) ∧ ¬(q+2 ≤ d+p ∧ Circuit M k f p q) := by
  by_contra! all
  obtain ⟨i,l,non⟩ := neg
  have step (p q) (a : Gap M k f d p q) :
      q+2 ≤ d+p ∧ (Circuit M k f p q ↔ EastWest M k (f p) (f q)) := by
    have x := a.lt;have y := a.stop
    have change : Circuit M k f p q → EastWest M k (f p) (f q) := by
      unfold Circuit EastWest;rintro (h|h) <;> omega
    refine ⟨?_,change,fun h => (all p q a h).2⟩
    by_contra bad
    have yi : i ≤ p ∨ i ≥ q := by by_contra! e; have := a.mid i e.1 e.2;omega
    have hi : 0 < i := by
      by_contra! z;obtain rfl : i = 0 := by omega
      omega
    have both : EastWest M k (f p) (f q) := by
      unfold EastWest
      by_cases left : p = 0
      · have e : i = q := by omega
        rw [← e,left];omega
      have e : p = i := by omega
      have h : q = d := by omega
      rw [e,h,w.close];omega
    exact bad (all p q a both).1
  have parity (q) (le : q ≤ d) (endq : M k (f q) ≠ 0) : mark M T k f q = mark M T k f 0 := by
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      by_cases z : q = 0
      · rw [z]
      obtain ⟨p,a⟩ := prev_gap start.ne' (by omega : 0 < q) le endq
      have u := a.lt
      refine Eq.trans ?_ (ih p u (by omega) a.left)
      obtain ⟨sh,dir⟩ := step p q a
      have t := (a.equation b w sh).trans dir
      rw [Nat.odd_iff] at t
      have x := a.left;have y := a.right
      unfold EastWest at t
      unfold mark
      rw [gap_sum T f u.le]
      unfold ind at t ⊢;split_ifs at t ⊢ <;> omega
  apply w.bad
  have r := parity d le_rfl (by rw [w.close];exact start.ne')
  unfold mark at r;rw [w.close,show edgeSum T f 0 = 0 by simp [edgeSum]] at r
  refine iff_of_false (by rw [Nat.odd_iff];omega) ?_
  have inc : ∃ p q, Gap M k f d p q ∧ 0 < M k (f p) ∧ M k (f q) < 0 := by
    let P := fun j => M k (f j) < 0
    have h : ∃ j, P j := ⟨i,non⟩
    have u : Nat.find h ≤ i := Nat.find_min' h non
    have v : M k (f (Nat.find h)) < 0 := Nat.find_spec h
    have t : 0 < Nat.find h := by by_contra! t;rw [show Nat.find h = 0 by omega] at v;omega
    obtain ⟨p,a⟩ := prev_gap start.ne' t (show Nat.find h ≤ d by omega) v.ne
    have no : ¬M k (f p) < 0 := Nat.find_min h a.lt
    exact ⟨_,_,a,lt_of_le_of_ne (le_of_not_gt no) (Ne.symm a.left),v⟩
  have dec : ∃ p q, Gap M k f d p q ∧ M k (f p) < 0 ∧ 0 < M k (f q) := by
    let P := fun j => M k (f j) < 0
    let p := Nat.findGreatest P d
    have u : p ≤ d := Nat.findGreatest_le (P:=P) _
    have v : M k (f p) < 0 := Nat.findGreatest_spec (P:=P) l.le non
    have t : p < d := by by_contra! t;rw [show p = d by omega,w.close] at v;omega
    have h : ∃ j, p < j ∧ M k (f j) ≠ 0 := ⟨d,t,by rw [w.close];exact start.ne'⟩
    let q := Nat.find h
    have lq : q ≤ d := Nat.find_min' h ⟨t,by rw [w.close];exact start.ne'⟩
    obtain ⟨r,nz⟩ := Nat.find_spec h
    have no : ¬M k (f q) < 0 := Nat.findGreatest_is_greatest (P:=P) r lq
    exact ⟨p,q,⟨r,lq,v.ne,nz,fun j h1 h2 => by by_contra z;exact Nat.find_min h h2 ⟨h1,z⟩⟩,
      v,lt_of_le_of_ne (le_of_not_gt no) (Ne.symm nz)⟩
  obtain ⟨p,q,a,x,y⟩ := inc
  obtain ⟨u,v,c,i,j⟩ := dec
  have hh := (all _ _ a (.inr ⟨x,y⟩)).2
  have ll := (all _ _ c (.inl ⟨i,j⟩)).2
  rintro (fwd|bwd)
  · rcases ll with h|h
    · omega
    exact (fwd u (c.lt.trans_le c.stop)).not_ge (h.2.2 _ le_rfl c.lt).le
  rcases hh with h|h
  · exact (bwd p (a.lt.trans_le a.stop)).not_ge (h.2.2 _ le_rfl a.lt).le
  omega
end QuiverMutation.Seven.Wheel
