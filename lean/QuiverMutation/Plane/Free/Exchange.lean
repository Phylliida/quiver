import QuiverMutation.Plane.Free.Local
/-! # A surviving crossing either charges a large reference or respects priority

This is the local progress theorem for NO as well as YES trials. The last
field of `Crossing` concerns only an uninterrupted crossing with the
traveller forced to lead by the original selection. -/
namespace QuiverMutation.Plane.Free
open Matrix Bit Costed DyadicDescent
variable {n : ℕ} {b b' ref : Basis n} {x y i j : Fin n} {m : Act}
  {U : Mat n} {φ : Fin n → ℝ} {δ : ℝ} {e : Device n} {reset : Bool}

structure Crossing (U : Mat n) (e : Device n) (φ : Fin n → ℝ) (δ : ℝ) (ref b : Basis n)
    (i j : Fin n) (reset : Bool) (b' : Basis n) : Prop where
  kept : Kept U e φ b'
  dec : Decreases φ b b'
  nn : 0 ≤ b.contact U i j
  paid : reset → ∃ z, δ ≤ heights φ ref z ∧ 2*heights φ b' z ≤ heights φ ref z
  active : reset = false → Active φ ref b'
  advance : reset = false → (0 < b.contact U i j →
    rank φ ref i < rank φ ref j ∨ heights φ b i ≤ heights φ b j) →
    b' = b.perform U i j .sub ∧ (0 < b.contact U i j → rank φ ref i < rank φ ref j)

lemma touched (md : Model e φ δ) (k : Kept U e φ b)
    (p : Proposal e φ δ b i j x y (b.contact U i j) m)
    (a : Accepted e φ ref b (b.perform U x y m) x y (b.contact U i j) m reset)
    (ne : x ≠ y) (z : Fin n) (change : b.X z ≠ (b.perform U x y m).X z) : δ ≤ heights φ b z := by
  have h : 0 < b.contact U i j := by
    rcases p.nn.eq_or_lt with c|c
    · obtain ⟨rfl,rfl,rfl⟩ := p.zero c.symm
      exfalso;apply change
      by_cases zz : z = x
      · rw [zz,sub_x ne]
      by_cases zy : z = y
      · rw [zy,sub_y,←c,zero_smul,sub_zero]
      rw [same_other _ _ zz zy]
    · exact c
  by_cases zx : z = x
  · subst z;apply p.gap
    cases m with
    | sub => exact absurd (sub_x ne).symm change
    | flip => exact absurd (flip_x ne).symm change
    | jump k => rfl
  have zy : z = y := by by_contra bad; exact change (same_other m z zx bad).symm
  subst z
  by_contra! lt
  have nn := k.reach.nn md.ex
  exact a.rule h (md.small _ (k.ok x) (nn x) ((p.tall h).1.trans_lt lt))
    (md.small _ (k.ok y) (nn y) lt) (md.small _ a.yok (a.dec.nn y) ((a.dec.le y).trans_lt lt))

lemma exchange (md : Model e φ δ) (k : Kept U e φ b) (ac : Active φ ref b)
    (p : Proposal e φ δ b i j x y (b.contact U i j) m)
    (adj : Adj b x y) (law : m.Legal (b.contact U x y))
    (a : Accepted e φ ref b (b.perform U x y m) x y (b.contact U i j) m reset) :
    Crossing U e φ δ ref b i j reset (b.perform U x y m) := by
  have ne := adj_ne adj
  have nn := k.reach.nn md.ex
  have ce : b.contact U x y = b.contact U i j := by
    rcases p.dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact b.symm U _ _
  have le (z) := (a.dec.le z).trans (ac.le z)
  refine ⟨⟨k.reach.next adj (ce.symm ▸ p.nn) ?_ law a.dec,?_⟩,a.dec,p.nn,?_,?_,?_⟩
  · rcases p.nn.eq_or_lt with h|h
    · exact Or.inl (ce.trans h.symm)
    · exact Or.inr (p.tall h).1
  · intro z
    by_cases zx : z = x
    · exact zx.symm ▸ a.xok
    by_cases zy : z = y
    · exact zy.symm ▸ a.yok
    rw [same_other m z zx zy];exact k.ok z
  · intro stop
    obtain ⟨z,pos,hit⟩ := lost_spec md.ex (a.lost.trans stop)
    have change : b.X z ≠ (b.perform U x y m).X z := by
      intro eq;have gt := ac.dbl z pos;unfold heights at gt;rw [eq] at gt;exact not_lt.mpr hit gt
    exact ⟨z,(touched md k p a ne z change).trans (ac.le z),hit⟩
  · exact fun keep => ⟨le,notlost md.ex (a.lost.trans keep)⟩
  · intro keep force
    rcases p.nn.eq_or_lt with z|hc
    · obtain ⟨rfl,rfl,rfl⟩ := p.zero z.symm;exact ⟨rfl,fun l => by omega⟩
    have h := notlost md.ex (a.lost.trans keep) y ((p.tall hc).2.trans_le (ac.le y))
    have sub := a.half.resolve_right (by have := ac.le y;linarith)
    subst m
    have eq : heights φ (b.perform U x y .sub) y = heights φ b y -
        (b.contact U x y:ℝ)*heights φ b x := by simp only [heights,sub_y,ev_sub',ev_smul]
    have ha : heights φ ref x ≤ 2 * heights φ b x := by
      by_cases t : 0 < heights φ ref x
      · exact (ac.dbl x t).le
      · linarith [nn x]
    have one : (1:ℝ) ≤ b.contact U x y := by exact_mod_cast (show (1:ℤ) ≤ b.contact U x y by omega)
    have strict : heights φ b x < heights φ b y := by
      linarith [ac.le y, mul_le_mul_of_nonneg_right one (nn x), (p.tall hc).2]
    have earlier : rank φ ref x < rank φ ref y := by
      apply rank_iff.mpr;left;linarith [ac.le y,mul_le_mul_of_nonneg_right one (nn x)]
    rcases p.dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,fun _ => earlier⟩
    · rcases force hc with l|l
      · exact absurd l (not_lt.mpr earlier.le)
      · exact absurd l (not_le.mpr strict)

lemma cross_ok (md : Model e φ δ) (k : Kept U e φ b) (ac : Active φ ref b)
    (h : (e.cross U ref b i j).val = some (reset,b')) : Crossing U e φ δ ref b i j reset b' := by
  rw [Device.cross,val_bind] at h
  cases p : (e.propose b i j (b.contact U i j)).val with
  | none => rw [p] at h;cases h
  | some mv =>
    obtain ⟨x,y,m⟩ := mv
    have hp := proposal md (k.reach.nn md.ex) p
    by_cases ok : adjacent b x y ∧ m.Legal (b.contact U x y)
    · simp only [p,step,if_pos ok,store_eq] at h
      obtain ⟨rfl,a⟩ := accepted md.ex h
      exact exchange md k ac hp (adjacent_spec ok.1) ok.2 a
    · simp only [p,step,if_neg ok,val_pure,reduceCtorEq] at h

end QuiverMutation.Plane.Free
