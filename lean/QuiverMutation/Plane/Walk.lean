import QuiverMutation.Plane.Advance

/-! The path is selected once per sweep. All still-unvisited labels have their
original columns, so one application of the route lemma at the start suffices. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y t g : Fin n} {J : ℕ} {d : Bool}

structure Trip (U : Mat n) (φ : Fin n → ℝ) (f : Fin n → ℕ) (b : Basis n) (t g y : Fin n) : Prop where
  ct : 0 < b.contact U t g
  le : heights φ b t ≤ heights φ b g
  before : f t ≤ f y
  way : ∀ z, Between b t z g → 0 ≤ b.contact U t z ∧ (0 < b.contact U t z → f y < f z)

lemma pick_trip (law : Laws U φ sg J) (r : Reach U φ sg b) (sel : Pick U (rank φ ref) b x y)
    (eq : (t = x ∧ g = y) ∨ (t = y ∧ g = x)) (le : heights φ b t ≤ heights φ b g) :
    Trip U φ (rank φ ref) b t g y := by
  have hc : 0 < b.contact U t g := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact sel.positive; rw [Basis.symm]; exact sel.positive
  refine ⟨hc,le,?_,fun z hz => ⟨law.route r hc le hz,?_⟩⟩
  · rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact sel.earlier.le; exact le_rfl
  · intro h
    have nt : t ≠ z := by rintro rfl; unfold Between at hz; omega
    have ng : g ≠ z := by rintro rfl; unfold Between at hz; omega
    apply lt_of_not_ge; intro hle
    have lt : rank φ ref z < rank φ ref y := lt_of_le_of_ne hle (fun e => by
      have e' := rank_inj e; rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ng e'.symm; exact nt e'.symm)
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact not_lt.mpr (sel.low _ _ nt sel.earlier lt) h
    · rw [Basis.symm] at h
      exact not_lt.mpr (sel.nearest _ lt hz.symm) h

lemma walk_ok (law : Laws U φ sg J) (tr : Trip U φ (rank φ ref) b t g y)
    {k0 : ℕ} (len : (k0:ℤ) = dirZ d * (pos b g - pos b t))
    (k m : ℕ) (c : Basis n) (mk : m+k=k0) (r : Reach U φ sg c) (a : Active φ ref c)
    (trav : Travel U (rank φ ref) b t d m c) :
    ∃ reset out, walk U sg J ref t d k c = some (reset,out) ∧ Reach U φ sg out ∧
      (reset = false → Active φ ref out ∧ Travel U (rank φ ref) b t d k0 out) := by
  induction k generalizing m c with
  | zero =>
    simp only [Nat.add_zero] at mk; subst m
    exact ⟨false,c,rfl,r,fun _ => ⟨a,trav⟩⟩
  | succ k ih =>
    let target := pos b t + dirZ d * (m+1)
    have bound : 0 ≤ target ∧ target < n := by
      have l : 0 ≤ pos b t ∧ pos b t < n := by unfold pos; omega
      have h : 0 ≤ pos b g ∧ pos b g < n := by unfold pos; omega
      unfold target; cases d <;> simp [dirZ] at len ⊢ <;> omega
    have eq : target = (c.order.symm t : ℤ) + dirZ d := by
      change target = pos c t + dirZ d
      rw [trav.post]; unfold target; ring
    obtain ⟨q,hq,hpos⟩ := nbSlot_next eq bound.1 bound.2
    let z := c.order q
    obtain ⟨hz,ne,unp⟩ := trav.next hpos
    have zu : c.X z = b.X z := trav.unp z ne unp
    have e : c.contact U t z = b.contact U t z := by simp only [Basis.contact,trav.trav,zu]
    have route : 0 ≤ c.contact U t z ∧ (0 < c.contact U t z →
        rank φ ref t < rank φ ref z ∨ heights φ c t ≤ heights φ c z) := by
      rw [e]
      by_cases zg : z = g
      · rw [zg]; exact ⟨tr.ct.le, fun _ => Or.inr (by
          rw [heights,heights,trav.trav,show c.X g = b.X g by rw [←zg,zu]]; exact tr.le)⟩
      have diff : pos b z ≠ pos b g := fun h => zg (pos_inj h)
      have thru : Between b t z g := by
        change pos b z = _ at hz
        unfold Between; cases d <;> simp [dirZ] at hz len <;> omega
      obtain ⟨nn,hi⟩ := tr.way z thru
      exact ⟨nn,fun h => Or.inl (tr.before.trans_lt (hi h))⟩
    have adj : Adj c t z := adj_nb hq
    obtain ⟨mv,c',hc,hs,rc',dec,hfin⟩ := cross_exists law r adj a route.1 route.2
    rw [walk]
    simp only [hq,bind,Option.bind_some,show c.order q = z from rfl,hc,hs,law.box rc',
      Decreases.good law.ex dec,Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    cases l : lost sg ref c' with
    | true => exact ⟨true,c',rfl,rc',by simp⟩
    | false =>
      have a' : Active φ ref c' := ⟨fun i => (dec.le i).trans (a.le i),notlost law.ex l⟩
      obtain ⟨eff,lt⟩ := hfin l
      have st : Travel U (rank φ ref) b t d (m+1) c' := by
        rw [eff]
        refine trav.advance hpos (order_perform c t q) (sub_x ne.symm)
          (fun i h1 h2 => same_other _ _ h1 h2) ?_
        rw [←e,sub_y]
        rcases route.1.eq_or_lt with h|h
        · exact Or.inl ⟨h.symm,by rw [←h,zero_smul,sub_zero]⟩
        · exact Or.inr ⟨h,rfl,lt h⟩
      exact ih (m+1) c' (by omega) rc' a' st

end QuiverMutation.Plane
