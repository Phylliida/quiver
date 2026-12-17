import QuiverMutation.Plane.Cross
import QuiverMutation.Plane.Travel
import QuiverMutation.Plane.Barrier

/-! A step of a sweep either forces a restart or advances the designated
traveller unchanged. In particular the goal may initially be the traveller. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y t z : Fin n} {J : ℕ}

lemma change_choose {m : Act} (hc : 0 < b.contact U t z)
    (sh : shorter sg b (b.contact U t z) t z = some (x,y))
    (he : b.contact U x y = b.contact U t z) (ac : Change U φ sg J b x y m) :
    choose sg b (b.contact U t z) t z J = some ⟨x,y,m⟩ := by
  have dis := ac.2.2.2
  rw [he] at dis
  simp only [choose,not_lt.mpr hc.le, hc.ne', if_false,sh,bind,Option.bind_some]
  rcases dis with ⟨h,rfl⟩|⟨h,⟨e,k,hk,rfl⟩|⟨e,rfl⟩⟩
  · simp only [if_neg h];rfl
  · simp only [if_pos h,if_pos e,hk];rfl
  · simp only [if_pos h,if_neg e];rfl

lemma cross_exists (law : Laws U φ sg J) (r : Reach U φ sg b) (adj : Adj b t z)
    (a : Active φ ref b) (hc : 0 ≤ b.contact U t z)
    (straight : 0 < b.contact U t z → rank φ ref t < rank φ ref z ∨ heights φ b t ≤ heights φ b z) :
    ∃ mv b', choose sg b (b.contact U t z) t z J = some mv ∧ step U b mv = some b' ∧
      Reach U φ sg b' ∧ Decreases φ b b' ∧
      (lost sg ref b' = false → b' = b.perform U t z .sub ∧
        (0 < b.contact U t z → rank φ ref t < rank φ ref z)) := by
  have ne := adj_ne adj
  rcases hc.eq_or_lt with e|hc
  · have d := ordinary_dec (r.nn law.ex) ne e.le (Or.inl e.symm) (by
      rw [←e,Int.cast_zero,zero_mul]; exact r.nn law.ex z)
    have h := Reach.next r adj e.le (Or.inl e.symm) (show Act.sub.Legal _ from trivial) d
    exact ⟨⟨t,z,.sub⟩,_,by simp [choose,←e],by simp [step,adj_true adj,Act.Legal],h,d,
      fun _ => ⟨rfl,fun l => (lt_irrefl 0 (by omega : (0:ℤ) < 0)).elim⟩⟩
  obtain ⟨x,y,sh,eq,hxy⟩ := shorter_spec law r ne hc
  have adj' : Adj b x y := by rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact adj;exact adj_rev adj
  have he : b.contact U x y = b.contact U t z := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;rfl;exact b.symm U _ _
  have hp : 0 < b.contact U x y := he.symm ▸ hc
  have hy : 0 < heights φ b y := by
    rcases hxy.eq_or_lt with e|l
    · rw [←e]; exact (law.tie r (adj_ne adj') hp e).2
    · exact (r.nn law.ex x).trans_lt l
  obtain ⟨m,ac⟩ := change_exists law r adj' hp hxy
  have dec := ac.2.1
  refine ⟨⟨x,y,m⟩,_,change_choose hc sh he ac,?_,Reach.next r adj' hp.le (Or.inr hxy) ac.1 dec,dec,?_⟩
  · simp [step,adj_true adj',ac.1]
  intro l
  obtain ⟨rfl,lt⟩ := ac.priority law.ex hp (r.nn law.ex) hy a l
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,fun _ => lt⟩
  exfalso
  rcases straight hc with lt'|lt'
  · exact (not_lt.mpr lt.le) lt'
  · have e := (law.tie r (adj_ne adj') hp (le_antisymm hxy lt')).1
    have h := notlost law.ex l y (hy.trans_le (a.le y))
    have hy0 : heights φ (b.perform U x y .sub) y = 0 := by
      simp only [heights,sub_y,ev_sub',ev_smul,e,Int.cast_one,one_mul]
      exact sub_eq_zero.mpr (le_antisymm lt' hxy)
    linarith [a.le y]

lemma adj_nb {d : Bool} {q : Fin n} (h : nbSlot (b.order.symm t) d = some q) : Adj b t (b.order q) := by
  unfold nbSlot at h; split_ifs at h <;> try contradiction
  · cases h; exact ⟨_,_,rfl,Or.inl ⟨(b.order.apply_symm_apply t).symm,rfl⟩⟩
  · cases h; refine ⟨_,_,?_,Or.inr ⟨(b.order.apply_symm_apply t).symm,rfl⟩⟩; simp; omega

lemma order_perform (b : Basis n) (t q : Fin n) :
    (b.perform U t (b.order q) .sub).order = (Equiv.swap (b.order.symm t) q).trans b.order := by
  ext1 i
  change Equiv.swap t (b.order q) (b.order i) = b.order (Equiv.swap (b.order.symm t) q i)
  by_cases hi : i = b.order.symm t
  · simp [hi]
  by_cases hq : i = q
  · simp [hq]
  have h : b.order i ≠ t := by simpa [Equiv.eq_symm_apply] using hi
  rw [Equiv.swap_apply_of_ne_of_ne h (b.order.injective.ne hq),Equiv.swap_apply_of_ne_of_ne hi hq]

end QuiverMutation.Plane
