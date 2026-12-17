import QuiverMutation.Plane.Walk

/-! The first-repetition bound applies only to *completed* sweeps. -/
namespace QuiverMutation.Plane
open Matrix ST DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y t g : Fin n} {J : ℕ} {d : Bool}

lemma sweep_ok (law : Laws U φ sg J) (r : Reach U φ sg b) (a : Active φ ref b)
    (sel : Pick U (rank φ ref) b x y) :
    ∃ reset out, sweep U sg J ref b x y = some (reset,out) ∧ Reach U φ sg out ∧
      (reset = false → Active φ ref out ∧ Done U (rank φ ref) b x y out) := by
  have hxy := sel.earlier
  have ne : x ≠ y := fun e => hxy.ne (congrArg _ e)
  obtain ⟨t,g,hs,eq,le⟩ := shorter_spec law r ne sel.positive
  have tr := pick_trip law r sel eq le
  let right := decide ((b.order.symm t).val < (b.order.symm g).val)
  let k := Nat.dist (b.order.symm t).val (b.order.symm g).val
  have np : pos b t ≠ pos b g := by
    apply pos_inj.ne; rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ne;exact ne.symm
  have hk : (k:ℤ) = dirZ right * (pos b g - pos b t) := by
    simp only [k,Nat.dist,dirZ,right,decide_eq_true_eq,pos]; split <;> omega
  obtain ⟨reset,out,hw,ro,last⟩ := walk_ok law tr hk k 0 b (Nat.zero_add k) r a (Travel.start t right)
  refine ⟨reset,out,?_,ro,fun l => ?_⟩
  · simp only [sweep,hs,bind,Option.bind_some]; exact hw
  obtain ⟨ac,h⟩ := last l
  have iff' (i : Fin n) : Past b t right k i ↔
      ((pos b t < pos b i ∧ pos b i ≤ pos b g) ∨ (pos b g ≤ pos b i ∧ pos b i < pos b t)) := by
    unfold Past; rw [hk]; constructor
    · rintro ⟨-,l1,l2⟩; rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at l1 l2 <;> omega
    · intro h'
      have hne : i ≠ t := by rintro rfl;omega
      refine ⟨hne,?_⟩;rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at hk ⊢ <;> omega
  have pg := (iff' g).mpr (by omega)
  have ⟨chg,lt⟩ : out.X g = b.X g - b.contact U t g • b.X t ∧ rank φ ref t < rank φ ref g := by
    rcases h.pas g pg with ⟨hc,-⟩|⟨-,hh⟩
    · exact absurd hc tr.ct.ne'
    · exact hh
  have et : t = x ∧ g = y := by
    rcases eq with e|⟨rfl,rfl⟩; exact e; omega
  obtain ⟨rfl,rfl⟩ := et
  refine ⟨ac,fun i hi => ?_,chg,?_,fun i hit => ?_,fun i hi hb => ?_⟩
  · by_cases hit : i = t
    · rw [hit,h.trav]
    by_cases p : Past b t right k i
    · rcases h.pas i p with ⟨-,e⟩|⟨hc,-⟩
      · exact e
      have ig : pos b i ≠ pos b g := pos_inj.ne (fun e => hi.ne (congrArg _ e))
      have bp := (iff' i).mp p
      exact absurd ((tr.way i (by unfold Between;omega)).2 hc) (not_lt.mpr hi.le)
    · exact h.unp i hit p
  · rw [h.post,hk,←mul_assoc,dirZ_sq];ring
  · by_cases p : Past b t right k i
    · rw [h.posp i p]
      have bp := (iff' i).mp p
      unfold shiftPos; rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at hk ⊢ <;> split_ifs <;> omega
    · rw [h.posu i hit p]; rw [iff'] at p
      unfold shiftPos; split_ifs <;> omega
  · obtain ⟨nn,l⟩ := tr.way i hb
    exact le_antisymm (le_of_not_gt (fun h => not_lt.mpr hi.le (l h))) nn

lemma Basis.Inv.diag (h : b.Inv U) (i : Fin n) : b.contact U i i = 2 := by
  have hd := h.tri.diag (b.order.symm i)
  simp only [gramM,of_apply,Basis.slots,Equiv.apply_symm_apply] at hd
  rw [Basis.contact,bil_add_symm,hd];norm_num

lemma epoch_ok (law : Laws U φ sg J) (k : ℕ) (b : Basis n) (r : Reach U φ sg b) (a : Active φ ref b)
    (l : List (Fin n × Fin n)) (nd : l.Nodup) (bar : Barrier U (rank φ ref) b l)
    (lt : ∀ p ∈ l, rank φ ref p.1 < rank φ ref p.2)
    (len : n*(n-1)/2 < k+l.length) :
    (∃ out, epoch U sg J ref k b = some (.done out) ∧ Reach U φ sg out ∧ Obtuse U out) ∨
    (∃ out, epoch U sg J ref k b = some (.restart out) ∧ Reach U φ sg out) := by
  induction k generalizing b l with
  | zero => have := length_le_of_prio _ rank_inj l nd lt; omega
  | succ k ih =>
    rcases select_spec law.ex ref b U with ⟨s,h⟩|⟨x,y,s,pick⟩
    · exact Or.inl ⟨b,by rw [epoch,s],r,h⟩
    obtain ⟨reset,b',sw,r',ok⟩ := sweep_ok law r a pick
    simp only [epoch,s,sw,bind,Option.bind_some]
    cases reset
    · obtain ⟨a',done⟩ := ok rfl
      have fresh := Plane.guard_valid rank_inj pick done bar
      have next := barrier_step rank_inj pick done ((r.inv law.tri).diag x) bar fresh
      apply ih b' r' a' _ (List.nodup_cons.mpr ⟨fresh,nd⟩) next
      · intro p hp;rcases List.mem_cons.mp hp with rfl|hp; exact pick.earlier;exact lt p hp
      · simp only [List.length_cons];omega
    · exact Or.inr ⟨b',rfl,r'⟩

end QuiverMutation.Plane
