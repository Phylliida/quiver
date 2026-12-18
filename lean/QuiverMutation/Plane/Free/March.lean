import QuiverMutation.Plane.Free.Exchange

/-! ## Progress on every completed sweep

We do not assume an exceptional sequence or an unobstructed route. The
actual successful walk certifies nonnegative contacts for the whole
travelled interval. Selection rules out *positive* contacts with earlier
intermediate labels. This is enough for the first-repetition barrier. -/
namespace QuiverMutation.Plane.Free
open Matrix ST Bit Costed DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {φ : Fin n → ℝ}
    {x y t g : Fin n} {d reset : Bool} {e : Device n} {δ : ℝ} {D : ℕ}

structure Path (U : Mat n) (φ : Fin n → ℝ) (f : Fin n → ℕ) (b : Basis n) (t g y : Fin n) : Prop where
  ct : 0 < b.contact U t g
  le : heights φ b t ≤ heights φ b g
  before : f t ≤ f y
  way : ∀ z, Between b t z g → 0 < b.contact U t z → f y < f z

lemma path_of_pick (sel : Pick U (rank φ ref) b x y)
    (eq : (t = x ∧ g = y) ∨ (t = y ∧ g = x)) (le : heights φ b t ≤ heights φ b g) :
    Path U φ (rank φ ref) b t g y := by
  have hc : 0 < b.contact U t g := by
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact sel.positive; rw [Basis.symm]; exact sel.positive
  refine ⟨hc,le,?_,fun z hz => ?_⟩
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


def Paid (φ : Fin n → ℝ) (δ : ℝ) (ref b : Basis n) :=
  ∃ z, δ ≤ heights φ ref z ∧ 2*heights φ b z ≤ heights φ ref z

lemma march (md : Model e φ δ) (tr : Path U φ (rank φ ref) b t g y)
    {k0 : ℕ} (len : (k0:ℤ) = dirZ d * (pos b g - pos b t))
    (k m : ℕ) (c : Basis n) (mk : m+k=k0) (r : Kept U e φ c) (a : Active φ ref c)
    (trav : Travel U (rank φ ref) b t d m c)
    (hw : (e.walk D U ref t d k c).val = some (reset,b')) :
    Kept U e φ b' ∧ (∀ i, heights φ b' i ≤ heights φ ref i) ∧
    (reset → Paid φ δ ref b') ∧ (reset = false → Active φ ref b' ∧ Travel U (rank φ ref) b t d k0 b') := by
  induction k generalizing m c with
  | zero =>
    simp only [Nat.add_zero] at mk; subst m
    simp only [Device.walk,val_pure,Option.some.injEq,Prod.mk.injEq] at hw
    obtain ⟨rfl,rfl⟩ := hw
    exact ⟨r,a.le,by simp,fun _ => ⟨a,trav⟩⟩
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
    have cte : c.contact U t z = b.contact U t z := by simp only [Basis.contact,trav.trav,zu]
    rw [Device.walk,val_bind,hq] at hw
    simp only [val_bind] at hw
    change (match (e.cross U ref c t z).val with
      | none => pure none
      | some (true,c') => pure (some (true,c'))
      | some (false,c') => e.walk D U ref t d k c').val = _ at hw
    cases act : (e.cross U ref c t z).val with
    | none => rw [act] at hw;cases hw
    | some p =>
      obtain ⟨restart,c'⟩ := p
      have step := cross_ok md r a act
      rw [act] at hw
      cases restart with
      | true =>
        change some (true,c') = _ at hw
        cases hw
        exact ⟨step.kept,fun i => (step.dec.le i).trans (a.le i),step.paid,by simp⟩
      | false =>
        have force : 0 < c.contact U t z → rank φ ref t < rank φ ref z ∨ heights φ c t ≤ heights φ c z := by
          rw [cte];intro h
          by_cases zg : z = g
          · right;rw [heights,heights,trav.trav,zu,zg]; exact tr.le
          have diff : pos b z ≠ pos b g := fun h => zg (pos_inj h)
          have thru : Between b t z g := by
            change pos b z = _ at hz
            unfold Between; cases d <;> simp [dirZ] at hz len <;> omega
          exact Or.inl (tr.before.trans_lt (tr.way z thru h))
        obtain ⟨eff,lt⟩ := step.advance rfl force
        have st : Travel U (rank φ ref) b t d (m+1) c' := by
          rw [eff]
          refine trav.advance hpos (order_perform c t q) (sub_x ne.symm)
            (fun i h1 h2 => same_other _ _ h1 h2) ?_
          rw [←cte,sub_y]
          rcases step.nn.eq_or_lt with h|h
          · exact Or.inl ⟨h.symm,by rw [←h,zero_smul,sub_zero]⟩
          · exact Or.inr ⟨h,rfl,lt h⟩
        exact ih (m+1) c' (by omega) step.kept (step.active rfl) st hw

lemma completed (md : Model e φ δ) (r : Kept U e φ b) (a : Active φ ref b)
    (sel : Pick U (rank φ ref) b x y) (hw : (e.sweep D U ref b x y).val = some (reset,b')) :
    Kept U e φ b' ∧ (∀ i, heights φ b' i ≤ heights φ ref i) ∧
    (reset → Paid φ δ ref b') ∧ (reset = false → Active φ ref b' ∧ Done U (rank φ ref) b x y b') := by
  have hxy := sel.earlier
  have ne : x ≠ y := fun e => hxy.ne (congrArg _ e)
  rw [Device.sweep,val_bind,small_val] at hw
  cases hs : shorter (raw e.q) b (b.contact U x y) x y with
  | none => rw [hs] at hw;cases hw
  | some tg =>
    obtain ⟨t,g⟩ := tg
    rw [hs] at hw
    obtain ⟨eq,le,-⟩ := short_ok md.ex hs
    have tr := path_of_pick sel eq le
    let right := decide ((b.order.symm t).val < (b.order.symm g).val)
    let k := Nat.dist (b.order.symm t).val (b.order.symm g).val
    have np : pos b t ≠ pos b g := by
      apply pos_inj.ne; rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ne;exact ne.symm
    have hk : (k:ℤ) = dirZ right * (pos b g - pos b t) := by
      simp only [k,Nat.dist,dirZ,right,decide_eq_true_eq,pos]; split <;> omega
    obtain ⟨kept,low,pay,last⟩ := march (D:=D) md tr hk k 0 b (Nat.zero_add k) r a (Travel.start t right) hw
    refine ⟨kept,low,pay,fun l => ?_⟩
    obtain ⟨ac,h⟩ := last l
    have iff' (i : Fin n) : Past b t right k i ↔
        ((pos b t < pos b i ∧ pos b i ≤ pos b g) ∨ (pos b g ≤ pos b i ∧ pos b i < pos b t)) := by
      unfold Past; rw [hk]; constructor
      · rintro ⟨-,l1,l2⟩; rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at l1 l2 <;> omega
      · intro h'
        have hne : i ≠ t := by rintro rfl;omega
        refine ⟨hne,?_⟩;rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at hk ⊢ <;> omega
    have pg := (iff' g).mpr (by omega)
    have ⟨chg,lt⟩ : b'.X g = b.X g - b.contact U t g • b.X t ∧ rank φ ref t < rank φ ref g := by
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
        exact absurd (tr.way i (by unfold Between;omega) hc) (not_lt.mpr hi.le)
      · exact h.unp i hit p
    · rw [h.post,hk,←mul_assoc,dirZ_sq];ring
    · by_cases p : Past b t right k i
      · rw [h.posp i p]
        have bp := (iff' i).mp p
        unfold shiftPos; rcases Bool.eq_false_or_eq_true right with hr|hr <;> simp [hr,dirZ] at hk ⊢ <;> split_ifs <;> omega
      · rw [h.posu i hit p]; rw [iff'] at p
        unfold shiftPos; split_ifs <;> omega
    · have past := (iff' i).mpr (by omega)
      rcases h.pas i past with ⟨z,-⟩|⟨p,-⟩
      · exact z
      · exact absurd (tr.way i hb p) (not_lt.mpr hi.le)

end QuiverMutation.Plane.Free
