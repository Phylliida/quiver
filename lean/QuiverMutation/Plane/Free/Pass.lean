import QuiverMutation.Plane.Free.Allow

/-! # Projection descent accepts when the geometric tests hold

On a valid frame an uninterrupted path always exists. Use the known
existence of a legal exchange to show the new implementation actually
performs it. Only the mathematical comparison lemma uses `J`.
-/
namespace QuiverMutation.Plane.Free
open Matrix ST Bit Costed DyadicDescent
variable {n : ℕ} {U : Mat n} {b ref b' : Basis n} {sg : Query n} {φ : Fin n → ℝ}
    {x y t z g : Fin n} {J D : ℕ} {d : Bool} {e : Device n} {δ : ℝ}

lemma accepts {x y : Fin n} {m : Act} {c : ℤ} (ex : ExactHeight e.sg φ) (dec : Decreases φ b b')
    (h : (e.guard b b' x y m c).val = true) :
    (e.accept ref b b' x y m c).val = some (lost e.sg ref b',b') := by
  have ok : good (raw e.q) b b' = true := dec.good ex
  simp only [Device.accept,val_bind,h,tests_val,if_true,ok,val_pure,Option.map_some]

lemma cross_total (law : Laws U φ e.sg J) (ad : Admissible U e φ) (r : Reach U φ e.sg b) (adj : Adj b t z)
    (a : Active φ ref b) (hc : 0 ≤ b.contact U t z)
    (straight : 0 < b.contact U t z → rank φ ref t < rank φ ref z ∨ heights φ b t ≤ heights φ b z) :
    ∃ b', (e.cross U ref b t z).val = some (lost e.sg ref b',b') ∧ Reach U φ e.sg b' ∧
      Decreases φ b b' ∧ (lost e.sg ref b' = false → b' = b.perform U t z .sub ∧
        (0 < b.contact U t z → rank φ ref t < rank φ ref z)) := by
  have ne := adj_ne adj
  rcases hc.eq_or_lt with ze|hc
  · have d := ordinary_dec (r.nn law.ex) ne ze.le (Or.inl ze.symm) (by
      rw [←ze,Int.cast_zero,zero_mul]; exact r.nn law.ex z)
    have h := Reach.next r adj ze.le (Or.inl ze.symm) (show Act.sub.Legal _ from trivial) d
    refine ⟨_,?_,h,d,fun _ => ⟨rfl,fun l => by omega⟩⟩
    have ok := guard_true law ad r ne (show Act.sub.Legal _ from trivial) h (Or.inl rfl)
    have sel : (e.propose b t z (b.contact U t z)).val = some ⟨t,z,.sub⟩ := by
      rw [Device.propose,if_neg (not_lt.mpr hc),if_pos ze.symm];rfl
    simp only [Device.cross,val_bind,sel,step,adj_true adj,Act.Legal,and_self,if_true,store_eq]
    exact accepts law.ex d ok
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
  have h := Reach.next r adj' hp.le (Or.inr hxy) ac.1 dec
  refine ⟨_,?_,h,dec,?_⟩
  · have gu := guard_true law ad r (adj_ne adj') ac.1 h ac.2.2.1
    rw [he] at gu
    have sel := propose_eq law ad r (adj_ne adj') hc sh he ac
    have st : step U b ⟨x,y,m⟩ = some (b.perform U x y m) := by simp [step,adj_true adj',ac.1]
    simp only [Device.cross,val_bind,sel,st,store_eq]
    exact accepts law.ex dec gu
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

lemma walk_total (law : Laws U φ e.sg J) (ad : Admissible U e φ)
    (tr : Trip U φ (rank φ ref) b t g y)
    {k0 : ℕ} (len : (k0:ℤ) = dirZ d * (pos b g - pos b t))
    (k m : ℕ) (c : Basis n) (mk : m+k=k0) (r : Reach U φ e.sg c) (a : Active φ ref c)
    (trav : Travel U (rank φ ref) b t d m c) :
    ∃ reset out, (e.walk D U ref t d k c).val = some (reset,out) := by
  induction k generalizing m c with
  | zero => exact ⟨false,c,rfl⟩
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
    have route : 0 ≤ c.contact U t z ∧ (0 < c.contact U t z →
        rank φ ref t < rank φ ref z ∨ heights φ c t ≤ heights φ c z) := by
      rw [cte]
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
    obtain ⟨c',hc,rc',dec,hfin⟩ := cross_total law ad r adj a route.1 route.2
    rw [Device.walk,val_bind,hq]
    simp only [val_bind,show c.order q = z from rfl,hc]
    cases l : lost e.sg ref c' with
    | true => exact ⟨true,c',rfl⟩
    | false =>
      have a' : Active φ ref c' := ⟨fun i => (dec.le i).trans (a.le i),notlost law.ex l⟩
      obtain ⟨eff,lt⟩ := hfin l
      have st : Travel U (rank φ ref) b t d (m+1) c' := by
        rw [eff]
        refine trav.advance hpos (order_perform c t q) (sub_x ne.symm)
          (fun i h1 h2 => same_other _ _ h1 h2) ?_
        rw [←cte,sub_y]
        rcases route.1.eq_or_lt with h|h
        · exact Or.inl ⟨h.symm,by rw [←h,zero_smul,sub_zero]⟩
        · exact Or.inr ⟨h,rfl,lt h⟩
      exact ih (m+1) c' (by omega) rc' a' st

lemma no_reject (law : Laws U φ e.sg J) (ad : Admissible U e φ) (k : ℕ) (s : Stage n)
    (h : Valid U e φ δ k s) : (e.go D U s).val ≠ .reject := by
  simp only [Device.go,val_bind,pick_val]
  rcases select_spec law.ex s.ref s.cur U with ⟨stop,_⟩|⟨x,y,sel,pick⟩
  · rw [stop];simp
  rw [sel];simp only [val_bind,Device.sweep,small_val]
  have hxy := pick.earlier
  have ne : x ≠ y := fun e => hxy.ne (congrArg _ e)
  obtain ⟨t,g,hs,eq,le⟩ := shorter_spec law h.cur.reach ne pick.positive
  have tr := pick_trip law h.cur.reach pick eq le
  let right := decide ((s.cur.order.symm t).val < (s.cur.order.symm g).val)
  let k' := Nat.dist (s.cur.order.symm t).val (s.cur.order.symm g).val
  have np : pos s.cur t ≠ pos s.cur g := by
    apply pos_inj.ne; rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact ne;exact ne.symm
  have hk : (k':ℤ) = dirZ right * (pos s.cur g - pos s.cur t) := by
    simp only [k',Nat.dist,dirZ,right,decide_eq_true_eq,pos]; split <;> omega
  obtain ⟨reset,out,hw⟩ := walk_total (D:=D) law ad tr hk k' 0 s.cur (Nat.zero_add k') h.cur.reach h.active
    (Travel.start t right)
  simp only [Device.sg] at hs
  rw [hs]
  dsimp only
  rw [hw];simp

lemma reduce_of_checks (law : Laws U φ e.sg J) (ad : Admissible U e φ)
    (md : Model e φ δ) (ht : IsUnitri U) (ok : ∃ φ δ, Model e φ δ) (hc : IsConnected (Uᵀ - U)) (D : ℕ) :
    ∃ V, (Free.reduceC e D U ht ok).val = some V ∧ Dyadic.isConnectedB (V + Vᵀ) = true := by
  obtain ⟨k,hk⟩ := high_exists φ (start e.sg) md.pos
  have ready : (initial e).val.2 := (initial_ok e).mpr (ad.cols .init)
  have pos := (transition md ht D k).complete (no_reject law ad k)
    (initial_valid ready hk) (terminates ht ok D ready)
  obtain ⟨s,finish,v,fin⟩ := pos
  have result : (Free.reduceC e D U ht ok).val = some (gramM U s.cur.slots) := by
    rw [Free.reduceC];dsimp only;rw [dif_pos ready]
    change Option.map (fun b => gramM U b.slots) (loop (e.go D U) (first e) _).val = _
    rw [finish];rfl
  exact ⟨_,result,cert_connected ht (Free.reduce_sound ht ok result) hc⟩

end QuiverMutation.Plane.Free
