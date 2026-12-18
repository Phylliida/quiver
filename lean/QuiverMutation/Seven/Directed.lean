import QuiverMutation.Seven.Orbit

/-! # Detecting acyclicity with the ordinary Cartan companion -/
namespace QuiverMutation.Seven
open UnitAlgo
variable {n : ℕ} {B : Mat n}

def Loop (B : Mat n) (d : ℕ) : Prop := 0 < d ∧ ∃ f, IsPathIn B (fun _ => True) f d ∧ f 0 = f d

lemma loop_exists (sk : IsSkew B) (cyc : ¬ IsAcyclic B) : ∃ d, Loop B d := by
  by_contra no
  have irr (i : Fin n) : i ∉ ancSet B Finset.univ i := by
    intro h
    obtain ⟨k,f,hf,hk,s,t⟩ := ancSet_path h (Finset.mem_univ i)
    exact no ⟨k,hk,f,⟨fun _ _ => trivial,hf.2⟩,s.trans t.symm⟩
  apply cyc
  apply Gabriel.isAcyclic_of_zheight sk (fun i => (ancSet B Finset.univ i).card)
  intro i j e
  have m := mem_ancSet_base (Finset.mem_univ i) e
  exact_mod_cast Finset.card_lt_card (show ancSet B Finset.univ i ⊂ ancSet B Finset.univ j from
    ⟨ancSet_trans m,fun h => irr i (h m)⟩)

/-- Every non-DAG contains a directed *induced* cycle. -/
theorem directed_cycle (sk : IsSkew B) (cyc : ¬ IsAcyclic B) :
    ∃ l, ∃ w : Fin l → Fin n, IsChordlessCycle B w ∧ IsFwd B w := by
  classical
  have ex := loop_exists sk cyc
  let r := Nat.find ex
  obtain ⟨hr,f,path,close⟩ := (show Loop B r from Nat.find_spec ex)
  have min : ∀ i < r, ¬Loop B i := fun _ => Nat.find_min ex
  have inj (i j : ℕ) (lt : i < j) (le : j ≤ r) (lt' : j-i < r) : f i ≠ f j := by
    intro e; apply min _ lt'
    refine ⟨by omega,fun a => f (a+i),⟨fun _ _ => trivial,fun a ha => ?_⟩,?_⟩
    · beta_reduce;rw [show a+1+i=a+i+1 by omega];exact path.2 _ (by omega)
    · beta_reduce;rw [zero_add,Nat.sub_add_cancel lt.le];exact e
  have chord (i j : ℕ) (lt : i+2 ≤ j) (le : j ≤ r) (lt' : j-i+2 ≤ r) : B (f i) (f j) = 0 := by
    rcases lt_trichotomy (B (f i) (f j)) 0 with neg|eq|pos
    · exfalso
      apply min (j-i+1) (by omega)
      refine ⟨by omega,fun a => if a ≤ j-i then f (a+i) else f i,
        ⟨fun _ _ => trivial,fun a ha => ?_⟩,?_⟩
      · beta_reduce;rw [if_pos (by omega)];split
        · rw [show a+1+i=a+i+1 by omega];exact path.2 _ (by omega)
        · rw [show a+i=j by omega,sk];omega
      · beta_reduce;rw [if_pos (by omega),if_neg (by omega),zero_add]
    · exact eq
    · exfalso
      apply min (r-(j-i-1)) (by omega)
      refine ⟨by omega,_,path.shortcut (by omega : i < j) le pos,?_⟩
      rw [if_pos (by omega),if_neg (by omega),Nat.sub_add_cancel (by omega)]; exact close
  have len : 3 ≤ r := by
    have e := path.2 0 hr
    by_contra! h
    have t := path.2 (r-1) (by omega)
    rw [Nat.sub_add_cancel hr,←close] at t
    rcases (show r = 1 ∨ r = 2 by omega) with g|g
    · rw [g] at close;rw [show 0+1=1 by rfl,←close] at e;have := sk (f 0) (f 0);omega
    · rw [show r-1=0+1 by omega,sk] at t;omega
  let d := r-2
  let g := fun i => f (i+1)
  have dn : d+2=r := by omega
  have endp : 0 < B (g d) (f 0) := by
    have t := path.2 (d+1) (by omega)
    rw [dn,←close] at t;exact t
  have a : Arc B (f 0) g d := by
    refine ⟨by omega,fun i hi => (inj 0 (i+1) (by omega) (by omega) (by omega)).symm,
      fun i j lt le => inj _ _ (Nat.succ_lt_succ lt) (by omega) (by omega),
      fun i hi => (path.2 (i+1) (by omega)).ne',
      fun i j lt le => chord (i+1) (j+1) (by omega) (by omega) (by omega),
      (path.2 0 hr).ne',by rw [sk];exact neg_ne_zero.mpr endp.ne',
      fun i hi le => chord 0 (i+1) (by omega) (by omega) (by omega)⟩
  exact ⟨_,_,a.cycle sk,(rim_edges (0 < ·)).mpr ⟨path.2 0 hr,fun i hi => path.2 (i+1) (by omega),endp⟩⟩

/-- For arbitrary skew matrices, acyclicity is precisely admissibility of
the generalized Cartan signing. -/
theorem cartan_admissible_iff (sk : IsSkew B) : Admissible (cartan B) B ↔ IsAcyclic B := by
  constructor
  · intro adm
    by_contra no
    obtain ⟨l,w,hw,fwd⟩ := directed_cycle sk no
    have odd := (adm.2.2 _ _ hw).mpr (.inl fwd)
    have empty : (Finset.univ.filter fun i => 0 < cartan B (w i) (w (finRotate l i))) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i _;rw [cartan,if_neg (cyc_ne sk hw i)];simp
    rw [empty,Finset.card_empty] at odd;exact Nat.not_odd_zero odd
  · intro ac
    obtain ⟨r,hr⟩ := exists_rank sk ac
    have e : restrictM B Finset.univ = B := by funext i j; simp [restrictM]
    simpa only [e] using cartan_restrict_admissible sk (I := Finset.univ) r
      (fun a b _ _ => hr a b)
end QuiverMutation.Seven
