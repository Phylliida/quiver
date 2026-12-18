import QuiverMutation.Seven.Subdivision.Rewire

/-! # Lifting every possible exclusion through a clean subdivision -/
namespace QuiverMutation.Seven
open Patterns Subdivision
variable {m n : ℕ} {A B : Mat n} {z x y : Fin n} {Q : Mat m} {H : Finset (Fin m)} {L : Layout m n}

lemma Fits.not_shared (g : Fits A Q H L) {i j} (hi : i ∈ H) (hj : j ∈ H) (ne : j ≠ i)
    {x} (a : Inside (L.path i) (L.len i) x) (b : ∃ t ≤ L.len j, L.path j t = x) : False := by
  obtain ⟨t,u,rfl⟩ := b
  exact (g.wire i hi).fresh a.choose a.choose_spec.1 a.choose_spec.2.1 (by
    rw [a.choose_spec.2.2];exact g.pending hi hj ne _ u)

lemma Fits.core_keep (g : Fits A Q H L) (b : Branching Q H) (s : Split A B x y z)
    (hx : Slim A x) (hy : Slim A y) (nz : z ∉ L.used H) (i j) (a : i ∉ H) (c : j ∉ H) :
    B (L.e i) (L.e j) = Q i j := by
  have ne (i) : L.e i ≠ z := fun e => nz (e ▸ L.base H i)
  refine (s.keep _ _ (ne i) (ne j) ?_).trans (g.core i j a c)
  have both (h : Slim A (L.e i)) (u : Slim A (L.e j)) (z : |A (L.e i) (L.e j)| = 1) : False := by
    rw [g.core _ _ a c] at z
    rcases b.2 i j a c z with p|p
    · exact p.not_ge (g.slim s.orig b.1 a h).bound
    exact p.not_ge (g.slim s.orig b.1 c u).bound
  rintro (⟨h,u⟩|⟨h,u⟩)
  · exact both (h.symm ▸ hx) (u.symm ▸ hy) (by rw [h,u,s.unit])
  exact both (h.symm ▸ hy) (u.symm ▸ hx) (by rw [h,u,s.symm.unit])

theorem Fits.split (g : Fits A Q H L) (b : Branching Q H) (s : Split A B x y z)
    (hx : Slim A x) (hy : Slim A y) (nz : z ∉ L.used H) : Stretch B Q H := by
  by_cases u : x ∈ L.used H ∧ y ∈ L.used H
  swap
  · apply g.transport id (Function.injective_id.injOn)
    intro i a j c;refine s.keep i j (fun e => nz (e ▸ a)) (fun e => nz (e ▸ c)) ?_
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact u ⟨a,c⟩
    exact u ⟨c,a⟩
  choose p l ok using (show ∀ i, ∃ p l, i ∈ H → Replace A B x y z (L.used H) (L.path i) (L.len i) p l from by
    intro i;by_cases h : i ∈ H
    · obtain ⟨p,l,w⟩ := rewire s (g.build.path i h) nz u.1 u.2;exact ⟨_,_,fun _ => w⟩
    exact ⟨L.path i,0,fun a => (h a).elim⟩)
  apply Build.stretch (U:=insert z (L.used H)) (e:=L.e) (p:=p) (l:=l)
  refine ⟨fun i _ => Set.mem_insert_of_mem _ (L.base H i),g.build.inj,g.core_keep b s hx hy nz,
    fun i a => (ok i a).path,?_,?_,?_⟩
  · intro i a j c h;rcases (ok i a).inside _ h with t|t
    · exact g.build.new _ a _ c t
    exact nz (t ▸ L.base H j)
  · intro i a j c ne t u v
    by_cases m : t = z
    · subst t
      rcases (ok i a).born u with d|d
      · exact g.not_shared a c ne d ((ok j c).both v).1
      exact g.not_shared a c ne d ((ok j c).both v).2
    exact g.build.disj _ a _ c ne t (((ok i a).inside _ u).resolve_right m) (((ok j c).inside _ v).resolve_right m)
  intro i a; obtain ⟨l,r,l0,r0,eq1,eq2,w,t⟩ := g.ends i a
  exact ⟨l,r,l0,r0,(ok i a).first.trans eq1,(ok i a).last.trans eq2,fun s => ((ok i a).seen s).trans (w s),t⟩

/-- A forbidden induced occurrence in a diagram with one vertex deleted
lifts along any subdivision of a unit edge between two degree-≤2 vertices. -/
theorem Subdivision.Split.lift_forbidden (s : Split A B x y z) (hx : Slim A x) (hy : Slim A y)
    {u : Fin m → Fin n} (inj : Function.Injective u) (nz : ∀ i, u i ≠ z)
    (bad : Forbidden (A.submatrix u u)) : Forbidden B := by
  let AA : Mat n := fun i j => if i = z ∨ j = z then 0 else A i j
  have eq : AA.submatrix u u = A.submatrix u u := by funext i j;simp [AA,nz]
  rw [←eq] at bad
  have old := bad.push inj
  have absent {r} {Q : Mat r} {H : Finset (Fin r)} {L : Layout r n} (g : Fits AA Q H L)
      (full : ∀ i, i ∉ H → ∃ j, Q i j ≠ 0) (sq : IsSkew Q) : z ∉ L.used H := by
    have iso (j) : AA z j = 0 := by simp [AA]
    have skew : IsSkew AA := by intro i j;unfold AA; have := s.orig i j;split_ifs <;> omega
    intro h
    rcases g.roles h with ⟨i,t,a⟩|⟨i,t,j,l,b,a⟩
    · obtain ⟨j,d⟩ := full i t
      obtain ⟨v,_,ne⟩ := g.next_to skew sq t d
      exact ne (by rw [a,iso])
    have := (g.wire i t).unit j b;rw [a,iso,abs_zero] at this;omega
  have split : Split AA B x y z := by
    have f : ∀ i j, i ≠ z → j ≠ z → AA i j = A i j := fun _ _ a b => if_neg (not_or_intro a b)
    refine ⟨?_,s.sk,s.diff,s.xz,s.yz,by rw [f _ _ s.xz s.yz,s.unit],s.clear,by rw [f _ _ s.xz s.yz,s.left],
      by rw [f _ _ s.xz s.yz,s.right],s.only,fun i j a b c => by rw [f _ _ a b,s.keep _ _ a b c]⟩
    intro i j;unfold AA;have := s.orig i j;split_ifs <;> omega
  have sl (i) (h : Slim A i) : Slim AA i := by
    intro a b c d e f;apply h a b c <;> unfold AA at d e f <;> split_ifs at d e f <;> first | contradiction | assumption
  rcases old with ⟨a,b,c,L,g⟩|⟨L,g⟩
  · have bb := branches a b c
    exact .inl ⟨_,_,_,g.split bb split (sl x hx) (sl y hy) (absent g (by cases a <;> cases b <;> cases c <;> decide +kernel) bb.1)⟩
  exact .inr (g.split twin_branches split (sl x hx) (sl y hy) (absent g (by decide +kernel) twin_branches.1))
end QuiverMutation.Seven
