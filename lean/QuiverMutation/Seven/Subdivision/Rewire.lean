import QuiverMutation.Seven.Subdivision.Lift

namespace QuiverMutation.Seven.Subdivision
variable {n : ℕ} {A B : Mat n} {z x y : Fin n} {U : Set (Fin n)}
  {a d : ℕ} {f : ℕ → Fin n}

/-- Endpoint, sign set and existing interior vertices do not change.
If the path grows, it contained both x and y and at least one internally. -/
structure Replace (A B : Mat n) (x y z : Fin n) (U : Set (Fin n))
    (f : ℕ → Fin n) (d : ℕ) (g : ℕ → Fin n) (l : ℕ) : Prop where
  path : StringPath B (insert z U) g l
  first : g 0 = f 0
  last : g l = f d
  seen : ∀ a, Seen B g l a ↔ Seen A f d a
  inside : ∀ t, Inside g l t → Inside f d t ∨ t = z
  born : Inside g l z → Inside f d x ∨ Inside f d y
  both : Inside g l z → (∃ i ≤ d, f i = x) ∧ ∃ j ≤ d, f j = y

lemma Replace.rev {g l} (h : Replace A B y x z U f d g l) : Replace A B x y z U f d g l :=
  ⟨h.path,h.first,h.last,h.seen,h.inside,fun b => (h.born b).symm,fun b => (h.both b).symm⟩

lemma rewire_at (s : Split A B (f a) (f (a+1)) z) (t : StringPath A U f d)
    (l : a < d) (fresh : z ∉ U) : Replace A B (f a) (f (a+1)) z U f d (extend f a z) (d+1) := by
  refine ⟨Insert.path s t l fresh,by simp [extend],?_,Insert.signs s t l fresh,
    fun _ => (inside l).mp,fun _ => ?_,fun _ => ⟨⟨_,l.le,rfl⟩,⟨_,l,rfl⟩⟩⟩
  · rw [extend,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]
  by_cases e : 0 < a
  · exact .inl ⟨a,e,l,rfl⟩
  exact .inr ⟨a+1,by omega,by have := t.len;omega,rfl⟩

lemma rewire (s : Split A B x y z) (t : StringPath A U f d) (fresh : z ∉ U)
    (ux : x ∈ U) (uy : y ∈ U) :
    ∃ g l, Replace A B x y z U f d g l := by
  by_cases hit : ∃ i < d, Pair x y (f i) (f (i+1))
  · obtain ⟨i,u,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hit
    · exact ⟨_,_,rewire_at s t u fresh⟩
    exact ⟨_,_,(rewire_at s.symm t u fresh).rev⟩
  push Not at hit
  have nz (i) (l : i ≤ d) : f i ≠ z := fun e => fresh (e ▸ t.inc _ l)
  have ee (i) (l : i < d) : B (f i) (f (i+1)) = A (f i) (f (i+1)) :=
    s.keep _ _ (nz i l.le) (nz _ l) (hit i l)
  have never : ¬Inside f d z := fun ⟨_,_,l,g⟩ => nz _ l.le g
  refine ⟨f,d,⟨t.len,fun i l => Set.mem_insert_of_mem _ (t.inc i l),t.inj,
    fun i l => by rw [ee i l,t.unit i l],?_⟩,rfl,rfl,?_,fun _ a => .inl a,
    fun h => (never h).elim,fun h => (never h).elim⟩
  · intro i lo hi j m u v
    rcases Set.mem_insert_iff.mp m with eq|old
    · rw [eq,s.sk]
      have step (x y : Fin n) (eq : f i = x) (m : y ∈ U) (ne : A x y ≠ 0)
          (no : ∀ j, j < d → ¬ Pair x y (f j) (f (j+1))) : False := by
        subst x
        apply ne;apply t.only i lo hi y m
        · intro h;exact no (i-1) (by omega) (.inr ⟨h.symm,by rw [show i-1+1=i by omega]⟩)
        intro h;exact no i hi (.inl ⟨rfl,h.symm⟩)
      exact neg_eq_zero.mpr (s.only _
        (fun h => step x y h uy (by rw [←abs_ne_zero,s.unit];decide) hit)
        (fun h => step y x h ux (by rw [←abs_ne_zero,s.symm.unit];decide) (fun j l q => hit j l q.symm)))
    by_contra h
    exact (s.prev _ _ (nz i hi.le) (fun e => fresh (e ▸ old)) h).1 (t.only i lo hi j old u v)
  intro v;unfold Seen;exact exists_congr fun i => and_congr_right fun l => by rw [ee i l]
end QuiverMutation.Seven.Subdivision
