import QuiverMutation.Seven.Endgame.Encode
namespace QuiverMutation.Seven.Endgame
open Patterns Mask FiniteType Wheel
variable {i n m U d : ℕ} {N : Query} {v : ℕ → Fin n} {B S : Mat n}

/-- A path closing back to its start. Index d is the last vertex, not
another copy of the first one. -/
def isLink (q : ℤ → ℕ) := q 1 ||| q (-1)
def cycleMask (U m : ℕ) (N : Query) (d : ℕ) (p : ℕ → ℕ) :=
  if 2 ≤ d ∧ locOK m (d+1) p then
    isLink (N (p 0) (p d)) &&& every U d fun a =>
      isLink (N (p a) (p (a+1))) &&& every U (d+1) fun b =>
        if a+2 ≤ b ∧ (a ≠ 0 ∨ b ≠ d) then N (p a) (p b) 0 else U
  else 0

def goes (U : ℕ) (N : Query) (d : ℕ) (p : ℕ → ℕ) :=
  let run (w : ℤ) := (every U d fun a => N (p a) (p (a+1)) w) &&& N (p d) (p 0) w
  run 1 ||| run (-1)
def mixedMask (U m : ℕ) (N : Query) (p : List ℕ) :=
  minus (cycleMask U m N (p.length-1) (atN p)) (goes U N (p.length-1) (atN p))

lemma read_link (r : Reflects B m v N i) {a b} (x : a < m) (y : b < m)
    (h : bit i (isLink (N a b))) : B (v a) (v b) = 1 ∨ B (v a) (v b) = -1 := by
  rwa [isLink,lor,r _ _ x y,r _ _ x y] at h

structure CircuitInfo (B : Mat n) (w : ℕ → Fin n) (d : ℕ) : Prop where
  inj : ∀ a b, a ≤ d → b ≤ d → w a = w b → a=b
  ring : Loop (d+1) (pull B w) id d
  mixed : ¬tour (pull B w) id d

def On (w : ℕ → Fin n) (d : ℕ) (x : Fin n) := ∃ j ≤ d, w j=x

lemma read_cycle (u : bit i U) (s : IsSkew B) (r : Reflects B m v N i)
    (inj : ∀ a b, a < m → b < m → v a=v b → a=b)
    {p : ℕ → ℕ} (h : bit i (minus (cycleMask U m N d p) (goes U N d p))) :
    (∀ a ≤ d, p a < m) ∧ CircuitInfo B (v ∘ p) d := by
  obtain ⟨t,f⟩ := (diff _ _ _).mp h
  unfold cycleMask at t;split at t
  next g =>
    obtain ⟨b,l⟩ := loc_bound g.2
    obtain ⟨x,y⟩ := (land _ _ _).mp t
    have bound (a) (v : a ≤ d) := b a (Nat.lt_succ_of_le v)
    have e (a) (v : a < d) := (land _ _ _).mp (((over_iff _ _ _ _).mp y).2 a v)
    have el (a) (v : a < d) := read_link r (bound a v.le) (bound (a+1) v) (e a v).1
    have last := read_link r (bound 0 (by omega)) (bound d le_rfl) x
    have sk := s (v (p 0)) (v (p d))
    refine ⟨bound,fun a b u z eq => l a b (by omega) (by omega) (inj _ _ (bound _ u) (bound _ z) eq),⟨g.1,fun j h => ?_,?_,?_,?_,?_⟩,?_⟩
    · exact Nat.lt_succ_of_le h
    · intro a b h w; exact h.ne
    · intro a t; exact show B (v (p a)) (v (p (a+1))) ≠ 0 by have := el a t;change B (v (p a)) (v (p (a+1))) = 1 ∨ B (v (p a)) (v (p (a+1))) = -1 at this;omega
    · exact show B (v (p 0)) (v (p d)) ≠ 0 by omega
    · intro a b h w q;have z := ((over_iff _ _ _ _).mp (e a (by omega)).2).2 b (by omega)
      rw [if_pos ⟨h,q⟩] at z;exact (r _ _ (bound a (by omega)) (bound b w) _).mp z
    intro z;apply f;unfold tour pull at z; simp only [id_eq, Function.comp_apply] at z
    rw [goes,lor];rcases z with ⟨z,z'⟩|⟨z,z'⟩
    · left;rw [land,over_iff];refine ⟨⟨u,fun a t => (r _ _ (bound a t.le) (bound _ t) _).mpr ?_⟩,
        (r _ _ (bound d le_rfl) (bound 0 (by omega)) _).mpr ?_⟩
      · exact (el a t).resolve_right (fun eq => (z a t).not_ge (le_of_eq_of_le eq (by decide)))
      · change 0 < B (v (p d)) (v (p 0)) at z';omega
    right;rw [land,over_iff];refine ⟨⟨u,fun a t => (r _ _ (bound a t.le) (bound _ t) _).mpr ?_⟩,
        (r _ _ (bound d le_rfl) (bound 0 (by omega)) _).mpr ?_⟩
    · exact (el a t).resolve_left (fun eq => (z a t).not_ge (le_of_le_of_eq (by decide) eq.symm))
    · change B (v (p d)) (v (p 0)) < 0 at z';omega
  exact (zero _ t).elim

lemma CircuitInfo.rad {w : ℕ → Fin n} (c : CircuitInfo B w d) (s : IsSkew B) (t : Thin B S) :
    ∃ y, y ≠ 0 ∧ bil S y y = 0 ∧ ∀ x, y x ≠ 0 ↔ On w d x := by
  obtain ⟨l,rfl⟩ : ∃ l, d=l+1 := ⟨d-1,by have := c.ring.len;omega⟩
  have len := c.ring.len
  have ne (i j) (u : i < j) (z : j ≤ l+1) : w i ≠ w j := fun e => u.ne (c.inj _ _ (by omega) z e)
  have a : Arc B (w 0) (fun i => w (i+1)) l :=
    ⟨by omega,fun i h => (ne 0 (i+1) (by omega) (by omega)).symm,
      fun i j u v => ne _ _ (by omega) (by omega),fun i h => c.ring.edge (i+1) (by omega),
      fun i j h u => c.ring.gap (i+1) (j+1) (by omega) (by omega) (by omega),
      c.ring.edge 0 (by omega),c.ring.close,fun i h u => c.ring.gap 0 (i+1) (by omega) (by omega) (by omega)⟩
  have cyc := a.cycle s
  have bad : Mixed B (rim (w 0) (fun i => w (i+1)) l) := by
    intro g;apply c.mixed
    apply (loop_rule s t.adm c.ring (fun x y l v => c.inj _ _ (by omega) (by omega))).mp
    have h : Odd (count S _) := (t.adm.2.2 _ _ cyc).mpr g
    rw [rim_count] at h;unfold tally pull;rw [Finset.sum_range_succ',add_comm (Finset.sum _ _) (ind _)];exact h
  obtain ⟨y,zy,h,q⟩ := blocking_radical t.adm t.sym s t.psd cyc bad
  refine ⟨y,zy,h,fun x => (q x).trans ?_⟩
  constructor
  · rintro ⟨j,rfl⟩;rcases rim_cases j with rfl|⟨i,b,rfl⟩
    · exact ⟨0,by omega,rfl⟩
    exact ⟨i+1,by omega,(rim_succ (p:=w 0) (f:=fun i => w (i+1)) b).symm⟩
  rintro ⟨_|j,b,rfl⟩
  · exact ⟨0,rfl⟩
  exact ⟨⟨j+1,by omega⟩,rim_succ _⟩

structure Conflict where
  a : List ℕ
  b : List ℕ

def Conflict.test (U m : ℕ) (N : Query) (c : Conflict) :=
  if (List.range (c.b.length-1+1)).all (fun j => atN c.b j != atN c.a 0) then
    mixedMask U m N c.a &&& mixedMask U m N c.b else 0

lemma Conflict.sound (u : bit i U) (s : IsSkew B) (t : Thin B S) (r : Reflects B m v N i)
    (inj : ∀ x y, x < m → y < m → v x=v y → x=y) {c : Conflict} (h : bit i (c.test U m N)) : False := by
  unfold test at h;split at h
  next g =>
    obtain ⟨x,y⟩ := (land _ _ _).mp h
    obtain ⟨a,z⟩ := read_cycle u s r inj (p:=atN c.a) x
    obtain ⟨b,w⟩ := read_cycle u s r inj (p:=atN c.b) y
    obtain ⟨p,_,e,sp⟩ := z.rad s t
    obtain ⟨q,ne,l,sq⟩ := w.rad s t
    obtain ⟨_,reg⟩ := t.regular
    obtain ⟨j,u,mj⟩ := (sq (v (atN c.a 0))).mp (reg.supp t.sym t.psd ne l e ((sp _).mpr ⟨0,by omega,rfl⟩))
    simp only [List.all_eq_true,List.mem_range,bne_iff_ne] at g
    exact g j (by omega) (inj _ _ (b _ u) (a _ (by omega)) mj)
  exact zero _ h
end QuiverMutation.Seven.Endgame
namespace QuiverMutation.Seven.Endgame
open Mask
structure Proofs where
  copies : List Copy
  conflicts : List Conflict := []

def Proofs.accept (U m k : ℕ) (N : Net) (p : Proofs) :=
  let q := query U N k
  union p.copies (Copy.test U m q) ||| union p.conflicts (Conflict.test U m q)

theorem Proofs.sound {n i m U k} {N : Net} {B : Mat n} (s : IsSkew B) {v}
    (h : Shows B m v (eval N i)) (l : k < m) (u : bit i U) (input : Pass (mutate (v k) B))
    {p : Proofs} (c : bit i (p.accept U m k N)) : False := by
  have t := query_iff u h l
  simp only [accept,lor,union_iff] at c
  rcases c with ⟨_,_,x⟩|⟨_,_,x⟩
  · exact input.2 (Copy.sound u h.1 t x)
  obtain ⟨_,g⟩ := input.1
  exact Conflict.sound u (mutate_isSkew s) g t h.1 x

def innerTest (u : Shape) (k : ℕ) (p : Proofs) : Bool :=
  let d := dims u
  minus (headOK d u) (p.accept (full d) u.size k (diagram u d)) == 0

theorem inner_sound {n} {M : Mat n} {a U} {u : Shape} {k} {p} (b : Pose M a U)
    (s : IsSkew M) (q : u = b.shape) (l : k < u.size)
    (h : Pass (mutate (b.idx k) M)) (c : innerTest u k p) : False := by
  subst u
  obtain ⟨i,g⟩ := b.some_code
  unfold innerTest at c;dsimp only at c;rw [beq_iff_eq] at c
  apply Proofs.sound (p:=p) s (b.shows s g) l g.bits h
  by_contra z;exact nz ((diff _ _ _).mpr ⟨g.head,z⟩) c
end QuiverMutation.Seven.Endgame
