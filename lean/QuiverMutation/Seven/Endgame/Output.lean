import QuiverMutation.Seven.Endgame.Net
namespace QuiverMutation.Seven.Endgame
open Patterns Mask
variable {n m i U : ℕ} {B : Mat n} {N : Query} {v : ℕ → Fin n}

def every (U n : ℕ) (f : ℕ → ℕ) := inter U (List.range n) f
@[simp] lemma over_iff (i U n f) : bit i (every U n f) ↔ bit i U ∧ ∀ x < n, bit i (f x) := by simp [every]

def checkLine (U d : ℕ) (q : ℕ → ℤ → ℕ) (x y : ℤ) :=
  every U d (fun j => q j x ||| q j y) &&& union (List.range d) (fun j => q j x) &&& union (List.range d) (fun j => q j y)
lemma line_iff {d : ℕ} {q : ℕ → ℤ → ℕ} {x y} {F : ℕ → ℤ}
    (u : bit i U) (r : ∀ j < d, ∀ z, bit i (q j z) ↔ F j = z) :
    bit i (checkLine U d q x y) ↔ ∀ z, (∃ j < d, F j = z) ↔ z=x ∨ z=y := by
  simp only [checkLine,land,over_iff,u,lor,union_iff,List.mem_range,true_and]
  constructor
  · rintro ⟨⟨h,j,l,b⟩,k,t,c⟩ z;constructor
    · rintro ⟨p,g,rfl⟩;exact (h p g).imp (r _ g _).mp (r _ g _).mp
    rintro (rfl|rfl)
    · exact ⟨j,l,(r _ l _).mp b⟩
    exact ⟨k,t,(r _ t _).mp c⟩
  intro h
  obtain ⟨j,l,b⟩ := (h x).mpr (.inl rfl)
  obtain ⟨k,t,c⟩ := (h y).mpr (.inr rfl)
  exact ⟨⟨fun p g => ((h _).mp ⟨p,g,rfl⟩).imp (r _ g _).mpr (r _ g _).mpr,
    j,l,(r _ l _).mpr b⟩,k,t,(r _ t _).mpr c⟩

def wires (U : ℕ) (s : Shape) (q : Query) (a : Tag) := inter U [0,1,2] fun r : Fin 3 =>
  if s.kind.enabled r then checkLine U (s.len r) (fun j => q (s.pt r j) (s.pt r (j+1))) (a.first r) (a.last r)
  else U

def basic (U : ℕ) (s : Shape) (q : Query) (a : Tag) :=
  if s.kind=a.kind then every U s.kind.count (fun x => every U s.kind.count (fun y => q x y (a.core x y))) &&& wires U s q a else 0

def holes (U : ℕ) (s : Shape) (q : Query) :=
  every U s.size fun x => if s.kind.count ≤ x then
    let r := s.which x
    let p := s.pos x
    every U s.size fun y => if y=s.pt r (p-1) ∨ y=s.pt r (p+1) then U else q x y 0
  else U

lemma display_iff {s : Shape} {a : Tag} (ok : s.ok) (u : bit i U) (r : Reflects B s.size v N i) :
    bit i (basic U s N a) ∧ bit i (holes U s N) ↔ Display s (pull B v) a := by
  have line (x) (hx : s.kind.enabled x) := line_iff (q := fun j => N (s.pt x j) (s.pt x (j+1)))
    (x:=a.first x) (y:=a.last x) (d:=s.len x) (F:=line s x (pull B v)) u
    (fun _ l => r _ _ (s.pt_lt ok _ hx _ l.le) (s.pt_lt ok _ hx _ l))
  unfold basic holes wires
  constructor
  · rintro ⟨b,c⟩
    split at b
    next eq =>
      obtain ⟨co,g⟩ := (land _ _ _).mp b
      refine ⟨⟨ok,eq,fun x hx => ?_⟩,?_,?_⟩
      · have h := ((inter_iff _ _ _ _).mp g).2 x (by fin_cases x <;> simp)
        rw [if_pos hx] at h;exact (line _ hx).mp h
      · intro x y lx ly
        exact (r _ _ (s.small x lx) (s.small y ly) _).mp
          (((over_iff _ _ _ _).mp (((over_iff _ _ _ _).mp co).2 x lx)).2 y ly)
      intro x b l y t p q
      have h := ((over_iff _ _ _ _).mp c).2 _ l
      rw [if_pos b] at h
      have m := ((over_iff _ _ _ _).mp h).2 y t
      simp only [p,q,false_or,if_false] at m;exact (r _ _ l t _).mp m
    exact (zero _ b).elim
  intro h;rw [if_pos h.tag,land]
  refine ⟨⟨(over_iff _ _ _ _).mpr ⟨u,fun x l => (over_iff _ _ _ _).mpr ⟨u,fun y t =>
    (r _ _ (s.small _ l) (s.small _ t) _).mpr (h.core x y l t)⟩⟩,?_⟩,?_⟩
  · rw [inter_iff];refine ⟨u,fun x _ => ?_⟩;split
    next hx => exact (line _ hx).mpr (h.signs _ hx)
    exact u
  rw [over_iff];refine ⟨u,fun x l => ?_⟩;split
  next b =>
    rw [over_iff];refine ⟨u,fun y t => ?_⟩;split
    · exact u
    next g => push Not at g; exact (r _ _ l t _).mpr (h.spare x b l y t g.1 g.2)
  exact u

structure Copy where
  shape : Shape
  verts : List ℕ
  tags : List Tag

def atN (l : List ℕ) (i : ℕ) := l[i]?.getD 0

def locOK (m d : ℕ) (x : ℕ → ℕ) := (List.range d).all fun j => decide (x j < m) &&
  (List.range j).all fun i => x i != x j
lemma loc_bound {d} {x : ℕ → ℕ} (h : locOK m d x) :
    (∀ i < d, x i < m) ∧ (∀ i j, i < d → j < d → x i=x j → i=j) := by
  simp [locOK] at h
  refine ⟨fun i l => (h i l).1,?_⟩
  intro i j a b e;rcases lt_trichotomy i j with t|t|t
  · exact ((h j b).2 i t e).elim
  · exact t
  exact ((h i a).2 j t e.symm).elim

def Copy.test (U m : ℕ) (N : Query) (c : Copy) : ℕ :=
  let j := atN c.verts
  let q : Query := fun x y => N (j x) (j y)
  if c.shape.ok ∧ locOK m c.shape.size j then
    holes U c.shape q &&& union c.tags (basic U c.shape q) else 0

lemma Copy.sound (u : bit i U) (inj : ∀ x y, x < m → y < m → v x=v y → x=y)
    (r : Reflects B m v N i) {c : Copy} (h : bit i (c.test U m N)) : Forbidden B := by
  unfold test at h;dsimp only at h;split at h
  next g =>
    obtain ⟨e,z⟩ := (land _ _ _).mp h
    obtain ⟨a,_,p⟩ := (union_iff _ _ _).mp z
    obtain ⟨t,j⟩ := loc_bound g.2
    let w := v ∘ atN c.verts
    have l : Reflects B c.shape.size w (fun x y => N (atN c.verts x) (atN c.verts y)) i :=
      fun x y lx ly => r _ _ (t _ lx) (t _ ly)
    exact ((display_iff (a:=a) g.1 u l).mp ⟨p,e⟩).forbidden
      (v:=w) ⟨fun x y lx ly eq => j _ _ lx ly (inj _ _ (t _ lx) (t _ ly) eq),fun _ _ _ _ => rfl⟩
  exact (zero _ h).elim
end QuiverMutation.Seven.Endgame
