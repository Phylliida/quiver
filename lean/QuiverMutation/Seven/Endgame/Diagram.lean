import QuiverMutation.Seven.Endgame.Indices
namespace QuiverMutation.Seven.Endgame
open Patterns Subdivision
variable {n : ℕ} {B : Mat n} {a : Tag} {U : Set (Fin n)} {u : Shape}

abbrev Table := ℕ → ℕ → ℤ

def rows (u : Shape) (C : Table) (P : Fin 3 → ℕ → ℤ) (i j : ℕ) : ℤ :=
  let mid (x y : ℕ) :=
    let r := u.which x
    let p := u.pos x
    if y = u.pt r (p-1) then -P r (p-1) else if y = u.pt r (p+1) then P r p else 0
  if u.kind.count ≤ i then mid i j else if u.kind.count ≤ j then -mid j i else C i j

def line (u : Shape) (r : Fin 3) (M : Table) (i : ℕ) := M (u.pt r i) (u.pt r (i+1))
def pull (B : Mat n) (v : ℕ → Fin n) : Table := fun i j => B (v i) (v j)

namespace Pose
variable (b : Pose B a U) (hk : u.kind = a.kind) (ok : u.ok)
  (hl : ∀ j, a.kind.enabled j → u.len j = b.len j)
include hk ok hl
lemma row (sk : IsSkew B) (i j) (l : u.kind.count ≤ i) (hi : i < u.size) (hj : j < u.size) :
    let r := u.which i
    let p := u.pos i
    let M := pull B (label u b.v b.p)
    M i j = if j = u.pt r (p-1) then -line u r M (p-1) else
      if j = u.pt r (p+1) then line u r M p else 0 := by
  let M := pull B (label u b.v b.p)
  let r := u.which i;let v := u.pos i
  obtain ⟨pos,lt,e⟩ := u.rest i l hi
  have z : u.kind.enabled r := u.active ok _ l hi
  have w : a.kind.enabled r := hk ▸ z
  dsimp only
  split
  next b =>
    unfold line;rw [Nat.sub_add_cancel (by omega : 1 ≤ u.pos i),e,b];exact sk _ _
  next diff =>
    split
    next a => unfold line;rw [e,a]
    next ne =>
      have v1 := u.pt_lt ok r z (v-1) (by unfold v r;omega)
      have v2 := u.pt_lt ok r z (v+1) lt
      unfold pull;rw [label,if_neg (not_lt.mpr l)]
      change B (b.p r v) (label u b.v b.p j) = 0
      apply (b.wire r w).only v pos (by rw [←hl _ w];exact lt) _ (b.mem hk ok hl j hj)
      · rw [←b.path hk ok hl r w _ (show v-1 ≤ u.len r from by unfold v r;omega)]
        exact fun q => diff (b.distinct hk ok hl _ _ hj v1 q)
      · rw [←b.path hk ok hl r w _ lt]
        exact fun q => ne (b.distinct hk ok hl _ _ hj v2 q)

lemma entry (sk : IsSkew B) (i j) (hi : i < u.size) (hj : j < u.size) :
    let M := pull B (label u b.v b.p)
    M i j = rows u a.core (fun r => line u r M) i j := by
  unfold rows;dsimp only
  by_cases x : u.kind.count ≤ i
  · rw [if_pos x];exact b.row hk ok hl sk _ _ x hi hj
  rw [if_neg x];split
  next y => rw [show pull B (label u b.v b.p) i j = -pull B (label u b.v b.p) j i from sk _ _,b.row hk ok hl sk j i y hj hi]
  next y =>
    unfold pull;rw [label,if_pos (by omega),label,if_pos (by omega)]
    exact b.core _ _ (by rw [←hk];omega) (by rw [←hk];omega)
end Pose

/-- A concrete assignment to the sign variables on the three paths. -/
structure Data (u : Shape) (a : Tag) (P : Fin 3 → ℕ → ℤ) : Prop where
  ok : u.ok
  tag : u.kind = a.kind
  signs : ∀ r, u.kind.enabled r → ∀ x, (∃ i < u.len r, P r i = x) ↔ x=a.first r ∨ x=a.last r

variable {b : Pose B a U}
lemma Pose.data (b : Pose B a U) : Data b.shape a
    (fun r => line b.shape r (pull B (label b.shape b.v b.p))) := by
  refine ⟨b.good,b.hk,?_⟩
  intro r h x
  have w : a.kind.enabled r := b.hk ▸ h
  refine Iff.trans ?_ ((b.ends r w).2.2 x)
  unfold Seen;refine exists_congr fun i => ?_
  simp only [←b.length r w]
  apply and_congr_right;intro l;unfold line pull
  rw [b.path b.hk b.good b.length r w _ l.le,b.path b.hk b.good b.length r w _ l]

lemma Data.abs {P} (d : Data u a P) {r i} (w : u.kind.enabled r) (l : i < u.len r) : |P r i|=1 := by
  have v := a.spec.2.2.2.2.2.2.2.2.2.2 r
  rcases (d.signs r w (P r i)).mp ⟨_,l,rfl⟩ with e|e
  · rw [e];exact v.1
  rw [e];exact v.2
end QuiverMutation.Seven.Endgame
