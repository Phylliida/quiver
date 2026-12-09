import QuiverMutation.FeST.Enum.Quad

/-!
# The search with the 4-vertex test (SURF4)

`okNew4` = 3-vertex test + 4-vertex test on `(a, b, c, last)` whenever the new vertex is adjacent to `a`, `b`
and `c`.  `ext4_of_chunks`: certified extensions for this search, given that every connected mutation-finite
quiver on 4 vertices is marked (`bit_of_classified`).
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-- The 4-vertex test for a new entry `x` at position `pre.length`. -/
def quadNew (m cR : ℕ) (pre : List ℤ) (x : ℤ) : Bool :=
  x == 0 || allBelow pre.length (fun b => allBelow b (fun a =>
    pre.getD a 0 == 0 || pre.getD b 0 == 0 ||
    qBit (qIdx (ent m cR a b) (ent m cR a pre.length) (ent m cR b pre.length) (-(pre.getD a 0))
      (-(pre.getD b 0)) (-x))))

/-- The combined test. -/
def okNew4 (m cR : ℕ) (pre : List ℤ) (x : ℤ) : Bool := okNew m cR pre x && quadNew m cR pre x

lemma qconn_star {Q : Mat 4} (hQ : IsSkew Q) (h0 : Q 0 3 ≠ 0) (h1 : Q 1 3 ≠ 0) (h2 : Q 2 3 ≠ 0) :
    QConn Q := by
  have to3 : ∀ v : Fin 4, Relation.ReflTransGen (fun a b => Q a b ≠ 0) v 3 := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.single h0
    · exact Relation.ReflTransGen.single h1
    · exact Relation.ReflTransGen.single h2
    · exact Relation.ReflTransGen.refl
  have from3 : ∀ v : Fin 4, Relation.ReflTransGen (fun a b => Q a b ≠ 0) 3 v := by
    intro v
    fin_cases v
    · exact Relation.ReflTransGen.single (by rw [hQ]; exact neg_ne_zero.2 h0)
    · exact Relation.ReflTransGen.single (by rw [hQ]; exact neg_ne_zero.2 h1)
    · exact Relation.ReflTransGen.single (by rw [hQ]; exact neg_ne_zero.2 h2)
    · exact Relation.ReflTransGen.refl
  intro v w
  exact (to3 v).trans (from3 w)

/-- The row of a connected mutation-finite extension passes the combined test. -/
lemma okNew4_sound {m cR : ℕ} (hm : 2 ≤ m)
    (hbit : ∀ Q : Mat 4, IsSkew Q → QConn Q → inRange4 Q → MutFinite Q → qBit (matIdx Q) = true)
    {B : Mat (m + 1)} (hB : IsSkew B) (hc : QConn B)
    (hR : ∀ i j : Fin m, B i.castSucc j.castSucc = dec m cR i j) (hf : MutFinite B) :
    ∀ b < m, okNew4 m cR ((rowOf B).take b) ((rowOf B).getD b 0) = true := by
  have h2 := abs_le_two_of_mutFinite hB hc (by omega) hf
  intro c hcm
  simp only [okNew4, Bool.and_eq_true]
  refine ⟨okNew_sound hm hB hc hR hf c hcm, ?_⟩
  simp only [quadNew, List.length_take, rowOf_length, Nat.min_eq_left hcm.le, Bool.or_eq_true, beq_iff_eq]
  by_cases hx : (rowOf B).getD c 0 = 0
  · exact Or.inl hx
  refine Or.inr ((allBelow_iff _ _).2 (fun b hb => (allBelow_iff _ _).2 (fun a ha => ?_)))
  rw [getD_eq (l := (rowOf B).take c) (i := a) (by simp [rowOf_length]; omega),
    getD_eq (l := (rowOf B).take c) (i := b) (by simp [rowOf_length]; omega), List.getElem_take,
    List.getElem_take, ← getD_eq (d := 0) (by rw [rowOf_length]; omega),
    ← getD_eq (l := rowOf B) (i := b) (d := 0) (by rw [rowOf_length]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  by_cases hxa : (rowOf B).getD a 0 = 0
  · exact Or.inl (Or.inl hxa)
  by_cases hxb : (rowOf B).getD b 0 = 0
  · exact Or.inl (Or.inr hxb)
  refine Or.inr ?_
  rw [rowOf_getD B a (by omega)] at hxa ⊢
  rw [rowOf_getD B b (by omega)] at hxb ⊢
  rw [rowOf_getD B c hcm] at hx ⊢
  let g : Fin 4 ↪ Fin (m + 1) := ⟨![⟨a, by omega⟩, ⟨b, by omega⟩, ⟨c, by omega⟩, Fin.last m], by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [Fin.ext_iff] <;> omega⟩
  set Q : Mat 4 := B.submatrix g g with hQdef
  have hQs : IsSkew Q := fun i j => hB _ _
  have hQr : inRange4 Q := fun i j => h2 _ _
  have hQf : MutFinite Q := hf.submatrix g
  have e03 : Q 0 3 = -B (Fin.last m) ⟨a, by omega⟩ := hB _ _
  have e13 : Q 1 3 = -B (Fin.last m) ⟨b, by omega⟩ := hB _ _
  have e23 : Q 2 3 = -B (Fin.last m) ⟨c, by omega⟩ := hB _ _
  have hQc : QConn Q := qconn_star hQs (by rw [e03]; exact neg_ne_zero.2 hxa)
    (by rw [e13]; exact neg_ne_zero.2 hxb) (by rw [e23]; exact neg_ne_zero.2 hx)
  have key := hbit Q hQs hQc hQr hQf
  have e01 : Q 0 1 = ent m cR a b := hR ⟨a, by omega⟩ ⟨b, by omega⟩
  have e02 : Q 0 2 = ent m cR a c := hR ⟨a, by omega⟩ ⟨c, hcm⟩
  have e12 : Q 1 2 = ent m cR b c := hR ⟨b, by omega⟩ ⟨c, hcm⟩
  simp only [matIdx, e01, e02, e12, e03, e13, e23] at key
  exact key

/-- `ext_of_chunks` for the combined test. -/
theorem ext4_of_chunks {m cR d : ℕ} {targets : List ℕ} (hm : 2 ≤ m) (hd : d ≤ m)
    (hbit : ∀ Q : Mat 4, IsSkew Q → QConn Q → inRange4 Q → MutFinite Q → qBit (matIdx Q) = true)
    (hch : ∀ pre ∈ iter (okNew4 m cR) d [[]], ChunkGood (okNew4 m cR) m cR targets (m - d) pre)
    (B : Mat (m + 1)) (hB : IsSkew B) (hc : QConn B)
    (hR : ∀ i j : Fin m, B i.castSucc j.castSucc = dec m cR i j) (hf : MutFinite B) :
    ∃ cT ∈ targets, MutEquiv B (dec (m + 1) cT) :=
  ext_of_chunks hm hd hch B hB hc hR hf (okNew4_sound hm hbit hB hc hR hf)

end QuiverMutation.FeST.Enum
