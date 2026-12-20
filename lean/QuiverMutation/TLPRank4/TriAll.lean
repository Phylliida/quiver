import QuiverMutation.TLPRank4.Acyc4

/-!
# The triangle property for every triple (TLP3, part of M3)

[P10-PROOF, "Triangle inequalities and extension across one mutation", Lemma: "Within any component
`C_ij ≤ C_ik + C_kj`"]. `tri_all`: for `n ≤ 4`, a mutation-acyclic `B` and a reference `g` of the
totally proper class, every ordered triple of distinct vertices satisfies `Tri`.

Case analysis (`tri6_core`): a triple with a common neighbour inside it (`tri_common`); otherwise some
vertex `z` of the triple has no edge to the other two, and with the fourth vertex `m`: `z` isolated
or `{x, y}` cut off (`tri_cut`); a star centred at `m`, a transitive triangle with a pendant vertex,
or an induced path of length three (acyclic, with an explicit potential: `tri6_of_acyclic`); a
directed triangle with a pendant vertex (`tri_dirtri_leaf`).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

section Assemble

variable {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
  (hg : IsRef B g) (hn : n ≤ 4)
include hB hMA hg hn

lemma tri6_of_cut {S : Fin n → Prop} (hS : IsCut B S) {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hsplit : ¬ (S x ↔ S y) ∨ ¬ (S x ↔ S z)) : Tri6 B g x y z := by
  refine ⟨tri_cut hB hMA hg hn hS hxy hxz hyz ?_, tri_cut hB hMA hg hn hS hxy.symm hyz hxz ?_,
    tri_cut hB hMA hg hn hS hxz hxy hyz.symm ?_, tri_cut hB hMA hg hn hS hxz.symm hyz.symm hxy ?_,
    tri_cut hB hMA hg hn hS hyz hxy.symm hxz.symm ?_,
    tri_cut hB hMA hg hn hS hyz.symm hxz.symm hxy.symm ?_⟩ <;> tauto

lemma tri6_common_z {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : B x z ≠ 0)
    (hy : B y z ≠ 0) : Tri6 B g x y z := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tri_common hB hMA hg hn hxy hxz.symm hyz.symm hx hy
  exact ⟨a1, a4, a6, a5, a3, a2⟩

/-- **Acyclic configurations**: a strict potential and `|δ| ≤ 1` on the three pairs. -/
lemma tri6_of_acyclic {f : Fin n → ℤ} (hf : IsPotential B f) {x y z : Fin n} (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) (bxy : ∀ δ, Allowed B 0 x y δ → -1 ≤ δ ∧ δ ≤ 1)
    (bxz : ∀ δ, Allowed B 0 x z δ → -1 ≤ δ ∧ δ ≤ 1)
    (byz : ∀ δ, Allowed B 0 y z δ → -1 ≤ δ ∧ δ ≤ 1) : Tri6 B g x y z := by
  have h0 := isRef_zero hB hf
  have sym : ∀ {u v : Fin n}, (∀ δ, Allowed B 0 u v δ → -1 ≤ δ ∧ δ ≤ 1) →
      ∀ δ, Allowed B 0 v u δ → -1 ≤ δ ∧ δ ≤ 1 := fun h δ hδ => by
    have := h _ (Allowed_symm.1 hδ); omega
  exact ⟨(tri_acyclic hB hf hn hxy bxy).transfer hB hg h0,
    (tri_acyclic hB hf hn hxy.symm (sym bxy)).transfer hB hg h0,
    (tri_acyclic hB hf hn hxz bxz).transfer hB hg h0,
    (tri_acyclic hB hf hn hxz.symm (sym bxz)).transfer hB hg h0,
    (tri_acyclic hB hf hn hyz byz).transfer hB hg h0,
    (tri_acyclic hB hf hn hyz.symm (sym byz)).transfer hB hg h0⟩

end Assemble

/-! ### Potentials of the acyclic configurations -/

/-- The star centred at `m`. -/
lemma potential_star {B : Mat n} (hB : IsSkew B) {m : Fin n}
    (hleaf : ∀ u v, u ≠ m → v ≠ m → B u v = 0) :
    IsPotential B (fun v => if v = m then 1 else if 0 < B v m then 0 else 2) := by
  intro u v huv
  have s := hB u v
  have hne := ne_of_pos hB huv
  show (if u = m then (1 : ℤ) else if 0 < B u m then 0 else 2) <
    (if v = m then 1 else if 0 < B v m then 0 else 2)
  by_cases hu : u = m
  · have hv : v ≠ m := fun e => hne (hu.trans e.symm)
    rw [if_pos hu, if_neg hv, if_neg (by rw [← hu]; omega)]; norm_num
  · by_cases hv : v = m
    · rw [if_neg hu, if_pos hv, if_pos (by rw [← hv]; exact huv)]; norm_num
    · exact absurd (hleaf u v hu hv) huv.ne'

/-- The signed distance along a path `z - m - x - y`. -/
lemma potential_p4 {B : Mat n} (hB : IsSkew B) {z m x y : Fin n} (hzm : z ≠ m) (hzx : z ≠ x)
    (hzy : z ≠ y) (hmx : m ≠ x) (hmy : m ≠ y) (hxy : x ≠ y)
    (hall : ∀ v, v = z ∨ v = m ∨ v = x ∨ v = y) (z1 : B z x = 0) (z2 : B z y = 0)
    (z3 : B m y = 0) : ∃ f, IsPotential B f := by
  classical
  have dg : ∀ w, B w w = 0 := fun w => by have := hB w w; omega
  set sz : ℤ := if 0 < B z m then 1 else -1 with hsz
  set sm : ℤ := if 0 < B m x then 1 else -1 with hsm
  set sx : ℤ := if 0 < B x y then 1 else -1 with hsx
  obtain ⟨f, fz, fm, fx, fy⟩ : ∃ f : Fin n → ℤ, f z = 0 ∧ f m = sz ∧ f x = sz + sm ∧
      f y = sz + sm + sx :=
    ⟨fun v => if v = z then 0 else if v = m then sz else if v = x then sz + sm else sz + sm + sx,
      by simp, by simp [hzm.symm], by simp [hzx.symm, hmx.symm], by simp [hzy.symm, hmy.symm, hxy.symm]⟩
  refine ⟨f, fun u v huv => ?_⟩
  have s := hB u v
  rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
    simp only [fz, fm, fx, fy] <;> (try omega)
  all_goals first
    | (have : sz = 1 := if_pos huv; omega)
    | (have : sz = -1 := if_neg (by omega); omega)
    | (have : sm = 1 := if_pos huv; omega)
    | (have : sm = -1 := if_neg (by omega); omega)
    | (have : sx = 1 := if_pos huv; omega)
    | (have : sx = -1 := if_neg (by omega); omega)

/-- A transitive triangle `{x, y, m}` with a pendant vertex `z` at `m`. -/
lemma potential_tt {B : Mat n} (hB : IsSkew B) {z m x y : Fin n} (hzm : z ≠ m) (hzx : z ≠ x)
    (hzy : z ≠ y) (hmx : m ≠ x) (hmy : m ≠ y) (hxy : x ≠ y)
    (hall : ∀ v, v = z ∨ v = m ∨ v = x ∨ v = y) (z1 : B z x = 0) (z2 : B z y = 0)
    (exy : B x y ≠ 0) (exm : B x m ≠ 0) (eym : B y m ≠ 0)
    (nd1 : ¬ (0 < B x y ∧ 0 < B y m ∧ 0 < B m x)) (nd2 : ¬ (0 < B y x ∧ 0 < B x m ∧ 0 < B m y)) :
    ∃ f, IsPotential B f := by
  classical
  set ix : ℤ := (if 0 < B y x then 2 else 0) + (if 0 < B m x then 2 else 0) with hix
  set iy : ℤ := (if 0 < B x y then 2 else 0) + (if 0 < B m y then 2 else 0) with hiy
  set im : ℤ := (if 0 < B x m then 2 else 0) + (if 0 < B y m then 2 else 0) with him
  set iz : ℤ := if 0 < B z m then im - 1 else im + 1 with hiz
  obtain ⟨f, fz, fm, fx, fy⟩ : ∃ f : Fin n → ℤ, f z = iz ∧ f m = im ∧ f x = ix ∧ f y = iy :=
    ⟨fun v => if v = z then iz else if v = m then im else if v = x then ix else iy,
      by simp, by simp [hzm.symm], by simp [hzx.symm, hmx.symm], by simp [hzy.symm, hmy.symm, hxy.symm]⟩
  refine ⟨f, fun u v huv => ?_⟩
  have s := hB u v
  have sxy := hB x y; have sxm := hB x m; have sym := hB y m
  have zx' : B x z = 0 := by rw [hB z x, z1, neg_zero]
  have zy' : B y z = 0 := by rw [hB z y, z2, neg_zero]
  have dg : ∀ w, B w w = 0 := fun w => by have := hB w w; omega
  rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
    simp only [fz, fm, fx, fy] <;> (try omega)
  all_goals (simp only [hix, hiy, him, hiz]; split_ifs <;> omega)

section Core

variable {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
  (hg : IsRef B g) (hn : n ≤ 4)
include hB hMA hg hn

/-- **The core case**: `z` has no edge to `x, y`; `m` is the remaining vertex. -/
lemma tri6_core {x y z m : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hall : ∀ v, v = x ∨ v = y ∨ v = z ∨ v = m) (zx : B z x = 0) (zy : B z y = 0) :
    Tri6 B g x y z := by
  have xz : B x z = 0 := by rw [hB z x, zx, neg_zero]
  have yz : B y z = 0 := by rw [hB z y, zy, neg_zero]
  have hzz : B z z = 0 := by have := hB z z; omega
  -- `z` isolated
  by_cases hiso : m = x ∨ m = y ∨ m = z ∨ B z m = 0
  · refine tri6_of_cut hB hMA hg hn (S := (· = z)) (fun a b ha hb => ?_) hxy hxz hyz
      (Or.inr (by simp [hxz, hxz.symm]))
    simp only at ha hb
    subst ha
    rcases hall b with rfl | rfl | rfl | rfl
    · exact zx
    · exact zy
    · exact absurd rfl hb
    · rcases hiso with rfl | rfl | rfl | h
      · exact zx
      · exact zy
      · exact absurd rfl hb
      · exact h
  push Not at hiso
  obtain ⟨hmx, hmy, hmz, hzm⟩ := hiso
  have mz : B m z ≠ 0 := by rw [hB z m]; exact neg_ne_zero.2 hzm
  by_cases hxyE : B x y = 0
  · -- no internal edge: `x` or `y` isolated, or a star
    have yx : B y x = 0 := by rw [hB x y, hxyE, neg_zero]
    by_cases hxm : B x m = 0
    · refine tri6_of_cut hB hMA hg hn (S := (· = x)) (fun a b ha hb => ?_) hxy hxz hyz
        (Or.inl (by simp [hxy, hxy.symm]))
      simp only at ha hb
      subst ha
      rcases hall b with rfl | rfl | rfl | rfl
      · exact absurd rfl hb
      · exact hxyE
      · exact xz
      · exact hxm
    by_cases hym : B y m = 0
    · refine tri6_of_cut hB hMA hg hn (S := (· = y)) (fun a b ha hb => ?_) hxy hxz hyz
        (Or.inl (by simp [hxy, hxy.symm]))
      simp only at ha hb
      subst ha
      rcases hall b with rfl | rfl | rfl | rfl
      · exact yx
      · exact absurd rfl hb
      · exact yz
      · exact hym
    have hleaf : ∀ u v, u ≠ m → v ≠ m → B u v = 0 := by
      intro u v hu hv
      have dg : ∀ w, B w w = 0 := fun w => by have := hB w w; omega
      rcases hall u with rfl | rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hu | exact absurd rfl hv | assumption | exact dg _
    have hf := potential_star hB hleaf
    exact tri6_of_acyclic hB hMA hg hn hf hxy hxz hyz
      (fun δ h => bound_common hB hmx hmy hxm hym h)
      (fun δ h => bound_common hB hmx hmz hxm hzm h)
      (fun δ h => bound_common hB hmy hmz hym hzm h)
  · -- an internal edge `x - y`
    have yx : B y x ≠ 0 := by rw [hB x y]; exact neg_ne_zero.2 hxyE
    by_cases hxm : B x m = 0
    · by_cases hym : B y m = 0
      · -- `{x, y}` cut off
        refine tri6_of_cut hB hMA hg hn (S := fun v => v = x ∨ v = y) (fun a b ha hb => ?_)
          hxy hxz hyz (Or.inr (by simp [hxz, hyz, hxz.symm, hyz.symm]))
        simp only at ha hb
        push Not at hb
        rcases ha with rfl | rfl <;> rcases hall b with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hb.1 | exact absurd rfl hb.2 | assumption
      · -- path `z - m - y - x`
        obtain ⟨f, hf⟩ := potential_p4 hB (z := z) (m := m) (x := y) (y := x) hmz.symm hyz.symm
          hxz.symm hmy hmx hxy.symm (fun v => by rcases hall v with h | h | h | h <;> tauto)
          zy zx (by rw [hB x m, hxm, neg_zero])
        exact tri6_of_acyclic hB hMA hg hn hf hxy hxz hyz
          (fun δ h => bound_adj hB hxyE h)
          (fun δ h => by
            have := bound_p4 hB (w := z) (a := m) (b := y) (v := x) hmz.symm hyz.symm hxz.symm
              hmy hmx hxy.symm hzm (by have := hB y m; omega) yx zy
              (by rw [hB x m, hxm, neg_zero]) zx (Allowed_symm.1 h)
            omega)
          (fun δ h => bound_common hB hmy hmz hym hzm h)
    · by_cases hym : B y m = 0
      · -- path `z - m - x - y`
        obtain ⟨f, hf⟩ := potential_p4 hB (z := z) (m := m) (x := x) (y := y) hmz.symm hxz.symm
          hyz.symm hmx hmy hxy (fun v => by rcases hall v with h | h | h | h <;> tauto) zx zy
          (by rw [hB y m, hym, neg_zero])
        exact tri6_of_acyclic hB hMA hg hn hf hxy hxz hyz
          (fun δ h => bound_adj hB hxyE h)
          (fun δ h => bound_common hB hmx hmz hxm hzm h)
          (fun δ h => by
            have := bound_p4 hB (w := z) (a := m) (b := x) (v := y) hmz.symm hxz.symm hyz.symm
              hmx hmy hxy hzm (by have := hB x m; omega) hxyE zx
              (by rw [hB y m, hym, neg_zero]) zy (Allowed_symm.1 h)
            omega)
      · -- a triangle `{x, y, m}` with the pendant vertex `z`
        by_cases hd1 : 0 < B x y ∧ 0 < B y m ∧ 0 < B m x
        · have t := tri_dirtri_leaf hB hMA hg hn (h := m) (i := x) (j := y) (l := z) hd1.2.2 hd1.1
            hd1.2.1 hzm zx zy hmz.symm hxz.symm hyz.symm
          exact t
        by_cases hd2 : 0 < B y x ∧ 0 < B x m ∧ 0 < B m y
        · have t := tri_dirtri_leaf hB hMA hg hn (h := m) (i := y) (j := x) (l := z) hd2.2.2 hd2.1
            hd2.2.1 hzm zy zx hmz.symm hyz.symm hxz.symm
          exact (Tri6.perm t).1
        obtain ⟨f, hf⟩ := potential_tt hB (z := z) (m := m) (x := x) (y := y) hmz.symm hxz.symm
          hyz.symm hmx hmy hxy (fun v => by rcases hall v with h | h | h | h <;> tauto) zx zy
          hxyE hxm hym hd1 hd2
        exact tri6_of_acyclic hB hMA hg hn hf hxy hxz hyz
          (fun δ h => bound_adj hB hxyE h)
          (fun δ h => bound_common hB hmx hmz hxm hzm h)
          (fun δ h => bound_common hB hmy hmz hym hzm h)

/-- **All six triangle instances on any triple of distinct vertices.** -/
theorem tri6_all {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Tri6 B g x y z := by
  -- the fourth vertex
  obtain ⟨f, s, hfs⟩ := exists_cover hn hxy
  have hzc := hfs z hxz.symm hyz.symm
  obtain ⟨m, hall⟩ : ∃ m, ∀ v, v = x ∨ v = y ∨ v = z ∨ v = m := by
    refine ⟨if z = f then s else f, fun v => ?_⟩
    by_cases h1 : v = x; · tauto
    by_cases h2 : v = y; · tauto
    rcases hfs v h1 h2 with e | e <;> split_ifs with hz <;> subst e <;> tauto
  have p1 : ∀ {a b c : Fin n}, Tri6 B g b c a → Tri6 B g a b c := fun h =>
    (Tri6.perm (Tri6.perm h).2).1
  have p2 : ∀ {a b c : Fin n}, Tri6 B g a c b → Tri6 B g a b c := fun h => (Tri6.perm h).2
  by_cases cz : B x z ≠ 0 ∧ B y z ≠ 0
  · exact tri6_common_z hB hMA hg hn hxy hxz hyz cz.1 cz.2
  by_cases cx : B y x ≠ 0 ∧ B z x ≠ 0
  · exact p1 (tri6_common_z hB hMA hg hn hyz hxy.symm hxz.symm cx.1 cx.2)
  by_cases cy : B x y ≠ 0 ∧ B z y ≠ 0
  · exact p2 (tri6_common_z hB hMA hg hn hxz hxy hyz.symm cy.1 cy.2)
  have skew0 : ∀ a b : Fin n, B a b = 0 ↔ B b a = 0 := fun a b => by
    constructor <;> intro h
    · rw [hB a b, h, neg_zero]
    · rw [hB b a, h, neg_zero]
  push Not at cz cx cy
  by_cases ez : B z x = 0 ∧ B z y = 0
  · exact tri6_core hB hMA hg hn hxy hxz hyz hall ez.1 ez.2
  by_cases ex : B x y = 0 ∧ B x z = 0
  · exact p1 (tri6_core hB hMA hg hn hyz hxy.symm hxz.symm (fun v => by
      rcases hall v with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))) ex.1 ex.2)
  by_cases ey : B y x = 0 ∧ B y z = 0
  · exact p2 (tri6_core hB hMA hg hn hxz hxy hyz.symm (fun v => by
      rcases hall v with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))) ey.1 ey.2)
  exfalso
  by_cases b : B x z = 0
  · have b' : B z x = 0 := (skew0 x z).1 b
    have c' : B z y ≠ 0 := fun h => ez ⟨b', h⟩
    have a : B x y ≠ 0 := fun h => ex ⟨h, b⟩
    exact c' (cy a)
  · have c := cz b
    have a : B y x ≠ 0 := fun h => ey ⟨h, c⟩
    exact b ((skew0 x z).2 (cx a))

/-- **Triangle inequalities for the frozen-pair table** [P10-PROOF, Lemma "Within any component
`C_ij ≤ C_ik + C_kj`"], for `n ≤ 4`. -/
theorem tri_all {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Tri B g i j k :=
  (tri6_all hB hMA hg hn hij hik hjk).1

end Core

end QuiverMutation.TLP
