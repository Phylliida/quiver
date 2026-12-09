import QuiverMutation.FeST.Piece
import QuiverMutation.FeST.SurfDecomp
import QuiverMutation.Surfaces.SurfaceType

/-!
# Block-decomposable quivers are signed adjacency matrices of triangulations (SURF3, FeST part (1b))

[FST, Thm 13.3, "if" direction; proof]: "each block corresponds to (a piece of) a triangulated bordered surface in
which the signed adjacencies are described by the arrows in the block, and whose exposed sides are precisely the
outlets.  Glue the pieces of the triangulated surface according to the matching of the outlets.  Glue an
additional triangle to the side corresponding to any unmatched outlet, leaving the other two sides of this new
triangle exposed."

Given a partial decomposition `P` we build the gluing `Build.G P` on the darts
`(Σ k, darts of the piece of block k) ⊕ (unmatched outlets × Fin 3)` and prove `B(G) = P.mat` up to the bijection
`Build.e P : V ≃ Arc G.α` (when `P` covers `V`).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation.Surfaces BType

variable {V : Type} [DecidableEq V] (P : PDecomp V)

/-- The algebra of one piece: the dart sum of the piece equals the pushed-forward block matrix. -/
lemma piece_sum {V : Type} [DecidableEq V] (t : BType) (f : Fin t.size → V) (v w : V) :
    (∑ n : t.PD, if t.pSF n then 0 else
      ((∑ i, (if f i = v then 1 else 0) * (if t.vloc n = some (t.loopOf i) then 1 else 0)) *
        (∑ j, (if f j = w then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf j) then 1 else 0)) -
       (∑ j, (if f j = w then 1 else 0) * (if t.vloc n = some (t.loopOf j) then 1 else 0)) *
        (∑ i, (if f i = v then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf i) then 1 else 0)) : ℤ)) =
      push f t.mat v w := by
  unfold push
  have hR : ∀ i j, (if f i = v ∧ f j = w then t.mat i j else 0) = ∑ n : t.PD,
      (if f i = v then 1 else 0) * (if f j = w then 1 else 0) * (if t.pSF n then 0 else
      ((if t.vloc n = some (t.loopOf i) then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf j) then 1 else 0) -
       (if t.vloc n = some (t.loopOf j) then 1 else 0) * (if t.vloc (t.pσ n) = some (t.loopOf i) then 1 else 0)
        : ℤ)) := by
    intro i j
    rw [← piece_mat, ← Finset.mul_sum]
    by_cases h1 : f i = v <;> by_cases h2 : f j = w <;> simp [h1, h2]
  simp only [hR]
  rw [show (∑ i, ∑ j, ∑ n : t.PD, _) = _ from (Finset.sum_congr rfl fun i _ => Finset.sum_comm)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : t.pSF n
  · simp [hn]
  · simp only [hn, if_false, mul_sub]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i => ((if f j = w then 1 else 0) * if t.vloc n = some (t.loopOf j) then 1 else 0) *
        ((if f i = v then 1 else 0) * if t.vloc (t.pσ n) = some (t.loopOf i) then 1 else 0)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

namespace Build

/-- Unmatched outlets. -/
def Cap := {x : P.Occ // P.out x = true ∧ ∀ y, P.pos y = P.pos x → y = x}

/-- Darts of the glued surface. -/
abbrev Dart := (Σ k : P.K, (P.b k).t.PD) ⊕ (Cap P × Fin 3)

noncomputable instance : Fintype (Cap P) := by classical exact Subtype.fintype _
noncomputable instance : DecidableEq (Dart P) := Classical.decEq _

/-- The dart carrying an occurrence. -/
def homeD (x : P.Occ) : Dart P := .inl ⟨x.1, (P.b x.1).t.home x.2⟩

open Classical in
/-- Gluing of an exposed side (outlet `x`): to the partner outlet, or to a new cap triangle. -/
noncomputable def αOut (x : P.Occ) (hx : P.out x = true) : Dart P :=
  if h : ∃ y, y ≠ x ∧ P.pos y = P.pos x then homeD P h.choose
  else .inr (⟨x, hx, fun y hy => by by_contra hne; exact h ⟨y, hne, hy⟩⟩, 0)

/-- Clockwise successor. -/
def σD : Dart P → Dart P
  | .inl ⟨k, n⟩ => .inl ⟨k, (P.b k).t.pσ n⟩
  | .inr (c, r) => .inr (c, r + 1)

/-- The gluing map. -/
noncomputable def αD : Dart P → Dart P
  | .inl ⟨k, n⟩ => match (P.b k).t.vloc n with
    | some i => if h : (P.b k).t.outlet i = true then αOut P ⟨k, i⟩ h else .inl ⟨k, (P.b k).t.pα n⟩
    | none => .inl ⟨k, (P.b k).t.pα n⟩
  | .inr (c, r) => if r = 0 then homeD P c.1 else .inr (c, r)

lemma vloc_home (t : BType) (i : Fin t.size) : t.vloc (t.home i) = some i :=
  (vloc_iff t _ i).2 (Or.inl rfl)

lemma αD_homeD_out (x : P.Occ) (hx : P.out x = true) : αD P (homeD P x) = αOut P x hx := by
  obtain ⟨k, i⟩ := x
  simp only [homeD, αD, vloc_home]
  rw [dif_pos (show (P.b k).t.outlet i = true from hx)]

lemma αD_inl_dead {k : P.K} {n : (P.b k).t.PD} (h : ∀ i, (P.b k).t.vloc n = some i → (P.b k).t.outlet i = false) :
    αD P (.inl ⟨k, n⟩) = .inl ⟨k, (P.b k).t.pα n⟩ := by
  simp only [αD]
  cases hv : (P.b k).t.vloc n with
  | none => rfl
  | some i =>
    simp only
    rw [dif_neg (by rw [h i hv]; simp)]

/-- The partner of a matched outlet is chosen correctly. -/
lemma choose_partner {x y : P.Occ} (hxy : y ≠ x) (hp : P.pos y = P.pos x)
    (h : ∃ z, z ≠ x ∧ P.pos z = P.pos x) : h.choose = y := by
  obtain ⟨h1, h2⟩ := h.choose_spec
  rcases P.three x y h.choose hp.symm h2.symm with e | e | e
  · exact absurd e.symm hxy
  · exact absurd e.symm h1
  · exact e.symm

lemma partner_ne_block {x y : P.Occ} (hxy : y ≠ x) (hp : P.pos y = P.pos x) : y.1 ≠ x.1 := by
  intro h
  obtain ⟨k, i⟩ := x; obtain ⟨k', i'⟩ := y
  simp only at h; subst h
  have : i' = i := (P.b k').inj hp
  subst this; exact hxy rfl

lemma out_of_partner {x y : P.Occ} (hxy : y ≠ x) (hp : P.pos y = P.pos x) : P.out y = true :=
  (P.outl y x hp hxy).1

lemma αD_αD (d : Dart P) : αD P (αD P d) = d := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · by_cases hout : ∃ i, (P.b k).t.vloc n = some i ∧ (P.b k).t.outlet i = true
    · obtain ⟨i, hi, ho⟩ := hout
      have hn : n = (P.b k).t.home i := by
        rcases (vloc_iff _ n i).1 hi with h | ⟨h, -⟩
        · exact h
        · rw [h] at ho; exact absurd ho (by simp)
      subst hn
      change αD P (αD P (homeD P ⟨k, i⟩)) = homeD P ⟨k, i⟩
      rw [αD_homeD_out P ⟨k, i⟩ ho]
      unfold αOut
      split_ifs with h
      · have hy := h.choose_spec
        rw [αD_homeD_out P _ (out_of_partner P hy.1 hy.2)]
        unfold αOut
        rw [dif_pos ⟨⟨k, i⟩, Ne.symm hy.1, hy.2.symm⟩]
        rw [choose_partner P (Ne.symm hy.1) hy.2.symm]
      · rfl
    · push_neg at hout
      have h1 : ∀ i, (P.b k).t.vloc n = some i → (P.b k).t.outlet i = false := by
        intro i hi; simpa using hout i hi
      rw [αD_inl_dead P h1, αD_inl_dead P, pα2]
      intro i hi
      rw [vloc_pα _ _ h1] at hi
      exact h1 i hi
  · by_cases hr : r = 0
    · subst hr
      have e1 : αD P (.inr (c, 0)) = homeD P c.1 := by simp [αD]
      rw [e1, αD_homeD_out P c.1 c.2.1]
      unfold αOut
      rw [dif_neg]
      · rfl
      · rintro ⟨y, hy, hp⟩; exact hy (c.2.2 y hp)
    · have e1 : αD P (.inr (c, r)) = .inr (c, r) := by simp [αD, hr]
      rw [e1, e1]

lemma σD3 (d : Dart P) : σD P (σD P (σD P d)) = d := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · simp only [σD, pσ3]
  · simp only [σD]; congr 2; omega

lemma σDne (d : Dart P) : σD P d ≠ d := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · simp only [σD, ne_eq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    exact pσne _ n
  · simp only [σD, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]; omega

/-- **The glued triangulated surface.** -/
noncomputable def G : Gluing (Dart P) := ⟨σD P, αD P, σD3 P, σDne P, αD_αD P⟩

lemma G_σ : (G P).σ = σD P := rfl
lemma G_α : (G P).α = αD P := rfl

/-! ### Vertices carried by darts -/

/-- The vertex of `V` carried by a dart (`none` for boundary segments). -/
def vtx : Dart P → Option V
  | .inl ⟨k, n⟩ => ((P.b k).t.vloc n).map (P.b k).f
  | .inr (c, r) => if r = 0 then some (P.pos c.1) else none

lemma vtx_homeD (x : P.Occ) : vtx P (homeD P x) = some (P.pos x) := by
  obtain ⟨k, i⟩ := x
  simp [vtx, homeD, vloc_home, PDecomp.pos]

lemma αOut_cases (x : P.Occ) (hx : P.out x = true) :
    (∃ y, y ≠ x ∧ P.pos y = P.pos x ∧ αOut P x hx = homeD P y) ∨ (∃ c : Cap P, c.1 = x ∧ αOut P x hx = .inr (c, 0)) := by
  unfold αOut
  split_ifs with h
  · exact Or.inl ⟨h.choose, h.choose_spec.1, h.choose_spec.2, rfl⟩
  · exact Or.inr ⟨_, rfl, rfl⟩

lemma vtx_αD (d : Dart P) : vtx P (αD P d) = vtx P d := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · by_cases hout : ∃ i, (P.b k).t.vloc n = some i ∧ (P.b k).t.outlet i = true
    · obtain ⟨i, hi, ho⟩ := hout
      have hn : n = (P.b k).t.home i := by
        rcases (vloc_iff _ n i).1 hi with h | ⟨h, -⟩
        · exact h
        · rw [h] at ho; exact absurd ho (by simp)
      subst hn
      change vtx P (αD P (homeD P ⟨k, i⟩)) = vtx P (homeD P ⟨k, i⟩)
      rw [αD_homeD_out P ⟨k, i⟩ ho, vtx_homeD]
      rcases αOut_cases P ⟨k, i⟩ ho with ⟨y, -, hp, he⟩ | ⟨c, hc, he⟩
      · rw [he, vtx_homeD, hp]
      · rw [he]; simp [vtx, hc]
    · push_neg at hout
      have h1 : ∀ i, (P.b k).t.vloc n = some i → (P.b k).t.outlet i = false := by
        intro i hi; simpa using hout i hi
      rw [αD_inl_dead P h1]
      simp only [vtx, vloc_pα _ _ h1]
  · by_cases hr : r = 0
    · subst hr
      have e1 : αD P (.inr (c, 0)) = homeD P c.1 := by simp [αD]
      rw [e1, vtx_homeD]; simp [vtx]
    · have e1 : αD P (.inr (c, r)) = .inr (c, r) := by simp [αD, hr]
      rw [e1]

lemma αD_ne_of_vtx {d : Dart P} {v : V} (h : vtx P d = some v) : αD P d ≠ d := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · simp only [vtx, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, -⟩ := h
    by_cases ho : (P.b k).t.outlet i = true
    · have hn : n = (P.b k).t.home i := by
        rcases (vloc_iff _ n i).1 hi with h | ⟨h, -⟩
        · exact h
        · rw [h] at ho; exact absurd ho (by simp)
      subst hn
      change αD P (homeD P ⟨k, i⟩) ≠ homeD P ⟨k, i⟩
      rw [αD_homeD_out P ⟨k, i⟩ ho]
      rcases αOut_cases P ⟨k, i⟩ ho with ⟨y, hy, hp, he⟩ | ⟨c, -, he⟩
      · rw [he]; intro h
        simp only [homeD, Sum.inl.injEq] at h
        exact partner_ne_block P hy hp (congrArg (fun z : (Σ k : P.K, (P.b k).t.PD) => z.1) h)
      · rw [he]; simp [homeD]
    · have ho' : (P.b k).t.outlet i = false := by simpa using ho
      have h1 : ∀ i', (P.b k).t.vloc n = some i' → (P.b k).t.outlet i' = false := by
        intro i' hi'; rw [hi] at hi'; cases hi'; exact ho'
      rw [αD_inl_dead P h1]
      simp only [ne_eq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
      rcases (vloc_iff _ n i).1 hi with h | ⟨-, h⟩
      · rw [h]; exact pα_home_dead _ i ho'
      · rw [h, pα2]; exact fun e => pα_home_dead _ i ho' e.symm
  · by_cases hr : r = 0
    · subst hr
      have e1 : αD P (.inr (c, 0)) = homeD P c.1 := by simp [αD]
      rw [e1]; simp [homeD]
    · simp [vtx, hr] at h

lemma vtx_eq_none_iff (d : Dart P) : vtx P d = none ↔ αD P d = d := by
  constructor
  · intro h
    rcases d with ⟨k, n⟩ | ⟨c, r⟩
    · simp only [vtx, Option.map_eq_none_iff] at h
      rw [αD_inl_dead P (by intro i hi; rw [h] at hi; cases hi), vloc_none _ _ h]
    · by_cases hr : r = 0
      · subst hr; simp [vtx] at h
      · simp [αD, hr]
  · intro h
    cases hv : vtx P d with
    | none => rfl
    | some v => exact absurd h (αD_ne_of_vtx P hv)

/-- Every vertex is carried by exactly the two darts of one arc. -/
lemma vtx_some {d : Dart P} {v : V} (h : vtx P d = some v) (x : P.Occ) (hx : P.pos x = v) :
    d = homeD P x ∨ d = αD P (homeD P x) := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · simp only [vtx, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, hfi⟩ := h
    by_cases hz : (⟨k, i⟩ : P.Occ) = x
    · subst hz
      rcases (vloc_iff _ n i).1 hi with h | ⟨hd, h⟩
      · left; rw [h]; rfl
      · right
        have h1 : ∀ i', (P.b k).t.vloc ((P.b k).t.home i) = some i' → (P.b k).t.outlet i' = false := by
          intro i' hi'; rw [vloc_home] at hi'; cases hi'; exact hd
        change _ = αD P (.inl ⟨k, (P.b k).t.home i⟩)
        rw [αD_inl_dead P h1, h]
    · have hp : P.pos ⟨k, i⟩ = P.pos x := hfi.trans hx.symm
      obtain ⟨ho, hox⟩ := P.outl ⟨k, i⟩ x hp hz
      have hn : n = (P.b k).t.home i := by
        rcases (vloc_iff _ n i).1 hi with h | ⟨h, -⟩
        · exact h
        · exact absurd (h.symm.trans ho) (by simp)
      subst hn
      right
      rw [αD_homeD_out P x hox]
      unfold αOut
      rw [dif_pos ⟨⟨k, i⟩, hz, hp⟩, choose_partner P hz hp]
      rfl
  · by_cases hr : r = 0
    · subst hr
      simp only [vtx, if_true, Option.some.injEq] at h
      have hxc : x = c.1 := c.2.2 x (hx.trans h.symm)
      subst hxc
      right
      rw [αD_homeD_out P c.1 c.2.1]
      unfold αOut
      rw [dif_neg]
      · rfl
      · rintro ⟨y, hy, hp⟩; exact hy (c.2.2 y hp)
    · simp [vtx, hr] at h

/-! ### Arcs = vertices -/

variable {P} (hP : P.Covers)

/-- A chosen occurrence of a vertex. -/
noncomputable def occOf (v : V) : P.Occ := (hP v).choose

lemma pos_occOf (v : V) : P.pos (occOf hP v) = v := (hP v).choose_spec

lemma glued_homeD (x : P.Occ) : αD P (homeD P x) ≠ homeD P x := αD_ne_of_vtx P (vtx_homeD P x)

/-- The arc of a vertex. -/
noncomputable def arcV (v : V) : Arc (G P).α :=
  ⟨s(homeD P (occOf hP v), αD P (homeD P (occOf hP v))), homeD P (occOf hP v), glued_homeD (occOf hP v), rfl⟩

lemma arcOf_eq (d : Dart P) : arcOf (G P).α d = (vtx P d).map (arcV hP) := by
  cases hv : vtx P d with
  | none => rw [Option.map_none, arcOf_eq_none_iff]; exact (vtx_eq_none_iff P d).1 hv
  | some v =>
    rw [Option.map_some]
    have hglued : ∀ x : P.Occ, arcOf (G P).α (homeD P x) = some ⟨s(homeD P x, αD P (homeD P x)), _,
        (show (G P).α (homeD P x) ≠ homeD P x from glued_homeD x), rfl⟩ := by
      intro x; unfold arcOf
      rw [dif_neg (show ¬ (G P).α (homeD P x) = homeD P x from glued_homeD x)]; rfl
    rcases vtx_some P hv (occOf hP v) (pos_occOf hP v) with h | h
    · rw [h, hglued]; rfl
    · rw [h, show αD P = (G P).α from rfl, arcOf_alpha (G P).α2, hglued]; rfl

lemma arcOf_homeD (x : P.Occ) : arcOf (G P).α (homeD P x) = some (arcV hP (P.pos x)) := by
  rw [arcOf_eq, vtx_homeD]; rfl

lemma arcV_injective : Function.Injective (arcV hP) := by
  intro v w h
  have h1 := arcOf_homeD hP (occOf hP v)
  have h2 := arcOf_homeD hP (occOf hP w)
  rw [pos_occOf] at h1 h2
  rw [h] at h1
  rcases eq_or_eq_alpha_of_arcOf h2 h1 with e | e
  · have := congrArg (vtx P) e
    rw [vtx_homeD, vtx_homeD, pos_occOf, pos_occOf] at this
    exact Option.some_injective _ this
  · have := congrArg (vtx P) e
    rw [show (G P).α = αD P from rfl, vtx_αD, vtx_homeD, vtx_homeD, pos_occOf, pos_occOf] at this
    exact Option.some_injective _ this

lemma arcV_surjective : Function.Surjective (arcV hP) := by
  intro a
  have h := arcOf_rep a
  rw [arcOf_eq hP] at h
  cases hv : vtx P (rep a) with
  | none => rw [hv] at h; simp at h
  | some v => rw [hv] at h; exact ⟨v, Option.some_injective _ h⟩

/-- **The vertices of `V` are the arcs of the glued triangulation.** -/
noncomputable def e : V ≃ Arc (G P).α := Equiv.ofBijective (arcV hP) ⟨arcV_injective hP, arcV_surjective hP⟩

lemma e_apply (v : V) : e hP v = arcV hP v := rfl

/-! ### Self-folded triangles, `π` and `chi` of the glued surface -/

variable (P)

lemma αD_inl_eq_iff (k : P.K) (m m' : (P.b k).t.PD) (hm : m' ≠ m) :
    αD P (.inl ⟨k, m⟩) = .inl ⟨k, m'⟩ ↔ (P.b k).t.pα m = m' := by
  by_cases hout : ∃ i, (P.b k).t.vloc m = some i ∧ (P.b k).t.outlet i = true
  · obtain ⟨i, hi, ho⟩ := hout
    have hn : m = (P.b k).t.home i := by
      rcases (vloc_iff _ m i).1 hi with h | ⟨h, -⟩
      · exact h
      · exact absurd (h.symm.trans ho) (by simp)
    subst hn
    rw [pα_home_out _ i ho]
    constructor
    · intro h; exfalso
      change αD P (homeD P ⟨k, i⟩) = _ at h
      rw [αD_homeD_out P ⟨k, i⟩ ho] at h
      rcases αOut_cases P ⟨k, i⟩ ho with ⟨y, hy, hp, he⟩ | ⟨c, -, he⟩
      · rw [he] at h; simp only [homeD, Sum.inl.injEq] at h
        exact partner_ne_block P hy hp (congrArg (fun z : (Σ k : P.K, (P.b k).t.PD) => z.1) h)
      · rw [he] at h; simp at h
    · intro h; exact absurd h.symm hm
  · push_neg at hout
    have h1 : ∀ i, (P.b k).t.vloc m = some i → (P.b k).t.outlet i = false := by
      intro i hi; simpa using hout i hi
    rw [αD_inl_dead P h1]
    simp

lemma pσσ_ne (t : BType) (n : t.PD) : n ≠ t.pσ (t.pσ n) := by
  intro h
  apply pσne t n
  conv_lhs => rw [h]
  rw [pσ3]

lemma SF_inl (k : P.K) (n : (P.b k).t.PD) : (G P).SF (.inl ⟨k, n⟩) ↔ (P.b k).t.pSF n := by
  unfold Gluing.SF BType.pSF
  simp only [G_σ, G_α, σD]
  rw [αD_inl_eq_iff P k _ _ (pσne _ n), αD_inl_eq_iff P k _ _ (pσne _ _),
    αD_inl_eq_iff P k _ _ (pσσ_ne _ n)]

variable {P}

lemma arcOf_inl (k : P.K) (m : (P.b k).t.PD) :
    arcOf (G P).α (.inl ⟨k, m⟩) = ((P.b k).t.vloc m).map (arcV hP ∘ (P.b k).f) := by
  rw [arcOf_eq hP]; simp only [vtx, Option.map_map]

lemma piD_inl (k : P.K) (n : (P.b k).t.PD) :
    (G P).piD (.inl ⟨k, n⟩) = ((P.b k).t.lpi n).map (arcV hP ∘ (P.b k).f) := by
  unfold Gluing.piD BType.lpi
  simp only [G_σ, G_α, σD]
  have h1 := αD_inl_eq_iff P k n _ (pσne _ n)
  have h2 := αD_inl_eq_iff P k n _ (pσσ_ne _ n).symm
  by_cases c1 : (P.b k).t.pα n = (P.b k).t.pσ n
  · rw [if_pos (h1.2 c1), if_pos c1]; exact arcOf_inl hP _ _
  · rw [if_neg (fun h => c1 (h1.1 h)), if_neg c1]
    by_cases c2 : (P.b k).t.pα n = (P.b k).t.pσ ((P.b k).t.pσ n)
    · rw [if_pos (h2.2 c2), if_pos c2]; exact arcOf_inl hP _ _
    · rw [if_neg (fun h => c2 (h2.1 h)), if_neg c2]; exact arcOf_inl hP _ _

lemma piA_arcV (x : P.Occ) :
    (G P).piA (arcV hP (P.pos x)) = some (arcV hP ((P.b x.1).f ((P.b x.1).t.loopOf x.2))) := by
  rw [Gluing.piA_eq _ (arcOf_homeD hP x)]
  obtain ⟨k, i⟩ := x
  simp only [homeD]
  rw [piD_inl hP, lpi_home]; rfl

lemma arcV_f_injective (k : P.K) : Function.Injective (arcV hP ∘ (P.b k).f) :=
  (arcV_injective hP).comp (P.b k).inj

lemma chi_inl (v : V) (k : P.K) (n : (P.b k).t.PD) :
    (G P).chi (arcV hP v) (.inl ⟨k, n⟩) = ∑ i, (if (P.b k).f i = v then 1 else 0) *
      (if (P.b k).t.vloc n = some ((P.b k).t.loopOf i) then 1 else 0) := by
  unfold Gluing.chi
  rw [arcOf_inl hP]
  by_cases hA : ∃ i1, (P.b k).f i1 = v
  · obtain ⟨i1, rfl⟩ := hA
    rw [Finset.sum_eq_single i1]
    · rw [show (P.b k).f i1 = P.pos ⟨k, i1⟩ from rfl, piA_arcV hP ⟨k, i1⟩]
      simp only [if_true, one_mul]
      have key : (Option.map (arcV hP ∘ (P.b k).f) ((P.b k).t.vloc n)).isSome = true ∧
          Option.map (arcV hP ∘ (P.b k).f) ((P.b k).t.vloc n) =
            some (arcV hP ((P.b k).f ((P.b k).t.loopOf i1))) ↔
          (P.b k).t.vloc n = some ((P.b k).t.loopOf i1) := by
        constructor
        · rintro ⟨-, h⟩
          rw [Option.map_eq_some_iff] at h
          obtain ⟨j, hj, hj'⟩ := h
          rw [hj, arcV_f_injective hP k hj']
        · intro h; rw [h]; simp
      by_cases h : (P.b k).t.vloc n = some ((P.b k).t.loopOf i1)
      · rw [if_pos (key.2 h), if_pos h]
      · rw [if_neg (fun h' => h (key.1 h')), if_neg h]
    · intro i _ hi
      rw [if_neg (fun h => hi ((P.b k).inj h)), zero_mul]
    · simp
  · push_neg at hA
    rw [Finset.sum_eq_zero (fun i _ => by rw [if_neg (hA i), zero_mul])]
    obtain ⟨⟨k0, i0⟩, hx⟩ := hP v
    rw [← hx, piA_arcV hP ⟨k0, i0⟩]
    rw [if_neg]
    rintro ⟨-, h⟩
    rw [Option.map_eq_some_iff] at h
    obtain ⟨j, -, hj⟩ := h
    have hj' : (P.b k).f j = (P.b k0).f ((P.b k0).t.loopOf i0) := arcV_injective hP hj
    have hk : k ≠ k0 := by
      rintro rfl; exact hA i0 hx
    have hne : (⟨k, j⟩ : P.Occ) ≠ ⟨k0, (P.b k0).t.loopOf i0⟩ := by
      intro h; exact hk (congrArg Sigma.fst h)
    have ho := (P.outl ⟨k, j⟩ ⟨k0, (P.b k0).t.loopOf i0⟩ hj' hne).2
    have hl : (P.b k0).t.loopOf i0 = i0 := by
      by_contra hl
      have := loopOf_dead _ i0 hl
      simp only [PDecomp.out] at ho
      rw [this] at ho; exact absurd ho (by simp)
    rw [hl] at hj'
    exact hA j (hj'.trans hx)

lemma chi_inr (a : Arc (G P).α) (c : Cap P) (r : Fin 3) (hr : r ≠ 0) : (G P).chi a (.inr (c, r)) = 0 := by
  unfold Gluing.chi
  rw [if_neg]
  rintro ⟨h, -⟩
  rw [arcOf_isSome_iff] at h
  apply h
  simp [G_α, αD, hr]

lemma σ_inr (c : Cap P) (r : Fin 3) : (G P).σ (.inr (c, r)) = .inr (c, r + 1) := rfl

/-- **`B(G) = P.mat`** under the bijection `e : V ≃ Arc G.α`. -/
theorem Bmat_e (v w : V) : (G P).Bmat (e hP v) (e hP w) = P.mat v w := by
  simp only [e_apply]
  unfold Gluing.Bmat
  rw [Fintype.sum_sum_type]
  have hcap : ∑ d : Cap P × Fin 3, (if (G P).SF (.inr d) then 0 else
      ((G P).chi (arcV hP v) (.inr d) * (G P).chi (arcV hP w) ((G P).σ (.inr d)) -
        (G P).chi (arcV hP w) (.inr d) * (G P).chi (arcV hP v) ((G P).σ (.inr d)))) = 0 := by
    refine Finset.sum_eq_zero fun ⟨c, r⟩ _ => ?_
    split_ifs
    · rfl
    · rw [σ_inr]
      fin_cases r
      · simp [chi_inr]
      · simp [chi_inr]
      · simp [chi_inr]
  rw [hcap, add_zero, Fintype.sum_sigma, P.mat_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∀ y, (G P).SF (Sum.inl ⟨k, y⟩) ↔ (P.b k).t.pSF y := fun y => SF_inl P k y
  have e2 : ∀ y, (G P).σ (Sum.inl ⟨k, y⟩) = Sum.inl ⟨k, (P.b k).t.pσ y⟩ := fun y => rfl
  simp only [e2, e1]
  have e3 : ∀ y (u : V), (G P).chi (arcV hP u) (Sum.inl ⟨k, y⟩) = _ := fun y u => chi_inl hP u k y
  simp only [e3]
  exact piece_sum _ _ v w

/-! ### Connectivity -/

/-- One step of the connectivity relation of a gluing. -/
def Step (x y : Dart P) : Prop := y = (G P).σ x ∨ y = (G P).α x

lemma step_symm {x y : Dart P} (h : Step x y) : Relation.ReflTransGen Step y x := by
  rcases h with rfl | rfl
  · refine Relation.ReflTransGen.head (Or.inl rfl) (Relation.ReflTransGen.single (Or.inl ?_))
    exact ((G P).σ3 x).symm
  · exact Relation.ReflTransGen.single (Or.inr ((G P).α2 x).symm)

lemma rtg_symm {x y : Dart P} (h : Relation.ReflTransGen Step x y) : Relation.ReflTransGen Step y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact (step_symm hst).trans ih

lemma reach_piece (k : P.K) : ∀ (s : ℕ) (n : (P.b k).t.PD), (P.b k).t.reachB s n = true →
    ∀ z : (P.b k).t.PD, z.1 = 0 → Relation.ReflTransGen Step (.inl ⟨k, n⟩) (.inl ⟨k, z⟩) := by
  intro s
  induction s with
  | zero =>
    intro n hn z hz
    have : n = z := Fin.ext (by simp [reachB] at hn; omega)
    subst this; exact Relation.ReflTransGen.refl
  | succ s ih =>
    intro n hn z hz
    simp only [reachB, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with (hn | hn) | ⟨hd, hn⟩
    · have : n = z := Fin.ext (by omega)
      subst this; exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.head (Or.inl rfl) (ih _ hn z hz)
    · refine Relation.ReflTransGen.head (Or.inr ?_) (ih _ hn z hz)
      exact (αD_inl_dead P hd).symm

lemma reach_homeD (k : P.K) (n : (P.b k).t.PD) :
    ∃ i, Relation.ReflTransGen Step (.inl ⟨k, n⟩) (homeD P ⟨k, i⟩) := by
  obtain ⟨i, hi⟩ := home_zero (P.b k).t
  exact ⟨i, reach_piece k 6 n (reach_all _ n) _ hi⟩

lemma reach_some_homeD (d : Dart P) : ∃ x : P.Occ, Relation.ReflTransGen Step d (homeD P x) := by
  rcases d with ⟨k, n⟩ | ⟨c, r⟩
  · obtain ⟨i, h⟩ := reach_homeD k n; exact ⟨⟨k, i⟩, h⟩
  · refine ⟨c.1, ?_⟩
    have h0 : Relation.ReflTransGen Step (.inr (c, 0)) (homeD P c.1) :=
      Relation.ReflTransGen.single (Or.inr (by simp [G_α, αD]))
    have hr : Relation.ReflTransGen Step (.inr (c, r)) (.inr (c, 0)) := by
      fin_cases r
      · exact Relation.ReflTransGen.refl
      · refine Relation.ReflTransGen.head (Or.inl rfl) (Relation.ReflTransGen.single (Or.inl ?_)); rfl
      · exact Relation.ReflTransGen.single (Or.inl rfl)
    exact hr.trans h0

lemma homeD_same_vertex {x y : P.Occ} (h : P.pos x = P.pos y) :
    Relation.ReflTransGen Step (homeD P x) (homeD P y) := by
  by_cases hxy : y = x
  · subst hxy; exact Relation.ReflTransGen.refl
  · have hy := vtx_homeD P y
    rcases vtx_some P hy x h with e | e
    · rw [e]
    · rw [e]; exact Relation.ReflTransGen.single (Or.inr rfl)

/-- **Connectivity**: if `B = P.mat` is connected then the glued surface is connected. -/
theorem connected (hP : P.Covers) (hB : ∀ v w, Relation.ReflTransGen (fun a b => P.mat a b ≠ 0) v w) :
    (G P).Connected := by
  have hv : ∀ v w, Relation.ReflTransGen Step (homeD P (occOf hP v)) (homeD P (occOf hP w)) := by
    intro v w
    induction hB v w with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hab ih =>
      refine ih.trans ?_
      rw [P.mat_apply] at hab
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
      have hi : ∃ i, (P.b k).f i = b := by
        by_contra hn; push_neg at hn
        exact hk (by unfold BlockEmb.mat; exact push_apply_of_not_mem_left _ hn _)
      have hj : ∃ j, (P.b k).f j = c := by
        by_contra hn; push_neg at hn
        exact hk (by unfold BlockEmb.mat; exact push_apply_of_not_mem_right _ hn _)
      obtain ⟨i, hi⟩ := hi; obtain ⟨j, hj⟩ := hj
      have h1 := homeD_same_vertex (x := occOf hP b) (y := ⟨k, i⟩) ((pos_occOf hP b).trans hi.symm)
      have h2 := homeD_same_vertex (x := ⟨k, j⟩) (y := occOf hP c) (hj.trans (pos_occOf hP c).symm)
      obtain ⟨i0, hi0⟩ := reach_homeD k ((P.b k).t.home i)
      obtain ⟨j0, hj0⟩ := reach_homeD k ((P.b k).t.home j)
      have hz : Relation.ReflTransGen Step (homeD P ⟨k, i⟩) (homeD P ⟨k, j⟩) := by
        obtain ⟨z, hz⟩ := home_zero (P.b k).t
        have a1 := reach_piece k 6 _ (reach_all _ ((P.b k).t.home i)) _ hz
        have a2 := reach_piece k 6 _ (reach_all _ ((P.b k).t.home j)) _ hz
        exact a1.trans (rtg_symm a2)
      exact h1.trans (hz.trans h2)
  intro d d'
  obtain ⟨x, hx⟩ := reach_some_homeD d
  obtain ⟨y, hy⟩ := reach_some_homeD d'
  have e1 := homeD_same_vertex (x := x) (y := occOf hP (P.pos x)) (pos_occOf hP _).symm
  have e2 := homeD_same_vertex (x := occOf hP (P.pos y)) (y := y) (pos_occOf hP _)
  exact hx.trans (e1.trans ((hv _ _).trans (e2.trans (rtg_symm hy))))

end Build

/-- Decomposability is invariant under relabelling. -/
lemma Decomposable.reindex {V W : Type} [DecidableEq V] [DecidableEq W] [Fintype V] (e : V ≃ W)
    {B : Matrix V V ℤ} (h : Decomposable B) : Decomposable (fun w w' => B (e.symm w) (e.symm w')) := by
  obtain ⟨P, hc, hm⟩ := h
  refine ⟨P.mapOn e (fun x y h => e.injective h), ?_, ?_⟩
  · intro w
    obtain ⟨x, hx⟩ := hc (e.symm w)
    exact ⟨x, by rw [PDecomp.mapOn_pos, hx, Equiv.apply_symm_apply]⟩
  · rw [PDecomp.mapOn_mat, hm]
    funext w w'
    have := push_apply_of_injective e.injective B (e.symm w) (e.symm w')
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this

/-- **[FST, Thm 13.3]** (dart model): a quiver is block-decomposable iff it is the signed adjacency matrix of an
ideal triangulation (a gluing of oriented triangles), up to relabelling. -/
theorem decomposable_iff_gluing {V : Type} [Fintype V] [DecidableEq V] (B : Matrix V V ℤ) :
    Decomposable B ↔ ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (G : Gluing D) (e : V ≃ Arc G.α),
      ∀ v w, G.Bmat (e v) (e w) = B v w := by
  constructor
  · rintro ⟨P, hc, hm⟩
    exact ⟨_, inferInstance, inferInstance, Build.G P, Build.e hc, fun v w => by rw [Build.Bmat_e, hm]⟩
  · rintro ⟨D, _, _, G, e, h⟩
    have := (Bmat_decomposable G).reindex e.symm
    have hB : (fun v w => G.Bmat (e.symm.symm v) (e.symm.symm w)) = B := by
      funext v w; simp [h]
    rwa [hB] at this

end QuiverMutation.FeST
