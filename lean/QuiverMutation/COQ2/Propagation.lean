import QuiverMutation.COQ2.Complete
import QuiverMutation.COQ.TotallyProper

/-!
# Propagation of properness for complete vortex-free quivers ([FN, Prop 13.11, Thm 15.7])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

* **`fn_prop_13_11`** [FN, Prop 13.11]: let `Q` be a complete proper COQ and `b` a vertex; if the
  COQ `μ_b(Q)` (proper mutation, [FN, Def 6.1]) is vortex-free, then it is proper. Here `μ_b(Q)` is
  represented by `(μ_b B, moveLast o' b)` for any `o'` wiggle equivalent to `o` with `In(b)` before `b`
  before `Out(b)` (such `o'` exist, `exists_linProper_of_properInClass`; all choices give the same
  wiggle class, `fn_prop_6_4`).
* **`fn_thm_15_7`** [FN, Thm 15.7]: if every quiver mutation equivalent to `Q` is complete and
  vortex-free and `Q` has a proper cyclic ordering, then `Q` is totally proper.

Proof of Prop 13.11 (for all `n` directly; [FN] reduces to four vertices). In the order
`L = (In(b), b, Out(b))` every two-arrow path of `Q` turns right; the new order is
`L' = (In(b), Out(b), b)`. Mutation at `b` reverses the arrows at `b` and changes orientations only on
pairs `x ∈ In(b)`, `y ∈ Out(b)`, where only new arrows `x → y` can appear. A path `x → y → z` of
`μ_b(Q)` using such a new arrow either turns right or, together with `b`, spans a vortex of `μ_b(Q)`.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

lemma mutate_pos_cases (B : Mat n) {b x y : Fin n} (hx : x ≠ b) (hy : y ≠ b)
    (h : 0 < mutate b B x y) : 0 < B x y ∨ (0 < B x b ∧ 0 < B b y) := by
  by_cases hp : 0 < B x b ∧ 0 < B b y
  · exact Or.inr hp
  left
  simp only [mutate, hx, hy, or_self, if_false] at h
  have e1 : pos (B x b) * pos (B b y) = 0 := by
    simp only [pos]
    by_cases a : 0 < B x b
    · have : B b y ≤ 0 := by by_contra hh; exact hp ⟨a, by omega⟩
      rw [max_eq_right this]; ring
    · rw [max_eq_right (by omega)]; ring
  have e2 : 0 ≤ pos (-B x b) * pos (-B b y) := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith

/-- **[FN, Prop 13.11]** Let `(Q, σ)` be a complete proper COQ (`B`, `o`) and `b` a vertex, and let
`o'` be a linear order wiggle equivalent to `o` with `In(b)` before `b` before `Out(b)`. If the quiver
`μ_b(Q)` is vortex-free, then the COQ `μ_b(Q, σ) = (μ_b B, moveLast o' b)` is proper. -/
theorem fn_prop_13_11 {B : Mat n} (hB : IsSkew B) (hC : IsComplete B) {o : Equiv.Perm (Fin n)}
    (hP : IsProperCOQ B o) {b : Fin n} {o' : Equiv.Perm (Fin n)} (ho' : WEquiv B o o')
    (hlin : IsLinProperAt B o' b) (hV : ¬ ContainsVortex (mutate b B)) :
    IsProperCOQ (mutate b B) (moveLast o' b) := by
  have hp : ∀ j, IsProperAt B o' j := fun j =>
    isProperAt_of_wEquiv_complete hB hC (ho'.symm hB) (isProperAt_of_isProperCOQ_complete hB hC hP j)
  have hB' : IsSkew (mutate b B) := mutate_isSkew hB
  set B' := mutate b B with hB'def
  set L' := moveLast o' b
  have sk := fun u v : Fin n => hB u v
  have sk' := fun u v : Fin n => hB' u v
  have Mb : ∀ u, B' u b = -B u b := fun u => mutate_apply_k_right b u B
  have Mb' : ∀ u, B' b u = -B b u := fun u => mutate_apply_k_left b u B
  have cls : ∀ v, v ≠ b → 0 < B v b ∨ 0 < B b v := fun v hv => by
    have := hC v b hv; have := hB v b; omega
  have inP : ∀ v, 0 < B v b → opos o' v < opos o' b := fun v hv => hlin.1 v hv
  have outP : ∀ v, 0 < B b v → opos o' b < opos o' v := fun v hv => hlin.2 v hv
  have Lne : ∀ {u v}, u ≠ b → v ≠ b → (opos L' u < opos L' v ↔ opos o' u < opos o' v) :=
    fun hu hv => moveLast_lt_iff_of_ne o' hu hv
  have Lb : ∀ {u}, u ≠ b → opos L' u < opos L' b := fun hu => moveLast_lt_k o' hu
  have same_in : ∀ {u v}, u ≠ b → v ≠ b → 0 < B u b → 0 < B v b → B' u v = B u v := by
    intro u v hu hv h1 h2
    exact mutate_eq_of_no_path B hu hv (by have := sk v b; omega) (by omega)
  have same_out : ∀ {u v}, u ≠ b → v ≠ b → 0 < B b u → 0 < B b v → B' u v = B u v := by
    intro u v hu hv h1 h2
    exact mutate_eq_of_no_path B hu hv (by have := sk u b; omega) (by have := sk u b; omega)
  have nb : ∀ {u}, 0 < B u b ∨ 0 < B b u → u ≠ b := fun {u} h => by
    rintro rfl; have := sk u u; omega
  intro y
  refine ⟨L', WEquiv.refl _ _, fun x z hxy hyz => ?_⟩
  unfold CycOrd
  by_cases ey : y = b
  · rw [ey] at hxy hyz ⊢
    rw [Mb] at hxy; rw [Mb'] at hyz
    have hx : 0 < B b x := by have := sk x b; omega
    have hz : 0 < B z b := by have := sk b z; omega
    have hxb := nb (Or.inr hx); have hzb := nb (Or.inl hz)
    have := (Lne hzb hxb).2 (by have := inP z hz; have := outP x hx; omega)
    have := Lb hxb
    omega
  by_cases ex : x = b
  · rw [ex] at hxy ⊢
    rw [Mb'] at hxy
    have hy : 0 < B y b := by have := sk b y; omega
    have hzb : z ≠ b := by rintro rfl; rw [Mb] at hyz; omega
    have := Lb hzb
    suffices opos o' y < opos o' z by have := (Lne ey hzb).2 this; omega
    rcases cls z hzb with hz | hz
    · rw [same_in ey hzb hy hz] at hyz
      have t := hp z y b hyz hz
      unfold CycOrd at t
      have := inP y hy; have := inP z hz; omega
    · have := inP y hy; have := outP z hz; omega
  by_cases ez : z = b
  · rw [ez] at hyz ⊢
    rw [Mb] at hyz
    have hy : 0 < B b y := by have := sk y b; omega
    have := Lb ey
    suffices opos o' x < opos o' y by have := (Lne ex ey).2 this; omega
    rcases cls x ex with hx | hx
    · have := inP x hx; have := outP y hy; omega
    · rw [same_out ex ey hx hy] at hxy
      have t := hp x b y hx hxy
      unfold CycOrd at t
      have := outP x hx; have := outP y hy; omega
  -- no vertex is `b`: the order of `x, y, z` in `L'` is that of `o'`
  rw [Lne ex ey, Lne ey ez, Lne ez ex]
  rcases mutate_pos_cases B ex ey hxy with h1 | ⟨hx, hy⟩ <;>
    rcases mutate_pos_cases B ey ez hyz with h2 | ⟨hy', hz⟩
  · exact hp y x z h1 h2
  · -- old `x → y`, new `y → z` (`y ∈ In(b)`, `z ∈ Out(b)`)
    have := inP y hy'; have := outP z hz
    rcases cls x ex with hx | hx
    · have t := hp y x b h1 hy'; unfold CycOrd at t
      have := inP x hx; omega
    · have hxz : x ≠ z := by rintro rfl; have := sk' x y; omega
      rcases lt_or_gt_of_ne (hC z x (Ne.symm hxz)) with c | c
      · exfalso; apply hV
        have hxz' : 0 < B x z := by have := sk z x; omega
        refine vortex_of hB' (a := b) (b := y) (c := z) (d := x)
          (by rw [Mb']; have := sk y b; omega) hyz (by rw [Mb]; have := sk b z; omega)
          (Or.inl ⟨by rw [Mb]; have := sk b x; omega, hxy, ?_⟩)
        rw [same_out ex ez hx hz]; exact hxz'
      · have t := hp z b x hz c; unfold CycOrd at t
        have := outP x hx; omega
  · -- new `x → y` (`x ∈ In(b)`, `y ∈ Out(b)`), old `y → z`
    have := inP x hx; have := outP y hy
    rcases cls z ez with hz | hz
    · have hxz : x ≠ z := by rintro rfl; have := sk' x y; omega
      rcases lt_or_gt_of_ne (hC z x (Ne.symm hxz)) with c | c
      · exfalso; apply hV
        have hxz' : 0 < B x z := by have := sk z x; omega
        refine vortex_of hB' (a := b) (b := x) (c := y) (d := z)
          (by rw [Mb']; have := sk x b; omega) hxy (by rw [Mb]; have := sk b y; omega)
          (Or.inr ⟨by rw [Mb']; have := sk z b; omega, ?_, hyz⟩)
        rw [same_in ex ez hx hz]; exact hxz'
      · have t := hp x z b c hx; unfold CycOrd at t
        have := inP z hz; omega
    · have t := hp y b z hy h2; unfold CycOrd at t
      have := outP z hz; omega
  · have := sk y b; omega

/-- **[FN, Thm 15.7]** Suppose that every quiver mutation equivalent to `Q` is complete and
vortex-free. If `Q` has a proper cyclic ordering, then it is totally proper (indeed every proper
cyclic ordering of `Q` is totally proper). -/
theorem fn_thm_15_7 {B : Mat n} (hB : IsSkew B)
    (hMV : ∀ B' : Mat n, MutEquiv B B' → IsComplete B' ∧ ¬ ContainsVortex B')
    {o : Equiv.Perm (Fin n)} (hP : IsProperCOQ B o) : TotallyProper B o := by
  have hks : ∀ ks : List (Fin n), IsComplete (mutateSeq ks B) ∧ ¬ ContainsVortex (mutateSeq ks B) :=
    fun ks => hMV _ ⟨ks, 1, by rw [relabel_one]⟩
  suffices h : ∀ q, PMClass (B, o) q → IsProperCOQ q.1 q.2 ∧ ∃ ks, q.1 = mutateSeq ks B from
    fun q hq => (h q hq).1
  intro q hq
  induction hq with
  | refl => exact ⟨hP, [], rfl⟩
  | tail _ hs ih =>
    obtain ⟨hpq, ks, hks'⟩ := ih
    cases hs with
    | mutation B' o' k hk =>
      simp only at hpq hks' ⊢
      subst hks'
      refine ⟨fn_prop_13_11 (mutateSeq_isSkew ks hB) (hks ks).1 hpq (WEquiv.refl _ _) hk ?_,
        ks ++ [k], by rw [mutateSeq_append]; rfl⟩
      have := (hks (ks ++ [k])).2
      rwa [mutateSeq_append] at this
    | wig B' o1 o2 hm =>
      simp only at hpq hks' ⊢
      refine ⟨fun j => ?_, ks, hks'⟩
      obtain ⟨o3, h3, hp3⟩ := hpq j
      have hsk : IsSkew B' := hks' ▸ mutateSeq_isSkew ks hB
      exact ⟨o3, (WEquiv.symm hsk (Relation.ReflTransGen.single hm : WEquiv B' o1 o2)).trans h3, hp3⟩

/-- **[FN, Thm 15.7]**, quiver form: under the hypotheses, `Q` is totally proper [FN, Def 14.18]. -/
theorem fn_thm_15_7' {B : Mat n} (hB : IsSkew B)
    (hMV : ∀ B' : Mat n, MutEquiv B B' → IsComplete B' ∧ ¬ ContainsVortex B')
    (hP : ∃ o, IsProperCOQ B o) : IsTotallyProperQuiver B :=
  let ⟨o, ho⟩ := hP; ⟨o, fn_thm_15_7 hB hMV ho⟩

end QuiverMutation.COQ2
