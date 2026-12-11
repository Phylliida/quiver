import QuiverMutation.FeST.Pendant

/-!
# No acyclic triangles in MND quivers (SURF5d): the condition `LocCrit.orient`

For an acyclic triangle `a → b → c`, `a → c` in an MND quiver `S`, the mutation `T = μ_b S` has the double arrow
`a ⇒ c`.  Every `T ∖ u` (`u ≠ b`) is decomposable, and so is `T ∖ b`: there `a, c` form a pendant pair at the
unique vertex `z` of type `(S a z, S b z, S c z) = (-1, 0, 1)` (`MND.acyc_types`), so `pendant_dec` applies
(otherwise `T ∖ b` would be minimal non-decomposable, hence connected).  Thus `T` is MND with a double arrow,
contradicting `MND.no_double` ([FeST, Cor 5.10]).
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V] [Fintype V]

namespace MND

variable {S : Matrix V V ℤ} (h : MND S)
include h

lemma pm_symm {x y : V} (hxy : S x y = 1 ∨ S x y = -1) : S y x = 1 ∨ S y x = -1 := by
  rw [h.skew]; rcases hxy with e | e <;> rw [e] <;> norm_num

/-- At most one vertex of type `Z_ac` at an acyclic triangle (claw at `a` and no `K₄`). -/
lemma zac_unique {a b c z z' : V} (hab : S a b = 1) (hac : S a c = 1)
    (hz : S a z = -1 ∧ S b z = 0 ∧ S c z = 1) (hz' : S a z' = -1 ∧ S b z' = 0 ∧ S c z' = 1) : z = z' := by
  by_contra hne
  have hzb : z ≠ b := fun e => by rw [e] at hz; rw [hz.1] at hab; norm_num at hab
  have hz'b : z' ≠ b := fun e => by rw [e] at hz'; rw [hz'.1] at hab; norm_num at hab
  have hza : z ≠ a := fun e => by rw [e, h.diag] at hz; norm_num at hz
  have hz'a : z' ≠ a := fun e => by rw [e, h.diag] at hz'; norm_num at hz'
  have hzc : z ≠ c := fun e => by rw [e] at hz; rw [hz.1] at hac; norm_num at hac
  have hz'c : z' ≠ c := fun e => by rw [e] at hz'; rw [hz'.1] at hac; norm_num at hac
  have hac' : a ≠ c := fun e => by rw [e, h.diag] at hac; norm_num at hac
  have hzz : S z z' ≠ 0 := by
    rcases h.three a b z z' (by rw [hab]; norm_num) (by rw [hz.1]; norm_num) (by rw [hz'.1]; norm_num)
      (Ne.symm hzb) (Ne.symm hz'b) hne with e | e | e
    · exact absurd hz.2.1 e
    · exact e
    · exact absurd hz'.2.1 e
  have pzz : S z z' = 1 ∨ S z z' = -1 := by
    rcases h.simple z z' with e | e | e
    · exact absurd e hzz
    · exact Or.inl e
    · exact Or.inr e
  have pac : S a c = 1 ∨ S a c = -1 := Or.inl hac
  have paz : S a z = 1 ∨ S a z = -1 := Or.inr hz.1
  have paz' : S a z' = 1 ∨ S a z' = -1 := Or.inr hz'.1
  have pcz : S c z = 1 ∨ S c z = -1 := Or.inl hz.2.2
  have pcz' : S c z' = 1 ∨ S c z' = -1 := Or.inl hz'.2.2
  refine h.no_K4 hac' (Ne.symm hza) (Ne.symm hz'a) (Ne.symm hzc) (Ne.symm hz'c) hne ?_
  intro x y hx hy hxy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact h.pm_symm (by assumption)

/-- Entries of `μ_b S` off `b`. -/
lemma mut_val (k x y : V) (hx : x ≠ k) (hy : y ≠ k) :
    Tang.gmutate k S x y = S x y + Tang.corr (S x k) (S k y) := Tang.gmutate_apply_of_ne hx hy S

/-- **No acyclic triangles** (`LocCrit.orient`, core form). -/
theorem no_acyc {a b c : V} (hab : S a b = 1) (hbc : S b c = 1) (hac : S a c = 1) : False := by
  have hab' : a ≠ b := h.ne_of_ne (by rw [hab]; norm_num)
  have hbc' : b ≠ c := h.ne_of_ne (by rw [hbc]; norm_num)
  have hac' : a ≠ c := h.ne_of_ne (by rw [hac]; norm_num)
  have hba : S b a = -1 := by rw [h.skew, hab]
  have hcb : S c b = -1 := by rw [h.skew, hbc]
  set T := Tang.gmutate b S with hT
  have T_ac : T a c = 2 := by
    rw [hT, h.mut_val b a c hab' (Ne.symm hbc'), hac, hab, hbc]; simp [Tang.corr, QuiverMutation.pos]
  -- neighbours of `a` and `c` in `T ∖ b`
  have T_a : ∀ w, w ≠ a → w ≠ b → w ≠ c → T a w ≠ 0 → S a w = -1 ∧ S b w = 0 ∧ S c w = 1 := by
    intro w hwa hwb hwc hT0
    rw [hT, h.mut_val b a w hab' hwb, hab] at hT0
    rcases h.acyc_types hab hbc hac w hwa hwb hwc with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | e
    · rw [e1, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · rw [e1, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · rw [e1, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · exact e
  have T_c : ∀ w, w ≠ a → w ≠ b → w ≠ c → T c w ≠ 0 → S a w = -1 ∧ S b w = 0 ∧ S c w = 1 := by
    intro w hwa hwb hwc hT0
    rw [hT, h.mut_val b c w (Ne.symm hbc') hwb, hcb] at hT0
    rcases h.acyc_types hab hbc hac w hwa hwb hwc with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | e
    · rw [e3, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · rw [e3, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · rw [e3, e2] at hT0; simp [Tang.corr, QuiverMutation.pos] at hT0
    · exact e
  have hTb : Decomposable (T.submatrix (Subtype.val : {v // v ≠ b} → V) Subtype.val) := by
    by_contra hnd
    set M := T.submatrix (Subtype.val : {v // v ≠ b} → V) Subtype.val with hM
    have hMskew : ∀ u v, M v u = -M u v := fun u v => gmutate_skew h.skew b u.1 v.1
    have hmin : ∀ u, Decomposable (M.submatrix (Subtype.val : {x // x ≠ u} → {v // v ≠ b}) Subtype.val) := by
      intro u
      have hu : b ≠ u.1 := fun e => u.2 e.symm
      let e : {x : {v // v ≠ b} // x ≠ u} ↪ {v // v ≠ u.1} :=
        ⟨fun x => ⟨x.1.1, fun hx => x.2 (Subtype.ext hx)⟩, fun x y hxy => by
          have : x.1.1 = y.1.1 := by simpa using congrArg (fun q : {v // v ≠ u.1} => q.1) hxy
          exact Subtype.ext (Subtype.ext this)⟩
      exact (h.mut_del hu).submatrix e
    have hconn : QConn M := MinNonDec.qconn hMskew ⟨hnd, hmin⟩
    have Mdiag : ∀ x, M x x = 0 := fun x => by have := hMskew x x; omega
    have h8 := h.card8
    have hcard : 7 ≤ Fintype.card {v // v ≠ b} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; omega
    set a' : {v // v ≠ b} := ⟨a, hab'⟩
    set c' : {v // v ≠ b} := ⟨c, Ne.symm hbc'⟩
    -- the vertex `z`
    obtain ⟨z0, hz0⟩ : ∃ z0, S a z0 = -1 ∧ S b z0 = 0 ∧ S c z0 = 1 := by
      by_contra hno
      push Not at hno
      obtain ⟨y, hy⟩ := h.exists_outside ({a, b, c} : Finset V)
        (by have := Finset.card_le_three (a := a) (b := b) (c := c); omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      refine hconn.closed (fun x => x.1 = a ∨ x.1 = c) (x := ⟨y, hy.2.1⟩) (a := a') (Or.inl rfl)
        (fun e => by rcases e with e | e; exact hy.1 e; exact hy.2.2 e) (fun u w hu hw => ?_)
      push Not at hw
      by_contra hne
      rcases hu with hu | hu
      · have := T_a w.1 hw.1 w.2 hw.2 (by rw [← hu]; exact hne)
        exact absurd this.2.2 (hno w.1 this.1 this.2.1)
      · have := T_c w.1 hw.1 w.2 hw.2 (by rw [← hu]; exact hne)
        exact absurd this.2.2 (hno w.1 this.1 this.2.1)
    have hz0b : z0 ≠ b := fun e => by rw [e] at hz0; rw [hz0.1] at hab; norm_num at hab
    have hz0a : z0 ≠ a := fun e => by rw [e, h.diag] at hz0; norm_num at hz0
    have hz0c : z0 ≠ c := fun e => by rw [e] at hz0; rw [hz0.1] at hac; norm_num at hac
    set z : {v // v ≠ b} := ⟨z0, hz0b⟩
    have Tz : ∀ x, x ≠ b → T x z0 = S x z0 := by
      intro x hx; rw [hT, h.mut_val b x z0 hx hz0b, hz0.2.1]; simp
    refine hnd (pendant_dec (a := a') (c := c') (z := z) hMskew hmin hconn hcard
      (fun e => hac' (congrArg Subtype.val e)) (fun e => hz0a (congrArg Subtype.val e).symm)
      (fun e => hz0c (congrArg Subtype.val e).symm) ?_ ?_ ?_ ?_ ?_ ?_)
    · intro x hx
      by_cases hxa : x.1 = a
      · exfalso; apply hx; rw [show x = a' from Subtype.ext hxa]; exact Mdiag a'
      by_cases hxc : x.1 = c
      · exact Or.inl (Subtype.ext hxc)
      · have := T_a x.1 hxa x.2 hxc hx
        exact Or.inr (Subtype.ext (h.zac_unique hab hac this hz0))
    · intro x hx
      by_cases hxc : x.1 = c
      · exfalso; apply hx; rw [show x = c' from Subtype.ext hxc]; exact Mdiag c'
      by_cases hxa : x.1 = a
      · exact Or.inl (Subtype.ext hxa)
      · have := T_c x.1 hxa x.2 hxc hx
        exact Or.inr (Subtype.ext (h.zac_unique hab hac this hz0))
    · show T a c ≠ 0; rw [T_ac]; norm_num
    · show T c z0 ≠ 0
      rw [hT, h.mut_val b c z0 (Ne.symm hbc') hz0b, hz0.2.2, hz0.2.1]; simp
    · show T a z0 ≠ 0
      rw [hT, h.mut_val b a z0 hab' hz0b, hz0.1, hz0.2.1]; simp
    · intro x1 x2 x3 x4 x5 h12 h13 h14 h15 h23 h24 h25 h34 h35 h45 n1 n2 n3 n4 n5
      have ne : ∀ {x y : {v // v ≠ b}}, x ≠ y → x.1 ≠ y.1 := fun hxy e => hxy (Subtype.ext e)
      have nb : ∀ x : {v // v ≠ b}, M x z ≠ 0 → S x.1 z0 ≠ 0 := fun x hx => by
        rw [← Tz x.1 x.2]; exact hx
      exact h.val_le_four (ne h12) (ne h13) (ne h14) (ne h15) (ne h23) (ne h24) (ne h25) (ne h34) (ne h35)
        (ne h45) (nb _ n1) (nb _ n2) (nb _ n3) (nb _ n4) (nb _ n5)
  have h2 : Tang.gmutate b S a c = 2 := T_ac
  exact (h.of_mut hTb).no_double h2

/-- **`LocCrit.orient`**: every triangle of an MND quiver is an oriented 3-cycle. -/
theorem orient (a b c : V) (hab : S a b ≠ 0) (hbc : S b c ≠ 0) (hca : S c a ≠ 0) : S a b = S b c := by
  have s1 := h.simple a b; have s2 := h.simple b c; have s3 := h.simple c a
  have k1 := h.skew a b; have k2 := h.skew b c; have k3 := h.skew c a
  rcases s1 with e1 | e1 | e1
  · exact absurd e1 hab
  all_goals rcases s2 with e2 | e2 | e2
  all_goals try exact absurd e2 hbc
  all_goals try (rw [e1, e2])
  all_goals rcases s3 with e3 | e3 | e3
  all_goals try exact absurd e3 hca
  · exact (h.no_acyc (a := c) (b := a) (c := b) e3 e1 (by rw [k2, e2]; norm_num)).elim
  · exact (h.no_acyc (a := a) (b := c) (c := b) (by rw [k3, e3]; norm_num) (by rw [k2, e2]; norm_num) e1).elim
  · exact (h.no_acyc (a := b) (b := c) (c := a) e2 e3 (by rw [k1, e1]; norm_num)).elim
  · exact (h.no_acyc (a := b) (b := a) (c := c) (by rw [k1, e1]; norm_num) (by rw [k3, e3]; norm_num) e2).elim

end MND

end QuiverMutation.FeST
