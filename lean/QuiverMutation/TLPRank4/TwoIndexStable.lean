import QuiverMutation.TLPRank4.TwoIndexReduce

/-!
# Two-index words in arbitrary rank, V: central weight at least two (TLP5, M1)

[P10-PROOF, "For an interval where every nonzero sequence has both displayed values positive at
every time … The normalized support stays fixed … Hence after testing the first two transitions of
such an interval one can skip the rest"]. At a *positive* position (every exterior row of the two
centres is zero or positive at `t - 1, t, t + 1`) the next position has the same sign pattern and
the same formal degrees after exchanging the two centres (`IsLine.shape_step`); hence its sources are
the translates by one slot of those of the previous position (`translate_lowsOf`, …). For `r ≥ 2`
all positions with `|t| ≥ T` are positive (`RecSeq.stab_bound`), and the window `[-T-2, T+2]`
decides the pair conditions (**`IsLine.cond_of_condW_ge_two`**).
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

lemma Translate.symm {A B : List (ℤ × ℤ)} {d v : ℤ} (h : Translate A B d v) :
    Translate B A (-d) (-v) := by
  intro x
  have := h (x.1 + d, x.2 + v)
  simp only [add_sub_cancel_right] at this
  rw [← this]; simp only [sub_neg_eq_add]

/-! ### Relabelled constraint lists -/

section Relabel

variable (c : ℤ → Fin n) {t t' d : ℤ} {C C' : List (Fin n × Fin n × ℤ)} (e : Equiv.Perm (Fin n))
  (hC : ∀ x, x ∈ C' ↔ (e x.1, e x.2.1, x.2.2) ∈ C)
  (hcen : ∀ v, IsCen c t' v ↔ IsCen c t (e v))
  (hslot : ∀ v, IsCen c t' v → slotOf c t' v = slotOf c t (e v) + d)
include hC hcen hslot

lemma translate_lowsOf : Translate (lowsOf c t C) (lowsOf c t' C') d 0 := by
  intro y
  rw [mem_lowsOf, mem_lowsOf]
  constructor
  · rintro ⟨x, hx, h1, h2, rfl⟩
    refine ⟨(e x.1, e x.2.1, x.2.2), (hC x).1 hx, by rwa [← hcen], by rwa [← hcen], ?_⟩
    simp only [hslot _ h2]; ring_nf
  · rintro ⟨x, hx, h1, h2, hy⟩
    refine ⟨(e.symm x.1, e.symm x.2.1, x.2.2), (hC _).2 (by simpa using hx),
      by rw [hcen]; simpa using h1, by rw [hcen]; simpa using h2, ?_⟩
    have h2' : IsCen c t' (e.symm x.2.1) := by rw [hcen]; simpa using h2
    simp only [hslot _ h2', Equiv.apply_symm_apply]
    rw [Prod.ext_iff] at hy; simp only at hy
    ext <;> simp only <;> omega

lemma translate_upsOf : Translate (upsOf c t C) (upsOf c t' C') d 0 := by
  intro y
  rw [mem_upsOf, mem_upsOf]
  constructor
  · rintro ⟨x, hx, h1, h2, rfl⟩
    refine ⟨(e x.1, e x.2.1, x.2.2), (hC x).1 hx, by rwa [← hcen], by rwa [← hcen], ?_⟩
    simp only [hslot _ h1]; ring_nf
  · rintro ⟨x, hx, h1, h2, hy⟩
    refine ⟨(e.symm x.1, e.symm x.2.1, x.2.2), (hC _).2 (by simpa using hx),
      by rw [hcen]; simpa using h1, by rw [hcen]; simpa using h2, ?_⟩
    have h1' : IsCen c t' (e.symm x.1) := by rw [hcen]; simpa using h1
    simp only [hslot _ h1', Equiv.apply_symm_apply]
    rw [Prod.ext_iff] at hy; simp only at hy
    ext <;> simp only <;> omega

lemma constOK_relabel : ConstOK c t' C' ↔ ConstOK c t C := by
  constructor
  · intro h x hx h1 h2
    have := h (e.symm x.1, e.symm x.2.1, x.2.2) ((hC _).2 (by simpa using hx))
      (by rw [hcen]; simpa using h1) (by rw [hcen]; simpa using h2)
    exact this
  · intro h x hx h1 h2
    exact h (e x.1, e x.2.1, x.2.2) ((hC x).1 hx) (by rw [← hcen]; exact h1)
      (by rw [← hcen]; exact h2)

end Relabel

/-- The same arrows and formal degrees after relabelling by `e`. -/
def SameShape (B' : Mat n) (G' : Fin n → Fin n → ℤ) (B : Mat n) (G : Fin n → Fin n → ℤ)
    (e : Equiv.Perm (Fin n)) : Prop :=
  (∀ i j, 0 < B' i j ↔ 0 < B (e i) (e j)) ∧ (∀ i j, 0 < B' i j → G' i j = G (e i) (e j))

lemma sameShape_mem_edgeCons {B' B : Mat n} {G' G : Fin n → Fin n → ℤ} {e : Equiv.Perm (Fin n)}
    (h : SameShape B' G' B G e) (x : Fin n × Fin n × ℤ) :
    x ∈ edgeCons B' G' ↔ (e x.1, e x.2.1, x.2.2) ∈ edgeCons B G := by
  rw [mem_edgeCons, mem_edgeCons]
  constructor
  · rintro ⟨i, j, hij, rfl | rfl⟩
    · exact ⟨e i, e j, (h.1 i j).1 hij, Or.inl (by rw [h.2 i j hij])⟩
    · exact ⟨e i, e j, (h.1 i j).1 hij, Or.inr (by rw [h.2 i j hij])⟩
  · rintro ⟨i, j, hij, hx | hx⟩
    · have h' : 0 < B' (e.symm i) (e.symm j) := (h.1 _ _).2 (by simpa using hij)
      refine ⟨e.symm i, e.symm j, h', Or.inl ?_⟩
      rw [Prod.ext_iff, Prod.ext_iff] at hx; simp only at hx
      rw [h.2 _ _ h']; simp only [Equiv.apply_symm_apply]
      ext <;> simp only
      · rw [← hx.1, Equiv.symm_apply_apply]
      · rw [← hx.2.1, Equiv.symm_apply_apply]
      · exact hx.2.2
    · have h' : 0 < B' (e.symm i) (e.symm j) := (h.1 _ _).2 (by simpa using hij)
      refine ⟨e.symm i, e.symm j, h', Or.inr ?_⟩
      rw [Prod.ext_iff, Prod.ext_iff] at hx; simp only at hx
      rw [h.2 _ _ h']; simp only [Equiv.apply_symm_apply]
      ext <;> simp only
      · rw [← hx.1, Equiv.symm_apply_apply]
      · rw [← hx.2.1, Equiv.symm_apply_apply]
      · exact hx.2.2

lemma sameShape_mem_endCons {B' B : Mat n} {G' G : Fin n → Fin n → ℤ} {e : Equiv.Perm (Fin n)}
    (h : SameShape B' G' B G e) (x : Fin n × Fin n × ℤ) :
    x ∈ endCons B' G' ↔ (e x.1, e x.2.1, x.2.2) ∈ endCons B G := by
  rw [mem_endCons, mem_endCons]
  constructor
  · rintro ⟨i, k, j, h1, h2, rfl⟩
    exact ⟨e i, e k, e j, (h.1 i k).1 h1, (h.1 k j).1 h2, by rw [h.2 i k h1, h.2 k j h2]⟩
  · rintro ⟨i, k, j, h1, h2, hx⟩
    have h1' : 0 < B' (e.symm i) (e.symm k) := (h.1 _ _).2 (by simpa using h1)
    have h2' : 0 < B' (e.symm k) (e.symm j) := (h.1 _ _).2 (by simpa using h2)
    refine ⟨e.symm i, e.symm k, e.symm j, h1', h2', ?_⟩
    rw [Prod.ext_iff, Prod.ext_iff] at hx; simp only at hx
    rw [h.2 _ _ h1', h.2 _ _ h2']; simp only [Equiv.apply_symm_apply]
    ext <;> simp only
    · rw [← hx.1, Equiv.symm_apply_apply]
    · rw [← hx.2.1, Equiv.symm_apply_apply]
    · exact hx.2.2

/-! ### One step in the positive regime -/

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
  (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0)
include L hR hr hG0

/-- Exterior rows zero or positive around `t`. -/
def PosPos (Bt : ℤ → Mat n) (c : ℤ → Fin n) (t : ℤ) : Prop :=
  ∀ u, u ≠ c t → u ≠ c (t + 1) →
    (xs Bt c u (t - 1) = 0 ∧ xs Bt c u t = 0 ∧ xs Bt c u (t + 1) = 0) ∨
      (0 < xs Bt c u (t - 1) ∧ 0 < xs Bt c u t ∧ 0 < xs Bt c u (t + 1))

omit hG0 in
lemma cen_swap (t : ℤ) (v : Fin n) :
    IsCen c (t + 1) v ↔ IsCen c t (Equiv.swap (c t) (c (t + 1)) v) := by
  have h2 := L.c_succ_succ t
  have hne := L.ne t
  unfold IsCen
  rw [h2]
  by_cases h1 : v = c t
  · subst h1; simp [Equiv.swap_apply_left]
  · by_cases h3 : v = c (t + 1)
    · subst h3; simp [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h3]; tauto

omit hG0 in
lemma slot_swap (t : ℤ) (v : Fin n) (hv : IsCen c (t + 1) v) :
    slotOf c (t + 1) v = slotOf c t (Equiv.swap (c t) (c (t + 1)) v) + 1 := by
  have h2 := L.c_succ_succ t
  have hne := L.ne t
  unfold IsCen at hv
  rw [h2] at hv
  unfold slotOf
  rcases hv with rfl | rfl
  · simp [Equiv.swap_apply_right]
  · simp [Equiv.swap_apply_left, hne, Ne.symm hne]

/-- **One step in the positive regime**: the same shape after exchanging the centres. -/
theorem shape_step {t : ℤ} (hp : PosPos Bt c t) :
    SameShape (Bt (t + 1)) (Gt (t + 1)) (Bt t) (Gt t) (Equiv.swap (c t) (c (t + 1))) := by
  have hne : c (t + 1) ≠ c t := L.ne t
  have sk := L.skew t
  have sk' := L.skew (t + 1)
  have hst : Bt (t + 1) = mutate (c t) (Bt t) := L.step t
  have hab : Bt t (c t) (c (t + 1)) = r := hR t
  have e_ub : ∀ u, Bt (t + 1) u (c (t + 1)) = xs Bt c u (t + 1) := fun u => rfl
  have e_ua : ∀ u, Bt (t + 1) u (c t) = -xs Bt c u t := fun u => by
    rw [hst, mutate_apply_k_right]; rfl
  have e0_ub : ∀ u, Bt t u (c (t + 1)) = -xs Bt c u (t - 1) := fun u => by
    have := L.second u t; have := sk (c (t + 1)) u; linarith
  have e0_ua : ∀ u, Bt t u (c t) = xs Bt c u t := fun u => rfl
  have e_uv : ∀ u v, u ≠ c t → u ≠ c (t + 1) → v ≠ c t → v ≠ c (t + 1) →
      Bt (t + 1) u v = Bt t u v := by
    intro u v hua hub hva hvb
    rw [hst]
    have hu := hp u hua hub
    have hv := hp v hva hvb
    have p1 : pos (Bt t (c t) v) = 0 := by
      rw [show Bt t (c t) v = -xs Bt c v t by have := sk v (c t); rw [← e0_ua]; linarith]
      unfold pos; rcases hv with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [max_eq_right] <;> omega
    have p2 : pos (-Bt t u (c t)) = 0 := by
      rw [e0_ua]; unfold pos; rcases hu with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [max_eq_right] <;> omega
    simp only [mutate, hua, hva, or_self, if_false, p1, p2, mul_zero, zero_mul]; ring
  have hba : Bt (t + 1) (c (t + 1)) (c t) = r := by
    rw [hst, mutate_apply_k_right]; have := sk (c t) (c (t + 1)); linarith
  have hab' : Bt (t + 1) (c t) (c (t + 1)) = -r := by have := sk' (c t) (c (t + 1)); linarith
  have tri : ∀ u, u ≠ c t → u ≠ c (t + 1) → 0 < xs Bt c u t → 0 < xs Bt c u (t - 1) →
      Gt t (c (t + 1)) u = 1 - Gt t u (c t) := by
    intro u _ _ h1 h3
    have a1 : 0 < Bt t u (c t) := h1
    have a3 : 0 < Bt t (c (t + 1)) u := by rw [L.second]; exact h3
    have := (L.ref t).tri_fwd sk a1 (by rw [hab]; exact hr) a3
    rw [hG0 t] at this; linarith
  have ea : Equiv.swap (c t) (c (t + 1)) (c t) = c (t + 1) := Equiv.swap_apply_left _ _
  have eb : Equiv.swap (c t) (c (t + 1)) (c (t + 1)) = c t := Equiv.swap_apply_right _ _
  have eu : ∀ u, u ≠ c t → u ≠ c (t + 1) → Equiv.swap (c t) (c (t + 1)) u = u :=
    fun u h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  have gst := L.gstep t
  constructor
  · intro i j
    by_cases hia : i = c t
    · rw [hia, ea]
      by_cases hja : j = c t
      · rw [hja, ea]; have := sk' (c t) (c t); have := sk (c (t + 1)) (c (t + 1))
        constructor <;> intro <;> linarith
      by_cases hjb : j = c (t + 1)
      · rw [hjb, eb, hab']; have := sk (c (t + 1)) (c t); rw [hab] at this
        constructor <;> intro <;> linarith
      · rw [eu j hja hjb]
        have h1 : Bt (t + 1) (c t) j = xs Bt c j t := by
          have := sk' j (c t); rw [e_ua] at this; linarith
        rw [h1, L.second j t]
        rcases hp j hja hjb with ⟨z1, z2, -⟩ | ⟨z1, z2, -⟩ <;> constructor <;> intro <;> linarith
    by_cases hib : i = c (t + 1)
    · rw [hib, eb]
      by_cases hja : j = c t
      · rw [hja, ea, hba, hab]
      by_cases hjb : j = c (t + 1)
      · rw [hjb, eb]; have := sk' (c (t + 1)) (c (t + 1)); have := sk (c t) (c t)
        constructor <;> intro <;> linarith
      · rw [eu j hja hjb]
        have h1 : Bt (t + 1) (c (t + 1)) j = -xs Bt c j (t + 1) := by
          have := sk' j (c (t + 1)); rw [e_ub] at this; linarith
        have h2' : Bt t (c t) j = -xs Bt c j t := by
          have := sk j (c t); rw [e0_ua] at this; linarith
        rw [h1, h2']
        rcases hp j hja hjb with ⟨-, z1, z2⟩ | ⟨-, z1, z2⟩ <;> constructor <;> intro <;> linarith
    · rw [eu i hia hib]
      by_cases hja : j = c t
      · rw [hja, ea, e_ua, e0_ub]
        rcases hp i hia hib with ⟨z1, z2, -⟩ | ⟨z1, z2, -⟩ <;> constructor <;> intro <;> linarith
      by_cases hjb : j = c (t + 1)
      · rw [hjb, eb, e_ub, e0_ua]
        rcases hp i hia hib with ⟨-, z1, z2⟩ | ⟨-, z1, z2⟩ <;> constructor <;> intro <;> linarith
      · rw [eu j hja hjb, e_uv i j hia hib hja hjb]
  · intro i j hij
    rw [gst i j hij]
    unfold fstep
    by_cases hia : i = c t
    · rw [hia] at hij ⊢
      rw [if_pos rfl, ea]
      have hja : j ≠ c t := fun e' => by rw [e'] at hij; have := sk' (c t) (c t); linarith
      have hjb : j ≠ c (t + 1) := fun e' => by rw [e', hab'] at hij; linarith
      rw [eu j hja hjb]
      have h1 : 0 < xs Bt c j t := by have := sk' j (c t); rw [e_ua] at this; linarith
      rcases hp j hja hjb with ⟨-, z, -⟩ | ⟨z1, -, -⟩
      · linarith
      · rw [tri j hja hjb h1 z1]
    rw [if_neg hia]
    by_cases hja : j = c t
    · rw [hja] at hij ⊢
      rw [if_pos rfl]
      by_cases hib : i = c (t + 1)
      · rw [hib, ea, eb, hG0 t]; simp
      · exfalso
        have := e_ua i
        rcases hp i hia hib with ⟨-, z, -⟩ | ⟨-, z, -⟩ <;> linarith
    rw [if_neg hja]
    by_cases hib : i = c (t + 1)
    · exfalso
      rw [hib] at hij
      have h1 : Bt (t + 1) (c (t + 1)) j = -xs Bt c j (t + 1) := by
        have := sk' j (c (t + 1)); rw [e_ub] at this; linarith
      by_cases hjb : j = c (t + 1)
      · rw [hjb] at hij; have := sk' (c (t + 1)) (c (t + 1)); linarith
      rcases hp j hja hjb with ⟨-, -, z⟩ | ⟨-, -, z⟩ <;> linarith
    rw [eu i hia hib]
    by_cases hjb : j = c (t + 1)
    · rw [hjb, eb]
      have : ¬ 0 < Bt t i (c (t + 1)) := by
        rw [e0_ub]; rcases hp i hia hib with ⟨z, -, -⟩ | ⟨z, -, -⟩ <;> linarith
      rw [if_neg this, hG0 t, add_zero]
    · rw [eu j hja hjb, if_pos (by rw [← e_uv i j hia hib hja hjb]; exact hij)]

end IsLine

end QuiverMutation.TLP
