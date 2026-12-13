import QuiverMutation.CounterSim.Walk
import QuiverMutation.Tang.QuiverReduction

/-!
# Lemma 7, labels: the permutation fixes the outside vertices and the guard (P6 proof, §4.2)

`docs/prover-prompts-2026-12-08/P6-PROOF.md`, §4.2, first paragraph of the proof of Lemma 7.

Row gcds are mutation invariant (`Tang.rowGcd_of_gmutateSeq_eq`). In `Bst M z 0 ∅` the outside row
`o` has gcd `g_o = gsc o` (a unit unscaled entry), the guard row has gcd divisible by `4`, and each
active row has gcd dividing `2` (a control entry `±106` and a principal entry `±H h`, `h ∈ {1,2,26}`).
The scales `2 (1 + 26 j)` are distinct and `≡ 2 mod 4`. Hence `perm_fix_out`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-! ### Injectivity of the row numbering -/

lemma lIdx_lt (x : LSite) : lIdx x < 23 := by
  rcases x with ⟨g, p⟩ | k
  · simp only [lIdx]; omega
  · simp only [lIdx]; omega

lemma lIdx_injective : Function.Injective lIdx := by
  intro x y h
  rcases x with ⟨g, p⟩ | k <;> rcases y with ⟨g', p'⟩ | k' <;> simp only [lIdx] at h
  · have h1 : g = g' := Fin.ext (by omega)
    have h2 : p = p' := Fin.ext (by omega)
    rw [h1, h2]
  · omega
  · omega
  · rw [Fin.ext (by omega : k.val = k'.val)]

lemma brIdx_le (r : Br s) : brIdx r ≤ 4 * s := by
  rcases r with _ | ⟨q, e, k⟩
  · simp [brIdx]
  · simp only [brIdx]
    have := q.isLt
    cases e <;> cases k <;> simp <;> omega

lemma coordIdx_injective : Function.Injective (coordIdx (m := m) (s := s)) := by
  intro a b h
  rcases a with i | _ | ⟨q, e⟩ <;> rcases b with i' | _ | ⟨q', e'⟩ <;> simp only [coordIdx] at h
  · rw [Fin.ext h]
  · have := i.isLt; omega
  · have := i.isLt; omega
  · have := i'.isLt; omega
  · rfl
  · omega
  · have := i'.isLt; omega
  · omega
  · have : q.val = q'.val ∧ e = e' := by
      cases e <;> cases e' <;> simp at h ⊢ <;> omega
    rw [Fin.ext this.1, this.2]

lemma siteIdx_injective : Function.Injective (siteIdx (m := m) (s := s)) := by
  intro a b h
  rcases a with ⟨⟨r, e⟩, x⟩ | c <;> rcases b with ⟨⟨r', e'⟩, x'⟩ | c' <;> simp only [siteIdx] at h
  · have hx := lIdx_lt x
    have hx' := lIdx_lt x'
    have h1 : 2 * brIdx r + e.toNat = 2 * brIdx r' + e'.toNat := by omega
    have h2 : lIdx x = lIdx x' := by omega
    have he : e = e' := by cases e <;> cases e' <;> simp at h1 ⊢ <;> omega
    subst he
    have hr : brIdx r = brIdx r' := by omega
    rw [brIdx_injective hr, lIdx_injective h2]
  · have := lIdx_lt x; have := brIdx_le r; have : e.toNat ≤ 1 := Bool.toNat_le e; omega
  · have := lIdx_lt x'; have := brIdx_le r'; have : e'.toNat ≤ 1 := Bool.toNat_le e'; omega
  · rw [coordIdx_injective (by omega : coordIdx c = coordIdx c')]

lemma rowIdx_injective : Function.Injective (rowIdx (m := m) (s := s)) := by
  intro a b h
  rcases a with o | a <;> rcases b with o' | b <;> simp only [rowIdx] at h
  · rw [Fin.ext (by omega : o.val = o'.val)]
  · have := o.isLt; omega
  · have := o'.isLt; omega
  · rw [siteIdx_injective (by omega : siteIdx a = siteIdx b)]

lemma gsc_injective : Function.Injective (gsc (m := m) (s := s)) := by
  intro a b h
  unfold gsc at h
  exact rowIdx_injective (by omega)

lemma gsc_ge (o : Row m s) : 54 ≤ gsc o := by
  unfold gsc
  have : 1 ≤ rowIdx o := by rcases o with o | a <;> simp [rowIdx]
  omega

lemma gsc_mod (o : Row m s) : ¬ (4 : ℤ) ∣ gsc o := by
  unfold gsc; omega

/-! ### Entries of the state matrix at `u = 0`, `N = ∅` -/

lemma flipS_empty (a : Site m s) : flipS (∅ : Finset (Gate (Br s))) a = false := by
  rcases a with ⟨i, x⟩ | c <;> simp [flipS]

variable (M : Machine m s) (z : Coord m s → ℤ)

lemma Bst_aa (c c' γ ν : Bool) (a b : Site m s) :
    Bst M z 0 ∅ (.inl ((c, a), γ)) (.inl ((c', b), ν)) =
      sg γ * sg ν * (if c = c' then sg c * Esite M a b else 0) := by
  simp only [Bst, Msite_ll, flipS_empty, Bool.xor_false, dblE]

lemma Bst_oa (o : Option (Row m s)) (c γ : Bool) (a : Site m s) :
    Bst M z 0 ∅ (.inr o) (.inl ((c, a), γ)) = sg c * Xs ∅ o a + sg γ * (sg c * Ys M z 0 o a) := by
  simp only [Bst, Msite_rl, flipS_empty, Bool.xor_false, dbl]

lemma Bst_ao (o : Option (Row m s)) (c γ : Bool) (a : Site m s) :
    Bst M z 0 ∅ (.inl ((c, a), γ)) (.inr o) = -(sg c * Xs ∅ o a + sg γ * (sg c * Ys M z 0 o a)) := by
  simp only [Bst, Msite_lr, flipS_empty, Bool.xor_false, dbl]

lemma Bst_oo (o o' : Option (Row m s)) : Bst M z 0 ∅ (.inr o) (.inr o') = Wg o o' := rfl

/-! ### Row gcds -/

/-- Each outside row has a unit unscaled entry with zero difference. -/
lemma exists_unit (o : Row m s) : ∃ a : Site m s, xrow ∅ o a + yrow M z 0 o a = 1 := by
  rcases o with ⟨_ | _ | _ | n, h⟩ | b
  · exact ⟨.inl ((none, false), .inr 0), by simp [xrow, yrow, eps, vl]⟩
  · exact ⟨.inr (.inr none), by simp [xrow, yrow]⟩
  · exact ⟨.inl ((none, false), .inr 2), by simp [xrow, yrow, ll, chi]⟩
  · omega
  · exact ⟨b, by rw [xrow_mk, yrow_mk, if_pos rfl]; rfl⟩

theorem rg_out (o : Row m s) : rowGcd (Bst M z 0 ∅) (.inr (some o)) = gsc o := by
  apply rowGcd_eq_of_dvd (gsc_pos o).le
  · intro j
    rcases j with ⟨⟨c, a⟩, γ⟩ | o'
    · rw [Bst_oa]
      simp only [Xs, Ys]
      exact ⟨sg c * xrow ∅ o a + sg γ * (sg c * yrow M z 0 o a), by ring⟩
    · rw [Bst_oo]
      rcases o' with _ | o'
      · exact ⟨-2, by simp only [Wg]; ring⟩
      · exact ⟨0, by simp [Wg]⟩
  · obtain ⟨a, ha⟩ := exists_unit M z o
    have := rowGcd_dvd (Bst M z 0 ∅) (.inr (some o)) (.inl ((false, a), false))
    rw [Bst_oa] at this
    simp only [Xs, Ys, sg_false, one_mul] at this
    rwa [← mul_add, ha, mul_one] at this

theorem rg_guard : (4 : ℤ) ∣ rowGcd (Bst M z 0 ∅) (.inr none) ∧
    0 < rowGcd (Bst M z 0 ∅) (.inr none) := by
  constructor
  · apply dvd_rowGcd
    intro j
    rcases j with ⟨⟨c, a⟩, γ⟩ | o'
    · rw [Bst_oa]; simp [Xs, Ys]
    · rw [Bst_oo]
      rcases o' with _ | o'
      · simp [Wg]
      · simp only [Wg, gsc]; exact ⟨1 + 26 * (rowIdx o' : ℤ), by ring⟩
  · have hne : Bst M z 0 ∅ (.inr none) (.inr (some (.inl 0))) ≠ 0 := by
      rw [Bst_oo]; simp only [Wg]; have := gsc_pos (m := m) (s := s) (.inl 0); omega
    exact (rowGcd_pos_le hne).1

lemma abs_xrow_ctrl_empty (b : Site m s) : |xrow (m := m) ∅ (.inl 1) b| = 1 := by
  rcases b with ⟨i, y⟩ | a
  · rw [xrow_ctrl_g, abs_mul, abs_cl]; simp [chi]
  · rw [xrow_ctrl_r]; rfl

theorem rg_act (c γ : Bool) (a : Site m s) : rowGcd (Bst M z 0 ∅) (.inl ((c, a), γ)) ∣ 2 := by
  -- the control entry `± 106`
  have h1 : rowGcd (Bst M z 0 ∅) (.inl ((c, a), γ)) ∣ 106 := by
    have := (dvd_abs _ _).2 (rowGcd_dvd (Bst M z 0 ∅) (.inl ((c, a), γ)) (.inr (some (.inl 1))))
    rw [Bst_ao] at this
    simp only [Xs, Ys, yrow_ctrl, mul_zero, add_zero, abs_neg, abs_mul, abs_sg, one_mul,
      abs_xrow_ctrl_empty, mul_one] at this
    rw [abs_of_pos (gsc_pos _)] at this
    exact this
  -- a principal entry `± H h` with `h ∈ {1, 2, 26}`
  obtain ⟨b, hb⟩ : ∃ b : Site m s, |Esite M a b| = 1024 ∨ |Esite M a b| = 2048 ∨
      |Esite M a b| = 26624 := by
    rcases a with ⟨i, x⟩ | d
    · refine ⟨.inr (.inr none), ?_⟩
      simp only [Esite, abs_mul, abs_sgnR, one_mul, H]
      rcases x with ⟨g, p⟩ | k
      · simp [hl]
      · fin_cases k <;> simp [hl]
    · refine ⟨.inl ((none, false), .inl (0, 0)), ?_⟩
      simp only [Esite, abs_neg, abs_mul, abs_sgnR, one_mul, H]
      simp [hl]
  have h2 : rowGcd (Bst M z 0 ∅) (.inl ((c, a), γ)) ∣ |Esite M a b| := by
    have := (dvd_abs _ _).2 (rowGcd_dvd (Bst M z 0 ∅) (.inl ((c, a), γ)) (.inl ((c, b), false)))
    rw [Bst_aa, if_pos rfl] at this
    simp only [abs_mul, abs_sg, one_mul] at this
    exact this
  rcases hb with hb | hb | hb <;> rw [hb] at h2
  · have := dvd_add (dvd_mul_of_dvd_left h1 29) (dvd_mul_of_dvd_left h2 (-3))
    norm_num at this; exact this
  · have := dvd_add (dvd_mul_of_dvd_left h1 (-483)) (dvd_mul_of_dvd_left h2 25)
    norm_num at this; exact this
  · have := dvd_add (dvd_mul_of_dvd_left h1 (-1507)) (dvd_mul_of_dvd_left h2 6)
    norm_num at this; exact this

/-- **Lemma 7 (labels).** The permutation fixes every outside vertex and the guard. -/
theorem perm_fix_out {C C' : Config m s} {ks : List (Vtx m s)} {π : Equiv.Perm (Vtx m s)}
    (h : gmutateSeq ks (Bmat M C) = grelabel π (Bmat M C')) (o : Option (Row m s)) :
    π (.inr o) = .inr o := by
  have hg := rowGcd_of_gmutateSeq_eq h (.inr o)
  unfold Bmat at hg
  rcases o with _ | o
  · obtain ⟨h4, hpos⟩ := rg_guard M (enc (liftC C))
    rw [hg] at h4 hpos
    rcases hπ : π (.inr none) with ⟨⟨c, a⟩, γ⟩ | o'
    · rw [hπ] at h4 hpos
      have := Int.le_of_dvd (by norm_num) (rg_act M (enc (liftC C')) c γ a)
      omega
    · rcases o' with _ | o'
      · rfl
      · rw [hπ, rg_out] at h4
        exact absurd h4 (gsc_mod o')
  · rw [rg_out] at hg
    rcases hπ : π (.inr (some o)) with ⟨⟨c, a⟩, γ⟩ | o'
    · rw [hπ] at hg
      have := Int.le_of_dvd (by norm_num) (rg_act M (enc (liftC C')) c γ a)
      have := gsc_ge o
      omega
    · rcases o' with _ | o'
      · rw [hπ] at hg
        have := (rg_guard M (enc (liftC C'))).1
        rw [← hg] at this
        exact absurd this (gsc_mod o)
      · rw [hπ, rg_out] at hg
        rw [gsc_injective hg]

end CounterSim
