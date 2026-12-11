import QuiverMutation.SkewSel.DualFormS
import QuiverMutation.SkewSel.OrderS

/-! # Transport of a species frame along order moves -/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n}

/-- A frame realizes the Euler Gram matrix, consists of real roots, and generates the Weyl group. -/
def IsTransportS (d : Fin n → ℤ) (B U L : Mat n) : Prop :=
  Lᵀ * companionS d B * L = U ∧ (∀ a, IsRealRoot (cartan B) (L *ᵥ simple a)) ∧
    ∀ k, IsWgenS d B (fun a => L *ᵥ simple a) (rS B k)

/-- **The rotation identity** [FN, Prop 4.4]: moving the first vertex to the end conjugates the
companion by `T`, `T e_u = e_u + c_{0u} e_0`. -/
theorem rot_gramS {m : ℕ} {C : Mat (m + 1)} {e : Fin (m + 1) → ℤ} (hC : IsSymz e C) :
    (colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0)ᵀ *
      companionS e C * (colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0) =
      companionS (e ∘ finRotate (m + 1)) (relabel (finRotate (m + 1)) C) := by
  set r := finRotate (m + 1)
  have hC0 : C 0 0 = 0 := hC.diag 0
  have hr0 : ∀ a, r a = 0 ↔ a = Fin.last m := by
    intro a; constructor
    · intro h; by_contra hne
      have := coe_finRotate_of_ne_last hne
      rw [h] at this; simp at this
    · rintro rfl; exact finRotate_last
  have hrv : ∀ a, a ≠ Fin.last m → (r a).val = a.val + 1 := fun a h => coe_finRotate_of_ne_last h
  have U00 : companionS e C 0 0 = e 0 := by simp [companionS]
  have Up0 : ∀ p : Fin (m + 1), p ≠ 0 → companionS e C p 0 = 0 := fun p hp => by
    simp [companionS, hp, Fin.not_lt_zero]
  have U0q : ∀ q : Fin (m + 1), q ≠ 0 → companionS e C 0 q = -(e 0 * C 0 q) := fun q hq => by
    simp [companionS, Ne.symm hq, Fin.pos_of_ne_zero hq]
  ext a b
  rw [transpose_colMat_mul_mul_apply, bil_simple_add]
  have hRHS : companionS (e ∘ r) (relabel r C) a b =
      if a = b then e (r a) else if a < b then -(e (r a) * C (r a) (r b)) else 0 := by
    simp only [companionS, relabel_apply, Function.comp_apply]
  rw [hRHS]
  by_cases ha : a = Fin.last m <;> by_cases hb : b = Fin.last m
  · have hra : r a = 0 := (hr0 a).2 ha
    have hrb : r b = 0 := (hr0 b).2 hb
    rw [hra, hrb, hC0, U00, if_pos (ha.trans hb.symm)]; ring
  · have hra : r a = 0 := (hr0 a).2 ha
    have hrb : r b ≠ 0 := fun h => hb ((hr0 b).1 h)
    have hab : ¬ a < b := by
      rw [ha, Fin.lt_def]; have := b.2; simp only [Fin.val_last]; omega
    have hne : a ≠ b := fun h => hb (h ▸ ha)
    rw [hra, hC0, U00, U0q _ hrb, if_neg hne, if_neg hab]; ring
  · have hrb : r b = 0 := (hr0 b).2 hb
    have hra : r a ≠ 0 := fun h => ha ((hr0 a).1 h)
    have hab : a < b := by
      rw [hb, Fin.lt_def]; have := a.2; have := Fin.val_ne_of_ne ha
      simp only [Fin.val_last] at *; omega
    have hne : a ≠ b := ne_of_lt hab
    have hsk := hC.2 (r a) 0
    rw [hrb, hC0, U00, Up0 _ hra, if_neg hne, if_pos hab, hsk]; ring
  · have hra : r a ≠ 0 := fun h => ha ((hr0 a).1 h)
    have hrb : r b ≠ 0 := fun h => hb ((hr0 b).1 h)
    have hlt : r a < r b ↔ a < b := by
      rw [Fin.lt_def, Fin.lt_def, hrv a ha, hrv b hb]; omega
    have heq : r a = r b ↔ a = b := r.injective.eq_iff
    rw [U00, Up0 _ hra, U0q _ hrb]
    have hUpq : companionS e C (r a) (r b) =
        if a = b then e (r a) else if a < b then -(e (r a) * C (r a) (r b)) else 0 := by
      simp only [companionS]
      by_cases hab : a = b
      · rw [if_pos (heq.2 hab), if_pos hab]
      · rw [if_neg (fun h => hab (heq.1 h)), if_neg hab]
        by_cases hlt' : a < b
        · rw [if_pos (hlt.2 hlt'), if_pos hlt']
        · rw [if_neg (fun h => hlt' (hlt.1 h)), if_neg hlt']
    rw [hUpq]; ring

/-- Transport data survive a rotation of the order. -/
theorem IsTransportS.rotate {m : ℕ} {B : Mat (m + 1)} {d : Fin (m + 1) → ℤ}
    (hB : IsSymz d B) (hup : UpperLabelled B) {e : Fin (m + 1) → ℤ}
    {C L : Mat (m + 1)} (hC : IsSymz e C) (h : IsTransportS d B (companionS e C) L) :
    IsTransportS d B (companionS (e ∘ finRotate (m + 1)) (relabel (finRotate (m + 1)) C))
      (L * colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0) := by
  obtain ⟨hgram, hroots, hgen⟩ := h
  let r := finRotate (m + 1)
  let V := colMat fun a => simple (r a) + C 0 (r a) • simple 0
  let x := L *ᵥ simple 0
  have hw (p q : Fin (m + 1)) :
      bil (companionS d B) (L *ᵥ simple p) (L *ᵥ simple q) = companionS e C p q := by
    rw [bil_mulVec_mulVec, hgram, Skew.bil_simple_simple]
  have hlen : rootLen d B x = e 0 := by
    change rootLen d B (L *ᵥ simple 0) = e 0
    rw [rootLen, bil_symz_addS hB hup, hw, companionS_diag]
    omega
  have hcol (a : Fin (m + 1)) : (L * V) *ᵥ simple a = L *ᵥ simple (r a) + C 0 (r a) • x := by
    rw [← mulVec_mulVec, colMat_mulVec_simple, mulVec_add, mulVec_smul]
  have hrefl (p : Fin (m + 1)) (hp : p ≠ 0) :
      L *ᵥ simple p + C 0 p • x = reflMatS d B x *ᵥ (L *ᵥ simple p) := by
    have hbil : bil (symz d B) x (L *ᵥ simple p) = -(e 0 * C 0 p) := by
      change bil (symz d B) (L *ᵥ simple 0) (L *ᵥ simple p) = _
      rw [bil_symz_addS hB hup, hw, hw, companionS_lower e C p 0 (Fin.pos_of_ne_zero hp), add_zero]
      simp [companionS, Ne.symm hp, Fin.pos_of_ne_zero hp]
    rw [reflMatS_mulVec hB (hroots 0), hbil, hlen, ← mul_neg,
      Int.mul_ediv_cancel_left _ (hC.pos 0).ne', neg_smul, sub_neg_eq_add]
  have hx : IsRealRoot (cartan B) x := hroots 0
  refine ⟨?_, fun a => ?_, fun k => ?_⟩
  · calc
      (L * V)ᵀ * companionS d B * (L * V) = Vᵀ * (Lᵀ * companionS d B * L) * V := by
        simp only [transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * companionS e C * V := by rw [hgram]
      _ = _ := rot_gramS hC
  · rw [hcol]
    by_cases hp : r a = 0
    · rw [hp, hC.diag, zero_smul, add_zero]
      exact hx
    · rw [hrefl _ hp]
      exact realRoot_reflMatS hB hx (hroots _)
  · let gs' := fun a => (L * V) *ᵥ simple a
    refine (hgen k).mono (gs' := gs') (fun p => ?_)
    obtain ⟨a, rfl⟩ := r.surjective p
    obtain ⟨a0, ha0⟩ := r.surjective 0
    have hgx : IsWgenS d B gs' (reflMatS d B x) := by
      have he : gs' a0 = x := by
        rw [show gs' a0 = _ from hcol a0, ha0, hC.diag, zero_smul, add_zero]
      simpa only [he] using IsWgenS.gen (gs := gs') (d := d) (B := B) a0
    by_cases hp : r a = 0
    · rw [hp]
      exact hgx
    · have hrefl' : gs' a = reflMatS d B x *ᵥ (L *ᵥ simple (r a)) := (hcol a).trans (hrefl _ hp)
      have hga := IsWgenS.gen (gs := gs') (d := d) (B := B) a
      rw [hrefl', Skew.reflMatS_conj hB hx (hroots _)] at hga
      have hg := ((hgx.comp hga).comp hgx)
      have hsq := Skew.reflMatS_mul_self hB hx
      simp only [Matrix.mul_assoc, hsq, Matrix.mul_one] at hg
      rwa [← Matrix.mul_assoc, hsq, Matrix.one_mul] at hg

/-- Transport data survive the exchange of adjacent positions not joined by an arrow. -/
theorem IsTransportS.swap {B C L : Mat n} {e : Fin n → ℤ} (hC : IsSymz e C)
    (h : IsTransportS d B (companionS e C) L)
    {a b : Fin n} (hab : b.val = a.val + 1) (h0 : C a b = 0) :
    IsTransportS d B (companionS (e ∘ Equiv.swap a b) (relabel (Equiv.swap a b) C))
      (L * colMat fun c => simple (Equiv.swap a b c)) := by
  obtain ⟨hgram, hroots, hgen⟩ := h
  set sw := Equiv.swap a b
  set P := colMat fun c => simple (sw c)
  have hab' : a ≠ b := fun h => by rw [h] at hab; omega
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have h0' : C b a = 0 := by
    have he := hC.2 b a
    rw [h0, mul_zero, neg_zero] at he
    exact (mul_eq_zero.1 he).resolve_left (hC.pos b).ne' 
  have hP : ∀ c, (L * P) *ᵥ simple c = L *ᵥ simple (sw c) := by
    intro c; rw [← mulVec_mulVec, colMat_mulVec_simple]
  have hcomp : ∀ x y, companionS (e ∘ sw) (relabel sw C) x y = companionS e C (sw x) (sw y) := by
    intro x y
    simp only [companionS, relabel_apply, Function.comp_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    have hsxy : sw x ≠ sw y := fun h => hxy (sw.injective h)
    simp only [if_neg hxy, if_neg hsxy]
    by_cases hpair : (x = a ∧ y = b) ∨ (x = b ∧ y = a)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h0']
      · simp [sw, Equiv.swap_apply_left, Equiv.swap_apply_right, h0, h0']
    push Not at hpair
    have hiff := swap_lt_iff hab (fun h => hpair.1 h.1 h.2) (fun h => hpair.2 h.1 h.2)
    by_cases hlt' : x < y
    · rw [if_pos hlt', if_pos (hiff.2 hlt')]
    · rw [if_neg hlt', if_neg (fun h => hlt' (hiff.1 h))]
  refine ⟨?_, fun c => by rw [hP]; exact hroots _, fun k => ?_⟩
  · calc (L * P)ᵀ * companionS d B * (L * P) = Pᵀ * (Lᵀ * companionS d B * L) * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * companionS e C * P := by rw [hgram]
      _ = _ := by
          ext x y
          rw [transpose_colMat_mul_mul_apply, hcomp]
          simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
  · have hfun : (fun c => (L * P) *ᵥ simple c) = fun c => L *ᵥ simple (sw c) := funext hP
    rw [hfun]
    apply (hgen k).mono
    intro c
    have hg := IsWgenS.gen (d := d) (B := B) (gs := fun a => L *ᵥ simple (sw a)) (sw c)
    simpa only [sw, Equiv.swap_apply_self] using hg

/-- Frame transport along order moves tracks the permuted vertex weights. -/
theorem transport_of_movesS {m : ℕ} {B0 B' : Mat (m + 1)} {d0 d' : Fin (m + 1) → ℤ}
    (hB0 : IsSymz d0 B0) (hup : UpperLabelled B0) (hB' : IsSymz d' B') {o o' : Equiv.Perm (Fin (m + 1))}
    {L : Mat (m + 1)} (hL : IsTransportS d0 B0 (companionAtS d' B' o) L)
    (hm : Relation.ReflTransGen (OMove B') o o') :
    ∃ L', IsTransportS d0 B0 (companionAtS d' B' o') L' := by
  induction hm with
  | refl => exact ⟨L, hL⟩
  | @tail p q _ hmove ih =>
    obtain ⟨L₁, hL₁⟩ := ih
    have hQ := isSymz_relabel hB' p
    rcases hmove with hrot | ⟨a, b, hb, hzero, hswap⟩
    · subst q
      refine ⟨L₁ * colMat (fun a => simple (finRotate (m + 1) a) +
        relabel p B' 0 (finRotate (m + 1) a) • simple 0), ?_⟩
      simpa only [companionAtS, rotO, relabel_relabel, Function.comp_assoc] using hL₁.rotate hB0 hup hQ
    · subst q
      refine ⟨L₁ * colMat (fun c => simple (Equiv.swap a b c)), ?_⟩
      simpa only [companionAtS, swapO, relabel_relabel, Function.comp_assoc] using hL₁.swap hQ hb hzero

end QuiverMutation.SkewSel
