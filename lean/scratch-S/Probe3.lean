import QuiverMutation.Tang.Gadget

namespace Tang
open QuiverMutation Matrix
variable {K R : Type*} [DecidableEq K] [DecidableEq R]

/-- (A) Marker–marker entries are unchanged by a pair move. -/
theorem mm_pairMove {E : Matrix K K ℤ} (hE : ∀ s t, E t s = -E s t)
    {B : Matrix (I6 K R) (I6 K R) ℤ} {σ : Equiv.Perm (Kp K)} {d : R → K → ℤ}
    (hB : GIsSkew B) (h : Shape E B σ d) (s s₁ s₂ : K) :
    gmutate (kp (σ.symm (s, true))) (gmutate (kp (σ.symm (s, false))) B) (mk s₁) (mk s₂) =
      B (mk s₁) (mk s₂) := by
  have hEss : E s s = 0 := by have := hE s s; omega
  have hkj : (kp (σ.symm (s, false)) : I6 K R) ≠ kp (σ.symm (s, true)) := by simp
  have h1 : B (kp (σ.symm (s, false))) (kp (σ.symm (s, true))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  have h2 : B (kp (σ.symm (s, true))) (kp (σ.symm (s, false))) = 0 := by
    rw [h.kk]; simp [B0_diag hEss]
  have hm : ∀ (s' : K) (e : Bool), B (mk s') (kp (σ.symm (s, e))) = if s = s' then 4 * sgn e else 0 := by
    intro s' e; rw [h.mark]; simp [mkRow]
  have hm' : ∀ (s' : K) (e : Bool), B (kp (σ.symm (s, e))) (mk s') = -(if s = s' then 4 * sgn e else 0) := by
    intro s' e; rw [hB, hm]
  rw [gmutate_pair_off hkj h1 h2 (by simp) (by simp), if_neg (by simp), hm, hm', hm, hm']
  by_cases ha : s = s₁ <;> by_cases hb : s = s₂
  · subst ha; subst hb; norm_num [corr, pos, sgn]
  · rw [if_pos ha, if_neg hb, if_pos ha, if_neg hb]; simp [corr_zero_right]
  · rw [if_neg ha, if_neg ha]; simp [corr_zero_left]
  · rw [if_neg ha, if_neg ha]; simp [corr_zero_left]

/-! Slim index types and the embedding into `I6`. -/
abbrev GadS (P : Type*) := P × Fin 4
abbrev ActS (K P : Type*) := Kp K ⊕ GadS P
abbrev I6S (K R P : Type*) := ActS K P ⊕ Fr K R

structure SlimData (K R P : Type*) where
  ends : P → Fr K R × Fr K R
  inj : Function.Injective ends
  ne : ∀ p, (ends p).1 ≠ (ends p).2
  cover : ∀ f g : Fr K R, f ≠ g → (∃ s, f = Sum.inl s) → (∃ s', g = Sum.inl s') → False ∨ True

def embSFun {P : Type*} (S : SlimData K R P) : I6S K R P → I6 K R
  | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
  | Sum.inl (Sum.inr q) => Sum.inl (Sum.inr (S.ends q.1, q.2))
  | Sum.inr f => Sum.inr f

def embS {P : Type*} (S : SlimData K R P) : I6S K R P ↪ I6 K R :=
  ⟨embSFun S, by
    rintro ((a | ⟨p, i⟩) | f) ((b | ⟨p', i'⟩) | f') h <;> simp [embSFun] at h ⊢
    · exact h
    · obtain ⟨h1, h2⟩ := h; exact ⟨S.inj h1, h2⟩
    · exact h⟩

def M6S {P : Type*} (S : SlimData K R P) (E : Matrix K K ℤ) (d : R → K → ℤ) :
    Matrix (I6S K R P) (I6S K R P) ℤ := (M6 E d).submatrix (embS S) (embS S)

end Tang
