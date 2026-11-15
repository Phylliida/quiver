import QuiverMutation.Swap
import QuiverMutation.DescentSeed
import QuiverMutation.TheoremB

/-!
# Proposition `anyclass`, relative to a seed order

Proposition `descent` uses a seed order `σ` only through its *transport data*: a matrix `L` with
`Lᵀ U₀ L = U(B, σ)`, whose columns are real roots whose reflections generate `W`. These data are
preserved when the order is rotated (the first vertex `x` moved to the end, which replaces the
companion `X` by `T_xᵀ X T_x` with `T_x e_u = s_{e_x}(e_u)` [FN, Prop 4.4]) and when two adjacent
vertices not joined by an arrow are exchanged. So every order obtained from a seed order by such
moves has transport data, and Proposition `descent` applies to it: for generic `s` the descent
terminates obtuse, never stuck. By [FN, Thm 2.14] and Theorem P these orders form the class of the
seed order in `Λ(B)` (not formalized).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-- Transport data for the companion `U` in the frame of `B`. -/
def IsTransport (B U L : Mat n) : Prop :=
  Lᵀ * companion B * L = U ∧ (∀ a, IsRealRoot (cartan B) (L *ᵥ simple a)) ∧
    ∀ k, IsWgen (cartan B) (fun a => L *ᵥ simple a) (reflMat (cartan B) (simple k))

lemma IsWgen.of_gens {S : Mat n} {gs gs' : Fin n → Vec n}
    (h : ∀ b, IsWgen S gs' (reflMat S (gs b))) {M : Mat n} (hM : IsWgen S gs M) : IsWgen S gs' M := by
  induction hM with
  | one => exact IsWgen.one
  | mul i _ ih => exact (h i).comp ih

lemma bil_simple_add (U : Mat n) (p q z : Fin n) (c d : ℤ) :
    bil U (simple p + c • simple z) (simple q + d • simple z) =
      U p q + d * U p z + c * U z q + c * d * U z z := by
  have h : ∀ x y : Fin n, bil U (simple x) (simple y) = U x y := by
    intro x y; simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
  simp only [bil, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  simp only [bil] at h
  rw [h, h, h, h]; ring

/-- **The rotation identity** [FN, Prop 4.4]: moving the first vertex to the end conjugates the
companion by `T`, `T e_u = e_u + c_{0u} e_0`. -/
theorem rot_gram {m : ℕ} {C : Mat (m + 1)} (hC : IsSkew C) :
    (colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0)ᵀ *
      companion C * (colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0) =
      companion (relabel (finRotate (m + 1)) C) := by
  set r := finRotate (m + 1)
  have hC0 : C 0 0 = 0 := by have := hC 0 0; omega
  have hr0 : ∀ a, r a = 0 ↔ a = Fin.last m := by
    intro a; constructor
    · intro h; by_contra hne
      have := coe_finRotate_of_ne_last hne
      rw [h] at this; simp at this
    · rintro rfl; exact finRotate_last
  have hrv : ∀ a, a ≠ Fin.last m → (r a).val = a.val + 1 := fun a h => coe_finRotate_of_ne_last h
  have U00 : companion C 0 0 = 1 := by simp [companion]
  have Up0 : ∀ p : Fin (m + 1), p ≠ 0 → companion C p 0 = 0 := fun p hp => by
    simp [companion, hp, Fin.not_lt_zero]
  have U0q : ∀ q : Fin (m + 1), q ≠ 0 → companion C 0 q = -C 0 q := fun q hq => by
    simp [companion, Ne.symm hq, Fin.pos_of_ne_zero hq]
  ext a b
  rw [transpose_colMat_mul_mul_apply, bil_simple_add]
  have hRHS : companion (relabel r C) a b =
      if a = b then 1 else if a < b then -C (r a) (r b) else 0 := by
    simp only [companion, relabel_apply]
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
    have hsk := hC (r a) 0
    rw [hrb, hC0, U00, Up0 _ hra, if_neg hne, if_pos hab, hsk]; ring
  · have hra : r a ≠ 0 := fun h => ha ((hr0 a).1 h)
    have hrb : r b ≠ 0 := fun h => hb ((hr0 b).1 h)
    have hlt : r a < r b ↔ a < b := by
      rw [Fin.lt_def, Fin.lt_def, hrv a ha, hrv b hb]; omega
    have heq : r a = r b ↔ a = b := r.injective.eq_iff
    rw [U00, Up0 _ hra, U0q _ hrb]
    have hUpq : companion C (r a) (r b) =
        if a = b then 1 else if a < b then -C (r a) (r b) else 0 := by
      simp only [companion]
      by_cases hab : a = b
      · rw [if_pos (heq.2 hab), if_pos hab]
      · rw [if_neg (fun h => hab (heq.1 h)), if_neg hab]
        by_cases hlt' : a < b
        · rw [if_pos (hlt.2 hlt'), if_pos hlt']
        · rw [if_neg (fun h => hlt' (hlt.1 h)), if_neg hlt']
    rw [hUpq]; ring

/-- Transport data survive a rotation of the order. -/
theorem IsTransport.rotate {m : ℕ} {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    {C L : Mat (m + 1)} (hC : IsSkew C) (h : IsTransport B (companion C) L) :
    IsTransport B (companion (relabel (finRotate (m + 1)) C))
      (L * colMat fun a => simple (finRotate (m + 1) a) + C 0 (finRotate (m + 1) a) • simple 0) := by
  obtain ⟨hgram, hroots, hgen⟩ := h
  have hS := isCartanLike_cartan hskew
  set r := finRotate (m + 1)
  set V := colMat fun a => simple (r a) + C 0 (r a) • simple 0
  have hiso : Lᵀ * cartan B * L = companion C + (companion C)ᵀ := by
    rw [cartan_eq_companion_add hskew hup, Matrix.mul_add, Matrix.add_mul, hgram]
    congr 1; rw [← hgram]; simp [transpose_mul, Matrix.mul_assoc]
  set x := L *ᵥ simple 0
  have hcol : ∀ a, (L * V) *ᵥ simple a = L *ᵥ simple (r a) + C 0 (r a) • x := by
    intro a
    rw [← mulVec_mulVec, colMat_mulVec_simple, mulVec_add, mulVec_smul]
  -- `L(e_p + c_{0p} e_0) = s_x(L e_p)` for `p ≠ 0`, and `= x` for `p = 0`
  have hbil : ∀ p, p ≠ 0 → bil (cartan B) x (L *ᵥ simple p) = -C 0 p := by
    intro p hp
    rw [bil_mulVec_mulVec, hiso]
    simp [bil, simple, mulVec, dotProduct, Pi.single_apply, companion, transpose_apply, hp,
      Ne.symm hp, Fin.pos_of_ne_zero hp, not_lt.2 (Fin.zero_le p)]
    all_goals rw [if_neg (Ne.symm hp), if_pos (Fin.pos_of_ne_zero hp)]
  have hrefl : ∀ p, p ≠ 0 → L *ᵥ simple p + C 0 p • x = reflMat (cartan B) x *ᵥ (L *ᵥ simple p) := by
    intro p hp
    rw [reflMat_mulVec, hbil p hp]; ext; simp
  have hC0 : C 0 0 = 0 := by have := hC 0 0; omega
  have hx : IsRealRoot (cartan B) x := hroots 0
  refine ⟨?_, fun a => ?_, fun k => ?_⟩
  · calc (L * V)ᵀ * companion B * (L * V) = Vᵀ * (Lᵀ * companion B * L) * V := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Vᵀ * companion C * V := by rw [hgram]
      _ = _ := rot_gram hC
  · rw [hcol]
    by_cases hp : r a = 0
    · rw [hp, hC0, zero_smul, add_zero]; exact hx
    · rw [hrefl _ hp]; exact (hx.reflMat_isW hS).isRealRoot (hroots _)
  · set gs' : Fin (m + 1) → Vec (m + 1) := fun a => L *ᵥ simple (r a) + C 0 (r a) • x
    have hfun : (fun a => (L * V) *ᵥ simple a) = gs' := funext hcol
    rw [hfun]
    refine IsWgen.of_gens (fun b => ?_) (hgen k)
    obtain ⟨a, rfl⟩ := r.surjective b
    obtain ⟨a0, ha0⟩ := r.surjective 0
    have hgx : IsWgen (cartan B) gs' (reflMat (cartan B) x) := by
      have := IsWgen.gen (S := cartan B) (gs := gs') a0
      have e : gs' a0 = x := by simp only [gs', ha0, hC0, zero_smul, add_zero]; rfl
      rwa [e] at this
    by_cases hp : r a = 0
    · rw [hp]; exact hgx
    · have hga : IsWgen (cartan B) gs'
          (reflMat (cartan B) (reflMat (cartan B) x *ᵥ (L *ᵥ simple (r a)))) := by
        have := IsWgen.gen (S := cartan B) (gs := gs') a
        have e : gs' a = reflMat (cartan B) x *ᵥ (L *ᵥ simple (r a)) := hrefl _ hp
        rwa [e] at this
      have hxx : reflMat (cartan B) x * reflMat (cartan B) x = 1 := reflMat_mul_self (hx.bil_self hS)
      have hconj : reflMat (cartan B) (reflMat (cartan B) x *ᵥ (L *ᵥ simple (r a))) =
          reflMat (cartan B) x * reflMat (cartan B) (L *ᵥ simple (r a)) * reflMat (cartan B) x :=
        reflMat_mulVec_conj hS (hx.reflMat_isW hS) hxx hxx _
      have : reflMat (cartan B) (L *ᵥ simple (r a)) = reflMat (cartan B) x *
          reflMat (cartan B) (reflMat (cartan B) x *ᵥ (L *ᵥ simple (r a))) * reflMat (cartan B) x := by
        rw [hconj]; simp only [Matrix.mul_assoc]; rw [hxx, Matrix.mul_one, ← Matrix.mul_assoc, hxx,
          Matrix.one_mul]
      rw [this]
      exact (hgx.comp hga).comp hgx

/-- Transport data survive the exchange of adjacent positions not joined by an arrow. -/
theorem IsTransport.swap {B C L : Mat n} (hC : IsSkew C) (h : IsTransport B (companion C) L)
    {a b : Fin n} (hab : b.val = a.val + 1) (h0 : C a b = 0) :
    IsTransport B (companion (relabel (Equiv.swap a b) C))
      (L * colMat fun c => simple (Equiv.swap a b c)) := by
  obtain ⟨hgram, hroots, hgen⟩ := h
  set sw := Equiv.swap a b
  set P := colMat fun c => simple (sw c)
  have hab' : a ≠ b := fun h => by rw [h] at hab; omega
  have hlt : a < b := by rw [Fin.lt_def]; omega
  have h0' : C b a = 0 := by rw [hC, h0, neg_zero]
  have hP : ∀ c, (L * P) *ᵥ simple c = L *ᵥ simple (sw c) := by
    intro c; rw [← mulVec_mulVec, colMat_mulVec_simple]
  have hcomp : ∀ x y, companion (relabel sw C) x y = companion C (sw x) (sw y) := by
    intro x y
    simp only [companion, relabel_apply]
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
  · calc (L * P)ᵀ * companion B * (L * P) = Pᵀ * (Lᵀ * companion B * L) * P := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * companion C * P := by rw [hgram]
      _ = _ := by
          ext x y
          rw [transpose_colMat_mul_mul_apply, hcomp]
          simp [bil, simple, mulVec, dotProduct, Pi.single_apply]
  · have hfun : (fun c => (L * P) *ᵥ simple c) = fun c => L *ᵥ simple (sw c) := funext hP
    rw [hfun]
    refine IsWgen.of_gens (fun c => ?_) (hgen k)
    have := IsWgen.gen (S := cartan B) (gs := fun c => L *ᵥ simple (sw c)) (sw c)
    simp only [sw, Equiv.swap_apply_self] at this
    exact this

/-- Moves between linear orders (as position-indexed quivers): rotation, and exchange of adjacent
positions not joined by an arrow. -/
inductive OrderMove {m : ℕ} : Mat (m + 1) → Mat (m + 1) → Prop
  | rotate (C : Mat (m + 1)) : OrderMove C (relabel (finRotate (m + 1)) C)
  | swap (C : Mat (m + 1)) (a b : Fin (m + 1)) (hab : b.val = a.val + 1) (h0 : C a b = 0) :
      OrderMove C (relabel (Equiv.swap a b) C)

/-- Transport data survive any sequence of order moves. -/
theorem transport_of_moves {m : ℕ} {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    {C C' L : Mat (m + 1)} (hC : IsSkew C) (h : IsTransport B (companion C) L)
    (hm : Relation.ReflTransGen OrderMove C C') : ∃ L', IsTransport B (companion C') L' := by
  induction hm with
  | refl => exact ⟨L, h⟩
  | tail hab hbc ih =>
    obtain ⟨L1, h1⟩ := ih
    rename_i X Y
    have hX : IsSkew X := by
      clear h1 hbc
      induction hab with
      | refl => exact hC
      | tail _ hmv ihX =>
        cases hmv with
        | rotate => exact fun i j => ihX _ _
        | swap => exact fun i j => ihX _ _
    cases hbc with
    | rotate => exact ⟨_, h1.rotate hskew hup hX⟩
    | swap a b hab' h0 => exact ⟨_, h1.swap hX hab' h0⟩

/-- Seed orders have transport data (Proposition `seedorder`). -/
theorem isTransport_seedOrder {B0 : Mat n} (hskew : IsSkew B0) (hup : UpperLabelled B0)
    (ks : List (Fin n)) : ∃ σ : Equiv.Perm (Fin n), IsTransport B0
      (companionAt (seedOf B0 ks).B σ) (colMat fun a => (seedOf B0 ks).cvec (σ a)) := by
  obtain ⟨σ, hgram0, -, hgen0, -, hroot0⟩ := seedOrder hskew hup ks
  refine ⟨σ, ?_, fun a => ?_, fun k => ?_⟩
  · ext a b; rw [transpose_colMat_mul_mul_apply]; exact hgram0 a b
  · rw [colMat_mulVec_simple]; exact hroot0 a
  · obtain ⟨l, hl⟩ := hgen0 k
    rw [hl]
    have : (fun a => (colMat fun a => (seedOf B0 ks).cvec (σ a)) *ᵥ simple a) =
        fun a => (seedOf B0 ks).cvec (σ a) := funext fun a => colMat_mulVec_simple _ a
    rw [this]; exact isWgen_of_list l

namespace DerivedModel

variable {m : ℕ} {B : Mat (m + 1)} (D : DerivedModel B)

/-- **Proposition `anyclass`** (relative to a seed order): every order reached from a seed order by
rotations and exchanges of unjoined adjacent vertices has transport data, so the descent there
never runs forever for generic `u` (and ends at a slice chamber, Proposition `descent`). -/
theorem anyclass [D.Extra] (hskew : IsSkew B) (hup : UpperLabelled B) (hconn : IsConnected B)
    (hwild : IsWild B) (sd : SpectralData B) (i0 : Fin (m + 1)) (ks : List (Fin (m + 1))) :
    ∃ σ : Equiv.Perm (Fin (m + 1)), ∀ C' : Mat (m + 1),
      Relation.ReflTransGen OrderMove (relabel σ (seedOf B ks).B) C' →
      ∃ L' : Mat (m + 1), IsTransport B (companion C') L' ∧
        ∀ (ψ : Fin (m + 1) → ℝ) (η u : ℝ), 0 < η → 0 < u → (∀ x, D.uT sd x ≠ u) →
          (∀ v : Vec (m + 1), ev ψ v = η * ev (phiU sd u) (L' *ᵥ v)) →
          ∀ chain : ℕ → (Fin (m + 1) → Vec (m + 1)), chain 0 = (fun a => normPos ψ (simple a)) →
            ¬ ∀ k, DStep (companion C' + (companion C')ᵀ) ψ (chain k) (chain (k + 1)) := by
  obtain ⟨σ, hσ⟩ := isTransport_seedOrder hskew hup ks
  refine ⟨σ, fun C' hm => ?_⟩
  have hC : IsSkew (relabel σ (seedOf B ks).B) := fun i j => by
    simp only [relabel_apply, seedOf_B]; exact (mutateSeq_isSkew ks hskew) (σ i) (σ j)
  obtain ⟨L', hL'⟩ := transport_of_moves hskew hup hC hσ hm
  refine ⟨L', hL', fun ψ η u hη hu hgen hψ => ?_⟩
  obtain ⟨hgram, hroots, hgenL⟩ := hL'
  exact (D.prop_descent hskew hup hconn hwild sd i0 hgram (companion_isUnitri _) hroots hgenL
    hη hu hgen hψ).1

end DerivedModel

end QuiverMutation
