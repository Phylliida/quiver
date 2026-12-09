import QuiverMutation.FeST.Razval

/-!
# Gluing along a separator of size one or two (SURF5; replaces [FeST, Prop 4.5] "razval2")

`V = K ⊔ C ⊔ R` with no arrows between `K` and `R`; `a ∈ K`, `d ∈ R`; every `S ∖ u` is block-decomposable.
`Φ` = a fibre system of `S ∖ d`, `Ψ` = one of `S ∖ a`.  The triangles of `Φ` meeting `K` together with the
triangles of `Ψ` meeting `R` form a fibre system of `S` (`GlueData.glue_mat`), provided

* (`X1`, `X2`) no "crossing" triangles: by `FibSys.crossing_nbrs`, two non-adjacent vertices of one triangle have the
  same neighbours outside themselves (`SameNb`), so it suffices that no `u ∈ K`, `w ∈ R ∖ d` have the same
  neighbourhood in `S ∖ d` (and similarly for `K ∖ a`, `R` in `S ∖ a`);
* (`C1`) every separator vertex has a neighbour in `R ∖ d` and one in `K ∖ a`;
* (`C2`, only for `C = {b₁, b₂}`, `b₁ ≁ b₂`) the "through" pattern `Thr` does not occur on both sides.

`glue1` (`|C| = 1`) generalizes [FeST, Prop 4.4]; `glue2` (`|C| = 2`) is our replacement for [FeST, Prop 4.5].
-/

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

/-- `u` and `w` have the same neighbours outside `{u, w, e}`. -/
def SameNb (S : Matrix V V ℤ) (e u w : V) : Prop :=
  ∀ z, z ≠ u → z ≠ w → z ≠ e → (S u z ≠ 0 ↔ S w z ≠ 0)

/-- `b₁, b₂` have the same nonempty set of neighbours in `X`, all oriented as `z → b₁`, `b₂ → z` (or all
reversed). -/
def Thr (S : Matrix V V ℤ) (b1 b2 : V) (X : V → Prop) : Prop :=
  (∃ z, X z ∧ S z b1 ≠ 0) ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z, X z → S z b1 = S b2 z ∧ (S z b1 = 0 ∨ S z b1 = ε)

namespace FibSys

variable (Φ : FibSys V)

lemma contrib_eval {s : Φ.J} {a b : V} {i k : Fin 3} (ha : a ∈ Φ.F s i) (hb : b ∈ Φ.F s k) :
    Φ.contrib s a b = if k = i + 1 then 1 else if i = k + 1 then -1 else 0 := by
  unfold contrib
  simp only [Fin.sum_univ_three]
  unfold ind01
  simp only [Φ.mem_iff_of_singleton ha, Φ.mem_iff_of_singleton hb]
  fin_cases i <;> fin_cases k <;> simp <;> decide

lemma contrib_skew (s : Φ.J) (a b : V) : Φ.contrib s b a = -Φ.contrib s a b := by
  unfold contrib
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

lemma mem_of_contrib_ne {s : Φ.J} {a b : V} (h : Φ.contrib s a b ≠ 0) :
    ∃ i k, a ∈ Φ.F s i ∧ b ∈ Φ.F s k ∧ i ≠ k := by
  have ha : ∃ i, a ∈ Φ.F s i := by
    by_contra hn; push_neg at hn; exact h (Φ.contrib_of_not_mem hn b)
  have hb : ∃ k, b ∈ Φ.F s k := by
    by_contra hn; push_neg at hn; exact h (Φ.contrib_of_not_mem' hn a)
  obtain ⟨i, hi⟩ := ha
  obtain ⟨k, hk⟩ := hb
  refine ⟨i, k, hi, hk, ?_⟩
  rintro rfl
  rw [Φ.contrib_eval hi hk] at h
  revert h; fin_cases i <;> decide

/-- A vertex in two distinct triangles is in a singleton fibre of each. -/
lemma card_one_of_two {x : V} {r r' : Φ.J} {l l' : Fin 3} (hrr : r ≠ r') (hx : x ∈ Φ.F r l)
    (hx' : x ∈ Φ.F r' l') : Φ.F r l = {x} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (Φ.single r r' l l' x hrr hx hx')
  rw [hy] at hx ⊢; rw [Finset.mem_singleton] at hx; rw [hx]

/-- A row entry is the sum of the contributions of the (at most two) triangles at the vertex. -/
lemma mat_eq_two {x : V} {r r' : Φ.J} (hrr : r ≠ r') (hother : ∀ s, s ≠ r → s ≠ r' → ∀ l, x ∉ Φ.F s l)
    (y : V) : Φ.mat x y = Φ.contrib r x y + Φ.contrib r' x y := by
  rw [mat_eq_sum]
  exact Fintype.sum_eq_add r r' hrr (fun s hs => Φ.contrib_of_not_mem (hother s hs.1 hs.2) y)

end FibSys

section glue

variable [Fintype V]

/-- The non-crossing conditions of a gluing, from `SameNb`. -/
lemma noncross {S : Matrix V V ℤ} (Φ : FibSys V) (d : V) (hΦ : ∀ u v, u ≠ d → v ≠ d → Φ.mat u v = S u v)
    (hΦd : ∀ j i, d ∉ Φ.F j i) (A D : V → Prop) (hdisj : ∀ x, A x → ¬ D x)
    (hAD : ∀ x y, A x → D y → S x y = 0)
    (X : ∀ u w, A u → D w → u ≠ d → w ≠ d → ¬ SameNb S d u w) :
    ∀ j, Φ.Meets A j → ¬ Φ.Meets D j := by
  rintro j ⟨i, u, hu, huA⟩ ⟨i', w, hw, hwD⟩
  have hud : u ≠ d := fun h => hΦd j i (h ▸ hu)
  have hwd : w ≠ d := fun h => hΦd j i' (h ▸ hw)
  have huw : u ≠ w := fun h => hdisj u huA (h ▸ hwD)
  have h0 : Φ.mat u w = 0 := by rw [hΦ u w hud hwd]; exact hAD u w huA hwD
  have hn := Φ.crossing_nbrs hu hw huw h0
  refine X u w huA hwD hud hwd fun z hzu hzw hzd => ?_
  rw [← hΦ u z hud hzd, ← hΦ w z hwd hzd]
  exact hn z hzu hzw

/-- The slot condition at a separator vertex, from a neighbour on the other side. -/
lemma slot {S : Matrix V V ℤ} (Φ : FibSys V) (d : V) (hΦ : ∀ u v, u ≠ d → v ≠ d → Φ.mat u v = S u v)
    (A D : V → Prop) (X : ∀ j, Φ.Meets A j → ¬ Φ.Meets D j) {c z : V} (hcd : c ≠ d) (hzd : z ≠ d) (hz : D z)
    (hcz : S c z ≠ 0) :
    ∀ j j' i i', Φ.Meets A j → Φ.Meets A j' → c ∈ Φ.F j i → c ∈ Φ.F j' i' → j = j' ∧ (Φ.F j i).card = 1 := by
  obtain ⟨t, k, k', hct, hzt⟩ := Φ.exists_tri_of_ne (by rw [hΦ c z hcd hzd]; exact hcz)
  exact Φ.one_side hct (fun h => X t h ⟨k', z, hzt, hz⟩)

/-- Shared setup of `glue1` and `glue2`: the glued system exists and is correct up to the `C × C` entries. -/
lemma glue_core {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v)
    (hmin : ∀ u, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val))
    (K R : V → Prop) (hKR : ∀ v, K v → ¬ R v) (hsep : ∀ x y, K x → R y → S x y = 0)
    (a d : V) (ha : K a) (hd : R d)
    (X1 : ∀ u w, K u → R w → w ≠ d → ¬ SameNb S d u w)
    (X2 : ∀ u w, K u → u ≠ a → R w → ¬ SameNb S a u w)
    (C1R : ∀ c, ¬ K c → ¬ R c → ∃ z, R z ∧ z ≠ d ∧ S c z ≠ 0)
    (C1K : ∀ c, ¬ K c → ¬ R c → ∃ z, K z ∧ z ≠ a ∧ S c z ≠ 0)
    (C2 : ∀ (Φ Ψ : FibSys V), (∀ u v, u ≠ d → v ≠ d → Φ.mat u v = S u v) → (∀ j i, d ∉ Φ.F j i) →
      (∀ u v, u ≠ a → v ≠ a → Ψ.mat u v = S u v) → (∀ j i, a ∉ Ψ.F j i) →
      (∀ j, Φ.Meets K j → ¬ Φ.Meets R j) → (∀ j, Ψ.Meets R j → ¬ Ψ.Meets K j) →
      (∀ c, ¬ K c → ¬ R c → ∀ j j' i i', Φ.Meets K j → Φ.Meets K j' → c ∈ Φ.F j i → c ∈ Φ.F j' i' →
        j = j' ∧ (Φ.F j i).card = 1) →
      (∀ c, ¬ K c → ¬ R c → ∀ j j' i i', Ψ.Meets R j → Ψ.Meets R j' → c ∈ Ψ.F j i → c ∈ Ψ.F j' i' →
        j = j' ∧ (Ψ.F j i).card = 1) →
      ∀ c c', ¬ K c → ¬ R c → ¬ K c' → ¬ R c' →
        S c c' = (∑ j : {j : Φ.J // Φ.Meets K j}, Φ.contrib j.1 c c') +
          ∑ j : {j : Ψ.J // Ψ.Meets R j}, Ψ.contrib j.1 c c') :
    Decomposable S := by
  have hda : d ≠ a := fun h => hKR a ha (h ▸ hd)
  obtain ⟨Φ, hΦ, hΦd⟩ := exists_fibSys_off d (hmin d)
  obtain ⟨Ψ, hΨ, hΨa⟩ := exists_fibSys_off a (hmin a)
  have XΦ := noncross Φ d hΦ hΦd K R hKR hsep (fun u w hu hw _ hwd => X1 u w hu hw hwd)
  have XΨ := noncross Ψ a hΨ hΨa R K (fun x hx hk => hKR x hk hx)
    (fun x y hx hy => by rw [hS]; rw [hsep y x hy hx, neg_zero])
    (fun w u hw hu _ hua h => X2 u w hu hua hw fun z hzu hzw hza => (h z hzw hzu hza).symm)
  have C1Φ : ∀ c, ¬ K c → ¬ R c → ∀ j j' i i', Φ.Meets K j → Φ.Meets K j' → c ∈ Φ.F j i →
      c ∈ Φ.F j' i' → j = j' ∧ (Φ.F j i).card = 1 := by
    intro c hcK hcR
    obtain ⟨z, hz, hzd, hcz⟩ := C1R c hcK hcR
    exact slot Φ d hΦ K R XΦ (fun h => hcR (h ▸ hd)) hzd hz hcz
  have C1Ψ : ∀ c, ¬ K c → ¬ R c → ∀ j j' i i', Ψ.Meets R j → Ψ.Meets R j' → c ∈ Ψ.F j i →
      c ∈ Ψ.F j' i' → j = j' ∧ (Ψ.F j i).card = 1 := by
    intro c hcK hcR
    obtain ⟨z, hz, hza, hcz⟩ := C1K c hcK hcR
    exact slot Ψ a hΨ R K XΨ (fun h => hcK (h ▸ ha)) hza hz hcz
  let G : GlueData V :=
    { A := K, D := R, Φ := Φ, Ψ := Ψ, disjAD := hKR, X1 := XΦ, X2 := XΨ, C1Φ := C1Φ, C1Ψ := C1Ψ }
  have hm : G.sys.mat = S :=
    G.glue_mat S hS ha hd hsep hΦ hΦd hΨ hΨa (C2 Φ Ψ hΦ hΦd hΨ hΨa XΦ XΨ C1Φ C1Ψ)
  rw [← hm]; exact FibSys.decomposable _

/-- **Gluing along one vertex** (generalizes [FeST, Prop 4.4]). -/
theorem glue1 {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v)
    (hmin : ∀ u, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val))
    (K R : V → Prop) (b : V) (hcov : ∀ v, K v ∨ R v ∨ v = b) (hKR : ∀ v, K v → ¬ R v)
    (hbK : ¬ K b) (hbR : ¬ R b) (hsep : ∀ x y, K x → R y → S x y = 0)
    (a d : V) (ha : K a) (hd : R d)
    (X1 : ∀ u w, K u → R w → w ≠ d → ¬ SameNb S d u w)
    (X2 : ∀ u w, K u → u ≠ a → R w → ¬ SameNb S a u w)
    (C1R : ∃ z, R z ∧ z ≠ d ∧ S b z ≠ 0) (C1K : ∃ z, K z ∧ z ≠ a ∧ S b z ≠ 0) :
    Decomposable S := by
  have isb : ∀ c, ¬ K c → ¬ R c → c = b := fun c h1 h2 => by
    rcases hcov c with h | h | h; exact absurd h h1; exact absurd h h2; exact h
  have diag : ∀ x, S x x = 0 := fun x => by have := hS x x; omega
  refine glue_core hS hmin K R hKR hsep a d ha hd X1 X2 (fun c h1 h2 => isb c h1 h2 ▸ C1R)
    (fun c h1 h2 => isb c h1 h2 ▸ C1K) ?_
  intro Φ Ψ _ _ _ _ _ _ _ _ c c' h1 h2 h3 h4
  rw [isb c h1 h2, isb c' h3 h4]
  simp only [FibSys.contrib_self, Finset.sum_const_zero, add_zero]
  exact diag b

/-- `Thr` from a triangle in which `b₁, b₂` are singletons and which alone accounts for the entries. -/
lemma thr_of_tri {S : Matrix V V ℤ} (Φ : FibSys V) {t : Φ.J} {b1 b2 : V} {i k : Fin 3} (hik : i ≠ k)
    (hFi : Φ.F t i = {b1}) (hFk : Φ.F t k = {b2}) (X : V → Prop) (hX : ∀ z, X z → z ≠ b1 ∧ z ≠ b2)
    (h1 : ∀ z, X z → S z b1 = Φ.contrib t z b1) (h2 : ∀ z, X z → S b2 z = Φ.contrib t b2 z)
    (hne : ∃ z, X z ∧ S z b1 ≠ 0) : Thr S b1 b2 X := by
  have hi : b1 ∈ Φ.F t i := by rw [hFi]; exact Finset.mem_singleton_self _
  have hk : b2 ∈ Φ.F t k := by rw [hFk]; exact Finset.mem_singleton_self _
  have key : ∀ z, z ≠ b1 → z ≠ b2 → (Φ.contrib t z b1 = Φ.contrib t b2 z) ∧
      (Φ.contrib t z b1 = 0 ∨ Φ.contrib t z b1 = (if k = i + 1 then 1 else -1)) := by
    intro z hz1 hz2
    by_cases hzj : ∃ l, z ∈ Φ.F t l
    · obtain ⟨l, hl⟩ := hzj
      have hli : l ≠ i := by rintro rfl; rw [hFi] at hl; exact hz1 (Finset.mem_singleton.1 hl)
      have hlk : l ≠ k := by rintro rfl; rw [hFk] at hl; exact hz2 (Finset.mem_singleton.1 hl)
      rw [Φ.contrib_eval hl hi, Φ.contrib_eval hk hl]
      revert hli hlk hik; fin_cases i <;> fin_cases k <;> fin_cases l <;> decide
    · push_neg at hzj
      rw [Φ.contrib_of_not_mem hzj, Φ.contrib_of_not_mem' hzj]; simp
  refine ⟨hne, (if k = i + 1 then 1 else -1), by split_ifs <;> simp, fun z hz => ?_⟩
  rw [h1 z hz, h2 z hz]
  exact key z (hX z hz).1 (hX z hz).2

/-- If a triangle of `Φ` meeting `A` contributes to `(b₁, b₂)` (`b₁ ≁ b₂`, each `bᵢ` in at most one `A`-side
triangle, as a singleton, and `b₁` with a neighbour in `D ∖ d`), then `Thr` holds on `A` and on `D ∖ d`. -/
lemma thr_of_side {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) (Φ : FibSys V) (d : V)
    (hΦ : ∀ u v, u ≠ d → v ≠ d → Φ.mat u v = S u v)
    (A D : V → Prop) (hAD : ∀ x, A x → ¬ D x) (X : ∀ j, Φ.Meets A j → ¬ Φ.Meets D j)
    {b1 b2 : V} (hb1A : ¬ A b1) (hb2A : ¬ A b2) (hb1D : ¬ D b1) (hb2D : ¬ D b2) (hb1d : b1 ≠ d)
    (hb2d : b2 ≠ d) (hS0 : S b1 b2 = 0) (hAd : ¬ A d)
    (C1 : ∀ c, c = b1 ∨ c = b2 → ∀ j j' i i', Φ.Meets A j → Φ.Meets A j' → c ∈ Φ.F j i → c ∈ Φ.F j' i' →
        j = j' ∧ (Φ.F j i).card = 1)
    (hDnb : ∃ z, D z ∧ z ≠ d ∧ S b1 z ≠ 0)
    {j : Φ.J} (hj : Φ.Meets A j) (hc : Φ.contrib j b1 b2 ≠ 0) :
    Thr S b1 b2 A ∧ Thr S b1 b2 (fun z => D z ∧ z ≠ d) := by
  obtain ⟨i, k, hi, hk, hik⟩ := Φ.mem_of_contrib_ne hc
  have onlyA : ∀ c, c = b1 ∨ c = b2 → ∀ s l, c ∈ Φ.F s l → Φ.Meets A s → s = j := by
    intro c hc' s l hs hsA
    rcases hc' with rfl | rfl
    · exact (C1 c (Or.inl rfl) s j l i hsA hj hs hi).1
    · exact (C1 c (Or.inr rfl) s j l k hsA hj hs hk).1
  have rowA : ∀ c, c = b1 ∨ c = b2 → ∀ z, A z → S z c = Φ.contrib j z c := by
    intro c hc' z hz
    have hzd : z ≠ d := fun h => hAd (h ▸ hz)
    have hcd : c ≠ d := by rcases hc' with rfl | rfl; exact hb1d; exact hb2d
    rw [← hΦ z c hzd hcd, FibSys.mat_eq_sum]
    refine Finset.sum_eq_single j (fun s _ hsj => ?_) (fun h => absurd (Finset.mem_univ j) h)
    by_cases hzs : ∃ l, z ∈ Φ.F s l
    · obtain ⟨l, hl⟩ := hzs
      by_cases hcs : ∃ l', c ∈ Φ.F s l'
      · obtain ⟨l', hl'⟩ := hcs
        exact absurd (onlyA c hc' s l' hl' ⟨l, z, hl, hz⟩) hsj
      · push_neg at hcs; exact Φ.contrib_of_not_mem' hcs z
    · push_neg at hzs; exact Φ.contrib_of_not_mem hzs c
  have hsi := (C1 b1 (Or.inl rfl) j j i i hj hj hi hi).2
  have hsk := (C1 b2 (Or.inr rfl) j j k k hj hj hk hk).2
  have hFi : Φ.F j i = {b1} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hsi; rw [hy] at hi ⊢; rw [Finset.mem_singleton.1 hi]
  have hFk : Φ.F j k = {b2} := by
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 hsk; rw [hy] at hk ⊢; rw [Finset.mem_singleton.1 hk]
  have hXA : ∀ z, A z → z ≠ b1 ∧ z ≠ b2 := fun z hz => ⟨fun h => hb1A (h ▸ hz), fun h => hb2A (h ▸ hz)⟩
  refine ⟨thr_of_tri Φ hik hFi hFk A hXA (fun z hz => rowA b1 (Or.inl rfl) z hz)
    (fun z hz => by rw [hS z b2, rowA b2 (Or.inr rfl) z hz, Φ.contrib_skew j z b2]) ?_, ?_⟩
  · obtain ⟨l, x0, hl, hx0A⟩ := hj
    refine ⟨x0, hx0A, ?_⟩
    rw [rowA b1 (Or.inl rfl) x0 hx0A]
    have hli : l ≠ i := by rintro rfl; rw [hFi] at hl; exact (hXA x0 hx0A).1 (Finset.mem_singleton.1 hl)
    have hlk : l ≠ k := by rintro rfl; rw [hFk] at hl; exact (hXA x0 hx0A).2 (Finset.mem_singleton.1 hl)
    rw [Φ.contrib_eval hl hi]
    revert hli hlk hik; fin_cases i <;> fin_cases k <;> fin_cases l <;> decide
  -- the cancelling partner `j'`
  have hm0 : Φ.mat b1 b2 = 0 := by rw [hΦ b1 b2 hb1d hb2d]; exact hS0
  obtain ⟨j', hj'j, hc'⟩ : ∃ j', j' ≠ j ∧ Φ.contrib j' b1 b2 ≠ 0 := by
    by_contra hno; push_neg at hno
    apply hc
    rw [FibSys.mat_eq_sum, Finset.sum_eq_single j (fun s _ hs => hno s hs)
      (fun h => absurd (Finset.mem_univ j) h)] at hm0
    exact hm0
  obtain ⟨i', k', hi', hk', hik'⟩ := Φ.mem_of_contrib_ne hc'
  have only1 : ∀ s l, b1 ∈ Φ.F s l → s = j ∨ s = j' := by
    intro s l hs
    by_contra h; push_neg at h
    exact Φ.three j j' s i i' l b1 (Ne.symm hj'j) (Ne.symm h.1) (Ne.symm h.2) hi hi' hs
  have only2 : ∀ s l, b2 ∈ Φ.F s l → s = j ∨ s = j' := by
    intro s l hs
    by_contra h; push_neg at h
    exact Φ.three j j' s k k' l b2 (Ne.symm hj'j) (Ne.symm h.1) (Ne.symm h.2) hk hk' hs
  have hF'i : Φ.F j' i' = {b1} := Φ.card_one_of_two hj'j hi' hi
  have hF'k : Φ.F j' k' = {b2} := Φ.card_one_of_two hj'j hk' hk
  have notj : ∀ z, D z → ∀ l, z ∉ Φ.F j l := fun z hz l hl => X j hj ⟨l, z, hl, hz⟩
  have colD : ∀ c, (c = b1 ∨ c = b2) → ∀ z, D z → z ≠ d → S z c = Φ.contrib j' z c := by
    intro c hc' z hz hzd
    have hcd : c ≠ d := by rcases hc' with rfl | rfl; exact hb1d; exact hb2d
    rw [← hΦ z c hzd hcd, FibSys.mat_eq_sum]
    refine Finset.sum_eq_single j' (fun s _ hsj => ?_) (fun h => absurd (Finset.mem_univ j') h)
    by_cases hcs : ∃ l, c ∈ Φ.F s l
    · obtain ⟨l, hl⟩ := hcs
      have : s = j ∨ s = j' := by rcases hc' with rfl | rfl; exact only1 s l hl; exact only2 s l hl
      rcases this with rfl | rfl
      · exact Φ.contrib_of_not_mem (notj z hz) c
      · exact absurd rfl hsj
    · push_neg at hcs; exact Φ.contrib_of_not_mem' hcs z
  obtain ⟨z0, hz0, hz0d, hbz0⟩ := hDnb
  refine thr_of_tri Φ hik' hF'i hF'k _ (fun z hz => ⟨fun h => hb1D (h ▸ hz.1), fun h => hb2D (h ▸ hz.1)⟩)
    (fun z hz => colD b1 (Or.inl rfl) z hz.1 hz.2)
    (fun z hz => by rw [hS z b2, colD b2 (Or.inr rfl) z hz.1 hz.2, Φ.contrib_skew j' z b2])
    ⟨z0, ⟨hz0, hz0d⟩, by rw [hS b1 z0]; exact neg_ne_zero.2 hbz0⟩

/-- **Gluing along two non-adjacent vertices** (our replacement for [FeST, Prop 4.5]). -/
theorem glue2 {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v)
    (hmin : ∀ u, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val))
    (K R : V → Prop) (b1 b2 : V) (hcov : ∀ v, K v ∨ R v ∨ v = b1 ∨ v = b2) (hKR : ∀ v, K v → ¬ R v)
    (hb1K : ¬ K b1) (hb1R : ¬ R b1) (hb2K : ¬ K b2) (hb2R : ¬ R b2)
    (hsep : ∀ x y, K x → R y → S x y = 0) (hbb : S b1 b2 = 0)
    (a d : V) (ha : K a) (hd : R d)
    (X1 : ∀ u w, K u → R w → w ≠ d → ¬ SameNb S d u w)
    (X2 : ∀ u w, K u → u ≠ a → R w → ¬ SameNb S a u w)
    (C1R : ∀ c, c = b1 ∨ c = b2 → ∃ z, R z ∧ z ≠ d ∧ S c z ≠ 0)
    (C1K : ∀ c, c = b1 ∨ c = b2 → ∃ z, K z ∧ z ≠ a ∧ S c z ≠ 0)
    (C2a : ¬ Thr S b1 b2 K ∨ ¬ Thr S b1 b2 (fun z => R z ∧ z ≠ d))
    (C2b : ¬ Thr S b1 b2 R ∨ ¬ Thr S b1 b2 (fun z => K z ∧ z ≠ a)) :
    Decomposable S := by
  have isb : ∀ c, ¬ K c → ¬ R c → c = b1 ∨ c = b2 := fun c h1 h2 => by
    rcases hcov c with h | h | h; exact absurd h h1; exact absurd h h2; exact h
  have diag : ∀ x, S x x = 0 := fun x => by have := hS x x; omega
  have hb1d : b1 ≠ d := fun h => hb1R (h ▸ hd)
  have hb2d : b2 ≠ d := fun h => hb2R (h ▸ hd)
  have hb1a : b1 ≠ a := fun h => hb1K (h ▸ ha)
  have hb2a : b2 ≠ a := fun h => hb2K (h ▸ ha)
  have hKd : ¬ K d := fun h => hKR d h hd
  have hRa : ¬ R a := hKR a ha
  refine glue_core hS hmin K R hKR hsep a d ha hd X1 X2 (fun c h1 h2 => C1R c (isb c h1 h2))
    (fun c h1 h2 => C1K c (isb c h1 h2)) ?_
  intro Φ Ψ hΦ hΦd hΨ hΨa XΦ XΨ C1Φ C1Ψ
  -- the two side sums at `(b₁, b₂)` vanish
  have sΦ : (∑ j : {j : Φ.J // Φ.Meets K j}, Φ.contrib j.1 b1 b2) = 0 := by
    by_contra hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have := thr_of_side hS Φ d hΦ K R hKR XΦ hb1K hb2K hb1R hb2R hb1d hb2d hbb hKd
      (fun c hc => C1Φ c (by rcases hc with rfl | rfl <;> assumption)
        (by rcases hc with rfl | rfl <;> assumption)) (C1R b1 (Or.inl rfl)) j.2 hj
    rcases C2a with h | h
    · exact h this.1
    · exact h this.2
  have sΨ : (∑ j : {j : Ψ.J // Ψ.Meets R j}, Ψ.contrib j.1 b1 b2) = 0 := by
    by_contra hne
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have := thr_of_side hS Ψ a hΨ R K (fun x hx hk => hKR x hk hx) XΨ hb1R hb2R hb1K hb2K hb1a hb2a hbb
      hRa (fun c hc => C1Ψ c (by rcases hc with rfl | rfl <;> assumption)
        (by rcases hc with rfl | rfl <;> assumption)) (C1K b1 (Or.inl rfl)) j.2 hj
    rcases C2b with h | h
    · exact h this.1
    · exact h this.2
  have s12 : ∀ (c c' : V), (c = b1 ∧ c' = b2) ∨ (c = b2 ∧ c' = b1) →
      S c c' = (∑ j : {j : Φ.J // Φ.Meets K j}, Φ.contrib j.1 c c') +
        ∑ j : {j : Ψ.J // Ψ.Meets R j}, Ψ.contrib j.1 c c' := by
    rintro c c' (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rw [sΦ, sΨ, hbb]; rfl
    · simp only [FibSys.contrib_skew Φ _ c' c, FibSys.contrib_skew Ψ _ c' c, Finset.sum_neg_distrib,
        sΦ, sΨ, neg_zero, add_zero]
      rw [hS c' c, hbb, neg_zero]
  intro c c' h1 h2 h3 h4
  rcases isb c h1 h2 with rfl | rfl <;> rcases isb c' h3 h4 with rfl | rfl
  · simp only [FibSys.contrib_self, Finset.sum_const_zero, add_zero]; exact diag _
  · exact s12 _ _ (Or.inl ⟨rfl, rfl⟩)
  · exact s12 _ _ (Or.inr ⟨rfl, rfl⟩)
  · simp only [FibSys.contrib_self, Finset.sum_const_zero, add_zero]; exact diag _

end glue

end QuiverMutation.FeST
