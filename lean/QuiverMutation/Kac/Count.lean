import QuiverMutation.Kac.Orbits

/-!
# Kac's theorem, S3g: counting Frobenius-fixed indecomposables (Theorem G of KAC-PROOF.md)

* `deg p r w`: number of indecomposable summands of `w_Ω` (= Frobenius period).
* `card_perset`: `#{c indecomposable over Ω, dim β, period d} = d · #{w indecomposable over F_q, dim dβ,
  degree d}`.
* `card_fixset`: `#{c : σ_{q^e} c = c} = Σ_{d ∣ e} #{c : period d}`.
* `card_indCl_eq`: `#IndCl(F_q, α) = Σ_{d ∈ D(α)} #{w : dim α, degree d}`.
* `fixCount_orientation`: the number of `σ_q`-fixed classes of indecomposables over `\bar F_p` of dimension
  `α` depends only on the underlying graph.
* `kac_indec_omega_orientation`: "there are `N` pairwise non-isomorphic indecomposables of dimension `α`
  over `\bar F_p`" depends only on the underlying graph.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ}

section Basic

variable {B0 : Mat n} (r : ℕ)

/-- The degree of a class over `F_q`: the number of indecomposable summands over `\bar F_p`. -/
def deg (w : RepCl (Fq p r) B0) : ℕ := Multiset.card (bc p r w).dec

lemma orbL_eq_of_mem {c x : RepCl (Ω p) B0} (hx : x ∈ orbL p r c) :
    (↑(orbL p r x) : Multiset (RepCl (Ω p) B0)) = ↑(orbL p r c) := by
  obtain ⟨j, rfl⟩ := (mem_orbL p r).1 hx
  apply stable_sub_orbit p r c _ (by rw [Multiset.map_coe, orbL_map_twist])
  · intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.coe_card, length_orbL] at this
    exact (per_pos p r _).ne' this
  · rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (orbL_nodup p r _))]
    intro y hy
    obtain ⟨i, rfl⟩ := (mem_orbL p r).1 (Multiset.mem_coe.1 hy)
    rw [← Function.iterate_add_apply]
    exact Multiset.mem_coe.2 ((mem_orbL p r).2 ⟨i + j, rfl⟩)

lemma per_eq_of_mem {c x : RepCl (Ω p) B0} (hx : x ∈ orbL p r c) : per p r x = per p r c := by
  have := congrArg Multiset.card (orbL_eq_of_mem p r hx)
  simpa [length_orbL] using this

lemma dim_of_dec_orbL {w : RepCl (Fq p r) B0} {c : RepCl (Ω p) B0}
    (h : (bc p r w).dec = (orbL p r c : Multiset _)) : w.dim = per p r c • c.dim := by
  rw [← RepCl.dim_map (Fq p r).subtype w, RepCl.dim_eq_sum, h]
  rw [Multiset.map_congr rfl (fun x hx => orbL_dim p r (Multiset.mem_coe.1 hx)), Multiset.map_const',
    Multiset.sum_replicate, Multiset.coe_card, length_orbL]

lemma deg_of_dec_orbL {w : RepCl (Fq p r) B0} {c : RepCl (Ω p) B0}
    (h : (bc p r w).dec = (orbL p r c : Multiset _)) : deg p r w = per p r c := by
  rw [deg, h, Multiset.coe_card, length_orbL]

/-- Two indecomposables over `F_q` sharing a summand over `\bar F_p` are isomorphic. -/
lemma eq_of_mem_dec (hr : r ≠ 0) {w w' : RepCl (Fq p r) B0} (hw : w.Indec) (hw' : w'.Indec)
    {c : RepCl (Ω p) B0} (h1 : c ∈ (bc p r w).dec) (h2 : c ∈ (bc p r w').dec) : w = w' := by
  obtain ⟨c1, -, hc1⟩ := F1 p hr hw
  obtain ⟨c2, -, hc2⟩ := F1 p hr hw'
  rw [hc1] at h1
  rw [hc2] at h2
  have e1 := orbL_eq_of_mem p r (Multiset.mem_coe.1 h1)
  have e2 := orbL_eq_of_mem p r (Multiset.mem_coe.1 h2)
  apply F3 p hr hw' hw
  apply RepCl.ext_dec
  rw [hc1, hc2, ← e1, ← e2]

end Basic

section Sets

variable (B0 : Mat n) (r : ℕ)

/-- Indecomposables over `F_q` of dimension `d • β` and degree `d`. -/
abbrev Aset (d : ℕ) (β : Fin n → ℕ) :=
  {w : RepCl (Fq p r) B0 // w.Indec ∧ w.dim = d • β ∧ deg p r w = d}

/-- Indecomposables over `\bar F_p` of dimension `β` and Frobenius period `d`. -/
abbrev Perset (d : ℕ) (β : Fin n → ℕ) :=
  {c : RepCl (Ω p) B0 // c.Indec ∧ c.dim = β ∧ per p r c = d}

/-- `σ_q`-fixed indecomposables over `\bar F_p` of dimension `β`. -/
abbrev Fixset (β : Fin n → ℕ) := {c : RepCl (Ω p) B0 // c.Indec ∧ c.dim = β ∧ twist p r c = c}

instance [NeZero r] (d : ℕ) (β : Fin n → ℕ) : Finite (Aset p B0 r d β) := by
  classical
  exact Finite.of_injective (β := IndCl (Fq p r) B0 (d • β)) (fun w => ⟨w.1, w.2.2.1, w.2.1⟩)
    (fun _ _ h => Subtype.ext (congrArg (fun z : IndCl (Fq p r) B0 (d • β) => z.1) h))

end Sets

section PersetCount

variable {B0 : Mat n} {r : ℕ} (hr : r ≠ 0)

include hr

/-- The indecomposable over `F_q` whose base change contains `c`. -/
def wOf (c : RepCl (Ω p) B0) (hc : c.Indec) : RepCl (Fq p r) B0 := (F2 p hr hc).choose

lemma wOf_spec (c : RepCl (Ω p) B0) (hc : c.Indec) :
    (wOf p hr c hc).Indec ∧ (bc p r (wOf p hr c hc)).dec = (orbL p r c : Multiset _) :=
  (F2 p hr hc).choose_spec

lemma mem_dec_wOf (c : RepCl (Ω p) B0) (hc : c.Indec) : c ∈ (bc p r (wOf p hr c hc)).dec := by
  rw [(wOf_spec p hr c hc).2]
  exact Multiset.mem_coe.2 ((mem_orbL p r).2 ⟨0, rfl⟩)

/-- The map `Perset → Aset`. -/
def piW {d : ℕ} {β : Fin n → ℕ} (c : Perset p B0 r d β) : Aset p B0 r d β :=
  ⟨wOf p hr c.1 c.2.1, (wOf_spec p hr c.1 c.2.1).1, by
    rw [dim_of_dec_orbL p r (wOf_spec p hr c.1 c.2.1).2, c.2.2.1, c.2.2.2], by
    rw [deg_of_dec_orbL p r (wOf_spec p hr c.1 c.2.1).2, c.2.2.2]⟩

/-- Members of the decomposition of `w_Ω` for `w ∈ Aset`. -/
lemma mem_dec_props {d : ℕ} {β : Fin n → ℕ} (hd : d ≠ 0) (w : Aset p B0 r d β) {x : RepCl (Ω p) B0}
    (hx : x ∈ (bc p r w.1).dec) : x.Indec ∧ x.dim = β ∧ per p r x = d := by
  obtain ⟨c1, -, hc1⟩ := F1 p hr w.2.1
  have hx' : x ∈ orbL p r c1 := Multiset.mem_coe.1 (hc1 ▸ hx)
  have hper : per p r c1 = d := by rw [← deg_of_dec_orbL p r hc1]; exact w.2.2.2
  refine ⟨(bc p r w.1).dec_indec x hx, ?_, by rw [per_eq_of_mem p r hx', hper]⟩
  rw [orbL_dim p r hx']
  have h2 := dim_of_dec_orbL p r hc1
  rw [w.2.2.1, hper] at h2
  funext i
  have := congrFun h2 i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) this).symm

lemma piW_eq_iff {d : ℕ} {β : Fin n → ℕ} (c : Perset p B0 r d β) (w : Aset p B0 r d β) :
    piW p hr c = w ↔ c.1 ∈ (bc p r w.1).dec := by
  constructor
  · rintro rfl; exact mem_dec_wOf p hr c.1 c.2.1
  · intro h
    apply Subtype.ext
    exact eq_of_mem_dec p r hr (wOf_spec p hr c.1 c.2.1).1 w.2.1 (mem_dec_wOf p hr c.1 c.2.1) h

lemma card_fiber_piW {d : ℕ} (hd : d ≠ 0) {β : Fin n → ℕ} (w : Aset p B0 r d β) :
    Nat.card {c : Perset p B0 r d β // piW p hr c = w} = d := by
  classical
  have e : {c : Perset p B0 r d β // piW p hr c = w} ≃ {x // x ∈ (bc p r w.1).dec.toFinset} :=
    { toFun := fun c => ⟨c.1.1, Multiset.mem_toFinset.2 ((piW_eq_iff p hr c.1 w).1 c.2)⟩
      invFun := fun x => ⟨⟨x.1, mem_dec_props p hr hd w (Multiset.mem_toFinset.1 x.2)⟩,
        (piW_eq_iff p hr _ w).2 (Multiset.mem_toFinset.1 x.2)⟩
      left_inv := fun c => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_finsetCard]
  obtain ⟨c1, -, hc1⟩ := F1 p hr w.2.1
  rw [Multiset.toFinset_card_of_nodup (by rw [hc1]; exact Multiset.coe_nodup.2 (orbL_nodup p r c1))]
  exact w.2.2.2

lemma finite_fiber_piW {d : ℕ} (hd : d ≠ 0) {β : Fin n → ℕ} (w : Aset p B0 r d β) :
    Finite {c : Perset p B0 r d β // piW p hr c = w} :=
  Nat.finite_of_card_ne_zero (by rw [card_fiber_piW p hr hd w]; exact hd)

lemma finite_perset [NeZero r] {d : ℕ} (hd : d ≠ 0) (β : Fin n → ℕ) : Finite (Perset p B0 r d β) := by
  haveI : ∀ w : Aset p B0 r d β, Finite {c : Perset p B0 r d β // piW p hr c = w} :=
    fun w => finite_fiber_piW p hr hd w
  exact Finite.of_equiv _ (Equiv.sigmaFiberEquiv (piW p hr (d := d) (β := β)))

theorem card_perset [NeZero r] {d : ℕ} (hd : d ≠ 0) (β : Fin n → ℕ) :
    Nat.card (Perset p B0 r d β) = Nat.card (Aset p B0 r d β) * d := by
  classical
  haveI : Fintype (Aset p B0 r d β) := Fintype.ofFinite _
  haveI : ∀ w : Aset p B0 r d β, Finite {c : Perset p B0 r d β // piW p hr c = w} :=
    fun w => finite_fiber_piW p hr hd w
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (piW p hr (d := d) (β := β))), Nat.card_sigma]
  simp only [card_fiber_piW p hr hd, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Nat.card_eq_fintype_card]

end PersetCount

section FixCount

variable {B0 : Mat n} {r : ℕ}

lemma twist_mul_eq_iff (e : ℕ) (c : RepCl (Ω p) B0) : twist p (r * e) c = c ↔ per p r c ∣ e := by
  rw [← twist_iterate, iterate_eq_self_iff]

/-- Splitting fixed classes by their exact period. -/
def fixsetEquiv {e : ℕ} (he : e ≠ 0) (β : Fin n → ℕ) :
    Fixset p B0 (r * e) β ≃ Σ d : e.divisors, Perset p B0 r d β :=
    { toFun := fun c => ⟨⟨per p r c.1, Nat.mem_divisors.2 ⟨(twist_mul_eq_iff p e c.1).1 c.2.2.2, he⟩⟩,
        ⟨c.1, c.2.1, c.2.2.1, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1, x.2.2.2.1, (twist_mul_eq_iff p e x.2.1).2 (by
        rw [x.2.2.2.2]; exact (Nat.mem_divisors.1 x.1.2).1)⟩
      left_inv := fun c => rfl
      right_inv := fun x => by
        obtain ⟨⟨d, hd⟩, ⟨c, h1, h2, h3⟩⟩ := x
        exact Sigma.subtype_ext (Subtype.ext h3) rfl }

lemma finite_fixset (hr : r ≠ 0) (β : Fin n → ℕ) : Finite (Fixset p B0 r β) := by
  haveI : NeZero r := ⟨hr⟩
  haveI : ∀ d : (1 : ℕ).divisors, Finite (Perset p B0 r d β) := fun d =>
    finite_perset p hr (Nat.pos_of_mem_divisors d.2).ne' β
  have := Finite.of_equiv _ (fixsetEquiv p (r := r) (B0 := B0) one_ne_zero β).symm
  rwa [Nat.mul_one] at this

/-- `#{c : σ_{q^e} c = c} = Σ_{d ∣ e} #{c : period d}`. -/
theorem card_fixset (hr : r ≠ 0) {e : ℕ} (he : e ≠ 0) (β : Fin n → ℕ) :
    Nat.card (Fixset p B0 (r * e) β) = ∑ d ∈ e.divisors, Nat.card (Perset p B0 r d β) := by
  have eqv := fixsetEquiv p (r := r) (B0 := B0) he β
  haveI : NeZero r := ⟨hr⟩
  haveI : ∀ d : e.divisors, Finite (Perset p B0 r d β) := fun d =>
    finite_perset p hr (Nat.pos_of_mem_divisors d.2).ne' β
  rw [Nat.card_congr eqv, Nat.card_sigma]
  exact (Finset.sum_coe_sort e.divisors fun d => Nat.card (Perset p B0 r d β))

end FixCount

section Decomp

variable {B0 : Mat n} {r : ℕ}

/-- The possible degrees `d ∣ α`. -/
def dvdSet (α : Fin n → ℕ) : Finset ℕ :=
  (Finset.range (∑ i, α i + 1)).filter (fun d => 0 < d ∧ ∀ i, d ∣ α i)

/-- `α / d`. -/
def divV (α : Fin n → ℕ) (d : ℕ) : Fin n → ℕ := fun i => α i / d

lemma smul_divV {α : Fin n → ℕ} {d : ℕ} (h : ∀ i, d ∣ α i) : d • divV α d = α :=
  funext fun i => Nat.mul_div_cancel' (h i)

lemma dvd_of_mem_dvdSet {α : Fin n → ℕ} {d : ℕ} (h : d ∈ dvdSet α) : ∀ i, d ∣ α i :=
  (Finset.mem_filter.1 h).2.2

lemma one_mem_dvdSet {α : Fin n → ℕ} (hα : α ≠ 0) : 1 ∈ dvdSet α := by
  simp only [dvdSet, Finset.mem_filter, Finset.mem_range, zero_lt_one, one_dvd, implies_true,
    and_true]
  obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
    by_contra hc; push Not at hc; exact hα (funext hc)
  have := Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  omega

lemma deg_mem_dvdSet (hr : r ≠ 0) {w : RepCl (Fq p r) B0} (hw : w.Indec) : deg p r w ∈ dvdSet w.dim := by
  obtain ⟨c, hc, hdec⟩ := F1 p hr hw
  rw [deg_of_dec_orbL p r hdec]
  have hdim := dim_of_dec_orbL p r hdec
  simp only [dvdSet, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, per_pos p r c, fun i => ⟨c.dim i, by rw [hdim]; rfl⟩⟩
  have : ∃ i, c.dim i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hc.dim_ne_zero (funext hcon)
  obtain ⟨i, hi⟩ := this
  have h1 : per p r c ≤ w.dim i := by
    rw [hdim]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hi)
  have h2 : w.dim i ≤ ∑ j, w.dim j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

lemma deg_mem_dvdSet' (hr : r ≠ 0) {α : Fin n → ℕ} (w : IndCl (Fq p r) B0 α) :
    deg p r w.1 ∈ dvdSet α := by
  have := deg_mem_dvdSet p hr w.2.2; rwa [w.2.1] at this

/-- Splitting indecomposables over `F_q` by degree. -/
def indClEquiv (hr : r ≠ 0) (α : Fin n → ℕ) :
    IndCl (Fq p r) B0 α ≃ Σ d : dvdSet α, Aset p B0 r d (divV α d) :=
  { toFun := fun w => ⟨⟨deg p r w.1, deg_mem_dvdSet' p hr w⟩, ⟨w.1, w.2.2, by
        rw [smul_divV (dvd_of_mem_dvdSet (deg_mem_dvdSet' p hr w)), w.2.1], rfl⟩⟩
    invFun := fun x => ⟨x.2.1, by rw [x.2.2.2.1, smul_divV (dvd_of_mem_dvdSet x.1.2)], x.2.2.1⟩
    left_inv := fun w => rfl
    right_inv := fun x => by
      obtain ⟨⟨d, hd⟩, ⟨w, h1, h2, h3⟩⟩ := x
      exact Sigma.subtype_ext (Subtype.ext h3) rfl }

/-- `#IndCl(F_q, α) = Σ_{d ∣ α} #{w : degree d}`. -/
theorem card_indCl_eq (hr : r ≠ 0) (α : Fin n → ℕ) :
    Nat.card (IndCl (Fq p r) B0 α) = ∑ d ∈ dvdSet α, Nat.card (Aset p B0 r d (divV α d)) := by
  haveI : NeZero r := ⟨hr⟩
  rw [Nat.card_congr (indClEquiv p hr α), Nat.card_sigma]
  exact Finset.sum_coe_sort (dvdSet α) fun d => Nat.card (Aset p B0 r d (divV α d))

end Decomp

lemma eq_of_sum_eq {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) {f g : ℕ → ℕ}
    (hs : ∑ x ∈ s, f x = ∑ x ∈ s, g x) (hne : ∀ x ∈ s, x ≠ a → f x = g x) : f a = g a := by
  have h1 := Finset.add_sum_erase s f ha
  have h2 := Finset.add_sum_erase s g ha
  have h3 : ∑ x ∈ s.erase a, f x = ∑ x ∈ s.erase a, g x :=
    Finset.sum_congr rfl (fun x hx => hne x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  omega

section Orientation

variable {B0 B1 : Mat n}

lemma card_aset_zero (B : Mat n) (r d : ℕ) : Nat.card (Aset p B r d 0) = 0 := by
  haveI : IsEmpty (Aset p B r d 0) := ⟨fun w => w.2.1.dim_ne_zero (by rw [w.2.2.1, smul_zero])⟩
  exact Nat.card_of_isEmpty

lemma card_fixset_eq (B : Mat n) {r : ℕ} (hr : r ≠ 0) (β : Fin n → ℕ) :
    Nat.card (Fixset p B r β) = Nat.card (Aset p B r 1 β) := by
  haveI : NeZero r := ⟨hr⟩
  have := card_fixset p (B0 := B) hr one_ne_zero β
  rw [Nat.mul_one, Nat.divisors_one, Finset.sum_singleton, card_perset p hr one_ne_zero, Nat.mul_one]
    at this
  exact this

/-- The main induction: degree-`d` counts agree for quivers with the same underlying graph. -/
theorem aset_orientation (h : ∀ i j, ucount B0 i j = ucount B1 i j) :
    ∀ (N : ℕ) (α : Fin n → ℕ), ∑ i, α i = N → ∀ r, r ≠ 0 → ∀ d, d ≠ 0 → ∀ β, d • β = α →
      Nat.card (Aset p B0 r d β) = Nat.card (Aset p B1 r d β) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro α hN r hr d hd β hβ
  haveI : NeZero r := ⟨hr⟩
  -- the case d ≥ 2
  have key : ∀ d', 2 ≤ d' → ∀ β', d' • β' = α →
      Nat.card (Aset p B0 r d' β') = Nat.card (Aset p B1 r d' β') := by
    intro d' hd' β' hβ'
    by_cases hβ0 : β' = 0
    · subst hβ0; rw [card_aset_zero, card_aset_zero]
    have hsum : ∀ x, ∑ i, (x • β') i = x * ∑ i, β' i := fun x => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have hpos : 0 < ∑ i, β' i := by
      by_contra hc
      push Not at hc
      apply hβ0; funext i
      have := Finset.single_le_sum (fun j _ => Nat.zero_le (β' j)) (Finset.mem_univ i)
      simp only [Pi.zero_apply]; omega
    have hlt : ∀ x, x < d' → ∑ i, (x • β') i < N := by
      intro x hx
      rw [hsum, ← hN, ← hβ', hsum]
      exact Nat.mul_lt_mul_of_pos_right hx hpos
    have hfix := fun B : Mat n => card_fixset p (B0 := B) hr (by omega : d' ≠ 0) β'
    simp only [fun B : Mat n => card_fixset_eq p B (mul_ne_zero hr (by omega : d' ≠ 0)) β'] at hfix
    have e1 : Nat.card (Aset p B0 (r * d') 1 β') = Nat.card (Aset p B1 (r * d') 1 β') :=
      ih _ (by have := hlt 1 (by omega); simpa using this) β' rfl (r * d')
        (mul_ne_zero hr (by omega)) 1 one_ne_zero β' (one_smul _ _)
    have hs : ∑ x ∈ d'.divisors, Nat.card (Aset p B0 r x β') * x =
        ∑ x ∈ d'.divisors, Nat.card (Aset p B1 r x β') * x := by
      rw [← Finset.sum_congr rfl fun x hx => card_perset p hr (Nat.pos_of_mem_divisors hx).ne' β',
        ← Finset.sum_congr rfl fun x hx => card_perset p (B0 := B1) hr (Nat.pos_of_mem_divisors hx).ne' β',
        ← hfix B0, ← hfix B1, e1]
    have := eq_of_sum_eq (Nat.mem_divisors_self d' (by omega)) hs (fun x hx hxd => by
      have hxd' : x < d' := lt_of_le_of_ne (Nat.divisor_le hx) hxd
      rw [ih _ (hlt x hxd') (x • β') rfl r hr x (Nat.pos_of_mem_divisors hx).ne' β' rfl])
    exact Nat.eq_of_mul_eq_mul_right (by omega) this
  by_cases hd2 : 2 ≤ d
  · exact key d hd2 β hβ
  have hd1 : d = 1 := by omega
  subst hd1
  rw [one_smul] at hβ
  subst hβ
  by_cases hα : β = 0
  · subst hα; rw [card_aset_zero, card_aset_zero]
  classical
  have hI := kac_indec_orientation (F := Fq p r) h β
  rw [card_indCl_eq p hr, card_indCl_eq p hr] at hI
  have := eq_of_sum_eq (f := fun x => Nat.card (Aset p B0 r x (divV β x)))
    (g := fun x => Nat.card (Aset p B1 r x (divV β x))) (one_mem_dvdSet hα) hI (fun x hx hx1 => by
      have hx0 : 0 < x := (Finset.mem_filter.1 hx).2.1
      exact key x (by omega) _ (smul_divV (dvd_of_mem_dvdSet hx)))
  have hdiv : divV β 1 = β := funext fun i => Nat.div_one _
  simpa only [hdiv] using this

/-- **Theorem G(ii)**: the number of `σ_q`-fixed isomorphism classes of indecomposable representations of
dimension `β` over `ar F_p` depends only on the underlying graph. -/
theorem fixCount_orientation (h : ∀ i j, ucount B0 i j = ucount B1 i j) {r : ℕ} (hr : r ≠ 0)
    (β : Fin n → ℕ) : Nat.card (Fixset p B0 r β) = Nat.card (Fixset p B1 r β) := by
  rw [card_fixset_eq p B0 hr, card_fixset_eq p B1 hr]
  exact aset_orientation p h _ β rfl r hr 1 one_ne_zero β (one_smul _ _)

/-- `N` pairwise non-isomorphic indecomposables over `ar F_p` give `N` fixed points of some Frobenius. -/
lemma exists_fix_of_inj {B : Mat n} {N : ℕ} {α : Fin n → ℕ} (f : Fin N → RepCl (Ω p) B)
    (hf : Function.Injective f) (hfi : ∀ i, (f i).Indec ∧ (f i).dim = α) :
    ∃ r, r ≠ 0 ∧ N ≤ Nat.card (Fixset p B r α) := by
  choose s hs hfix using fun i => exists_twist_iterate_eq p 1 (f i)
  set R := ∏ i, s i
  have hR : R ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hs i).ne'
  refine ⟨R, hR, ?_⟩
  haveI := finite_fixset p (B0 := B) hR α
  have hmem : ∀ i, twist p R (f i) = f i := by
    intro i
    rw [show R = 1 * R by ring, ← twist_iterate]
    have hdvd : s i ∣ R := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, Function.iterate_mul]
    exact Function.iterate_fixed (hfix i) m
  have := Nat.card_le_card_of_injective (fun i => (⟨f i, (hfi i).1, (hfi i).2, hmem i⟩ : Fixset p B R α))
    (fun i j hij => hf (congrArg (fun z : Fixset p B R α => z.1) hij))
  simpa using this

/-- **Theorem G(iii)**: for every `N`, "there are `N` pairwise non-isomorphic indecomposable representations of
dimension `α` over `ar F_p`" depends only on the underlying graph. -/
theorem kac_indec_omega_orientation (h : ∀ i j, ucount B0 i j = ucount B1 i j) (α : Fin n → ℕ) (N : ℕ) :
    (∃ f : Fin N → RepCl (Ω p) B0, Function.Injective f ∧ ∀ i, (f i).Indec ∧ (f i).dim = α) →
      (∃ f : Fin N → RepCl (Ω p) B1, Function.Injective f ∧ ∀ i, (f i).Indec ∧ (f i).dim = α) := by
  rintro ⟨f, hf, hfi⟩
  obtain ⟨R, hR, hN⟩ := exists_fix_of_inj p f hf hfi
  rw [fixCount_orientation p h hR α] at hN
  haveI := finite_fixset p (B0 := B1) hR α
  haveI : Fintype (Fixset p B1 R α) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hN
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hN : Fintype.card (Fin N) ≤ _)
  exact ⟨fun i => (g i).1, fun i j hij => g.injective (Subtype.ext hij), fun i => ⟨(g i).2.1, (g i).2.2.1⟩⟩

end Orientation

end

end QuiverMutation.KacThm
