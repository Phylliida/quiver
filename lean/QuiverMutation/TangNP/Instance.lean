import QuiverMutation.TangNP.Defs
import QuiverMutation.TangNP.Gcd
import QuiverMutation.TangNP.Freeze

/-!
# Correctness of Tang's reduction in the main case (Tang §9)

Tang (hexagon:2611.00163), §9. For an X3C instance with `K ≥ 1`:

* `X3C.xi`, `dvec_ρB`, `dvec_ρY`, `xi_box`, `cover_of_xi`: the normalized defects
  `ℓ_R/(2aM) = 1 - Σ_{i∈R} 1_{e∈E_i}` (row `r_e`), `0` (row `r₀`), "all in `[-K,K]`", and "a joint zero
  requires every element to occur exactly once in the chosen `K` sets".
* `classes`: a successful endpoint permutation of `X → Y` preserves the five vertex classes (row gcds).
* **`main_no`**: `X ~ Y` forces an exact cover.
* **`main_yes`**: an exact cover `S` gives the word "controls of `S`, the four copies and `q`, controls of
  `S` again" taking `X` exactly to `Y` (length `2K + 5`).
-/

namespace TangNP

open QuiverMutation Matrix Tang

namespace X3C

variable (I : X3C)

lemma m_ge : 2 * I.q + 1 ≤ I.m := le_trans (le_max_left _ _) (le_max_right _ _)

lemma m_pos : 0 < I.m := lt_of_lt_of_le (by omega) I.m_ge

lemma len_le_m : I.sets.length ≤ I.m := le_max_left _ _

lemma h_even : 2 ∣ I.h := ⟨I.q + 3, by unfold h; ring⟩

lemma G_eq : I.G = 2 * I.M ^ 2 := rfl

/-- The normalized defects of the initial row data. -/
def xi : I.Data → Finset (Fin I.m) → ℤ
  | some e, R => 1 - ((R.filter fun i => e ∈ I.E i).card : ℤ)
  | none, _ => 0

lemma sum_ind (e : Fin (3 * I.q)) (R : Finset (Fin I.m)) (c : ℤ) :
    ∑ i ∈ R, c * (if e ∈ I.E i then 1 else 0) = c * ((R.filter fun i => e ∈ I.E i).card : ℤ) := by
  rw [← Finset.mul_sum, Finset.sum_boole]

lemma dvec_ρB (r : I.Data) : EqK I.q (dvec I.h (I.ρB r)) ((2 * I.a * I.M) • I.xi r) := by
  intro R hR
  have ha := I.a_eq
  rcases r with _ | e
  · simp only [dvec, ell, ρB, xi, Finset.sum_const, hR, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    rw [ha]; ring
  · simp only [dvec, ell, ρB, xi, Pi.smul_apply, smul_eq_mul]
    rw [show (fun i => 2 * I.M * (if e ∈ I.E i then (1 : ℤ) else 0)) =
      (fun i => 2 * I.M * (if e ∈ I.E i then (1 : ℤ) else 0)) from rfl, sum_ind, ha]
    ring

lemma dvec_ρY (r : I.Data) : EqK I.q (dvec I.h (I.ρY r)) (-dvec I.h (I.ρB r)) := by
  intro R _
  rcases r with _ | e
  · simp only [dvec, ell, ρY, ρB, Pi.neg_apply, Finset.sum_neg_distrib]; ring
  · simp only [dvec, ell, ρY, ρB, Pi.neg_apply, Finset.sum_neg_distrib]; ring

lemma xi_box (r : I.Data) (R : Finset (Fin I.m)) (hR : R.card = I.q) (hK : 1 ≤ I.q) :
    |I.xi r R| ≤ I.q := by
  rcases r with _ | e
  · simp [xi]
  · simp only [xi]
    have h1 := Finset.card_filter_le R (fun i => e ∈ I.E i)
    rw [hR] at h1
    rw [abs_le]; constructor <;> push_cast <;> omega

/-- List positions as controls. -/
def emb : Fin I.sets.length ↪ Fin I.m :=
  ⟨fun j => ⟨j.val, lt_of_lt_of_le j.2 I.len_le_m⟩, fun j j' h => by
    simpa [Fin.ext_iff] using h⟩

lemma E_emb (j : Fin I.sets.length) : I.E (I.emb j) = I.sets.get j := by
  simp [E, emb]

lemma mem_E {i : Fin I.m} {e : Fin (3 * I.q)} (h : e ∈ I.E i) : ∃ j, I.emb j = i := by
  unfold E at h
  split_ifs at h with hi
  · exact ⟨⟨i.val, hi⟩, rfl⟩
  · simp at h

/-- The exact cover read off a vanishing defect vector. -/
theorem cover_of_xi {S : Finset (Fin I.m)} (hxi : ∀ r, I.xi r S = 0) : I.HasExactCover := by
  refine ⟨Finset.univ.filter fun j => I.emb j ∈ S, fun e => ?_⟩
  have h1 := hxi (some e)
  simp only [xi] at h1
  have hcard : (S.filter fun i => e ∈ I.E i).card = 1 := by omega
  rw [← hcard, ← Finset.card_map I.emb]
  congr 1
  ext i
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨hjS, hje⟩, rfl⟩
    exact ⟨hjS, by rw [E_emb]; exact hje⟩
  · rintro ⟨hiS, hie⟩
    obtain ⟨j, rfl⟩ := I.mem_E hie
    exact ⟨j, ⟨hiS, by rw [← E_emb]; exact hie⟩, rfl⟩

/-- An exact cover has `K` members (double counting). -/
lemma card_cover {C : Finset (Fin I.sets.length)} (hC : I.IsExactCover C) : C.card = I.q := by
  have hs : ∀ j, (I.sets.get j).card = ∑ e, if e ∈ I.sets.get j then 1 else 0 := by
    intro j; rw [← Finset.card_filter]; congr 1; ext; simp
  have key : ∑ j ∈ C, (I.sets.get j).card = ∑ e : Fin (3 * I.q),
      (C.filter fun j => e ∈ I.sets.get j).card := by
    simp only [hs, Finset.card_filter]
    exact Finset.sum_comm
  have h3 : ∀ j ∈ C, (I.sets.get j).card = 3 := fun j _ => I.card_sets _ (List.get_mem _ _)
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul,
    Finset.sum_congr rfl (fun e _ => hC e)] at key
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at key
  omega

/-- **Faithfulness of `IsExactCover`** (Tang: "whether `K` members of the list partition `E`"): `C` is an
exact cover iff it has `K` members whose triples are pairwise disjoint and cover the universe. -/
theorem isExactCover_iff (C : Finset (Fin I.sets.length)) :
    I.IsExactCover C ↔ C.card = I.q ∧
      (∀ i ∈ C, ∀ j ∈ C, i ≠ j → Disjoint (I.sets.get i) (I.sets.get j)) ∧
      ∀ e, ∃ i ∈ C, e ∈ I.sets.get i := by
  constructor
  · intro hC
    refine ⟨I.card_cover hC, ?_, ?_⟩
    · intro i hi j hj hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have h1 := hC e
      have h2 : ({i, j} : Finset _) ⊆ C.filter fun k => e ∈ I.sets.get k := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Finset.mem_filter.2 ⟨hi, hei⟩
        · exact Finset.mem_filter.2 ⟨hj, hej⟩
      have := Finset.card_le_card h2
      rw [Finset.card_pair hij, h1] at this
      omega
    · intro e
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (hC e)
      have : i ∈ C.filter fun k => e ∈ I.sets.get k := by rw [hi]; simp
      exact ⟨i, (Finset.mem_filter.1 this).1, (Finset.mem_filter.1 this).2⟩
  · rintro ⟨_, hdis, hcov⟩ e
    obtain ⟨i, hiC, hei⟩ := hcov e
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hjC, hej⟩
      by_contra hji
      exact Finset.disjoint_left.1 (hdis j hjC i hiC hji) hej hei
    · rintro rfl; exact ⟨hiC, hei⟩

/-! ### The vertex classes -/

/-- Hypotheses of `rowGcd_attach` for `ρB`. -/
lemma rowGcd_X (z : Old I.m I.Data ⊕ Tri I.Data) : RowGcd I.X z (cls I.h I.M I.G z) := by
  have hX : I.X = attach ((1 : ℤ) • MA I.h I.q ∅ I.ρB 0) (fun _ => I.G) := by
    rw [one_smul, ← X0_eq]; rfl
  have hMa : I.M = I.a + 1 := rfl
  have ha := I.a_eq
  rw [hX]
  refine rowGcd_attach (Or.inl rfl) I.ρB I.h_even I.M_eq I.G_eq I.m_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ z
  · rintro (_ | e) i <;> simp only [ρB]
    · exact dvd_refl _
    · exact dvd_mul_right _ _
  · rintro (_ | e) <;> simp [ρB]
  · rintro (_ | e) <;> simp only [ρB] <;> rw [ha]
    · exact ⟨2 * I.q * I.M, by ring⟩
    · exact ⟨2 * I.M, by ring⟩
  · rintro (_ | e) <;> simp [ρB]
  · rintro (_ | e) <;> simp only [ρB]
    · exact ⟨I.a * I.q, by ring⟩
    · exact ⟨I.a, by ring⟩
  · intro i; exact ⟨none, Or.inl rfl⟩
  · rintro (_ | e) g hG _ hd hU
    · simpa [ρB] using hU ⟨0, I.m_pos⟩
    · simp only [ρB] at hd
      rw [I.G_eq] at hG
      have : 2 * I.M = 2 * I.M ^ 2 - I.a * (2 * I.M) := by rw [hMa]; ring
      rw [this]
      exact dvd_sub hG (by rw [show I.a * (2 * I.M) = 2 * I.a * I.M by ring]; exact hd)

lemma rowGcd_Y (z : Old I.m I.Data ⊕ Tri I.Data) : RowGcd I.Y z (cls I.h I.M I.G z) := by
  have hY : I.Y = attach ((-1 : ℤ) • MA I.h I.q ∅ I.ρY 0) (fun _ => I.G) := by
    rw [neg_one_smul, ← Y0_eq]; rfl
  have hMa : I.M = I.a + 1 := rfl
  have ha := I.a_eq
  rw [hY]
  refine rowGcd_attach (Or.inr rfl) I.ρY I.h_even I.M_eq I.G_eq I.m_pos ?_ ?_ ?_ ?_ ?_ ?_ ?_ z
  · rintro (_ | e) i <;> simp only [ρY, dvd_neg]
    · exact dvd_refl _
    · exact dvd_mul_right _ _
  · rintro (_ | e) <;> simp only [ρY, dvd_neg] <;> rw [ha]
    · exact ⟨2 * I.q * I.M, by ring⟩
    · exact ⟨2 * I.M, by ring⟩
  · rintro (_ | e) <;> simp [ρY]
  · rintro (_ | e) <;> simp only [ρY, dvd_neg] <;> rw [ha]
    · exact ⟨I.h * I.q, by ring⟩
    · exact ⟨I.h, by ring⟩
  · rintro (_ | e) <;> simp [ρY]
  · intro i; exact ⟨none, Or.inr rfl⟩
  · rintro (_ | e) g hG hc _ hU
    · simpa [ρY] using hU ⟨0, I.m_pos⟩
    · simp only [ρY, dvd_neg] at hc
      rw [I.G_eq] at hG
      have : 2 * I.M = 2 * I.M ^ 2 - 2 * (I.a * I.M) := by rw [hMa]; ring
      rw [this]
      exact dvd_sub hG (hc.mul_left 2)

lemma cls_pos (hK : 1 ≤ I.q) (z : Old I.m I.Data ⊕ Tri I.Data) : 0 < cls I.h I.M I.G z := by
  have := I.h_ge
  have hM := I.M_eq
  rcases z with ((i | _ | j) | r) | t <;> simp only [cls, G] <;> nlinarith

/-- A successful endpoint permutation preserves the class values. -/
lemma cls_preserved (hK : 1 ≤ I.q) {ks : List (Old I.m I.Data ⊕ Tri I.Data)}
    {π : Equiv.Perm (Old I.m I.Data ⊕ Tri I.Data)} (hπ : gmutateSeq ks I.X = grelabel π I.Y)
    (z : Old I.m I.Data ⊕ Tri I.Data) : cls I.h I.M I.G (π z) = cls I.h I.M I.G z := by
  obtain ⟨h1, h2⟩ := rowGcd_transfer hπ (I.rowGcd_X z) (I.rowGcd_Y (π z))
  exact Int.dvd_antisymm (I.cls_pos hK _).le (I.cls_pos hK _).le h2 h1

/-- The class values are distinct. -/
lemma cls_vals (hK : 1 ≤ I.q) :
    2 < I.h ∧ I.h < 2 * I.h ∧ 2 * I.h < 2 * I.M ∧ 2 * I.M < I.G := by
  have := I.h_ge
  have hM := I.M_eq
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  simp only [G]; nlinarith

lemma kind_of_cls (hK : 1 ≤ I.q) {x y : Old I.m I.Data}
    (h : cls I.h I.M I.G (Sum.inl y : Old I.m I.Data ⊕ Tri I.Data) =
      cls I.h I.M I.G (Sum.inl x : Old I.m I.Data ⊕ Tri I.Data)) :
    (∀ i, x = Sum.inl (Sum.inl i) → ∃ i', y = Sum.inl (Sum.inl i')) ∧
    (∀ j, x = Sum.inl (Sum.inr (some j)) → ∃ j', y = Sum.inl (Sum.inr (some j'))) ∧
    (x = Sum.inl (Sum.inr none) → y = Sum.inl (Sum.inr none)) ∧
    (∀ r, x = Sum.inr r → ∃ r', y = Sum.inr r') := by
  obtain ⟨v1, v2, v3, v4⟩ := I.cls_vals hK
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro <;> try intro
  all_goals subst_vars
  all_goals rcases y with ((i' | _ | j') | r')
  all_goals simp only [cls] at h
  all_goals first
    | exact ⟨_, rfl⟩
    | rfl
    | (exfalso; linarith)

/-- A successful endpoint permutation preserves the classes (Tang: "Thus the final permutation of any
successful word preserves these five vertex classes"). -/
lemma classes (hK : 1 ≤ I.q) {ks : List (Old I.m I.Data ⊕ Tri I.Data)}
    {π : Equiv.Perm (Old I.m I.Data ⊕ Tri I.Data)} (hπ : gmutateSeq ks I.X = grelabel π I.Y) :
    (∀ x, ∃ y, π (Sum.inl x) = Sum.inl y) ∧
    (∀ f, ∃ f', π (Sum.inl (Sum.inr f)) = Sum.inl (Sum.inr f')) := by
  have hcl := I.cls_preserved hK hπ
  obtain ⟨v1, v2, v3, v4⟩ := I.cls_vals hK
  have hold : ∀ x, ∃ y, π (Sum.inl x) = Sum.inl y := by
    intro x
    rcases hz : π (Sum.inl x) with y | t
    · exact ⟨y, rfl⟩
    · have := hcl (Sum.inl x)
      rw [hz] at this
      exfalso
      rcases x with ((i | _ | j) | r) <;> simp only [cls] at this <;> linarith
  refine ⟨hold, fun f => ?_⟩
  obtain ⟨y, hy⟩ := hold (Sum.inr f)
  have := hcl (Sum.inl (Sum.inr f))
  rw [hy] at this
  obtain ⟨r', hr'⟩ := (I.kind_of_cls hK this).2.2.2 f rfl
  exact ⟨r', by rw [hy, hr']⟩

lemma X0_even (x y : Old I.m I.Data) : Even (I.X0 x y) := by
  rw [X0_eq]
  have he : Even I.h := even_iff_two_dvd.2 I.h_even
  have ha := I.a_eq
  rcases x with ((i | _ | j) | (_ | e)) <;> rcases y with ((k | _ | l) | (_ | f)) <;>
    simp [ρB, he, ha, Int.even_mul, Int.even_pow, parity_simps] <;> split_ifs <;> simp

/-- **The NO direction** (Tang §9): if `X` and `Y` are mutation equivalent, there is an exact cover. -/
theorem main_no (hK : 1 ≤ I.q) (hXY : GMutEquiv I.X I.Y) : I.HasExactCover := by
  obtain ⟨ks, π, hπ⟩ := hXY
  obtain ⟨hold, hfr⟩ := I.classes hK hπ
  have hhg := I.h_ge
  have hB : GIsSkew I.X0 := by rw [X0_eq]; exact MA_skew _ _ _ _ (fun _ _ => by simp)
  have hG2 : ∀ _ : I.Data, 2 ≤ I.G := by
    intro _; have := I.M_eq; simp only [G]; nlinarith
  have hGe : ∀ _ : I.Data, Even I.G := fun _ => ⟨I.M ^ 2, by simp only [G]; ring⟩
  obtain ⟨ks', τ, hrun, hτπ⟩ := unfreeze_forward_perm hB I.X0_even hG2 hGe hπ hold hfr
  have hcl := I.cls_preserved hK hπ
  have hkind : ∀ x, _ := fun x => I.kind_of_cls hK (x := x) (y := τ x) (by rw [← hτπ, hcl])
  have hτ : ClassPres τ :=
    { ctrl := fun i => (hkind _).1 i rfl
      clone := fun j => (hkind _).2.1 j rfl
      q := (hkind _).2.2.1 rfl
      data := fun r => (hkind _).2.2.2 r rfl }
  refine no_direction (h := I.h) (K := I.q) (ρ₀ := I.ρB) (ρY := I.ρY) (by linarith) hK I.m_ge
    ?_ (lam := 2 * I.a * I.M) ?_ (ξ := I.xi) I.dvec_ρB (fun r R hR => I.xi_box r R hR hK)
    I.dvec_ρY (fun S _ hall => I.cover_of_xi hall) hτ ks' ?_
  · have : (I.q : ℤ) + 3 ≤ I.h := by unfold h; linarith
    nlinarith
  · apply ne_of_gt
    rw [I.a_eq, I.M_eq]
    have := I.h_ge
    have h1 : (0 : ℤ) < 2 * I.h := by linarith
    have h2 : (0 : ℤ) < 2 * I.h + 1 := by linarith
    exact mul_pos (mul_pos two_pos h1) h2
  · rw [← X0_eq, ← Y0_eq]; exact hrun

end X3C

/-! ### The YES direction: explicit words in the cubes -/

section Yes

variable {m : ℕ} {D : Type*} [DecidableEq D]

lemma D1_zero {h : ℤ} {S : Finset (Fin m)} {ρ : D → RD m} {k : Fin m}
    (hs : (∀ r, 0 ≤ rowA h S (ρ r) (Sum.inl k)) ∨ (∀ r, rowA h S (ρ r) (Sum.inl k) ≤ 0)) :
    D1 h S ρ k = 0 := by
  funext r r'
  simp only [D1, Matrix.zero_apply]
  apply corr_same_sign
  rcases hs with hs | hs
  · exact Or.inl ⟨hs r, hs r'⟩
  · exact Or.inr ⟨hs r, hs r'⟩

lemma D2_zero {h : ℤ} {S : Finset (Fin m)} {T : Finset (Option (Fin 4))} {ρ : D → RD m}
    {o : Option (Fin 4)}
    (hs : (∀ r, 0 ≤ rowAO h S T (ρ r) (Sum.inr o)) ∨ (∀ r, rowAO h S T (ρ r) (Sum.inr o) ≤ 0)) :
    D2 h S T ρ o = 0 := by
  funext r r'
  simp only [D2, Matrix.zero_apply]
  apply corr_same_sign
  rcases hs with hs | hs
  · exact Or.inl ⟨hs r, hs r'⟩
  · exact Or.inr ⟨hs r, hs r'⟩

/-- Mutating new controls (all `U ≥ 0`): the data-data block stays zero. -/
theorem run_MA_add {h : ℤ} (hh0 : 0 ≤ h) {K : ℕ} {ρ : D → RD m} (hU : ∀ r i, 0 ≤ (ρ r).U i) :
    ∀ (l : List (Fin m)) (S : Finset (Fin m)), l.Nodup → (∀ i ∈ l, i ∉ S) →
      run (MA h K S ρ 0) (l.map Sum.inl) = MA h K (S ∪ l.toFinset) ρ 0
  | [], S, _, _ => by simp [run]
  | k :: l, S, hnd, hl => by
    have hk : k ∉ S := hl k (by simp)
    rw [List.map_cons, run_cons, gmutate_MA hh0, D1_zero (Or.inr fun r => by
      simp [rowA, sg, hk, hU r k]), add_zero]
    have htog : tog S k = insert k S := by simp [tog, hk]
    rw [htog, run_MA_add hh0 hU l (insert k S) (List.nodup_cons.1 hnd).2 ?_]
    · congr 1; ext x; first | (simp; done) | (simp; tauto)
    · intro i hi
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ hi), hl i (by simp [hi])⟩

/-- Undoing controls (all `U ≤ 0`): the data-data block stays zero. -/
theorem run_MA_remove {h : ℤ} (hh0 : 0 ≤ h) {K : ℕ} {ρ : D → RD m} (hU : ∀ r i, (ρ r).U i ≤ 0) :
    ∀ (l : List (Fin m)) (S : Finset (Fin m)), l.Nodup → (∀ i ∈ l, i ∈ S) →
      run (MA h K S ρ 0) (l.map Sum.inl) = MA h K (S \ l.toFinset) ρ 0
  | [], S, _, _ => by simp [run]
  | k :: l, S, hnd, hl => by
    have hk : k ∈ S := hl k (by simp)
    rw [List.map_cons, run_cons, gmutate_MA hh0, D1_zero (Or.inr fun r => by
      simp [rowA, sg, hk, hU r k]), add_zero]
    have htog : tog S k = S.erase k := by simp [tog, hk]
    rw [htog, run_MA_remove hh0 hU l (S.erase k) (List.nodup_cons.1 hnd).2 ?_]
    · congr 1; ext x; first | (simp; done) | (simp; tauto)
    · intro i hi
      exact Finset.mem_erase.2 ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ hi), hl i (by simp [hi])⟩

/-- Mutating new outputs (clone entries `≤ 0`, `q` entries `≥ 0`): the data-data block stays zero. -/
theorem run_MAO_add {h : ℤ} (hh0 : 0 ≤ h) {S : Finset (Fin m)} {ρ : D → RD m}
    (hc : ∀ r, cS h S (ρ r) ≤ 0) (hq : ∀ r, 0 ≤ QS h S (ρ r)) :
    ∀ (l : List (Option (Fin 4))) (T : Finset (Option (Fin 4))), l.Nodup → (∀ o ∈ l, o ∉ T) →
      run (MAO h S T ρ 0) (l.map Sum.inr) = MAO h S (T ∪ l.toFinset) ρ 0
  | [], T, _, _ => by simp [run]
  | o :: l, T, hnd, hl => by
    have ho : o ∉ T := hl o (by simp)
    have hzero : D2 h S T ρ o = 0 := by
      apply D2_zero
      rcases o with _ | j
      · exact Or.inl fun r => by simp [rowAO, zA, tg, ho, hq r]
      · exact Or.inr fun r => by simp [rowAO, zA, tg, ho, hc r]
    rw [List.map_cons, run_cons, gmutate_MAO h S T ρ 0 o hh0, hzero, add_zero]
    have htog : tog T o = insert o T := by simp [tog, ho]
    rw [htog, run_MAO_add hh0 hc hq l (insert o T) (List.nodup_cons.1 hnd).2 ?_]
    · congr 1; ext x; first | (simp; done) | (simp; tauto)
    · intro o' ho'
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun e => (List.nodup_cons.1 hnd).1 (e ▸ ho'), hl o' (by simp [ho'])⟩

lemma RD.ext' {ρ ρ' : RD m} (hU : ρ.U = ρ'.U) (hc : ρ.c = ρ'.c) (hd : ρ.d = ρ'.d) : ρ = ρ' := by
  cases ρ; cases ρ'; simp_all

end Yes

namespace X3C

variable (I : X3C)

/-- At an exact cover the traversal map sends `ρB` to `ρY`. -/
lemma Psi_cover {S : Finset (Fin I.m)} (hS : S.card = I.q)
    (hone : ∀ e, (S.filter fun i => e ∈ I.E i).card = 1) (r : I.Data) :
    Psi I.h S (I.ρB r) = I.ρY r := by
  have ha := I.a_eq
  have hh0 : 0 ≤ I.h := by have := I.h_ge; linarith
  have hM0 : 0 ≤ I.M := by rw [I.M_eq]; linarith
  have hq0 : (0 : ℤ) ≤ I.q := by positivity
  rcases r with _ | e
  · have hcS : cS I.h S (I.ρB none) = -(2 * I.h * I.M * I.q) := by
      simp only [cS, ρB, pos_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * I.M), Finset.sum_const, hS,
        nsmul_eq_mul]; ring
    have hQS : QS I.h S (I.ρB none) = 2 * I.a * I.q * I.M := by
      simp only [QS, ρB, pos_of_nonpos (by linarith : -(2 * I.M) ≤ 0), Finset.sum_const_zero,
        mul_zero, add_zero]
    have hUp : ∀ i, Up I.h S (I.ρB none) i = 2 * I.M := by
      intro i
      unfold Up
      have p1 := mul_nonneg (mul_nonneg hh0 hM0) hq0
      have p2 := mul_nonneg (mul_nonneg hh0 hq0) hM0
      rw [hcS, hQS, pos_of_nonpos (by linarith), pos_of_nonpos (by rw [ha]; linarith)]
      simp only [ρB]; rw [ha]; ring
    apply RD.ext'
    · funext i; simp only [Psi, hUp, ρY]
    · simp only [Psi, hUp, hcS, ρY, pos_of_nonpos (by linarith : -(2 * I.M) ≤ 0),
        Finset.sum_const_zero, mul_zero, add_zero, ha]; ring
    · simp only [Psi, hUp, hQS, ρY, pos_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * I.M),
        Finset.sum_const, hS, nsmul_eq_mul, ha]; ring
  · have hpos : ∀ i, pos (2 * I.M * (if e ∈ I.E i then (1 : ℤ) else 0)) =
        2 * I.M * (if e ∈ I.E i then 1 else 0) := fun i => pos_of_nonneg (by split_ifs <;> simp [hM0])
    have hneg : ∀ i, pos (-(2 * I.M * (if e ∈ I.E i then (1 : ℤ) else 0))) = 0 :=
      fun i => pos_of_nonpos (by split_ifs <;> simp [hM0])
    have hcS : cS I.h S (I.ρB (some e)) = -(2 * I.h * I.M) := by
      simp only [cS, ρB, hpos, sum_ind, hone]; ring
    have hQS : QS I.h S (I.ρB (some e)) = 2 * I.a * I.M := by
      simp only [QS, ρB, hneg, Finset.sum_const_zero, mul_zero, add_zero]
    have hUp : ∀ i, Up I.h S (I.ρB (some e)) i = 2 * I.M * (if e ∈ I.E i then 1 else 0) := by
      intro i
      unfold Up
      rw [hcS, hQS, pos_of_nonpos (by nlinarith), pos_of_nonpos (by rw [ha]; nlinarith)]
      simp only [ρB]; rw [ha]; ring
    apply RD.ext'
    · funext i; simp only [Psi, hUp, ρY]
    · simp only [Psi, hUp, hcS, ρY, hneg, Finset.sum_const_zero, mul_zero, add_zero, ha]; try ring
    · simp only [Psi, hUp, hQS, ρY, hpos, sum_ind, hone, ha]; try ring

/-- Tang's word for an exact cover `S`: the controls of `S`, the four copies and `q`, the controls of
`S` again. -/
noncomputable def coverWord (S : Finset (Fin I.m)) : List (V I.m) :=
  S.toList.map Sum.inl ++ (Finset.univ : Finset (Option (Fin 4))).toList.map Sum.inr ++
    S.toList.map Sum.inl

lemma coverWord_length (S : Finset (Fin I.m)) (hS : S.card = I.q) :
    (I.coverWord S).length = 2 * I.q + 5 := by
  simp [coverWord, hS]; omega

/-- **The YES direction on the old matrices**: the cover word takes `X₀` exactly to `Y₀`. -/
theorem run_coverWord {S : Finset (Fin I.m)} (hS : S.card = I.q)
    (hone : ∀ e, (S.filter fun i => e ∈ I.E i).card = 1) :
    run I.X0 (I.coverWord S) = I.Y0 := by
  have hh0 : 0 ≤ I.h := by have := I.h_ge; linarith
  have hM0 : 0 ≤ I.M := by rw [I.M_eq]; linarith
  have ha := I.a_eq
  have hUB : ∀ r i, 0 ≤ (I.ρB r).U i := by
    rintro (_ | e) i <;> simp only [ρB]
    · linarith
    · split_ifs <;> simp [hM0]
  have hUY : ∀ r i, (I.ρY r).U i ≤ 0 := by
    rintro (_ | e) i <;> simp only [ρY]
    · linarith
    · split_ifs <;> simp [hM0]
  have hc : ∀ r, cS I.h S (I.ρB r) ≤ 0 := by
    intro r
    simp only [cS]
    have : (I.ρB r).c = 0 := by rcases r with _ | e <;> rfl
    rw [this]
    have : 0 ≤ ∑ i ∈ S, pos ((I.ρB r).U i) := Finset.sum_nonneg fun i _ => pos_nonneg _
    nlinarith
  have hq : ∀ r, 0 ≤ QS I.h S (I.ρB r) := by
    intro r
    simp only [QS]
    have : 0 ≤ (I.ρB r).d := by
      rcases r with _ | e <;> simp only [ρB] <;> rw [ha] <;> positivity
    have : 0 ≤ ∑ i ∈ S, pos (-(I.ρB r).U i) := Finset.sum_nonneg fun i _ => pos_nonneg _
    nlinarith
  have hPsi : (fun r => Psi I.h S (I.ρB r)) = I.ρY := funext (I.Psi_cover hS hone)
  unfold coverWord
  rw [run_append, run_append, X0_eq, run_MA_add hh0 hUB _ _ (Finset.nodup_toList S) (by simp),
    Finset.empty_union, Finset.toList_toFinset, ← MAO_empty I.h hS,
    run_MAO_add hh0 hc hq _ _ (Finset.nodup_toList _) (by simp), Finset.empty_union,
    Finset.toList_toFinset, MAO_univ hh0 hS, hPsi, neg_zero]
  unfold run
  rw [gmutateSeq_neg]
  have := run_MA_remove (K := I.q) hh0 hUY S.toList S (Finset.nodup_toList S) (by simp)
  unfold run at this
  rw [this, Finset.toList_toFinset, Finset.sdiff_self, Y0_eq]

/-- **The YES direction** (Tang §9): an exact cover gives `X ~ Y`, with the identity relabelling. -/
theorem main_yes (hcov : I.HasExactCover) : GMutEquiv I.X I.Y := by
  obtain ⟨C, hC⟩ := hcov
  set S := C.map I.emb with hSdef
  have hS : S.card = I.q := by rw [Finset.card_map]; exact I.card_cover hC
  have hone : ∀ e, (S.filter fun i => e ∈ I.E i).card = 1 := by
    intro e
    rw [← hC e, ← Finset.card_map I.emb]
    congr 1
    ext i
    simp only [hSdef, Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hie⟩
      exact ⟨j, ⟨hj, by rw [← E_emb]; exact hie⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hje⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, by rw [E_emb]; exact hje⟩
  have h := I.run_coverWord hS hone
  refine unfreeze_backward (fun _ => I.G) (ks := I.coverWord S) (π' := 1) ?_
  rw [Equiv.Perm.sumCongr_one]
  exact h

end X3C

end TangNP
