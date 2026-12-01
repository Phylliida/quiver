import QuiverMutation.SmallCancel.Words

/-!
# The window certificate for C′(1/6) over `C₂ * C₂ * C₂ * K` (SC-M1, Lemma W)

`docs/small-cancellation/BLUEPRINT-SC.md`, §4.1. Factors `Fac K`: three copies of `C₂` (indices `some i`,
generators `tS i`) and `K` (index `none`). For words `h k` over `{0, 1, 2}` of length `n` and elements `g k ∈ K`,
the relators are `relW (h k) (g k) = t_{h k} · (g k)⁻¹` (`n + 1` syllables).

The *strings* of the relators are their index sequences: `strW h true = h ++ [★]`, `strW h false = ★ :: h.reverse`
(`★ = none` stands for every `K`-syllable; `tᵢ⁻¹ = tᵢ`). `winList h n L` lists the length-`L` cyclic windows of all
`2W` strings at all `n + 1` positions.

**`C6_of_windows`**: if the windows are pairwise distinct and `6 (L + 1) < n + 1`, then the symmetrized closure of
the relators satisfies C′(1/6). (Every piece has length `≤ L + 1`: a longer piece would give a repeated window, hence
two equal rotations, and the two words, having the same first syllable, would coincide.) No condition on the `g k`
is needed for this statement.
-/

namespace SmallCancel

/-- The factors: `C₂` for `some i`, `K` for `none`. -/
def Fac (K : Type) : Option (Fin 3) → Type
  | none => K
  | some _ => Multiplicative (ZMod 2)

instance instGroupFac (K : Type) [Group K] : ∀ i, Group (Fac K i)
  | none => inferInstanceAs (Group K)
  | some _ => inferInstanceAs (Group (Multiplicative (ZMod 2)))

variable {K : Type} [Group K]

/-- The involution `tᵢ`. -/
def tS (i : Fin 3) : Syl (Fac K) := ⟨some i, (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2))⟩

/-- A `K`-syllable. -/
def kS (y : K) : Syl (Fac K) := ⟨none, y⟩

/-- The relator `t_{h₀} ⋯ t_{h_{n-1}} · g⁻¹`. -/
def relW (h : List (Fin 3)) (g : K) : List (Syl (Fac K)) := h.map tS ++ [kS g⁻¹]

/-- The string of a relator (`ε = true`) or of its inverse (`ε = false`); `none` is the `K`-syllable. -/
def strW (h : List (Fin 3)) (ε : Bool) : List (Option (Fin 3)) :=
  if ε then h.map some ++ [none] else none :: h.reverse.map some

/-- The window of length `L` at position `q`. -/
def win (s : List (Option (Fin 3))) (L q : ℕ) : List (Option (Fin 3)) := (s.rotate q).take L

/-- All (relator, orientation, position) triples. -/
def triples (W n : ℕ) : List (Fin W × Bool × ℕ) :=
  (List.finRange W).flatMap fun k => [true, false].flatMap fun ε => (List.range (n + 1)).map fun p => (k, ε, p)

/-- All windows. -/
def winList {W : ℕ} (h : Fin W → List (Fin 3)) (n L : ℕ) : List (List (Option (Fin 3))) :=
  (triples W n).map fun x => win (strW (h x.1) x.2.1) L x.2.2

theorem mem_triples {W n : ℕ} (k : Fin W) (ε : Bool) {p : ℕ} (hp : p < n + 1) : (k, ε, p) ∈ triples W n := by
  simp only [triples, List.mem_flatMap, List.mem_finRange, List.mem_cons, List.mem_map, List.mem_range]
  exact ⟨k, trivial, ε, by cases ε <;> simp, p, hp, rfl⟩

theorem invW_map_fst {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] (l : List (Syl G)) : (invW l).map Sigma.fst = (l.map Sigma.fst).reverse := by
  simp [invW, List.map_reverse, Function.comp_def]

/-- The relator or its inverse. -/
def baseW (h : List (Fin 3)) (g : K) (ε : Bool) : List (Syl (Fac K)) :=
  if ε then relW h g else invW (relW h g)

theorem baseW_map_fst (h : List (Fin 3)) (g : K) (ε : Bool) :
    (baseW h g ε).map Sigma.fst = strW h ε := by
  cases ε
  · simp only [baseW, strW, Bool.false_eq_true, if_false, invW_map_fst, relW, List.map_append,
      List.map_map, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_reverse]
    rfl
  · simp only [baseW, strW, if_true, relW, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl

theorem length_baseW (h : List (Fin 3)) (g : K) (ε : Bool) : (baseW h g ε).length = h.length + 1 := by
  have := congrArg List.length (baseW_map_fst h g ε)
  rw [List.length_map] at this
  rw [this]
  cases ε <;> simp [strW]

/-! ### Words of the symmetrized closure coming from one rotation -/

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

theorem SymmOf.length_ge {ρ r : List (Syl G)} (h : SymmOf ρ r) : ρ.length ≤ r.length := by
  rcases h with rfl | ⟨i, x, y, t, rfl, -, -, rfl⟩
  · exact le_rfl
  · simp

theorem SymmOf.getElem?_eq {ρ r : List (Syl G)} (h : SymmOf ρ r) {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j < ρ.length) : r[j]? = ρ[j]? := by
  rcases h with rfl | ⟨i, x, y, t, rfl, -, -, rfl⟩
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [List.length_cons] at hj
    simp only [List.getElem?_cons_succ]
    exact List.getElem?_append_left (by omega)

theorem SymmOf.eq_of_head {ρ r r' : List (Syl G)} (h : SymmOf ρ r) (h' : SymmOf ρ r')
    (h0 : r[0]? = r'[0]?) : r = r' := by
  rcases h with h | ⟨i, x, y, t, hρ, hy1, -, hr⟩ <;>
    rcases h' with h' | ⟨i', x', y', t', hρ', hy1', -, hr'⟩
  · rw [h, h']
  · rw [h, hρ', hr'] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h0
    exact absurd (mul_eq_right.1 h0.symm) (inv_ne_one.2 hy1')
  · rw [h', hρ, hr] at h0
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h0
    exact absurd (mul_eq_right.1 h0) (inv_ne_one.2 hy1)
  · rw [hρ] at hρ'
    obtain ⟨he1, rfl⟩ := List.cons.inj hρ'
    obtain ⟨rfl, hx⟩ := Sigma.mk.inj he1
    have hx' := eq_of_heq hx
    subst hx'
    rw [hr, hr'] at h0 ⊢
    simp only [List.getElem?_cons_zero, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
      mul_left_inj, inv_inj] at h0
    rw [h0]

/-! ### Lemma W -/

/-- **Lemma W** (core): distinct windows and `6 (L + 1) < n + 1` give C′(1/6). -/
theorem C6_of_windowInj {W n L : ℕ} (h : Fin W → List (Fin 3)) (g : Fin W → K)
    (hn : ∀ k, (h k).length = n)
    (hinj : ∀ (k₁ k₂ : Fin W) (ε₁ ε₂ : Bool) (p₁ p₂ : ℕ), p₁ < n + 1 → p₂ < n + 1 →
      win (strW (h k₁) ε₁) L p₁ = win (strW (h k₂) ε₂) L p₂ → k₁ = k₂ ∧ ε₁ = ε₂ ∧ p₁ = p₂)
    (hL : 6 * (L + 1) < n + 1) :
    C6 (symmClosure (List.ofFn fun k => relW (h k) (g k))) := by
  -- description of the elements
  have hdesc : ∀ r ∈ symmClosure (List.ofFn fun k => relW (h k) (g k)),
      ∃ (k : Fin W) (ε : Bool) (p : ℕ), SymmOf ((baseW (h k) (g k) ε).rotate p) r := by
    rintro r ⟨r₀, hr₀, ε, p, hρ⟩
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hr₀
    exact ⟨k, ε, p, hρ⟩
  have hlenρ : ∀ (k : Fin W) (ε : Bool) (p : ℕ), ((baseW (h k) (g k) ε).rotate p).length = n + 1 := by
    intro k ε p
    rw [List.length_rotate, length_baseW, hn]
  intro r hr
  obtain ⟨k, ε, p, hρ⟩ := hdesc r hr
  have hrlen : n + 1 ≤ r.length := (hlenρ k ε p) ▸ hρ.length_ge
  refine ⟨by omega, ?_⟩
  intro b c _ hpiece
  by_cases hb : b.length ≤ L + 1
  · omega
  exfalso
  obtain ⟨r₁, hr₁, r₂, hr₂, hne, c₁, c₂, h₁, h₂⟩ := hpiece
  obtain ⟨k₁, ε₁, p₁, hρ₁⟩ := hdesc r₁ hr₁
  obtain ⟨k₂, ε₂, p₂, hρ₂⟩ := hdesc r₂ hr₂
  set s₁ := strW (h k₁) ε₁ with hs₁
  set s₂ := strW (h k₂) ε₂ with hs₂
  have hs₁len : s₁.length = n + 1 := by
    rw [hs₁, ← baseW_map_fst _ (g k₁), List.length_map, length_baseW, hn]
  have hs₂len : s₂.length = n + 1 := by
    rw [hs₂, ← baseW_map_fst _ (g k₂), List.length_map, length_baseW, hn]
  -- the first `L + 1` syllables agree
  have hagree : ∀ j, j ≤ L → r₁[j]? = r₂[j]? := by
    intro j hj
    rw [h₁.getElem?_eq (by omega), h₂.getElem?_eq (by omega)]
  -- hence the strings agree on positions `1 … L`
  have hsym : ∀ j, 1 ≤ j → j ≤ L → s₁[(j + p₁) % (n + 1)]? = s₂[(j + p₂) % (n + 1)]? := by
    intro j hj1 hjL
    have hjn : j < n + 1 := by omega
    have e₁ := hρ₁.getElem?_eq hj1 (by rw [hlenρ]; exact hjn)
    have e₂ := hρ₂.getElem?_eq hj1 (by rw [hlenρ]; exact hjn)
    have e := congrArg (Option.map Sigma.fst) ((e₁.symm.trans (hagree j hjL)).trans e₂)
    rw [← List.getElem?_map, ← List.getElem?_map, List.map_rotate, List.map_rotate, baseW_map_fst,
      baseW_map_fst, List.getElem?_rotate (by rw [← hs₁, hs₁len]; exact hjn),
      List.getElem?_rotate (by rw [← hs₂, hs₂len]; exact hjn)] at e
    rw [← hs₁, ← hs₂, hs₁len, hs₂len] at e
    exact e
  -- equal windows
  have hwin_eq : win s₁ L ((p₁ + 1) % (n + 1)) = win s₂ L ((p₂ + 1) % (n + 1)) := by
    simp only [win]
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hi
    · have hin : i < n + 1 := by omega
      rw [List.getElem?_rotate (by rw [hs₁len]; exact hin), List.getElem?_rotate (by rw [hs₂len]; exact hin),
        hs₁len, hs₂len]
      have h1 := hsym (i + 1) (by omega) (by omega)
      rw [show (i + 1 + p₁) = i + (p₁ + 1) by ring, show (i + 1 + p₂) = i + (p₂ + 1) by ring,
        ← Nat.add_mod_mod, ← Nat.add_mod_mod (i) (p₂ + 1)] at h1
      exact h1
    · rfl
  obtain ⟨rfl, rfl, hp⟩ := hinj k₁ k₂ ε₁ ε₂ _ _ (Nat.mod_lt (p₁ + 1) (Nat.succ_pos n))
    (Nat.mod_lt (p₂ + 1) (Nat.succ_pos n)) hwin_eq
  -- equal rotations
  have hpp : p₁ % (n + 1) = p₂ % (n + 1) := by
    have := Nat.ModEq.add_right_cancel' 1 (show (p₁ + 1) ≡ (p₂ + 1) [MOD n + 1] from hp)
    exact this
  have hρeq : (baseW (h k₁) (g k₁) ε₁).rotate p₁ = (baseW (h k₁) (g k₁) ε₁).rotate p₂ := by
    rw [← List.rotate_mod, ← List.rotate_mod (l := baseW (h k₁) (g k₁) ε₁) (n := p₂), length_baseW, hn, hpp]
  rw [hρeq] at hρ₁
  exact hne (hρ₁.eq_of_head hρ₂ (hagree 0 (Nat.zero_le _)))

/-- **Lemma W**: if all windows are pairwise distinct and `6 (L + 1) < n + 1`, then C′(1/6) holds. -/
theorem C6_of_windows {W n L : ℕ} (h : Fin W → List (Fin 3)) (g : Fin W → K)
    (hn : ∀ k, (h k).length = n) (hwin : (winList h n L).Nodup) (hL : 6 * (L + 1) < n + 1) :
    C6 (symmClosure (List.ofFn fun k => relW (h k) (g k))) := by
  refine C6_of_windowInj h g hn ?_ hL
  intro k₁ k₂ ε₁ ε₂ p₁ p₂ h1 h2 he
  have := List.inj_on_of_nodup_map hwin (mem_triples k₁ ε₁ h1) (mem_triples k₂ ε₂ h2) he
  simpa only [Prod.mk.injEq] using this

/-- The triples of two relators. -/
def triples2 {W : ℕ} (k₁ k₂ : Fin W) (n : ℕ) : List (Fin W × Bool × ℕ) :=
  ([k₁] ++ (if k₁ = k₂ then [] else [k₂])).flatMap fun k =>
    [true, false].flatMap fun ε => (List.range (n + 1)).map fun p => (k, ε, p)

/-- The windows of two relators (the certificate is checked pair by pair). -/
def winList2 {W : ℕ} (h : Fin W → List (Fin 3)) (n L : ℕ) (k₁ k₂ : Fin W) : List (List (Option (Fin 3))) :=
  (triples2 k₁ k₂ n).map fun x => win (strW (h x.1) x.2.1) L x.2.2

theorem mem_triples2 {W n : ℕ} (k₁ k₂ : Fin W) {k : Fin W} (hk : k = k₁ ∨ k = k₂) (ε : Bool) {p : ℕ}
    (hp : p < n + 1) : (k, ε, p) ∈ triples2 k₁ k₂ n := by
  simp only [triples2, List.mem_flatMap, List.mem_cons, List.mem_map, List.mem_range]
  refine ⟨k, ?_, ε, by cases ε <;> simp, p, hp, rfl⟩
  rcases hk with rfl | rfl
  · simp
  · by_cases h12 : k₁ = k
    · subst h12; simp
    · simp [h12]

/-- **Lemma W**, pairwise form: the windows of every pair of relators are pairwise distinct. -/
theorem C6_of_windows2 {W n L : ℕ} (h : Fin W → List (Fin 3)) (g : Fin W → K)
    (hn : ∀ k, (h k).length = n) (hwin : ∀ k₁ k₂, k₁ ≤ k₂ → (winList2 h n L k₁ k₂).Nodup)
    (hL : 6 * (L + 1) < n + 1) :
    C6 (symmClosure (List.ofFn fun k => relW (h k) (g k))) := by
  refine C6_of_windowInj h g hn ?_ hL
  intro k₁ k₂ ε₁ ε₂ p₁ p₂ h1 h2 he
  rcases le_total k₁ k₂ with hk | hk
  · have := List.inj_on_of_nodup_map (hwin k₁ k₂ hk) (mem_triples2 k₁ k₂ (Or.inl rfl) ε₁ h1)
      (mem_triples2 k₁ k₂ (Or.inr rfl) ε₂ h2) he
    simpa only [Prod.mk.injEq] using this
  · have := List.inj_on_of_nodup_map (hwin k₂ k₁ hk) (mem_triples2 k₂ k₁ (Or.inr rfl) ε₁ h1)
      (mem_triples2 k₂ k₁ (Or.inl rfl) ε₂ h2) he
    simpa only [Prod.mk.injEq] using this

end SmallCancel
