import QuiverMutation.BooneDeg.TowerBritton

/-!
# BOONEDEG, part A8: the outer HNN extension `⟨P, k | k m = m k (m ∈ M)⟩` with block-membership answers

For a group `P`, a subgroup `M`, the HNN extension `HNNExtension P M M (MulEquiv.refl M)`, segment values
`h 0, …, h m` and signs `εs` (`k^{εₖ}` between segment `k` and `k + 1`), the stack reduction `kRun memF εs`
pinches `k^ε B k^{-ε}` whenever `memF a b` says that the block `B = h a ⋯ h b` lies in `M`.

**`kRun_iff`**: if `memF` answers correctly on blocks, the word is trivial iff no `k` survives and
`h 0 ⋯ h m = 1` (Britton's lemma for the outer extension).
-/

namespace BooneDeg

open HNNExtension

variable {P : Type} [Group P] (M : Subgroup P) (h : ℕ → P)

/-- The product of the block `h a ⋯ h b`. -/
def blockP (a b : ℕ) : P := ((List.range' a (b + 1 - a)).map h).prod

theorem blockP_self (a : ℕ) : blockP h a a = h a := by simp [blockP]

theorem blockP_append {a b c : ℕ} (hab : a ≤ b + 1) (hbc : b ≤ c) :
    blockP h a b * blockP h (b + 1) c = blockP h a c := by
  unfold blockP
  rw [← List.prod_append, ← List.map_append]
  congr 2
  calc List.range' a (b + 1 - a) ++ List.range' (b + 1) (c + 1 - (b + 1))
      = List.range' a (b + 1 - a) ++ List.range' (a + (b + 1 - a)) (c + 1 - (b + 1)) := by
        congr 2; omega
    _ = List.range' a ((b + 1 - a) + (c + 1 - (b + 1))) := by
        rw [List.range'_append_1]
    _ = List.range' a (c + 1 - a) := by congr 1; omega

theorem blockP_succ {a b : ℕ} (hab : a ≤ b + 1) : blockP h a b * h (b + 1) = blockP h a (b + 1) := by
  have := blockP_append h hab (Nat.le_succ b)
  rwa [blockP_self] at this

theorem blockP_merge {a' a i : ℕ} (h1 : a' ≤ a) (h2 : 1 ≤ a) (h3 : a ≤ i) :
    blockP h a' (a - 1) * blockP h a (i - 1) * h i = blockP h a' i := by
  have e1 := blockP_append h (a := a') (b := a - 1) (c := i - 1) (by omega) (by omega)
  rw [Nat.sub_add_cancel h2] at e1
  rw [e1]
  have e2 := blockP_succ h (a := a') (b := i - 1) (by omega)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)] at e2

/-- `k^{±1}`. -/
def kt (ε : Bool) : HNNExtension P M M (MulEquiv.refl M) := if ε then t else t⁻¹

/-- The stack: head block, entries `(sign, block)` top first. -/
abbrev KStk := (ℕ × ℕ) × List (Bool × (ℕ × ℕ))

variable (memF : ℕ → ℕ → Bool)

/-- Process segment `i` preceded by `k^ε`. -/
def kStep (μ : KStk) (i : ℕ) (ε : Bool) : KStk :=
  match μ.2 with
  | [] => (μ.1, [(ε, (i, i))])
  | (ε', (a, b)) :: rest =>
    if ε = !ε' ∧ memF a b = true then
      match rest with
      | [] => ((μ.1.1, i), [])
      | (ε'', (a', _)) :: r => (μ.1, (ε'', (a', i)) :: r)
    else (μ.1, (ε, (i, i)) :: (ε', (a, b)) :: rest)

/-- Run over the signs, segments `i, i+1, …`. -/
def kRunAux : ℕ → List Bool → KStk → KStk
  | _, [], μ => μ
  | i, ε :: rest, μ => kRunAux (i + 1) rest (kStep memF μ i ε)

def kRun (εs : List Bool) : KStk := kRunAux memF 1 εs ((0, 0), [])

/-! ### Invariants -/

/-- The blocks (head first) are contiguous from `0` and end at `j`. -/
def Contig (hd : ℕ × ℕ) : List (Bool × (ℕ × ℕ)) → ℕ → Prop
  | [], j => hd.1 = 0 ∧ hd.2 = j
  | (_, (a, b)) :: rest, j => b = j ∧ a ≤ b ∧ 1 ≤ a ∧ Contig hd rest (a - 1)

/-- No pinch between consecutive entries (top first). -/
def RedK (l : List (Bool × (ℕ × ℕ))) : Prop :=
  l.IsChain fun y x => ¬ (y.1 = !x.1 ∧ blockP h x.2.1 x.2.2 ∈ M)

/-- The value of a stack. -/
def valKS (μ : KStk) : HNNExtension P M M (MulEquiv.refl M) :=
  of (blockP h μ.1.1 μ.1.2) * (μ.2.reverse.map fun e => kt M e.1 * of (blockP h e.2.1 e.2.2)).prod

/-- The value of the input from segment `i` on (after `h (i-1)`). -/
def valFrom : ℕ → List Bool → HNNExtension P M M (MulEquiv.refl M)
  | _, [] => 1
  | i, ε :: rest => kt M ε * of (h i) * valFrom (i + 1) rest

variable {M h memF}

theorem kt_comm {B : P} (hB : B ∈ M) (ε : Bool) :
    kt M ε * of B * kt M (!ε) = (of B : HNNExtension P M M (MulEquiv.refl M)) := by
  have h1 : (t : HNNExtension P M M (MulEquiv.refl M)) * of B = of B * t := by
    simpa using t_mul_of (φ := MulEquiv.refl M) ⟨B, hB⟩
  cases ε
  · simp only [kt, Bool.false_eq_true, if_false, Bool.not_false, if_true]
    rw [mul_assoc, ← h1, inv_mul_cancel_left]
  · simp only [kt, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [h1, mul_inv_cancel_right]

theorem kStep_spec (hF : ∀ a b, memF a b = true ↔ blockP h a b ∈ M) {μ : KStk} {i : ℕ} (hi : 1 ≤ i)
    (hc : Contig μ.1 μ.2 (i - 1)) (hr : RedK M h μ.2) (ε : Bool) :
    Contig (kStep memF μ i ε).1 (kStep memF μ i ε).2 i ∧ RedK M h (kStep memF μ i ε).2 ∧
      valKS M h (kStep memF μ i ε) = valKS M h μ * kt M ε * of (h i) := by
  obtain ⟨hd, l⟩ := μ
  rcases l with _ | ⟨⟨ε', a, b⟩, rest⟩
  · simp only [kStep]
    refine ⟨⟨rfl, le_rfl, hi, hc⟩, List.isChain_singleton _, ?_⟩
    simp [valKS, blockP_self, mul_assoc]
  · obtain ⟨hb, hab, ha1, hcr⟩ := hc
    subst hb
    simp only [kStep]
    split_ifs with hp
    · obtain ⟨rfl, hm⟩ := hp
      have hB := (hF a (i - 1)).1 hm
      rcases rest with _ | ⟨⟨ε'', a', b'⟩, r⟩
      · simp only [Contig] at hcr
        obtain ⟨h1, h2⟩ := hcr
        refine ⟨⟨h1, rfl⟩, List.isChain_nil, ?_⟩
        simp only [valKS, List.reverse_nil, List.map_nil, List.prod_nil, mul_one, List.reverse_cons,
          List.nil_append, List.map_cons, List.prod_cons]
        rw [← blockP_merge h (a' := hd.1) (a := a) (i := i) (by omega) ha1 (by omega), ← h2,
          _root_.map_mul, _root_.map_mul]
        conv_lhs => rw [← kt_comm hB ε']
        simp only [mul_assoc]
      · obtain ⟨hb', hab', ha1', hcr'⟩ := hcr
        subst hb'
        refine ⟨⟨rfl, by omega, ha1', hcr'⟩, ?_, ?_⟩
        · have := (List.isChain_cons.1 hr).2
          show List.IsChain _ ((ε'', a', i) :: r)
          rw [List.isChain_cons] at this ⊢
          exact ⟨fun y hy => by simpa using this.1 y hy, this.2⟩
        · dsimp only
          simp only [valKS, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.prod_append, List.prod_cons, List.prod_nil, mul_one]
          rw [← blockP_merge h (a' := a') (a := a) (i := i) (by omega) ha1 (by omega),
            _root_.map_mul, _root_.map_mul]
          conv_lhs => rw [← kt_comm hB ε']
          simp only [mul_assoc]
    · refine ⟨⟨rfl, le_rfl, hi, rfl, hab, ha1, hcr⟩, ?_, ?_⟩
      · refine List.isChain_cons.2 ⟨?_, hr⟩
        intro y hy
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hy
        rintro ⟨h1, h2⟩
        exact hp ⟨h1, (hF a (i - 1)).2 h2⟩
      · simp [valKS, blockP_self, mul_assoc]

theorem kRunAux_spec (hF : ∀ a b, memF a b = true ↔ blockP h a b ∈ M) :
    ∀ (εs : List Bool) (i : ℕ) (μ : KStk), 1 ≤ i → Contig μ.1 μ.2 (i - 1) → RedK M h μ.2 →
      Contig (kRunAux memF i εs μ).1 (kRunAux memF i εs μ).2 (i - 1 + εs.length) ∧
        RedK M h (kRunAux memF i εs μ).2 ∧
        valKS M h (kRunAux memF i εs μ) = valKS M h μ * valFrom M h i εs
  | [], i, μ, _, hc, hr => ⟨by simpa [kRunAux] using hc, hr, by simp [kRunAux, valFrom]⟩
  | ε :: rest, i, μ, hi, hc, hr => by
    obtain ⟨hc', hr', hv'⟩ := kStep_spec hF hi hc hr ε
    obtain ⟨h1, h2, h3⟩ := kRunAux_spec hF rest (i + 1) (kStep memF μ i ε) (by omega)
      (by simpa using hc') hr'
    refine ⟨?_, h2, ?_⟩
    · have e : i - 1 + (ε :: rest).length = i + 1 - 1 + rest.length := by simp; omega
      rw [e]; exact h1
    simp only [kRunAux]
    rw [h3, hv', valFrom]
    simp only [mul_assoc]

theorem kt_eq (ε : Bool) : kt M ε = (t : HNNExtension P M M (MulEquiv.refl M)) ^ ((uB ε : ℤˣ) : ℤ) := by
  cases ε <;> simp [kt, uB]

/-- **The outer word problem.** -/
theorem kRun_iff (hF : ∀ a b, memF a b = true ↔ blockP h a b ∈ M) (εs : List Bool) :
    of (h 0) * valFrom M h 1 εs = 1 ↔ (kRun memF εs).2 = [] ∧ blockP h 0 εs.length = 1 := by
  obtain ⟨hc, hr, hv⟩ := kRunAux_spec hF εs 1 ((0, 0), []) le_rfl ⟨rfl, rfl⟩ List.isChain_nil
  have hv0 : valKS M h (((0, 0), []) : KStk) = of (h 0) := by simp [valKS, blockP_self]
  rw [hv0] at hv
  simp only [Nat.sub_self, Nat.zero_add] at hc
  rw [← hv]
  set μ := kRunAux memF 1 εs ((0, 0), [])
  change valKS M h μ = 1 ↔ μ.2 = [] ∧ _
  constructor
  · intro h1
    by_cases hne : μ.2 = []
    · refine ⟨hne, ?_⟩
      have hc' := hc
      rw [hne] at hc'
      obtain ⟨e1, e2⟩ := hc'
      have : valKS M h μ = of (blockP h μ.1.1 μ.1.2) := by simp [valKS, hne]
      rw [this, e1, e2] at h1
      exact of_injective _ (by rw [h1, map_one])
    · exfalso
      have hchain : (μ.2.reverse.map fun e => (uB e.1, blockP h e.2.1 e.2.2)).IsChain
          (fun a b => a.2 ∈ toSubgroup M M a.1 → a.1 = b.1) := by
        rw [List.isChain_map, List.isChain_reverse]
        refine hr.imp fun y x hyx hm => ?_
        have hm' : blockP h x.2.1 x.2.2 ∈ M := by
          cases hx : x.1 <;> simpa [hx, uB, toSubgroup] using hm
        cases hx : x.1 <;> cases hy : y.1 <;> simp_all
      let w : NormalWord.ReducedWord P M M := ⟨blockP h μ.1.1 μ.1.2, _, hchain⟩
      have hw : w.prod (MulEquiv.refl M) = valKS M h μ := by
        simp only [NormalWord.ReducedWord.prod, w, valKS, List.map_map]
        congr 2
        apply List.map_congr_left
        intro e _
        simp [kt_eq]
      have := ReducedWord.toList_eq_nil_of_mem_of_range (MulEquiv.refl M) w
        (by rw [hw, h1]; exact ⟨1, map_one _⟩)
      simp [w] at this
      exact hne this
  · rintro ⟨hne, h1⟩
    have hc' := hc
    rw [hne] at hc'
    obtain ⟨e1, e2⟩ := hc'
    simp [valKS, hne, e1, e2, h1]

/-! ### Only blocks inside the word are queried -/

theorem kStep_contig {μ : KStk} {i : ℕ} (hi : 1 ≤ i) (hc : Contig μ.1 μ.2 (i - 1)) (ε : Bool) :
    Contig (kStep memF μ i ε).1 (kStep memF μ i ε).2 i := by
  obtain ⟨hd, l⟩ := μ
  rcases l with _ | ⟨⟨ε', a, b⟩, rest⟩
  · exact ⟨rfl, le_rfl, hi, hc⟩
  · obtain ⟨hb, hab, ha1, hcr⟩ := hc
    subst hb
    simp only [kStep]
    split_ifs with hp
    · rcases rest with _ | ⟨⟨ε'', a', b'⟩, r⟩
      · exact ⟨hcr.1, rfl⟩
      · obtain ⟨hb', hab', ha1', hcr'⟩ := hcr
        exact ⟨rfl, by omega, ha1', hcr'⟩
    · exact ⟨rfl, le_rfl, hi, rfl, hab, ha1, hcr⟩

theorem kRunAux_congr {memF₁ memF₂ : ℕ → ℕ → Bool} (N : ℕ)
    (hN : ∀ a b, a ≤ b → b ≤ N → memF₁ a b = memF₂ a b) :
    ∀ (εs : List Bool) (i : ℕ) (μ : KStk), 1 ≤ i → Contig μ.1 μ.2 (i - 1) → i - 1 + εs.length ≤ N →
      kRunAux memF₁ i εs μ = kRunAux memF₂ i εs μ
  | [], _, _, _, _, _ => rfl
  | ε :: rest, i, μ, hi, hc, hlen => by
    have hstep : kStep memF₁ μ i ε = kStep memF₂ μ i ε := by
      obtain ⟨hd, l⟩ := μ
      rcases l with _ | ⟨⟨ε', a, b⟩, rest'⟩
      · rfl
      · obtain ⟨hb, hab, -, -⟩ := hc
        simp only [kStep]
        rw [hN a b hab (by simp at hlen; omega)]
    simp only [kRunAux]
    rw [hstep]
    exact kRunAux_congr N hN rest (i + 1) _ (by omega) (by simpa using kStep_contig hi hc ε)
      (by simp at hlen ⊢; omega)

theorem kRun_congr {memF₁ memF₂ : ℕ → ℕ → Bool} (εs : List Bool)
    (hN : ∀ a b, a ≤ b → b ≤ εs.length → memF₁ a b = memF₂ a b) : kRun memF₁ εs = kRun memF₂ εs :=
  kRunAux_congr εs.length hN εs 1 _ le_rfl ⟨rfl, rfl⟩ (by simp)

end BooneDeg
