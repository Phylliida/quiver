import QuiverMutation.TLPRank4.TwoIndexSlot

/-!
# Two-index words in arbitrary rank, III: the pair conditions (TLP5, M1)

[P10-PROOF, "Computing the whole table for the two-index restriction"]. On a line with constant
central weight `r > 0` and central formal degree `0`, the constraints on the centre heights come
from *sources*: the initial heights (`pin`), the edge constraints of a position (`edge t`) and the
end constraints of the final position (`fin q`). Each source gives unary bounds on its slots.

* `Cond`: the constants hold everywhere and every lower bound of a source is at most every upper
  bound of a source (admissible pair: at most one final position) plus the chain bound `dch`.
* **`IsLine.wsol_of_cond`** (sufficiency): `Cond` gives a realization of *every* walk from the
  initial heights (pairwise lemma for the sources of the walk, then `wsol_of_fun`).
* **`IsLine.condW_of_tests`** (necessity): the realizations of the test words `testW A B`
  (`0 → A → B`) with `|A|, |B| ≤ N` give `CondW N`, the conditions for sources in `[-N, N]`.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- The sources of slot constraints. -/
inductive Src where
  | pin : Src
  | edge : ℤ → Src
  | fin : ℤ → Src

/-- The position of a source. -/
def Src.pos : Src → ℤ
  | .pin => 0
  | .edge t => t
  | .fin q => q

/-- Admissible pairs: at most one final position. -/
def Src.Adm : Src → Src → Prop
  | .fin q, .fin q' => q = q'
  | _, _ => True

/-- Every lower bound is at most every upper bound plus the chain bound. -/
def PairOK (Lo Up : List (ℤ × ℤ)) : Prop := ∀ x ∈ Lo, ∀ y ∈ Up, x.2 ≤ y.2 + dch y.1 x.1

section Sources

variable (Bt : ℤ → Mat n) (Gt : ℤ → Fin n → Fin n → ℤ) (c : ℤ → Fin n) (a₀ b₀ : ℤ)

/-- Lower bounds of a source. -/
def lowS : Src → List (ℤ × ℤ)
  | .pin => [(0, a₀), (1, b₀)]
  | .edge t => lowsOf c t (edgeCons (Bt t) (Gt t))
  | .fin q => lowsOf c q (endCons (Bt q) (Gt q))

/-- Upper bounds of a source. -/
def upS : Src → List (ℤ × ℤ)
  | .pin => [(0, a₀), (1, b₀)]
  | .edge t => upsOf c t (edgeCons (Bt t) (Gt t))
  | .fin q => upsOf c q (endCons (Bt q) (Gt q))

/-- The constants of a position. -/
def KOK (t : ℤ) : Prop :=
  ConstOK c t (edgeCons (Bt t) (Gt t)) ∧ ConstOK c t (endCons (Bt t) (Gt t))

/-- **The pair conditions.** -/
def Cond : Prop :=
  (∀ t, KOK Bt Gt c t) ∧
    ∀ σ τ : Src, σ.Adm τ → PairOK (lowS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ τ)

/-- The pair conditions for sources in the window `[-N, N]`. -/
def CondW (N : ℤ) : Prop :=
  (∀ t, |t| ≤ N → KOK Bt Gt c t) ∧
    ∀ σ τ : Src, |σ.pos| ≤ N → |τ.pos| ≤ N → σ.Adm τ →
      PairOK (lowS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ τ)

/-- `h` satisfies the bounds of a source. -/
def SatSrc (σ : Src) (h : ℤ → ℤ) : Prop :=
  (∀ x ∈ lowS Bt Gt c a₀ b₀ σ, x.2 ≤ h x.1) ∧ (∀ y ∈ upS Bt Gt c a₀ b₀ σ, h y.1 ≤ y.2)

lemma slot_range {σ : Src} {x : ℤ × ℤ}
    (hx : x ∈ lowS Bt Gt c a₀ b₀ σ ∨ x ∈ upS Bt Gt c a₀ b₀ σ) :
    σ.pos ≤ x.1 ∧ x.1 ≤ σ.pos + 1 := by
  have so : ∀ t (v : Fin n), t ≤ slotOf c t v ∧ slotOf c t v ≤ t + 1 := fun t v => by
    unfold slotOf; split_ifs <;> omega
  cases σ with
  | pin =>
    simp only [lowS, upS, List.mem_cons, List.mem_nil_iff, or_false, or_self] at hx
    rcases hx with rfl | rfl <;> simp [Src.pos]
  | edge t =>
    simp only [lowS, upS] at hx
    rcases hx with hx | hx
    · obtain ⟨y, -, -, -, rfl⟩ := (mem_lowsOf c).1 hx; exact so t _
    · obtain ⟨y, -, -, -, rfl⟩ := (mem_upsOf c).1 hx; exact so t _
  | fin q =>
    simp only [lowS, upS] at hx
    rcases hx with hx | hx
    · obtain ⟨y, -, -, -, rfl⟩ := (mem_lowsOf c).1 hx; exact so q _
    · obtain ⟨y, -, -, -, rfl⟩ := (mem_upsOf c).1 hx; exact so q _

/-- A chain satisfying two sources inside its interval gives their pair condition. -/
lemma pairOK_of_chain {α β : ℤ} {h : ℤ → ℤ} (hc : ChainOn α β h) {σ τ : Src}
    (hσ : SatSrc Bt Gt c a₀ b₀ σ h) (hτ : SatSrc Bt Gt c a₀ b₀ τ h) (h1 : α ≤ σ.pos)
    (h2 : σ.pos + 1 ≤ β) (h3 : α ≤ τ.pos) (h4 : τ.pos + 1 ≤ β) :
    PairOK (lowS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ τ) := by
  intro x hx y hy
  have rx := slot_range Bt Gt c a₀ b₀ (Or.inl hx)
  have ry := slot_range Bt Gt c a₀ b₀ (Or.inr hy)
  have := chain_sound hc (i := x.1) (j := y.1) (by omega) (by omega) (by omega) (by omega)
  have := hσ.1 x hx; have := hτ.2 y hy
  linarith

end Sources

/-! ### Walk ranges -/

section Range

variable (c : ℤ → Fin n)

lemma WIn.mono {L R L' R' : ℤ} (hL : L' ≤ L) (hR : R ≤ R') :
    ∀ (w : List (Fin n)) (t : ℤ), WIn c L R t w → WIn c L' R' t w
  | [], _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | _ :: w, _, ⟨h1, h2, h3⟩ => ⟨by omega, by omega, WIn.mono hL hR w _ h3⟩

lemma exists_WIn : ∀ (w : List (Fin n)) (t : ℤ), ∃ L R, WIn c L R t w
  | [], t => ⟨t, t, le_rfl, le_rfl⟩
  | l :: w, t => by
    obtain ⟨L, R, h⟩ := exists_WIn w (wstep c t l)
    exact ⟨min L t, max R t, min_le_right _ _, le_max_right _ _,
      WIn.mono c (min_le_left _ _) (le_max_left _ _) w _ h⟩

lemma WIn.wend_mem {L R : ℤ} : ∀ (w : List (Fin n)) (t : ℤ), WIn c L R t w →
    L ≤ wend c t w ∧ wend c t w ≤ R
  | [], _, h => h
  | _ :: w, _, ⟨_, _, h⟩ => WIn.wend_mem w _ h

end Range

/-! ### Sufficiency and necessity on a line -/

namespace IsLine

variable {Bt : ℤ → Mat n} {Gt : ℤ → Fin n → Fin n → ℤ} {c : ℤ → Fin n} (L : IsLine Bt Gt c)
  {r : ℤ} (hR : ∀ t, Bt t (c t) (c (t + 1)) = r) (hr : 0 < r)
  (hG0 : ∀ t, Gt t (c t) (c (t + 1)) = 0) (a₀ b₀ : ℤ)
include L hR hr hG0

lemma central_of_ledge {t : ℤ} {h : ℤ → ℤ} (hE : LEdge Bt Gt c t (h t) (h (t + 1))) :
    0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1 := by
  have := hE (c t) (c (t + 1)) (by rw [hR]; exact hr)
  have e1 : cenH c t (h t) (h (t + 1)) (c t) = h t := by simp [cenH]
  have e2 : cenH c t (h t) (h (t + 1)) (c (t + 1)) = h (t + 1) := by
    simp [cenH, L.ne t]
  rw [e1, e2, hG0] at this
  constructor <;> linarith [this.1, this.2]

lemma satSrc_of_ledge {t : ℤ} {h : ℤ → ℤ} (hE : LEdge Bt Gt c t (h t) (h (t + 1))) :
    SatSrc Bt Gt c a₀ b₀ (.edge t) h ∧ ConstOK c t (edgeCons (Bt t) (Gt t)) := by
  have := (satAll_slot c t _ h).1 (satAll_edgeCons.2 hE)
  exact ⟨⟨this.1, this.2.1⟩, this.2.2.1⟩

lemma ledge_of_satSrc {t : ℤ} {h : ℤ → ℤ} (hS : SatSrc Bt Gt c a₀ b₀ (.edge t) h)
    (hK : ConstOK c t (edgeCons (Bt t) (Gt t)))
    (hch : 0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1) : LEdge Bt Gt c t (h t) (h (t + 1)) :=
  satAll_edgeCons.1 ((satAll_slot c t _ h).2
    ⟨hS.1, hS.2, hK, L.diffSat_edge (by rw [hR]; exact hr) (hG0 t) hch⟩)

lemma satSrc_of_lend {t : ℤ} {h : ℤ → ℤ} (hN : LEnd Bt Gt c t (h t) (h (t + 1))) :
    SatSrc Bt Gt c a₀ b₀ (.fin t) h ∧ ConstOK c t (endCons (Bt t) (Gt t)) := by
  have := (satAll_slot c t _ h).1 (satAll_endCons.2 hN)
  exact ⟨⟨this.1, this.2.1⟩, this.2.2.1⟩

lemma lend_of_satSrc {t : ℤ} {h : ℤ → ℤ} (hS : SatSrc Bt Gt c a₀ b₀ (.fin t) h)
    (hK : ConstOK c t (endCons (Bt t) (Gt t)))
    (hch : 0 ≤ h (t + 1) - h t ∧ h (t + 1) - h t ≤ 1) : LEnd Bt Gt c t (h t) (h (t + 1)) :=
  satAll_endCons.1 ((satAll_slot c t _ h).2
    ⟨hS.1, hS.2, hK, L.diffSat_end (by rw [hR]; exact hr) (hG0 t) hch⟩)

/-- **Sufficiency of the pair conditions**: every walk has a realization. -/
theorem wsol_of_cond (hC : Cond Bt Gt c a₀ b₀) (w : List (Fin n)) :
    WSol Bt Gt c 0 a₀ b₀ w := by
  obtain ⟨Lo, Ro, hin⟩ := exists_WIn c w 0
  set q := wend c 0 w with hq
  have hqm := WIn.wend_mem c w 0 hin
  set ps : List ℤ := (List.range (Ro - Lo + 1).toNat).map fun i : ℕ => Lo + i with hps
  have mem_ps : ∀ t, t ∈ ps ↔ Lo ≤ t ∧ t ≤ Ro := fun t => by
    simp only [hps, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; omega
    · intro ht; exact ⟨(t - Lo).toNat, by omega, by omega⟩
  set Lw : List (ℤ × ℤ) := lowS Bt Gt c a₀ b₀ .pin ++
    ps.flatMap (fun t => lowS Bt Gt c a₀ b₀ (.edge t)) ++ lowS Bt Gt c a₀ b₀ (.fin q) with hLw
  set Uw : List (ℤ × ℤ) := upS Bt Gt c a₀ b₀ .pin ++
    ps.flatMap (fun t => upS Bt Gt c a₀ b₀ (.edge t)) ++ upS Bt Gt c a₀ b₀ (.fin q) with hUw
  have srcL : ∀ x ∈ Lw, ∃ σ : Src, (σ = .pin ∨ (∃ t, Lo ≤ t ∧ t ≤ Ro ∧ σ = .edge t) ∨
      σ = .fin q) ∧ x ∈ lowS Bt Gt c a₀ b₀ σ := by
    intro x hx
    simp only [hLw, List.mem_append, List.mem_flatMap] at hx
    rcases hx with (hx | ⟨t, ht, hx⟩) | hx
    · exact ⟨.pin, Or.inl rfl, hx⟩
    · exact ⟨.edge t, Or.inr (Or.inl ⟨t, ((mem_ps t).1 ht).1, ((mem_ps t).1 ht).2, rfl⟩), hx⟩
    · exact ⟨.fin q, Or.inr (Or.inr rfl), hx⟩
  have srcU : ∀ y ∈ Uw, ∃ τ : Src, (τ = .pin ∨ (∃ t, Lo ≤ t ∧ t ≤ Ro ∧ τ = .edge t) ∨
      τ = .fin q) ∧ y ∈ upS Bt Gt c a₀ b₀ τ := by
    intro y hy
    simp only [hUw, List.mem_append, List.mem_flatMap] at hy
    rcases hy with (hy | ⟨t, ht, hy⟩) | hy
    · exact ⟨.pin, Or.inl rfl, hy⟩
    · exact ⟨.edge t, Or.inr (Or.inl ⟨t, ((mem_ps t).1 ht).1, ((mem_ps t).1 ht).2, rfl⟩), hy⟩
    · exact ⟨.fin q, Or.inr (Or.inr rfl), hy⟩
  have hp : ∀ x ∈ Lw, ∀ y ∈ Uw, x.2 ≤ y.2 + dch y.1 x.1 := by
    intro x hx y hy
    obtain ⟨σ, hσ, hx'⟩ := srcL x hx
    obtain ⟨τ, hτ, hy'⟩ := srcU y hy
    have adm : σ.Adm τ := by
      rcases hσ with rfl | ⟨t, -, -, rfl⟩ | rfl <;>
        rcases hτ with rfl | ⟨t', -, -, rfl⟩ | rfl <;> simp [Src.Adm]
    exact hC.2 σ τ adm x hx' y hy'
  have pin0 : (0, a₀) ∈ Lw := by simp [hLw, lowS]
  obtain ⟨h, hch, hlo, hup⟩ := pairwise_feasible Lw Uw (0, a₀) pin0 hp
  have sat : ∀ σ : Src, (σ = .pin ∨ (∃ t, Lo ≤ t ∧ t ≤ Ro ∧ σ = .edge t) ∨ σ = .fin q) →
      SatSrc Bt Gt c a₀ b₀ σ h := by
    intro σ hσ
    refine ⟨fun x hx => hlo x ?_, fun y hy => hup y ?_⟩
    · simp only [hLw, List.mem_append, List.mem_flatMap]
      rcases hσ with rfl | ⟨t, h1, h2, rfl⟩ | rfl
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨t, (mem_ps t).2 ⟨h1, h2⟩, hx⟩)
      · exact Or.inr hx
    · simp only [hUw, List.mem_append, List.mem_flatMap]
      rcases hσ with rfl | ⟨t, h1, h2, rfl⟩ | rfl
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr ⟨t, (mem_ps t).2 ⟨h1, h2⟩, hy⟩)
      · exact Or.inr hy
  have sp := sat .pin (Or.inl rfl)
  have h0 : h 0 = a₀ := by
    have := sp.1 (0, a₀) (by simp [lowS]); have := sp.2 (0, a₀) (by simp [upS])
    simp only at *; omega
  have h1 : h 1 = b₀ := by
    have := sp.1 (1, b₀) (by simp [lowS]); have := sp.2 (1, b₀) (by simp [upS])
    simp only at *; omega
  have key := wsol_of_fun Bt Gt c h (L := Lo) (R := Ro) (q := q)
    (fun t h1 h2 => L.ledge_of_satSrc hR hr hG0 a₀ b₀
      (sat (.edge t) (Or.inr (Or.inl ⟨t, h1, h2, rfl⟩))) (hC.1 t).1 (hch t).1)
    (fun t _ _ => (hch t).2)
    (L.lend_of_satSrc hR hr hG0 a₀ b₀ (sat (.fin q) (Or.inr (Or.inr rfl))) (hC.1 q).2 (hch q).1)
    w 0 hin hq.symm
  rwa [zero_add, h0, h1] at key

/-- The pass of a test word: a chain on its interval satisfying its sources. -/
theorem test_pass (A B : ℤ) (hT : WSol Bt Gt c 0 a₀ b₀ (testW c A B)) :
    ∃ h : ℤ → ℤ, ChainOn (min A B) (max A B + 1) h ∧
      (∀ t, min A B ≤ t → t ≤ max A B →
        SatSrc Bt Gt c a₀ b₀ (.edge t) h ∧ ConstOK c t (edgeCons (Bt t) (Gt t))) ∧
      SatSrc Bt Gt c a₀ b₀ (.fin B) h ∧ ConstOK c B (endCons (Bt B) (Gt B)) ∧
      (A = 0 → SatSrc Bt Gt c a₀ b₀ .pin h) := by
  -- the second pass
  obtain ⟨a', b', hW, h0⟩ : ∃ a' b', WSol Bt Gt c A a' b' (pathw c A B) ∧
      (A = 0 → a' = a₀ ∧ b' = b₀) := by
    by_cases hA : A = 0
    · subst hA
      refine ⟨a₀, b₀, ?_, fun _ => ⟨rfl, rfl⟩⟩
      simpa [testW, pathw, fwdw] using hT
    · obtain ⟨a', b', h⟩ := wsol_append Bt Gt c _ _ 0 a₀ b₀ hT
      refine ⟨a', b', ?_, fun e => absurd e hA⟩
      have e : wend c 0 (pathw c 0 A) = A := by
        unfold pathw
        split_ifs with hle
        · rw [wend_fwdw]; omega
        · rw [wend_bwdw _ _ (L.prev_ne 0) L.prev_ne]; omega
      rwa [e] at h
  -- a function on the pass
  obtain ⟨h, ha, hb, hE, hV, hN, hlo, hhi⟩ : ∃ h : ℤ → ℤ, h A = a' ∧ h (A + 1) = b' ∧
      (∀ s, min A B ≤ s → s ≤ max A B → LEdge Bt Gt c s (h s) (h (s + 1))) ∧
      (∀ s, min A B ≤ s → s + 1 ≤ max A B → 0 ≤ h (s + 2) - h s ∧ h (s + 2) - h s ≤ 1) ∧
      LEnd Bt Gt c B (h B) (h (B + 1)) ∧ min A B ≤ A ∧ A ≤ max A B := by
    unfold pathw at hW
    split_ifs at hW with hle
    · obtain ⟨h, e1, e2, hE, hV, hN⟩ := wsol_fwdw Bt Gt c _ A a' b' hW
      have e : A + ((B - A).toNat : ℤ) = B := by omega
      rw [e] at hE hV hN
      refine ⟨h, e1, e2, fun s h1 h2 => hE s (by omega) (by omega),
        fun s h1 h2 => hV s (by omega) (by omega), hN, by omega, by omega⟩
    · obtain ⟨h, e1, e2, hE, hV, hN⟩ := wsol_bwdw L.prev_ne _ A a' b' hW
      have e : A - ((A - B).toNat : ℤ) = B := by omega
      rw [e] at hE hV hN
      refine ⟨h, e1, e2, fun s h1 h2 => hE s (by omega) (by omega),
        fun s h1 h2 => hV s (by omega) (by omega), hN, by omega, by omega⟩
  refine ⟨h, ⟨fun t h1 h2 => L.central_of_ledge hR hr hG0 (hE t h1 (by omega)),
    fun t h1 h2 => hV t h1 (by omega)⟩, fun t h1 h2 => L.satSrc_of_ledge hR hr hG0 a₀ b₀ (hE t h1 h2),
    (L.satSrc_of_lend hR hr hG0 a₀ b₀ hN).1, (L.satSrc_of_lend hR hr hG0 a₀ b₀ hN).2,
    fun hA => ?_⟩
  obtain ⟨e1, e2⟩ := h0 hA
  subst hA
  rw [e1] at ha; rw [zero_add, e2] at hb
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · simp only [lowS, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> simp [ha, hb]
  · simp only [upS, List.mem_cons, List.mem_nil_iff, or_false] at hy
    rcases hy with rfl | rfl <;> simp [ha, hb]

/-- **Necessity of the pair conditions in a window**: from the test words. -/
theorem condW_of_tests (N : ℤ)
    (hT : ∀ A B, |A| ≤ N → |B| ≤ N → WSol Bt Gt c 0 a₀ b₀ (testW c A B)) :
    CondW Bt Gt c a₀ b₀ N := by
  -- a source covered by the pass of `testW A B`
  let Cov : ℤ → ℤ → Src → Prop := fun A B σ => match σ with
    | .pin => A = 0
    | .edge t => min A B ≤ t ∧ t ≤ max A B
    | .fin q => q = B
  have pass : ∀ A B, |A| ≤ N → |B| ≤ N → ∀ σ τ, Cov A B σ → Cov A B τ →
      PairOK (lowS Bt Gt c a₀ b₀ σ) (upS Bt Gt c a₀ b₀ τ) := by
    intro A B hA hB σ τ hσ hτ
    obtain ⟨h, hc, hE, hF, -, hP⟩ := L.test_pass hR hr hG0 a₀ b₀ A B (hT A B hA hB)
    have sat : ∀ ρ, Cov A B ρ → SatSrc Bt Gt c a₀ b₀ ρ h ∧ min A B ≤ ρ.pos ∧ ρ.pos ≤ max A B := by
      intro ρ hρ
      cases ρ with
      | pin => exact ⟨hP hρ, by simp only [Cov] at hρ; simp [Src.pos, hρ]⟩
      | edge t => exact ⟨(hE t hρ.1 hρ.2).1, hρ.1, hρ.2⟩
      | fin q =>
        simp only [Cov] at hρ; subst hρ
        exact ⟨hF, by simp [Src.pos], by simp [Src.pos]⟩
    obtain ⟨s1, a1, a2⟩ := sat σ hσ
    obtain ⟨s2, b1, b2⟩ := sat τ hτ
    exact pairOK_of_chain Bt Gt c a₀ b₀ hc s1 s2 a1 (by omega) b1 (by omega)
  have hN0 : ∀ x : ℤ, |x| ≤ N → 0 ≤ N := fun x hx => le_trans (abs_nonneg x) hx
  refine ⟨fun t ht => ?_, fun σ τ hσ hτ adm => ?_⟩
  · have z : |(0 : ℤ)| ≤ N := by simpa using hN0 t ht
    obtain ⟨h, -, hE, -, hK, -⟩ := L.test_pass hR hr hG0 a₀ b₀ 0 t (hT 0 t z ht)
    exact ⟨(hE t (min_le_right _ _) (le_max_right _ _)).2, hK⟩
  · have z : |(0 : ℤ)| ≤ N := by simpa using hN0 _ hσ
    cases σ with
    | pin =>
      cases τ with
      | pin => exact pass 0 0 z z .pin .pin rfl rfl
      | edge t =>
        exact pass 0 t z hτ .pin (.edge t) rfl (show min 0 t ≤ t ∧ t ≤ max 0 t by omega)
      | fin q => exact pass 0 q z hτ .pin (.fin q) rfl rfl
    | edge t =>
      cases τ with
      | pin =>
        exact pass 0 t z hσ (.edge t) .pin (show min 0 t ≤ t ∧ t ≤ max 0 t by omega) rfl
      | edge t' =>
        exact pass t t' hσ hτ (.edge t) (.edge t') (show min t t' ≤ t ∧ t ≤ max t t' by omega)
          (show min t t' ≤ t' ∧ t' ≤ max t t' by omega)
      | fin q =>
        exact pass t q hσ hτ (.edge t) (.fin q) (show min t q ≤ t ∧ t ≤ max t q by omega) rfl
    | fin q =>
      cases τ with
      | pin => exact pass 0 q z hσ (.fin q) .pin rfl rfl
      | edge t =>
        exact pass t q hτ hσ (.fin q) (.edge t) rfl (show min t q ≤ t ∧ t ≤ max t q by omega)
      | fin q' =>
        simp only [Src.Adm] at adm; subst adm
        exact pass 0 q z hσ (.fin q) (.fin q) rfl rfl

end IsLine

end QuiverMutation.TLP
