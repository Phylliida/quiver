import QuiverMutation.SkewUG.RedRunS

/-!
# Computable symmetrizable REDUCE is correct (SKEWAFF4)

Species version of the second half of `AccelReduceProof.lean`.

* `psdSpan_iff`, `frame_ofS`, `psd_iffS`: the PSD test on the firing matrix decides `PSDon (D·A)` and gives the
  hypotheses of `affMacroFS_spec`;
* `reduce_specS`: the main loop follows a partial run of the strategy, and each selection with its block is a
  PSD macro (`MacroUGS`);
* **`reduce_correctS`**: with a budget above `ubdS |S| Bn`, `reduceCS` returns `(Γ', k)` with
  `Steps (MacroUGS S y) k Γ₀ Γ'`, `Γ'` a T-position and `k ≤ ubdS |S| Bn`: a reduction of `sysUGS`.
-/

namespace QuiverMutation.SkewUG.AccS

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew QuiverMutation.SkewP Accel UGStrategy

variable {n : ℕ} {d : Fin n → ℤ} {B : Mat n} {φ : Fin n → ℝ}

lemma bil_sum2 (M : Mat n) {ι : Type*} (s : Finset ι) (a : ι → ℤ) (u : ι → Vec n) :
    bil M (∑ i ∈ s, a i • u i) (∑ j ∈ s, a j • u j) = ∑ i ∈ s, ∑ j ∈ s, a i * bil M (u i) (u j) * a j := by
  simp only [bil, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum, sum_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section Psd

variable (h : IsSymz d B) (S : Finset (Fin n))
include h

lemma Q_gramS (Γ : StS d B φ) (x : S → ℤ) :
    UGFinite.Q (DA (gramS Γ S) (lenS Γ S)) x x = bil (symz d B) (∑ σ, x σ • Γ.1 σ) (∑ τ, x τ • Γ.1 τ) := by
  rw [bil_sum2]
  unfold UGFinite.Q DA gramS lenS
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [cpS_mul h (Γ.2.pos σ).1]

/-- `PsdSpanP` is `PSDon (D·A)` on the subtype. -/
lemma psdSpan_iff (Γ : StS d B φ) {P' : Finset (Fin n)} (hP'S : P' ⊆ S) :
    PsdSpanP (symz d B) Γ.1 P' ↔ PSDon (DA (gramS Γ S) (lenS Γ S)) (P'.subtype (· ∈ S)) := by
  constructor
  · intro hP x hx
    set x' : Fin n → ℤ := fun i => if hi : i ∈ S then x ⟨i, hi⟩ else 0 with hx'
    have hsupp : ∀ i, i ∉ P' → x' i = 0 := by
      intro i hi; simp only [hx']; split_ifs with hiS
      · exact hx ⟨i, hiS⟩ (by rw [mem_subtype_iffS]; exact hi)
      · rfl
    have hsum : ∑ i, x' i • Γ.1 i = ∑ σ : S, x σ • Γ.1 σ := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hx', hi])]
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun σ _ => by simp [hx', σ.2]
    rw [Q_gramS h S Γ x, ← hsum]; exact hP x' hsupp
  · intro hP x hx
    set x' : S → ℤ := fun σ => x σ
    have hsum : ∑ i, x i • Γ.1 i = ∑ σ : S, x' σ • Γ.1 σ := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by
        rw [hx i (fun h' => hi (hP'S h')), zero_smul])]
      rw [← Finset.sum_coe_sort S]
    rw [hsum, ← Q_gramS h S Γ x']
    refine hP x' fun σ hσ => hx σ ?_
    rwa [mem_subtype_iffS] at hσ

/-- The frame hypotheses of the affine macro. -/
lemma frame_ofS (Γ : StS d B φ) {y : Fin n} (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ.1 σ) (Γ.1 τ) ≤ 0) : FrameS (symz d B) φ S y Γ.1 where
  yS := hyS
  symm := bil_symz_comm h
  npos σ _ := by rw [realRoot_bil_self h (Γ.2.pos σ).1]; have := realRoot_rootLen_pos h (Γ.2.pos σ).1; omega
  dvd σ _ z := by
    rw [realRoot_bil_self h (Γ.2.pos σ).1, ← cpS_mul h (Γ.2.pos σ).1]
    exact ⟨cpS d B (Γ.1 σ) z, by ring⟩
  off := hS
  hpos σ _ := (Γ.2.pos σ).2

lemma gramCS_eq {Γ0 Γ : StS d B φ} (hs : SameSS S Γ0 Γ) : gramCS (symz d B) Γ.1 S = gramS Γ0 S := by
  funext σ τ
  simp only [gramCS, gramS, hs σ σ.2, hs τ τ.2, copG_symz h (Γ0.2.pos σ).1]

lemma subtype_insertS {i : Fin n} (hi : i ∈ S) (P : Finset (Fin n)) :
    (insert i P).subtype (· ∈ S) = insert ⟨i, hi⟩ (P.subtype (· ∈ S)) := by
  ext ⟨τ, hτ⟩
  simp [Finset.mem_subtype, Finset.mem_insert, Subtype.ext_iff]

end Psd

section Macros

variable (h : IsSymz d B) {S : Finset (Fin n)} {y : Fin n}
include h

lemma gramS_same {Γ0 Γ : StS d B φ} (hs : SameSS S Γ0 Γ) : gramS Γ S = gramS Γ0 S ∧ lenS Γ S = lenS Γ0 S := by
  constructor
  · funext σ τ; simp only [gramS, hs σ σ.2, hs τ τ.2]
  · funext σ; simp only [lenS, hs σ σ.2]

/-- A reset: the single selection firing is a PSD macro. -/
lemma macro_resetS {Γ Γ1 : StS d B φ} (hyS : y ∉ S) {i : Fin n} (hiS : i ∈ S) (hT : ¬ AccS.TPosS d B φ S y Γ)
    (hp : 0 < cpS d B (Γ.1 i) (Γ.1 y)) (hall : (cpS d B (Γ.1 i) (Γ.1 y) : ℝ) * ev φ (Γ.1 i) < ev φ (Γ.1 y))
    (hfi : Γ1.1 = Function.update Γ.1 y (Γ.1 y - cpS d B (Γ.1 i) (Γ.1 y) • Γ.1 i)) :
    MacroUGS d B φ S y Γ Γ1 := by
  have hiy : i ≠ y := fun e => hyS (e ▸ hiS)
  refine ⟨{⟨i, hiS⟩}, psdOn_singleS (fun σ => ?_) _, .single ⟨hT, i, by simp, hp, hall, hfi⟩, Or.inr ?_⟩
  · simp only [DA, gramS, lenS, cpS_self h (Γ.2.pos σ).1]
    have := realRoot_rootLen_pos h (Γ.2.pos σ).1; positivity
  · intro σ hσ
    rw [Finset.mem_singleton] at hσ; subst hσ
    simp only
    rw [hfi, Function.update_of_ne hiy, Function.update_self, cpS_sub_smul h (Γ.2.pos i).1, cpS_self h (Γ.2.pos i).1]
    linarith

/-- A selection into a PSD set followed by a legal play inside it is a PSD macro. -/
lemma macro_blockS {Γ Γ1 Γ3 : StS d B φ} {P' : Finset (Fin n)} (hP'S : P' ⊆ S)
    (hpsd : PSDon (DA (gramS Γ S) (lenS Γ S)) (P'.subtype (· ∈ S)))
    (h1 : FireNTS d B φ S P' y Γ Γ1) (h2 : Relation.ReflTransGen (FireNTS d B φ S P' y) Γ1 Γ3)
    (hend : AccS.TPosS d B φ S y Γ3 ∨ ∀ σ ∈ P', cpS d B (Γ3.1 σ) (Γ3.1 y) ≤ 0) :
    MacroUGS d B φ S y Γ Γ3 := by
  have hmap : (P'.subtype (· ∈ S)).map (Function.Embedding.subtype _) = P' :=
    Finset.subtype_map_of_mem fun x hx => hP'S hx
  refine ⟨P'.subtype (· ∈ S), hpsd, ?_, ?_⟩
  · rw [hmap]; exact Relation.TransGen.head' h1 h2
  · rcases hend with hT | hP
    · exact Or.inl hT
    · exact Or.inr fun σ hσ => hP σ (by rw [mem_subtype_iffS] at hσ; exact hσ)

end Macros

/-! ### The main loop -/

section Spec

variable (h : IsSymz d B) (hgen : Generic B φ) (O : Oracle φ) (X : ℕ) {cap : (Fin n → Vec n) → Bool}
  {S : Finset (Fin n)} {y : Fin n} {Γ0 : StS d B φ} (hyS : y ∉ S)
  (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) {hmin : ℝ} (hm : 0 < hmin)
  (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (hX : ev φ (Γ0.1 y) ≤ hmin * 2 ^ X)
  (hcapR : ∀ R : PRunS S y Γ0, cap (R.G R.L).1 = true)
include h hgen hyS hS hm hmle hX hcapR

/-- **The main loop of REDUCE (symmetrizable).** If the budget runs out, some partial run has at least
`R.sel + b` selections. If it returns `(Γ', k')`, some run ends at the T-position `Γ'` with `k' − k` new
selections, and `Γ'` is reached by `k' − k` PSD macros. -/
theorem reduce_specS :
    ∀ (b : ℕ) (R : PRunS S y Γ0) (P : Finset (Fin n)) (k : ℕ), P ⊆ S →
      R.PP R.L = P.subtype (· ∈ S) → R.mm R.L = decide P.Nonempty → SameSS S Γ0 (R.G R.L) →
      (AccS.TPosS d B φ S y (R.G R.L) ∨ ∀ σ ∈ P, cpS d B ((R.G R.L).1 σ) ((R.G R.L).1 y) ≤ 0) →
      ((reduceCS (symz d B) O X cap S y b P (R.G R.L).1 k).val = none →
          ∃ R' : PRunS S y Γ0, R.sel + b ≤ R'.sel) ∧
      (∀ Γ' k', (reduceCS (symz d B) O X cap S y b P (R.G R.L).1 k).val = some (Γ', k') →
        ∃ (R' : PRunS S y Γ0) (j : ℕ), (R'.G R'.L).1 = Γ' ∧ AccS.TPosS d B φ S y (R'.G R'.L) ∧
          R'.sel + k = R.sel + k' ∧ k' = k + j ∧ Accel.Steps (MacroUGS d B φ S y) j (R.G R.L) (R'.G R'.L)) := by
  have hSG := sgcm_gramS h Γ0 S hS
  intro b
  induction b with
  | zero =>
    intro R P k _ _ _ _ _
    exact ⟨fun _ => ⟨R, by simp⟩, fun Γ' k' h' => by simp [reduceCS] at h'⟩
  | succ b ih =>
    intro R P k hPS hPP hmm hs hend
    have hcR : (!cap (R.G R.L).1) = false := by simp [hcapR R]
    have htp := (val_tposCS (G := symz d B) O S y (R.G R.L).1).trans (tposS_iff h S y (R.G R.L))
    by_cases hT : AccS.TPosS d B φ S y (R.G R.L)
    · have ht : (tposCS (symz d B) O S y (R.G R.L).1).val = true := htp.2 hT
      have hval : (reduceCS (symz d B) O X cap S y (b + 1) P (R.G R.L).1 k).val = some ((R.G R.L).1, k) := by
        simp [reduceCS, Costed.val_bind, ht, hcR]
      rw [hval]
      refine ⟨fun h' => by simp at h', fun Γ' k' h' => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨R, 0, rfl, hT, rfl, rfl, .zero _⟩
    have ht : (tposCS (symz d B) O S y (R.G R.L).1).val = false := by
      rcases h' : (tposCS (symz d B) O.toRawO S y (R.G R.L).1).val with _ | _
      · rfl
      · exact absurd (htp.1 h') hT
    have hexh := hend.resolve_left hT
    rcases hsel' : selCS (symz d B) S y (R.G R.L).1 with _ | i
    · exact absurd (Or.inl fun σ hσ => by rw [← posS_eq h]; exact selCS_none hsel' σ hσ) hT
    obtain ⟨hiS, hp0⟩ := selCS_some hsel'
    have hp : 0 < cpS d B ((R.G R.L).1 i) ((R.G R.L).1 y) := by rw [← posS_eq h]; exact hp0
    have hiy : i ≠ y := fun e => hyS (e ▸ hiS)
    have hall : (cpS d B ((R.G R.L).1 i) ((R.G R.L).1 y) : ℝ) * ev φ ((R.G R.L).1 i) < ev φ ((R.G R.L).1 y) := by
      by_contra hc; push Not at hc; exact hT (Or.inr ⟨i, hiS, hp, hc⟩)
    set Γ1 : StS d B φ := ⟨_, fire_validS h hgen (R.G R.L).2 hiy hall⟩ with hΓ1
    have hfi : Γ1.1 = Function.update (R.G R.L).1 y
        ((R.G R.L).1 y - cpS d B ((R.G R.L).1 i) ((R.G R.L).1 y) • (R.G R.L).1 i) := rfl
    have hfire : fireAtS (symz d B) (R.G R.L).1 y i = Γ1.1 := by rw [fireAtS_eq h, hfi]
    have hsel : isSel (cfgOfS (R.G R.L) S y (R.PP R.L) (R.mm R.L)) := by
      unfold isSel
      rintro ⟨-, j, hj, hjp⟩
      have hj' : j ∈ R.PP R.L := hj
      rw [hPP, mem_subtype_iffS] at hj'
      exact absurd (hexh j hj') (not_le.2 hjp)
    have hs1 : SameSS S Γ0 Γ1 := sameS_fire hyS hs hfi
    have hgr : gramCS (symz d B) (R.G R.L).1 S = gramS Γ0 S := gramCS_eq h S hs
    have hgs := gramS_same h hs
    by_cases hpsd : psdTestS (gramCS (symz d B) (R.G R.L).1 S) ((insert i P).subtype (· ∈ S)) = true
    · -- selection into a PSD set, then the affine macro
      have hpsd' : PSDon (DA (gramS Γ0 S) (lenS Γ0 S)) (insert ⟨i, hiS⟩ (P.subtype (· ∈ S))) := by
        rw [hgr, subtype_insertS h S hiS] at hpsd; exact (psdTestS_iff hSG _).1 hpsd
      have hst := step_of_fireS h hyS hs hiS hT hp hfi (P := R.PP R.L)
        (P' := insert ⟨i, hiS⟩ (R.PP R.L)) (m := R.mm R.L) (m' := true)
        (fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun h' => absurd (by rw [hPP]; exact hpsd') h'⟩)
        (fun h' => absurd hsel h')
      set R1 := R.snoc Γ1 ⟨i, hiS⟩ _ true hst hfi with hR1
      have hR1G : R1.G R1.L = Γ1 := by simp [hR1]
      have hR1P : R1.PP R1.L = (insert i P).subtype (· ∈ S) := by
        simp [hR1, hPP, subtype_insertS h S hiS]
      have hR1sel : R1.sel = R.sel + 1 := by rw [hR1, PRunS.sel_snoc, if_pos hsel]
      have hP'S : insert i P ⊆ S := Finset.insert_subset hiS hPS
      have hS1 : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ1.1 σ) (Γ1.1 τ) ≤ 0 := fun σ hσ τ hτ hστ => by
        rw [hs1 σ hσ, hs1 τ hτ]; exact hS σ hσ τ hτ hστ
      have hspan : PsdSpanP (symz d B) Γ1.1 (insert i P) := by
        rw [psdSpan_iff h S Γ1 hP'S, (gramS_same h hs1).1, (gramS_same h hs1).2, subtype_insertS h S hiS]
        exact hpsd'
      have hH : ev φ (Γ1.1 y) ≤ hmin * 2 ^ X := by
        have := R1.height_le R1.L le_rfl y; rw [hR1G] at this; linarith
      obtain ⟨hreach, hendA⟩ := affMacroFS_spec O (G := symz d B) hP'S (frame_ofS h S Γ1 hyS hS1) hspan hm
        (fun σ _ => hmle _ (Γ1.2.pos σ)) (Γ1.2.pos y).2 hH
      obtain ⟨R3, h31, h32, h33, h34, h35, h36⟩ := append_reach h hgen hyS hP'S hreach R1
        (by rw [hR1G]) hR1P (by simp [hR1]) (by rw [hR1G]; exact hs1)
      have hend3 : AccS.TPosS d B φ S y (R3.G R3.L) ∨
          ∀ σ ∈ insert i P, cpS d B ((R3.G R3.L).1 σ) ((R3.G R3.L).1 y) ≤ 0 := by
        rw [← h31] at hendA
        rcases hendA with hA | hA
        · exact Or.inl ((tposS_iff h S y _).1 hA)
        · exact Or.inr fun σ hσ => by rw [← posS_eq h]; exact hA σ hσ
      have hval : (reduceCS (symz d B) O X cap S y (b + 1) P (R.G R.L).1 k).val =
          (reduceCS (symz d B) O X cap S y b (insert i P) (R3.G R3.L).1 (k + 1)).val := by
        simp only [reduceCS, hcR, Costed.val_bind, ht, hsel', Bool.false_eq_true, if_false, if_pos hpsd]
        rw [h31, hfire]
      obtain ⟨hnone, hsome⟩ := ih R3 (insert i P) (k + 1) hP'S h32 (by rw [h33]; simp) h35 hend3
      have hmac : MacroUGS d B φ S y (R.G R.L) (R3.G R3.L) := by
        refine macro_blockS h hP'S ?_ ⟨hT, i, Finset.mem_insert_self _ _, hp, hall, hfi⟩ (hR1G ▸ h36) hend3
        rw [hgs.1, hgs.2, subtype_insertS h S hiS]; exact hpsd'
      rw [hval]
      refine ⟨fun h' => ?_, fun Γ' k' h' => ?_⟩
      · obtain ⟨R', hR'⟩ := hnone h'
        exact ⟨R', by rw [h34, hR1sel] at hR'; omega⟩
      · obtain ⟨R', j, e1, e2, e3, e4, e5⟩ := hsome Γ' k' h'
        exact ⟨R', j + 1, e1, e2, by rw [h34, hR1sel] at e3; omega, by omega, .succ hmac e5⟩
    · -- a reset
      have hnpsd : ¬ PSDon (DA (gramS Γ0 S) (lenS Γ0 S)) (insert ⟨i, hiS⟩ (P.subtype (· ∈ S))) := by
        intro h'; apply hpsd
        rw [hgr, subtype_insertS h S hiS]; exact (psdTestS_iff hSG _).2 h'
      have hst := step_of_fireS h hyS hs hiS hT hp hfi (P := R.PP R.L) (P' := ∅)
        (m := R.mm R.L) (m' := false)
        (fun _ => ⟨fun h' => absurd (by rw [hPP] at h'; exact h') hnpsd, fun _ => ⟨rfl, rfl⟩⟩)
        (fun h' => absurd hsel h')
      set R1 := R.snoc Γ1 ⟨i, hiS⟩ ∅ false hst hfi with hR1
      have hR1G : R1.G R1.L = Γ1 := by simp [hR1]
      have hR1sel : R1.sel = R.sel + 1 := by rw [hR1, PRunS.sel_snoc, if_pos hsel]
      have hval : (reduceCS (symz d B) O X cap S y (b + 1) P (R.G R.L).1 k).val =
          (reduceCS (symz d B) O X cap S y b ∅ (R1.G R1.L).1 (k + 1)).val := by
        simp only [reduceCS, hcR, Costed.val_bind, ht, hsel', Bool.false_eq_true, if_false]
        rw [if_neg hpsd, hR1G, hfire]
      obtain ⟨hnone, hsome⟩ := ih R1 ∅ (k + 1) (Finset.empty_subset _)
        (by simp only [hR1, PRunS.snoc_L, PRunS.snoc_PP_end]; ext x; simp [Finset.mem_subtype])
        (by simp [hR1]) (by rw [hR1G]; exact hs1) (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
      have hmac : MacroUGS d B φ S y (R.G R.L) (R1.G R1.L) := by
        rw [hR1G]; exact macro_resetS h hyS hiS hT hp hall hfi
      rw [hval]
      refine ⟨fun h' => ?_, fun Γ' k' h' => ?_⟩
      · obtain ⟨R', hR'⟩ := hnone h'
        exact ⟨R', by rw [hR1sel] at hR'; omega⟩
      · obtain ⟨R', j, e1, e2, e3, e4, e5⟩ := hsome Γ' k' h'
        exact ⟨R', j + 1, e1, e2, by rw [hR1sel] at e3; omega, by omega, .succ hmac e5⟩

end Spec

/-! ### The packaged theorem -/

/-- Every partial run makes at most `ubdS |S| Bn` selections (`ug_relS`, pattern lemma inside). -/
lemma PRunS.sel_leS (h : IsSymz d B) {S : Finset (Fin n)} {y : Fin n} {Γ0 : StS d B φ}
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) {Bn : ℕ} (hBn : ev φ (Γ0.1 y) ≤ hmin * Bn) (R : PRunS S y Γ0) :
    R.sel ≤ ubdS S.card Bn := by
  have hr : SkewUG.RelS.Run (gramS Γ0 S) (DA (gramS Γ0 S) (lenS Γ0 S)) (hgtS Γ0 S)
      (fun t => cfgOfS (R.G t) S y (R.PP t) (R.mm t)) R.jj R.L := R.step
  have h0 : (cfgOfS (R.G 0) S y (R.PP 0) (R.mm 0)).P = ∅ := R.p0
  have hc0 : 0 < (cfgOfS (R.G 0) S y (R.PP 0) (R.mm 0)).h := by
    show 0 < ev φ ((R.G 0).1 y); rw [R.g0]; exact (Γ0.2.pos y).2
  have hB0 : (cfgOfS (R.G 0) S y (R.PP 0) (R.mm 0)).h ≤ hmin * Bn := by
    show ev φ ((R.G 0).1 y) ≤ _; rw [R.g0]; exact hBn
  have := SkewUG.RelS.ug_relS (sgcm_gramS h Γ0 S hS) hr hm (fun σ => hmle _ (Γ0.2.pos σ)) h0 hc0 hB0
  unfold PRunS.sel
  simpa [ubdS, Fintype.card_coe] using this

/-- **The computable symmetrizable REDUCE is correct.** With a budget above `ubdS |S| Bn`, it returns `(Γ', k)`
such that `y` is reduced modulo `S` from `Γ₀` to the T-position `Γ'` by `k ≤ ubdS |S| Bn` PSD macros: a reduction
of `sysUGS`. -/
theorem reduce_correctS (h : IsSymz d B) (hgen : Generic B φ) (O : Oracle φ) {X : ℕ}
    {cap : (Fin n → Vec n) → Bool} {S : Finset (Fin n)} {y : Fin n} {Γ0 : StS d B φ} (hyS : y ∉ S)
    (hS : ∀ σ ∈ S, ∀ τ ∈ S, σ ≠ τ → bil (symz d B) (Γ0.1 σ) (Γ0.1 τ) ≤ 0) {hmin : ℝ} (hm : 0 < hmin)
    (hmle : ∀ β ∈ PosSys B φ, hmin ≤ ev φ β) (hX : ev φ (Γ0.1 y) ≤ hmin * 2 ^ X)
    (hcapH : ∀ Γ : StS d B φ, (∀ i, ev φ (Γ.1 i) ≤ ev φ (Γ0.1 i)) → cap Γ.1 = true)
    {Bn : ℕ} (hBn : ev φ (Γ0.1 y) ≤ hmin * Bn) {b : ℕ} (hb : ubdS S.card Bn < b) :
    ∃ (Γ' : StS d B φ) (k : ℕ), (reduceCS (symz d B) O X cap S y b ∅ Γ0.1 0).val = some (Γ'.1, k) ∧
      Accel.Steps (MacroUGS d B φ S y) k Γ0 Γ' ∧ AccS.TPosS d B φ S y Γ' ∧ k ≤ ubdS S.card Bn := by
  have hcapR : ∀ R : PRunS S y Γ0, cap (R.G R.L).1 = true := fun R => hcapH _ (R.height_le R.L le_rfl)
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases S.eq_empty_or_nonempty with hSe | ⟨s0, hs0⟩
  · subst hSe
    have hT : AccS.TPosS d B φ ∅ y Γ0 := Or.inl fun σ hσ => absurd hσ (Finset.notMem_empty σ)
    have ht := ((val_tposCS (G := symz d B) O ∅ y Γ0.1).trans (tposS_iff h ∅ y Γ0)).2 hT
    refine ⟨Γ0, 0, ?_, .zero _, hT, Nat.zero_le _⟩
    simp [reduceCS, Costed.val_bind, ht, hcapH Γ0 (fun _ => le_rfl)]
  · set R0 : PRunS S y Γ0 := PRunS.nil ⟨s0, hs0⟩ with hR0
    have hR0G : R0.G R0.L = Γ0 := rfl
    obtain ⟨hnone, hsome⟩ := reduce_specS h hgen O X hyS hS hm hmle hX hcapR (b + 1) R0 ∅ 0
      (Finset.empty_subset _) (by simp only [hR0, PRunS.nil]; ext x; simp [Finset.mem_subtype])
      (by simp [hR0, PRunS.nil]) (fun σ _ => rfl)
      (Or.inr fun σ hσ => absurd hσ (Finset.notMem_empty σ))
    rw [hR0G] at hnone hsome
    have hsel0 : R0.sel = 0 := PRunS.sel_nil _
    rcases hv : (reduceCS (symz d B) O X cap S y (b + 1) ∅ Γ0.1 0).val with _ | ⟨Γ', k'⟩
    · obtain ⟨R', hR'⟩ := hnone hv
      have := R'.sel_leS h hS hm hmle hBn
      omega
    · obtain ⟨R', j, e1, e2, e3, e4, e5⟩ := hsome Γ' k' hv
      have := R'.sel_leS h hS hm hmle hBn
      refine ⟨R'.G R'.L, k', by rw [e1], ?_, e2, by omega⟩
      rw [e4, zero_add]; exact e5

end QuiverMutation.SkewUG.AccS
