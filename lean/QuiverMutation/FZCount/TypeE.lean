import QuiverMutation.FZCount.TypeD

/-!
# FZCOUNT, types `E_6`, `E_7`, `E_8`

For the library orientations `dynE n` (path `0 → ⋯ → n-2`, arrow `n-4 → n-1`):

* `rr_of_orbit`: the length of a `τ`-segment is certified by an explicit `Φ`-orbit (each step checked by
  `decide` through `U w = -Uᵀ v`, no matrix inversion);
* `rr_dynE*`: segment lengths `E_6: 9,8,7,6,5,7`, `E_7: 10 (all)`, `E_8: 16 (all)`;
* the deletions `E_n ∖ i` (splits into types `A`, `D`, `E`);
* **`NQ_dynE6 = 833`, `NQ_dynE7 = 4160`, `NQ_dynE8 = 25080`** by the cluster recursion.
-/

namespace QuiverMutation.FZCount

open Matrix QuiverMutation.FiniteType FPSTData

variable {n : ℕ}

/-- **A `τ`-segment certified by an explicit `Φ`-orbit.** -/
theorem rr_of_orbit {Q : Mat n} (hQ : IsSkew Q) (hup : UpperLabelled Q) (hpd : FiniteType.PosDef (cartan Q))
    (i : Fin n) (K : ℕ) (L : Fin (K + 1) → Vec n) (PL : Fin n → Vec n) (hK : 1 ≤ K)
    (hP : ∀ j, (companion Q)ᵀ *ᵥ PL j = simple j)
    (h0 : L 0 = PL i)
    (hstep : ∀ t : Fin K, companion Q *ᵥ L t.succ = -((companion Q)ᵀ *ᵥ L t.castSucc))
    (hneg : ∀ t : Fin (K + 1), t ≠ 0 → ∀ r, L t r ≤ 0)
    (hnot : ∀ t : Fin (K + 1), t ≠ 0 → t ≠ Fin.last K → ∀ j, L t ≠ -PL j)
    (hend : ∃ j, L (Fin.last K) = -PL j) : rr Q i = K + 1 := by
  have hPL : ∀ j, PL j = projClass Q j := fun j =>
    companion_transpose_mulVec_injective Q (by rw [hP, companion_transpose_mulVec_projClass])
  have hΦ : ∀ t : Fin K, coxeter Q *ᵥ L t.castSucc = L t.succ := fun t => coxeter_eq_of hQ hup (hstep t)
  have horb : ∀ t : ℕ, (ht : t ≤ K) → (coxeter Q *ᵥ ·)^[t] (projClass Q i) = L ⟨t, by omega⟩ := by
    intro t ht
    induction t with
    | zero => simp only [Function.iterate_zero, id]; rw [← hPL]; exact h0.symm
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      have := hΦ ⟨t, by omega⟩
      simpa using this
  refine rr_eq_of_coxeter hQ hup hpd i K hK ?_ ?_ ?_
  · intro k hk1 hkK r
    rw [horb k hkK]; exact hneg _ (fun h => by simp [Fin.ext_iff] at h; omega) r
  · intro k hk1 hkK j
    rw [horb k hkK.le, ← hPL]
    exact hnot _ (fun h => by simp [Fin.ext_iff] at h; omega) (fun h => by simp [Fin.ext_iff] at h; omega) j
  · obtain ⟨j, hj⟩ := hend
    exact ⟨j, by rw [horb K le_rfl, ← hPL]; exact hj⟩

lemma posDef_dynE (hn : n = 6 ∨ n = 7 ∨ n = 8) : FiniteType.PosDef (cartan (dynE n)) :=
  DynkinFamily.posDef_cartan (X := DynkinFamily.E) hn

/-- The classes `[P_j]` of `E_6`. -/
def EP6 : Fin 6 → Vec 6 :=
  ![![1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

/-- The `Φ`-orbit of `[P_0]` in `E_6`. -/
def EL6_0 : Fin 9 → Vec 6 :=
  ![![1, 1, 1, 1, 1, 1],
    ![-1, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0],
    ![-1, -1, -1, -1, 0, -1],
    ![0, -1, -1, -1, -1, 0],
    ![0, 0, -1, 0, 0, -1],
    ![0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, -1, 0]]

theorem rr_dynE6_0 : rr (dynE 6) 0 = 9 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 0 8 (EL6_0) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨4, by decide⟩

/-- The `Φ`-orbit of `[P_1]` in `E_6`. -/
def EL6_1 : Fin 8 → Vec 6 :=
  ![![0, 1, 1, 1, 1, 1],
    ![-1, -1, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0],
    ![-1, -1, -2, -1, 0, -1],
    ![-1, -2, -2, -2, -1, -1],
    ![0, -1, -2, -1, -1, -1],
    ![0, 0, -1, -1, 0, -1],
    ![0, 0, 0, -1, -1, 0]]

theorem rr_dynE6_1 : rr (dynE 6) 1 = 8 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 1 7 (EL6_1) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨3, by decide⟩

/-- The `Φ`-orbit of `[P_2]` in `E_6`. -/
def EL6_2 : Fin 7 → Vec 6 :=
  ![![0, 0, 1, 1, 1, 1],
    ![-1, -1, -1, 0, 0, 0],
    ![-1, -2, -2, -1, 0, -1],
    ![-1, -2, -3, -2, -1, -1],
    ![-1, -2, -3, -2, -1, -2],
    ![0, -1, -2, -2, -1, -1],
    ![0, 0, -1, -1, -1, -1]]

theorem rr_dynE6_2 : rr (dynE 6) 2 = 7 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 2 6 (EL6_2) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩

/-- The `Φ`-orbit of `[P_3]` in `E_6`. -/
def EL6_3 : Fin 6 → Vec 6 :=
  ![![0, 0, 0, 1, 1, 0],
    ![-1, -1, -1, -1, 0, 0],
    ![-1, -2, -2, -1, -1, -1],
    ![0, -1, -2, -1, 0, -1],
    ![-1, -1, -2, -2, -1, -1],
    ![0, -1, -1, -1, -1, -1]]

theorem rr_dynE6_3 : rr (dynE 6) 3 = 6 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 3 5 (EL6_3) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1, by decide⟩

/-- The `Φ`-orbit of `[P_4]` in `E_6`. -/
def EL6_4 : Fin 5 → Vec 6 :=
  ![![0, 0, 0, 0, 1, 0],
    ![-1, -1, -1, -1, -1, 0],
    ![0, -1, -1, 0, 0, -1],
    ![0, 0, -1, -1, 0, 0],
    ![-1, -1, -1, -1, -1, -1]]

theorem rr_dynE6_4 : rr (dynE 6) 4 = 5 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 4 4 (EL6_4) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0, by decide⟩

/-- The `Φ`-orbit of `[P_5]` in `E_6`. -/
def EL6_5 : Fin 7 → Vec 6 :=
  ![![0, 0, 0, 0, 0, 1],
    ![-1, -1, -1, 0, 0, -1],
    ![0, -1, -1, -1, 0, 0],
    ![-1, -1, -2, -1, -1, -1],
    ![0, -1, -1, -1, 0, -1],
    ![0, 0, -1, -1, -1, 0],
    ![0, 0, 0, 0, 0, -1]]

theorem rr_dynE6_5 : rr (dynE 6) 5 = 7 :=
  rr_of_orbit (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)) 5 6 (EL6_5) (EP6)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨5, by decide⟩

/-- The classes `[P_j]` of `E_7`. -/
def EP7 : Fin 7 → Vec 7 :=
  ![![1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1]]

/-- The `Φ`-orbit of `[P_0]` in `E_7`. -/
def EL7_0 : Fin 10 → Vec 7 :=
  ![![1, 1, 1, 1, 1, 1, 1],
    ![-1, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, 0, -1],
    ![0, -1, -1, -1, -1, -1, 0],
    ![0, 0, -1, -1, 0, 0, -1],
    ![0, 0, 0, -1, -1, 0, 0],
    ![-1, -1, -1, -1, -1, -1, -1]]

theorem rr_dynE7_0 : rr (dynE 7) 0 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 0 9 (EL7_0) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0, by decide⟩

/-- The `Φ`-orbit of `[P_1]` in `E_7`. -/
def EL7_1 : Fin 10 → Vec 7 :=
  ![![0, 1, 1, 1, 1, 1, 1],
    ![-1, -1, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0, 0],
    ![0, 0, -1, -1, 0, 0, 0],
    ![-1, -1, -1, -2, -1, 0, -1],
    ![-1, -2, -2, -2, -2, -1, -1],
    ![0, -1, -2, -2, -1, -1, -1],
    ![0, 0, -1, -2, -1, 0, -1],
    ![-1, -1, -1, -2, -2, -1, -1],
    ![0, -1, -1, -1, -1, -1, -1]]

theorem rr_dynE7_1 : rr (dynE 7) 1 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 1 9 (EL7_1) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1, by decide⟩

/-- The `Φ`-orbit of `[P_2]` in `E_7`. -/
def EL7_2 : Fin 10 → Vec 7 :=
  ![![0, 0, 1, 1, 1, 1, 1],
    ![-1, -1, -1, 0, 0, 0, 0],
    ![0, -1, -1, -1, 0, 0, 0],
    ![-1, -1, -2, -2, -1, 0, -1],
    ![-1, -2, -2, -3, -2, -1, -1],
    ![-1, -2, -3, -3, -2, -1, -2],
    ![0, -1, -2, -3, -2, -1, -1],
    ![-1, -1, -2, -3, -2, -1, -2],
    ![0, -1, -1, -2, -2, -1, -1],
    ![0, 0, -1, -1, -1, -1, -1]]

theorem rr_dynE7_2 : rr (dynE 7) 2 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 2 9 (EL7_2) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩

/-- The `Φ`-orbit of `[P_3]` in `E_7`. -/
def EL7_3 : Fin 10 → Vec 7 :=
  ![![0, 0, 0, 1, 1, 1, 1],
    ![-1, -1, -1, -1, 0, 0, 0],
    ![-1, -2, -2, -2, -1, 0, -1],
    ![-1, -2, -3, -3, -2, -1, -1],
    ![-1, -2, -3, -4, -2, -1, -2],
    ![-1, -2, -3, -4, -3, -1, -2],
    ![-1, -2, -3, -4, -3, -2, -2],
    ![0, -1, -2, -3, -2, -1, -2],
    ![0, 0, -1, -2, -2, -1, -1],
    ![0, 0, 0, -1, -1, -1, -1]]

theorem rr_dynE7_3 : rr (dynE 7) 3 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 3 9 (EL7_3) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨3, by decide⟩

/-- The `Φ`-orbit of `[P_4]` in `E_7`. -/
def EL7_4 : Fin 10 → Vec 7 :=
  ![![0, 0, 0, 0, 1, 1, 0],
    ![-1, -1, -1, -1, -1, 0, 0],
    ![-1, -2, -2, -2, -1, -1, -1],
    ![0, -1, -2, -2, -1, 0, -1],
    ![-1, -1, -2, -3, -2, -1, -1],
    ![-1, -2, -2, -3, -2, -1, -2],
    ![0, -1, -2, -2, -2, -1, -1],
    ![0, 0, -1, -2, -1, -1, -1],
    ![0, 0, 0, -1, -1, 0, -1],
    ![0, 0, 0, 0, -1, -1, 0]]

theorem rr_dynE7_4 : rr (dynE 7) 4 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 4 9 (EL7_4) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨4, by decide⟩

/-- The `Φ`-orbit of `[P_5]` in `E_7`. -/
def EL7_5 : Fin 10 → Vec 7 :=
  ![![0, 0, 0, 0, 0, 1, 0],
    ![-1, -1, -1, -1, -1, -1, 0],
    ![0, -1, -1, -1, 0, 0, -1],
    ![0, 0, -1, -1, -1, 0, 0],
    ![-1, -1, -1, -2, -1, -1, -1],
    ![0, -1, -1, -1, -1, 0, -1],
    ![0, 0, -1, -1, -1, -1, 0],
    ![0, 0, 0, -1, 0, 0, -1],
    ![0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, -1, 0]]

theorem rr_dynE7_5 : rr (dynE 7) 5 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 5 9 (EL7_5) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨5, by decide⟩

/-- The `Φ`-orbit of `[P_6]` in `E_7`. -/
def EL7_6 : Fin 10 → Vec 7 :=
  ![![0, 0, 0, 0, 0, 0, 1],
    ![-1, -1, -1, -1, 0, 0, -1],
    ![0, -1, -1, -1, -1, 0, 0],
    ![-1, -1, -2, -2, -1, -1, -1],
    ![0, -1, -1, -2, -1, 0, -1],
    ![-1, -1, -2, -2, -2, -1, -1],
    ![0, -1, -1, -2, -1, -1, -1],
    ![0, 0, -1, -1, -1, 0, -1],
    ![0, 0, 0, -1, -1, -1, 0],
    ![0, 0, 0, 0, 0, 0, -1]]

theorem rr_dynE7_6 : rr (dynE 7) 6 = 10 :=
  rr_of_orbit (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)) 6 9 (EL7_6) (EP7)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨6, by decide⟩

/-- The classes `[P_j]` of `E_8`. -/
def EP8 : Fin 8 → Vec 8 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1]]

/-- The `Φ`-orbit of `[P_0]` in `E_8`. -/
def EL8_0 : Fin 16 → Vec 8 :=
  ![![1, 1, 1, 1, 1, 1, 1, 1],
    ![-1, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 0, 0, 0, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -1, -1, 0, -1],
    ![0, -1, -1, -1, -1, -1, -1, 0],
    ![0, 0, -1, -1, -1, 0, 0, -1],
    ![0, 0, 0, -1, -1, -1, 0, 0],
    ![-1, -1, -1, -1, -2, -1, -1, -1],
    ![0, -1, -1, -1, -1, -1, 0, -1],
    ![0, 0, -1, -1, -1, -1, -1, 0],
    ![0, 0, 0, -1, -1, 0, 0, -1],
    ![0, 0, 0, 0, -1, -1, 0, 0],
    ![-1, -1, -1, -1, -1, -1, -1, -1]]

theorem rr_dynE8_0 : rr (dynE 8) 0 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 0 15 (EL8_0) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0, by decide⟩

/-- The `Φ`-orbit of `[P_1]` in `E_8`. -/
def EL8_1 : Fin 16 → Vec 8 :=
  ![![0, 1, 1, 1, 1, 1, 1, 1],
    ![-1, -1, 0, 0, 0, 0, 0, 0],
    ![0, -1, -1, 0, 0, 0, 0, 0],
    ![0, 0, -1, -1, 0, 0, 0, 0],
    ![0, 0, 0, -1, -1, 0, 0, 0],
    ![-1, -1, -1, -1, -2, -1, 0, -1],
    ![-1, -2, -2, -2, -2, -2, -1, -1],
    ![0, -1, -2, -2, -2, -1, -1, -1],
    ![0, 0, -1, -2, -2, -1, 0, -1],
    ![-1, -1, -1, -2, -3, -2, -1, -1],
    ![-1, -2, -2, -2, -3, -2, -1, -2],
    ![0, -1, -2, -2, -2, -2, -1, -1],
    ![0, 0, -1, -2, -2, -1, -1, -1],
    ![0, 0, 0, -1, -2, -1, 0, -1],
    ![-1, -1, -1, -1, -2, -2, -1, -1],
    ![0, -1, -1, -1, -1, -1, -1, -1]]

theorem rr_dynE8_1 : rr (dynE 8) 1 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 1 15 (EL8_1) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨1, by decide⟩

/-- The `Φ`-orbit of `[P_2]` in `E_8`. -/
def EL8_2 : Fin 16 → Vec 8 :=
  ![![0, 0, 1, 1, 1, 1, 1, 1],
    ![-1, -1, -1, 0, 0, 0, 0, 0],
    ![0, -1, -1, -1, 0, 0, 0, 0],
    ![0, 0, -1, -1, -1, 0, 0, 0],
    ![-1, -1, -1, -2, -2, -1, 0, -1],
    ![-1, -2, -2, -2, -3, -2, -1, -1],
    ![-1, -2, -3, -3, -3, -2, -1, -2],
    ![0, -1, -2, -3, -3, -2, -1, -1],
    ![-1, -1, -2, -3, -4, -2, -1, -2],
    ![-1, -2, -2, -3, -4, -3, -1, -2],
    ![-1, -2, -3, -3, -4, -3, -2, -2],
    ![0, -1, -2, -3, -3, -2, -1, -2],
    ![0, 0, -1, -2, -3, -2, -1, -1],
    ![-1, -1, -1, -2, -3, -2, -1, -2],
    ![0, -1, -1, -1, -2, -2, -1, -1],
    ![0, 0, -1, -1, -1, -1, -1, -1]]

theorem rr_dynE8_2 : rr (dynE 8) 2 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 2 15 (EL8_2) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨2, by decide⟩

/-- The `Φ`-orbit of `[P_3]` in `E_8`. -/
def EL8_3 : Fin 16 → Vec 8 :=
  ![![0, 0, 0, 1, 1, 1, 1, 1],
    ![-1, -1, -1, -1, 0, 0, 0, 0],
    ![0, -1, -1, -1, -1, 0, 0, 0],
    ![-1, -1, -2, -2, -2, -1, 0, -1],
    ![-1, -2, -2, -3, -3, -2, -1, -1],
    ![-1, -2, -3, -3, -4, -2, -1, -2],
    ![-1, -2, -3, -4, -4, -3, -1, -2],
    ![-1, -2, -3, -4, -5, -3, -2, -2],
    ![-1, -2, -3, -4, -5, -3, -1, -3],
    ![-1, -2, -3, -4, -5, -4, -2, -2],
    ![-1, -2, -3, -4, -5, -3, -2, -3],
    ![0, -1, -2, -3, -4, -3, -1, -2],
    ![-1, -1, -2, -3, -4, -3, -2, -2],
    ![0, -1, -1, -2, -3, -2, -1, -2],
    ![0, 0, -1, -1, -2, -2, -1, -1],
    ![0, 0, 0, -1, -1, -1, -1, -1]]

theorem rr_dynE8_3 : rr (dynE 8) 3 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 3 15 (EL8_3) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨3, by decide⟩

/-- The `Φ`-orbit of `[P_4]` in `E_8`. -/
def EL8_4 : Fin 16 → Vec 8 :=
  ![![0, 0, 0, 0, 1, 1, 1, 1],
    ![-1, -1, -1, -1, -1, 0, 0, 0],
    ![-1, -2, -2, -2, -2, -1, 0, -1],
    ![-1, -2, -3, -3, -3, -2, -1, -1],
    ![-1, -2, -3, -4, -4, -2, -1, -2],
    ![-1, -2, -3, -4, -5, -3, -1, -2],
    ![-2, -3, -4, -5, -6, -4, -2, -3],
    ![-1, -3, -4, -5, -6, -4, -2, -3],
    ![-1, -2, -4, -5, -6, -4, -2, -3],
    ![-1, -2, -3, -5, -6, -4, -2, -3],
    ![-1, -2, -3, -4, -6, -4, -2, -3],
    ![-1, -2, -3, -4, -5, -4, -2, -3],
    ![0, -1, -2, -3, -4, -3, -2, -2],
    ![0, 0, -1, -2, -3, -2, -1, -2],
    ![0, 0, 0, -1, -2, -2, -1, -1],
    ![0, 0, 0, 0, -1, -1, -1, -1]]

theorem rr_dynE8_4 : rr (dynE 8) 4 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 4 15 (EL8_4) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨4, by decide⟩

/-- The `Φ`-orbit of `[P_5]` in `E_8`. -/
def EL8_5 : Fin 16 → Vec 8 :=
  ![![0, 0, 0, 0, 0, 1, 1, 0],
    ![-1, -1, -1, -1, -1, -1, 0, 0],
    ![-1, -2, -2, -2, -2, -1, -1, -1],
    ![0, -1, -2, -2, -2, -1, 0, -1],
    ![-1, -1, -2, -3, -3, -2, -1, -1],
    ![-1, -2, -2, -3, -4, -2, -1, -2],
    ![-1, -2, -3, -3, -4, -3, -1, -2],
    ![-1, -2, -3, -4, -4, -3, -2, -2],
    ![0, -1, -2, -3, -4, -2, -1, -2],
    ![-1, -1, -2, -3, -4, -3, -1, -2],
    ![-1, -2, -2, -3, -4, -3, -2, -2],
    ![0, -1, -2, -2, -3, -2, -1, -2],
    ![0, 0, -1, -2, -2, -2, -1, -1],
    ![0, 0, 0, -1, -2, -1, -1, -1],
    ![0, 0, 0, 0, -1, -1, 0, -1],
    ![0, 0, 0, 0, 0, -1, -1, 0]]

theorem rr_dynE8_5 : rr (dynE 8) 5 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 5 15 (EL8_5) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨5, by decide⟩

/-- The `Φ`-orbit of `[P_6]` in `E_8`. -/
def EL8_6 : Fin 16 → Vec 8 :=
  ![![0, 0, 0, 0, 0, 0, 1, 0],
    ![-1, -1, -1, -1, -1, -1, -1, 0],
    ![0, -1, -1, -1, -1, 0, 0, -1],
    ![0, 0, -1, -1, -1, -1, 0, 0],
    ![-1, -1, -1, -2, -2, -1, -1, -1],
    ![0, -1, -1, -1, -2, -1, 0, -1],
    ![-1, -1, -2, -2, -2, -2, -1, -1],
    ![0, -1, -1, -2, -2, -1, -1, -1],
    ![0, 0, -1, -1, -2, -1, 0, -1],
    ![-1, -1, -1, -2, -2, -2, -1, -1],
    ![0, -1, -1, -1, -2, -1, -1, -1],
    ![0, 0, -1, -1, -1, -1, 0, -1],
    ![0, 0, 0, -1, -1, -1, -1, 0],
    ![0, 0, 0, 0, -1, 0, 0, -1],
    ![0, 0, 0, 0, 0, -1, 0, 0],
    ![0, 0, 0, 0, 0, 0, -1, 0]]

theorem rr_dynE8_6 : rr (dynE 8) 6 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 6 15 (EL8_6) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨6, by decide⟩

/-- The `Φ`-orbit of `[P_7]` in `E_8`. -/
def EL8_7 : Fin 16 → Vec 8 :=
  ![![0, 0, 0, 0, 0, 0, 0, 1],
    ![-1, -1, -1, -1, -1, 0, 0, -1],
    ![0, -1, -1, -1, -1, -1, 0, 0],
    ![-1, -1, -2, -2, -2, -1, -1, -1],
    ![0, -1, -1, -2, -2, -1, 0, -1],
    ![-1, -1, -2, -2, -3, -2, -1, -1],
    ![-1, -2, -2, -3, -3, -2, -1, -2],
    ![0, -1, -2, -2, -3, -2, -1, -1],
    ![-1, -1, -2, -3, -3, -2, -1, -2],
    ![0, -1, -1, -2, -3, -2, -1, -1],
    ![-1, -1, -2, -2, -3, -2, -1, -2],
    ![0, -1, -1, -2, -2, -2, -1, -1],
    ![0, 0, -1, -1, -2, -1, -1, -1],
    ![0, 0, 0, -1, -1, -1, 0, -1],
    ![0, 0, 0, 0, -1, -1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 0, -1]]

theorem rr_dynE8_7 : rr (dynE 8) 7 = 16 :=
  rr_of_orbit (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)) 7 15 (EL8_7) (EP8)
    (by norm_num) (by decide) (by decide) (by decide) (by decide) (by decide) ⟨7, by decide⟩

/-! ### Catalan numbers and the deletions `E_n ∖ i` -/

lemma catalan_vals : catalan 4 = 14 ∧ catalan 5 = 42 ∧ catalan 6 = 132 ∧ catalan 7 = 429 ∧
    catalan 8 = 1430 := by
  have h3 : (3 + 2) * catalan 4 = 2 * (2 * 3 + 1) * catalan 3 := catalan_rec 3
  have h4 : (4 + 2) * catalan 5 = 2 * (2 * 4 + 1) * catalan 4 := catalan_rec 4
  have h5 : (5 + 2) * catalan 6 = 2 * (2 * 5 + 1) * catalan 5 := catalan_rec 5
  have h6 : (6 + 2) * catalan 7 = 2 * (2 * 6 + 1) * catalan 6 := catalan_rec 6
  have h7 : (7 + 2) * catalan 8 = 2 * (2 * 7 + 1) * catalan 7 := catalan_rec 7
  rw [catalan_three] at h3
  omega

lemma NQ_A (k : ℕ) : NQ (dynA k) = catalan (k + 1) := NQ_dynA k

/-- Identification of a quiver with a standard Dynkin orientation through a relabelling. -/
lemma NQ_of_orient {k : ℕ} {Q : Mat k} (hQ : IsSkew Q) (hup : UpperLabelled Q) {Y : DynkinFamily}
    (hY : Y.Valid k) (σ : Equiv.Perm (Fin k)) (habs : ∀ i j, |Q (σ i) (σ j)| = |Y.quiver k i j|) :
    NQ Q = NQ (Y.quiver k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by cases Y <;> simp [DynkinFamily.Valid] at hY <;> omega⟩
  have hpdY := DynkinFamily.posDef_cartan hY
  exact NQ_eq hQ hup (posDef_of_abs σ habs hpdY) (Y.quiver_isSkew _) (Y.quiver_upper _) hpdY hY
    (IsOrientationOf.mutEquiv_quiver hY ⟨hQ, σ, habs⟩) ⟨[], 1, by simp [relabel]⟩

/-- The relabelling `D_5' → D_5` (branch at `1` vs. `2`). -/
def σD5 : Equiv.Perm (Fin 5) := ⟨![3, 2, 1, 0, 4], ![3, 2, 1, 0, 4], by decide, by decide⟩

/-- The relabelling `A_4' → A_4` (path `3 - 0 - 1 - 2`). -/
def σA4 : Equiv.Perm (Fin 4) := ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩

/-- The split moving the isolated middle vertex to the end. -/
def eSwap (k : ℕ) : Fin (k + 2) ⊕ Fin 1 ≃ Fin (k + 3) :=
  finSumFinEquiv.trans (Equiv.swap (Fin.last (k + 2)) ⟨k + 1, by omega⟩)

section E6

lemma Q6_isSkew (i : Fin 6) : IsSkew (Qdel (dynE 6) i) := Qdel_isSkew (dynE_isSkew 6) i
lemma Q6_upper (i : Fin 6) : UpperLabelled (Qdel (dynE 6) i) := Qdel_upper (dynE_upper 6) i

lemma NQ_E6_0 : NQ (Qdel (dynE 6) 0) = 182 := by
  rw [NQ_of_orient (Q6_isSkew 0) (Q6_upper 0) (Y := DynkinFamily.D) (by simp [DynkinFamily.Valid]) σD5
    (by decide)]
  show NQ (dynD 5) = 182
  rw [NQ_dynD 5 (by norm_num)]; rw [catalan_vals.1]

lemma NQ_E6_1 : NQ (Qdel (dynE 6) 1) = 84 := by
  set e : Fin 1 ⊕ Fin 4 ≃ Fin 5 := finSumFinEquiv with he
  rw [NQ_split e (Q6_isSkew 1) (Q6_upper 1) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 6) 1).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 1 := by rw [he]; decide
  have e2 : NQ ((Qdel (dynE 6) 1).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) = NQ (dynA 4) :=
    NQ_of_orient (Y := DynkinFamily.A) (by rw [he]; decide) (by rw [he]; decide)
      (by simp [DynkinFamily.Valid]) σA4 (by rw [he]; decide)
  rw [e1, e2, NQ_A, NQ_A, catalan_two, catalan_vals.2.1]

lemma NQ_E6_2 : NQ (Qdel (dynE 6) 2) = 50 := by
  set e : Fin 2 ⊕ Fin 3 ≃ Fin 5 := finSumFinEquiv with he
  set e' : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv with he'
  rw [NQ_split e (Q6_isSkew 2) (Q6_upper 2) (by rw [he]; decide)]
  rw [NQ_split e' (by rw [he]; decide) (by rw [he]; decide) (by rw [he, he']; decide)]
  have e1 : (Qdel (dynE 6) 2).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 2 := by rw [he]; decide
  have e2 : ((Qdel (dynE 6) 2).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inl)
      (e' ∘ Sum.inl) = dynA 2 := by rw [he, he']; decide
  have e3 : ((Qdel (dynE 6) 2).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inr)
      (e' ∘ Sum.inr) = dynA 1 := by rw [he, he']; decide
  rw [e1, e2, e3, NQ_A, NQ_A, catalan_two, catalan_three]

lemma NQ_E6_3 : NQ (Qdel (dynE 6) 3) = 84 := by
  set e : Fin 4 ⊕ Fin 1 ≃ Fin 5 := eSwap 2 with he
  rw [NQ_split e (Q6_isSkew 3) (Q6_upper 3) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 6) 3).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 4 := by rw [he]; decide
  have e2 : (Qdel (dynE 6) 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) = dynA 1 := by rw [he]; decide
  rw [e1, e2, NQ_A, NQ_A, catalan_two, catalan_vals.2.1]

lemma NQ_E6_4 : NQ (Qdel (dynE 6) 4) = 182 := by
  rw [show Qdel (dynE 6) 4 = dynD 5 by decide, NQ_dynD 5 (by norm_num), catalan_vals.1]

lemma NQ_E6_5 : NQ (Qdel (dynE 6) 5) = 132 := by
  rw [show Qdel (dynE 6) 5 = dynA 5 by decide, NQ_A, catalan_vals.2.2.1]

/-- **`N(E_6) = 833`.** -/
theorem NQ_dynE6 : NQ (dynE 6) = 833 := by
  have h := recursion (m := 5) (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num))
  rw [Fin.sum_univ_six, rr_dynE6_0, rr_dynE6_1, rr_dynE6_2, rr_dynE6_3, rr_dynE6_4, rr_dynE6_5,
    NQ_E6_0, NQ_E6_1, NQ_E6_2, NQ_E6_3, NQ_E6_4, NQ_E6_5] at h
  omega

end E6

section E7

lemma Q7_isSkew (i : Fin 7) : IsSkew (Qdel (dynE 7) i) := Qdel_isSkew (dynE_isSkew 7) i
lemma Q7_upper (i : Fin 7) : UpperLabelled (Qdel (dynE 7) i) := Qdel_upper (dynE_upper 7) i

lemma NQ_E7_0 : NQ (Qdel (dynE 7) 0) = 833 := by
  rw [show Qdel (dynE 7) 0 = dynE 6 by decide, NQ_dynE6]

lemma NQ_E7_1 : NQ (Qdel (dynE 7) 1) = 364 := by
  set e : Fin 1 ⊕ Fin 5 ≃ Fin 6 := finSumFinEquiv with he
  rw [NQ_split e (Q7_isSkew 1) (Q7_upper 1) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 7) 1).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 1 := by rw [he]; decide
  have e2 : NQ ((Qdel (dynE 7) 1).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) = NQ (dynD 5) :=
    NQ_of_orient (Y := DynkinFamily.D) (by rw [he]; decide) (by rw [he]; decide)
      (by simp [DynkinFamily.Valid]) σD5 (by rw [he]; decide)
  rw [e1, e2, NQ_A, NQ_dynD 5 (by norm_num), catalan_two, catalan_vals.1]

lemma NQ_E7_2 : NQ (Qdel (dynE 7) 2) = 210 := by
  set e : Fin 2 ⊕ Fin 4 ≃ Fin 6 := finSumFinEquiv with he
  rw [NQ_split e (Q7_isSkew 2) (Q7_upper 2) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 7) 2).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 2 := by rw [he]; decide
  have e2 : NQ ((Qdel (dynE 7) 2).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) = NQ (dynA 4) :=
    NQ_of_orient (Y := DynkinFamily.A) (by rw [he]; decide) (by rw [he]; decide)
      (by simp [DynkinFamily.Valid]) σA4 (by rw [he]; decide)
  rw [e1, e2, NQ_A, NQ_A, catalan_three, catalan_vals.2.1]

lemma NQ_E7_3 : NQ (Qdel (dynE 7) 3) = 140 := by
  set e : Fin 3 ⊕ Fin 3 ≃ Fin 6 := finSumFinEquiv with he
  set e' : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv with he'
  rw [NQ_split e (Q7_isSkew 3) (Q7_upper 3) (by rw [he]; decide)]
  rw [NQ_split e' (Q := (Qdel (dynE 7) 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) (by rw [he]; decide)
    (by rw [he]; decide) (by rw [he, he']; decide)]
  have e1 : (Qdel (dynE 7) 3).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 3 := by rw [he]; decide
  have e2 : ((Qdel (dynE 7) 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inl)
      (e' ∘ Sum.inl) = dynA 2 := by rw [he, he']; decide
  have e3 : ((Qdel (dynE 7) 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inr)
      (e' ∘ Sum.inr) = dynA 1 := by rw [he, he']; decide
  rw [e1, e2, e3, NQ_A, NQ_A, NQ_A, catalan_two, catalan_three, catalan_vals.1]

lemma NQ_E7_4 : NQ (Qdel (dynE 7) 4) = 264 := by
  set e : Fin 5 ⊕ Fin 1 ≃ Fin 6 := eSwap 3 with he
  rw [NQ_split e (Q7_isSkew 4) (Q7_upper 4) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 7) 4).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 5 := by rw [he]; decide
  have e2 : (Qdel (dynE 7) 4).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) = dynA 1 := by rw [he]; decide
  rw [e1, e2, NQ_A, NQ_A, catalan_two, catalan_vals.2.2.1]

lemma NQ_E7_5 : NQ (Qdel (dynE 7) 5) = 672 := by
  rw [show Qdel (dynE 7) 5 = dynD 6 by decide, NQ_dynD 6 (by norm_num), catalan_vals.2.1]

lemma NQ_E7_6 : NQ (Qdel (dynE 7) 6) = 429 := by
  rw [show Qdel (dynE 7) 6 = dynA 6 by decide, NQ_A, catalan_vals.2.2.2.1]

/-- **`N(E_7) = 4160`.** -/
theorem NQ_dynE7 : NQ (dynE 7) = 4160 := by
  have h := recursion (m := 6) (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num))
  rw [Fin.sum_univ_seven, rr_dynE7_0, rr_dynE7_1, rr_dynE7_2, rr_dynE7_3, rr_dynE7_4, rr_dynE7_5,
    rr_dynE7_6, NQ_E7_0, NQ_E7_1, NQ_E7_2, NQ_E7_3, NQ_E7_4, NQ_E7_5, NQ_E7_6] at h
  omega

end E7

section E8

lemma Q8_isSkew (i : Fin 8) : IsSkew (Qdel (dynE 8) i) := Qdel_isSkew (dynE_isSkew 8) i
lemma Q8_upper (i : Fin 8) : UpperLabelled (Qdel (dynE 8) i) := Qdel_upper (dynE_upper 8) i

lemma NQ_E8_0 : NQ (Qdel (dynE 8) 0) = 4160 := by
  rw [show Qdel (dynE 8) 0 = dynE 7 by decide, NQ_dynE7]

lemma NQ_E8_1 : NQ (Qdel (dynE 8) 1) = 1666 := by
  set e : Fin 1 ⊕ Fin 6 ≃ Fin 7 := finSumFinEquiv with he
  rw [NQ_split e (Q8_isSkew 1) (Q8_upper 1) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 8) 1).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 1 := by rw [he]; decide
  have e2 : (Qdel (dynE 8) 1).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) = dynE 6 := by rw [he]; decide
  rw [e1, e2, NQ_A, NQ_dynE6, catalan_two]

lemma NQ_E8_2 : NQ (Qdel (dynE 8) 2) = 910 := by
  set e : Fin 2 ⊕ Fin 5 ≃ Fin 7 := finSumFinEquiv with he
  rw [NQ_split e (Q8_isSkew 2) (Q8_upper 2) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 8) 2).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 2 := by rw [he]; decide
  have e2 : NQ ((Qdel (dynE 8) 2).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) = NQ (dynD 5) :=
    NQ_of_orient (Y := DynkinFamily.D) (by rw [he]; decide) (by rw [he]; decide)
      (by simp [DynkinFamily.Valid]) σD5 (by rw [he]; decide)
  rw [e1, e2, NQ_A, NQ_dynD 5 (by norm_num), catalan_three, catalan_vals.1]

lemma NQ_E8_3 : NQ (Qdel (dynE 8) 3) = 588 := by
  set e : Fin 3 ⊕ Fin 4 ≃ Fin 7 := finSumFinEquiv with he
  rw [NQ_split e (Q8_isSkew 3) (Q8_upper 3) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 8) 3).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 3 := by rw [he]; decide
  have e2 : NQ ((Qdel (dynE 8) 3).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)) = NQ (dynA 4) :=
    NQ_of_orient (Y := DynkinFamily.A) (by rw [he]; decide) (by rw [he]; decide)
      (by simp [DynkinFamily.Valid]) σA4 (by rw [he]; decide)
  rw [e1, e2, NQ_A, NQ_A, catalan_vals.1, catalan_vals.2.1]

lemma NQ_E8_4 : NQ (Qdel (dynE 8) 4) = 420 := by
  set e : Fin 4 ⊕ Fin 3 ≃ Fin 7 := finSumFinEquiv with he
  set e' : Fin 2 ⊕ Fin 1 ≃ Fin 3 := finSumFinEquiv with he'
  rw [NQ_split e (Q8_isSkew 4) (Q8_upper 4) (by rw [he]; decide)]
  rw [NQ_split e' (by rw [he]; decide) (by rw [he]; decide) (by rw [he, he']; decide)]
  have e1 : (Qdel (dynE 8) 4).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 4 := by rw [he]; decide
  have e2 : ((Qdel (dynE 8) 4).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inl)
      (e' ∘ Sum.inl) = dynA 2 := by rw [he, he']; decide
  have e3 : ((Qdel (dynE 8) 4).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).submatrix (e' ∘ Sum.inr)
      (e' ∘ Sum.inr) = dynA 1 := by rw [he, he']; decide
  rw [e1, e2, e3, NQ_A, NQ_A, NQ_A, catalan_two, catalan_three, catalan_vals.2.1]

lemma NQ_E8_5 : NQ (Qdel (dynE 8) 5) = 858 := by
  set e : Fin 6 ⊕ Fin 1 ≃ Fin 7 := eSwap 4 with he
  rw [NQ_split e (Q8_isSkew 5) (Q8_upper 5) (by rw [he]; decide)]
  have e1 : (Qdel (dynE 8) 5).submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) = dynA 6 := by rw [he]; decide
  have e2 : (Qdel (dynE 8) 5).submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) = dynA 1 := by rw [he]; decide
  rw [e1, e2, NQ_A, NQ_A, catalan_two, catalan_vals.2.2.2.1]

lemma NQ_E8_6 : NQ (Qdel (dynE 8) 6) = 2508 := by
  rw [show Qdel (dynE 8) 6 = dynD 7 by decide, NQ_dynD 7 (by norm_num), catalan_vals.2.2.1]

lemma NQ_E8_7 : NQ (Qdel (dynE 8) 7) = 1430 := by
  rw [show Qdel (dynE 8) 7 = dynA 7 by decide, NQ_A, catalan_vals.2.2.2.2]

/-- **`N(E_8) = 25080`.** -/
theorem NQ_dynE8 : NQ (dynE 8) = 25080 := by
  have h := recursion (m := 7) (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num))
  rw [Fin.sum_univ_eight, rr_dynE8_0, rr_dynE8_1, rr_dynE8_2, rr_dynE8_3, rr_dynE8_4, rr_dynE8_5,
    rr_dynE8_6, rr_dynE8_7, NQ_E8_0, NQ_E8_1, NQ_E8_2, NQ_E8_3, NQ_E8_4, NQ_E8_5, NQ_E8_6, NQ_E8_7] at h
  omega

end E8

/-- `|Realized (dynE n)|`: `42`, `70`, `128`. -/
theorem card_realized_dynE6 : (Realized (dynE 6)).ncard = 42 := by
  rw [ncard_realized_eq_sum (dynE_isSkew 6) (dynE_upper 6) (posDef_dynE (by norm_num)), Fin.sum_univ_six,
    rr_dynE6_0, rr_dynE6_1, rr_dynE6_2, rr_dynE6_3, rr_dynE6_4, rr_dynE6_5]

theorem card_realized_dynE7 : (Realized (dynE 7)).ncard = 70 := by
  rw [ncard_realized_eq_sum (dynE_isSkew 7) (dynE_upper 7) (posDef_dynE (by norm_num)), Fin.sum_univ_seven,
    rr_dynE7_0, rr_dynE7_1, rr_dynE7_2, rr_dynE7_3, rr_dynE7_4, rr_dynE7_5, rr_dynE7_6]

theorem card_realized_dynE8 : (Realized (dynE 8)).ncard = 128 := by
  rw [ncard_realized_eq_sum (dynE_isSkew 8) (dynE_upper 8) (posDef_dynE (by norm_num)), Fin.sum_univ_eight,
    rr_dynE8_0, rr_dynE8_1, rr_dynE8_2, rr_dynE8_3, rr_dynE8_4, rr_dynE8_5, rr_dynE8_6, rr_dynE8_7]

end QuiverMutation.FZCount
