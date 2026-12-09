import QuiverMutation.Checker
import QuiverMutation.SkewSel.CertificateS

/-!
# Boolean checking of skew-symmetrizable certificates

The simple-reflection descent in `Checker` already computes with arbitrary Cartan matrices.
For its correctness on species, use sign coherence and the positivity of a reflected nonnegative
real root other than the corresponding simple root.
-/

namespace QuiverMutation.SkewSel

open Matrix QuiverMutation.SignCohSym QuiverMutation.Skew Skew.ChainS

variable {n : ℕ} {d0 d : Fin n → ℤ} {B : Mat n}

/-- Reversing the simple reflections of a successful descent witnesses a real root. -/
lemma rootDescent_soundS (B : Mat n) :
    ∀ (fuel : ℕ) (v : Vec n), rootDescent (cartan B) fuel v = true → IsRealRoot (cartan B) v
  | 0, v, h => by simp [rootDescent] at h
  | fuel + 1, v, h => by
    unfold rootDescent at h
    by_cases hs : ∃ i, v = simple i
    · obtain ⟨i, rfl⟩ := hs
      exact .simple i
    · rw [if_neg hs] at h
      split at h
      · rename_i i _
        have hr := (rootDescent_soundS B fuel _ h).reflect i
        change IsRealRoot (cartan B) (rS B i *ᵥ (rS B i *ᵥ v)) at hr
        rwa [rS_rS] at hr
      · simp at h

lemma isRealRootB_soundS (hB : IsSymz d B) {v : Vec n} (h : isRealRootB (cartan B) v = true) :
    IsRealRoot (cartan B) v := by
  unfold isRealRootB at h
  split_ifs at h
  · exact rootDescent_soundS B _ _ h
  · simpa only [neg_neg] using realRoot_neg hB (rootDescent_soundS B _ _ h)

/-- Each descent step lowers the height of a positive real root until it reaches a simple root. -/
lemma rootDescent_completeS (hB : IsSymz d B) :
    ∀ (fuel : ℕ) (v : Vec n), IsRealRoot (cartan B) v → Nonneg v → height v ≤ fuel →
      rootDescent (cartan B) fuel v = true
  | 0, v, hr, hv, hh => by
    have hpos : 0 < height v := htS_pos hv (realRoot_ne_zero hB hr)
    omega
  | fuel + 1, v, hr, hv, hh => by
    unfold rootDescent
    by_cases hs : ∃ i, v = simple i
    · rw [if_pos hs]
    rw [if_neg hs]
    obtain ⟨i₀, hi₀⟩ := exists_cartan_pos hB hr hv
    cases hfind : (List.finRange n).find? (fun i => 0 < (cartan B *ᵥ v) i) with
    | none =>
      have h := List.find?_eq_none.1 hfind i₀ (List.mem_finRange _)
      simp [hi₀] at h
    | some i =>
      have hi : 0 < (cartan B *ᵥ v) i := by simpa using List.find?_some hfind
      let w := rS B i *ᵥ v
      have hheight : height w = height v - (cartan B *ᵥ v) i := by
        change htS (rS B i *ᵥ v) = htS v - (cartan B *ᵥ v) i
        rw [rS_mulVec, htS_sub, htS_smul, htS_simple, mul_one]
      exact rootDescent_completeS hB fuel w (hr.reflect i)
        (reflSimple_nonneg_of_neS hB hr hv (fun he => hs ⟨i, he⟩)) (by omega)

lemma isRealRootB_completeS (hB : IsSymz d B) {v : Vec n} (hr : IsRealRoot (cartan B) v) :
    isRealRootB (cartan B) v = true := by
  unfold isRealRootB
  split_ifs with hp hn
  · exact rootDescent_completeS hB _ v hr hp (Int.self_le_toNat _)
  · exact rootDescent_completeS hB _ (-v) (realRoot_neg hB hr) (fun i => by simpa using hn i)
      (Int.self_le_toNat _)
  · exact (hn ((realRootS_sign hB hr).resolve_left hp)).elim

/-- The root test used by the checker recognizes exactly the real roots of the Cartan matrix. -/
theorem isRealRootB_iffS (hB : IsSymz d B) (v : Vec n) :
    isRealRootB (cartan B) v = true ↔ IsRealRoot (cartan B) v :=
  ⟨isRealRootB_soundS hB, isRealRootB_completeS hB⟩

local instance (e : Fin n → ℤ) (Q : Mat n) : Decidable (IsSymz e Q) := by
  unfold IsSymz
  infer_instance

/-- The matrix and sign checks of `CertificateS.Valid`. -/
def CertificateS.checkAlgebra (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n) : Bool :=
  let U := companionS d0 c.B0
  decide (IsSymz d0 c.B0) && decide (UpperLabelled c.B0) &&
    decide (∀ a b, a ≠ b → SameSign (c.r a) (c.r b) → bil (symz d0 c.B0) (c.r a) (c.r b) ≤ 0) &&
    decide (∀ a b, a < b → ¬ (Nonpos (c.r a) ∧ Nonneg (c.r b))) &&
    decide (∀ a b, b < a → bil U (c.r a) (c.r b) = 0) &&
    decide (∀ a, bil U (c.r a) (c.r a) = d (c.σ a)) &&
    decide (∀ a b, Om d B (c.σ a) (c.σ b) = bil (Om d0 c.B0) (c.r a) (c.r b))

/-- Decide validity by checking the Gram and exchange data and testing all candidate roots. -/
def CertificateS.check (c : CertificateS n) (d0 d : Fin n → ℤ) (B : Mat n) : Bool :=
  c.checkAlgebra d0 d B && (List.finRange n).all (fun a => isRealRootB (cartan c.B0) (c.r a))

variable {c : CertificateS n}

theorem CertificateS.check_iff : c.check d0 d B = true ↔ c.Valid d0 d B := by
  simp only [CertificateS.check, CertificateS.checkAlgebra, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hs, hu⟩, ho⟩, hp⟩, hl⟩, hd⟩, he⟩, hr⟩
    exact ⟨hs, hu, fun a => isRealRootB_soundS hs (hr a), ho, hp, hl, hd, he⟩
  · intro h
    exact ⟨⟨⟨⟨⟨⟨⟨h.symz, h.upper⟩, h.obtuse⟩, h.posFirst⟩, h.gramLower⟩, h.gramDiag⟩, h.exchange⟩,
      fun a => isRealRootB_completeS h.symz (h.roots a)⟩

theorem CertificateS.check_sound (h : c.check d0 d B = true) : c.Valid d0 d B := check_iff.1 h

theorem CertificateS.check_complete (h : c.Valid d0 d B) : c.check d0 d B = true := check_iff.2 h

/-- A certificate accepted by the checker proves mutation-acyclicity. -/
theorem CertificateS.mutationAcyclic_of_check (h : c.check d0 d B = true) : MutationAcyclic B :=
  (CertificateS.check_sound h).mutationAcyclic

end QuiverMutation.SkewSel
