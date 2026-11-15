import QuiverMutation.DecideExp
import QuiverMutation.DecideEquiv

/-!
# Small certificates relative to a given acyclic quiver

Towards Theorem D's equivalence claim without Caldero–Keller. For an acyclic `Q` and `B` in its
mutation class, some quiver `M` reachable from `B` inside a box has a small certificate whose
acyclic quiver is obtained from `Q` by at most `n²` reflections at sinks and sources (`relSeed`).

* `ReflWithin L Y X`: `X` is obtained from `Y` by at most `L` reflections at sinks and sources,
  followed by a relabelling.
* `pot_lt`: at a sorted connected wild quiver the slope potential `∏_a r_last / r_a` is below
  `ρ^{2m(m+1)}` (consecutive ratios are `< ρ²`, by the arrow inequality and connectivity), so a
  slope reference is reached in at most `m(m+1)` source steps (`slopeRef_within`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

/-! ### Reflection paths and relabelling, gluing -/

lemma isSinkOrSource_relabel (τ : Equiv.Perm (Fin n)) (X : Mat n) (k : Fin n) :
    IsSinkOrSource (relabel τ X) k ↔ IsSinkOrSource X (τ k) := by
  unfold IsSinkOrSource
  simp only [relabel_apply]
  constructor
  · rintro (h | h)
    · left; intro j; simpa using h (τ.symm j)
    · right; intro j; simpa using h (τ.symm j)
  · rintro (h | h)
    · left; intro j; exact h (τ j)
    · right; intro j; exact h (τ j)

lemma reflPathOK_relabel (τ : Equiv.Perm (Fin n)) (X : Mat n) (p : List (Fin n)) :
    reflPathOK (relabel τ X) p = reflPathOK X (p.map τ) := by
  induction p generalizing X with
  | nil => rfl
  | cons k p ih =>
    simp only [reflPathOK, List.map_cons]
    rw [← relabel_mutate, ih]
    congr 1
    exact decide_eq_decide.2 (isSinkOrSource_relabel τ X k)

section GlueRefl

variable {k m : ℕ}

lemma isSinkOrSource_glue_left (M1 : Mat k) (M2 : Mat m) (a : Fin k) :
    IsSinkOrSource (glue M1 M2) (Fin.castAdd m a) ↔ IsSinkOrSource M1 a := by
  unfold IsSinkOrSource
  constructor
  · rintro (h | h)
    · left; intro j; simpa using h (Fin.castAdd m j)
    · right; intro j; simpa using h (Fin.castAdd m j)
  · rintro (h | h)
    · left; intro j
      induction j using Fin.addCases with
      | left j => simpa using h j
      | right j => simp
    · right; intro j
      induction j using Fin.addCases with
      | left j => simpa using h j
      | right j => simp

lemma isSinkOrSource_glue_right (M1 : Mat k) (M2 : Mat m) (b : Fin m) :
    IsSinkOrSource (glue M1 M2) (Fin.natAdd k b) ↔ IsSinkOrSource M2 b := by
  unfold IsSinkOrSource
  constructor
  · rintro (h | h)
    · left; intro j; simpa using h (Fin.natAdd k j)
    · right; intro j; simpa using h (Fin.natAdd k j)
  · rintro (h | h)
    · left; intro j
      induction j using Fin.addCases with
      | left j => simp
      | right j => simpa using h j
    · right; intro j
      induction j using Fin.addCases with
      | left j => simp
      | right j => simpa using h j

lemma reflPathOK_glue_left (M1 : Mat k) (M2 : Mat m) (p : List (Fin k)) :
    reflPathOK (glue M1 M2) (p.map (Fin.castAdd m)) = reflPathOK M1 p := by
  induction p generalizing M1 with
  | nil => rfl
  | cons a p ih =>
    simp only [reflPathOK, List.map_cons, mutate_glue_left, ih]
    congr 1
    exact decide_eq_decide.2 (isSinkOrSource_glue_left M1 M2 a)

lemma reflPathOK_glue_right (M1 : Mat k) (M2 : Mat m) (p : List (Fin m)) :
    reflPathOK (glue M1 M2) (p.map (Fin.natAdd k)) = reflPathOK M2 p := by
  induction p generalizing M2 with
  | nil => rfl
  | cons b p ih =>
    simp only [reflPathOK, List.map_cons, mutate_glue_right, ih]
    congr 1
    exact decide_eq_decide.2 (isSinkOrSource_glue_right M1 M2 b)

lemma mutateSeq_glue_maps (M1 : Mat k) (M2 : Mat m) (p1 : List (Fin k)) (p2 : List (Fin m)) :
    mutateSeq (p1.map (Fin.castAdd m) ++ p2.map (Fin.natAdd k)) (glue M1 M2) =
      glue (mutateSeq p1 M1) (mutateSeq p2 M2) := by
  rw [mutateSeq_glue]
  congr 2
  · simp [List.filterMap_append, List.filterMap_map, projL, Function.comp_def]
  · simp [List.filterMap_append, List.filterMap_map, projR, Function.comp_def]

end GlueRefl

/-- `X` is obtained from `Y` by at most `L` reflections at sinks and sources, then relabelled. -/
def ReflWithin (L : ℕ) (Y X : Mat n) : Prop :=
  ∃ (p : List (Fin n)) (π : Equiv.Perm (Fin n)), p.length ≤ L ∧ reflPathOK Y p = true ∧
    X = relabel π (mutateSeq p Y)

lemma ReflWithin.relabel_self (Y : Mat n) (π : Equiv.Perm (Fin n)) :
    ReflWithin 0 Y (relabel π Y) := ⟨[], π, le_refl _, rfl, rfl⟩

lemma ReflWithin.mono {L L' : ℕ} {Y X : Mat n} (h : ReflWithin L Y X) (hL : L ≤ L') :
    ReflWithin L' Y X := by
  obtain ⟨p, π, hp, hok, rfl⟩ := h
  exact ⟨p, π, hp.trans hL, hok, rfl⟩

lemma ReflWithin.trans {L1 L2 : ℕ} {Y X Z : Mat n} (h1 : ReflWithin L1 Y X)
    (h2 : ReflWithin L2 X Z) : ReflWithin (L1 + L2) Y Z := by
  obtain ⟨p, π, hp, hok, rfl⟩ := h1
  obtain ⟨p', π', hp', hok', rfl⟩ := h2
  refine ⟨p ++ p'.map π, π'.trans π, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · rw [reflPathOK_append, hok, Bool.true_and, ← reflPathOK_relabel]; exact hok'
  · rw [mutateSeq_append, ← relabel_mutateSeq, relabel_relabel]

lemma ReflWithin.mutEquiv {L : ℕ} {Y X : Mat n} (h : ReflWithin L Y X) : MutEquiv Y X := by
  obtain ⟨p, π, -, -, rfl⟩ := h
  exact ⟨p, π.symm, by rw [relabel_symm]⟩

lemma ReflWithin.of_relabel_left {L : ℕ} {Y X : Mat n} {τ : Equiv.Perm (Fin n)}
    (h : ReflWithin L (relabel τ Y) X) : ReflWithin L Y X := by
  have := (ReflWithin.relabel_self Y τ).trans h
  rwa [zero_add] at this

lemma ReflWithin.glue {k m L1 L2 : ℕ} {Y1 X1 : Mat k} {Y2 X2 : Mat m}
    (h1 : ReflWithin L1 Y1 X1) (h2 : ReflWithin L2 Y2 X2) :
    ReflWithin (L1 + L2) (glue Y1 Y2) (glue X1 X2) := by
  obtain ⟨p1, π1, hp1, hok1, rfl⟩ := h1
  obtain ⟨p2, π2, hp2, hok2, rfl⟩ := h2
  refine ⟨p1.map (Fin.castAdd m) ++ p2.map (Fin.natAdd k), glueπ π1 π2, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · rw [reflPathOK_append, reflPathOK_glue_left, hok1, Bool.true_and]
    have : mutateSeq (p1.map (Fin.castAdd m)) (QuiverMutation.glue Y1 Y2) =
        QuiverMutation.glue (mutateSeq p1 Y1) Y2 := by
      have := mutateSeq_glue_maps Y1 Y2 p1 []
      simpa using this
    rw [this, reflPathOK_glue_right, hok2]
  · rw [mutateSeq_glue_maps, relabel_glue]

/-- One reflection at the source `0` of an upper labelled quiver. -/
lemma reflWithin_source {m : ℕ} {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    (τ : Equiv.Perm (Fin (m + 1))) : ReflWithin 1 B (relabel τ (mutate 0 B)) := by
  refine ⟨[0], τ, le_refl _, ?_, rfl⟩
  have hsrc : IsSinkOrSource B 0 := by
    left; intro j
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have := hskew 0 0; omega
    · exact hup 0 _ (Fin.succ_pos j')
  simp [reflPathOK, hsrc]

/-! ### Slope references in at most `m(m+1)` source steps -/

section Slope

variable {m : ℕ}

/-- Consecutive values of `r = y⁻/y⁺` at a sorted connected wild quiver differ by less than `ρ²`. -/
lemma ratY_gap {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B)
    (hsort : ∀ a b, a ≤ b → ratY sd a ≤ ratY sd b) (i : ℕ) (hi : i < m) :
    ratY sd ⟨i + 1, by omega⟩ < sd.ρ ^ 2 * ratY sd ⟨i, by omega⟩ := by
  by_contra hc
  push Not at hc
  obtain ⟨u, v, hu, hv, huv⟩ := exists_cross_edge hconn (fun a : Fin (m + 1) => (a : ℕ) ≤ i)
    (x := 0) (w := ⟨i + 1, by omega⟩) (by simp) (by simp)
  simp only [not_le] at hv
  have hru : ratY sd u ≤ ratY sd ⟨i, by omega⟩ := hsort _ _ (by rw [Fin.le_def]; exact hu)
  have hrv : ratY sd ⟨i + 1, by omega⟩ ≤ ratY sd v := hsort _ _ (by rw [Fin.le_def]; simp; omega)
  have hρ2 : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
  have hedge : ratY sd v < sd.ρ ^ 2 * ratY sd u := by
    rcases lt_or_gt_of_ne huv with h | h
    · have hvu : 0 < B v u := by have := hskew u v; omega
      have h1 : ratY sd v < ratY sd u := (arrow_ineq hskew hup hconn hwild sd hvu).1
      have hr := ratY_pos sd u
      have h2 : ratY sd u ≤ sd.ρ ^ 2 * ratY sd u :=
        le_mul_of_one_le_left hr.le (by nlinarith [sd.one_lt])
      linarith
    · exact (arrow_ineq hskew hup hconn hwild sd h).2
  have : sd.ρ ^ 2 * ratY sd u ≤ ratY sd v := by
    calc sd.ρ ^ 2 * ratY sd u ≤ sd.ρ ^ 2 * ratY sd ⟨i, by omega⟩ :=
          mul_le_mul_of_nonneg_left hru hρ2.le
      _ ≤ ratY sd ⟨i + 1, by omega⟩ := hc
      _ ≤ ratY sd v := hrv
  linarith

/-- **The slope potential is below `ρ^{2m(m+1)}`.** -/
lemma pot_lt {B : Mat (m + 1)} (hskew : IsSkew B) (hup : UpperLabelled B)
    (hconn : IsConnected B) (hwild : IsWild B) (sd : SpectralData B)
    (hsort : ∀ a b, a ≤ b → ratY sd a ≤ ratY sd b) :
    ∏ a, (ratY sd (Fin.last m) / ratY sd a) < (sd.ρ ^ 2) ^ (m * (m + 1)) := by
  have hρ2 : 1 < sd.ρ ^ 2 := by nlinarith [sd.one_lt]
  have hchain : ∀ i : ℕ, (hi : i ≤ m) →
      ratY sd ⟨i, by omega⟩ ≤ (sd.ρ ^ 2) ^ i * ratY sd 0 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have h1 := ratY_gap hskew hup hconn hwild sd hsort i (by omega)
      have h2 := ih (by omega)
      rw [pow_succ]
      nlinarith [ratY_pos sd ⟨i, by omega⟩]
  have hm : m ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := wild_deg3 hskew hup hwild
    have hzero : ∀ x : Fin (0 + 1), B z x = 0 := fun x => by
      rw [show x = z from Fin.ext (by omega)]; have := hskew z z; omega
    simp [hzero] at hz
  have hlast : ratY sd (Fin.last m) < (sd.ρ ^ 2) ^ m * ratY sd 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 := ratY_gap hskew hup hconn hwild sd hsort j (by omega)
    have h2 := hchain j (by omega)
    have e : (Fin.last (j + 1) : Fin (j + 1 + 1)) = ⟨j + 1, by omega⟩ := rfl
    rw [e, pow_succ]
    have hρ0 : 0 < sd.ρ ^ 2 := by linarith
    calc ratY sd ⟨j + 1, by omega⟩ < sd.ρ ^ 2 * ratY sd ⟨j, by omega⟩ := h1
      _ ≤ sd.ρ ^ 2 * ((sd.ρ ^ 2) ^ j * ratY sd 0) := mul_le_mul_of_nonneg_left h2 hρ0.le
      _ = _ := by ring
  have hfac : ∀ a, ratY sd (Fin.last m) / ratY sd a < (sd.ρ ^ 2) ^ m := by
    intro a
    rw [div_lt_iff₀ (ratY_pos sd a)]
    have h0 : ratY sd 0 ≤ ratY sd a := hsort _ _ (Fin.zero_le a)
    calc ratY sd (Fin.last m) < (sd.ρ ^ 2) ^ m * ratY sd 0 := hlast
      _ ≤ (sd.ρ ^ 2) ^ m * ratY sd a := mul_le_mul_of_nonneg_left h0 (by positivity)
  calc ∏ a, (ratY sd (Fin.last m) / ratY sd a) < ∏ _a : Fin (m + 1), (sd.ρ ^ 2) ^ m :=
        Finset.prod_lt_prod_of_nonempty (fun a _ => div_pos (ratY_pos sd _) (ratY_pos sd a))
          (fun a _ => hfac a) Finset.univ_nonempty
    _ = (sd.ρ ^ 2) ^ (m * (m + 1)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

/-- Iterating the source step, keeping track of the reflections. -/
theorem slopeRef_aux' (K : ℕ) : ∀ (B : Mat (m + 1)) (sd : SpectralData B), IsSkew B →
    UpperLabelled B → IsConnected B → IsWild B → (∀ a b, a ≤ b → ratY sd a ≤ ratY sd b) →
    ∏ a, (ratY sd (Fin.last m) / ratY sd a) < (sd.ρ ^ 2) ^ K →
    ∃ (B0 : Mat (m + 1)) (sd0 : SpectralData B0), IsSkew B0 ∧ UpperLabelled B0 ∧
      IsConnected B0 ∧ IsWild B0 ∧ (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) ∧
      ReflWithin K B B0 := by
  induction K with
  | zero =>
    intro B sd _ _ _ _ hsort hpot
    exfalso
    have h1 : (∏ _a : Fin (m + 1), (1 : ℝ)) ≤ ∏ a, (ratY sd (Fin.last m) / ratY sd a) :=
      Finset.prod_le_prod (fun _ _ => zero_le_one) fun a _ =>
        (one_le_div (ratY_pos sd a)).2 (hsort _ _ (Fin.le_last a))
    simp only [Finset.prod_const_one, pow_zero] at h1 hpot
    linarith
  | succ K ih =>
    intro B sd hskew hup hconn hwild hsort hpot
    by_cases hwin : ∀ a b, ratY sd b < sd.ρ ^ 2 * ratY sd a
    · exact ⟨B, sd, hskew, hup, hconn, hwild, hwin,
        (by simpa using ReflWithin.relabel_self B 1 : ReflWithin 0 B B).mono (Nat.zero_le _)⟩
    push Not at hwin
    obtain ⟨a, b, hab⟩ := hwin
    have hfail : sd.ρ ^ 2 * ratY sd 0 ≤ ratY sd (Fin.last m) := by
      have h1 := hsort 0 a (Fin.zero_le a)
      have h2 := hsort b (Fin.last m) (Fin.le_last b)
      have : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
      nlinarith
    obtain ⟨B2, sd2, hskew2, hup2, hconn2, hwild2, hρ2, -, hsort2, hpot2, τ, hB2⟩ :=
      source_step hskew hup hconn hwild sd hsort hfail
    have hρsq : 0 < sd.ρ ^ 2 := by have := sd.one_lt; positivity
    have hpot2' : ∏ a, (ratY sd2 (Fin.last m) / ratY sd2 a) < (sd2.ρ ^ 2) ^ K := by
      rw [hpot2, hρ2, div_lt_iff₀ hρsq, ← pow_succ]; exact hpot
    obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hwin0, hrefl0⟩ :=
      ih B2 sd2 hskew2 hup2 hconn2 hwild2 hsort2 hpot2'
    have h1 : ReflWithin 1 B B2 := by rw [hB2]; exact reflWithin_source hskew hup τ
    exact ⟨B0, sd0, h0s, h0u, h0c, h0w, hwin0, (h1.trans hrefl0).mono (by omega)⟩

end Slope

/-- **Slope references are reached in at most `n²` reflections.** -/
theorem slopeRef_within {Q0 : Mat n} (hskew : IsSkew Q0) (hup : UpperLabelled Q0)
    (hconn : IsConnected Q0) (hwild : IsWild Q0) (sdQ : SpectralData Q0) :
    ∃ (B0 : Mat n) (sd0 : SpectralData B0), IsSkew B0 ∧ UpperLabelled B0 ∧
      IsConnected B0 ∧ IsWild B0 ∧ (∀ a b, ratY sd0 b < sd0.ρ ^ 2 * ratY sd0 a) ∧
      ReflWithin (n * n) Q0 B0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := pos_of_spectralData sdQ; omega⟩
  set σ := Tuple.sort (ratY sdQ)
  have hσmono : Monotone (ratY sdQ ∘ σ) := Tuple.monotone_sort _
  set B := relabel σ Q0
  have hupB : UpperLabelled B := upper_of_sorted hskew hup hconn hwild sdQ hσmono
  have hskewB : IsSkew B := fun a b => hskew _ _
  have hconnB : IsConnected B := isConnected_relabel hconn σ
  have hgram := permMat_gram hskew hup σ hupB
  have hwildB : IsWild B :=
    isWild_of_coxPoly_eq (coxPoly_eq_of_gram hskew hup hskewB hupB hgram) hwild
  obtain ⟨sdB⟩ := spectralData_nonempty hskewB hupB hconnB hwildB
  obtain ⟨hρB, c, hc, hr⟩ := ratY_transport hskew hup hskewB hupB sdQ sdB hgram (fun _ => 0) σ
    (permMat_projClass hskew hup σ hupB)
  have hsortB : ∀ a b, a ≤ b → ratY sdB a ≤ ratY sdB b := fun a b hab => by
    rw [hr, hr]; simp only [mul_zero, zpow_zero, one_mul]
    exact mul_le_mul_of_nonneg_left (hσmono hab) hc.le
  obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hwin0, hrefl⟩ :=
    slopeRef_aux' (m * (m + 1)) B sdB hskewB hupB hconnB hwildB hsortB
      (pot_lt hskewB hupB hconnB hwildB sdB hsortB)
  refine ⟨B0, sd0, h0s, h0u, h0c, h0w, hwin0, ?_⟩
  have := (ReflWithin.relabel_self Q0 σ).trans hrefl
  exact this.mono (by nlinarith)

/-! ### Relative small data -/

/-- Small seed data for `M` relative to `Q`: as `SmallData`, with an acyclic quiver obtained from
`Q` by at most `L` reflections at sinks and sources. -/
def RelData (X L : ℕ) (Q M : Mat n) : Prop :=
  ∃ (B0 : Mat n) (ks : List (Fin n)) (π : Equiv.Perm (Fin n)), ReflWithin L Q B0 ∧
    IsSkew B0 ∧ UpperLabelled B0 ∧ (∀ i j, |B0 i j| ≤ X) ∧
      mutateSeq ks B0 = relabel π M ∧ ∀ i j, |(seedOf B0 ks).C i j| ≤ X

lemma relData_mono {X Y L L' : ℕ} {Q M : Mat n} (h : RelData X L Q M) (hXY : X ≤ Y)
    (hL : L ≤ L') : RelData Y L' Q M := by
  obtain ⟨B0, ks, π, h0, h1, h2, h3, h4, h5⟩ := h
  have hXY' : (X : ℤ) ≤ Y := by exact_mod_cast hXY
  exact ⟨B0, ks, π, h0.mono hL, h1, h2, fun i j => (h3 i j).trans hXY', h4,
    fun i j => (h5 i j).trans hXY'⟩

lemma relData_relabel {X L : ℕ} {Q M : Mat n} (σ : Equiv.Perm (Fin n)) (h : RelData X L Q M) :
    RelData X L Q (relabel σ M) := by
  obtain ⟨B0, ks, π, h0, h1, h2, h3, h4, h5⟩ := h
  refine ⟨B0, ks, π.trans σ.symm, h0, h1, h2, h3, ?_, h5⟩
  rw [h4, relabel_relabel, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl]

lemma relData_of_relabel_left {X L : ℕ} {Q M : Mat n} {τ : Equiv.Perm (Fin n)}
    (h : RelData X L (relabel τ Q) M) : RelData X L Q M := by
  obtain ⟨B0, ks, π, h0, h1, h2, h3, h4, h5⟩ := h
  exact ⟨B0, ks, π, h0.of_relabel_left, h1, h2, h3, h4, h5⟩

lemma relData_glue {k m X L1 L2 : ℕ} {Q1 M1 : Mat k} {Q2 M2 : Mat m} (h1 : RelData X L1 Q1 M1)
    (h2 : RelData X L2 Q2 M2) : RelData X (L1 + L2) (glue Q1 Q2) (glue M1 M2) := by
  obtain ⟨B01, ks1, π1, q1, s1, u1, b1, e1, c1⟩ := h1
  obtain ⟨B02, ks2, π2, q2, s2, u2, b2, e2, c2⟩ := h2
  have hX : (0 : ℤ) ≤ X := Nat.cast_nonneg _
  have hseed := seedOf_glue B01 B02 ks1 ks2
  refine ⟨glue B01 B02, ks1.map (Fin.castAdd m) ++ ks2.map (Fin.natAdd k), glueπ π1 π2,
    q1.glue q2, isSkew_glue s1 s2, upper_glue u1 u2, abs_glue_le hX b1 b2, ?_, ?_⟩
  · rw [← seedOf_B, hseed]
    show glue (seedOf B01 ks1).B (seedOf B02 ks2).B = _
    rw [seedOf_B, seedOf_B, e1, e2, ← relabel_glue]
  · intro i j; rw [hseed]; exact abs_glue_le hX c1 c2 i j

/-- **Relative small seeds.** Let `Q` be acyclic and `B` in its mutation class. Some `M` reachable
from `B` through quivers with entries `≤ max(β, 2)` has small seed data whose acyclic quiver is at
most `n²` reflections from `Q`: finite and affine components are mutated to `Q` itself (their
whole mutation class lies in the box), wild components keep `M = B` and use the slope reference of
`Q` (`slopeRef_within`, `wild_small_at`), and disconnected quivers are split. -/
theorem relSeed (n : ℕ) (Q : Mat n) (hQ : IsSkew Q) (hQa : IsAcyclic Q) (B : Mat n)
    (hB : IsSkew B) (h : MutEquiv Q B) (β : ℕ) (hβ : ∀ i j, |B i j| ≤ β) :
    ∃ M, BoxReach (max β 2) B M ∧ RelData (certBound' n β) (n * n) Q M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hbox : B ∈ matBox n (max β 2) :=
    mem_matBox.2 fun i j => (hβ i j).trans (by exact_mod_cast le_max_left β 2)
  have hG := certG'_le_certBound' n β
  unfold certG' at hG
  by_cases hc : IsConnected Q
  · obtain ⟨τ, hτ⟩ := hQa
    set Qu := relabel τ Q
    have hQuskew : IsSkew Qu := fun a b => hQ _ _
    have hQuconn : IsConnected Qu := isConnected_relabel hc τ
    have hRQ : ReflWithin 0 Q Qu := ReflWithin.relabel_self Q τ
    have hmutU : MutEquiv Qu B := hRQ.mutEquiv.symm.trans h
    by_cases hpsd : IsPSD (cartan Qu)
    · -- finite or affine type: the whole class lies in the box
      obtain ⟨ks, π, hks⟩ := hmutU
      obtain ⟨ks0, σ0, hmut⟩ := MutEquiv.symm (⟨ks, π, hks⟩ : MutEquiv Qu B)
      have hall : ∀ l : List (Fin n), mutateSeq l B ∈ matBox n (max β 2) := by
        intro l
        have hB' : B = relabel π.symm (mutateSeq ks Qu) := by rw [hks, relabel_symm]
        rw [hB', ← relabel_mutateSeq, ← mutateSeq_append]
        refine relabel_mem_matBox _ (mem_matBox.2 fun i j => ?_)
        exact (weights_le_two_of_psd hQuskew hτ hpsd _ i j).trans
          (by exact_mod_cast le_max_right β 2)
      refine ⟨mutateSeq ks0 B, BoxReach.of_all hall ks0, Qu, [], σ0.symm,
        hRQ.mono (Nat.zero_le _), hQuskew, hτ, fun i j => ?_, ?_, fun i j => ?_⟩
      · have := weights_le_two_of_psd hQuskew hτ hpsd [] i j
        exact this.trans (by exact_mod_cast (show 2 ≤ certBound' n β by omega))
      · rw [hmut, relabel_symm]; rfl
      · have h1 : |(1 : Mat n) i j| ≤ 1 := by rw [Matrix.one_apply]; split_ifs <;> simp
        exact h1.trans (by exact_mod_cast (show 1 ≤ certBound' n β by omega))
    · -- wild: the slope reference of `Q`
      have hw : IsWild Qu := isWild_of_not_psd Qu hQuskew hτ hQuconn hpsd
      obtain ⟨sdU⟩ := spectralData_nonempty hQuskew hτ hQuconn hw
      obtain ⟨B0, sd0, h0s, h0u, h0c, h0w, hwin, hrefl⟩ :=
        slopeRef_within hQuskew hτ hQuconn hw sdU
      have hmut0 : MutEquiv B0 B := hrefl.mutEquiv.symm.trans hmutU
      obtain ⟨c, hcv, hcB0, hB0b, hr⟩ := wild_small_at h0s h0u h0c h0w sd0 hwin hmut0 hB hβ
      obtain ⟨ks', π', hks', hC⟩ := hcv.exists_seed_C
      have hwR := wR_le n β
      refine ⟨B, .refl hbox, c.B0, ks', π', ?_, hcv.skew, hcv.upper, fun i j => ?_, hks',
        fun i j => ?_⟩
      · rw [hcB0]; exact (hRQ.trans hrefl).mono (by omega)
      · exact (hB0b i j).trans (by exact_mod_cast (show wT n β ≤ certBound' n β by omega))
      · obtain ⟨a, ha⟩ := hC i j
        rw [ha]
        have : (|c.r a i| : ℝ) ≤ certBound' n β :=
          (hr a i).trans (hwR.trans (by exact_mod_cast (show wRN n β ≤ certBound' n β by omega)))
        exact_mod_cast this
  · -- disconnected: split `Q` and the class of `B` along it
    obtain ⟨k, m, hkm, hk, hm, π, hsplit⟩ := disconnected_split hc
    subst hkm
    have hQ' : IsSkew (relabel π Q) := isSkew_relabel hQ π
    have hglue := eq_glue_of_split hQ' hsplit
    set Q1 : Mat k := fun a b => relabel π Q (Fin.castAdd m a) (Fin.castAdd m b)
    set Q2 : Mat m := fun a b => relabel π Q (Fin.natAdd k a) (Fin.natAdd k b)
    have hQ1 : IsSkew Q1 := fun a b => hQ' _ _
    have hQ2 : IsSkew Q2 := fun a b => hQ' _ _
    have hacyc : IsAcyclic (glue Q1 Q2) := by
      rw [← hglue]; exact (isAcyclic_relabel_iff π Q).2 hQa
    have hQ1a := isAcyclic_glue_left hQ1 hQ2 hacyc
    have hQ2a := isAcyclic_glue_right hQ1 hQ2 hacyc
    have hmutG : MutEquiv (glue Q1 Q2) B := by
      rw [← hglue]; exact (ReflWithin.relabel_self Q π).mutEquiv.symm.trans h
    obtain ⟨ks, ρ, hks⟩ := hmutG
    rw [mutateSeq_glue] at hks
    set B1 := mutateSeq (ks.filterMap projL) Q1
    set B2 := mutateSeq (ks.filterMap projR) Q2
    have hB1 : IsSkew B1 := mutateSeq_isSkew _ hQ1
    have hB2 : IsSkew B2 := mutateSeq_isSkew _ hQ2
    have hβ1 : ∀ a b, |B1 a b| ≤ β := fun a b => by
      have := congrFun (congrFun hks (Fin.castAdd m a)) (Fin.castAdd m b)
      simp only [glue_ll, relabel_apply] at this
      rw [this]; exact hβ _ _
    have hβ2 : ∀ a b, |B2 a b| ≤ β := fun a b => by
      have := congrFun (congrFun hks (Fin.natAdd k a)) (Fin.natAdd k b)
      simp only [glue_rr, relabel_apply] at this
      rw [this]; exact hβ _ _
    obtain ⟨M1, r1, d1⟩ := ih k (by omega) Q1 hQ1 hQ1a B1 hB1
      ⟨ks.filterMap projL, 1, by rw [relabel_one]⟩ hβ1
    obtain ⟨M2, r2, d2⟩ := ih m (by omega) Q2 hQ2 hQ2a B2 hB2
      ⟨ks.filterMap projR, 1, by rw [relabel_one]⟩ hβ2
    have r : BoxReach (max β 2) (relabel ρ B) (glue M1 M2) := by
      rw [← hks]; exact (r1.glue_left r2.start).trans (r2.glue_right r1.mem)
    refine ⟨relabel ρ.symm (glue M1 M2), ?_, ?_⟩
    · have := r.relabel_both ρ.symm
      rwa [relabel_symm] at this
    · apply relData_of_relabel_left (τ := π)
      rw [hglue]
      refine relData_relabel _ (relData_mono (relData_glue
        (relData_mono d1 (certBound'_mono (by omega) β) le_rfl)
        (relData_mono d2 (certBound'_mono (by omega) β) le_rfl)) le_rfl (by nlinarith))

/-! ### The decision procedure for mutation equivalence -/

/-- Search for a small certificate of `M` whose acyclic quiver is at most `L` reflections from
`Q`. -/
def relSearch (X L : ℕ) (Q M : Mat n) : Bool :=
  decide (∃ k : Fin (L + 1), ∃ f : Fin k.val → Fin n, ∃ π : Equiv.Perm (Fin n),
    reflPathOK Q (List.ofFn f) = true ∧ ∃ r ∈ matBox n X, ∃ σ : Equiv.Perm (Fin n),
      (Certificate.mk (relabel π (mutateSeq (List.ofFn f) Q)) r σ).check M = true)

theorem relSearch_of_relData {X L : ℕ} {Q M : Mat n} (h : RelData X L Q M) :
    relSearch X L Q M = true := by
  obtain ⟨B0, ks, π0, ⟨p, π, hp, hok, rfl⟩, hskew, hup, -, hks, hC⟩ := h
  set B0 := relabel π (mutateSeq p Q)
  set t := seedOf B0 ks
  obtain ⟨hroots, hob, τ, hpos, hcox⟩ :=
    (speyerThomas B0 hskew hup t.cvec).1 ⟨ks, 1, fun a => rfl⟩
  have hNZ := exchange_eq_cT_mul_mul_c B0 hskew hup ks
  have hc : Certificate.Valid ⟨B0, t.cvec ∘ τ, τ.trans π0⟩ M := by
    refine ⟨hskew, hup, fun a => hroots (τ a), ?_, hpos, hcox, ?_⟩
    · intro a b hab
      exact hob (τ a) (τ b) (τ.injective.ne hab)
    · intro a b
      have := congrFun (congrFun hNZ (τ a)) (τ b)
      rw [transpose_mul_mul_apply] at this
      change M (π0 (τ a)) (π0 (τ b)) = _
      rw [← relabel_apply π0 M, ← hks, ← seedOf_B]
      exact this
  simp only [relSearch, decide_eq_true_eq]
  refine ⟨⟨p.length, by omega⟩, fun i => p.get i, π, by rw [List.ofFn_get]; exact hok,
    t.cvec ∘ τ, mem_matBox.2 fun i j => hC j (τ i), τ.trans π0, ?_⟩
  rw [List.ofFn_get]
  exact Certificate.check_complete hc

theorem relSearch_sound {X L : ℕ} {Q M : Mat n} (h : relSearch X L Q M = true) :
    MutEquiv Q M := by
  simp only [relSearch, decide_eq_true_eq] at h
  obtain ⟨k, f, π, hok, r, -, σ, hc⟩ := h
  obtain ⟨ks, ρ, hks⟩ := (Certificate.check_sound hc).exists_seed
  have h1 : ReflWithin k.val Q (relabel π (mutateSeq (List.ofFn f) Q)) :=
    ⟨List.ofFn f, π, by simp, hok, rfl⟩
  exact h1.mutEquiv.trans ⟨ks, ρ, hks⟩

/-- **Decision procedure for mutation equivalence** (one quiver mutation-acyclic): a small
certificate for `B₁`, a quiver `M` reachable from `B₂` inside the box, and a small certificate for
`M` whose acyclic quiver is at most `n²` reflections from that of `B₁`. -/
def decideME (B1 B2 : Mat n) : Bool :=
  decide (∃ B01 ∈ matBox n (certBound n (maxAbs B1)), ∃ r1 ∈ matBox n (certBound n (maxAbs B1)),
    ∃ σ1 : Equiv.Perm (Fin n), (Certificate.mk B01 r1 σ1).check B1 = true ∧
    ∃ M ∈ reach (max (maxAbs B2) 2) B2,
      relSearch (certBound' n (maxAbs B2)) (n * n) B01 M = true)

/-- **Theorem D, equivalence**, without Caldero–Keller. If `B₁` is mutation-acyclic,
`decideME B₁ B₂ = true` iff `B₁` and `B₂` are mutation equivalent. -/
theorem decideME_iff {B1 B2 : Mat n} (hB1 : IsSkew B1) (hB2 : IsSkew B2)
    (hMA : MutationAcyclic B1) : decideME B1 B2 = true ↔ MutEquiv B1 B2 := by
  constructor
  · intro h
    simp only [decideME, decide_eq_true_eq] at h
    obtain ⟨B01, -, r1, -, σ1, hc1, M, hM, hrel⟩ := h
    obtain ⟨ks1, π1, h1⟩ := (Certificate.check_sound hc1).exists_seed
    obtain ⟨l, hl⟩ := exists_seq_of_mem_reach hM
    have e2 : MutEquiv B2 M := ⟨l, 1, by rw [hl, relabel_one]⟩
    exact ((MutEquiv.symm (⟨ks1, π1, h1⟩ : MutEquiv B01 B1)).trans
      (relSearch_sound hrel)).trans e2.symm
  · intro h
    obtain ⟨c1, hv1, hb1, hr1⟩ := exists_small_certificate hB1 hMA
    obtain ⟨l1, ρ1, hl1⟩ := hv1.exists_seed
    have hQ : MutEquiv c1.B0 B2 := MutEquiv.trans (⟨l1, ρ1, hl1⟩ : MutEquiv c1.B0 B1) h
    obtain ⟨M, hreach, hdata⟩ := relSeed n c1.B0 hv1.skew hv1.upper.isAcyclic B2 hB2 hQ
      (maxAbs B2) (abs_le_maxAbs B2)
    simp only [decideME, decide_eq_true_eq]
    exact ⟨c1.B0, hb1, c1.r, hr1, c1.σ, Certificate.check_complete hv1, M, mem_reach hreach,
      relSearch_of_relData hdata⟩

end QuiverMutation
