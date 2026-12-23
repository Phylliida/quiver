import QuiverMutation.SimpleDesc.EvictSeg
import QuiverMutation.SimpleDesc.PhaseLinGroups

/-!
# LEVICT: groups by reference time (copy of `PhaseLinGroups.lean` for the events), the dyadic count and the overlap of groups (`LPB-PROOF.md` §5, Lemma 7.1)

Witness data `d` (a witness `(K, v)` and a charge label `j` per reset, `EWOK`). For a reset `R` on slot `ℓ`:
`eref R` is the last listed call time `t` on `ℓ` (a call on `ℓ` with a reset) up to which the witness survives;
the group of `t` is `{R : eref R = t}`.

* `dyadic_le`: in a group, at most `18480` resets have a given label and amount in `[2^k, 2^(k+1))` (Lemma 7.1);
* `eoverlap_le`: for a slot `ℓ` and a time `τ`, at most `n − 1` groups on `ℓ` have `s_t ≤ τ < t` (Lemma 5.4).
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase UGCharge

variable {n : ℕ}

section Groups

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : EvFuel} {s : OSt n} {B : ℕ} {d : WData n}

/-- The target slot of reset `R`. -/
def elslot (F : EvFuel) (s : OSt n) (R : ℕ × ℕ) : Fin n := (ectxAt F s R.1).y

/-- Admissible witness data: event witnesses on the eviction sets, the label is an old member maximizing the
residence total, `K` is connected. -/
structure EWOK (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) : Prop where
  rw : ∀ R ∈ ERs F s B, EventW F s R.1 (R.2 / n) (d.K R) (d.v R)
  Keq : ∀ R ∈ ERs F s B, d.K R = eK F s R
  mem : ∀ R ∈ ERs F s B, d.j R ∈ d.K R
  old : ∀ R ∈ ERs F s B, d.j R ≠ ex F s R
  max : ∀ R ∈ ERs F s B, ∀ a ∈ d.K R, eTot F s R a ≤ eTot F s R (d.j R)
  conn : ∀ R ∈ ERs F s B, ∀ X ⊆ d.K R, X.Nonempty →
    (∀ a ∈ X, ∀ b ∈ d.K R, (ectxAt F s R.1).G a b ≠ 0 → b ∈ X) → X = d.K R

/-- Survival of the witness of `R` up to `τ`. -/
def ESurvR (F : EvFuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) (τ : ℕ) : Prop :=
  ESurv F s (elslot F s R) (d.K R) R.1 τ

open Classical in
/-- Listed call times on `ℓ`: calls on `ℓ` with at least one reset. -/
noncomputable def ELst (F : EvFuel) (s : OSt n) (B : ℕ) (ℓ : Fin n) : Finset ℕ :=
  ((ERs F s B).filter (fun R => elslot F s R = ℓ)).image Prod.fst

open Classical in
/-- **Reference time** of `R`: the last listed call time on its slot up to which its witness survives. -/
noncomputable def eref (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (R : ℕ × ℕ) : ℕ :=
  ((ELst F s B (elslot F s R)).filter (fun t => R.1 ≤ t ∧ ESurvR F s d R t)).sup id

open Classical in
/-- The group of the listed time `t`. -/
noncomputable def EGrp (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : Finset (ℕ × ℕ) :=
  (ERs F s B).filter (fun R => eref F s B d R = t)

/-- The amount `u_R`. -/
def eamtR (F : EvFuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) : ℤ := eamt F s R (d.j R)

/-- Lexicographic ekey. -/
def ekey (n : ℕ) (F : EvFuel) (R : ℕ × ℕ) : ℕ := R.1 * ((F.adm * n) + 1) + R.2

lemma ekey_lt {R R' : ℕ × ℕ} (hR' : R'.2 < (F.adm * n)) (h : ekey n F R < ekey n F R') :
    R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 < R'.2) := by
  unfold ekey at h
  rcases lt_trichotomy R.1 R'.1 with h1 | h1 | h1
  · exact Or.inl h1
  · rw [h1] at h; exact Or.inr ⟨h1, by omega⟩
  · exfalso
    have : (R'.1 + 1) * ((F.adm * n) + 1) ≤ R.1 * ((F.adm * n) + 1) := Nat.mul_le_mul_right _ h1
    nlinarith

lemma ekey_inj {R R' : ℕ × ℕ} (hR : R.2 < (F.adm * n)) (hR' : R'.2 < (F.adm * n)) (h : ekey n F R = ekey n F R') :
    R = R' := by
  rcases lt_trichotomy R.1 R'.1 with h1 | h1 | h1
  · exfalso; unfold ekey at h
    have : (R.1 + 1) * ((F.adm * n) + 1) ≤ R'.1 * ((F.adm * n) + 1) := Nat.mul_le_mul_right _ h1
    nlinarith
  · unfold ekey at h; rw [h1] at h; exact Prod.ext h1 (by omega)
  · exfalso; unfold ekey at h
    have : (R'.1 + 1) * ((F.adm * n) + 1) ≤ R.1 * ((F.adm * n) + 1) := Nat.mul_le_mul_right _ h1
    nlinarith

lemma elst_spec {ℓ : Fin n} {t : ℕ} (ht : t ∈ ELst F s B ℓ) :
    (ectxAt F s t).y = ℓ ∧ ECallAt F s t ∧ t < B := by
  classical
  simp only [ELst, mem_image, mem_filter] at ht
  obtain ⟨R, ⟨hR, hl⟩, rfl⟩ := ht
  obtain ⟨⟨h1, -⟩, hC, -⟩ := mem_ERs.1 hR
  exact ⟨hl, hC, h1⟩

lemma eref_spec {R : ℕ × ℕ} (hR : R ∈ ERs F s B) :
    eref F s B d R ∈ ELst F s B (elslot F s R) ∧ R.1 ≤ eref F s B d R ∧ ESurvR F s d R (eref F s B d R) := by
  classical
  have hmem : R.1 ∈ (ELst F s B (elslot F s R)).filter (fun t => R.1 ≤ t ∧ ESurvR F s d R t) := by
    simp only [mem_filter, ELst, mem_image]
    exact ⟨⟨R, ⟨hR, rfl⟩, rfl⟩, le_rfl, fun σ h1 h2 => absurd h2 (by omega)⟩
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup _ ⟨_, hmem⟩ id
  unfold eref; rw [he]
  simp only [mem_filter] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2⟩

lemma le_eref {R : ℕ × ℕ} {t : ℕ} (ht : t ∈ ELst F s B (elslot F s R)) (h1 : R.1 ≤ t) (h2 : ESurvR F s d R t) :
    t ≤ eref F s B d R := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨ht, h1, h2⟩)

lemma egrp_spec {R : ℕ × ℕ} {t : ℕ} (hR : R ∈ EGrp F s B d t) :
    R ∈ ERs F s B ∧ t ∈ ELst F s B (elslot F s R) ∧ R.1 ≤ t ∧ ESurvR F s d R t ∧ elslot F s R = (ectxAt F s t).y := by
  classical
  simp only [EGrp, mem_filter] at hR
  obtain ⟨hR, rfl⟩ := hR
  obtain ⟨h1, h2, h3⟩ := eref_spec (d := d) hR
  exact ⟨hR, h1, h2, h3, (elst_spec h1).1.symm⟩

variable (hr : ERunOK U h₀ P F s)
include hr

/-- **Lemma 7.1 (dyadic count)**: in a group, at most `18480` resets have label `j` and amount in
`[2^k, 2^(k+1))`. -/
theorem edyadic_le (hd : EWOK F s B d) (t : ℕ) (j : Fin n) (k : ℕ) :
    ((EGrp F s B d t).filter (fun R => d.j R = j ∧ 2 ^ k ≤ eamtR F s d R ∧ eamtR F s d R < 2 ^ (k + 1))).card ≤
      18480 := by
  classical
  set X := (EGrp F s B d t).filter (fun R => d.j R = j ∧ 2 ^ k ≤ eamtR F s d R ∧ eamtR F s d R < 2 ^ (k + 1))
  rcases X.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨R₁, hR₁, hmin⟩ := X.exists_min_image (ekey n F) hne
  have hX : ∀ R ∈ X, R ∈ EGrp F s B d t ∧ d.j R = j ∧ 2 ^ k ≤ eamtR F s d R ∧ eamtR F s d R < 2 ^ (k + 1) :=
    fun R hR => by simpa [X] using hR
  obtain ⟨hG₁, hj₁, -, hu₁⟩ := hX R₁ hR₁
  obtain ⟨hRs₁, -, -, hsv₁, hsl₁⟩ := egrp_spec hG₁
  have hjold : ∀ R ∈ ERs F s B, d.j R ∈ (eK F s R).erase (ex F s R) := fun R hR => by
    rw [← hd.Keq R hR]; exact mem_erase.2 ⟨hd.old R hR, hd.mem R hR⟩
  have hW₁ : Witness (SG (ectxAt F s R₁.1)) (eK F s R₁) (d.v R₁) 231 := by
    rw [← hd.Keq R₁ hRs₁]; exact (hd.rw R₁ hRs₁).wit
  have hmax₁ : ∀ a ∈ eK F s R₁, eTot F s R₁ a ≤ eTot F s R₁ (d.j R₁) := by
    rw [← hd.Keq R₁ hRs₁]; exact hd.max R₁ hRs₁
  have hpay := event_payment hr hRs₁ hW₁ (hjold R₁ hRs₁) hmax₁ (X.erase R₁) (fun R hR => by
      obtain ⟨hne', hRX⟩ := mem_erase.1 hR
      obtain ⟨hG, hjR, -, -⟩ := hX R hRX
      obtain ⟨hRs, -, hle, -, hsl⟩ := egrp_spec hG
      obtain ⟨⟨-, hφ⟩, -, -⟩ := mem_ERs.1 hRs
      obtain ⟨⟨-, hφ₁⟩, -, -⟩ := mem_ERs.1 hRs₁
      have hkey : ekey n F R₁ < ekey n F R := lt_of_le_of_ne (hmin R hRX)
        (fun e => hne' (ekey_inj hφ hφ₁ e.symm))
      refine ⟨hRs, by rw [hj₁, ← hjR]; exact hjold R hRs, ?_, ?_, ?_⟩
      · unfold elslot at hsl hsl₁; rw [hsl, hsl₁]
      · rcases ekey_lt hφ hkey with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩
      · have := hsv₁.mono hle; unfold ESurvR at this; rw [hd.Keq R₁ hRs₁] at this; exact this)
  have hlow : ∀ R ∈ X.erase R₁, (2 : ℤ) ^ k ≤ eamt F s R (d.j R₁) := fun R hR => by
    obtain ⟨-, hjR, hk, -⟩ := hX R (mem_of_mem_erase hR)
    rw [hj₁, ← hjR]; exact hk
  have hsum := sum_le_sum hlow
  rw [sum_const, card_erase_of_mem hR₁, nsmul_eq_mul] at hsum
  have hk0 : (0 : ℤ) < 2 ^ k := by positivity
  have hu : eamt F s R₁ (d.j R₁) < 2 * 2 ^ k := by
    have := hu₁; unfold eamtR at this; rw [pow_succ] at this; linarith
  have hc : ((X.card - 1 : ℕ) : ℤ) * 2 ^ k < 18480 * 2 ^ k := by linarith
  have hc' : ((X.card - 1 : ℕ) : ℤ) < 18480 := lt_of_mul_lt_mul_right hc hk0.le
  omega

/-! ### Failures and anchors -/

/-- Write `σ` fails member `a` of a witness on slot `ℓ`. -/
def EFailA (F : EvFuel) (s : OSt n) (ℓ a : Fin n) (σ : ℕ) : Prop :=
  ¬ (col (etraj F s (σ + 1)).Mt a = col (etraj F s σ).Mt a ∧ 2 * (etraj F s (σ + 1)).h a ≤ (etraj F s (σ + 1)).h ℓ)

omit hr in
lemma esurvR_iff {R : ℕ × ℕ} {τ : ℕ} :
    ESurvR F s d R τ ↔ ∀ σ, R.1 ≤ σ → σ < τ → ∀ a ∈ d.K R, ¬ EFailA F s (elslot F s R) a σ := by
  unfold ESurvR ESurv EFailA; simp only [not_not]

open Classical in
/-- The **eanchor** of `R`: a failing member at the efirst failure, if any. -/
noncomputable def eanchor (F : EvFuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) : Fin n :=
  if h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ d.K R, EFailA F s (elslot F s R) a σ then Classical.choose (Nat.find_spec h).2
  else d.j R

omit hr in
lemma eanchor_mem {R : ℕ × ℕ} (hj : d.j R ∈ d.K R) : eanchor F s d R ∈ d.K R := by
  classical
  unfold eanchor
  split_ifs with h
  · exact (Classical.choose_spec (Nat.find_spec h).2).1
  · exact hj

omit hr in
/-- If the witness of `R` fails before `τ` (and survives up to `t ≥ R.1`), its eanchor fails at a time in `[t, τ)`. -/
lemma eanchor_fail {R : ℕ × ℕ} {t τ : ℕ} (ht : R.1 ≤ t) (hs : ESurvR F s d R t) (hns : ¬ ESurvR F s d R τ) :
    ∃ σ, t ≤ σ ∧ σ < τ ∧ EFailA F s (elslot F s R) (eanchor F s d R) σ := by
  classical
  rw [esurvR_iff] at hns hs
  push Not at hns
  obtain ⟨σ₀, h1, h2, a, ha, hf⟩ := hns
  have h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ d.K R, EFailA F s (elslot F s R) a σ := ⟨σ₀, h1, a, ha, hf⟩
  have hspec := Nat.find_spec h
  have hle : Nat.find h ≤ σ₀ := Nat.find_min' h ⟨h1, a, ha, hf⟩
  refine ⟨Nat.find h, ?_, by omega, ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨b, hb, hfb⟩ := hspec.2
    exact hs _ hspec.1 hlt b hb hfb
  · unfold eanchor; rw [dif_pos h]
    exact (Classical.choose_spec hspec.2).2

open Classical in
/-- The efirst reset of the group of `t` (least ekey). -/
noncomputable def efirst (F : EvFuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℕ × ℕ :=
  if h : (EGrp F s B d t).Nonempty then Classical.choose ((EGrp F s B d t).exists_min_image (ekey n F) h) else (0, 0)

omit hr in
lemma efirst_spec {t : ℕ} (h : (EGrp F s B d t).Nonempty) :
    efirst F s B d t ∈ EGrp F s B d t ∧ ∀ R ∈ EGrp F s B d t, (efirst F s B d t).1 ≤ R.1 := by
  classical
  have hs := Classical.choose_spec ((EGrp F s B d t).exists_min_image (ekey n F) h)
  unfold efirst; rw [dif_pos h]
  refine ⟨hs.1, fun R hR => ?_⟩
  have hk := hs.2 R hR
  set R₀ := Classical.choose ((EGrp F s B d t).exists_min_image (ekey n F) h)
  obtain ⟨⟨-, h0⟩, -⟩ := mem_ERs.1 (egrp_spec hR).1
  by_contra hlt; push Not at hlt
  unfold ekey at hk
  have h1 : (R.1 + 1) * ((F.adm * n) + 1) ≤ R₀.1 * ((F.adm * n) + 1) := Nat.mul_le_mul_right _ hlt
  have e : (R.1 + 1) * ((F.adm * n) + 1) = R.1 * ((F.adm * n) + 1) + ((F.adm * n) + 1) := by ring
  omega

/-- **Lemma 5.4 (overlap)**: at most `n − 1` groups on `ℓ` have `s_t ≤ τ < t` (distinct anchors of their efirst
resets, all different from `ℓ`). -/
theorem eoverlap_le (hd : EWOK F s B d) (ℓ : Fin n) (τ : ℕ) :
    ((ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty ∧ (efirst F s B d t).1 ≤ τ ∧ τ < t)).card ≤
      n - 1 := by
  classical
  set T := (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty ∧ (efirst F s B d t).1 ≤ τ ∧ τ < t)
  have hfacts : ∀ t ∈ T, efirst F s B d t ∈ EGrp F s B d t ∧ (efirst F s B d t).1 ≤ τ ∧ τ < t ∧
      elslot F s (efirst F s B d t) = ℓ := fun t ht => by
    simp only [T, mem_filter] at ht
    obtain ⟨hL, hne, h1, h2⟩ := ht
    have hf := (efirst_spec hne).1
    exact ⟨hf, h1, h2, by rw [(egrp_spec hf).2.2.2.2]; exact (elst_spec hL).1⟩
  have hmaps : ∀ t ∈ T, eanchor F s d (efirst F s B d t) ∈ (univ.erase ℓ : Finset (Fin n)) := by
    intro t ht
    obtain ⟨hf, -, -, hsl⟩ := hfacts t ht
    have hRs := (egrp_spec hf).1
    have ha := eanchor_mem (F := F) (s := s) (hd.mem _ hRs)
    have hin := (hd.rw _ hRs).inS _ ha
    have hpos := (hr.finv (efirst F s B d t).1).pos (eanchor F s d (efirst F s B d t))
    refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
    unfold Ctx.inS Ctx.H at hin
    unfold elslot at hsl
    rw [e, ← hsl] at hin
    simp only [ectxAt] at hin hpos
    rw [e, ← hsl] at hpos
    simp only [ectxAt] at hpos
    omega
  have hord : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ < t₂ →
      eanchor F s d (efirst F s B d t₁) ≠ eanchor F s d (efirst F s B d t₂) := by
    intro t₁ h₁ t₂ h₂ hlt he
    obtain ⟨hf₁, hτ₁, hτt₁, hsl₁⟩ := hfacts t₁ h₁
    obtain ⟨hf₂, hτ₂, hτt₂, hsl₂⟩ := hfacts t₂ h₂
    set R₁ := efirst F s B d t₁
    set R₂ := efirst F s B d t₂
    obtain ⟨hRs₁, -, hle₁, hsv₁, -⟩ := egrp_spec hf₁
    obtain ⟨hRs₂, -, -, hsv₂, -⟩ := egrp_spec hf₂
    have hL₂ : t₂ ∈ ELst F s B (elslot F s R₁) := by
      rw [hsl₁]; simp only [T, mem_filter] at h₂; exact h₂.1
    have href₁ : eref F s B d R₁ = t₁ := by simp only [EGrp, mem_filter] at hf₁; exact hf₁.2
    have hns : ¬ ESurvR F s d R₁ t₂ := fun h => by
      have := le_eref hL₂ (by omega) h; omega
    obtain ⟨σ, hσ1, hσ2, hfail⟩ := eanchor_fail hle₁ hsv₁ hns
    rw [esurvR_iff] at hsv₂
    refine hsv₂ σ (by omega) hσ2 _ (eanchor_mem (F := F) (s := s) (hd.mem _ hRs₂)) ?_
    rw [← he, hsl₂, ← hsl₁]; exact hfail
  have hinj : Set.InjOn (fun t => eanchor F s d (efirst F s B d t)) (T : Set ℕ) := by
    intro t₁ h₁ t₂ h₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hord t₁ h₁ t₂ h₂ h he
    · exact hord t₂ h₂ t₁ h₁ h he.symm
  calc T.card ≤ (univ.erase ℓ : Finset (Fin n)).card := card_le_card_of_injOn _ hmaps hinj
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Sums over overlapping group windows**: `Σ_t Σ_{τ ∈ [s_t, t)} f τ ≤ (n − 1) Σ_{τ < B} f τ`. -/
theorem eoverlap_sum (hd : EWOK F s B d) (ℓ : Fin n) (f : ℕ → ℝ) (hf : ∀ τ, 0 ≤ f τ) :
    ∑ t ∈ (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty), ∑ τ ∈ Ico (efirst F s B d t).1 t, f τ ≤
      ((n - 1 : ℕ) : ℝ) * ∑ τ ∈ range B, f τ := by
  classical
  set T := (ELst F s B ℓ).filter (fun t => (EGrp F s B d t).Nonempty)
  have h1 : ∀ t ∈ T, ∑ τ ∈ Ico (efirst F s B d t).1 t, f τ =
      ∑ τ ∈ range B, if (efirst F s B d t).1 ≤ τ ∧ τ < t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    have htB : t < B := (elst_spec (mem_filter.1 ht).1).2.2
    congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf τ)
  have := eoverlap_le hr hd ℓ τ
  rw [filter_filter] at *
  exact_mod_cast this

end Groups

end QuiverMutation.SimpleDesc.Evict
