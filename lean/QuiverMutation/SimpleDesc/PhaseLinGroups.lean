import QuiverMutation.SimpleDesc.PhaseLinSeg

/-!
# LPB: groups by reference time, the dyadic count and the overlap of groups (`LPB-PROOF.md` §5, Lemma 7.1)

Witness data `d` (a witness `(K, v)` and a charge label `j` per reset, `WOK`). For a reset `R` on slot `ℓ`:
`ref R` is the last listed call time `t` on `ℓ` (a call on `ℓ` with a reset) up to which the witness survives;
the group of `t` is `{R : ref R = t}`.

* `dyadic_le`: in a group, at most `18480` resets have a given label and amount in `[2^k, 2^(k+1))` (Lemma 7.1);
* `overlap_le`: for a slot `ℓ` and a time `τ`, at most `n − 1` groups on `ℓ` have `s_t ≤ τ < t` (Lemma 5.4).
-/

namespace QuiverMutation.SimpleDesc.Phase

open Matrix Finset UGCharge

variable {n : ℕ}

/-- Witness data of the resets: witness set, weights, charge label. -/
structure WData (n : ℕ) where
  K : ℕ × ℕ → Finset (Fin n)
  v : ℕ × ℕ → Vec n
  j : ℕ × ℕ → Fin n

section Groups

variable [NeZero n] {U : Mat n} {h₀ : Vec n} {P : Mat n} {F : Fuel} {s : OSt n} {B : ℕ} {d : WData n}

/-- The phase total of reset `R` at label `a`. -/
def Tot (F : Fuel) (s : OSt n) (R : ℕ × ℕ) (a : Fin n) : ℤ :=
  (ctxAt F s R.1).wsq F (R.2 + 1) a - (ctxAt F s R.1).wsq F R.2 a

/-- The target slot of reset `R`. -/
def lslot (F : Fuel) (s : OSt n) (R : ℕ × ℕ) : Fin n := (ctxAt F s R.1).y

/-- Admissible witness data: reset witnesses, the label maximizes the phase total on `K`, `K` is connected. -/
structure WOK (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) : Prop where
  rw : ∀ R ∈ Rs F s B, ResetW F s R.1 R.2 (d.K R) (d.v R)
  mem : ∀ R ∈ Rs F s B, d.j R ∈ d.K R
  max : ∀ R ∈ Rs F s B, ∀ a ∈ d.K R, Tot F s R a ≤ Tot F s R (d.j R)
  conn : ∀ R ∈ Rs F s B, ∀ X ⊆ d.K R, X.Nonempty →
    (∀ a ∈ X, ∀ b ∈ d.K R, (ctxAt F s R.1).G a b ≠ 0 → b ∈ X) → X = d.K R

/-- Survival of the witness of `R` up to `τ`. -/
def SurvR (F : Fuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) (τ : ℕ) : Prop :=
  Surv F s (lslot F s R) (d.K R) R.1 τ

open Classical in
/-- Listed call times on `ℓ`: calls on `ℓ` with at least one reset. -/
noncomputable def Lst (F : Fuel) (s : OSt n) (B : ℕ) (ℓ : Fin n) : Finset ℕ :=
  ((Rs F s B).filter (fun R => lslot F s R = ℓ)).image Prod.fst

open Classical in
/-- **Reference time** of `R`: the last listed call time on its slot up to which its witness survives. -/
noncomputable def ref (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (R : ℕ × ℕ) : ℕ :=
  ((Lst F s B (lslot F s R)).filter (fun t => R.1 ≤ t ∧ SurvR F s d R t)).sup id

open Classical in
/-- The group of the listed time `t`. -/
noncomputable def Grp (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : Finset (ℕ × ℕ) :=
  (Rs F s B).filter (fun R => ref F s B d R = t)

/-- The amount `u_R`. -/
def amtR (F : Fuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) : ℤ := amt F s R.1 R.2 (d.j R)

/-- Lexicographic key. -/
def key (F : Fuel) (R : ℕ × ℕ) : ℕ := R.1 * (F.phases + 1) + R.2

lemma mem_Rs {R : ℕ × ℕ} : R ∈ Rs F s B ↔
    (R.1 < B ∧ R.2 < F.phases) ∧ CallAt F s R.1 ∧ R.2 < (ctxAt F s R.1).nres F := by
  classical
  simp [Rs, mem_filter, mem_product]

lemma key_lt {R R' : ℕ × ℕ} (hR' : R'.2 < F.phases) (h : key F R < key F R') :
    R.1 < R'.1 ∨ (R.1 = R'.1 ∧ R.2 < R'.2) := by
  unfold key at h
  rcases lt_trichotomy R.1 R'.1 with h1 | h1 | h1
  · exact Or.inl h1
  · rw [h1] at h; exact Or.inr ⟨h1, by omega⟩
  · exfalso
    have : (R'.1 + 1) * (F.phases + 1) ≤ R.1 * (F.phases + 1) := Nat.mul_le_mul_right _ h1
    nlinarith

lemma key_inj {R R' : ℕ × ℕ} (hR : R.2 < F.phases) (hR' : R'.2 < F.phases) (h : key F R = key F R') :
    R = R' := by
  rcases lt_trichotomy R.1 R'.1 with h1 | h1 | h1
  · exfalso; unfold key at h
    have : (R.1 + 1) * (F.phases + 1) ≤ R'.1 * (F.phases + 1) := Nat.mul_le_mul_right _ h1
    nlinarith
  · unfold key at h; rw [h1] at h; exact Prod.ext h1 (by omega)
  · exfalso; unfold key at h
    have : (R'.1 + 1) * (F.phases + 1) ≤ R.1 * (F.phases + 1) := Nat.mul_le_mul_right _ h1
    nlinarith

lemma lst_spec {ℓ : Fin n} {t : ℕ} (ht : t ∈ Lst F s B ℓ) :
    (ctxAt F s t).y = ℓ ∧ CallAt F s t ∧ t < B := by
  classical
  simp only [Lst, mem_image, mem_filter] at ht
  obtain ⟨R, ⟨hR, hl⟩, rfl⟩ := ht
  obtain ⟨⟨h1, -⟩, hC, -⟩ := mem_Rs.1 hR
  exact ⟨hl, hC, h1⟩

lemma ref_spec {R : ℕ × ℕ} (hR : R ∈ Rs F s B) :
    ref F s B d R ∈ Lst F s B (lslot F s R) ∧ R.1 ≤ ref F s B d R ∧ SurvR F s d R (ref F s B d R) := by
  classical
  have hmem : R.1 ∈ (Lst F s B (lslot F s R)).filter (fun t => R.1 ≤ t ∧ SurvR F s d R t) := by
    simp only [mem_filter, Lst, mem_image]
    exact ⟨⟨R, ⟨hR, rfl⟩, rfl⟩, le_rfl, fun σ h1 h2 => absurd h2 (by omega)⟩
  obtain ⟨t, ht, he⟩ := exists_mem_eq_sup _ ⟨_, hmem⟩ id
  unfold ref; rw [he]
  simp only [mem_filter] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2⟩

lemma le_ref {R : ℕ × ℕ} {t : ℕ} (ht : t ∈ Lst F s B (lslot F s R)) (h1 : R.1 ≤ t) (h2 : SurvR F s d R t) :
    t ≤ ref F s B d R := by
  classical
  exact le_sup (f := id) (mem_filter.2 ⟨ht, h1, h2⟩)

lemma grp_spec {R : ℕ × ℕ} {t : ℕ} (hR : R ∈ Grp F s B d t) :
    R ∈ Rs F s B ∧ t ∈ Lst F s B (lslot F s R) ∧ R.1 ≤ t ∧ SurvR F s d R t ∧ lslot F s R = (ctxAt F s t).y := by
  classical
  simp only [Grp, mem_filter] at hR
  obtain ⟨hR, rfl⟩ := hR
  obtain ⟨h1, h2, h3⟩ := ref_spec (d := d) hR
  exact ⟨hR, h1, h2, h3, (lst_spec h1).1.symm⟩

variable (hr : RunOK U h₀ P F s)
include hr

/-- **Lemma 7.1 (dyadic count)**: in a group, at most `18480` resets have label `j` and amount in
`[2^k, 2^(k+1))`. -/
theorem dyadic_le (hd : WOK F s B d) (t : ℕ) (j : Fin n) (k : ℕ) :
    ((Grp F s B d t).filter (fun R => d.j R = j ∧ 2 ^ k ≤ amtR F s d R ∧ amtR F s d R < 2 ^ (k + 1))).card ≤
      18480 := by
  classical
  set X := (Grp F s B d t).filter (fun R => d.j R = j ∧ 2 ^ k ≤ amtR F s d R ∧ amtR F s d R < 2 ^ (k + 1))
  rcases X.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  obtain ⟨R₁, hR₁, hmin⟩ := X.exists_min_image (key F) hne
  have hX : ∀ R ∈ X, R ∈ Grp F s B d t ∧ d.j R = j ∧ 2 ^ k ≤ amtR F s d R ∧ amtR F s d R < 2 ^ (k + 1) :=
    fun R hR => by simpa [X] using hR
  obtain ⟨hG₁, hj₁, -, hu₁⟩ := hX R₁ hR₁
  obtain ⟨hRs₁, -, -, hsv₁, hsl₁⟩ := grp_spec hG₁
  have hpay := (hd.rw R₁ hRs₁).payment_label hr (hd.mem R₁ hRs₁) (hd.max R₁ hRs₁) (X.erase R₁)
    (fun R hR => by
      obtain ⟨hne', hRX⟩ := mem_erase.1 hR
      obtain ⟨hG, -, -, -⟩ := hX R hRX
      obtain ⟨hRs, -, hle, -, hsl⟩ := grp_spec hG
      obtain ⟨⟨-, hφ⟩, hC, hlt⟩ := mem_Rs.1 hRs
      obtain ⟨⟨-, hφ₁⟩, -, -⟩ := mem_Rs.1 hRs₁
      have hkey : key F R₁ < key F R := lt_of_le_of_ne (hmin R hRX)
        (fun e => hne' (key_inj hφ hφ₁ e.symm))
      refine ⟨hC, hlt, ?_, ?_, hsv₁.mono hle⟩
      · unfold lslot at hsl hsl₁; rw [hsl, hsl₁]
      · rcases key_lt hφ hkey with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h2⟩)
  have hlow : ∀ R ∈ X.erase R₁, (2 : ℤ) ^ k ≤ amt F s R.1 R.2 (d.j R₁) := fun R hR => by
    obtain ⟨-, hjR, hk, -⟩ := hX R (mem_of_mem_erase hR)
    rw [hj₁, ← hjR]; exact hk
  have hsum := sum_le_sum hlow
  rw [sum_const, card_erase_of_mem hR₁, nsmul_eq_mul] at hsum
  have hk0 : (0 : ℤ) < 2 ^ k := by positivity
  have hu : amt F s R₁.1 R₁.2 (d.j R₁) < 2 * 2 ^ k := by
    have := hu₁; unfold amtR at this; rw [pow_succ] at this; linarith
  have hc : ((X.card - 1 : ℕ) : ℤ) * 2 ^ k < 18480 * 2 ^ k := by linarith
  have hc' : ((X.card - 1 : ℕ) : ℤ) < 18480 := lt_of_mul_lt_mul_right hc hk0.le
  omega

/-! ### Failures and anchors -/

/-- Write `σ` fails member `a` of a witness on slot `ℓ`. -/
def FailA (F : Fuel) (s : OSt n) (ℓ a : Fin n) (σ : ℕ) : Prop :=
  ¬ (col (traj F s (σ + 1)).Mt a = col (traj F s σ).Mt a ∧ 2 * (traj F s (σ + 1)).h a ≤ (traj F s (σ + 1)).h ℓ)

omit hr in
lemma survR_iff {R : ℕ × ℕ} {τ : ℕ} :
    SurvR F s d R τ ↔ ∀ σ, R.1 ≤ σ → σ < τ → ∀ a ∈ d.K R, ¬ FailA F s (lslot F s R) a σ := by
  unfold SurvR Surv FailA; simp only [not_not]

open Classical in
/-- The **anchor** of `R`: a failing member at the first failure, if any. -/
noncomputable def anchor (F : Fuel) (s : OSt n) (d : WData n) (R : ℕ × ℕ) : Fin n :=
  if h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ d.K R, FailA F s (lslot F s R) a σ then Classical.choose (Nat.find_spec h).2
  else d.j R

omit hr in
lemma anchor_mem {R : ℕ × ℕ} (hj : d.j R ∈ d.K R) : anchor F s d R ∈ d.K R := by
  classical
  unfold anchor
  split_ifs with h
  · exact (Classical.choose_spec (Nat.find_spec h).2).1
  · exact hj

omit hr in
/-- If the witness of `R` fails before `τ` (and survives up to `t ≥ R.1`), its anchor fails at a time in `[t, τ)`. -/
lemma anchor_fail {R : ℕ × ℕ} {t τ : ℕ} (ht : R.1 ≤ t) (hs : SurvR F s d R t) (hns : ¬ SurvR F s d R τ) :
    ∃ σ, t ≤ σ ∧ σ < τ ∧ FailA F s (lslot F s R) (anchor F s d R) σ := by
  classical
  rw [survR_iff] at hns hs
  push Not at hns
  obtain ⟨σ₀, h1, h2, a, ha, hf⟩ := hns
  have h : ∃ σ, R.1 ≤ σ ∧ ∃ a ∈ d.K R, FailA F s (lslot F s R) a σ := ⟨σ₀, h1, a, ha, hf⟩
  have hspec := Nat.find_spec h
  have hle : Nat.find h ≤ σ₀ := Nat.find_min' h ⟨h1, a, ha, hf⟩
  refine ⟨Nat.find h, ?_, by omega, ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨b, hb, hfb⟩ := hspec.2
    exact hs _ hspec.1 hlt b hb hfb
  · unfold anchor; rw [dif_pos h]
    exact (Classical.choose_spec hspec.2).2

open Classical in
/-- The first reset of the group of `t` (least key). -/
noncomputable def first (F : Fuel) (s : OSt n) (B : ℕ) (d : WData n) (t : ℕ) : ℕ × ℕ :=
  if h : (Grp F s B d t).Nonempty then Classical.choose ((Grp F s B d t).exists_min_image (key F) h) else (0, 0)

omit hr in
lemma first_spec {t : ℕ} (h : (Grp F s B d t).Nonempty) :
    first F s B d t ∈ Grp F s B d t ∧ ∀ R ∈ Grp F s B d t, (first F s B d t).1 ≤ R.1 := by
  classical
  have hs := Classical.choose_spec ((Grp F s B d t).exists_min_image (key F) h)
  unfold first; rw [dif_pos h]
  refine ⟨hs.1, fun R hR => ?_⟩
  have hk := hs.2 R hR
  set R₀ := Classical.choose ((Grp F s B d t).exists_min_image (key F) h)
  obtain ⟨⟨-, h0⟩, -⟩ := mem_Rs.1 (grp_spec hR).1
  by_contra hlt; push Not at hlt
  unfold key at hk
  have h1 : (R.1 + 1) * (F.phases + 1) ≤ R₀.1 * (F.phases + 1) := Nat.mul_le_mul_right _ hlt
  have e : (R.1 + 1) * (F.phases + 1) = R.1 * (F.phases + 1) + (F.phases + 1) := by ring
  omega

/-- **Lemma 5.4 (overlap)**: at most `n − 1` groups on `ℓ` have `s_t ≤ τ < t` (distinct anchors of their first
resets, all different from `ℓ`). -/
theorem overlap_le (hd : WOK F s B d) (ℓ : Fin n) (τ : ℕ) :
    ((Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty ∧ (first F s B d t).1 ≤ τ ∧ τ < t)).card ≤
      n - 1 := by
  classical
  set T := (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty ∧ (first F s B d t).1 ≤ τ ∧ τ < t)
  have hfacts : ∀ t ∈ T, first F s B d t ∈ Grp F s B d t ∧ (first F s B d t).1 ≤ τ ∧ τ < t ∧
      lslot F s (first F s B d t) = ℓ := fun t ht => by
    simp only [T, mem_filter] at ht
    obtain ⟨hL, hne, h1, h2⟩ := ht
    have hf := (first_spec hne).1
    exact ⟨hf, h1, h2, by rw [(grp_spec hf).2.2.2.2]; exact (lst_spec hL).1⟩
  have hmaps : ∀ t ∈ T, anchor F s d (first F s B d t) ∈ (univ.erase ℓ : Finset (Fin n)) := by
    intro t ht
    obtain ⟨hf, -, -, hsl⟩ := hfacts t ht
    have hRs := (grp_spec hf).1
    have ha := anchor_mem (F := F) (s := s) (hd.mem _ hRs)
    have hin := (hd.rw _ hRs).inS hr _ ha
    have hpos := (hr.finv (first F s B d t).1).pos (anchor F s d (first F s B d t))
    refine mem_erase.2 ⟨fun e => ?_, mem_univ _⟩
    unfold Ctx.inS Ctx.H at hin
    unfold lslot at hsl
    rw [e, ← hsl] at hin
    simp only [ctxAt] at hin hpos
    rw [e, ← hsl] at hpos
    simp only [ctxAt] at hpos
    omega
  have hord : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ < t₂ →
      anchor F s d (first F s B d t₁) ≠ anchor F s d (first F s B d t₂) := by
    intro t₁ h₁ t₂ h₂ hlt he
    obtain ⟨hf₁, hτ₁, hτt₁, hsl₁⟩ := hfacts t₁ h₁
    obtain ⟨hf₂, hτ₂, hτt₂, hsl₂⟩ := hfacts t₂ h₂
    set R₁ := first F s B d t₁
    set R₂ := first F s B d t₂
    obtain ⟨hRs₁, -, hle₁, hsv₁, -⟩ := grp_spec hf₁
    obtain ⟨hRs₂, -, -, hsv₂, -⟩ := grp_spec hf₂
    have hL₂ : t₂ ∈ Lst F s B (lslot F s R₁) := by
      rw [hsl₁]; simp only [T, mem_filter] at h₂; exact h₂.1
    have href₁ : ref F s B d R₁ = t₁ := by simp only [Grp, mem_filter] at hf₁; exact hf₁.2
    have hns : ¬ SurvR F s d R₁ t₂ := fun h => by
      have := le_ref hL₂ (by omega) h; omega
    obtain ⟨σ, hσ1, hσ2, hfail⟩ := anchor_fail hle₁ hsv₁ hns
    rw [survR_iff] at hsv₂
    refine hsv₂ σ (by omega) hσ2 _ (anchor_mem (F := F) (s := s) (hd.mem _ hRs₂)) ?_
    rw [← he, hsl₂, ← hsl₁]; exact hfail
  have hinj : Set.InjOn (fun t => anchor F s d (first F s B d t)) (T : Set ℕ) := by
    intro t₁ h₁ t₂ h₂ he
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hord t₁ h₁ t₂ h₂ h he
    · exact hord t₂ h₂ t₁ h₁ h he.symm
  calc T.card ≤ (univ.erase ℓ : Finset (Fin n)).card := card_le_card_of_injOn _ hmaps hinj
    _ = n - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Sums over overlapping group windows**: `Σ_t Σ_{τ ∈ [s_t, t)} f τ ≤ (n − 1) Σ_{τ < B} f τ`. -/
theorem overlap_sum (hd : WOK F s B d) (ℓ : Fin n) (f : ℕ → ℝ) (hf : ∀ τ, 0 ≤ f τ) :
    ∑ t ∈ (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty), ∑ τ ∈ Ico (first F s B d t).1 t, f τ ≤
      ((n - 1 : ℕ) : ℝ) * ∑ τ ∈ range B, f τ := by
  classical
  set T := (Lst F s B ℓ).filter (fun t => (Grp F s B d t).Nonempty)
  have h1 : ∀ t ∈ T, ∑ τ ∈ Ico (first F s B d t).1 t, f τ =
      ∑ τ ∈ range B, if (first F s B d t).1 ≤ τ ∧ τ < t then f τ else 0 := fun t ht => by
    rw [← sum_filter]
    have htB : t < B := (lst_spec (mem_filter.1 ht).1).2.2
    congr 1; ext τ; simp only [mem_Ico, mem_filter, mem_range]; omega
  rw [sum_congr rfl h1, sum_comm, mul_sum]
  refine sum_le_sum fun τ _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf τ)
  have := overlap_le hr hd ℓ τ
  rw [filter_filter] at *
  exact_mod_cast this

end Groups

end QuiverMutation.SimpleDesc.Phase
