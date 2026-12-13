import QuiverMutation.SimpleDesc.PhaseTP

/-!
# PHASE: counting the phases of a call (`PHASE-PROOF.md` §9)

A sequence of `N` continuing phases (`TR` for each phase: the reset set is not PSD, (P2), (P3), Lemma 5.1) has
`N ≤ 9241·n·Z + 231·(Z + 8)` when the call height is `< 2^Z` (`resets_le`, Lemma 9.3):

* `score_step` (Lemma 9.1): the score `Σ_{j∈K} v_j p_j` of a witness `(K, v)` (`UGCharge.Witness`, entries
  `≤ 231`) rises by at least `Σ_{l∈K} T_l` in every continuing phase;
* `card_nonpos_le` (Lemma 9.3(a)): phases at whose start all scores are `≤ 0`: the reset witness
  (`UGPattern.pattern_lemma`), its largest subtraction `T_i` and the dyadic class `⌊log₂ T_i⌋ < Z` label the
  phase; each label occurs at most `9241` times;
* `card_pos_le` (Lemma 9.3(b)): afterwards a positive score grows by the factor `232/231` per phase and stays
  `< 231·H < 2^{Z+8}` (`232^231 ≥ 2·231^231`).

`callLoop_ne_oof`: with `F.phases > 9241·n·Z + 231·(Z + 8)` a call never runs out of fuel; `callLoop_qc`: a
finished call satisfies `QC`.
-/

namespace QuiverMutation.SimpleDesc.Phase

open Finset UGFinite UGCharge

variable {n : ℕ}

/-- The score of a witness. -/
def score (c : Ctx n) (K : Finset (Fin n)) (v W : Vec n) : ℤ := ∑ j ∈ K, v j * c.p W j

/-- The Gram matrix of `S`, completed to a symmetric GCM. -/
def SG (c : Ctx n) : Mat n := gcmOn c.G (univ.filter fun l => c.inS l)

/-- All witnesses have a nonpositive score. -/
def AllNonpos (c : Ctx n) (W : Vec n) : Prop :=
  ∀ K v, (∀ l ∈ K, c.inS l) → Witness (SG c) K v 231 → score c K v W ≤ 0

lemma bernoulli231 (s m : ℕ) (hm : 231 * s ≤ m) : (2 : ℤ) ^ s * 231 ^ m ≤ 232 ^ m := by
  have h1 : (2 : ℤ) * 231 ^ 231 ≤ 232 ^ 231 := by norm_num
  have h2 : ((2 : ℤ) * 231 ^ 231) ^ s ≤ (232 ^ 231) ^ s := pow_le_pow_left₀ (by positivity) h1 s
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_add, ← mul_assoc]
  exact mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) (by norm_num) t) (by positivity) (by positivity)

section Seq

variable {c : Ctx n} (hc : CtxOK c) {Ws : ℕ → Vec n} {As : ℕ → Finset (Fin n)} {N : ℕ}
  (hR : ∀ φ < N, TR c (Ws φ) (As φ) (Ws (φ + 1)))
include hc hR

lemma T_nonneg {φ : ℕ} (hφ : φ < N) (l : Fin n) : 0 ≤ Ws (φ + 1) l - Ws φ l := by
  have := (hR φ hφ).1.mono l; omega

lemma T_supp {φ : ℕ} (hφ : φ < N) {l : Fin n} (hl : Ws (φ + 1) l - Ws φ l ≠ 0) : c.inS l :=
  (hR φ hφ).1.inS l ((hR φ hφ).1.supp l (by omega))

/-- **Lemma 9.1.** -/
lemma score_step {φ : ℕ} (hφ : φ < N) {K : Finset (Fin n)} {v : Vec n} (hKS : ∀ l ∈ K, c.inS l)
    (hW : Witness (SG c) K v 231) :
    score c K v (Ws φ) + ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) ≤ score c K v (Ws (φ + 1)) := by
  set T : Vec n := Ws (φ + 1) - Ws φ with hT
  have hpT : ∀ j, c.p (Ws (φ + 1)) j = c.p (Ws φ) j - ∑ l, T l * c.G l j := fun j => by
    have := p_add c (Ws φ) T j
    rwa [show Ws φ + T = Ws (φ + 1) by rw [hT]; abel] at this
  have hdiff : score c K v (Ws (φ + 1)) - score c K v (Ws φ) =
      ∑ l, -(T l * ∑ j ∈ K, v j * c.G j l) := by
    unfold score
    rw [← sum_sub_distrib]
    have e1 : ∀ j ∈ K, v j * c.p (Ws (φ + 1)) j - v j * c.p (Ws φ) j =
        ∑ l, -(v j * (T l * c.G l j)) := fun j _ => by
      rw [hpT j, show v j * (c.p (Ws φ) j - ∑ l, T l * c.G l j) - v j * c.p (Ws φ) j =
        -(v j * ∑ l, T l * c.G l j) by ring, Finset.mul_sum, ← sum_neg_distrib]
    rw [sum_congr rfl e1, Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by rw [c.gsym]; ring
  have hterm : ∀ l, (if l ∈ K then T l else 0) ≤ -(T l * ∑ j ∈ K, v j * c.G j l) := by
    intro l
    have hT0 : 0 ≤ T l := T_nonneg hc hR hφ l
    by_cases hTl : T l = 0
    · simp [hTl]
    · have hlS := T_supp hc hR hφ hTl
      by_cases hlK : l ∈ K
      · rw [if_pos hlK]
        have hcol := hW.col l hlK
        have e : ∑ j ∈ K, v j * SG c j l = ∑ j ∈ K, v j * c.G j l := sum_congr rfl fun j hj => by
          simp [SG, gcmOn, hKS j hj, hlS]
        rw [e] at hcol
        nlinarith
      · rw [if_neg hlK]
        have : ∑ j ∈ K, v j * c.G j l ≤ 0 := sum_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (by have := hW.pos j hj; omega)
            (hc.obt j l (hKS j hj) hlS (fun e => hlK (e ▸ hj)))
        nlinarith
  have := sum_le_sum fun l (_ : l ∈ univ) => hterm l
  rw [← hdiff, ← sum_filter, filter_mem_eq_inter, univ_inter] at this
  simp only [hT, Pi.sub_apply] at this
  linarith

lemma score_mono {φ : ℕ} (hφ : φ < N) {K : Finset (Fin n)} {v : Vec n} (hKS : ∀ l ∈ K, c.inS l)
    (hW : Witness (SG c) K v 231) : score c K v (Ws φ) ≤ score c K v (Ws (φ + 1)) := by
  have := score_step hc hR hφ hKS hW
  have : 0 ≤ ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) := sum_nonneg fun l _ => T_nonneg hc hR hφ l
  linarith

/-- `Σ_l T_l h_l < H` in a continuing phase. -/
lemma T_height {φ : ℕ} (hφ : φ < N) : ∑ l, (Ws (φ + 1) l - Ws φ l) * c.h l < c.H := by
  have hP := (hR φ hφ).1
  have hbig := hP.big
  have hH := hc.Hpos
  have h1 : 0 < c.ht (Ws (φ + 1)) := by omega
  have h2 : 0 ≤ ∑ l, Ws φ l * c.h l := sum_nonneg fun l _ => mul_nonneg (hP.nonneg l) (hc.hpos l).le
  have e : c.ht (Ws (φ + 1)) = c.H - ∑ l, Ws (φ + 1) l * c.h l := by
    simp only [Ctx.ht, Ctx.H, dotProduct]; congr 1; exact sum_congr rfl fun l _ => by ring
  simp only [sub_mul, sum_sub_distrib]
  linarith

lemma T_lt {φ : ℕ} (hφ : φ < N) {Z : ℕ} (hZ : c.H < 2 ^ Z) (l : Fin n) : Ws (φ + 1) l - Ws φ l < 2 ^ Z := by
  have h := T_height hc hR hφ
  have hle : (Ws (φ + 1) l - Ws φ l) * c.h l ≤ ∑ m, (Ws (φ + 1) m - Ws φ m) * c.h m :=
    single_le_sum (f := fun m => (Ws (φ + 1) m - Ws φ m) * c.h m)
      (fun m _ => mul_nonneg (T_nonneg hc hR hφ m) (hc.hpos m).le) (mem_univ l)
  have := hc.hpos l
  have := T_nonneg hc hR hφ l
  nlinarith

/-- A reset witness. -/
lemma reset_witness {φ : ℕ} (hφ : φ < N) :
    ∃ K : Finset (Fin n), ∃ v : Vec n, K ⊆ As φ ∧ K.Nonempty ∧ K.card ≤ 10 ∧ Witness (SG c) K v 231 := by
  obtain ⟨hP, -, -, hpsd⟩ := hR φ hφ
  have hS : ∀ l ∈ As φ, c.inS l := hP.inS
  have hG : GCM (SG c) := gcm_gcmOn c.gsym (fun l _ => hc.diag l) (hc.obtA (fun l hl => by simpa using hl))
  have hnpsd : ¬ UGStrategy.PSDon (SG c) (As φ) := fun h => hpsd fun x hx => by
    have := h x hx
    rwa [SG, Q_gcmOn c.G _ (fun l hl => hx l (fun h' => hl (by simpa using hS l h')))] at this
  obtain ⟨K, hK, hne, h10, v, hv⟩ := UGPattern.pattern_lemma hG (As φ) hnpsd
  exact ⟨K, v, hK, hne, h10, hv⟩

/-- (P3) at a continuing phase. -/
lemma p3_all {φ : ℕ} (hφ : φ < N) {j : Fin n} (hj : c.inS j) : c.p (Ws φ) j ≤ Ws (φ + 1) j - Ws φ j := by
  obtain ⟨hP, -, hpl, -⟩ := hR φ hφ
  by_cases hp : 0 < c.p (Ws φ) j
  · have : j ∈ (c.posList (Ws φ)).toFinset := by
      simp only [List.mem_toFinset, Ctx.posList, List.mem_filter, List.mem_finRange, true_and,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hj, hp⟩
    exact hP.p3 j (hpl this)
  · have := hP.mono j; omega

/-- A telescoping lower bound. -/
lemma telescope {σ : ℕ → ℤ} {X : Finset ℕ} {r : ℤ} (hmono : ∀ φ < N, σ φ ≤ σ (φ + 1))
    (hinc : ∀ φ ∈ X, φ < N → σ φ + r ≤ σ (φ + 1)) (a : ℕ) :
    ∀ b, a ≤ b → b ≤ N → σ a + r * ((X.filter fun φ => a ≤ φ ∧ φ < b).card : ℤ) ≤ σ b := by
  intro b
  induction b with
  | zero => intro h _; have : a = 0 := by omega
            subst this; simp
  | succ b ih =>
    intro hab hbN
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h
      rw [filter_eq_empty_iff.2 fun φ _ h => by omega]; simp
    · have ih' := ih (by omega) (by omega)
      have hsplit : (X.filter fun φ => a ≤ φ ∧ φ < b + 1) =
          if b ∈ X then insert b (X.filter fun φ => a ≤ φ ∧ φ < b) else X.filter fun φ => a ≤ φ ∧ φ < b := by
        ext φ; split_ifs with hb <;> simp only [mem_filter, mem_insert] <;> constructor <;> intro hφ
        · by_cases hφb : φ = b
          · exact Or.inl hφb
          · exact Or.inr ⟨hφ.1, hφ.2.1, by omega⟩
        · rcases hφ with rfl | hφ
          · exact ⟨hb, by omega, by omega⟩
          · exact ⟨hφ.1, hφ.2.1, by omega⟩
        · refine ⟨hφ.1, hφ.2.1, ?_⟩
          have : φ ≠ b := fun e => hb (e ▸ hφ.1)
          omega
        · exact ⟨hφ.1, hφ.2.1, by omega⟩
      rw [hsplit]
      split_ifs with hb
      · rw [card_insert_of_notMem (by simp)]
        have := hinc b hb (by omega)
        push_cast; linarith
      · have := hmono b (by omega); linarith

open scoped Classical in
/-- **Lemma 9.3(a).** -/
lemma card_nonpos_le {Z : ℕ} (hZ : c.H < 2 ^ Z) :
    ((range N).filter fun φ => AllNonpos c (Ws φ)).card ≤ 9241 * (n * Z) := by
  classical
  by_cases hN : N = 0
  · subst hN; simp
  obtain ⟨i₀, -⟩ := (hR 0 (by omega)).2.1
  have hwit : ∀ φ, ∃ K : Finset (Fin n), ∃ v : Vec n,
      φ < N → K ⊆ As φ ∧ K.Nonempty ∧ K.card ≤ 10 ∧ Witness (SG c) K v 231 := fun φ => by
    by_cases hφ : φ < N
    · obtain ⟨K, v, h⟩ := reset_witness hc hR hφ; exact ⟨K, v, fun _ => h⟩
    · exact ⟨∅, 0, fun h => absurd h hφ⟩
  choose Kf vf hKf using hwit
  set T : ℕ → Fin n → ℤ := fun φ l => Ws (φ + 1) l - Ws φ l with hT
  have hmax : ∀ φ, ∃ i, φ < N → i ∈ Kf φ ∧ ∀ l ∈ Kf φ, T φ l ≤ T φ i := fun φ => by
    by_cases hφ : φ < N
    · obtain ⟨i, hi, hmax⟩ := (Kf φ).exists_max_image (fun l => T φ l) (hKf φ hφ).2.1
      exact ⟨i, fun _ => ⟨hi, hmax⟩⟩
    · exact ⟨i₀, fun h => absurd h hφ⟩
  choose If hIf using hmax
  set g : ℕ → Fin n × ℕ := fun φ => (If φ, Nat.log 2 (T φ (If φ)).toNat) with hg
  set X₀ := (range N).filter fun φ => AllNonpos c (Ws φ) with hX₀
  have hKS : ∀ φ < N, ∀ l ∈ Kf φ, c.inS l := fun φ hφ l hl => (hR φ hφ).1.inS l ((hKf φ hφ).1 hl)
  have hT1 : ∀ φ < N, ∀ l ∈ As φ, 1 ≤ T φ l := fun φ hφ l hl => by
    have := (hR φ hφ).1.fired l hl; simp only [hT]; omega
  have hTi1 : ∀ φ < N, 1 ≤ T φ (If φ) := fun φ hφ => hT1 φ hφ _ ((hKf φ hφ).1 (hIf φ hφ).1)
  have hcast : ∀ φ < N, ∀ l, ((T φ l).toNat : ℤ) = T φ l := fun φ hφ l =>
    Int.toNat_of_nonneg (T_nonneg hc hR hφ l)
  have himg : X₀.image g ⊆ (univ : Finset (Fin n)) ×ˢ range Z := by
    intro q hq
    obtain ⟨φ, hφ, rfl⟩ := mem_image.1 hq
    have hφN : φ < N := by simpa using (mem_filter.1 hφ).1
    simp only [mem_product, mem_univ, true_and, mem_range, hg]
    have h1 := hTi1 φ hφN
    apply Nat.log_lt_of_lt_pow (by omega)
    have h2 := T_lt hc hR hφN hZ (If φ)
    have h3 := hcast φ hφN (If φ)
    have : ((T φ (If φ)).toNat : ℤ) < ((2 ^ Z : ℕ) : ℤ) := by push_cast; rw [h3]; exact h2
    exact_mod_cast this
  have hfib : ∀ q ∈ X₀.image g, (X₀.filter fun φ => g φ = q).card ≤ 9241 := by
    rintro ⟨i, e⟩ -
    set Fib := X₀.filter fun φ => g φ = (i, e) with hFib
    by_contra hlarge
    push Not at hlarge
    have hne : Fib.Nonempty := card_pos.1 (by omega)
    have hmem : ∀ φ ∈ Fib, φ < N ∧ AllNonpos c (Ws φ) ∧ If φ = i ∧ Nat.log 2 (T φ i).toNat = e := by
      intro φ hφ
      simp only [hFib, hX₀, mem_filter, mem_range, hg, Prod.mk.injEq] at hφ
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hφ
      exact ⟨h1, h2, h3, by rw [← h3]; exact h4⟩
    set φ₁ := Fib.min' hne
    set φ₂ := Fib.max' hne
    have hφ₁ := Fib.min'_mem hne
    have hφ₂ := Fib.max'_mem hne
    obtain ⟨hφ₁N, -, hi₁, he₁⟩ := hmem φ₁ hφ₁
    obtain ⟨hφ₂N, hall₂, -, -⟩ := hmem φ₂ hφ₂
    obtain ⟨hKA, hKne, hK10, hW⟩ := hKf φ₁ hφ₁N
    set K := Kf φ₁
    set v := vf φ₁
    have hiK : i ∈ K := hi₁ ▸ (hIf φ₁ hφ₁N).1
    set r : ℤ := 2 ^ e with hr
    have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
    have hr_le : ∀ φ ∈ Fib, r ≤ T φ i := fun φ hφ => by
      obtain ⟨hφN, -, hiφ, heφ⟩ := hmem φ hφ
      have h1 : 1 ≤ T φ i := hiφ ▸ hTi1 φ hφN
      have := Nat.pow_log_le_self 2 (x := (T φ i).toNat) (by omega)
      rw [heφ] at this
      have : ((2 ^ e : ℕ) : ℤ) ≤ ((T φ i).toNat : ℤ) := by exact_mod_cast this
      rw [hcast φ hφN] at this; push_cast at this; exact this
    have hT_lt : ∀ l ∈ K, T φ₁ l ≤ 2 * r - 1 := fun l hl => by
      have h1 := (hIf φ₁ hφ₁N).2 l hl
      rw [hi₁] at h1
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (T φ₁ i).toNat
      rw [he₁] at this
      have : ((T φ₁ i).toNat : ℤ) < ((2 ^ (e + 1) : ℕ) : ℤ) := by exact_mod_cast this
      rw [hcast φ₁ hφ₁N] at this; push_cast at this
      rw [pow_succ] at this
      omega
    -- (i) the score right after `φ₁`
    have hstart : 10 * (693 - 924 * r) ≤ score c K v (Ws (φ₁ + 1)) := by
      have hj : ∀ j ∈ K, 693 - 924 * r ≤ v j * c.p (Ws (φ₁ + 1)) j := fun j hj => by
        have hp2 := (hR φ₁ hφ₁N).1.p2 j (hKA hj)
        have hTj := hT1 φ₁ hφ₁N j (hKA hj)
        have hTl := hT_lt j hj
        have hv1 := hW.pos j hj
        have hv2 := hW.le j hj
        simp only [hT] at hTj hTl
        nlinarith [mul_le_mul_of_nonneg_left (show 1 - 2 * (Ws (φ₁ + 1) j - Ws φ₁ j) ≤ c.p (Ws (φ₁ + 1)) j
          by linarith) (show (0 : ℤ) ≤ v j by omega),
          mul_nonneg (show (0 : ℤ) ≤ 231 - v j by omega) (show (0 : ℤ) ≤ 2 * (Ws (φ₁ + 1) j - Ws φ₁ j) - 1
          by omega)]
      have := sum_le_sum hj
      rw [sum_const, nsmul_eq_mul] at this
      have hK10' : (K.card : ℤ) ≤ 10 := by exact_mod_cast hK10
      have hK1 : (1 : ℤ) ≤ K.card := by exact_mod_cast card_pos.2 hKne
      unfold score
      nlinarith
    -- (ii) telescoping from `φ₁ + 1` to `φ₂`
    have hle12 : φ₁ < φ₂ := by
      by_contra h
      push Not at h
      have : Fib.card ≤ 1 := card_le_one.2 fun a ha b hb => by
        have h1 := Fib.min'_le a ha; have h2 := Fib.le_max' a ha
        have h3 := Fib.min'_le b hb; have h4 := Fib.le_max' b hb
        omega
      omega
    have hmono : ∀ φ < N, score c K v (Ws φ) ≤ score c K v (Ws (φ + 1)) := fun φ hφ =>
      score_mono hc hR hφ (hKS φ₁ hφ₁N) hW
    have hinc : ∀ φ ∈ Fib, φ < N → score c K v (Ws φ) + r ≤ score c K v (Ws (φ + 1)) := fun φ hφ hφN => by
      have h1 := score_step hc hR hφN (hKS φ₁ hφ₁N) hW
      have h2 : T φ i ≤ ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) :=
        single_le_sum (f := fun l => Ws (φ + 1) l - Ws φ l) (fun l _ => T_nonneg hc hR hφN l) hiK
      have h3 := hr_le φ hφ
      linarith
    have htel := telescope hc hR (σ := fun φ => score c K v (Ws φ)) hmono hinc (φ₁ + 1) φ₂ (by omega)
      hφ₂N.le
    have hcnt : Fib.card ≤ 2 + (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂).card := by
      have hsub : Fib ⊆ insert φ₁ (insert φ₂ (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂)) := by
        intro φ hφ
        have h1 := Fib.min'_le φ hφ; have h2 := Fib.le_max' φ hφ
        simp only [mem_insert, mem_filter]
        by_cases e1 : φ = φ₁
        · exact Or.inl e1
        · by_cases e2 : φ = φ₂
          · exact Or.inr (Or.inl e2)
          · exact Or.inr (Or.inr ⟨hφ, by omega, by omega⟩)
      have := card_le_card hsub
      have h1 := card_insert_le φ₁ (insert φ₂ (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂))
      have h2 := card_insert_le φ₂ (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂)
      omega
    -- (iii) the score at `φ₂` is nonpositive
    have hend := hall₂ K v (hKS φ₁ hφ₁N) hW
    simp only at htel
    have hc' : (9240 : ℤ) ≤ (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂).card := by
      have : 9240 ≤ (Fib.filter fun φ => φ₁ + 1 ≤ φ ∧ φ < φ₂).card := by omega
      exact_mod_cast this
    nlinarith
  calc X₀.card ≤ 9241 * (X₀.image g).card := card_le_mul_card_image X₀ 9241 hfib
    _ ≤ 9241 * (n * Z) := Nat.mul_le_mul_left _ ((card_le_card himg).trans (by simp))

open scoped Classical in
/-- **Lemma 9.3(b).** -/
lemma card_pos_le {Z : ℕ} (hZ : c.H < 2 ^ Z) :
    ((range N).filter fun φ => ¬ AllNonpos c (Ws φ)).card ≤ 231 * (Z + 8) := by
  classical
  set X₁ := (range N).filter fun φ => ¬ AllNonpos c (Ws φ) with hX₁
  rcases X₁.eq_empty_or_nonempty with h | hne
  · rw [h]; simp
  set φ₀ := X₁.min' hne
  have hφ₀ : φ₀ ∈ X₁ := X₁.min'_mem hne
  have hφ₀N : φ₀ < N := by have := (mem_filter.1 hφ₀).1; simpa using this
  have hpos : ¬ AllNonpos c (Ws φ₀) := (mem_filter.1 hφ₀).2
  obtain ⟨K, v, hKS, hW, hσ0⟩ : ∃ K v, (∀ l ∈ K, c.inS l) ∧ Witness (SG c) K v 231 ∧
      0 < score c K v (Ws φ₀) := by
    by_contra h
    push Not at h
    exact hpos fun K v hK hW => h K v hK hW
  set σ : ℕ → ℤ := fun φ => score c K v (Ws φ) with hσ
  have hmono : ∀ φ < N, σ φ ≤ σ (φ + 1) := fun φ hφ => score_mono hc hR hφ hKS hW
  have hsub : X₁ ⊆ Ico φ₀ N := fun φ hφ => by
    have h1 := X₁.min'_le φ hφ
    simp only [hX₁, mem_filter, mem_range] at hφ
    exact mem_Ico.2 ⟨h1, hφ.1⟩
  -- the score bound in a continuing phase
  have hσT : ∀ φ < N, σ φ ≤ 231 * ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) := fun φ hφ => by
    simp only [hσ, score, Finset.mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h1 := p3_all hc hR hφ (hKS j hj)
    have h2 := hW.pos j hj
    have h3 := hW.le j hj
    have h4 := T_nonneg hc hR hφ j
    rcases le_or_gt (c.p (Ws φ) j) 0 with hp | hp
    · nlinarith
    · nlinarith
  have hσH : ∀ φ < N, σ φ < 231 * c.H := fun φ hφ => by
    have h1 := hσT φ hφ
    have h2 := T_height hc hR hφ
    have h3 : ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) ≤ ∑ l, (Ws (φ + 1) l - Ws φ l) * c.h l := by
      calc ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) ≤ ∑ l ∈ K, (Ws (φ + 1) l - Ws φ l) * c.h l :=
            sum_le_sum fun l _ => by
              have := hc.hpos l; have := T_nonneg hc hR hφ l; nlinarith
        _ ≤ ∑ l, (Ws (φ + 1) l - Ws φ l) * c.h l := sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun l _ _ => mul_nonneg (T_nonneg hc hR hφ l) (hc.hpos l).le
    linarith
  -- multiplicative growth
  have hgrow : ∀ t, φ₀ + t < N → 232 ^ t * σ φ₀ ≤ 231 ^ t * σ (φ₀ + t) := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have ih' := ih (by omega)
      have hs := score_step hc hR (φ := φ₀ + t) (by omega) hKS hW
      have hb := hσT (φ₀ + t) (by omega)
      simp only [hσ] at ih' hb ⊢
      rw [show φ₀ + (t + 1) = φ₀ + t + 1 by omega]
      have hσt : 0 ≤ score c K v (Ws (φ₀ + t)) := by
        have : 0 ≤ 232 ^ t * score c K v (Ws φ₀) := mul_nonneg (by positivity) (le_of_lt hσ0)
        have h231 : (0 : ℤ) < 231 ^ t := by positivity
        nlinarith
      have : 232 * score c K v (Ws (φ₀ + t)) ≤ 231 * score c K v (Ws (φ₀ + t + 1)) := by linarith
      calc (232 : ℤ) ^ (t + 1) * score c K v (Ws φ₀) = 232 * (232 ^ t * score c K v (Ws φ₀)) := by ring
        _ ≤ 232 * (231 ^ t * score c K v (Ws (φ₀ + t))) := by linarith
        _ = 231 ^ t * (232 * score c K v (Ws (φ₀ + t))) := by ring
        _ ≤ 231 ^ t * (231 * score c K v (Ws (φ₀ + t + 1))) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 231 ^ (t + 1) * score c K v (Ws (φ₀ + t + 1)) := by ring
  by_contra hlarge
  push Not at hlarge
  have hcard := card_le_card hsub
  rw [Nat.card_Ico] at hcard
  set m := N - 1 - φ₀
  have hm : 231 * (Z + 8) ≤ m := by omega
  have h1 := hgrow m (by omega)
  have h2 := hσH (φ₀ + m) (by omega)
  have h3 := bernoulli231 (Z + 8) m hm
  have hH : c.H < (2 : ℤ) ^ Z := hZ
  have h4 : (2 : ℤ) ^ (Z + 8) = 256 * 2 ^ Z := by rw [pow_add]; norm_num; ring
  have h5 : (0 : ℤ) < 231 ^ m := by positivity
  have h6 : (1 : ℤ) ≤ σ φ₀ := by simp only [hσ]; omega
  have h7 : (232 : ℤ) ^ m ≤ 231 ^ m * σ (φ₀ + m) := by
    have := mul_le_mul_of_nonneg_left h6 (show (0 : ℤ) ≤ 232 ^ m by positivity)
    linarith
  have h8 : 231 ^ m * σ (φ₀ + m) < 231 ^ m * (231 * 2 ^ Z) := by
    apply mul_lt_mul_of_pos_left _ h5; nlinarith
  rw [h4] at h3
  have h9 : (0 : ℤ) < 2 ^ Z := by positivity
  nlinarith

/-- **Lemma 9.3.** A call has at most `9241·n·Z + 231·(Z + 8)` continuing phases. -/
theorem resets_le {Z : ℕ} (hZ : c.H < 2 ^ Z) : N ≤ 9241 * n * Z + 231 * (Z + 8) := by
  classical
  have h := card_filter_add_card_filter_not (s := range N) (fun φ => AllNonpos c (Ws φ))
  rw [card_range] at h
  have h1 := card_nonpos_le hc hR hZ
  have h2 := card_pos_le hc hR hZ
  rw [← h]
  calc _ ≤ 9241 * (n * Z) + 231 * (Z + 8) := Nat.add_le_add h1 h2
    _ = 9241 * n * Z + 231 * (Z + 8) := by ring

end Seq

/-! ### Calls -/

section Call

variable {c : Ctx n} {F : Fuel}

lemma tp_start (hc : CtxOK c) (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) : TP c 0 ∅ 0 := by
  have hH := hc.Hpos
  refine ⟨?_, fun _ => le_rfl, by simp, fun l hl => absurd rfl hl, fun _ => le_rfl, by simp,
    fun l hl => absurd rfl hl, by simp, by simp, Or.inr hcall⟩
  simp only [Ctx.ht, Ctx.H, dotProduct_zero, sub_zero] at hH ⊢
  omega

/-- A finished call satisfies `QC`. -/
lemma callLoop_qc (hc : CtxOK c) (hE : ElemT c F (TP c) (TR c) (QC c)) (hF : FuelOK F n) :
    ∀ (k : ℕ) (W W' : Vec n) (ε : ℤ), TP c W ∅ W → c.callLoop F k W = .ok W' ε → QC c W' ε
  | 0, _, _, _, _, h => by simp [Ctx.callLoop] at h
  | k + 1, W, W', ε, hP, h => by
    obtain ⟨A, hA⟩ := phase_tok hc hE hF hP
    unfold Ctx.callLoop at h
    rcases hph : c.phase F W with ⟨W₁⟩ | ⟨W₁, ε₁⟩ | ⟨W₁, A₁⟩ | _ | _ <;> rw [hph] at h hA
    · exact absurd hph (phase_ne_cont c F W W₁)
    · simp only [Ctx.CO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hA
    · exact callLoop_qc hc hE hF k W₁ W' ε hA.reset h
    · simp at h
    · simp at h

/-- **A call never runs out of fuel** when `F.phases > 9241·n·Z + 231·(Z + 8)` and `H < 2^Z`. -/
theorem callLoop_ne_oof (hc : CtxOK c) (hE : ElemT c F (TP c) (TR c) (QC c)) (hF : FuelOK F n) {Z : ℕ}
    (hZ : c.H < 2 ^ Z) (hcall : ∃ j, c.inS j ∧ 0 < c.p 0 j) {k : ℕ} (hk : 9241 * n * Z + 231 * (Z + 8) < k) :
    c.callLoop F k 0 ≠ .oof := by
  intro hoof
  obtain ⟨Ws, As, -, hR⟩ := callLoop_trace hc hE hF (fun _ _ _ h => TR.reset h) k 0 (tp_start hc hcall) hoof
  have := resets_le hc hR hZ
  omega

end Call

end QuiverMutation.SimpleDesc.Phase
