import QuiverMutation.CEFam.Frame
import QuiverMutation.Tang.REMutEquiv

/-!
# Primitive recursive padding to strictly increasing heights

`docs/mutation-equivalence/COMPUTABLE-FAMILIES.md`, §3 (padding paragraph).

For base words `z i` the candidates `frameW (Mr^k * wmat (z i)) = frameWord (r^k z_i)` are pairwise
distinct in `k` (`frameW_inj`, `mrPow_mul_inj`). Among `(2h+1)^(N²) + 1` of them one has height `> h`
(pigeonhole, `exists_big`). `padF z i` takes the first such candidate above the height of `padF z (i-1)`.
The height used is `hgt B = ∑ |b_ij|`.
-/

namespace CEFam

open SmallCancel SmallCancel.FP SmallCancel.Embed SmallCancel.TheoremJ SmallCancel.QuiverJ
  Tang QuiverMutation Matrix WordProblem NormRoute NormRoute.PairN3

/-! ### Height -/

section Height

variable {N : ℕ}

/-- The height `∑ |b_ij|`. -/
def hgt (B : Mat N) : ℕ := (∑ i, ∑ j, |B i j|).toNat

theorem abs_le_hgt (B : Mat N) (i j : Fin N) : |B i j| ≤ (hgt B : ℤ) := by
  have h1 : |B i j| ≤ ∑ j', |B i j'| :=
    Finset.single_le_sum (f := fun j' => |B i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', |B i j'| ≤ ∑ i', ∑ j', |B i' j'| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |B i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h3 : (0 : ℤ) ≤ ∑ i', ∑ j', |B i' j'| := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [hgt, Int.toNat_of_nonneg h3]
  linarith

theorem primrec_hgt : Primrec (hgt : Mat N → ℕ) := by
  have habs : Primrec fun z : ℤ => |z| := by
    refine (Primrec.int_add primrec_int_pos (Primrec.int_pos primrec_int_neg)).of_eq fun z => ?_
    simp only [pos]
    rcases le_total 0 z with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
  have hin : Primrec₂ fun (p : Mat N × Fin N) (j : Fin N) => |p.1 p.2 j| :=
    habs.comp (primrec_mat_entry (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hrow : Primrec₂ fun (B : Mat N) (i : Fin N) => ∑ j, |B i j| :=
    (primrec_int_sum (f := fun (p : Mat N × Fin N) (j : Fin N) => |p.1 p.2 j|) hin).to₂
  exact primrec_int_toNat.comp (primrec_int_sum hrow)

/-- There are at most `(2h+1)^(N²)` matrices of height `≤ h`: an injective family of more
matrices contains one of larger height. -/
theorem exists_big {h n : ℕ} (hn : (2 * h + 1) ^ (N * N) < n) (F : ℕ → Mat N)
    (hF : ∀ k k', k < n → k' < n → F k = F k' → k = k') : ∃ k < n, h < hgt (F k) := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hb : ∀ k < n, ∀ i j, |F k i j| ≤ h := fun k hk i j =>
    (abs_le_hgt _ i j).trans (by exact_mod_cast hcon k hk)
  let φ : Fin n → Fin N → Fin N → Fin (2 * h + 1) := fun k i j =>
    ⟨(F k i j + h).toNat, by
      have := hb k k.2 i j
      rw [abs_le] at this
      omega⟩
  have hφ : Function.Injective φ := by
    intro k k' hkk
    apply Fin.ext
    apply hF k k' k.2 k'.2
    ext i j
    have h1 := congrArg (fun g => (g i j : ℕ)) hkk
    simp only [φ] at h1
    have a1 := hb k k.2 i j
    have a2 := hb k' k'.2 i j
    rw [abs_le] at a1 a2
    omega
  have := Fintype.card_le_of_injective φ hφ
  simp only [Fintype.card_fin, Fintype.card_fun] at this
  rw [← pow_mul] at this
  omega

end Height

theorem primrec_pow_const (e : ℕ) : Primrec fun x : ℕ => x ^ e := by
  induction e with
  | zero => exact (Primrec.const 1).of_eq fun x => (pow_zero x).symm
  | succ e ih => exact (Primrec.nat_mul.comp ih Primrec.id).of_eq fun x => (pow_succ x e).symm

/-! ### The padded family (for an abstract injective primrec frame map `Φ`) -/

section Padded

variable {N : ℕ} (Φ : Matrix (Fin 2) (Fin 2) ℤ → Mat N)

/-- The `n`-th padded candidate over the base matrix `Z`. -/
def candW (Z : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) : Mat N := Φ (Mr ^ n * Z)

variable (N) in
/-- The search bound. -/
def bnd (h : ℕ) : ℕ := (2 * h + 1) ^ (N * N) + 1

/-- The first candidate index above height `h`. -/
def sel (Z : Matrix (Fin 2) (Fin 2) ℤ) (h : ℕ) : ℕ :=
  (List.range (bnd N h)).findIdx fun n => decide (h < hgt (candW Φ Z n))

variable {Φ}

theorem sel_spec (hΦ : Function.Injective Φ) {Z : Matrix (Fin 2) (Fin 2) ℤ} (hZ : Z.det = 1) (h : ℕ) :
    h < hgt (candW Φ Z (sel Φ Z h)) := by
  obtain ⟨n, hn, hbig⟩ := exists_big (n := bnd N h) (h := h) (Nat.lt_succ_self _) (candW Φ Z)
    (fun a b _ _ hab => mrPow_mul_inj hZ (hΦ hab))
  have hex : ∃ x ∈ List.range (bnd N h), decide (h < hgt (candW Φ Z x)) = true :=
    ⟨n, List.mem_range.2 hn, by simpa using hbig⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hget := List.findIdx_getElem (w := hlt)
  simp only [List.getElem_range, decide_eq_true_eq] at hget
  exact hget

variable (Φ)

/-- Previous heights. -/
def prevH (Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ) : ℕ → ℕ :=
  Nat.rec 0 fun i h => hgt (candW Φ (Z i) (sel Φ (Z i) h))

/-- **The padded family.** -/
def padF (Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (i : ℕ) : Mat N :=
  candW Φ (Z i) (sel Φ (Z i) (prevH Φ Z i))

theorem prevH_succ (Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (i : ℕ) :
    prevH Φ Z (i + 1) = hgt (padF Φ Z i) := rfl

variable {Φ}

theorem padF_eq (Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (i : ℕ) :
    ∃ n, padF Φ Z i = Φ (Mr ^ n * Z i) := ⟨_, rfl⟩

theorem hgt_padF (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZ : ∀ i, (Z i).det = 1)
    (i : ℕ) : prevH Φ Z i < hgt (padF Φ Z i) := sel_spec hΦ (hZ i) _

theorem hgt_padF_strictMono (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hZ : ∀ i, (Z i).det = 1) : StrictMono fun i => hgt (padF Φ Z i) :=
  strictMono_nat_of_lt_succ fun i => by
    have := hgt_padF hΦ hZ (i + 1)
    rwa [prevH_succ] at this

theorem le_hgt_padF (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZ : ∀ i, (Z i).det = 1)
    (i : ℕ) : i < hgt (padF Φ Z i) := by
  induction i with
  | zero => exact lt_of_le_of_lt (Nat.zero_le _) (hgt_padF hΦ hZ 0)
  | succ i ih =>
    have := hgt_padF_strictMono hΦ hZ (show i < i + 1 by omega)
    simp only at this
    omega

theorem padF_injective (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hZ : ∀ i, (Z i).det = 1) : Function.Injective (padF Φ Z) := fun _ _ h =>
  (hgt_padF_strictMono hΦ hZ).injective (congrArg hgt h)

/-- **Decoding**: membership in the range only needs the indices below the height. -/
theorem mem_range_padF_iff (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hZ : ∀ i, (Z i).det = 1) (B : Mat N) :
    B ∈ Set.range (padF Φ Z) ↔ ∃ i < hgt B, padF Φ Z i = B := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, le_hgt_padF hΦ hZ i, rfl⟩
  · rintro ⟨i, -, h⟩
    exact ⟨i, h⟩

variable (Φ) in
/-- The decoding map (inverse of `padF` on its range). -/
def decF (Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ) (B : Mat N) : ℕ :=
  (List.range (hgt B)).findIdx fun i => decide (padF Φ Z i = B)

theorem decF_padF (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZ : ∀ i, (Z i).det = 1)
    (i : ℕ) : decF Φ Z (padF Φ Z i) = i := by
  have hex : ∃ x ∈ List.range (hgt (padF Φ Z i)), decide (padF Φ Z x = padF Φ Z i) = true :=
    ⟨i, List.mem_range.2 (le_hgt_padF hΦ hZ i), by simp⟩
  have hlt := List.findIdx_lt_length_of_exists hex
  have hget := List.findIdx_getElem (w := hlt)
  simp only [List.getElem_range, decide_eq_true_eq] at hget
  exact padF_injective hΦ hZ hget

/-! ### Primitive recursiveness -/

/-- `Mr^k W` by iteration. -/
def mrMul (n : ℕ) (W : Fin 2 → Fin 2 → ℤ) : Fin 2 → Fin 2 → ℤ :=
  (fun A : Fin 2 → Fin 2 → ℤ => fun i j => ∑ l, (Mr : Fin 2 → Fin 2 → ℤ) i l * A l j)^[n] W

theorem mrMul_eq (n : ℕ) (W : Matrix (Fin 2) (Fin 2) ℤ) : mrMul n W = Mr ^ n * W := by
  induction n with
  | zero => simp [mrMul]
  | succ n ih =>
    rw [mrMul, Function.iterate_succ_apply', ← mrMul, ih, pow_succ', Matrix.mul_assoc]
    rfl

theorem primrec_mrMul : Primrec fun p : (Fin 2 → Fin 2 → ℤ) × ℕ => mrMul p.2 p.1 :=
  Primrec.nat_iterate Primrec.snd Primrec.fst
    (primrec_finMatMul.comp (Primrec.const (Mr : Fin 2 → Fin 2 → ℤ)) Primrec.snd).to₂

variable (hΦp : Primrec fun W : Fin 2 → Fin 2 → ℤ => Φ W)
include hΦp

theorem primrec_candW : Primrec fun p : (Fin 2 → Fin 2 → ℤ) × ℕ => candW Φ p.1 p.2 :=
  (hΦp.comp primrec_mrMul).of_eq fun p => by
    show Φ (mrMul p.2 p.1) = _
    rw [mrMul_eq]; rfl

omit hΦp in
theorem primrec_bnd : Primrec (bnd N) :=
  Primrec.succ.comp ((primrec_pow_const _).comp Primrec.nat_double_succ)

theorem primrec_sel : Primrec fun p : (Fin 2 → Fin 2 → ℤ) × ℕ => sel Φ p.1 p.2 := by
  have hc : Primrec fun q : ((Fin 2 → Fin 2 → ℤ) × ℕ) × ℕ => hgt (candW Φ q.1.1 q.2) :=
    primrec_hgt.comp ((primrec_candW hΦp).comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))
  have hp : Primrec₂ fun (p : (Fin 2 → Fin 2 → ℤ) × ℕ) (n : ℕ) => decide (p.2 < hgt (candW Φ p.1 n)) :=
    Primrec.nat_lt.decide.comp (Primrec.snd.comp Primrec.fst) hc
  have hf : Primrec fun p : (Fin 2 → Fin 2 → ℤ) × ℕ => List.range (bnd N p.2) :=
    Primrec.list_range.comp (primrec_bnd.comp Primrec.snd)
  exact Primrec.list_findIdx hf hp

theorem primrec_prevH {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZ : Primrec fun i => (Z i : Fin 2 → Fin 2 → ℤ)) :
    Primrec (prevH Φ Z) := by
  have hZ1 : Primrec fun p : ℕ × ℕ => (Z p.1 : Fin 2 → Fin 2 → ℤ) := hZ.comp Primrec.fst
  have hs : Primrec fun p : ℕ × ℕ => sel Φ (Z p.1) p.2 :=
    (primrec_sel hΦp).comp (Primrec.pair hZ1 Primrec.snd)
  have hc : Primrec fun p : ℕ × ℕ => hgt (candW Φ (Z p.1) (sel Φ (Z p.1) p.2)) :=
    primrec_hgt.comp ((primrec_candW hΦp).comp (Primrec.pair hZ1 hs))
  exact Primrec.nat_rec₁ 0 hc.to₂

theorem primrec_padF {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZ : Primrec fun i => (Z i : Fin 2 → Fin 2 → ℤ)) :
    Primrec (padF Φ Z) :=
  (primrec_candW hΦp).comp (Primrec.pair hZ ((primrec_sel hΦp).comp (Primrec.pair hZ (primrec_prevH hΦp hZ))))

theorem primrec_decF {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ} (hZp : Primrec fun i => (Z i : Fin 2 → Fin 2 → ℤ)) :
    Primrec (decF Φ Z) := by
  have hR : PrimrecRel fun (B : Mat N) (i : ℕ) => padF Φ Z i = B :=
    Primrec.eq.comp ((primrec_padF hΦp hZp).comp Primrec.snd) Primrec.fst
  exact Primrec.list_findIdx (Primrec.list_range.comp (primrec_hgt (N := N))) hR.decide

/-- **Primitive recursive range test.** -/
theorem primrecPred_range_padF (hΦ : Function.Injective Φ) {Z : ℕ → Matrix (Fin 2) (Fin 2) ℤ}
    (hZ : ∀ i, (Z i).det = 1) (hZp : Primrec fun i => (Z i : Fin 2 → Fin 2 → ℤ)) :
    PrimrecPred (· ∈ Set.range (padF Φ Z)) := by
  have hR : PrimrecRel fun (i : ℕ) (B : Mat N) => padF Φ Z i = B :=
    Primrec.eq.comp ((primrec_padF hΦp hZp).comp Primrec.fst) Primrec.snd
  have h2 : PrimrecRel fun (L : List ℕ) (B : Mat N) => ∃ x ∈ L, padF Φ Z x = B :=
    PrimrecRel.exists_mem_list hR
  have h3 : PrimrecPred fun B : Mat N => ∃ x ∈ List.range (hgt B), padF Φ Z x = B :=
    PrimrecRel.comp h2 (Primrec.list_range.comp (primrec_hgt (N := N))) Primrec.id
  have h : PrimrecPred fun B : Mat N => ∃ x < hgt B, padF Φ Z x = B :=
    h3.of_eq fun B => by simp only [List.mem_range]
  exact h.of_eq fun B => (mem_range_padF_iff hΦ hZ B).symm

end Padded

/-! ### The frame map is primrec -/

section FramePrimrec

variable {k : ℕ} (rels : List (Word k)) (ξ : Fin (k + 1) → XYWord)

attribute [local irreducible] kappaE30 kappaE3 quiverOfSC3E

/-- `W ↦ frameW W` is primrec (entries are affine in `W`). -/
theorem primrec_frameW : Primrec fun W : Fin 2 → Fin 2 → ℤ => frameW rels ξ W := by
  refine primrec_mat_of_entry ?_
  set v := vN rels ξ
  set E := EN rels ξ
  set N := NSC3of (GN rels ξ).length
  have hk0' : Primrec fun ij : Fin N × Fin N => kappaE30 E ij.1 ij.2 := Primrec.dom_finite _
  have hk0 : Primrec fun p : ((Fin 2 → Fin 2 → ℤ) × Fin N) × Fin N => kappaE30 E p.1.2 p.2 :=
    hk0'.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hκ : Primrec fun z : (Fin N × Fin N) × V4 => kappaE3 E v z.1.1 z.1.2 z.2 := Primrec.dom_finite _
  have hin : Primrec₂ fun (x : (((Fin 2 → Fin 2 → ℤ) × Fin N) × Fin N) × Fin 2) (b : Fin 2) =>
      kappaE3 E v x.1.1.2 x.1.2 (x.2, b) * x.1.1.1 x.2 b := by
    refine Primrec.int_mul ?_ ?_
    · exact hκ.comp (Primrec.pair
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
    · exact Primrec.fin_app.comp (Primrec.fin_app.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hmid : Primrec₂ fun (p : ((Fin 2 → Fin 2 → ℤ) × Fin N) × Fin N) (a : Fin 2) =>
      ∑ b : Fin 2, kappaE3 E v p.1.2 p.2 (a, b) * p.1.1 a b :=
    primrec_int_sum hin
  have hsum := primrec_int_sum hmid
  refine (Primrec.int_add hk0 hsum).of_eq fun p => ?_
  show _ = quiverOfSC3E E (YofP3 v p.1.1) p.1.2 p.2
  rw [quiverOfSC3E_affine, Fintype.sum_prod_type]

end FramePrimrec

end CEFam
