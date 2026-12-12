import QuiverMutation.SkewFinal.FinalS

/-!
# Computing a symmetrizer from `B` alone

For a connected `B` and a root `r`, let `p_v` be the breadth-first walk `r → v` (`Sel.walk`), and
`w⁺_v = ∏ |b_{ab}|`, `w⁻_v = ∏ |b_{ba}|` over its consecutive pairs `(a, b)`. Then
`symzAt B r v = w⁺_v · ∏_{w ≠ v} w⁻_w` (computable from `B` alone).

* `symzAt_isSymz`: if `B` is connected and has some symmetrizer `d`, then `symzAt B r` is a symmetrizer of `B`.
  (Along any walk `d_last · w⁻ = d_first · w⁺`, because `d_a |b_ab| = d_b |b_ba|`; so
  `symzAt B r v · d_r = d_v · ∏_w w⁻_w`: `symzAt B r` is a positive multiple of `d`.)
* `symzAt_le`: `0 ≤ symzAt B r v ≤ max(1, maxAbs B)^{(n+1)²}`, so its bit size is `≤ (n+1)² (s+1) + 1`.
-/

namespace QuiverMutation.SkewFinal

open Matrix Costed QuiverMutation.SignCohSym

variable {n : ℕ}

/-- The product of `f a b` over the consecutive pairs `(a, b)` of a list. -/
def chainProd (f : Fin n → Fin n → ℤ) : List (Fin n) → ℤ
  | a :: b :: l => f a b * chainProd f (b :: l)
  | _ => 1

/-- The forward weight of the walk `r → v`. -/
def wP (B : Mat n) (r v : Fin n) : ℤ := chainProd (fun a b => |B a b|) (r :: Sel.walk B r v)

/-- The backward weight of the walk `r → v`. -/
def wM (B : Mat n) (r v : Fin n) : ℤ := chainProd (fun a b => |B b a|) (r :: Sel.walk B r v)

/-- **The computed symmetrizer** of a connected `B` with root `r`. -/
def symzAt (B : Mat n) (r : Fin n) : Fin n → ℤ := fun v => wP B r v * ∏ w ∈ Finset.univ.erase v, wM B r w

lemma abs_symz {d : Fin n → ℤ} {B : Mat n} (hd : IsSymz d B) (a b : Fin n) : d a * |B a b| = d b * |B b a| := by
  have e := congrArg abs (hd.2 a b)
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hd.1 a), abs_of_pos (hd.1 b)] at e
  exact e

/-- Along any list, `d_last · w⁻ = d_first · w⁺`. -/
lemma chain_identity {d : Fin n → ℤ} {B : Mat n} (hd : IsSymz d B) :
    ∀ (a : Fin n) (l : List (Fin n)),
      d ((a :: l).getLast (List.cons_ne_nil _ _)) * chainProd (fun x y => |B y x|) (a :: l) =
        d a * chainProd (fun x y => |B x y|) (a :: l)
  | a, [] => by simp [chainProd]
  | a, b :: l => by
    have ih := chain_identity hd b l
    simp only [chainProd, List.getLast_cons_cons]
    calc d ((b :: l).getLast (List.cons_ne_nil _ _)) * (|B b a| * chainProd (fun x y => |B y x|) (b :: l))
        = |B b a| * (d ((b :: l).getLast (List.cons_ne_nil _ _)) * chainProd (fun x y => |B y x|) (b :: l)) := by
          ring
      _ = |B b a| * (d b * chainProd (fun x y => |B x y|) (b :: l)) := by rw [ih]
      _ = (d b * |B b a|) * chainProd (fun x y => |B x y|) (b :: l) := by ring
      _ = (d a * |B a b|) * chainProd (fun x y => |B x y|) (b :: l) := by rw [abs_symz hd a b]
      _ = d a * (|B a b| * chainProd (fun x y => |B x y|) (b :: l)) := by ring

lemma chainProd_nonneg (f : Fin n → Fin n → ℤ) (hf : ∀ a b, 0 ≤ f a b) : ∀ l : List (Fin n), 0 ≤ chainProd f l
  | a :: b :: l => by simp only [chainProd]; exact mul_nonneg (hf a b) (chainProd_nonneg f hf (b :: l))
  | [a] => by simp [chainProd]
  | [] => by simp [chainProd]

lemma chainProd_ne_zero {d : Fin n → ℤ} {B : Mat n} (hd : IsSymz d B) :
    ∀ (a : Fin n) (l : List (Fin n)), (a :: l).IsChain (fun x y => B x y ≠ 0) →
      chainProd (fun x y => |B y x|) (a :: l) ≠ 0
  | a, [], _ => by simp [chainProd]
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    simp only [chainProd]
    refine mul_ne_zero ?_ (chainProd_ne_zero hd b l h.2)
    rw [abs_ne_zero]
    exact fun h0 => h.1 ((zero_iff_symz hd a b).2 h0)

lemma chainProd_le (f : Fin n → Fin n → ℤ) {M : ℕ} (hM : 1 ≤ M) (hf : ∀ a b, 0 ≤ f a b ∧ f a b ≤ M) :
    ∀ l : List (Fin n), chainProd f l ≤ (M : ℤ) ^ l.length
  | a :: b :: l => by
    simp only [chainProd, List.length_cons]
    have ih := chainProd_le f hM hf (b :: l)
    simp only [List.length_cons] at ih
    have h0 : 0 ≤ chainProd f (b :: l) := chainProd_nonneg f (fun a b => (hf a b).1) _
    calc f a b * chainProd f (b :: l) ≤ (M : ℤ) * (M : ℤ) ^ (l.length + 1) :=
          mul_le_mul (hf a b).2 ih h0 (by positivity)
      _ = (M : ℤ) ^ (l.length + 1 + 1) := by ring
  | [a] => by simp [chainProd]; exact_mod_cast hM
  | [] => by simp [chainProd]

/-- **The computed symmetrizer is a symmetrizer** (connected, symmetrizable `B`). -/
theorem symzAt_isSymz {d : Fin n → ℤ} {B : Mat n} (hd : IsSymz d B) (hconn : IsConnected B) (r : Fin n) :
    IsSymz (symzAt B r) B := by
  have hw := fun v => (Sel.walk_spec B r hconn v).1
  have hM : ∀ v, wM B r v ≠ 0 := fun v => chainProd_ne_zero hd r _ (hw v).1
  have hM0 : ∀ v, 0 ≤ wM B r v := fun v => chainProd_nonneg _ (fun a b => abs_nonneg _) _
  have hid : ∀ v, d v * wM B r v = d r * wP B r v := by
    intro v
    have := chain_identity hd r (Sel.walk B r v)
    rw [(hw v).2] at this
    exact this
  set P := ∏ w, wM B r w with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun w _ => lt_of_le_of_ne (hM0 w) (hM w).symm
  have key : ∀ v, symzAt B r v * d r = d v * P := by
    intro v
    have h1 : symzAt B r v * wM B r v = wP B r v * P := by
      simp only [symzAt, hPdef]
      rw [← Finset.mul_prod_erase Finset.univ (fun w => wM B r w) (Finset.mem_univ v)]
      ring
    have h2 : symzAt B r v * d r * wM B r v = d v * P * wM B r v := by
      calc symzAt B r v * d r * wM B r v = d r * (symzAt B r v * wM B r v) := by ring
        _ = d r * (wP B r v * P) := by rw [h1]
        _ = (d r * wP B r v) * P := by ring
        _ = (d v * wM B r v) * P := by rw [hid v]
        _ = d v * P * wM B r v := by ring
    exact mul_right_cancel₀ (hM v) h2
  have hr := hd.1 r
  refine ⟨fun v => ?_, fun i j => ?_⟩
  · have h := key v
    have : 0 < symzAt B r v * d r := by rw [h]; exact mul_pos (hd.1 v) hPpos
    exact pos_of_mul_pos_left this hr.le
  · have e := hd.2 i j
    have h3 : symzAt B r i * B i j * d r = -(symzAt B r j * B j i) * d r := by
      calc symzAt B r i * B i j * d r = (symzAt B r i * d r) * B i j := by ring
        _ = d i * P * B i j := by rw [key i]
        _ = P * (d i * B i j) := by ring
        _ = P * (-(d j * B j i)) := by rw [e]
        _ = -((d j * P) * B j i) := by ring
        _ = -((symzAt B r j * d r) * B j i) := by rw [key j]
        _ = -(symzAt B r j * B j i) * d r := by ring
    exact mul_right_cancel₀ hr.ne' h3

/-- **The size of the computed symmetrizer**: `0 ≤ symzAt B r v ≤ max(1, maxAbs B)^{(n+1)²}`. -/
lemma symzAt_le (B : Mat n) (r v : Fin n) :
    0 ≤ symzAt B r v ∧ symzAt B r v ≤ ((DecideW.betaW B : ℕ) : ℤ) ^ ((n + 1) ^ 2) := by
  set M := DecideW.betaW B
  have hM1 : 1 ≤ M := le_max_left _ _
  have hf : ∀ a b, 0 ≤ |B a b| ∧ |B a b| ≤ (M : ℤ) := fun a b =>
    ⟨abs_nonneg _, (abs_le_maxAbs B a b).trans (by unfold M DecideW.betaW; push_cast; exact le_max_right _ _)⟩
  have hf' : ∀ a b, 0 ≤ |B b a| ∧ |B b a| ≤ (M : ℤ) := fun a b => hf b a
  have hlen : ∀ w, (r :: Sel.walk B r w).length ≤ n + 1 := fun w => by
    simp only [List.length_cons]
    have : (Sel.walk B r w).length ≤ n := by
      unfold Sel.walk
      cases h : Sel.bfs B r n w with
      | none => simp
      | some p => simpa using (Sel.bfs_sound B r n w p h).2
    omega
  have hMpow : ∀ k ≤ n + 1, (M : ℤ) ^ k ≤ (M : ℤ) ^ (n + 1) := fun k hk =>
    pow_le_pow_right₀ (by exact_mod_cast hM1) hk
  have hP : 0 ≤ wP B r v ∧ wP B r v ≤ (M : ℤ) ^ (n + 1) :=
    ⟨chainProd_nonneg _ (fun a b => abs_nonneg _) _, (chainProd_le _ hM1 hf _).trans (hMpow _ (hlen v))⟩
  have hW : ∀ w, 0 ≤ wM B r w ∧ wM B r w ≤ (M : ℤ) ^ (n + 1) := fun w =>
    ⟨chainProd_nonneg _ (fun a b => abs_nonneg _) _, (chainProd_le _ hM1 hf' _).trans (hMpow _ (hlen w))⟩
  have hprod : 0 ≤ ∏ w ∈ Finset.univ.erase v, wM B r w ∧
      ∏ w ∈ Finset.univ.erase v, wM B r w ≤ ((M : ℤ) ^ (n + 1)) ^ n := by
    refine ⟨Finset.prod_nonneg fun w _ => (hW w).1, ?_⟩
    calc ∏ w ∈ Finset.univ.erase v, wM B r w ≤ ∏ _w ∈ Finset.univ.erase v, (M : ℤ) ^ (n + 1) :=
          Finset.prod_le_prod (fun w _ => (hW w).1) (fun w _ => (hW w).2)
      _ = ((M : ℤ) ^ (n + 1)) ^ (n - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            Fintype.card_fin]
      _ ≤ ((M : ℤ) ^ (n + 1)) ^ n := pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hM1)) (by omega)
  refine ⟨mul_nonneg hP.1 hprod.1, ?_⟩
  calc symzAt B r v ≤ (M : ℤ) ^ (n + 1) * ((M : ℤ) ^ (n + 1)) ^ n :=
        mul_le_mul hP.2 hprod.2 hprod.1 (by positivity)
    _ = (M : ℤ) ^ ((n + 1) ^ 2) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- The bit size of the computed symmetrizer. -/
lemma size_maxD_symzAt (B : Mat n) (r : Fin n) :
    Nat.size (maxD (symzAt B r)) ≤ (n + 1) ^ 2 * (Nat.size (maxAbs B) + 1) + 1 := by
  set M := DecideW.betaW B
  have hle : maxD (symzAt B r) ≤ M ^ ((n + 1) ^ 2) := by
    refine Finset.sup_le fun v _ => ?_
    obtain ⟨h0, h1⟩ := symzAt_le B r v
    have : ((symzAt B r v).toNat : ℤ) ≤ ((M ^ ((n + 1) ^ 2) : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg h0]; push_cast; exact h1
    exact_mod_cast this
  have hM : M ≤ 2 ^ Nat.size (maxAbs B) := SelC.betaW_le_two_pow B
  have h2 : M ^ ((n + 1) ^ 2) ≤ 2 ^ ((n + 1) ^ 2 * Nat.size (maxAbs B)) := by
    calc M ^ ((n + 1) ^ 2) ≤ (2 ^ Nat.size (maxAbs B)) ^ ((n + 1) ^ 2) := Nat.pow_le_pow_left hM _
      _ = 2 ^ ((n + 1) ^ 2 * Nat.size (maxAbs B)) := by rw [← pow_mul, mul_comm]
  have := size_le_of_le_two_pow' (hle.trans h2)
  calc Nat.size (maxD (symzAt B r)) ≤ (n + 1) ^ 2 * Nat.size (maxAbs B) + 1 := this
    _ ≤ (n + 1) ^ 2 * (Nat.size (maxAbs B) + 1) + 1 := by nlinarith

end QuiverMutation.SkewFinal
