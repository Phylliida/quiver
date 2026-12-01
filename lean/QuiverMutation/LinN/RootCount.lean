import QuiverMutation.LinN.RootBasic
import QuiverMutation.LinN.RootStruct

/-!
# Theorem N, Lemma 2.1: `|Φ⁺| ≤ 4r²` and plays of length `≤ 4r²` on positive definite sets

`docs/lean-ug/LINN-BLUEPRINT.md` §1, step 5, and the assembly.

* `card_le_of_emb`: an isometric embedding `ℤ^U → ℤ^N` (Gram identity `hb`) sends the positive roots supported in
  `U` injectively to norm-2 vectors; `norm2_mem` (`w = ±f_i ± f_j`, at most `4N(N−1)`) and `norm2_sum0_mem`
  (coordinate sum `0`: `w = f_i − f_j`, at most `N(N−1)`) count those.
* Type A (`U = P`, `r = L+1`): `e_{p k} ↦ f_{k+1} − f_k` in `ℤ^{L+2}`, `≤ (L+2)(L+1) ≤ 4r²`.
  Type D (`U = P ∪ {u}`, `u ~ p 1`, `r = L+2`): in addition `e_u ↦ f_1 + f_0`, `≤ 4(L+2)(L+1) ≤ 4r²`.
* **`card_S_le`** (Lemma 2.1, count): `|S A| ≤ 4·|ι|²` for a positive definite symmetric GCM.
* **`play_length_sq`** (Lemma 2.1, firing bound): a play firing only positive positions has length `≤ 4·|ι|²`
  (the count `UGFinite.N` drops by one per firing, `UGFinite.N_fire`).
-/

namespace QuiverMutation.LinN

open UGFinite Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ}

/-! ### Vectors in `ℤ^N` -/

/-- The dot product on `ℤ^N`. -/
def dotF {N : ℕ} (u v : Fin N → ℤ) : ℤ := ∑ m, u m * v m

/-- The basis vector `f_k` (zero if `k ≥ N`). -/
def ef {N : ℕ} (k : ℕ) : Fin N → ℤ := fun m => if m.val = k then 1 else 0

lemma dotF_ef {N : ℕ} (k l : ℕ) : dotF (ef (N := N) k) (ef l) = if k = l ∧ k < N then 1 else 0 := by
  unfold dotF ef
  rw [Fin.sum_univ_eq_sum_range (fun m => (if m = k then (1 : ℤ) else 0) * if m = l then 1 else 0)]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq']
  by_cases h : k = l
  · subst h; simp
  · simp only [mem_range, h, false_and, if_false]
    split_ifs with h' <;> simp_all

lemma sum_ef {N : ℕ} (k : ℕ) : ∑ m : Fin N, ef (N := N) k m = if k < N then 1 else 0 := by
  unfold ef
  rw [Fin.sum_univ_eq_sum_range (fun m => if m = k then (1 : ℤ) else 0), sum_ite_eq']
  simp

lemma dotF_add_left {N : ℕ} (u v w : Fin N → ℤ) : dotF (u + v) w = dotF u w + dotF v w := by
  simp [dotF, add_mul, sum_add_distrib]

lemma dotF_sub_left {N : ℕ} (u v w : Fin N → ℤ) : dotF (u - v) w = dotF u w - dotF v w := by
  simp [dotF, sub_mul, sum_sub_distrib]

lemma dotF_comm {N : ℕ} (u v : Fin N → ℤ) : dotF u v = dotF v u := by
  simp [dotF, mul_comm]

lemma dotF_add_right {N : ℕ} (u v w : Fin N → ℤ) : dotF u (v + w) = dotF u v + dotF u w := by
  rw [dotF_comm, dotF_add_left, dotF_comm v, dotF_comm w]

lemma dotF_sub_right {N : ℕ} (u v w : Fin N → ℤ) : dotF u (v - w) = dotF u v - dotF u w := by
  rw [dotF_comm, dotF_sub_left, dotF_comm v, dotF_comm w]

/-- Norm-2 integer vectors: entries in `{−1, 0, 1}`, exactly two nonzero. -/
lemma norm2_shape {N : ℕ} {w : Fin N → ℤ} (hw : dotF w w = 2) :
    ∃ i j, i ≠ j ∧ (w i = 1 ∨ w i = -1) ∧ (w j = 1 ∨ w j = -1) ∧ ∀ m, m ≠ i → m ≠ j → w m = 0 := by
  classical
  have hle : ∀ m, w m * w m ≤ 2 := fun m => by
    rw [← hw]; exact single_le_sum (f := fun m => w m * w m) (fun m _ => mul_self_nonneg _) (mem_univ m)
  have hval : ∀ m, w m = -1 ∨ w m = 0 ∨ w m = 1 := fun m => by
    have := hle m
    have h1 : -1 ≤ w m := by nlinarith
    have h2 : w m ≤ 1 := by nlinarith
    omega
  set s := univ.filter (fun m => w m ≠ 0)
  have hsq : ∀ m, w m * w m = if w m ≠ 0 then 1 else 0 := fun m => by
    rcases hval m with h | h | h <;> simp [h]
  have hcard : s.card = 2 := by
    have : dotF w w = s.card := by
      unfold dotF; simp_rw [hsq]; rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    omega
  obtain ⟨i, j, hij, hs⟩ := card_eq_two.1 hcard
  have hi : w i ≠ 0 := by have : i ∈ s := by rw [hs]; simp
                          exact (mem_filter.1 this).2
  have hj : w j ≠ 0 := by have : j ∈ s := by rw [hs]; simp
                          exact (mem_filter.1 this).2
  refine ⟨i, j, hij, by rcases hval i with h | h | h <;> simp_all, by rcases hval j with h | h | h <;> simp_all,
    fun m hmi hmj => ?_⟩
  by_contra hm
  have : m ∈ s := mem_filter.2 ⟨mem_univ _, hm⟩
  rw [hs] at this; simp [hmi, hmj] at this

/-- Signed pairs `±f_i ± f_j`. -/
def sgnPair {N : ℕ} (x : (Fin N × Fin N) × (Bool × Bool)) : Fin N → ℤ :=
  (if x.2.1 then 1 else -1 : ℤ) • e x.1.1 + (if x.2.2 then 1 else -1 : ℤ) • e x.1.2

lemma norm2_mem {N : ℕ} {w : Fin N → ℤ} (hw : dotF w w = 2) :
    w ∈ ((univ : Finset (Fin N)).offDiag ×ˢ (univ : Finset (Bool × Bool))).image sgnPair := by
  obtain ⟨i, j, hij, hi, hj, h0⟩ := norm2_shape hw
  refine mem_image.2 ⟨((i, j), (decide (w i = 1), decide (w j = 1))), by simp [hij], ?_⟩
  funext m
  simp only [sgnPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_apply]
  by_cases hmi : m = i
  · subst hmi; rcases hi with h | h <;> simp [h, hij]
  · by_cases hmj : m = j
    · subst hmj; rcases hj with h | h <;> simp [h, hmi]
    · simp [hmi, hmj, h0 m hmi hmj]

/-- Differences `f_i − f_j`. -/
def diffPair {N : ℕ} (x : Fin N × Fin N) : Fin N → ℤ := e x.1 - e x.2

lemma norm2_sum0_mem {N : ℕ} {w : Fin N → ℤ} (hw : dotF w w = 2) (h0 : ∑ m, w m = 0) :
    w ∈ ((univ : Finset (Fin N)).offDiag).image diffPair := by
  obtain ⟨i, j, hij, hi, hj, hz⟩ := norm2_shape hw
  have hsum : ∑ m, w m = w i + w j := by
    rw [← sum_subset (subset_univ {i, j}) (fun m _ hm => by
      simp only [mem_insert, mem_singleton, not_or] at hm; exact hz m hm.1 hm.2), sum_pair hij]
  have hrel : w j = -w i := by omega
  have key : ∀ a b : Fin N, a ≠ b → w a = 1 → w b = -1 → (∀ m, m ≠ a → m ≠ b → w m = 0) →
      w ∈ ((univ : Finset (Fin N)).offDiag).image diffPair := by
    intro a b hab ha hb hz'
    refine mem_image.2 ⟨(a, b), by simp [hab], ?_⟩
    funext m
    simp only [diffPair, Pi.sub_apply, e, Pi.single_apply]
    by_cases hma : m = a
    · subst hma; simp [ha, hab]
    · by_cases hmb : m = b
      · subst hmb; simp [hb, hma]
      · simp [hma, hmb, hz' m hma hmb]
  rcases hi with h | h
  · exact key i j hij h (by omega) hz
  · exact key j i hij.symm (by omega) h fun m h1 h2 => hz m h2 h1

/-! ### Isometric embeddings -/

/-- The embedding `x ↦ Σ_a x(q a) b_a`. -/
def emb {r N : ℕ} (q : Fin r → ι) (b : Fin r → Fin N → ℤ) (x : ι → ℤ) : Fin N → ℤ :=
  fun m => ∑ a, x (q a) * b a m

lemma dotF_emb {r N : ℕ} (q : Fin r → ι) (b : Fin r → Fin N → ℤ) (x : ι → ℤ) :
    dotF (emb q b x) (emb q b x) = ∑ a, ∑ c, x (q a) * x (q c) * dotF (b a) (b c) := by
  unfold dotF emb
  simp_rw [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun m _ => by ring

lemma sum_eq_sum_q {r : ℕ} {q : Fin r → ι} (hq : Function.Injective q) (f : ι → ℤ)
    (hf : ∀ i, (∀ a, q a ≠ i) → f i = 0) : ∑ i, f i = ∑ a, f (q a) := by
  classical
  rw [← sum_subset (subset_univ (univ.image q)) (fun i _ hi => hf i fun a ha => hi (mem_image.2 ⟨a, mem_univ _,
    ha⟩)), sum_image (fun a _ b _ h => hq h)]

lemma Q_eq_sum_q {r : ℕ} {U : Finset ι} {q : Fin r → ι} (hq : Function.Injective q)
    (hUq : ∀ i ∈ U, ∃ a, q a = i) {x : ι → ℤ} (hx : ∀ i, i ∉ U → x i = 0) :
    Q A x x = ∑ a, ∑ c, x (q a) * A (q a) (q c) * x (q c) := by
  have hz : ∀ i, (∀ a, q a ≠ i) → x i = 0 := fun i hi => hx i fun hiU => by
    obtain ⟨a, ha⟩ := hUq i hiU; exact hi a ha
  unfold Q
  rw [sum_eq_sum_q hq _ (fun i hi => by simp [hz i hi])]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_sum_q hq _ (fun j hj => by simp [hz j hj])]

lemma emb_sub {r N : ℕ} (q : Fin r → ι) (b : Fin r → Fin N → ℤ) (x y : ι → ℤ) :
    emb q b (x - y) = emb q b x - emb q b y := by
  funext m; simp [emb, sub_mul, sum_sub_distrib]

/-- **Counting through an isometric embedding.** -/
theorem card_le_of_emb (hpd : PosDefZ A) {U : Finset ι} {r N : ℕ} (q : Fin r → ι)
    (hq : Function.Injective q) (hUq : ∀ i ∈ U, ∃ a, q a = i) (b : Fin r → Fin N → ℤ)
    (hb : ∀ a c, dotF (b a) (b c) = A (q a) (q c)) {α : Type*} [DecidableEq (Fin N → ℤ)] (D : Finset α)
    (F : α → Fin N → ℤ) (hD : ∀ x ∈ RS A U, emb q b x ∈ D.image F) (T : Finset (ι → ℤ))
    (hT : ↑T ⊆ RS A U) : T.card ≤ D.card := by
  have hiso : ∀ x : ι → ℤ, (∀ i, i ∉ U → x i = 0) → dotF (emb q b x) (emb q b x) = Q A x x := by
    intro x hx
    rw [dotF_emb, Q_eq_sum_q hq hUq hx]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hb]; ring
  have hinj : Set.InjOn (emb q b) T := by
    intro x hx y hy hxy
    have hxR := hT hx; have hyR := hT hy
    by_contra hne
    have hsub : x - y ≠ 0 := sub_ne_zero.2 hne
    have h1 := hpd _ hsub
    rw [← hiso (x - y) (fun i hi => by simp [hxR.2 i hi, hyR.2 i hi]), emb_sub, hxy, sub_self] at h1
    simp [dotF] at h1
  calc T.card = (T.image (emb q b)).card := (card_image_of_injOn hinj).symm
    _ ≤ (D.image F).card := card_le_card fun w hw => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hw; exact hD x (hT hx)
    _ ≤ D.card := card_image_le

lemma dotF_emb_RS {r N : ℕ} {U : Finset ι} {q : Fin r → ι} (hq : Function.Injective q)
    (hUq : ∀ i ∈ U, ∃ a, q a = i) {b : Fin r → Fin N → ℤ} (hb : ∀ a c, dotF (b a) (b c) = A (q a) (q c))
    {x : ι → ℤ} (hx : x ∈ RS A U) : dotF (emb q b x) (emb q b x) = 2 := by
  rw [dotF_emb, ← hx.1.2, Q_eq_sum_q hq hUq hx.2]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hb]; ring

/-! ### Types A and D -/

variable {U : Finset ι} {p : ℕ → ι} {L : ℕ}

/-- Entries of `A` along a path in a positive definite set: `2`, `−1` for neighbours, `0` otherwise. -/
lemma path_entry (hA : GCM A) (hpd : PosDefZ A) (hP : PathIn A U p L) {a c : ℕ} (ha : a ≤ L) (hc : c ≤ L) :
    A (p a) (p c) = if a = c then 2 else if a + 1 = c ∨ c + 1 = a then -1 else 0 := by
  split_ifs with h1 h2
  · rw [h1, hA.diag]
  · exact hP.adjI hA ha hc h2
  · rcases (adj_or_zero hA hpd (hP.ne ha hc h1)).symm with h | h
    · exfalso
      rcases lt_or_gt_of_ne h1 with hlt | hlt
      · exact chord_false hA hpd (i := a) (j := c) (by omega) (hP.sub hc) h
      · exact chord_false hA hpd (i := c) (j := a) (by omega) (hP.sub ha) (by rw [hA.symm]; exact h)
    · exact h

/-- The extra vertex of type D is adjacent only to `p 1`. -/
lemma extra_entry (hA : GCM A) (hpd : PosDefZ A) (hP : PathIn A U p L) {u : ι} (hu : u ∉ Pset p L)
    (h1 : A (p 1) u = -1) (hL : 1 ≤ L) {a : ℕ} (ha : a ≤ L) : A (p a) u = if a = 1 then -1 else 0 := by
  have hup : ∀ k ≤ L, p k ≠ u := fun k hk e => hu (mem_Pset.2 ⟨k, hk, e⟩)
  split_ifs with h
  · rw [h]; exact h1
  · rcases adj_or_zero hA hpd (hup a ha) with h' | h'
    · exact h'
    · exfalso
      rcases Nat.lt_or_ge a 1 with h0 | h2
      · obtain rfl : a = 0 := by omega
        exact cycle_u_false hA hpd (by omega : 0 < 1) (hP.sub hL) (fun k _ hk => hup k (by omega)) h' h1
      · exact cycle_u_false hA hpd (by omega : 1 < a) (hP.sub ha) (fun k _ hk => hup k (by omega)) h1 h'

/-- Type A: `|RS A U| ≤ (L+2)(L+1)`. -/
theorem card_typeA (hA : GCM A) (hpd : PosDefZ A) (hP : PathIn A U p L) (hU : U = Pset p L)
    (T : Finset (ι → ℤ)) (hT : ↑T ⊆ RS A U) : T.card ≤ (L + 2) * (L + 1) := by
  classical
  let q : Fin (L + 1) → ι := fun a => p a.val
  let b : Fin (L + 1) → Fin (L + 2) → ℤ := fun a => ef (a.val + 1) - ef a.val
  have hq : Function.Injective q := fun a c h => Fin.ext (hP.path.inj _ _ (zero_le _) (by omega)
    (zero_le _) (by omega) h)
  have hUq : ∀ i ∈ U, ∃ a, q a = i := by
    intro i hi; rw [hU] at hi; obtain ⟨k, hk, rfl⟩ := mem_Pset.1 hi; exact ⟨⟨k, by omega⟩, rfl⟩
  have hb : ∀ a c, dotF (b a) (b c) = A (q a) (q c) := by
    intro a c
    simp only [b, q, dotF_sub_left, dotF_sub_right, dotF_ef]
    rw [path_entry hA hpd hP (by omega) (by omega)]
    have := a.isLt; have := c.isLt
    split_ifs <;> omega
  have hcard := card_le_of_emb hpd q hq hUq b hb _ diffPair (fun x hx => norm2_sum0_mem
    (dotF_emb_RS hq hUq hb hx) (by
      simp only [emb, b]
      rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [← mul_sum]
      have : ∑ m : Fin (L + 2), b a m = 0 := by
        have := a.isLt
        simp only [b, Pi.sub_apply, sum_sub_distrib, sum_ef]
        rw [if_pos (by omega), if_pos (by omega), sub_self]
      rw [this, mul_zero])) T hT
  rw [offDiag_card, card_univ, Fintype.card_fin] at hcard
  calc T.card ≤ (L + 2) * (L + 2) - (L + 2) := hcard
    _ = (L + 2) * (L + 1) := by rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring

/-- Type D: `|RS A U| ≤ 4(L+2)(L+1)`. -/
theorem card_typeD (hA : GCM A) (hpd : PosDefZ A) (hP : PathIn A U p L) {u : ι} (hu : u ∉ Pset p L)
    (hU : U = insert u (Pset p L)) (h1 : A (p 1) u = -1) (hL : 1 ≤ L) (T : Finset (ι → ℤ))
    (hT : ↑T ⊆ RS A U) : T.card ≤ 4 * ((L + 2) * (L + 1)) := by
  classical
  let q : Fin (L + 2) → ι := fun a => if a.val ≤ L then p a.val else u
  let b : Fin (L + 2) → Fin (L + 2) → ℤ := fun a =>
    if a.val ≤ L then ef (a.val + 1) - ef a.val else ef 1 + ef 0
  have hup : ∀ k ≤ L, p k ≠ u := fun k hk e => hu (mem_Pset.2 ⟨k, hk, e⟩)
  have hq : Function.Injective q := by
    intro a c h
    simp only [q] at h
    split_ifs at h with ha hc hc
    · exact Fin.ext (hP.path.inj _ _ (zero_le _) ha (zero_le _) hc h)
    · exact absurd h (hup _ ha)
    · exact absurd h.symm (hup _ hc)
    · exact Fin.ext (by have := a.isLt; have := c.isLt; omega)
  have hUq : ∀ i ∈ U, ∃ a, q a = i := by
    intro i hi; rw [hU, mem_insert] at hi
    rcases hi with rfl | hi
    · exact ⟨⟨L + 1, by omega⟩, by simp [q]⟩
    · obtain ⟨k, hk, rfl⟩ := mem_Pset.1 hi; exact ⟨⟨k, by omega⟩, by simp [q, hk]⟩
  have hb : ∀ a c, dotF (b a) (b c) = A (q a) (q c) := by
    intro a c
    have := a.isLt; have := c.isLt
    by_cases ha : a.val ≤ L <;> by_cases hc : c.val ≤ L
    · simp only [b, q, if_pos ha, if_pos hc, dotF_sub_left, dotF_sub_right, dotF_ef]
      rw [path_entry hA hpd hP ha hc]
      split_ifs <;> (try simp only [false_and, and_false, true_and, and_true] at *) <;> omega
    · simp only [b, q, if_pos ha, if_neg hc, dotF_sub_left, dotF_add_right, dotF_ef]
      rw [extra_entry hA hpd hP hu h1 hL ha]
      split_ifs <;> (try simp only [false_and, and_false, true_and, and_true] at *) <;> omega
    · simp only [b, q, if_neg ha, if_pos hc, dotF_add_left, dotF_sub_right, dotF_ef]
      rw [hA.symm, extra_entry hA hpd hP hu h1 hL hc]
      split_ifs <;> (try simp only [false_and, and_false, true_and, and_true] at *) <;> omega
    · simp only [b, q, if_neg ha, if_neg hc, dotF_add_left, dotF_add_right, dotF_ef, hA.diag]
      split_ifs <;> (try simp only [false_and, and_false, true_and, and_true] at *) <;> omega
  have hcard := card_le_of_emb hpd q hq hUq b hb _ sgnPair
    (fun x hx => norm2_mem (dotF_emb_RS hq hUq hb hx)) T hT
  rw [card_product, offDiag_card, card_univ, card_univ, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hcard
  calc T.card ≤ ((L + 2) * (L + 2) - (L + 2)) * (2 * 2) := hcard
    _ = 4 * ((L + 2) * (L + 1)) := by
        rw [show (L + 2) * (L + 2) - (L + 2) = (L + 2) * (L + 1) by
          rw [Nat.sub_eq_iff_eq_add (by nlinarith)]; ring]; ring

/-- **Connected sets of size `≥ 9`.** -/
theorem card_RS_conn (hA : GCM A) (hpd : PosDefZ A) (U : Finset ι) (h9 : 9 ≤ U.card) (hconn : Conn A U)
    (T : Finset (ι → ℤ)) (hT : ↑T ⊆ RS A U) : T.card ≤ 4 * U.card ^ 2 := by
  obtain ⟨p, L, hP, hAD | ⟨u, hu, hU, h1, hL⟩⟩ := structure_AD hA hpd hconn h9
  · have hc : U.card = L + 1 := by rw [hAD]; exact hP.card_Pset
    have := card_typeA hA hpd hP hAD T hT
    rw [hc]; nlinarith
  · have hc : U.card = L + 2 := by rw [hU, card_insert_of_notMem hu, hP.card_Pset]
    have := card_typeD hA hpd hP hu hU h1 hL T hT
    rw [hc]; nlinarith

/-- **`|RS A U| ≤ 4|U|²`** for every `U`. -/
theorem card_RS_le (hA : GCM A) (hpd : PosDefZ A) (U : Finset ι) (T : Finset (ι → ℤ)) (hT : ↑T ⊆ RS A U) :
    T.card ≤ 4 * U.card ^ 2 :=
  card_RS_of_conn hA hpd (card_RS_conn hA hpd) U T hT

/-- **Lemma 2.1 (count).** A positive definite symmetric GCM of rank `r` has at most `4r²` positive roots. -/
theorem card_S_le (hA : GCM A) (hpd : PosDefZ A) :
    (S_finite hA hpd).toFinset.card ≤ 4 * Fintype.card ι ^ 2 := by
  have := card_RS_le hA hpd univ (S_finite hA hpd).toFinset (by
    intro v hv; rw [RS_univ]; simpa using hv)
  rwa [card_univ] at this

lemma N_le_sq (hA : GCM A) (hpd : PosDefZ A) (p : ι → ℤ) : N hA hpd p ≤ 4 * Fintype.card ι ^ 2 :=
  (card_filter_le _ _).trans (card_S_le hA hpd)

/-- **Lemma 2.1 (firing bound).** A play on a positive definite symmetric GCM of rank `r` that fires only
positive positions has at most `4r²` firings. -/
theorem play_length_sq (hA : GCM A) (hpd : PosDefZ A) {p : ℕ → ι → ℤ} {j : ℕ → ι} {T : ℕ}
    (hstep : ∀ t < T, p (t + 1) = UGCharge.fire A (p t) (j t))
    (hleg : ∀ t < T, 0 < p t (j t)) : T ≤ 4 * Fintype.card ι ^ 2 := by
  have key : ∀ t ≤ T, N hA hpd (p t) + t = N hA hpd (p 0) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have ih := ih (by omega)
      have := N_fire hA hpd (p t) (hleg t (by omega))
      rw [← hstep t (by omega)] at this
      omega
  have h1 := key T le_rfl
  have h2 := N_le_sq hA hpd (p 0)
  omega

end QuiverMutation.LinN
