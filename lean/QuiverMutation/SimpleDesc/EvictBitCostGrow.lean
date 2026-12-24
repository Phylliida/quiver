import QuiverMutation.SimpleDesc.EvictBitCostVal

/-!
# Local eviction with bit costs: growth vectors, witness sets, pruning, entrant scans

Operand bounds of the instrumented LEVICT4d pieces, on **every** input, by local growth (no invariant of the run is
needed): with adjacency lists of length `≤ La` and `M = ‖G‖₁`,
* a worklist increment raises `‖b‖₁` by `1` and `‖g‖₁` by `≤ (2La + 1)M`; an insertion (`insG`) raises `‖b‖₁` by
  `≤ dB n = 1 + wfuel n` and `‖g‖₁` by `≤ dG n La M Bb` while `‖b‖₁ ≤ Bb`;
* a growth test (`growTB`) or a witness computation (`witRB`, rounds restart from `0`, `≤ 2n` insertions per round)
  has every operand bound `≤ xGr n La M`;
* pruning keeps `‖β‖₁ + (M+1)‖R‖₁ + Σ len` and every `len` non-increasing (`Dat.evict`), so `pruneCB` is bounded by
  `xPr c D`; the entrant scans and `bfsB` read fixed data.
-/

namespace QuiverMutation.SimpleDesc.Evict

open Matrix Finset Phase

variable {n : ℕ}

/-! ### ℓ¹ lemmas -/

lemma opX_mono {a b : ℕ} (h : a ≤ b) : opX a ≤ opX b :=
  Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by omega) 4)

lemma nrmZ_update (v : Vec n) (l : Fin n) (a : ℤ) :
    nrmZ (Function.update v l a) + (v l).natAbs = nrmZ v + a.natAbs := by
  unfold nrmZ
  rw [← Finset.add_sum_erase _ _ (mem_univ l), ← Finset.add_sum_erase _ (fun i => (v i).natAbs) (mem_univ l)]
  simp only [Function.update_self]
  have : ∑ x ∈ univ.erase l, (Function.update v l a x).natAbs = ∑ x ∈ univ.erase l, (v x).natAbs :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [this]; ring

lemma nrmZ_update_le (v : Vec n) (l : Fin n) (a : ℤ) : nrmZ (Function.update v l a) ≤ nrmZ v + a.natAbs := by
  have := nrmZ_update v l a; omega

lemma nrmZ_add_le (u v : Vec n) : nrmZ (u + v) ≤ nrmZ u + nrmZ v := by
  unfold nrmZ; rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

lemma nrmZ_zero : nrmZ (0 : Vec n) = 0 := by simp [nrmZ]

lemma natAbs_le_nrmZ (v : Vec n) (l : Fin n) : (v l).natAbs ≤ nrmZ v :=
  Finset.single_le_sum (f := fun i => (v i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ l)

lemma natAbs_le_nrmM (G : Mat n) (a b : Fin n) : (G a b).natAbs ≤ nrmM G :=
  le_trans (Finset.single_le_sum (f := fun j => (G a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ b))
    (Finset.single_le_sum (f := fun i => ∑ j, (G i j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ a))

lemma nrmZ_add_ev (b : Vec n) (l : Fin n) : nrmZ (b + ev l) ≤ nrmZ b + 1 := by
  have e : b + ev l = Function.update b l (b l + 1) := by
    funext i; by_cases h : i = l
    · subst h; simp [ev]
    · simp [ev, Pi.single_apply, h, Function.update_of_ne h]
  rw [e]
  have h1 := nrmZ_update b l (b l + 1)
  have h2 : (b l + 1).natAbs ≤ (b l).natAbs + 1 := by
    have := Int.natAbs_add_le (b l) 1; simpa using this
  omega

lemma nrmZ_le_sub (v g : Vec n) : nrmZ v ≤ nrmZ g + nrmZ (v - g) := by
  have := nrmZ_add_le g (v - g); simp only [add_sub_cancel] at this; exact this

lemma gAdd_sub_le (G : Mat n) (P : Finset (Fin n)) (l : Fin n) :
    ∀ (ls : List (Fin n)) (g : Vec n), nrmZ (gAdd G P l g ls - g) ≤ ls.length * nrmM G
  | [], g => by simp [gAdd, nrmZ]
  | m :: ms, g => by
    simp only [gAdd, List.length_cons]
    rw [add_one_mul]
    by_cases hm : m ∈ P
    · rw [if_pos hm]
      have h1 := gAdd_sub_le G P l ms (Function.update g m (g m + G m l))
      have e0 : Function.update g m (g m + G m l) - g = Function.update (0 : Vec n) m (G m l) := by
        funext i; by_cases hi : i = m
        · subst hi; simp
        · simp [Function.update_of_ne hi]
      have h2 : nrmZ (Function.update g m (g m + G m l) - g) ≤ nrmM G := by
        rw [e0]; have := nrmZ_update (0 : Vec n) m (G m l)
        rw [nrmZ_zero] at this; simp only [Pi.zero_apply, Int.natAbs_zero, add_zero, zero_add] at this
        have := natAbs_le_nrmM G m l; omega
      have e : gAdd G P l (Function.update g m (g m + G m l)) ms - g =
          (gAdd G P l (Function.update g m (g m + G m l)) ms - Function.update g m (g m + G m l)) +
            (Function.update g m (g m + G m l) - g) := by abel
      rw [e]
      have h3 := nrmZ_add_le (gAdd G P l (Function.update g m (g m + G m l)) ms -
        Function.update g m (g m + G m l)) (Function.update g m (g m + G m l) - g)
      omega
    · rw [if_neg hm]
      have h1 := gAdd_sub_le G P l ms g
      omega

lemma dotAdj_le (G : Mat n) (P : Finset (Fin n)) (j : Fin n) (b : Vec n) :
    ∀ ls : List (Fin n), (dotAdj G P j b ls).natAbs ≤ ls.length * (nrmM G * nrmZ b)
  | [] => by simp [dotAdj]
  | m :: ms => by
    simp only [dotAdj, List.length_cons]
    have ih := dotAdj_le G P j b ms
    have h1 : (if m ∈ P then G j m * b m else 0).natAbs ≤ nrmM G * nrmZ b := by
      split_ifs
      · rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (natAbs_le_nrmM G j m) (natAbs_le_nrmZ b m)
      · simp
    have := Int.natAbs_add_le (if m ∈ P then G j m * b m else 0) (dotAdj G P j b ms)
    rw [add_one_mul]; omega

/-! ### Worklist growth -/

section Grow

variable (G : Mat n) (adj : Fin n → List (Fin n)) (La : ℕ)

/-- Increment of `‖g‖₁` per worklist increment. -/
def kW : ℕ := (2 * La + 1) * nrmM G

/-- Increment of `‖b‖₁` per insertion. -/
def dB (n : ℕ) : ℕ := 1 + wfuel n

/-- Increment of `‖g‖₁` per insertion (while `‖b‖₁ ≤ Bb`). -/
def dG (Bb : ℕ) : ℕ := La * nrmM G + La * (nrmM G * Bb) + nrmM G + wfuel n * kW G La

lemma wloop_g_le (hadj : ∀ l, (adj l).length ≤ La) (P : Finset (Fin n)) (l : Fin n) (g : Vec n) :
    nrmZ (Function.update (gAdd G P l g (adj l)) l (g l + G l l)) ≤ nrmZ g + kW G La := by
  have h2 := gAdd_sub_le G P l (adj l) g
  set v := gAdd G P l g (adj l)
  have h1 := nrmZ_update v l (g l + G l l)
  have h3 := nrmZ_le_sub v g
  have h4 : (g l + G l l).natAbs ≤ (v l).natAbs + ((v - g) l).natAbs + (G l l).natAbs := by
    have e : g l + G l l = v l - (v - g) l + G l l := by simp
    rw [e]
    have := Int.natAbs_add_le (v l - (v - g) l) (G l l)
    have := Int.natAbs_sub_le (v l) ((v - g) l)
    omega
  have h5 := natAbs_le_nrmZ (v - g) l
  have h6 := natAbs_le_nrmM G l l
  have h7 : (adj l).length * nrmM G ≤ La * nrmM G := Nat.mul_le_mul_right _ (hadj l)
  have e : kW G La = La * nrmM G + La * nrmM G + nrmM G := by unfold kW; ring
  rw [e]; omega

theorem wloopB_bnd (hadj : ∀ l, (adj l).length ≤ La) (P : Finset (Fin n)) {Bb Bg : ℕ} :
    ∀ (f : ℕ) (wl : List (Fin n)) (b g : Vec n), nrmZ b + f ≤ Bb → nrmZ g + f * kW G La ≤ Bg →
      (wloopB G adj P f wl b g).mx ≤ opX (n + nrmM G + Bb + Bg) ∧
      ∀ b' g', (wloopB G adj P f wl b g).val = .ok b' g' → nrmZ b' ≤ nrmZ b + f ∧ nrmZ g' ≤ nrmZ g + f * kW G La
  | 0, _, _, _, _, _ => ⟨Nat.zero_le _, fun _ _ h => by simp [wloopB] at h⟩
  | _ + 1, [], b, g, _, _ => ⟨Nat.zero_le _, fun b' g' h => by
      simp only [wloopB, BC.val_pure, WO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; omega⟩
  | f + 1, l :: wl, b, g, hb, hg => by
    rw [add_one_mul] at hg
    have hX : xG G b g ≤ opX (n + nrmM G + Bb + Bg) := opX_mono (by omega)
    simp only [wloopB, BC.mx_bind, BC.val_bind, mx_btick, val_btick]
    by_cases h1 : l ∈ P ∧ g l < 0
    · simp only [if_pos h1]
      by_cases h2 : b l = 6
      · simp only [if_pos h2, BC.mx_pure, BC.val_pure]
        exact ⟨max_le hX (Nat.zero_le _), fun _ _ h => by simp at h⟩
      · simp only [if_neg h2, BC.mx_bind, BC.val_bind, mx_btick, val_btick]
        have hb1 := nrmZ_add_ev b l
        have hg1 := wloop_g_le G adj La hadj P l g
        obtain ⟨m1, v1⟩ := wloopB_bnd hadj P f (adj l ++ l :: wl) (b + ev l)
          (Function.update (gAdd G P l g (adj l)) l (g l + G l l)) (Bb := Bb) (Bg := Bg) (by omega) (by omega)
        refine ⟨max_le hX (max_le hX m1), fun b' g' h => ?_⟩
        obtain ⟨e1, e2⟩ := v1 b' g' h
        rw [add_one_mul]; constructor <;> omega
    · simp only [if_neg h1]
      obtain ⟨m1, v1⟩ := wloopB_bnd hadj P f wl b g (Bb := Bb) (Bg := Bg) (by omega) (by omega)
      refine ⟨max_le hX m1, fun b' g' h => ?_⟩
      obtain ⟨e1, e2⟩ := v1 b' g' h
      rw [add_one_mul]; constructor <;> omega

theorem insGB_bnd (hadj : ∀ l, (adj l).length ≤ La) (P : Finset (Fin n)) (j : Fin n) {Bb Bg : ℕ} (b g : Vec n)
    (hb : nrmZ b + dB n ≤ Bb) (hg : nrmZ g + dG G La Bb ≤ Bg) :
    (insGB G adj P j b g).mx ≤ opX (n + nrmM G + Bb + Bg) ∧
      ∀ b' g', (insGB G adj P j b g).val = .ok b' g' → nrmZ b' ≤ nrmZ b + dB n ∧ nrmZ g' ≤ nrmZ g + dG G La Bb := by
  unfold dB at hb ⊢
  unfold dG at hg ⊢
  have hX : xG G b g ≤ opX (n + nrmM G + Bb + Bg) := opX_mono (by omega)
  have hb1 : nrmZ (Function.update b j 1) ≤ nrmZ b + 1 := by
    have := nrmZ_update b j 1
    have h1 : (1 : ℤ).natAbs = 1 := rfl
    omega
  have hbB : nrmZ b ≤ Bb := by omega
  have hg1 : nrmZ (Function.update (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j)) ≤
      nrmZ g + (La * nrmM G + La * (nrmM G * Bb) + nrmM G) := by
    have h1 := nrmZ_update_le (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j)
    have h2 := gAdd_sub_le G P j (adj j) g
    have h3 := nrmZ_le_sub (gAdd G P j g (adj j)) g
    have h4 := Int.natAbs_add_le (dotAdj G P j b (adj j)) (G j j)
    have h5 := dotAdj_le G P j b (adj j)
    have h6 := natAbs_le_nrmM G j j
    have h7 : (adj j).length * nrmM G ≤ La * nrmM G := Nat.mul_le_mul_right _ (hadj j)
    have h8 : (adj j).length * (nrmM G * nrmZ b) ≤ La * (nrmM G * Bb) :=
      Nat.mul_le_mul (hadj j) (Nat.mul_le_mul_left _ hbB)
    omega
  obtain ⟨m1, v1⟩ := wloopB_bnd G adj La hadj (insert j P) (wfuel n) (j :: adj j) (Function.update b j 1)
    (Function.update (gAdd G P j g (adj j)) j (dotAdj G P j b (adj j) + G j j)) (Bb := Bb) (Bg := Bg)
    (by omega) (by omega)
  simp only [insGB, BC.mx_bind, BC.val_bind, mx_btick, val_btick]
  refine ⟨max_le hX m1, fun b' g' h => ?_⟩
  obtain ⟨e1, e2⟩ := v1 b' g' h
  constructor <;> omega

theorem insLB_bnd (hadj : ∀ l, (adj l).length ≤ La) {Bb Bg : ℕ} :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), nrmZ b + ls.length * dB n ≤ Bb →
      nrmZ g + ls.length * dG G La Bb ≤ Bg →
      (insLB G adj ls P b g).mx ≤ opX (n + nrmM G + Bb + Bg) ∧
      ∀ b' g', (insLB G adj ls P b g).val = .ok b' g' →
        nrmZ b' ≤ nrmZ b + ls.length * dB n ∧ nrmZ g' ≤ nrmZ g + ls.length * dG G La Bb
  | [], _, b, g, _, _ => ⟨Nat.zero_le _, fun b' g' h => by
      simp only [insLB, BC.val_pure, WO.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp⟩
  | j :: ls, P, b, g, hb, hg => by
    simp only [List.length_cons, add_one_mul] at hb hg ⊢
    obtain ⟨m1, v1⟩ := insGB_bnd G adj La hadj P j b g (Bb := Bb) (Bg := Bg) (by omega) (by omega)
    simp only [insLB, BC.mx_bind, BC.val_bind]
    rcases hr : (insGB G adj P j b g).val with ⟨b1, g1⟩ | _ | _
    · obtain ⟨e1, e2⟩ := v1 b1 g1 hr
      obtain ⟨m2, v2⟩ := insLB_bnd hadj ls (insert j P) b1 g1 (Bb := Bb) (Bg := Bg) (by omega) (by omega)
      refine ⟨max_le m1 m2, fun b' g' h => ?_⟩
      obtain ⟨f1, f2⟩ := v2 b' g' h
      constructor <;> omega
    · exact ⟨max_le m1 (Nat.zero_le _), fun _ _ h => by simp at h⟩
    · exact ⟨max_le m1 (Nat.zero_le _), fun _ _ h => by simp at h⟩

theorem tdInsB_bnd (hadj : ∀ l, (adj l).length ≤ La) {Bb Bg : ℕ} :
    ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n), nrmZ b + ls.length * dB n ≤ Bb →
      nrmZ g + ls.length * dG G La Bb ≤ Bg →
      (tdInsB G adj ls P b g).mx ≤ opX (n + nrmM G + Bb + Bg) ∧
      ∀ b' g', (tdInsB G adj ls P b g).val = .all b' g' →
        nrmZ b' ≤ nrmZ b + ls.length * dB n ∧ nrmZ g' ≤ nrmZ g + ls.length * dG G La Bb
  | [], _, b, g, _, _ => ⟨Nat.zero_le _, fun b' g' h => by
      simp only [tdInsB, BC.val_pure, TD.all.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp⟩
  | l :: ls, P, b, g, hb, hg => by
    simp only [List.length_cons, add_one_mul] at hb hg ⊢
    obtain ⟨m1, v1⟩ := tdInsB_bnd hadj ls P b g (Bb := Bb) (Bg := Bg) (by omega) (by omega)
    simp only [tdInsB, BC.mx_bind, BC.val_bind]
    rcases hr : (tdInsB G adj ls P b g).val with ⟨k, rs⟩ | ⟨b1, g1⟩ | _
    · exact ⟨max_le m1 (Nat.zero_le _), fun _ _ h => by simp at h⟩
    · obtain ⟨e1, e2⟩ := v1 b1 g1 hr
      obtain ⟨m2, v2⟩ := insGB_bnd G adj La hadj (P ∪ ls.toFinset) l b1 g1 (Bb := Bb) (Bg := Bg)
        (by omega) (by omega)
      simp only [BC.mx_bind, BC.val_bind]
      rcases hq : (insGB G adj (P ∪ ls.toFinset) l b1 g1).val with ⟨b2, g2⟩ | _ | _
      · obtain ⟨f1, f2⟩ := v2 b2 g2 hq
        refine ⟨max_le m1 (max_le m2 (Nat.zero_le _)), fun b' g' h => ?_⟩
        simp only [BC.val_pure, TD.all.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        constructor <;> omega
      · exact ⟨max_le m1 (max_le m2 (Nat.zero_le _)), fun _ _ h => by simp at h⟩
      · exact ⟨max_le m1 (max_le m2 (Nat.zero_le _)), fun _ _ h => by simp at h⟩
    · exact ⟨max_le m1 (Nat.zero_le _), fun _ _ h => by simp at h⟩

lemma tdInsB_stop_len : ∀ (ls : List (Fin n)) (P : Finset (Fin n)) (b g : Vec n) (k : Fin n) (rs : List (Fin n)),
    (tdInsB G adj ls P b g).val = .stop k rs → rs.length < ls.length
  | [], _, _, _, _, _, h => by simp [tdInsB] at h
  | l :: ls, P, b, g, k, rs, h => by
    simp only [tdInsB, BC.val_bind] at h
    rcases hr : (tdInsB G adj ls P b g).val with ⟨k', rs'⟩ | ⟨b1, g1⟩ | _ <;> rw [hr] at h
    · simp only [BC.val_pure, TD.stop.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := tdInsB_stop_len ls P b g k' rs' hr; simp; omega
    · simp only [BC.val_bind] at h
      rcases hq : (insGB G adj (P ∪ ls.toFinset) l b1 g1).val with _ | _ | _ <;> rw [hq] at h <;>
        simp only [BC.val_pure, TD.stop.injEq, reduceCtorEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp
    · simp at h

/-- Bound on `‖b‖₁` in a growth computation (`≤ 2n` insertions from `0`). -/
def gBb (n : ℕ) : ℕ := 2 * n * dB n

/-- Bound on `‖g‖₁` in a growth computation. -/
def gBg : ℕ := 2 * n * dG G La (gBb n)

/-- **Operand bound of growth tests and witness computations.** -/
def xGr : ℕ := opX (2 * n + nrmM G + gBb n + gBg G La)

lemma toL_length_le (B : Finset (Fin n)) : (toL B).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

lemma gBb_eq : gBb n = n * dB n + n * dB n := by unfold gBb; ring

lemma gBg_eq : gBg G La = n * dG G La (gBb n) + n * dG G La (gBb n) := by unfold gBg; ring

theorem witRB_bnd (hadj : ∀ l, (adj l).length ≤ La) :
    ∀ (f : ℕ) (B : Finset (Fin n)) (rest : List (Fin n)), rest.length ≤ n → (witRB G adj f B rest).mx ≤ xGr G La
  | 0, _, _, _ => Nat.zero_le _
  | f + 1, B, rest, hr => by
    have hL := toL_length_le B
    have e1 := gBb_eq (n := n)
    have e2 := gBg_eq G La
    have h1 : (toL B).length * dB n ≤ n * dB n := Nat.mul_le_mul_right _ hL
    have h2 : (toL B).length * dG G La (gBb n) ≤ n * dG G La (gBb n) := Nat.mul_le_mul_right _ hL
    have h3 : rest.length * dB n ≤ n * dB n := Nat.mul_le_mul_right _ hr
    have h4 : rest.length * dG G La (gBb n) ≤ n * dG G La (gBb n) := Nat.mul_le_mul_right _ hr
    have hX : opX (n + rest.length) ≤ xGr G La := opX_mono (by unfold gBb gBg at *; omega)
    obtain ⟨m1, v1⟩ := insLB_bnd G adj La hadj (Bb := gBb n) (Bg := gBg G La) (toL B) ∅ 0 0
      (by rw [nrmZ_zero]; omega) (by rw [nrmZ_zero]; omega)
    have m1' : (insLB G adj (toL B) ∅ 0 0).mx ≤ xGr G La := le_trans m1 (opX_mono (by omega))
    simp only [witRB, BC.mx_bind, mx_btick]
    refine max_le hX (max_le m1' ?_)
    rcases hr0 : (insLB G adj (toL B) ∅ 0 0).val with ⟨bB, gB⟩ | _ | _
    · obtain ⟨e3, e4⟩ := v1 bB gB hr0
      rw [nrmZ_zero] at e3 e4
      obtain ⟨m2, -⟩ := tdInsB_bnd G adj La hadj (Bb := gBb n) (Bg := gBg G La) rest B bB gB
        (by omega) (by omega)
      simp only [BC.mx_bind, BC.val_bind]
      refine max_le (le_trans m2 (opX_mono (by omega))) ?_
      rcases ht : (tdInsB G adj rest B bB gB).val with ⟨k, rs⟩ | _ | _
      · have := tdInsB_stop_len G adj rest B bB gB k rs ht
        exact witRB_bnd hadj f (insert k B) rs (by omega)
      · exact Nat.zero_le _
      · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact Nat.zero_le _

end Grow

theorem growTB_bnd (c : Ctx n) (adj : Fin n → List (Fin n)) (La : ℕ) (hadj : ∀ l, (adj l).length ≤ La)
    (P : Finset (Fin n)) :
    (growTB c adj P).mx ≤ xGr c.G La ∧ ∀ b g, (growTB c adj P).val = .ok b g → nrmZ g ≤ gBg c.G La := by
  have hL := toL_length_le P
  have e1 := gBb_eq (n := n)
  have e2 := gBg_eq c.G La
  have h1 : (toL P).length * dB n ≤ n * dB n := Nat.mul_le_mul_right _ hL
  have h2 : (toL P).length * dG c.G La (gBb n) ≤ n * dG c.G La (gBb n) := Nat.mul_le_mul_right _ hL
  obtain ⟨m1, v1⟩ := insLB_bnd c.G adj La hadj (Bb := gBb n) (Bg := gBg c.G La) (toL P) ∅ 0 0
    (by rw [nrmZ_zero]; omega) (by rw [nrmZ_zero]; omega)
  refine ⟨le_trans m1 (opX_mono (by omega)), fun b g h => ?_⟩
  obtain ⟨-, e4⟩ := v1 b g h
  rw [nrmZ_zero] at e4; omega

end QuiverMutation.SimpleDesc.Evict
