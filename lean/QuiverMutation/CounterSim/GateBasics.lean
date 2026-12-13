import QuiverMutation.CounterSim.Construction

/-!
# Basic facts about the construction (support for Lemmas 3, 5 and 9)

* `lsites`, `gateList`, `sum_gate`: the 23 sites of a gate as a list, and sums over them.
* `eps_tog`, `chi_tog_*`, `tau_tog`, `rho_tog`: how one firing changes the sign products.
* `lam_cases`, `abs_dsp_le`, `abs_ell_le`: coefficients `λ ∈ {-1,0,1}`, `|d_t| ≤ 1`, `|ℓ(d_t)| ≤ 2`.
* `abs_Egg`: `|E_{(i,x),(j,y)}| = L_{ij}(x,y)` for distinct gates; `abs_sgnR`.
-/

namespace CounterSim

open QuiverMutation Tang Matrix

variable {m s : ℕ}

/-! ### Gate sites as a list -/

/-- All local sites, as an explicit list. -/
instance instDecEqLSite : DecidableEq LSite := instDecidableEqSum

/-- All local sites, as an explicit list. -/
def lsites : List LSite :=
  (List.finRange 3).flatMap (fun g => (List.finRange 4).map (fun p => Sum.inl (g, p))) ++
    (List.finRange 11).map Sum.inr

lemma lsites_nodup : lsites.Nodup := by decide

lemma mem_lsites (x : LSite) : x ∈ lsites := by
  rcases x with ⟨g, p⟩ | k <;> simp [lsites]

/-- The sites of gate `i`, as a list. -/
def gateList (i : Gate (Br s)) : List (Site m s) := lsites.map (fun x => Sum.inl (i, x))

lemma gateList_nodup (i : Gate (Br s)) : (gateList (m := m) i).Nodup :=
  lsites_nodup.map (fun x y h => by simpa using h)

lemma mem_gateList {i : Gate (Br s)} {b : Site m s} :
    b ∈ (gateList i).toFinset ↔ ∃ x, b = Sum.inl (i, x) := by
  simp only [List.mem_toFinset, gateList, List.mem_map]
  constructor
  · rintro ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩; exact ⟨x, mem_lsites x, rfl⟩

lemma sum_gate (i : Gate (Br s)) (F : Site m s → ℤ) :
    ∑ a ∈ (gateList i).toFinset, F a = ∑ x : LSite, F (Sum.inl (i, x)) := by
  have : (gateList (m := m) i).toFinset =
      Finset.univ.map ⟨fun x : LSite => (Sum.inl (i, x) : Site m s), fun x y h => by simpa using h⟩ := by
    ext b; rw [mem_gateList]; simp [eq_comm]
  rw [this, Finset.sum_map]; rfl

/-! ### Sign products after one firing -/

section Tog
variable {β : Type*} [DecidableEq β]

lemma pow_card_filter_tog (N : Finset (Gate β)) (i : Gate β) (P : Gate β → Prop) [DecidablePred P] :
    (-1 : ℤ) ^ ((tog N i).filter P).card =
      if P i then -(-1) ^ (N.filter P).card else (-1) ^ (N.filter P).card := by
  unfold tog
  split_ifs with hN hP hP
  · rw [Finset.filter_erase]
    have hm : i ∈ N.filter P := Finset.mem_filter.2 ⟨hN, hP⟩
    rw [Finset.card_erase_of_mem hm]
    have h1 : 1 ≤ (N.filter P).card := Finset.card_pos.2 ⟨i, hm⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le h1
    rw [hc, Nat.add_sub_cancel_left, pow_add]; ring
  · rw [Finset.filter_erase, Finset.erase_eq_of_notMem (fun h => hP (Finset.mem_filter.1 h).2)]
  · rw [Finset.filter_insert, if_pos hP, Finset.card_insert_of_notMem
      (fun h => hN (Finset.mem_filter.1 h).1), pow_succ]; ring
  · rw [Finset.filter_insert, if_neg hP]

lemma eps_tog (N : Finset (Gate β)) (i : Gate β) : eps (tog N i) = -eps N := by
  have := pow_card_filter_tog N i (fun _ => True)
  simp only [Finset.filter_true, if_true] at this
  exact this

lemma tau_tog (N : Finset (Gate β)) (i j : Gate β) :
    tau (tog N i) j = if i.2 = j.2 then -tau N j else tau N j :=
  pow_card_filter_tog N i (fun k => k.2 = j.2)

lemma rho_tog (N : Finset (Gate β)) (i j : Gate β) :
    rho (tog N i) j = if i.1 = j.1 then -rho N j else rho N j :=
  pow_card_filter_tog N i (fun k => k.1 = j.1)

lemma chi_tog_self (N : Finset (Gate β)) (i : Gate β) : chi (tog N i) i = -chi N i := by
  unfold chi tog; split_ifs <;> simp_all

lemma chi_tog_ne (N : Finset (Gate β)) {i j : Gate β} (h : j ≠ i) : chi (tog N i) j = chi N j := by
  unfold chi tog; split_ifs <;> simp_all

lemma mem_tog_iff (N : Finset (Gate β)) (i j : Gate β) :
    j ∈ tog N i ↔ (j = i ∧ i ∉ N) ∨ (j ≠ i ∧ j ∈ N) := by
  unfold tog; split_ifs with h <;> simp [Finset.mem_erase] <;> tauto

omit [DecidableEq β] in
lemma tau_congr (N : Finset (Gate β)) {i j : Gate β} (h : i.2 = j.2) : tau N i = tau N j := by
  unfold tau; rw [h]

lemma rho_congr (N : Finset (Gate β)) {i j : Gate β} (h : i.1 = j.1) : rho N i = rho N j := by
  unfold rho; rw [h]

lemma neg_one_pow_cases (n : ℕ) : (-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1 := eps_neg_one_pow n

lemma chi_cases (N : Finset (Gate β)) (i : Gate β) : chi N i = 1 ∨ chi N i = -1 := by
  unfold chi; split_ifs <;> simp

omit [DecidableEq β] in
lemma eps_cases (N : Finset (Gate β)) : eps N = 1 ∨ eps N = -1 := neg_one_pow_cases _

/-- Legality kills the large term of the phase update: `χ_i − τ_i + 2(ρ_i − ε) = 0`. -/
lemma legal_h (N : Finset (Gate β)) {i : Gate β} (h : Legal N i) :
    chi N i - tau N i + 2 * rho N i - 2 * eps N = 0 := by
  obtain ⟨h1, h2⟩ := h; rw [h1, h2]; ring

end Tog

/-! ### Coefficient bounds -/

variable (M : Machine m s)

lemma lam_cases (r : Br s) (g : Fin 3) : M.lam r g = -1 ∨ M.lam r g = 0 ∨ M.lam r g = 1 := by
  unfold Machine.lam
  cases M.brD r with
  | none => simp
  | some d =>
    rcases d with ⟨k, a, b, n⟩
    fin_cases g <;> cases k <;> simp [BrD.lam]

lemma abs_dsp_le (t : Br s) (c : Coord m s) : |M.dsp t c| ≤ 1 := by
  unfold Machine.dsp
  cases hd : M.brD t with
  | none => simp
  | some d =>
    have hab := M.brD_ab hd
    simp only [BrD.disp]
    have hδ : d.delta = 1 ∨ d.delta = -1 ∨ d.delta = 0 := by
      unfold BrD.delta; cases d.kind <;> simp
    rcases c with i | p
    · simp only [reduceCtorEq, if_false, sub_zero, zero_add]
      split_ifs <;> rcases hδ with h | h | h <;> rw [h] <;> simp
    · simp only [Sum.inr.injEq, reduceCtorEq, if_false, mul_zero, add_zero]
      by_cases h1 : p = d.b
      · subst h1; simp [Ne.symm hab]
      · by_cases h2 : p = d.a <;> simp [h1, h2, hab]

lemma abs_ell_le (r : Br s) (g : Fin 3) (w : Coord m s → ℤ) (hw : ∀ c, |w c| ≤ 1) :
    |M.ell r g w| ≤ 2 := by
  unfold Machine.ell
  cases M.brD r with
  | none => simp
  | some d =>
    have ha := abs_le.1 (hw (.inr d.a))
    have hb := abs_le.1 (hw (.inr d.b))
    have hn := abs_le.1 (hw (.inl d.n))
    rcases d with ⟨k, a, b, n⟩
    fin_cases g <;> cases k <;> simp [BrD.ell] <;> rw [abs_le] <;> constructor <;>
      linarith [ha.1, ha.2, hb.1, hb.2, hn.1, hn.2]

lemma abs_bco_le (r : Br s) (g : Fin 3) (t : Br s) : |bco M r g t| ≤ 2 :=
  abs_ell_le M r g _ (abs_dsp_le M t)

lemma sign_cases (b : ℤ) : b.sign = -1 ∨ b.sign = 0 ∨ b.sign = 1 := by
  rcases lt_trichotomy b 0 with h | rfl | h
  · left; exact Int.sign_eq_neg_one_of_neg h
  · right; left; rfl
  · right; right; exact Int.sign_eq_one_of_pos h

lemma sub_sign_cases {b : ℤ} (hb : |b| ≤ 2) : b - b.sign = -1 ∨ b - b.sign = 0 ∨ b - b.sign = 1 := by
  rw [abs_le] at hb
  rcases lt_trichotomy b 0 with h | rfl | h
  · rw [Int.sign_eq_neg_one_of_neg h]; omega
  · simp
  · rw [Int.sign_eq_one_of_pos h]; omega

/-! ### Magnitudes and signs -/

lemma abs_sgnC (i j : Gate (Br s)) (x y : LSite) : |sgnC M i j x y| = 1 := by
  rcases x with ⟨g, p⟩ | k <;> rcases y with ⟨g', q⟩ | k'
  · simp only [sgnC]
    split_ifs
    · rfl
    · exact abs_Umat _ _ (lam_cases M _ _) (sign_cases _) p q
    · exact abs_Umat _ _ (lam_cases M _ _) (sub_sign_cases (abs_bco_le M _ _ _)) p q
    · rfl
  · simp only [sgnC, alt]; split_ifs <;> rfl
  · simp only [sgnC, alt]; split_ifs <;> rfl
  · rfl

lemma Lmag_pos (i j : Gate (Br s)) (x y : LSite) : 0 < Lmag i j x y := by
  unfold Lmag
  have h1 := hl_pos x
  have h2 := hl_pos y
  have h3 := abs_le.1 (abs_Rl_le (decide (i.2 = j.2)) (decide (i.1 = j.1)) x y)
  have : 1 ≤ hl x * hl y := by nlinarith
  unfold H; nlinarith

lemma Lmag_symm (i j : Gate (Br s)) (x y : LSite) : Lmag j i y x = Lmag i j x y := by
  unfold Lmag
  rw [Rl_symm]
  have e1 : decide (j.2 = i.2) = decide (i.2 = j.2) := by simp [eq_comm]
  have e2 : decide (j.1 = i.1) = decide (i.1 = j.1) := by simp [eq_comm]
  rw [e1, e2]; ring

/-- `|E_{(i,x),(j,y)}| = L_{ij}(x,y)` for distinct gates. -/
lemma abs_Egg {i j : Gate (Br s)} (hij : i ≠ j) (x y : LSite) : |Egg M i j x y| = Lmag i j x y := by
  unfold Egg
  rw [if_neg hij]
  split_ifs
  · rw [abs_mul, abs_sgnC, one_mul, abs_of_pos (Lmag_pos i j x y)]
  · rw [abs_neg, abs_mul, abs_sgnC, one_mul, Lmag_symm, abs_of_pos (Lmag_pos i j x y)]

lemma abs_sgnR (i : Gate (Br s)) (x : LSite) (a : Coord m s) : |sgnR M i x a| = 1 := by
  rcases x with ⟨g, p⟩ | k
  · simp only [sgnR]
    split_ifs with h
    · have hd := abs_dsp_le M i.1 a
      have hne := h.2.2
      rw [abs_mul, abs_neg]
      have : |M.dsp i.1 a| = 1 := by
        rw [abs_le] at hd; rcases abs_cases (M.dsp i.1 a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      rw [this, one_mul]; unfold wv; split_ifs <;> rfl
    · rfl
  · rfl

lemma Esite_gate_self (i : Gate (Br s)) (x y : LSite) :
    Esite M (Sum.inl (i, x)) (Sum.inl (i, y)) = 0 := by
  simp [Esite, Egg]

end CounterSim
