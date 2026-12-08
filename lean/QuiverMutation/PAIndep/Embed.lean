import QuiverMutation.PAIndep.Bound

/-!
# Embedding PA into the infinitary calculus

`docs/formalization-survey/mira2/BLUEPRINT.md`, §4 file 7.

`embed`: for every theorem `p` of PA there are `α < ε₀`, a cut rank `r` and a threshold `k₀` such that for all
parameters `k ≥ k₀` and all assignments `ρ` with values `≤ k`, `⊢^α_{r,k} tr p ρ`. Modus ponens becomes a cut,
generalisation an `ω`-rule; quantifier-free axioms are true, hence derivable; instantiation `∀x p → p(t)` uses
`bump` to raise the parameter above the value of `t`; induction is an `ω`-rule whose `n`-th premise is a chain
of `n` cuts-free steps at heights `ω·n + j`. Overall structure as in Mira-Cult/math (`CutElim/PAEmbed.lean`);
the code is ours.
-/

namespace PAIndep

open IF E0

/-! ### Step helpers with finite heights -/

namespace Der

variable {r : ℕ}

theorem up {j j' k : ℕ} {Γ : List IF} (d : Der r (ofNat j) k Γ) (h : j ≤ j') : Der r (ofNat j') k Γ :=
  d.weakenOrd (by rcases Nat.lt_or_ge j j' with h' | h'
                  · exact (ofNat_lt_ofNat.2 h').le
                  · rw [show j = j' by omega])

theorem or' {A B : IF} {j k : ℕ} {Γ : List IF} (hm : IF.or A B ∈ Γ) (hj : j ≤ k)
    (d : Der r (ofNat j) k (A :: B :: Γ)) : Der r (ofNat (j + 1)) k Γ :=
  .or hm (ofNat_lt_succ j) (by simpa using hj) d

theorem and' {A B : IF} {j k : ℕ} {Γ : List IF} (hm : IF.and A B ∈ Γ) (hj : j ≤ k)
    (d1 : Der r (ofNat j) k (A :: Γ)) (d2 : Der r (ofNat j) k (B :: Γ)) : Der r (ofNat (j + 1)) k Γ :=
  .and hm (ofNat_lt_succ j) (by simpa using hj) (ofNat_lt_succ j) (by simpa using hj) d1 d2

theorem ex' {f : ℕ → IF} {m j k : ℕ} {Γ : List IF} (hm : IF.ex f ∈ Γ) (hmk : m ≤ k) (hj : j ≤ k)
    (d : Der r (ofNat j) k (f m :: Γ)) : Der r (ofNat (j + 1)) k Γ :=
  .ex hm hmk (ofNat_lt_succ j) (by simpa using hj) d

theorem id' {A : IF} {d j k : ℕ} {Γ : List IF} (hA : RankLe d A) (h1 : A ∈ Γ) (h2 : A.neg ∈ Γ)
    (hj : 2 * d ≤ j) (hk : j ≤ k) : Der r (ofNat j) k Γ :=
  ((identity d hA (by omega) h1 h2).mono (Nat.zero_le r) le_rfl le_rfl (List.Subset.refl _)).up hj

end Der

/-! ### Quantifier-free formulas -/

namespace IF

/-- Quantifier-free infinitary formulas. -/
def QF : IF → Prop
  | lit _ => True
  | and A B => QF A ∧ QF B
  | or A B => QF A ∧ QF B
  | all _ => False
  | ex _ => False

/-- Depth of a quantifier-free formula. -/
def qd : IF → ℕ
  | lit _ => 0
  | and A B => max (qd A) (qd B) + 1
  | or A B => max (qd A) (qd B) + 1
  | all _ => 0
  | ex _ => 0

theorem QF.neg : ∀ {A : IF}, QF A → QF A.neg
  | lit _, _ => trivial
  | and _ _, h => ⟨QF.neg h.1, QF.neg h.2⟩
  | or _ _, h => ⟨QF.neg h.1, QF.neg h.2⟩
  | all _, h => h.elim
  | ex _, h => h.elim

theorem qd_neg : ∀ A : IF, qd A.neg = qd A
  | lit _ => rfl
  | and A B => by simp [neg, qd, qd_neg A, qd_neg B]
  | or A B => by simp [neg, qd, qd_neg A, qd_neg B]
  | all _ => rfl
  | ex _ => rfl

/-- True quantifier-free formulas are derivable cut-free. -/
theorem der_true_qf : ∀ (A : IF), QF A → T A → ∀ {r k : ℕ} {Γ : List IF}, A ∈ Γ → qd A ≤ k →
    Der r (ofNat (qd A)) k Γ
  | lit b, _, hT, _, _, _, hm, _ => by
      have : b = true := hT
      subst this; exact .ax hm
  | and A B, hQ, hT, r, k, Γ, hm, hk => by
      have hk' : max (qd A) (qd B) ≤ k := by simp only [qd] at hk; omega
      exact Der.and' hm hk'
        ((der_true_qf A hQ.1 hT.1 List.mem_cons_self (by omega)).up (le_max_left _ _))
        ((der_true_qf B hQ.2 hT.2 List.mem_cons_self (by omega)).up (le_max_right _ _))
  | or A B, hQ, hT, r, k, Γ, hm, hk => by
      have hk' : max (qd A) (qd B) ≤ k := by simp only [qd] at hk; omega
      refine Der.or' hm hk' ?_
      rcases hT with hT | hT
      · exact (der_true_qf A hQ.1 hT List.mem_cons_self (by omega)).up (le_max_left _ _)
      · exact (der_true_qf B hQ.2 hT (List.mem_cons_of_mem _ List.mem_cons_self) (by omega)).up
          (le_max_right _ _)
  | all _, hQ, _, _, _, _, _, _ => hQ.elim
  | ex _, hQ, _, _, _, _, _, _ => hQ.elim

end IF

/-- Quantifier-free PA formulas. -/
def Fm.QF : Fm → Prop
  | .eq _ _ => True
  | .lt _ _ => True
  | .imp p q => p.QF ∧ q.QF
  | .neg p => p.QF
  | .all _ _ => False

theorem qf_tr : ∀ {p : Fm}, p.QF → ∀ ρ, (tr p ρ).QF ∧ (tr p ρ).qd ≤ p.depth
  | .eq _ _, _, _ => ⟨trivial, le_rfl⟩
  | .lt _ _, _, _ => ⟨trivial, le_rfl⟩
  | .imp p q, h, ρ => by
      obtain ⟨h1, h2⟩ := qf_tr h.1 ρ
      obtain ⟨h3, h4⟩ := qf_tr h.2 ρ
      refine ⟨⟨h1.neg, h3⟩, ?_⟩
      simp only [tr, qd, qd_neg, Fm.depth]; omega
  | .neg p, h, ρ => by
      obtain ⟨h1, h2⟩ := qf_tr (p := p) h ρ
      exact ⟨h1.neg, by simp only [tr, qd_neg, Fm.depth]; exact h2⟩
  | .all _ _, h, _ => h.elim

/-! ### The embedding statement -/

/-- `p` embeds: a uniform family of infinitary derivations of its closed instances. -/
def Emb (p : Fm) : Prop :=
  ∃ (α : E0) (r k₀ : ℕ), 3 ≤ k₀ ∧ N α ≤ k₀ ∧
    ∀ k, k₀ ≤ k → ∀ ρ : ℕ → ℕ, (∀ v, ρ v ≤ k) → Der r α k [tr p ρ]

/-- Embedding with a finite height `j`. -/
theorem emb_of_fin {p : Fm} (j k₀ : ℕ) (hj : j ≤ k₀)
    (h : ∀ k, k₀ ≤ k → ∀ ρ : ℕ → ℕ, (∀ v, ρ v ≤ k) → Der 0 (ofNat j) k [tr p ρ]) : Emb p :=
  ⟨ofNat j, 0, k₀ + 3, by omega, by simp; omega, fun k hk ρ hρ => h k (by omega) ρ hρ⟩

theorem emb_qf {p : Fm} (hq : p.QF) (hT : ∀ ρ, p.sat ρ) : Emb p :=
  emb_of_fin p.depth p.depth le_rfl fun k hk ρ _ =>
    (IF.der_true_qf _ (qf_tr hq ρ).1 ((T_tr p ρ).2 (hT ρ)) List.mem_cons_self
      ((qf_tr hq ρ).2.trans hk)).up (qf_tr hq ρ).2

theorem emb_mp {p q : Fm} (h1 : Emb (.imp p q)) (h2 : Emb p) : Emb q := by
  obtain ⟨α₁, r₁, k₁, hk₁, hn₁, d₁⟩ := h1
  obtain ⟨α₂, r₂, k₂, hk₂, hn₂, d₂⟩ := h2
  refine ⟨succ (max α₁ α₂), max (max r₁ r₂) (p.depth + 1), max k₁ k₂ + 1, by omega, ?_, ?_⟩
  · exact (N_succ_le _).trans (by have := N_max_le (k := max k₁ k₂) (hn₁.trans (le_max_left _ _))
                                      (hn₂.trans (le_max_right _ _)); omega)
  · intro k hk ρ hρ
    have e₁ := (d₁ k (by omega) ρ hρ).inv_or (A := (tr p ρ).neg) (B := tr q ρ) (Γ := [])
      (by simp [tr])
    have e₂ := d₂ k (by omega) ρ hρ
    have hN : N (max α₁ α₂) ≤ k := N_max_le (hn₁.trans (by omega)) (hn₂.trans (by omega))
    refine .cut (r' := p.depth) (by omega) (rankLe_tr p ρ) (lt_succ _) hN (lt_succ _) hN ?_ ?_
    · exact e₂.mono (by omega) (le_max_right _ _) le_rfl (by simp)
    · exact e₁.mono (by omega) (le_max_left _ _) le_rfl (by subs)

theorem emb_gen {p : Fm} (x : ℕ) (h : Emb p) : Emb (.all x p) := by
  obtain ⟨α, r, k₀, hk₀, hn, d⟩ := h
  refine ⟨succ α, r, k₀ + 1, by omega, (N_succ_le α).trans (by omega), fun k hk ρ hρ => ?_⟩
  refine .all (f := fun v => tr p (Function.update ρ x v)) (β := fun _ => α) (by simp [tr])
    (fun _ => lt_succ α) (fun n => hn.trans ((by omega : k₀ ≤ k).trans (le_max_left _ _))) fun n => ?_
  refine (d (max k n) ((by omega : k₀ ≤ k).trans (le_max_left _ _)) (Function.update ρ x n)
    fun v => ?_).weakenCtx (by simp)
  by_cases hv : v = x
  · subst hv; simp
  · rw [Function.update_of_ne hv]; exact (hρ v).trans (le_max_left _ _)

/-! ### Propositional axioms -/

open Der in
theorem emb_ax1 (p q : Fm) : Emb (.imp p (.imp q p)) := by
  refine emb_of_fin (2 * max p.depth q.depth + 2) _ le_rfl fun k hk ρ _ => ?_
  have hP : RankLe (max p.depth q.depth) (tr p ρ) := (rankLe_tr p ρ).mono (le_max_left _ _)
  exact or' List.mem_cons_self (by omega)
    (or' (mem1 List.mem_cons_self) (by omega) (id' hP (by simp) (by simp) le_rfl (by omega)))

open Der in
theorem emb_ax2 (p q t : Fm) : Emb (.imp (.imp p (.imp q t)) (.imp (.imp p q) (.imp p t))) := by
  let d := max p.depth (max q.depth t.depth)
  refine emb_of_fin (2 * d + 6) _ le_rfl fun k hk ρ _ => ?_
  have hP : RankLe d (tr p ρ).neg := ((rankLe_tr p ρ).mono (le_max_left _ _)).neg
  have hQ : RankLe d (tr q ρ).neg :=
    ((rankLe_tr q ρ).mono ((le_max_left _ _).trans (le_max_right _ _))).neg
  have hT : RankLe d (tr t ρ) := (rankLe_tr t ρ).mono ((le_max_right _ _).trans (le_max_right _ _))
  refine or' (j := 2 * d + 5) List.mem_cons_self (by omega) ?_
  refine or' (j := 2 * d + 4) (mem1 List.mem_cons_self) (by omega) ?_
  refine or' (j := 2 * d + 3) (mem1 List.mem_cons_self) (by omega) ?_
  refine and' (j := 2 * d + 2) (mem2 (mem2 List.mem_cons_self)) (by omega) ?_ ?_
  · exact id' hP (by simp) (by simp) (by omega) (by omega)
  · refine and' (j := 2 * d + 1) List.mem_cons_self (by omega) ?_ ?_
    · refine and' (j := 2 * d) (mem2 (mem2 List.mem_cons_self)) (by omega) ?_ ?_
      · exact id' hP (by simp) (by simp) le_rfl (by omega)
      · exact id' hQ (by simp) (by simp) le_rfl (by omega)
    · exact id' hT (by simp) (by simp) (by omega) (by omega)

open Der in
theorem emb_ax3 (p q : Fm) : Emb (.imp (.imp (.neg p) (.neg q)) (.imp q p)) := by
  let d := max p.depth q.depth
  refine emb_of_fin (2 * d + 3) _ le_rfl fun k hk ρ _ => ?_
  have hP : RankLe d (tr p ρ) := (rankLe_tr p ρ).mono (le_max_left _ _)
  have hQ : RankLe d (tr q ρ) := (rankLe_tr q ρ).mono (le_max_right _ _)
  refine or' (j := 2 * d + 2) List.mem_cons_self (by omega) ?_
  refine or' (j := 2 * d + 1) (mem1 List.mem_cons_self) (by omega) ?_
  refine and' (j := 2 * d) (mem2 List.mem_cons_self) (by omega) ?_ ?_
  · exact id' hP (by simp [tr]) (by simp [tr]) le_rfl (by omega)
  · exact id' hQ (by simp [tr]) (by simp [tr]) le_rfl (by omega)

/-! ### Quantifier axioms -/

open Der in
theorem emb_allDist (x : ℕ) (p q : Fm) :
    Emb (.imp (.all x (.imp p q)) (.imp (.all x p) (.all x q))) := by
  let d := max p.depth q.depth
  refine emb_of_fin (2 * d + 6) _ le_rfl fun k hk ρ _ => ?_
  have hP : ∀ v, RankLe d (tr p (Function.update ρ x v)).neg :=
    fun v => ((rankLe_tr p _).mono (le_max_left _ _)).neg
  have hQ : ∀ v, RankLe d (tr q (Function.update ρ x v)) := fun v => (rankLe_tr q _).mono (le_max_right _ _)
  refine or' (j := 2 * d + 5) List.mem_cons_self (by omega) ?_
  refine or' (j := 2 * d + 4) (mem1 List.mem_cons_self) (by omega) ?_
  refine .all (β := fun _ => ofNat (2 * d + 3)) (mem1 List.mem_cons_self)
    (fun _ => ofNat_lt_succ _) (fun n => by simp; omega) fun n => ?_
  have hk' : 2 * d + 6 ≤ max k n := hk.trans (le_max_left _ _)
  refine ex' (m := n) (mem1 (mem2 List.mem_cons_self)) (le_max_right _ _) (by omega) ?_
  refine and' (j := 2 * d + 1) List.mem_cons_self (by omega) ?_ ?_
  · refine ex' (m := n) (mem1 (mem2 List.mem_cons_self)) (le_max_right _ _) (by omega) ?_
    exact id' (hP n) (by simp) (by simp) le_rfl (by omega)
  · exact id' (hQ n) (by simp) (by simp) (by omega) (by omega)

open Der in
theorem emb_allVac (x : ℕ) (p : Fm) (hx : x ∉ p.freeVars) : Emb (.imp p (.all x p)) := by
  refine emb_of_fin (2 * p.depth + 2) _ le_rfl fun k hk ρ _ => ?_
  refine or' (j := 2 * p.depth + 1) List.mem_cons_self (by omega) ?_
  refine .all (β := fun _ => ofNat (2 * p.depth)) (mem1 List.mem_cons_self)
    (fun _ => ofNat_lt_succ _) (fun n => by simp; omega) fun n => ?_
  simp only [tr_update_of_not_mem hx]
  exact id' (rankLe_tr p ρ) (by simp) (by simp) le_rfl (by omega)

/-- Iterated `stepParam`. -/
def iterSP : ℕ → ℕ → ℕ
  | 0, k => k
  | D + 1, k => stepParam (iterSP D k)

theorem le_iterSP (k : ℕ) : ∀ D, k ≤ iterSP D k
  | 0 => le_rfl
  | D + 1 => (le_iterSP k D).trans (le_stepParam _)

theorem iterSP_mono (k : ℕ) {D D' : ℕ} (h : D ≤ D') : iterSP D k ≤ iterSP D' k := by
  induction D' with
  | zero => rw [Nat.le_zero.1 h]
  | succ D' ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | h'
    · exact (ih (Nat.lt_succ_iff.1 h')).trans (le_stepParam _)
    · rw [h']

/-- Depth of a term. -/
def tdepth : Tm → ℕ
  | .var _ => 0
  | .zero => 0
  | .succ t => tdepth t + 1
  | .add t u => max (tdepth t) (tdepth u) + 1
  | .mul t u => max (tdepth t) (tdepth u) + 1

theorem val_le_iterSP {k : ℕ} (hk : 1 ≤ k) {ρ : ℕ → ℕ} (hρ : ∀ v, ρ v ≤ k) :
    ∀ t : Tm, t.val ρ ≤ iterSP (tdepth t) k
  | .var i => hρ i
  | .zero => Nat.zero_le _
  | .succ t => by
      have h := val_le_iterSP hk hρ t
      have h1 := (le_iterSP k (tdepth t))
      simp only [Tm.val_succ, tdepth, iterSP, stepParam]; nlinarith
  | .add t u => by
      have h1 := (val_le_iterSP hk hρ t).trans (iterSP_mono k (le_max_left (tdepth t) (tdepth u)))
      have h2 := (val_le_iterSP hk hρ u).trans (iterSP_mono k (le_max_right (tdepth t) (tdepth u)))
      simp only [Tm.val_add, tdepth, iterSP, stepParam]; nlinarith
  | .mul t u => by
      have h1 := (val_le_iterSP hk hρ t).trans (iterSP_mono k (le_max_left (tdepth t) (tdepth u)))
      have h2 := (val_le_iterSP hk hρ u).trans (iterSP_mono k (le_max_right (tdepth t) (tdepth u)))
      simp only [Tm.val_mul, tdepth, iterSP, stepParam]
      have := Nat.mul_le_mul h1 h2
      nlinarith

theorem Der.bumpIter {r : ℕ} {Γ : List IF} {k : ℕ} (hk : 1 ≤ k) :
    ∀ (D j : ℕ), 1 ≤ j → j + D ≤ k → Der r (ofNat j) (iterSP D k) Γ → Der r (ofNat (j + D)) k Γ
  | 0, j, _, _, d => d
  | D + 1, j, hj, hjk, d => by
      have hb : Der r (ofNat (j + 1)) (iterSP D k) Γ :=
        .bump (hk.trans (le_iterSP k D)) (show (0 : E0) < ofNat j from ofNat_lt_ofNat.2 hj)
          (ofNat_lt_succ j) (by simp; exact (by omega : j ≤ k).trans (le_iterSP k D)) d
      have := Der.bumpIter hk D (j + 1) (by omega) (by omega) hb
      rwa [show j + 1 + D = j + (D + 1) by omega] at this

theorem emb_allInst (x : ℕ) (t : Tm) (p : Fm) (hs : p.Substitutable x t) :
    Emb (.imp (.all x p) (p.subst x t)) := by
  refine emb_of_fin (2 * p.depth + 1 + tdepth t + 1) _ le_rfl fun k hk ρ hρ => ?_
  have hk1 : 1 ≤ k := by omega
  have hhk : 2 * p.depth ≤ k := by omega
  refine Der.or' (j := 2 * p.depth + 1 + tdepth t) (k := k) List.mem_cons_self (by omega) ?_
  refine Der.bumpIter hk1 (tdepth t) (2 * p.depth + 1) (by omega)
    (by omega : 2 * p.depth + 1 + tdepth t ≤ k) ?_
  have hm := val_le_iterSP hk1 hρ t
  refine Der.ex' (m := t.val ρ) List.mem_cons_self hm (hhk.trans (le_iterSP k _)) ?_
  exact Der.id' (rankLe_tr p (Function.update ρ x (t.val ρ))) (by simp [tr_subst x t p hs]) (by simp)
    le_rfl (hhk.trans (le_iterSP k _))

/-! ### Equality -/

theorem emb_eqLeib (x : ℕ) (t u : Tm) (p : Fm) (ht : p.Substitutable x t) (hu : p.Substitutable x u) :
    Emb (.imp (.eq t u) (.imp (p.subst x t) (p.subst x u))) := by
  refine emb_of_fin (2 * p.depth + 2) _ le_rfl fun k hk ρ _ => ?_
  refine Der.or' (j := 2 * p.depth + 1) List.mem_cons_self (by omega) ?_
  by_cases heq : t.val ρ = u.val ρ
  · refine Der.or' (j := 2 * p.depth) (Der.mem1 List.mem_cons_self) (by omega) ?_
    rw [tr_subst x t p ht, tr_subst x u p hu, heq]
    exact Der.id' (rankLe_tr p (Function.update ρ x (u.val ρ))) (by simp) (by simp) le_rfl (by omega)
  · exact Der.ax (by simp [tr, neg, heq])

/-! ### Induction -/

namespace E0

theorem ofNat_lt_opow_one (j : ℕ) : ofNat j < opow (ofNat 1) := by
  cases j with
  | zero => exact opow_pos _
  | succ j => exact Or.inl trivial

theorem ofNat_lt_opow_two (j : ℕ) : ofNat j < opow (ofNat 2) :=
  (ofNat_lt_opow_one j).trans (opow_lt_opow (ofNat_lt_ofNat.2 (by omega)))

/-- `ω·n + j`. -/
def gH : ℕ → ℕ → E0
  | 0, j => ofNat j
  | n + 1, j => oterm (ofNat 1) n (ofNat j) (ofNat_lt_opow_one j)

theorem gH_lt_succ : ∀ n j, gH n j < gH n (j + 1)
  | 0, j => ofNat_lt_ofNat.2 (Nat.lt_succ_self j)
  | n + 1, j => oterm_lt_oterm_right _ n (ofNat_lt_opow_one j) (ofNat_lt_opow_one (j + 1))
      (ofNat_lt_ofNat.2 (Nat.lt_succ_self j))

theorem gH_lt_next : ∀ n j j', gH n j < gH (n + 1) j'
  | 0, j, j' => lt_of_lt_of_le (ofNat_lt_opow_one j) (opow_le_oterm _ _ _ (ofNat_lt_opow_one j'))
  | n + 1, j, j' => oterm_lt_oterm_coeff _ _ _ (ofNat_lt_opow_one j) (ofNat_lt_opow_one j')
      (Nat.lt_succ_self n)

theorem N_gH : ∀ n j, N (gH n j) ≤ max n j
  | 0, j => by simp [gH]
  | n + 1, j => by simp only [gH, N_oterm, N_ofNat]; omega

theorem gH_lt_omega2 : ∀ n j, gH n j < opow (ofNat 2)
  | 0, j => ofNat_lt_opow_two j
  | n + 1, j => oterm_lt_opow (ofNat_lt_ofNat.2 (by omega)) _ _ (ofNat_lt_opow_one j)

theorem ofNat_le_gH : ∀ n j, ofNat j ≤ gH n j
  | 0, _ => le_rfl
  | n + 1, j => (ofNat_lt_opow_one j).le.trans (opow_le_oterm _ _ _ (ofNat_lt_opow_one j))

/-- `ω² + j`. -/
def w2 (j : ℕ) : E0 := oterm (ofNat 2) 0 (ofNat j) (ofNat_lt_opow_two j)

theorem N_w2 (j : ℕ) : N (w2 j) = max 1 (max 2 j) := by simp [w2, N_oterm]

theorem opow_lt_w2_one : opow (ofNat 2) < w2 1 := Or.inr ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩

theorem w2_lt_succ (j : ℕ) : w2 j < w2 (j + 1) :=
  oterm_lt_oterm_right _ 0 (ofNat_lt_opow_two j) (ofNat_lt_opow_two (j + 1))
    (ofNat_lt_ofNat.2 (Nat.lt_succ_self j))

end E0

theorem tr_ind (x : ℕ) (p : Fm) (ρ : ℕ → ℕ) :
    tr (inductionAx x p) ρ =
      IF.or (tr p (Function.update ρ x 0)).neg
        (IF.or (IF.ex fun v => (IF.or (tr p (Function.update ρ x v)).neg
            (tr p (Function.update ρ x (v + 1)))).neg)
          (IF.all fun v => tr p (Function.update ρ x v))) := by
  have h0 : tr (p.subst x .zero) ρ = tr p (Function.update ρ x 0) := by
    rw [tr_subst x _ p (Fm.substitutable_of_vars_nil x rfl p)]; rfl
  have hs : ∀ v, tr (p.subst x (.succ (.var x))) (Function.update ρ x v) =
      tr p (Function.update ρ x (v + 1)) := by
    intro v; rw [tr_subst x _ p (Fm.substitutable_succ_var x p)]; simp
  simp only [inductionAx, tr, h0, hs, neg]

/-- The `n`-th premise of the induction `ω`-rule. -/
theorem ind_chain (P : ℕ → IF) (d : ℕ) (hP : ∀ v, RankLe d (P v)) :
    ∀ (n k : ℕ) (Γ : List IF), (P 0).neg ∈ Γ →
      IF.ex (fun v => (IF.or (P v).neg (P (v + 1))).neg) ∈ Γ → n ≤ k → 2 * d + 2 ≤ k →
      Der 0 (gH n (2 * d)) k (P n :: Γ)
  | 0, k, Γ, h0, _, _, hk => Der.id' (hP 0) List.mem_cons_self (Der.mem1 h0) le_rfl (by omega)
  | n + 1, k, Γ, h0, hE, hn, hk => by
      refine .ex (m := n) (Der.mem1 hE) (by omega) (gH_lt_next n (2 * d + 1) (2 * d))
        ((N_gH n _).trans (by omega)) ?_
      refine .and (A := (P n).neg.neg) (B := (P (n + 1)).neg) List.mem_cons_self
        (gH_lt_succ n (2 * d)) ((N_gH n _).trans (by omega)) (gH_lt_succ n (2 * d))
        ((N_gH n _).trans (by omega)) ?_ ?_
      · rw [neg_neg]
        exact ind_chain P d hP n k _ (Der.mem2 h0) (Der.mem2 hE) (by omega) hk
      · exact (Der.id' (hP (n + 1)) (Der.mem2 List.mem_cons_self) List.mem_cons_self le_rfl
          (by omega)).weakenOrd (ofNat_le_gH n _)

theorem emb_ind (x : ℕ) (p : Fm) : Emb (inductionAx x p) := by
  refine ⟨w2 2, 0, 2 * p.depth + 3, by omega, by rw [N_w2]; omega, fun k hk ρ _ => ?_⟩
  rw [tr_ind]
  have hP : ∀ v, RankLe p.depth (tr p (Function.update ρ x v)) := fun v => rankLe_tr p _
  refine .or List.mem_cons_self (w2_lt_succ 1) (by rw [N_w2]; omega) ?_
  refine .or (Der.mem1 List.mem_cons_self) opow_lt_w2_one (by rw [N_opow, N_ofNat]; omega) ?_
  refine .all (β := fun n => gH n (2 * p.depth)) (Der.mem1 List.mem_cons_self)
    (fun n => gH_lt_omega2 n _) (fun n => (N_gH n _).trans (by omega)) fun n => ?_
  exact ind_chain _ p.depth hP n (max k n) _ (Der.mem2 List.mem_cons_self) List.mem_cons_self
    (le_max_right _ _) ((by omega : 2 * p.depth + 2 ≤ k).trans (le_max_left _ _))

/-! ### The embedding theorem -/

/-- **Embedding**: every theorem of PA has uniform infinitary derivations of its closed instances. -/
theorem embed {p : Fm} (h : Derives p) : Emb p := by
  induction h with
  | mp _ _ ih1 ih2 => exact emb_mp ih1 ih2
  | gen x _ ih => exact emb_gen x ih
  | ax1 p q => exact emb_ax1 p q
  | ax2 p q r => exact emb_ax2 p q r
  | ax3 p q => exact emb_ax3 p q
  | allDist x p q => exact emb_allDist x p q
  | allVac x p hx => exact emb_allVac x p hx
  | allInst x t p hs => exact emb_allInst x t p hs
  | eqRefl t => exact emb_qf trivial (Derives.eqRefl t).sound
  | eqLeib x t u p ht hu => exact emb_eqLeib x t u p ht hu
  | succNeZero t => exact emb_qf trivial (Derives.succNeZero t).sound
  | succInj t u => exact emb_qf ⟨trivial, trivial⟩ (Derives.succInj t u).sound
  | addZero t => exact emb_qf trivial (Derives.addZero t).sound
  | addSucc t u => exact emb_qf trivial (Derives.addSucc t u).sound
  | mulZero t => exact emb_qf trivial (Derives.mulZero t).sound
  | mulSucc t u => exact emb_qf trivial (Derives.mulSucc t u).sound
  | ltZero t => exact emb_qf trivial (Derives.ltZero t).sound
  | ltSucc t u => exact emb_qf (by simp [Fm.QF, Fm.iff, Fm.and, Fm.or]) (Derives.ltSucc t u).sound
  | ind x p => exact emb_ind x p

/-- **`Π₂` witness bounding for PA**: if `PA ⊢ ∀x₀ ∃x₁ φ` with `φ` Σ₁, then there are `α < ε₀` and `K` such
that for every `n ≥ K` some witness `y ≤ F α n` satisfies `φ(n, y)`. -/
theorem pi2_bound {φ : Fm} (hφ : Sigma1 φ) (hd : Derives (.all 0 (.ex 1 φ))) :
    ∃ (α : E0) (K : ℕ), ∀ n, K ≤ n → ∃ y, y ≤ F α n ∧
      φ.sat (Function.update (Function.update (fun _ => 0) 0 n) 1 y) := by
  obtain ⟨α₀, r, k₀, hk₀, -, d⟩ := embed hd
  refine ⟨iterOpow r α₀, k₀, fun n hn => ?_⟩
  have d1 := d n hn (fun _ => 0) (fun _ => Nat.zero_le _)
  have d2 := Der.cutElim r d1 (by omega)
  have d3 := d2.inv_all (f := fun v => tr (Fm.ex 1 φ) (Function.update (fun _ => 0) 0 v)) (Γ := [])
    (fun a ha => ha) n
  rw [max_self] at d3
  have hsig : Sig n (tr (Fm.ex 1 φ) (Function.update (fun _ => 0) 0 n)) := by
    refine sig_tr (Sigma1.ex 1 hφ) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · rw [Function.update_of_ne hv]; exact Nat.zero_le _
  obtain ⟨X, hX, hXe⟩ := d3.bounding (by omega) (by
    intro X hX
    rcases List.mem_singleton.1 hX with rfl
    exact hsig)
  rcases List.mem_singleton.1 hX with rfl
  obtain ⟨y, hy, hye⟩ := hXe
  refine ⟨y, hy, (T_tr φ _).1 ?_⟩
  have := hye.T
  simpa [tr] using this

end PAIndep
