import QuiverMutation.PAIndepStair.Battle

/-!
# Ordinal tools for plays

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Background for the play bounds of
A. Kapila (hexagonmath.org 2611.00281v1, §§6.7–6.8, Appendix A), with the **zero-led size**
`nz α = cost (sz α)` as norm (Kapila's `‖α‖` is the size of the unsmoothed normal-form worm; our norm is the
size of the smoothed zero-led word, which is additive on normal sums).

* `oadd ρ ζ` (`ρ + ζ` for normal sums), `sz_oadd` (additivity, unconditional), `NF.oadd`, `oadd_lt`;
* `H_cterm`, `H_oadd` (Kapila Lemma A.8(a): `H_{ρ+ζ} = H_ρ ∘ H_ζ`), `H_mono` (Lemma A.6);
* `limit_decomp` (a limit is `ρ + ω^δ`), `fund_oadd_opow`, `nz_fund_le` (`‖λ[y]‖ ≤ (y+1)‖λ‖`, Kapila Lemma
  6.5(v) for our norm).
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-- The zero-led size norm. -/
def nz (α : CNF) : ℕ := cost (sz α)

/-! ### Normal sums -/

/-- `ρ + ζ` (correct for normal sums: the leading exponent of `ζ` is at most every exponent of `ρ`). -/
def oadd : CNF → CNF → CNF
  | zero, ζ => ζ
  | term e n a, ζ => (cterm e)^[n + 1] (oadd a ζ)

theorem sz_iter_cterm (e X : CNF) : ∀ k, sz ((cterm e)^[k] X) = rp (0 :: lift (sz e)) k ++ sz X
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply', sz_cterm, sz_iter_cterm e X k, rp_succ]; simp

theorem sz_term_rp (e : CNF) (n : ℕ) (a : CNF) : sz (term e n a) = rp (0 :: lift (sz e)) (n + 1) ++ sz a :=
  rfl

/-- **Additivity of the zero-led word.** -/
theorem sz_oadd : ∀ α ζ : CNF, sz (oadd α ζ) = sz α ++ sz ζ
  | zero, ζ => rfl
  | term e n a, ζ => by rw [oadd, sz_iter_cterm, sz_oadd a ζ, sz_term_rp]; simp

theorem nz_oadd (α ζ : CNF) : nz (oadd α ζ) = nz α + nz ζ := by
  simp [nz, sz_oadd]

/-- `ζ` fits after every exponent of `α`. -/
def AllGe : CNF → CNF → Prop
  | zero, _ => True
  | term e _ a, ζ => ExpLe ζ e ∧ AllGe a ζ

theorem AllGe.of_le : ∀ {α ζ ζ' : CNF}, AllGe α ζ → le ζ' ζ → AllGe α ζ'
  | zero, _, _, _, _ => trivial
  | term _ _ a, _, _, ⟨h1, h2⟩, h => ⟨h1.of_le h, AllGe.of_le h2 h⟩

theorem expLe_cterm (e X f : CNF) (h : le e f) : ExpLe (cterm e X) f := by
  cases X with
  | zero => exact h
  | term g k b => simp only [cterm]; split_ifs <;> exact h

theorem iter_cterm_nf {e X : CNF} (he : NF e) (hX : NF X) (hXe : ExpLe X e) :
    ∀ k, NF ((cterm e)^[k] X) ∧ ExpLe ((cterm e)^[k] X) e
  | 0 => ⟨hX, hXe⟩
  | k + 1 => by
      obtain ⟨h1, h2⟩ := iter_cterm_nf he hX hXe k
      rw [Function.iterate_succ_apply']
      exact ⟨he.cterm h1 h2, expLe_cterm e _ e (.inr rfl)⟩

theorem expLe_oadd_term (f : CNF) (k : ℕ) (b ζ e : CNF) (h : le f e) :
    ExpLe (oadd (term f k b) ζ) e := by
  rw [oadd, Function.iterate_succ_apply']; exact expLe_cterm f _ e h

theorem nf_oadd : ∀ {α ζ : CNF}, NF α → NF ζ → AllGe α ζ → NF (oadd α ζ)
  | zero, _, _, hζ, _ => hζ
  | term e n a, ζ, hα, hζ, ⟨h1, h2⟩ => by
      have hX := nf_oadd hα.tail hζ h2
      have hXe : ExpLe (oadd a ζ) e := by
        cases a with
        | zero => exact h1
        | term f k b => exact expLe_oadd_term f k b ζ e (.inl hα.expLt)
      exact (iter_cterm_nf hα.exp hX hXe (n + 1)).1

theorem _root_.PAIndep.CNF.NF.oadd {α ζ : CNF} (hα : NF α) (hζ : NF ζ) (h : AllGe α ζ) : NF (oadd α ζ) :=
  nf_oadd hα hζ h

theorem oadd_lt {ρ ζ ζ' : CNF} (hρ : NF ρ) (hζ : NF ζ) (hζ' : NF ζ') (h : AllGe ρ ζ) (h' : AllGe ρ ζ')
    (hlt : lt ζ' ζ) : lt (oadd ρ ζ') (oadd ρ ζ) := by
  refine lt_of_sz_lt (hρ.oadd hζ' h') (hρ.oadd hζ h) ?_
  rw [sz_oadd, sz_oadd]
  exact List.append_left_lt (sz_lt hζ' hlt)

theorem iter_cterm_term {e a : CNF} (h : ExpLt a e) : ∀ n, (cterm e)^[n + 1] a = term e n a
  | 0 => by
      cases a with
      | zero => rfl
      | term f k b =>
        show cterm e (term f k b) = _
        simp only [cterm]
        rw [if_neg (fun hf => by subst hf; exact lt_irrefl _ h)]
  | n + 1 => by
      rw [Function.iterate_succ_apply', iter_cterm_term h n]
      simp [cterm]

theorem oadd_zero : ∀ α : CNF, NF α → oadd α zero = α
  | zero, _ => rfl
  | term e n a, h => by
      rw [oadd, oadd_zero a h.tail]
      exact iter_cterm_term h.expLt n

/-! ### Hardy functions of normal sums -/

theorem H_cterm {e X : CNF} (he : NF e) (hX : NF X) (hXe : ExpLe X e) (x : ℕ) :
    H ⟨cterm e X, he.cterm hX hXe⟩ x = H ⟨term e 0 zero, .cons he .nil trivial⟩ (H ⟨X, hX⟩ x) := by
  cases X with
  | zero =>
    have : H ⟨zero, hX⟩ x = x := H_zero_eq rfl x
    rw [this]; rfl
  | term f k b =>
    by_cases hf : f = e
    · subst hf
      have h1 : (⟨cterm f (term f k b), he.cterm hX hXe⟩ : E0) = ⟨term f (k + 1) b, .cons he hX.tail hX.expLt⟩ :=
        Subtype.ext (by simp [cterm])
      rw [h1, H_prefix ⟨b, hX.tail⟩ (.cons he hX.tail hX.expLt), H_prefix ⟨b, hX.tail⟩ hX, H_mul he (k + 1),
        H_mul he k]
      exact Function.iterate_succ_apply' _ _ _
    · have hlt : lt f e := by
        rcases hXe with h | h
        · exact h
        · exact absurd h hf
      have h1 : (⟨cterm e (term f k b), he.cterm hX hXe⟩ : E0) = ⟨term e 0 (term f k b), .cons he hX hlt⟩ :=
        Subtype.ext (by simp [cterm, hf])
      rw [h1, H_prefix ⟨term f k b, hX⟩ (.cons he hX hlt)]

theorem H_iter_cterm {e X : CNF} (he : NF e) (hX : NF X) (hXe : ExpLe X e) (x : ℕ) : ∀ k,
    H ⟨(cterm e)^[k] X, (iter_cterm_nf he hX hXe k).1⟩ x =
      (H ⟨term e 0 zero, .cons he .nil trivial⟩)^[k] (H ⟨X, hX⟩ x)
  | 0 => rfl
  | k + 1 => by
      have h := iter_cterm_nf he hX hXe k
      have : (⟨(cterm e)^[k + 1] X, (iter_cterm_nf he hX hXe (k + 1)).1⟩ : E0) =
          ⟨cterm e ((cterm e)^[k] X), he.cterm h.1 h.2⟩ :=
        Subtype.ext (Function.iterate_succ_apply' _ _ _)
      rw [this, H_cterm he h.1 h.2, H_iter_cterm he hX hXe x k, Function.iterate_succ_apply']

/-- **`H_{ρ+ζ} = H_ρ ∘ H_ζ`** for normal sums (Kapila, Lemma A.8(a)). -/
theorem H_oadd : ∀ {ρ ζ : CNF} (hρ : NF ρ) (hζ : NF ζ) (h : AllGe ρ ζ) (x : ℕ),
    H ⟨oadd ρ ζ, hρ.oadd hζ h⟩ x = H ⟨ρ, hρ⟩ (H ⟨ζ, hζ⟩ x)
  | zero, ζ, _, hζ, _, x => by rw [H_zero_eq (α := ⟨zero, _⟩) rfl]; rfl
  | term e n a, ζ, hρ, hζ, ⟨h1, h2⟩, x => by
      have hX := hρ.tail.oadd hζ h2
      have hXe : ExpLe (oadd a ζ) e := by
        cases a with
        | zero => exact h1
        | term f k b => exact expLe_oadd_term f k b ζ e (.inl hρ.expLt)
      have := H_iter_cterm hρ.exp hX hXe x (n + 1)
      simp only [oadd]
      rw [this, H_oadd hρ.tail hζ h2, H_prefix ⟨a, hρ.tail⟩ hρ, H_mul hρ.exp]

/-! ### Monotonicity of Hardy functions (Kapila, Lemma A.6) -/

theorem H_mono_succ : ∀ (α : E0) (x : ℕ), H α x ≤ H α (x + 1) := by
  intro α
  induction α using E0.wf.induction with
  | _ α ih =>
    have reach : ∀ (k : ℕ) (a b : CNF), Reach k a b → ∀ (ha : NF a) (hb : NF b), lt a α.1 →
        H ⟨b, hb⟩ k ≤ H ⟨a, ha⟩ k := by
      intro k a b h
      induction h with
      | refl => intro _ _ _; exact le_rfl
      | @step a b ha0 _ ihr =>
        intro ha hb hlt
        refine (ihr (ha.fund k) hb (lt_trans (CNF.fund_lt ha ha0 k) hlt)).trans ?_
        cases hs : a.isSucc
        · rw [H_limit_eq (α := ⟨a, ha⟩) ha0 hs]; exact le_rfl
        · rw [H_succ_eq (α := ⟨a, ha⟩) ha0 hs]
          have hfe : (⟨fund a k, ha.fund k⟩ : E0) = E0.fund ⟨a, ha⟩ 0 :=
            Subtype.ext (fund_isSucc_indep a hs k 0)
          rw [hfe]
          exact ih _ (show CNF.lt (fund a 0) α.1 from CNF.lt_trans (CNF.fund_lt ha ha0 0) hlt) k
    intro x
    by_cases h0 : α.1 = CNF.zero
    · rw [H_zero_eq h0, H_zero_eq h0]; omega
    · cases hs : α.1.isSucc
      · rw [H_limit_eq h0 hs, H_limit_eq h0 hs]
        refine (ih _ (E0.fund_lt h0 x) x).trans ?_
        exact reach (x + 1) _ _ (fund_reach x α.1 α.2) _ _ (E0.fund_lt h0 (x + 1))
      · rw [H_succ_eq h0 hs, H_succ_eq h0 hs]
        exact ih _ (E0.fund_lt h0 0) (x + 1)

/-- `H_α` is monotone. -/
theorem H_mono (α : E0) {x y : ℕ} (h : x ≤ y) : H α x ≤ H α y :=
  monotone_nat_of_le_succ (H_mono_succ α) h

theorem le_H : ∀ (α : E0) (x : ℕ), x ≤ H α x := by
  intro α
  induction α using E0.wf.induction with
  | _ α ih =>
    intro x
    by_cases h0 : α.1 = CNF.zero
    · rw [H_zero_eq h0]
    · cases hs : α.1.isSucc
      · rw [H_limit_eq h0 hs]; exact ih _ (E0.fund_lt h0 x) x
      · rw [H_succ_eq h0 hs]; exact (Nat.le_succ x).trans (ih _ (E0.fund_lt h0 0) (x + 1))

/-! ### Decomposing limits -/

theorem iter_cterm_same (e b : CNF) : ∀ (k j : ℕ), (cterm e)^[k] (term e j b) = term e (j + k) b
  | 0, j => rfl
  | k + 1, j => by
      rw [Function.iterate_succ_apply', iter_cterm_same e b k j]
      simp [cterm]; omega

theorem oadd_term_lead (f : CNF) (k : ℕ) (b X : CNF) : ∃ n' a', oadd (term f k b) X = term f n' a' := by
  rw [oadd, Function.iterate_succ_apply']
  generalize (cterm f)^[k] (oadd b X) = Y
  cases Y with
  | zero => exact ⟨0, zero, rfl⟩
  | term g j c =>
    simp only [cterm]
    split_ifs with h
    · exact ⟨j + 1, c, rfl⟩
    · exact ⟨0, term g j c, rfl⟩

theorem allGe_cterm {e Y Z : CNF} (hZ : ExpLe Z e) (hY : AllGe Y Z) : AllGe (cterm e Y) Z := by
  cases Y with
  | zero => exact ⟨hZ, trivial⟩
  | term g j c =>
    simp only [cterm]
    split_ifs with h
    · exact ⟨hZ, hY.2⟩
    · exact ⟨hZ, hY⟩

theorem allGe_iter_cterm {e Y Z : CNF} (hZ : ExpLe Z e) (hY : AllGe Y Z) :
    ∀ k, AllGe ((cterm e)^[k] Y) Z
  | 0 => hY
  | k + 1 => by rw [Function.iterate_succ_apply']; exact allGe_cterm hZ (allGe_iter_cterm hZ hY k)

theorem allGe_oadd : ∀ {ρ X Z : CNF}, AllGe ρ Z → AllGe X Z → AllGe (oadd ρ X) Z
  | zero, _, _, _, hX => hX
  | term _ n a, _, _, ⟨h1, h2⟩, hX => allGe_iter_cterm h1 (allGe_oadd h2 hX) (n + 1)

/-- **A limit is `ρ + ω^δ`** with all exponents of `ρ` at least `δ > 0`. -/
theorem limit_decomp : ∀ (lam : CNF), NF lam → lam ≠ zero → isSucc lam = false →
    ∃ ρ δ, NF ρ ∧ NF δ ∧ δ ≠ zero ∧ AllGe ρ (term δ 0 zero) ∧ lam = oadd ρ (term δ 0 zero)
  | zero, _, h, _ => absurd rfl h
  | term e n zero, hl, _, hs => by
      have he : e ≠ zero := by simpa [isSucc] using hs
      cases n with
      | zero => exact ⟨zero, e, .nil, hl.exp, he, trivial, rfl⟩
      | succ m =>
        refine ⟨term e m zero, e, .cons hl.exp .nil trivial, hl.exp, he, ⟨.inr rfl, trivial⟩, ?_⟩
        rw [oadd, oadd, iter_cterm_same, Nat.zero_add]
  | term e n (term f k b), hl, _, hs => by
      rw [isSucc_term_of_ne (by simp)] at hs
      obtain ⟨ρ', δ, hρ', hδ, hδ0, hall, heq⟩ := limit_decomp (term f k b) hl.tail (by simp) hs
      have hlead : ∀ g, le g f → lt g e := fun g hg => lt_of_le_of_lt hg hl.expLt
      have hρe : ExpLt ρ' e := by
        cases ρ' with
        | zero => trivial
        | term g j c =>
          obtain ⟨n', a', h'⟩ := oadd_term_lead g j c (term δ 0 zero)
          rw [h'] at heq
          simp only [term.injEq] at heq
          exact heq.1 ▸ hl.expLt
      have hδe : ExpLe (term δ 0 zero) e := by
        cases ρ' with
        | zero =>
          simp only [oadd, term.injEq] at heq
          exact .inl (heq.1 ▸ hl.expLt)
        | term g j c => exact .inl (lt_of_le_of_lt hall.1 hρe)
      refine ⟨term e n ρ', δ, .cons hl.exp hρ' hρe, hδ, hδ0, ⟨hδe, hall⟩, ?_⟩
      rw [oadd, ← heq, iter_cterm_term hl.expLt]

/-- `fund` commutes with the prefix of a decomposition. -/
theorem fund_oadd_opow : ∀ {ρ : CNF} {δ : CNF}, NF ρ → NF δ → δ ≠ zero → AllGe ρ (term δ 0 zero) → ∀ y,
    fund (oadd ρ (term δ 0 zero)) y = oadd ρ (fund (term δ 0 zero) y)
  | zero, _, _, _, _, _, _ => rfl
  | term e n a, δ, hρ, hδ, hδ0, ⟨h1, h2⟩, y => by
      by_cases hmerge : a = zero ∧ e = δ
      · obtain ⟨rfl, rfl⟩ := hmerge
        have hwe : ExpLt (wfun e y) e := by
          cases e with
          | zero => exact absurd rfl hδ0
          | term f p b =>
            simp only [wfun]
            split_ifs
            · exact CNF.fund_lt hρ.exp hδ0 y
            · exact CNF.fund_lt hρ.exp hδ0 y
        rw [oadd, oadd, oadd, iter_cterm_same, fund_opow_zero]
        rw [show fund (term e (0 + (n + 1)) zero) y = term e n (wfun e y) by
          rw [Nat.zero_add]; exact fund_opow_succ e n y]
        rw [show oadd zero (wfun e y) = wfun e y from rfl, iter_cterm_term hwe]
      · have hX0 : oadd a (term δ 0 zero) ≠ zero := by
          cases a with
          | zero => simp [oadd]
          | term g j c => obtain ⟨n', a', h'⟩ := oadd_term_lead g j c (term δ 0 zero); rw [h']; simp
        have hXe : ExpLt (oadd a (term δ 0 zero)) e := by
          cases a with
          | zero =>
            rcases h1 with h | h
            · exact h
            · exact absurd ⟨rfl, h.symm⟩ hmerge
          | term g j c =>
            obtain ⟨n', a', h'⟩ := oadd_term_lead g j c (term δ 0 zero)
            rw [h']; exact hρ.expLt
        have hYe : ExpLt (oadd a (fund (term δ 0 zero) y)) e := by
          cases a with
          | zero =>
            simp only [oadd]
            rw [fund_opow_zero]
            have hlt : lt (fund δ y) e := by
              rcases h1 with h | h
              · exact CNF.lt_trans (CNF.fund_lt hδ hδ0 y) h
              · exact h ▸ CNF.fund_lt hδ hδ0 y
            cases δ with
            | zero => exact absurd rfl hδ0
            | term f p b => simp only [wfun]; split_ifs <;> exact hlt
          | term g j c =>
            obtain ⟨n', a', h'⟩ := oadd_term_lead g j c (fund (term δ 0 zero) y)
            rw [h']; exact hρ.expLt
        rw [oadd, oadd, iter_cterm_term hXe, iter_cterm_term hYe, fund_term_of_ne hX0,
          fund_oadd_opow hρ.tail hδ hδ0 h2 y]

end PAIndepStair
