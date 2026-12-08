import QuiverMutation.PAIndepStair.PlayNorm

/-!
# Plays: budgeted descents

`docs/formalization-survey/mira2/STAIR-BLUEPRINT.md` §2; agent MIRA2S. Our formalization of A. Kapila
(hexagonmath.org 2611.00281v1), §6.6 Definition 6.13 (plays, König-free as an inductive predicate),
§6.7 Lemma 6.17 (moves) and Lemma 6.18 (finite exponents), for the zero-led size norm `nz`.

A play from `(α, t)` is a strictly decreasing sequence of normal forms `α = δ_0 > δ_1 > … > δ_L = 0` with
`nz δ_i ≤ t + i`; `Play α t T` says that such a play ends at time `T = t + L`, and `PlayGe α t X` says that
some play from `(α, t)` ends at a time `≥ X` (Kapila's `E(α, t) ≥ X`).
-/

namespace PAIndepStair

open PAIndep PAIndep.CNF PAIndep.E0

/-- A play from `(α, t)` ending at time `T`. -/
inductive Play : CNF → ℕ → ℕ → Prop
  | done (t : ℕ) : Play zero t t
  | step {α β : CNF} {t T : ℕ} : NF β → nz α ≤ t → lt β α → Play β (t + 1) T → Play α t T

/-- Some play from `(α, t)` ends at a time `≥ X` (Kapila's `E(α,t) ≥ X`). -/
def PlayGe (α : CNF) (t X : ℕ) : Prop := ∃ T, X ≤ T ∧ Play α t T

theorem playGe_zero {t X : ℕ} (h : X ≤ t) : PlayGe zero t X := ⟨t, h, .done t⟩

theorem PlayGe.mono {α : CNF} {t X X' : ℕ} (h : PlayGe α t X) (hX : X' ≤ X) : PlayGe α t X' := by
  obtain ⟨T, hT, p⟩ := h; exact ⟨T, hX.trans hT, p⟩

/-- **Move** (Kapila, Lemma 6.17(a)). -/
theorem playGe_move {α β : CNF} {t X : ℕ} (hβ : NF β) (hα : nz α ≤ t) (hlt : lt β α)
    (h : PlayGe β (t + 1) X) : PlayGe α t X := by
  obtain ⟨T, hT, p⟩ := h; exact ⟨T, hT, .step hβ hα hlt p⟩

theorem Play.more_time {α : CNF} {t T : ℕ} (p : Play α t T) : ∀ t', t ≤ t' → Play α t' (T + (t' - t)) := by
  induction p with
  | done t => intro t' _; rw [show t + (t' - t) = t' by omega]; exact .done t'
  | step hβ hα hlt _ ih =>
    intro t' ht
    have := ih (t' + 1) (by omega)
    rw [Nat.add_sub_add_right] at this
    exact .step hβ (hα.trans ht) hlt this

/-- **More time** (Kapila, Lemma 6.17(b)). -/
theorem PlayGe.time {α : CNF} {t t' X : ℕ} (h : PlayGe α t X) (ht : t ≤ t') : PlayGe α t' X := by
  obtain ⟨T, hT, p⟩ := h; exact ⟨_, hT.trans (Nat.le_add_right _ _), p.more_time t' ht⟩

/-- **Tail** (Kapila, Lemma 6.17(c)): `E(γ + d, t) ≥ E(γ, t + d)`. -/
theorem playGe_tail (a : E0) : ∀ (d t X : ℕ), nz a.1 + d ≤ t → PlayGe a.1 (t + d) X →
    PlayGe (addNat a d).1 t X
  | 0, t, X, _, h => h
  | d + 1, t, X, ht, h => by
      show PlayGe (CNF.succ (addNat a d).1) t X
      refine playGe_move (addNat a d).2 ?_ (CNF.lt_succ _) ?_
      · rw [nz_succ (addNat a d).2, nz_addNat]; omega
      · exact playGe_tail a d (t + 1) X (by omega) (by rwa [show t + 1 + d = t + (d + 1) by omega])

theorem addNat_zero_val : ∀ m, (addNat 0 m).1 = CNF.ofNat m
  | 0 => rfl
  | m + 1 => by
      show CNF.succ (addNat 0 m).1 = _
      rw [addNat_zero_val m, CNF.succ_ofNat]

/-- **Finite ordinals** (Kapila, Lemma 6.17(d)): `E(m, t) ≥ t + m`. -/
theorem playGe_finite {m t : ℕ} (h : m ≤ t) : PlayGe (CNF.ofNat m) t (t + m) := by
  rw [← addNat_zero_val]
  exact playGe_tail 0 m t (t + m) (by show cost (sz CNF.zero) + m ≤ t; simpa using h) (playGe_zero le_rfl)

theorem Play.oadd {ρ ζ : CNF} {s T₁ T₂ : ℕ} (hρ : NF ρ) (hζ : NF ζ) (hall : AllGe ρ ζ)
    (p₁ : Play ζ s T₁) (p₂ : Play ρ (T₁ + nz ρ) T₂) : Play (oadd ρ ζ) (s + nz ρ) T₂ := by
  induction p₁ with
  | done t => rw [oadd_zero ρ hρ]; exact p₂
  | @step α β t T hβ hα hlt _ ih =>
    have hallβ : AllGe ρ β := hall.of_le (.inl hlt)
    refine .step (hρ.oadd hβ hallβ) ?_ (oadd_lt hρ hζ hβ hall hallβ hlt) ?_
    · rw [nz_oadd]; omega
    · rw [show t + nz ρ + 1 = t + 1 + nz ρ by omega]; exact ih hβ hallβ p₂

/-- **Sum** (Kapila, Lemma 6.17(e), for the additive norm): `E(ρ+ζ, s + ‖ρ‖) ≥ E(ρ, E(ζ, s) + ‖ρ‖)`. -/
theorem playGe_oadd {ρ ζ : CNF} {s Y X : ℕ} (hρ : NF ρ) (hζ : NF ζ) (hall : AllGe ρ ζ)
    (h₁ : PlayGe ζ s Y) (h₂ : PlayGe ρ (Y + nz ρ) X) : PlayGe (oadd ρ ζ) (s + nz ρ) X := by
  obtain ⟨T₁, hY, p₁⟩ := h₁
  obtain ⟨T₂, hX, p₂⟩ := h₂.time (show Y + nz ρ ≤ T₁ + nz ρ by omega)
  exact ⟨T₂, hX, p₁.oadd hρ hζ hall p₂⟩

/-! ### Finite exponents (Kapila, Lemma 6.18) -/

/-- `ω·k`. -/
def omul : ℕ → CNF
  | 0 => zero
  | k + 1 => omul1 k

theorem sz_omul : ∀ k, sz (omul k) = rp [0, 1] k
  | 0 => rfl
  | k + 1 => sz_omul1 k

theorem nz_omul (k : ℕ) : nz (omul k) = 3 * k := by
  rw [nz, sz_omul, ← nu_zero_eq_cost, nu_rp]; simp; ring

theorem nf_ofNat1 : NF (CNF.ofNat 1) := .cons .nil .nil trivial

theorem nf_omul : ∀ k, NF (omul k)
  | 0 => .nil
  | k + 1 => .cons nf_ofNat1 .nil trivial

theorem nf_osq : NF osq := .cons (.cons .nil .nil trivial) .nil trivial

theorem allGe_omul {ρ : CNF} (h : AllGe ρ (omul 1)) : ∀ k, AllGe ρ (omul k)
  | 0 => by
      induction ρ with
      | zero => trivial
      | term e n a _ iha => exact ⟨trivial, iha h.2⟩
  | k + 1 => by
      induction ρ with
      | zero => trivial
      | term e n a _ iha => exact ⟨h.1, iha h.2⟩

theorem allGe_ofNat (ρ : CNF) (m : ℕ) : AllGe ρ (CNF.ofNat m) := by
  induction ρ with
  | zero => trivial
  | term e n a _ iha =>
    refine ⟨?_, iha⟩
    cases m with
    | zero => trivial
    | succ m => exact zero_le e

theorem allGe_omul_of_osq {ρ : CNF} (h : AllGe ρ osq) : AllGe ρ (omul 1) :=
  h.of_le (.inl (by decide))

theorem sz_addNat (a : E0) : ∀ d, sz (addNat a d).1 = sz a.1 ++ List.replicate d 0
  | 0 => by simp [addNat]
  | d + 1 => by
      show sz (CNF.succ (addNat a d).1) = _
      rw [sz_succ (addNat a d).2, sz_addNat a d, List.replicate_succ']; simp

/-- `ρ + K` as `addNat`. -/
theorem oadd_ofNat_eq {ρ : CNF} (hρ : NF ρ) (K : ℕ) : oadd ρ (CNF.ofNat K) = (addNat ⟨ρ, hρ⟩ K).1 :=
  sz_injective (hρ.oadd (NF.ofNat K) (allGe_ofNat ρ K)) (addNat ⟨ρ, hρ⟩ K).2
    (by rw [sz_oadd, sz_addNat, sz_ofNat])

/-- Kapila, Lemma 6.18(a): `E(ρ + ω, t) ≥ E(ρ, 2t + 2 - ‖ρ‖)`. -/
theorem playGe_add_omega {ρ : CNF} (hρ : NF ρ) (hall : AllGe ρ (omul 1)) {t X : ℕ} (ht : nz ρ + 3 ≤ t)
    (h : PlayGe ρ (2 * t + 2 - nz ρ) X) : PlayGe (oadd ρ (omul 1)) t X := by
  have hK := oadd_ofNat_eq hρ (t + 1 - nz ρ)
  have hlt : lt (oadd ρ (CNF.ofNat (t + 1 - nz ρ))) (oadd ρ (omul 1)) := by
    refine oadd_lt hρ (nf_omul 1) (NF.ofNat _) (allGe_omul hall 1) (allGe_ofNat ρ _) ?_
    obtain ⟨j, hj⟩ : ∃ j, t + 1 - nz ρ = j + 1 := ⟨t - nz ρ, by omega⟩
    rw [hj]; exact Or.inl trivial
  refine playGe_move (hρ.oadd (NF.ofNat _) (allGe_ofNat ρ _)) ?_ hlt ?_
  · rw [nz_oadd, nz_omul]; omega
  · rw [hK]
    refine playGe_tail ⟨ρ, hρ⟩ _ _ _ (by show nz ρ + _ ≤ _; omega) ?_
    rwa [show t + 1 + (t + 1 - nz ρ) = 2 * t + 2 - nz ρ by omega]

theorem allGe_oadd_omul {ρ : CNF} (hall : AllGe ρ (omul 1)) (k : ℕ) : AllGe (oadd ρ (omul k)) (omul 1) := by
  cases k with
  | zero => exact allGe_oadd hall trivial
  | succ k =>
    exact allGe_oadd hall (show AllGe (term (CNF.ofNat 1) k zero) (omul 1) from ⟨.inr rfl, trivial⟩)

theorem oadd_omul_succ {ρ : CNF} (hρ : NF ρ) (hall : AllGe ρ (omul 1)) (k : ℕ) :
    oadd ρ (omul (k + 1)) = oadd (oadd ρ (omul k)) (omul 1) := by
  have h1 := hρ.oadd (nf_omul k) (allGe_omul hall k)
  exact sz_injective (hρ.oadd (nf_omul _) (allGe_omul hall _)) (h1.oadd (nf_omul 1) (allGe_oadd_omul hall k))
    (by rw [sz_oadd, sz_oadd, sz_oadd, sz_omul, sz_omul, sz_omul, rp_succ', List.append_assoc]; rfl)

/-- Kapila, Lemma 6.18(b): with `t = ‖ρ‖ + 3k + σ`, `E(ρ + ω·k, t) ≥ E(ρ, ‖ρ‖ + 2^k (σ + 8) - 8)`. -/
theorem playGe_add_omul {ρ : CNF} (hρ : NF ρ) (hall : AllGe ρ (omul 1)) :
    ∀ (k σ t X : ℕ), t = nz ρ + 3 * k + σ → PlayGe ρ (nz ρ + 2 ^ k * (σ + 8) - 8) X →
      PlayGe (oadd ρ (omul k)) t X
  | 0, σ, t, X, ht, h => by
      rw [show omul 0 = zero from rfl, oadd_zero ρ hρ]
      rw [ht]; simpa using h
  | k + 1, σ, t, X, ht, h => by
      rw [oadd_omul_succ hρ hall k]
      have hρ' := hρ.oadd (nf_omul k) (allGe_omul hall k)
      have hn : nz (oadd ρ (omul k)) = nz ρ + 3 * k := by rw [nz_oadd, nz_omul]
      refine playGe_add_omega hρ' (allGe_oadd_omul hall k) (by omega) ?_
      refine playGe_add_omul hρ hall k (2 * σ + 8) _ X (by omega) ?_
      rwa [show 2 ^ k * (2 * σ + 8 + 8) = 2 ^ (k + 1) * (σ + 8) by ring]

/-- Kapila, Lemma 6.18(c): with `t = ‖ρ‖ + 5 + σ`, `k = (σ+6)/6`, `K = σ + 6 - 3k`,
`E(ρ + ω², t) ≥ E(ρ, ‖ρ‖ + 2^k (2K + 8) - 8)`. -/
theorem playGe_add_osq {ρ : CNF} (hρ : NF ρ) (hall : AllGe ρ osq) {σ t X : ℕ} (ht : t = nz ρ + 5 + σ)
    (h : PlayGe ρ (nz ρ + 2 ^ ((σ + 6) / 6) * (2 * (σ + 6 - 3 * ((σ + 6) / 6)) + 8) - 8) X) :
    PlayGe (oadd ρ osq) t X := by
  set k := (σ + 6) / 6 with hk
  set K := σ + 6 - 3 * k with hK
  have hk1 : 1 ≤ k := by omega
  have hall1 := allGe_omul_of_osq hall
  have hρ' := hρ.oadd (nf_omul k) (allGe_omul hall1 k)
  have hβ := hρ'.oadd (NF.ofNat K) (allGe_ofNat _ K)
  have hlt : lt (oadd (oadd ρ (omul k)) (CNF.ofNat K)) (oadd ρ osq) := by
    refine lt_of_sz_lt hβ (hρ.oadd nf_osq hall) ?_
    rw [sz_oadd, sz_oadd, sz_oadd, sz_omul, sz_osq, sz_ofNat, List.append_assoc]
    refine List.append_left_lt ?_
    obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [hj, rp_succ]
    simp only [List.cons_append, List.nil_append]
    refine List.Lex.cons (List.Lex.cons ?_)
    cases j with
    | zero =>
      cases K with
      | zero => exact List.Lex.nil
      | succ K => rw [List.replicate_succ]; exact List.Lex.rel (by omega)
    | succ j => rw [rp_succ]; exact List.Lex.rel (by omega)
  refine playGe_move hβ ?_ hlt ?_
  · rw [nz_oadd, nz_osq]; omega
  · rw [oadd_ofNat_eq hρ' K]
    refine playGe_tail ⟨_, hρ'⟩ K (t + 1) X (by show nz _ + K ≤ _; rw [nz_oadd, nz_omul]; omega) ?_
    exact playGe_add_omul hρ hall1 k (2 * K) _ X (by omega) h

end PAIndepStair
