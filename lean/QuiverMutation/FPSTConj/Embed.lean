import QuiverMutation.FPSTConj.Delete

/-!
# Deleting a set of isolated letters (order-preserving embeddings of positions)

If `σ` is strictly monotone and every position below `N` outside the range of `σ` carries an isolated letter
(level at distance `≥ 2` from all other letters), then the fence quiver of `w ∘ σ` (on `N'` positions) is a
relabelling of that of `w` (on `N`). Also: the fence quiver only depends on the letters below `N`.
-/

namespace QuiverMutation.FPSTConj

section emb

variable {w : ℕ → Ltr} {σ : ℕ → ℕ} (hσ : StrictMono σ)
  (hiso : ∀ y, (∀ i, σ i ≠ y) → ∀ x, x ≠ y → (w x).lvl + 2 ≤ (w y).lvl ∨ (w y).lvl + 2 ≤ (w x).lvl)
include hσ hiso

lemma emb_range {x e : ℕ} (hl : (w x).lvl = (w (σ e)).lvl) : ∃ i, σ i = x := by
  by_contra hc; push_neg at hc
  have := hiso x hc (σ e) (fun h => hc e h); omega

theorem hasPrev_emb (e : ℕ) : HasPrev (wev (w ∘ σ)) e ↔ HasPrev (wev w) (σ e) := by
  constructor
  · rintro ⟨r, hr, hl⟩; exact ⟨σ r, hσ hr, hl⟩
  · rintro ⟨r, hr, hl⟩
    obtain ⟨i, rfl⟩ := emb_range hσ hiso hl
    exact ⟨i, hσ.lt_iff_lt.1 hr, hl⟩

theorem prv_emb {e : ℕ} (he : HasPrev (wev w) (σ e)) :
    σ (prv (wev (w ∘ σ)) e) = prv (wev w) (σ e) := by
  have h1 := prv_lt he
  have h2 := prv_lvl he
  obtain ⟨i, hi⟩ := emb_range hσ hiso h2
  have : prv (wev (w ∘ σ)) e = i := by
    apply prv_eq_of
    · rw [← hσ.lt_iff_lt, hi]; exact h1
    · show (w (σ i)).lvl = (w (σ e)).lvl; rw [hi]; exact h2
    · intro r hr1 hr2 hl
      exact prv_max (by rw [← hi]; exact hσ hr1) (hσ hr2) hl
  rw [this, hi]

theorem fq_emb {e f : ℕ} (he : HasPrev (wev w) (σ e)) (hf : HasPrev (wev w) (σ f)) :
    fq (w ∘ σ) e f = fq w (σ e) (σ f) := by
  rw [fq_eq_fqLoc, fq_eq_fqLoc, ← prv_emb hσ hiso he, ← prv_emb hσ hiso hf]
  simp only [Function.comp]
  exact (fqLoc_congr hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm
    hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm hσ.lt_iff_lt.symm
    hσ.lt_iff_lt.symm).symm

end emb

/-- **Deleting isolated letters**: `Q(Φ(w ∘ σ))` is a relabelling of `Q(Φ(w))`. -/
theorem qequiv_emb {w : ℕ → Ltr} {σ : ℕ → ℕ} {N N' : ℕ} (hσ : StrictMono σ)
    (hiso : ∀ y, (∀ i, σ i ≠ y) → ∀ x, x ≠ y → (w x).lvl + 2 ≤ (w y).lvl ∨ (w y).lvl + 2 ≤ (w x).lvl)
    (hN : ∀ i, i < N' ↔ σ i < N) :
    QEquiv (fenceQuiver w N) (fenceQuiver (w ∘ σ) N') := by
  let f : Face (w ∘ σ) N' → Face w N := fun e => ⟨⟨σ e.1, (hN _).1 e.1.2⟩, (hasPrev_emb hσ hiso e.1).1 e.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    have : σ a.1 = σ b.1 := congrArg (fun z : Face w N => (z.1 : ℕ)) h
    apply Subtype.ext; apply Fin.ext; exact hσ.injective this
  have hsur : Function.Surjective f := by
    rintro ⟨⟨y, hy⟩, hp⟩
    obtain ⟨r, hr, hl⟩ := hp
    have hin : ∃ i, σ i = y := by
      by_contra hc; push_neg at hc
      have hl' : (w r).lvl = (w y).lvl := hl
      have hr' : r < y := hr
      have := hiso y hc r (by omega); omega
    obtain ⟨i, rfl⟩ := hin
    exact ⟨⟨⟨i, (hN i).2 hy⟩, (hasPrev_emb hσ hiso i).2 ⟨r, hr, hl⟩⟩, rfl⟩
  refine QEquiv.symm (QEquiv.of_eq_submatrix (Equiv.ofBijective f ⟨hinj, hsur⟩) ?_)
  ext a b
  simp only [Matrix.submatrix_apply, fenceQuiver, Equiv.ofBijective_apply, f]
  exact fq_emb hσ hiso ((hasPrev_emb hσ hiso a.1).1 a.2) ((hasPrev_emb hσ hiso b.1).1 b.2)

/-- The fence quiver only depends on the letters below `N`. -/
theorem qequiv_congr {w w' : ℕ → Ltr} {N : ℕ} (h : ∀ x < N, w' x = w x) :
    QEquiv (fenceQuiver w N) (fenceQuiver w' N) := by
  have hl : ∀ e < N, ∀ x ≤ e, (w' x).lvl = (w x).lvl := fun e he x hx => by rw [h x (by omega)]
  have hP : ∀ e < N, HasPrev (wev w') e ↔ HasPrev (wev w) e := by
    intro e he; unfold HasPrev wev Ltr.toEv
    constructor
    · rintro ⟨p, hp, hq⟩; refine ⟨p, hp, ?_⟩; simpa [h p (by omega), h e he] using hq
    · rintro ⟨p, hp, hq⟩; refine ⟨p, hp, ?_⟩; simpa [h p (by omega), h e he] using hq
  have hprv : ∀ e < N, HasPrev (wev w) e → prv (wev w') e = prv (wev w) e := by
    intro e he hp
    have h1 := prv_lt hp
    apply prv_eq_of h1
    · show (w' _).lvl = (w' e).lvl; rw [h _ (by omega), h e he]; exact prv_lvl hp
    · intro q hq1 hq2 hlq
      change (w' q).lvl = (w' e).lvl at hlq
      rw [h q (by omega), h e he] at hlq
      exact prv_max hq1 hq2 hlq
  refine QEquiv.of_eq_submatrix
    ⟨fun e => ⟨e.1, (hP e.1 e.1.2).2 e.2⟩, fun e => ⟨e.1, (hP e.1 e.1.2).1 e.2⟩, fun _ => rfl, fun _ => rfl⟩ ?_
  ext a b
  simp only [Matrix.submatrix_apply, fenceQuiver, Equiv.coe_fn_mk]
  rw [fq_eq_fqLoc, fq_eq_fqLoc, hprv a.1 a.1.2 a.2, hprv b.1 b.1.2 b.2]
  have ha := prv_lt a.2
  have hb := prv_lt b.2
  rw [h a.1 a.1.2, h b.1 b.1.2, h _ (by omega), h _ (by omega)]

end QuiverMutation.FPSTConj
