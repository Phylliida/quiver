import QuiverMutation.TLPSurf.DNec7

/-!
# Type D necessity, part 8: the folded pair (TLPSURF, M2)

[P10] `docs/prover-prompts-2026-12-19/P10-PROOF.md`, "All ranks of type D", "Necessity": "For both
tags at `a`, the two radii have a common neighbor with the same incidence direction. The two edge
bounds give `|p(r_a^+) - p(r_a^-)| ≤ 1`, as required."

* `hdeg_of_hd`: the degrees of an order lie in `{0,1}` on all arrows.
* `nec_fpair`: the test for the two radii of a folded pair (`n ≥ 3`).
-/

namespace QuiverMutation.TLP.Punctured

open QuiverMutation QuiverMutation.COQ QuiverMutation.TLP QuiverMutation.TLP.Polygon
open scoped Classical

variable {n m : ℕ}

lemma hdeg_of_hd {T : Fin m → DArc} {o : Equiv.Perm (Fin m)} {p : Fin m → ℤ}
    (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) :
    ∀ i j, 0 < polyD n T i j → 0 ≤ mDg n T i j + p j - p i ∧ mDg n T i j + p j - p i ≤ 1 := by
  intro i j h
  have e := hd i j h
  simp only at e
  rw [← e]
  rcases cutDeg_mem o i j with h | h <;> rw [h] <;> norm_num

set_option maxHeartbeats 1000000 in
/-- **The folded pair** [P10-PROOF, type D, Necessity]. -/
theorem nec_fpair {T : Fin m → DArc} (hT : IsDTri n T) (hn : 3 ≤ n) {o : Equiv.Perm (Fin m)}
    {p : Fin m → ℤ} (hd : HasCut (polyD n T) o (fun i j => mDg n T i j + p j - p i)) {e f : Fin m}
    (he : IsRad n (T e)) (hf : IsRad n (T f)) (ha : (T e).a = (T f).a) (hef : e ≠ f) :
    p e - p f ≤ mD n (T e) (T f) := by
  have hn2 : 2 ≤ n := by omega
  have hdeg := hdeg_of_hd hd
  have heb : (T e).b = (T e).a + n := he
  have hfb : (T f).b = (T f).a + n := hf
  have htag : (T e).t ≠ (T f).t := fun h => hef (hT.inj (darc_eq ha (by rw [heb, hfb, ha]) h))
  have hF : IsFolded n T := by
    refine ⟨(T e).a, ?_⟩
    rcases Bool.eq_false_or_eq_true (T e).t with h | h
    · have h' : (T f).t = false := by simpa [h] using htag.symm
      exact ⟨⟨f, darc_eq ha.symm (by rw [hfb, ha]) h'⟩, ⟨e, darc_eq rfl heb h⟩⟩
    · have h' : (T f).t = true := by simpa [h] using htag.symm
      exact ⟨⟨e, darc_eq rfl heb h⟩, ⟨f, darc_eq ha.symm (by rw [hfb, ha]) h'⟩⟩
  have hm1 : mD n (T e) (T f) = 1 := by
    unfold mD; rw [if_neg (fun h => htag (h.2.2 ⟨ha, by rw [heb, hfb, ha]⟩)), if_pos ⟨by omega, by omega⟩]
  rw [hm1]
  obtain ⟨b, t1, hb1, hb2, eAb, ebA, -, -, -, -⟩ := flipData_S1 hT he hF hn2
  have nbe := nbr_S1 hT he hF (A := (T e).a + n) rfl (b := b) (by omega) (by omega) eAb
    (by rwa [show (T e).a + n + n = (T e).a + 2 * n by omega])
  have nbf := nbr_S1 hT hf hF (A := (T e).a + n) (by rw [ha]) (b := b) (by omega) (by omega) eAb
    (by rwa [show (T e).a + n + n = (T e).a + 2 * n by omega])
  -- the coordinates of `e` and `f` agree, so `mD` with any third arc agrees
  have same : ∀ x : DArc, ¬ (x.a = (T e).a ∧ x.b = (T e).b) →
      mD n x (T e) = mD n x (T f) ∧ mD n (T e) x = mD n (T f) x := by
    intro x hx
    have h1 : ¬ (x.a = (T f).a ∧ x.b = (T f).b) := by rw [← ha, hfb, ← ha, ← heb]; exact hx
    rw [mD_of_ne hx, mD_of_ne h1, mD_of_ne (fun h => hx ⟨h.1.symm, h.2.symm⟩),
      mD_of_ne (fun h => h1 ⟨h.1.symm, h.2.symm⟩), ← ha, hfb, ← ha, ← heb]
    exact ⟨rfl, rfl⟩
  by_cases hbA : (T e).a + n + 2 ≤ b
  · rcases eAb with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
    have nl : ¬ Sits n T l (b, some ((T e).a + n + n)) := fun h => sits_two hT hl h (by omega) (by omega)
    have a1 : 0 < polyD n T l e := by rw [nbe l, ind_pos hl, ind_neg nl]; norm_num
    have a2 : 0 < polyD n T l f := by rw [nbf l, ind_pos hl, ind_neg nl]; norm_num
    have d1 := hdeg l e a1; have d2 := hdeg l f a2
    unfold mDg at d1 d2
    have hx : ¬ ((T l).a = (T e).a ∧ (T l).b = (T e).b) := by
      have := valid_coord hT l; unfold Sh at hs; omega
    rw [(same (T l) hx).1] at d1
    omega
  · rcases ebA with h | ⟨l, hl⟩
    · simp only [Option.some.injEq] at h; omega
    obtain ⟨-, s, hs, e1, e2⟩ := sits_fin hl
    have nl : ¬ Sits n T l ((T e).a + n, some b) := fun h => sits_two hT h hl (by omega) (by omega)
    have hl' : Sits n T l (b, some ((T e).a + n + n)) := by
      rwa [show (T e).a + n + n = (T e).a + 2 * n by omega]
    have a1 : 0 < polyD n T e l := by
      rw [polyD_isSkew n T l e, nbe l, ind_pos hl', ind_neg nl]; norm_num
    have a2 : 0 < polyD n T f l := by
      rw [polyD_isSkew n T l f, nbf l, ind_pos hl', ind_neg nl]; norm_num
    have d1 := hdeg e l a1; have d2 := hdeg f l a2
    unfold mDg at d1 d2
    have hx : ¬ ((T l).a = (T e).a ∧ (T l).b = (T e).b) := by
      have := valid_coord hT l; unfold Sh at hs; omega
    rw [(same (T l) hx).2] at d1
    omega

end QuiverMutation.TLP.Punctured
