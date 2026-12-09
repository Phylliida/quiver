import QuiverMutation.FeST.Local
import QuiverMutation.Surfaces.MutFinite

/-!
# Signed adjacency matrices of triangulations are block-decomposable (SURF3, FeST part (1a))

[FST, Thm 13.3, "only if"]: for every gluing `G` (ideal triangulation in the dart model of `Surfaces/`), the
signed adjacency matrix `B(G)` is block-decomposable.

Proof.  `B(G) a b = Σ_{d not in a self-folded triangle} ([a ∈ λ d][b ∈ λ σd] − [b ∈ λ d][a ∈ λ σd])` with
`λ d = {a | chi a d = 1}` (the arcs `a` with `π(a)` = arc of `d`).  Group the darts by triangles; each
non-self-folded triangle contributes the cyclic tripartite matrix of its three fibres, decomposed by the table of
`Local.lean`.  Compatibility: an arc lies in `λ d` for at most two darts (`d` with arc `π(a)`), never two of one
triangle, and if it lies in the fibres of two triangles then both fibres are singletons.
-/

set_option linter.unusedSectionVars false

namespace QuiverMutation.FeST

open QuiverMutation.Surfaces

variable {D : Type} [Fintype D] [DecidableEq D]

namespace TriSum

variable (G : Gluing D)

/-- The triangle (σ-orbit) of a dart. -/
def orb (d : D) : Finset D := {d, G.σ d, G.σ (G.σ d)}

lemma mem_orb_iff {d e : D} : e ∈ orb G d ↔ e = d ∨ e = G.σ d ∨ e = G.σ (G.σ d) := by
  simp [orb]

lemma orb_σ (d : D) : orb G (G.σ d) = orb G d := by
  ext e; simp only [mem_orb_iff, G.σ3]; tauto

lemma orb_eq_of_mem {d e : D} (h : e ∈ orb G d) : orb G e = orb G d := by
  rcases (mem_orb_iff G).1 h with rfl | rfl | rfl
  · rfl
  · exact orb_σ G d
  · rw [orb_σ, orb_σ]

lemma orb_eq_iff {d e : D} : orb G e = orb G d ↔ e ∈ orb G d := by
  constructor
  · intro h; rw [← h]; simp [orb]
  · exact orb_eq_of_mem G

/-- Triangles. -/
abbrev Tri := {t : Finset D // ∃ d, orb G d = t}

/-- A chosen dart of a triangle. -/
noncomputable def Tri.rep {G : Gluing D} (t : Tri G) : D := t.2.choose

lemma Tri.orb_rep {G : Gluing D} (t : Tri G) : orb G t.rep = t.1 := t.2.choose_spec

lemma sum_orb (f : D → ℤ) (d : D) : ∑ e ∈ orb G d, f e = f d + f (G.σ d) + f (G.σ (G.σ d)) := by
  unfold orb
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp only [Finset.mem_singleton]; exact G.σ_ne_σσ d
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => G.σne d h.symm, fun h => G.σσ_ne d h.symm⟩

/-- Sum over darts = sum over triangles. -/
lemma sum_tri (f : D → ℤ) :
    ∑ d, f d = ∑ t : Tri G, (f t.rep + f (G.σ t.rep) + f (G.σ (G.σ t.rep))) := by
  rw [← Finset.sum_fiberwise Finset.univ (fun d => (⟨orb G d, d, rfl⟩ : Tri G)) f]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← sum_orb]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Subtype.ext_iff]
  change orb G e = t.1 ↔ _
  rw [← Tri.orb_rep t, orb_eq_iff]

end TriSum

namespace Fib

variable (G : Gluing D)

/-- The arcs whose `π` is the arc of `d` (empty for a boundary segment). -/
noncomputable def lam (d : D) : Finset (Arc G.α) := Finset.univ.filter (fun a => G.chi a d = 1)

lemma mem_lam_iff {a : Arc G.α} {d : D} : a ∈ lam G d ↔ (arcOf G.α d).isSome ∧ arcOf G.α d = G.piA a := by
  simp only [lam, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold Gluing.chi
  by_cases h : (arcOf G.α d).isSome ∧ arcOf G.α d = G.piA a
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => rfl⟩
  · simp only [if_neg h]; exact ⟨fun e => absurd e (by norm_num), fun h' => absurd h' h⟩

lemma chi_eq_ite (a : Arc G.α) (d : D) : G.chi a d = if a ∈ lam G d then 1 else 0 := by
  by_cases h : a ∈ lam G d
  · rw [if_pos h]; simpa [lam] using h
  · rw [if_neg h]
    have h0 := G.chi_nonneg a d; have h1 := G.chi_le_one a d
    have : G.chi a d ≠ 1 := by simpa [lam] using h
    omega

lemma SF_of_fold {x : D} (h : G.α x = G.σ x ∨ G.α x = G.σ (G.σ x)) : G.SF x := by
  rcases h with h | h
  · exact Or.inl h
  · right; right; rw [← h, G.α2]

lemma SF_σσ_iff (x : D) : G.SF (G.σ (G.σ x)) ↔ G.SF x := by rw [G.SF_σ_iff, G.SF_σ_iff]

/-- The members of `λ d` for a dart `d` of a non-self-folded triangle: the arc of `d`, or the radius of the
self-folded triangle on the other side of `d`. -/
lemma lam_cases {a : Arc G.α} {d : D} (ha : a ∈ lam G d) (hd : ¬ G.SF d) :
    arcOf G.α d = some a ∨ (G.SF (G.α d) ∧ arcOf G.α (G.σ (G.α d)) = some a) := by
  rw [mem_lam_iff] at ha
  obtain ⟨hs, he⟩ := ha
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  rw [hc] at he
  have hx := arcOf_rep a
  set x := rep a with hxdef
  unfold Gluing.piA Gluing.piD at he
  rw [← hxdef] at he
  by_cases h1 : G.α x = G.σ x
  · rw [if_pos h1] at he
    rcases eq_or_eq_alpha_of_arcOf hc he.symm with e | e
    · exfalso; apply hd; right; left
      have : x = G.σ d := by rw [← e, G.σ3]
      rw [← this, h1, this]
    · right
      have hx' : x = G.σ (G.α d) := by rw [← e, G.σ3]
      refine ⟨?_, ?_⟩
      · rw [← e]; exact (SF_σσ_iff G x).2 (SF_of_fold G (Or.inl h1))
      · rw [← hx']; exact hx
  · rw [if_neg h1] at he
    by_cases h2 : G.α x = G.σ (G.σ x)
    · rw [if_pos h2] at he
      rcases eq_or_eq_alpha_of_arcOf hc he.symm with e | e
      · exfalso; apply hd; right; left
        have : x = G.σ (G.σ d) := by rw [← e, G.σ3]
        have h3 : G.α (G.σ (G.σ d)) = G.σ d := by rw [← this, h2, this, G.σ3]
        have h5 := congrArg G.α h3
        rw [G.α2] at h5
        exact h5.symm
      · right
        refine ⟨?_, ?_⟩
        · rw [← e]; exact (G.SF_σ_iff x).2 (SF_of_fold G (Or.inr h2))
        · have h4 : G.α (G.σ (G.σ (G.α d))) = G.σ (G.α d) := by
            rw [← e, G.σ3, h2]
          rw [← h4, arcOf_alpha G.α2]
          have : x = G.σ (G.σ (G.α d)) := by rw [← e, G.σ3]
          rw [← this]; exact hx
    · rw [if_neg h2] at he
      left
      rcases eq_or_eq_alpha_of_arcOf hc he.symm with e | e
      · rw [← e]; exact hx
      · rw [← arcOf_alpha G.α2 d, ← e]; exact hx

lemma card_lam_le {d : D} (hd : ¬ G.SF d) : (lam G d).card ≤ 2 := by
  have : lam G d ⊆ (arcOf G.α d).toFinset ∪ (arcOf G.α (G.σ (G.α d))).toFinset := by
    intro a ha
    rcases lam_cases G ha hd with h | ⟨-, h⟩
    · simp [h]
    · simp [h]
  refine (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : ∀ o : Option (Arc G.α), o.toFinset.card ≤ 1 := by
    intro o; cases o <;> simp
  have := h1 (arcOf G.α d); have := h1 (arcOf G.α (G.σ (G.α d))); omega

/-- An arc lies in `λ` of at most the two darts of the arc `π(a)`. -/
lemma lam_darts {a : Arc G.α} {d d' : D} (h : a ∈ lam G d) (h' : a ∈ lam G d') : d' = d ∨ d' = G.α d := by
  rw [mem_lam_iff] at h h'
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h.1
  exact eq_or_eq_alpha_of_arcOf hc (h'.2.trans (h.2.symm.trans hc))

/-- If an arc lies in `λ` of two distinct darts of non-self-folded triangles, those fibres are singletons. -/
lemma card_lam_eq_one {a : Arc G.α} {d d' : D} (h : a ∈ lam G d) (h' : a ∈ lam G d') (hne : d ≠ d')
    (hd : ¬ G.SF d) (hd' : ¬ G.SF d') : (lam G d).card = 1 := by
  have e : d' = G.α d := (lam_darts G h h').resolve_left (Ne.symm hne)
  have hsub : lam G d ⊆ (arcOf G.α d).toFinset := by
    intro b hb
    rcases lam_cases G hb hd with hb' | ⟨hsf, -⟩
    · simp [hb']
    · exact absurd (e ▸ hsf) hd'
  have hle : (lam G d).card ≤ 1 := (Finset.card_le_card hsub).trans (by cases arcOf G.α d <;> simp)
  have hpos : 0 < (lam G d).card := Finset.card_pos.2 ⟨a, h⟩
  omega

/-- Two darts of one non-self-folded triangle have disjoint fibres. -/
lemma lam_σ_disjoint {a : Arc G.α} {d : D} (h : a ∈ lam G d) (h' : a ∈ lam G (G.σ d)) (hd : ¬ G.SF d) :
    False := by
  rcases lam_darts G h h' with e | e
  · exact G.σne d e
  · exact hd (Or.inl e.symm)

end Fib

namespace SurfDec

open TriSum Fib

variable (G : Gluing D)

/-- `σ^i d`. -/
def sp (i : Fin 3) (d : D) : D := G.σ^[i.1] d

lemma sp_zero (d : D) : sp G 0 d = d := rfl
lemma sp_one (d : D) : sp G 1 d = G.σ d := rfl
lemma sp_two (d : D) : sp G 2 d = G.σ (G.σ d) := rfl

lemma sp_succ (i : Fin 3) (d : D) : sp G (i + 1) d = G.σ (sp G i d) := by
  fin_cases i
  · rfl
  · rfl
  · show d = G.σ (G.σ (G.σ d)); rw [G.σ3]

lemma sp_mem (i : Fin 3) (d : D) : sp G i d ∈ orb G d := by
  rw [mem_orb_iff]; fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma SF_sp (i : Fin 3) (d : D) : G.SF (sp G i d) ↔ G.SF d := by
  fin_cases i
  · exact Iff.rfl
  · exact G.SF_σ_iff d
  · exact SF_σσ_iff G d

variable {G}

/-- The `i`-th fibre of a triangle (empty for a self-folded triangle). -/
noncomputable def F (t : Tri G) (i : Fin 3) : Finset (Arc G.α) :=
  if G.SF t.rep then ∅ else lam G (sp G i t.rep)

lemma card_F_le (t : Tri G) (i : Fin 3) : (F t i).card ≤ 2 := by
  unfold F; split_ifs with h
  · simp
  · exact card_lam_le G (fun h' => h ((SF_sp G i t.rep).1 h'))

lemma not_SF_of_mem_F {t : Tri G} {i : Fin 3} {a : Arc G.α} (h : a ∈ F t i) :
    ¬ G.SF t.rep ∧ a ∈ lam G (sp G i t.rep) := by
  unfold F at h; split_ifs at h with h1
  · simp at h
  · exact ⟨h1, h⟩

/-- The size pattern of a triangle. -/
noncomputable def pat (t : Tri G) : Pat := fun i => ⟨(F t i).card, by have := card_F_le t i; omega⟩

/-- Enumeration of the fibres. -/
noncomputable def enum (t : Tri G) (v0 : Arc G.α) (w : LW) : Arc G.α :=
  if h : w.2.1 < (F t w.1).card then ((F t w.1).equivFin.symm ⟨w.2.1, h⟩).1 else v0

lemma used_pat_iff (t : Tri G) (w : LW) : used (pat t) w = true ↔ w.2.1 < (F t w.1).card := by
  simp [used, pat]

lemma enum_mem (t : Tri G) (v0 : Arc G.α) {w : LW} (hw : used (pat t) w = true) : enum t v0 w ∈ F t w.1 := by
  rw [used_pat_iff] at hw
  unfold enum; rw [dif_pos hw]; exact Finset.coe_mem _

lemma enum_inj (t : Tri G) (v0 : Arc G.α) (w w' : LW) (hw : used (pat t) w = true)
    (hw' : used (pat t) w' = true) (h : enum t v0 w = enum t v0 w') : w = w' := by
  have m1 := enum_mem t v0 hw
  have m2 := enum_mem t v0 hw'
  rw [h] at m1
  by_cases hi : w.1 = w'.1
  · rw [used_pat_iff] at hw hw'
    obtain ⟨i, a⟩ := w; obtain ⟨i', a'⟩ := w'
    simp only at hi; subst hi
    unfold enum at h
    simp only at hw hw' h
    rw [dif_pos hw, dif_pos hw'] at h
    have := (F t i).equivFin.symm.injective (Subtype.ext h)
    simp only [Fin.mk.injEq] at this
    exact Prod.ext rfl (Fin.ext this)
  · exfalso
    obtain ⟨hsf, l1⟩ := not_SF_of_mem_F m1
    obtain ⟨-, l2⟩ := not_SF_of_mem_F m2
    -- two darts of the same triangle
    have key : ∀ i j : Fin 3, i ≠ j → enum t v0 w' ∈ lam G (sp G i t.rep) →
        enum t v0 w' ∈ lam G (sp G j t.rep) → False := by
      intro i j hij hi hj
      have hd : ∀ k : Fin 3, ¬ G.SF (sp G k t.rep) := fun k h => hsf ((SF_sp G k t.rep).1 h)
      rcases (show j = i + 1 ∨ i = j + 1 by fin_cases i <;> fin_cases j <;> simp_all) with e | e
      · rw [e, sp_succ] at hj; exact lam_σ_disjoint G hi hj (hd i)
      · rw [e, sp_succ] at hi; exact lam_σ_disjoint G hj hi (hd j)
    exact key _ _ hi l1 l2

lemma fcnt_eq (t : Tri G) (v0 : Arc G.α) (i : Fin 3) (v : Arc G.α) :
    fcnt (pat t) (enum t v0) i v = if v ∈ F t i then 1 else 0 := by
  unfold fcnt ind
  split_ifs with hv
  · set k := (F t i).equivFin ⟨v, hv⟩ with hk
    have hk2 : k.1 < 2 := lt_of_lt_of_le k.2 (card_F_le t i)
    have hx0 : used (pat t) (i, ⟨k.1, hk2⟩) = true := by rw [used_pat_iff]; exact k.2
    have hg0 : enum t v0 (i, ⟨k.1, hk2⟩) = v := by
      unfold enum; simp only
      rw [dif_pos k.2]
      simp [hk]
    rw [Finset.sum_eq_single (i, ⟨k.1, hk2⟩)]
    · rw [if_pos hg0, if_pos ⟨hx0, rfl⟩]
    · intro x _ hx
      split_ifs with h1 h2
      · exfalso; apply hx
        refine enum_inj t v0 x _ h2.1 hx0 (h1.trans hg0.symm)
      · rfl
      · rfl
    · simp
  · refine Finset.sum_eq_zero fun x _ => ?_
    split_ifs with h1 h2
    · exfalso; apply hv; rw [← h1, ← h2.2]; exact enum_mem t v0 h2.1
    · rfl
    · rfl

/-- The block decomposition of the contribution of the triangle `t`. -/
noncomputable def P (v0 : Arc G.α) (t : Tri G) : PDecomp (Arc G.α) :=
  triDecomp (pat t) (enum t v0) (enum_inj t v0)

lemma P_mat (v0 : Arc G.α) (t : Tri G) (a b : Arc G.α) :
    (P v0 t).mat a b = (fun d => if G.SF d then 0 else (G.chi a d * G.chi b (G.σ d) - G.chi b d * G.chi a (G.σ d)))
      t.rep + (fun d => if G.SF d then 0 else (G.chi a d * G.chi b (G.σ d) - G.chi b d * G.chi a (G.σ d)))
      (G.σ t.rep) + (fun d => if G.SF d then 0 else
      (G.chi a d * G.chi b (G.σ d) - G.chi b d * G.chi a (G.σ d))) (G.σ (G.σ t.rep)) := by
  rw [P, triDecomp_mat]
  simp only [fcnt_eq, Fin.sum_univ_three]
  simp only [G.SF_σ_iff, SF_σσ_iff]
  by_cases h : G.SF t.rep
  · simp [F, h]
  · simp only [if_neg h, F, chi_eq_ite, sp_zero, sp_one, sp_two, G.σ3]
    have e2 : (2 : Fin 3) + 1 = 0 := rfl
    have e1 : (1 : Fin 3) + 1 = 2 := rfl
    have e0 : (0 : Fin 3) + 1 = 1 := rfl
    rw [e2, e1, e0]
    simp only [sp_zero, sp_one, sp_two, G.σ3]
    ring

lemma P_pos (v0 : Arc G.α) (t : Tri G) (x : (P v0 t).Occ) :
    ∃ w : LW, used (pat t) w = true ∧ (P v0 t).pos x = enum t v0 w ∧
      ((F t w.1).card = 1 → (P v0 t).out x = true ∧ ∀ y : (P v0 t).Occ, (P v0 t).pos y = (P v0 t).pos x → y = x) :=
  ⟨lpos (tab (pat t)) x, triDecomp_used _ _ _ x, triDecomp_pos _ _ _ x,
    fun h => triDecomp_single _ _ _ x (by simp [pat, h])⟩

lemma tri_ne_dart {t t' : Tri G} (htt : t ≠ t') (i j : Fin 3) : sp G i t.rep ≠ sp G j t'.rep := by
  intro h
  apply htt
  apply Subtype.ext
  rw [← Tri.orb_rep t, ← Tri.orb_rep t', ← orb_eq_of_mem G (sp_mem G i t.rep),
    ← orb_eq_of_mem G (sp_mem G j t'.rep), h]

lemma compat (v0 : Arc G.α) : PDecomp.Compat (P v0 (G := G)) where
  out2 := by
    intro t t' x y htt hxy
    obtain ⟨w, hw, hx, hsing⟩ := P_pos v0 t x
    obtain ⟨w', hw', hy, -⟩ := P_pos v0 t' y
    refine hsing ?_
    have m1 := enum_mem t v0 hw
    have m2 := enum_mem t' v0 hw'
    rw [← hx] at m1; rw [← hy, ← hxy] at m2
    obtain ⟨h1, l1⟩ := not_SF_of_mem_F m1
    obtain ⟨h2, l2⟩ := not_SF_of_mem_F m2
    have : (lam G (sp G w.1 t.rep)).card = 1 :=
      card_lam_eq_one G l1 l2 (tri_ne_dart htt _ _)
        (fun h => h1 ((SF_sp G _ _).1 h)) (fun h => h2 ((SF_sp G _ _).1 h))
    simp only [F, if_neg h1]; exact this
  three := by
    intro t1 t2 t3 x1 x2 x3 h12 h13 h23 e12 e13
    obtain ⟨w1, hw1, hx1, -⟩ := P_pos v0 t1 x1
    obtain ⟨w2, hw2, hx2, -⟩ := P_pos v0 t2 x2
    obtain ⟨w3, hw3, hx3, -⟩ := P_pos v0 t3 x3
    have m1 := enum_mem t1 v0 hw1
    have m2 := enum_mem t2 v0 hw2
    have m3 := enum_mem t3 v0 hw3
    rw [← hx1] at m1; rw [← hx2, ← e12] at m2; rw [← hx3, ← e13] at m3
    have l1 := (not_SF_of_mem_F m1).2
    have l2 := (not_SF_of_mem_F m2).2
    have l3 := (not_SF_of_mem_F m3).2
    rcases lam_darts G l1 l2 with e | e
    · exact tri_ne_dart (Ne.symm h12) _ _ e
    · rcases lam_darts G l1 l3 with e' | e'
      · exact tri_ne_dart (Ne.symm h13) _ _ e'
      · exact tri_ne_dart h23 _ _ (e.trans e'.symm)

end SurfDec

/-- **[FST, Thm 13.3], "only if" direction.** The signed adjacency matrix `B(T)` of every ideal triangulation
(every gluing `G` of oriented triangles, [FST, Remark 2.8]) is block-decomposable. -/
theorem Bmat_decomposable (G : Gluing D) : Decomposable G.Bmat := by
  rcases isEmpty_or_nonempty (Arc G.α) with hV | ⟨⟨v0⟩⟩
  · refine PDecomp.decomposable_of_mat ⟨Empty, fun k => k.elim, fun x => x.1.elim, fun x => x.1.elim⟩ ?_
    funext a; exact (hV.false a).elim
  · refine PDecomp.decomposable_of_mat (PDecomp.sigma (SurfDec.compat v0 (G := G))) ?_
    funext a b
    rw [PDecomp.sigma_mat, Matrix.sum_apply]
    simp only [SurfDec.P_mat]
    unfold Gluing.Bmat
    rw [TriSum.sum_tri G]

end QuiverMutation.FeST
