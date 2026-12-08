import QuiverMutation.Kac.Lang
import QuiverMutation.Kac.BaseChange
import QuiverMutation.Kac.ClassOps

/-!
# Kac's theorem, S3f: Frobenius orbits of indecomposables over `\bar F_p` (Proposition F of KAC-PROOF.md)

`twist p r` is the Frobenius `σ_{p^r}` acting on isomorphism classes over `Ω = \bar F_p`, `bc p r` the base
change of classes over `F_{p^r}`.
* `exists_twist_iterate_eq`: every class has a finite `σ`-period; `per`, `orbL` (the orbit as a list).
* `exists_bc_of_twist`: σ-fixed classes are defined over `F_q` (descent).
* `F2`: for an indecomposable class `c` there is an indecomposable `w` over `F_q` with
  `dec(w_Ω) = orbit(c)`.
* `eq_of_bc_summand`: if `w, v` are indecomposable over `F_q` and `w_Ω` is a summand of `v_Ω`, then `v = w`
  (trace trick).
* `F1`: every indecomposable `w` over `F_q` has `dec(w_Ω) = orbit(c)` for some indecomposable `c`.
* `F3`: `w_Ω = v_Ω` for indecomposables `w, v` over `F_q` implies `w = v`.
-/

namespace QuiverMutation.KacThm

open Module ST Gabriel Matrix

noncomputable section

variable (p : ℕ) [hp : Fact p.Prime] {n : ℕ} {B0 : Mat n}

/-- The Frobenius twist `σ_{p^r}` of classes over `\bar F_p`. -/
abbrev twist (r : ℕ) (c : RepCl (Ω p) B0) : RepCl (Ω p) B0 := c.map (frob p r : Ω p →+* Ω p)

/-- Base change of classes over `F_{p^r}` to `\bar F_p`. -/
abbrev bc (r : ℕ) (w : RepCl (Fq p r) B0) : RepCl (Ω p) B0 := w.map (Fq p r).subtype

lemma RepCl.map_id {k : Type} [Field k] (c : RepCl k B0) : c.map (RingHom.id k) = c := by
  show RepCl.mk (ofM (MR.map (RingHom.id k) c.matForm)) = c
  have : MR.map (RingHom.id k) c.matForm = c.matForm := by funext q; ext; rfl
  rw [this, RepCl.mk_matForm]

lemma frob_comp_subtype (r : ℕ) :
    (frob p r : Ω p →+* Ω p).comp (Fq p r).subtype = (Fq p r).subtype := by
  ext x; exact (mem_Fq_iff_frob p).1 x.2

lemma twist_bc (r : ℕ) (w : RepCl (Fq p r) B0) : twist p r (bc p r w) = bc p r w := by
  simp only [twist, bc]; rw [RepCl.map_map, frob_comp_subtype]

lemma twist_twist (r s : ℕ) (c : RepCl (Ω p) B0) : twist p r (twist p s c) = twist p (r + s) c := by
  simp only [twist]; rw [RepCl.map_map]; congr 1
  ext x; exact (frob_add p r s x).symm

lemma twist_zero (c : RepCl (Ω p) B0) : twist p 0 c = c := by
  have : (frob p 0 : Ω p →+* Ω p) = RingHom.id _ := by ext x; exact frob_zero p x
  simp only [twist]; rw [this, RepCl.map_id]

lemma twist_iterate (r j : ℕ) (c : RepCl (Ω p) B0) : (twist p r)^[j] c = twist p (r * j) c := by
  induction j with
  | zero => simp [twist_zero]
  | succ j ih => rw [Function.iterate_succ_apply', ih, twist_twist, Nat.mul_succ, add_comm]

lemma twist_indec (r : ℕ) (c : RepCl (Ω p) B0) : (twist p r c).Indec ↔ c.Indec :=
  RepCl.indec_map_aut (frob p r) c

lemma twist_dim (r : ℕ) (c : RepCl (Ω p) B0) : (twist p r c).dim = c.dim := RepCl.dim_map _ c

lemma dec_twist (r : ℕ) (c : RepCl (Ω p) B0) : (twist p r c).dec = c.dec.map (twist p r) :=
  RepCl.dec_map_aut (frob p r) c

lemma twist_symm_twist (r : ℕ) (x : RepCl (Ω p) B0) :
    (x.map (frob p r : Ω p →+* Ω p)).map ((frob p r).symm : Ω p →+* Ω p) = x := by
  rw [RepCl.map_map]
  have : ((frob p r).symm : Ω p →+* Ω p).comp (frob p r : Ω p →+* Ω p) = RingHom.id _ := by
    ext y; simp
  rw [this, RepCl.map_id]

lemma twist_injective (r : ℕ) : Function.Injective (twist p r : RepCl (Ω p) B0 → RepCl (Ω p) B0) := by
  intro c c' h
  rw [← twist_symm_twist p r c, ← twist_symm_twist p r c']
  exact congrArg _ h

/-- Every class over `\bar F_p` has a finite Frobenius period. -/
theorem exists_twist_iterate_eq (r : ℕ) (c : RepCl (Ω p) B0) : ∃ s, 0 < s ∧ (twist p r)^[s] c = c := by
  classical
  set M := c.matForm
  obtain ⟨t, ht, hent⟩ := exists_mem_Fq_finset p
    (Finset.univ.biUnion fun q : ST.Arrow B0 => Finset.univ.image fun xy : Fin _ × Fin _ => M q xy.1 xy.2)
  refine ⟨t, Nat.pos_of_ne_zero ht, ?_⟩
  rw [twist_iterate]
  simp only [twist]
  conv_lhs => rw [← RepCl.mk_matForm c]
  rw [RepCl.map_mk]
  conv_rhs => rw [← RepCl.mk_matForm c]
  congr 2
  funext q; ext x y
  simp only [MR.map, Matrix.map_apply]
  have hx : M q x y ∈ Fq p t := hent _ (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _,
    Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩⟩)
  exact (mem_Fq_iff_frob p).1 (Fq_mono p (dvd_mul_left t r) hx)

/-- **Descent of classes**: a σ-fixed class is defined over `F_q`. -/
theorem exists_bc_of_twist {r : ℕ} (hr : r ≠ 0) {c : RepCl (Ω p) B0} (h : twist p r c = c) :
    ∃ w : RepCl (Fq p r) B0, bc p r w = c := by
  have h1 : Nonempty (RepIso (ofM c.matForm) (ofM (MR.map (frob p r : Ω p →+* Ω p) c.matForm))) := by
    apply RepCl.mk_eq_iff.1
    rw [RepCl.mk_matForm]
    exact h.symm
  obtain ⟨M', hM'⟩ := descent p hr c.matForm h1
  refine ⟨RepCl.mk (ofM M'), ?_⟩
  simp only [bc]
  rw [RepCl.map_mk]
  conv_rhs => rw [← RepCl.mk_matForm c]
  exact (RepCl.mk_eq_iff.2 hM').symm

/-! ### Exact periods and orbits -/

section Period

open Classical

variable (r : ℕ)

/-- The exact Frobenius period. -/
def per (c : RepCl (Ω p) B0) : ℕ := Nat.find (exists_twist_iterate_eq p r c)

lemma per_pos (c : RepCl (Ω p) B0) : 0 < per p r c := (Nat.find_spec (exists_twist_iterate_eq p r c)).1

lemma iterate_per (c : RepCl (Ω p) B0) : (twist p r)^[per p r c] c = c :=
  (Nat.find_spec (exists_twist_iterate_eq p r c)).2

lemma iterate_ne_of_lt (c : RepCl (Ω p) B0) {j : ℕ} (hj : 0 < j) (hjd : j < per p r c) :
    (twist p r)^[j] c ≠ c := fun h => Nat.find_min (exists_twist_iterate_eq p r c) hjd ⟨hj, h⟩

lemma iterate_mod (c : RepCl (Ω p) B0) (j : ℕ) :
    (twist p r)^[j] c = (twist p r)^[j % per p r c] c := by
  conv_lhs => rw [← Nat.mod_add_div j (per p r c)]
  rw [Function.iterate_add_apply]
  congr 1
  induction j / per p r c with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, Function.iterate_add_apply, iterate_per, ih]

lemma iterate_eq_self_iff (c : RepCl (Ω p) B0) (j : ℕ) :
    (twist p r)^[j] c = c ↔ per p r c ∣ j := by
  constructor
  · intro h
    rw [iterate_mod] at h
    by_contra hd
    exact iterate_ne_of_lt p r c (Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0))
      (Nat.mod_lt _ (per_pos p r c)) h
  · rintro ⟨m, rfl⟩
    rw [iterate_mod, Nat.mul_mod_right]; rfl

lemma iterate_injOn (c : RepCl (Ω p) B0) {j j' : ℕ} (hj : j < per p r c) (hj' : j' < per p r c)
    (h : (twist p r)^[j] c = (twist p r)^[j'] c) : j = j' := by
  wlog hlt : j < j' generalizing j j'
  · rcases lt_or_eq_of_le (not_lt.1 hlt) with h2 | h2
    · exact (this hj' hj h.symm h2).symm
    · exact h2.symm
  exfalso
  have : (twist p r)^[per p r c - j' + j] c = c := by
    rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel hj'.le,
      iterate_per]
  exact iterate_ne_of_lt p r c (by omega) (by omega) this

/-- The orbit of `c` as a list. -/
def orbL (c : RepCl (Ω p) B0) : List (RepCl (Ω p) B0) :=
  List.ofFn fun j : Fin (per p r c) => (twist p r)^[j] c

lemma orbL_nodup (c : RepCl (Ω p) B0) : (orbL p r c).Nodup :=
  List.nodup_ofFn.2 fun j j' h => Fin.ext (iterate_injOn p r c j.2 j'.2 h)

lemma mem_orbL {c x : RepCl (Ω p) B0} : x ∈ orbL p r c ↔ ∃ j, (twist p r)^[j] c = x := by
  simp only [orbL, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j % per p r c, Nat.mod_lt _ (per_pos p r c)⟩, (iterate_mod p r c j).symm⟩

lemma orbL_map_twist (c : RepCl (Ω p) B0) :
    ((orbL p r c).map (twist p r) : Multiset (RepCl (Ω p) B0)) = (orbL p r c : Multiset _) := by
  apply Multiset.coe_eq_coe.2
  obtain ⟨d, hd⟩ : ∃ d, per p r c = d + 1 := ⟨per p r c - 1, by have := per_pos p r c; omega⟩
  have h1 : (orbL p r c).map (twist p r) =
      List.ofFn fun j : Fin (per p r c) => (twist p r)^[(j : ℕ) + 1] c := by
    simp only [orbL, List.map_ofFn]
    congr 1; funext j
    simp [Function.iterate_succ_apply']
  rw [h1, orbL]
  generalize hP : per p r c = P at *
  subst hd
  rw [List.ofFn_succ' (fun j : Fin (d + 1) => (twist p r)^[(j : ℕ) + 1] c), List.ofFn_succ]
  simp only [Fin.val_last, Fin.val_zero, Function.iterate_zero, id_eq, Fin.coe_castSucc, Fin.val_succ]
  have hper : (twist p r)^[d + 1] c = c := by rw [← hP]; exact iterate_per p r c
  rw [hper, List.concat_eq_append]
  exact List.perm_append_singleton _ _

/-- A Frobenius-stable sub-multiset of an orbit is empty or the whole orbit. -/
lemma stable_sub_orbit (c : RepCl (Ω p) B0) {S : Multiset (RepCl (Ω p) B0)}
    (hS : S ≤ (orbL p r c : Multiset _)) (hT : S.map (twist p r) = S) (h0 : S ≠ 0) :
    S = (orbL p r c : Multiset _) := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero h0
  have hstep : ∀ y ∈ S, twist p r y ∈ S := fun y hy => hT ▸ Multiset.mem_map_of_mem _ hy
  have hiter : ∀ i y, y ∈ S → (twist p r)^[i] y ∈ S := by
    intro i
    induction i with
    | zero => intro y hy; exact hy
    | succ i ih => intro y hy; rw [Function.iterate_succ_apply']; exact hstep _ (ih y hy)
  obtain ⟨j, rfl⟩ := (mem_orbL p r).1 (Multiset.mem_coe.1 (Multiset.mem_of_le hS hx))
  apply le_antisymm hS
  rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (orbL_nodup p r c))]
  intro y hy
  obtain ⟨t, rfl⟩ := (mem_orbL p r).1 (Multiset.mem_coe.1 hy)
  have hle : j ≤ t + per p r c * j := le_add_left (Nat.le_mul_of_pos_left j (per_pos p r c))
  have := hiter (t + per p r c * j - j) _ hx
  rwa [← Function.iterate_add_apply, Nat.sub_add_cancel hle, Function.iterate_add_apply,
    (iterate_eq_self_iff p r c _).2 (dvd_mul_right _ _)] at this

lemma orbL_indec {c : RepCl (Ω p) B0} (hc : c.Indec) : ∀ x ∈ orbL p r c, x.Indec := by
  intro x hx
  obtain ⟨j, rfl⟩ := (mem_orbL p r).1 hx
  rw [twist_iterate, twist_indec]; exact hc

lemma orbL_dim {c x : RepCl (Ω p) B0} (hx : x ∈ orbL p r c) : x.dim = c.dim := by
  obtain ⟨j, rfl⟩ := (mem_orbL p r).1 hx
  rw [twist_iterate, twist_dim]

lemma length_orbL (c : RepCl (Ω p) B0) : (orbL p r c).length = per p r c := List.length_ofFn

end Period

/-! ### Proposition F -/

section PropF

/-- **F2**: the Frobenius orbit of an indecomposable class is the decomposition of the base change of an
indecomposable representation over `F_q`. -/
theorem F2 {r : ℕ} (hr : r ≠ 0) {c : RepCl (Ω p) B0} (hc : c.Indec) :
    ∃ w : RepCl (Fq p r) B0, w.Indec ∧ (bc p r w).dec = (orbL p r c : Multiset _) := by
  set X := sumClL (orbL p r c) with hX
  have hdecX : X.dec = (orbL p r c : Multiset _) := dec_sumClL _ (orbL_indec p r hc)
  have hTX : twist p r X = X := by
    apply RepCl.ext_dec
    rw [dec_twist, hdecX, Multiset.map_coe, orbL_map_twist]
  obtain ⟨w, hw⟩ := exists_bc_of_twist p hr hTX
  refine ⟨w, ?_, by rw [hw, hdecX]⟩
  have hne : (orbL p r c : Multiset (RepCl (Ω p) B0)) ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    rw [Multiset.coe_card, length_orbL] at this
    exact (per_pos p r c).ne' this
  induction w using Quotient.inductionOn with
  | h V =>
  change IsIndec V
  replace hw : bc p r (RepCl.mk V) = X := hw
  have hbc : ∀ Y : Rep (Fq p r) B0, (bc p r (RepCl.mk Y)).dec = 0 → Y.IsZero := by
    intro Y hY
    rw [← RepCl.dim_eq_zero_iff_dec, RepCl.dim_map] at hY
    exact isZero_iff_dimN.2 hY
  have hT : ∀ Y : Rep (Fq p r) B0,
      (bc p r (RepCl.mk Y)).dec.map (twist p r) = (bc p r (RepCl.mk Y)).dec := by
    intro Y; rw [← dec_twist, twist_bc]
  refine ⟨fun h0 => hne ?_, fun Y Z φ => ?_⟩
  · rw [← hdecX, ← hw]
    rw [← RepCl.dim_eq_zero_iff_dec, RepCl.dim_map]
    exact isZero_iff_dimN.1 h0
  · have h1 : RepCl.mk V = (RepCl.mk Y).add (RepCl.mk Z) := by
      rw [← RepCl.mk_sum]; exact RepCl.mk_eq_iff.2 ⟨φ⟩
    have h2 : X.dec = (bc p r (RepCl.mk Y)).dec + (bc p r (RepCl.mk Z)).dec := by
      rw [← hw, h1]
      simp only [bc]
      rw [RepCl.map_add, RepCl.dec_add]
    rw [hdecX] at h2
    by_cases hS : (bc p r (RepCl.mk Y)).dec = 0
    · exact Or.inl (hbc Y hS)
    · right
      have hle : (bc p r (RepCl.mk Y)).dec ≤ (orbL p r c : Multiset _) := by
        rw [h2]; exact Multiset.le_add_right _ _
      have heq := stable_sub_orbit p r c hle (hT Y) hS
      apply hbc Z
      have := h2
      rw [heq] at this
      exact (add_eq_left.1 this.symm)

/-- **Trace trick on classes**: if `w, v` are indecomposable over `F_q` and `w_Ω` is a direct summand of
`v_Ω`, then `v = w`. -/
theorem eq_of_bc_summand {r : ℕ} (hr : r ≠ 0) {w v : RepCl (Fq p r) B0} (hw : w.Indec) (hv : v.Indec)
    {R : RepCl (Ω p) B0} (h : bc p r v = (bc p r w).add R) : v = w := by
  classical
  set Mw := w.matForm with hMw
  set Mv := v.matForm with hMv
  have hw' : IsIndec (ofM Mw) := by
    have := hw; rw [← RepCl.mk_matForm w] at this; exact this
  have hv' : IsIndec (ofM Mv) := by
    have := hv; rw [← RepCl.mk_matForm v] at this; exact this
  have h2 : (bc p r w).add R =
      RepCl.mk ((ofM (MR.map (Fq p r).subtype Mw)).sum (Quotient.out R)) := by
    rw [RepCl.mk_sum, RepCl.mk_out]; rfl
  obtain ⟨φ⟩ := RepCl.mk_eq_iff.1 (h.trans h2 : RepCl.mk (ofM (MR.map (Fq p r).subtype Mv)) = _)
  let F : HomSp (ofM (MR.map (Fq p r).subtype Mw)) (ofM (MR.map (Fq p r).subtype Mv)) :=
    HomSp.comp φ.symm.hom (sumInl _ _)
  let G : HomSp (ofM (MR.map (Fq p r).subtype Mv)) (ofM (MR.map (Fq p r).subtype Mw)) :=
    HomSp.comp (sumFst _ _) φ.hom
  have hGF : HomSp.comp G F = HomSp.id _ := by
    apply HomSp.ext'
    intro i x
    simp [F, G]
  set Fm := matOfHom F
  set Gm := matOfHom G
  have hFm : IsHomM _ _ Fm := isHomM_matOfHom F
  have hGm : IsHomM _ _ Gm := isHomM_matOfHom G
  have hGFm : ∀ i, Gm i * Fm i = 1 := by
    intro i
    have := congrArg (fun f => matOfHom f i) hGF
    simpa [matOfHom_comp, matOfHom_id] using this
  -- a finite field containing all entries
  obtain ⟨t, ht, hent⟩ := exists_mem_Fq_finset p
    ((Finset.univ.biUnion fun i => Finset.univ.image fun xy : Fin _ × Fin _ => Fm i xy.1 xy.2) ∪
      (Finset.univ.biUnion fun i => Finset.univ.image fun xy : Fin _ × Fin _ => Gm i xy.1 xy.2))
  have hFent : ∀ i x y, Fm i x y ∈ Fq p (r * t) := fun i x y =>
    Fq_mono p (dvd_mul_left t r) (hent _ (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩⟩)))
  have hGent : ∀ i x y, Gm i x y ∈ Fq p (r * t) := fun i x y =>
    Fq_mono p (dvd_mul_left t r) (hent _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(x, y), Finset.mem_univ _, rfl⟩⟩)))
  haveI : NeZero (r * t) := ⟨mul_ne_zero hr ht⟩
  haveI : NeZero r := ⟨hr⟩
  have hKL : Fq p r ≤ Fq p (r * t) := Fq_mono p (dvd_mul_right r t)
  letI : Algebra (Fq p r) (Fq p (r * t)) := (Subfield.inclusion hKL).toAlgebra
  let FLm : VM (Fq p (r * t)) w.dim v.dim := fun i => Matrix.of fun x y => ⟨Fm i x y, hFent i x y⟩
  let GLm : VM (Fq p (r * t)) v.dim w.dim := fun i => Matrix.of fun x y => ⟨Gm i x y, hGent i x y⟩
  have hinj : ∀ {a b : ℕ} (A B : Matrix (Fin a) (Fin b) (Fq p (r * t))),
      A.map (Fq p (r * t)).subtype = B.map (Fq p (r * t)).subtype → A = B :=
    fun A B h => Matrix.map_injective Subtype.val_injective h
  have hFL : IsHomM (MR.map (algebraMap (Fq p r) (Fq p (r * t))) Mw)
      (MR.map (algebraMap (Fq p r) (Fq p (r * t))) Mv) FLm := by
    intro q; apply hinj
    rw [Matrix.map_mul, Matrix.map_mul]
    exact hFm q
  have hGL : IsHomM (MR.map (algebraMap (Fq p r) (Fq p (r * t))) Mv)
      (MR.map (algebraMap (Fq p r) (Fq p (r * t))) Mw) GLm := by
    intro q; apply hinj
    rw [Matrix.map_mul, Matrix.map_mul]
    exact hGm q
  have hGFL : ∀ i, GLm i * FLm i = 1 := by
    intro i; apply hinj
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    exact hGFm i
  obtain ⟨f, hf, g, hg, hgf⟩ := split_mono_of_ext hw' hFL hGL hGFL
  have hcomp : HomSp.comp (homOfM g hg) (homOfM f hf) = HomSp.id _ := by
    apply matOfHom_injective
    rw [matOfHom_comp, matOfHom_homOfM, matOfHom_homOfM, matOfHom_id]
    funext i; exact hgf i
  have hbij := split_iso hw' hv' (homOfM f hf) (homOfM g hg)
    (by rw [hcomp]; exact fun i => Function.bijective_id)
  have hiso := RepIso.ofBij (homOfM f hf) hbij
  rw [← RepCl.mk_matForm v, ← RepCl.mk_matForm w]
  exact (RepCl.mk_eq_iff.2 ⟨hiso⟩).symm

/-- **F1**: the base change of an indecomposable representation over `F_q` decomposes as one Frobenius orbit
of indecomposables over `ar F_p`, each with multiplicity one. -/
theorem F1 {r : ℕ} (hr : r ≠ 0) {w : RepCl (Fq p r) B0} (hw : w.Indec) :
    ∃ c : RepCl (Ω p) B0, c.Indec ∧ (bc p r w).dec = (orbL p r c : Multiset _) := by
  classical
  have hne : (bc p r w).dec ≠ 0 := by
    intro h0
    rw [← RepCl.dim_eq_zero_iff_dec, RepCl.dim_map] at h0
    exact hw.dim_ne_zero h0
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
  have hci := (bc p r w).dec_indec c hc
  obtain ⟨w', hw', hdec'⟩ := F2 p hr hci
  have hT : (bc p r w).dec.map (twist p r) = (bc p r w).dec := by rw [← dec_twist, twist_bc]
  have hsub : (orbL p r c : Multiset _) ≤ (bc p r w).dec := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.2 (orbL_nodup p r c))]
    intro x hx
    obtain ⟨j, rfl⟩ := (mem_orbL p r).1 (Multiset.mem_coe.1 hx)
    induction j with
    | zero => exact hc
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rw [← hT]
      exact Multiset.mem_map_of_mem _ (ih ((mem_orbL p r).2 ⟨j, rfl⟩))
  set R := RepCl.ofMs ((bc p r w).dec - (↑(orbL p r c) : Multiset (RepCl (Ω p) B0)))
  have hsplit : bc p r w = (bc p r w').add R := by
    apply RepCl.ext_dec
    rw [RepCl.dec_add, hdec', RepCl.dec_ofMs _ (fun x hx => (bc p r w).dec_indec x
      (Multiset.mem_of_le tsub_le_self hx)), add_tsub_cancel_of_le hsub]
  have := eq_of_bc_summand p hr hw' hw hsplit
  exact ⟨c, hci, by rw [this, hdec']⟩

/-- **F3**: indecomposables over `F_q` with isomorphic base changes are isomorphic. -/
theorem F3 {r : ℕ} (hr : r ≠ 0) {w v : RepCl (Fq p r) B0} (hw : w.Indec) (hv : v.Indec)
    (h : bc p r v = bc p r w) : v = w := by
  refine eq_of_bc_summand p hr hw hv (R := RepCl.zero) ?_
  rw [h]
  apply RepCl.ext_dec
  rw [RepCl.dec_add, RepCl.dec_zero, add_zero]

end PropF

end

end QuiverMutation.KacThm
