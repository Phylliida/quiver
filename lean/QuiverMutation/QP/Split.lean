import QuiverMutation.QP.Limits

/-!
# Splitting off one trivial pair (DWZ I, Lemmas 4.7 and 4.8)

Fix arrows `a : j → i`, `b : i → j` (`i ≠ j`) of a quiver without loops, a grading with `d a + d b = r`.
A potential is *`dd`-split* (DWZ, before Lemma 4.8) if it equals `ab + a u + v b + S'` with `u, v ∈ 𝔪^{dd+1}` and
`S'` involving neither `a` nor `b` (`SplitData dd`).

* `SplitData.step` (**DWZ Lemma 4.8**, graded): a `dd`-split potential is mapped by a graded unitriangular
  substitution of depth `dd` to a potential cyclically equivalent to a `(dd+1)`-split one.
* `SplitData.limit` (**DWZ Lemma 4.7**, graded): every `1`-split potential is right-equivalent, by a graded
  unitriangular automorphism, to `ab + S''` with `S''` involving neither `a` nor `b`.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k]

namespace CPA

variable {Q : Quiv V}

lemma IsCorner.left {i j : V} {f : CPA Q k} (h : IsCorner i j f) : ev i * f = f := by
  have := (isCorner_iff i j f).mp h
  rw [← this, ← mul_assoc, ← mul_assoc, ev_mul_self]

lemma IsCorner.right {i j : V} {f : CPA Q k} (h : IsCorner i j f) : f * ev j = f := by
  have := (isCorner_iff i j f).mp h
  rw [← this, mul_assoc, ev_mul_self]

lemma IsCorner.add {i j : V} {f g : CPA Q k} (hf : IsCorner i j f) (hg : IsCorner i j g) : IsCorner i j (f + g) :=
  fun p hp => by
    by_cases h : f.coeff p = 0
    · exact hg p (by simpa [h] using hp)
    · exact hf p h

lemma IsCorner.neg {i j : V} {f : CPA Q k} (hf : IsCorner i j f) : IsCorner i j (-f) :=
  fun p hp => hf p (by simpa using hp)

lemma IsCorner.sub {i j : V} {f g : CPA Q k} (hf : IsCorner i j f) (hg : IsCorner i j g) : IsCorner i j (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma IsCorner.smul {i j : V} {f : CPA Q k} (c : k) (hf : IsCorner i j f) : IsCorner i j (c • f) :=
  fun p hp => hf p (by intro h; apply hp; simp [h])

lemma isCorner_arr (a : Q.Arr) : IsCorner (Q.hd a) (Q.tl a) (arr a : CPA Q k) := by
  rw [isCorner_iff, ev_mul_arr, arr_mul_ev]

lemma coeff_ne_zero_of_lenComp {n : ℕ} {f : CPA Q k} {p : Path Q} (h : (lenComp n f).coeff p ≠ 0) :
    f.coeff p ≠ 0 := by
  intro h0; apply h; simp [h0]

lemma IsCorner.lenComp {i j : V} {f : CPA Q k} (n : ℕ) (hf : IsCorner i j f) : IsCorner i j (lenComp n f) :=
  fun p hp => hf p (coeff_ne_zero_of_lenComp hp)

lemma IsCorner.map {Q' : Quiv V} {i j : V} {f : CPA Q k} (x : SubstData Q Q' k) (hf : IsCorner i j f) :
    IsCorner i j (x.hom f) := by
  rw [isCorner_iff] at hf ⊢
  rw [← hf, map_mul, map_mul, x.hom_ev, x.hom_ev, ← mul_assoc, ← mul_assoc, ev_mul_self, mul_assoc, mul_assoc,
    ev_mul_self, ← mul_assoc]

lemma Avoids.add {A : Q.Arr → Prop} {f g : CPA Q k} (hf : Avoids A f) (hg : Avoids A g) : Avoids A (f + g) :=
  fun p hp => by
    by_cases h : f.coeff p = 0
    · exact hg p (by simpa [h] using hp)
    · exact hf p h

lemma Avoids.neg {A : Q.Arr → Prop} {f : CPA Q k} (hf : Avoids A f) : Avoids A (-f) :=
  fun p hp => hf p (by simpa using hp)

lemma Avoids.sub {A : Q.Arr → Prop} {f g : CPA Q k} (hf : Avoids A f) (hg : Avoids A g) : Avoids A (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma Avoids.smul {A : Q.Arr → Prop} {f : CPA Q k} (c : k) (hf : Avoids A f) : Avoids A (c • f) :=
  fun p hp => hf p (by intro h; apply hp; simp [h])

lemma Avoids.mul {A : Q.Arr → Prop} {f g : CPA Q k} (hf : Avoids A f) (hg : Avoids A g) : Avoids A (f * g) := by
  intro p hp c hc
  rw [coeff_mul] at hp
  obtain ⟨n, _, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have hw : p.w = (p.take n).w ++ (p.drop n).w := by simp
  rw [hw, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hf _ (left_ne_zero_of_mul hn) c hc
  · exact hg _ (right_ne_zero_of_mul hn) c hc

lemma Avoids.lenComp {A : Q.Arr → Prop} {f : CPA Q k} (n : ℕ) (hf : Avoids A f) : Avoids A (lenComp n f) :=
  fun p hp => hf p (coeff_ne_zero_of_lenComp hp)

lemma isHomog_lenComp {G : Type} [AddCommGroup G] {d : Q.Arr → G} {g : G} {f : CPA Q k} (n : ℕ)
    (hf : IsHomog d g f) : IsHomog d g (lenComp n f) :=
  fun p hp => hf p (coeff_ne_zero_of_lenComp hp)

lemma lenComp_mem {f : CPA Q k} (n : ℕ) : lenComp n f ∈ (M n : Submodule k (CPA Q k)) := by
  intro p hp; simp only [coeff_lenComp]; rw [if_neg (by omega)]

lemma sub_lenComp_mem {n : ℕ} {f : CPA Q k} (hf : f ∈ (M n : Submodule k (CPA Q k))) :
    f - lenComp n f ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
  intro p hp
  simp only [coeff_sub, coeff_lenComp]
  by_cases h : p.len = n
  · rw [if_pos h, sub_self]
  · rw [if_neg h, sub_zero]; exact hf p (by omega)

end CPA

section Pair

variable {Q : Quiv V} {G : Type} [AddCommGroup G] [DecidableEq G] {d : Q.Arr → G} {r : G}

/-- The substitution changing only the arrows `a` and `b`. -/
noncomputable def abSubst (a b : Q.Arr) (xa xb : CPA Q k) (hxa : xa ∈ (M 1 : Submodule k (CPA Q k)))
    (hxac : IsCorner (Q.hd a) (Q.tl a) xa) (hxb : xb ∈ (M 1 : Submodule k (CPA Q k)))
    (hxbc : IsCorner (Q.hd b) (Q.tl b) xb) : SubstData Q Q k where
  x c := if c = a then xa else if c = b then xb else arr c
  mem c := by
    split_ifs
    · exact hxa
    · exact hxb
    · exact arr_mem_M_one c
  left c := by
    split_ifs with h1 h2
    · subst h1; exact hxac.left
    · subst h2; exact hxbc.left
    · exact ev_mul_arr c
  right c := by
    split_ifs with h1 h2
    · subst h1; exact hxac.right
    · subst h2; exact hxbc.right
    · exact arr_mul_ev c

section AbSubst

variable {a b : Q.Arr} {xa xb : CPA Q k} {hxa : xa ∈ (M 1 : Submodule k (CPA Q k))}
  {hxac : IsCorner (Q.hd a) (Q.tl a) xa} {hxb : xb ∈ (M 1 : Submodule k (CPA Q k))}
  {hxbc : IsCorner (Q.hd b) (Q.tl b) xb}

lemma abSubst_a : (abSubst a b xa xb hxa hxac hxb hxbc).hom (arr a) = xa := by
  rw [hom_arr]; simp [abSubst]

lemma abSubst_b (hab : a ≠ b) : (abSubst a b xa xb hxa hxac hxb hxbc).hom (arr b) = xb := by
  rw [hom_arr]; simp [abSubst, Ne.symm hab]

lemma abSubst_fix {f : CPA Q k} (hf : Avoids (fun c => c = a ∨ c = b) f) :
    (abSubst a b xa xb hxa hxac hxb hxbc).hom f = f :=
  hom_eq_self_of_avoids _ (fun c hc => by
    simp only [not_or] at hc
    simp [abSubst, hc.1, hc.2]) hf

lemma abSubst_isGraded (hxag : IsHomog d (d a) xa) (hxbg : IsHomog d (d b) xb) :
    (abSubst a b xa xb hxa hxac hxb hxbc).IsGraded d d := by
  intro c
  simp only [abSubst]
  split_ifs with h1 h2
  · subst h1; exact hxag
  · subst h2; exact hxbg
  · exact isHomog_arr c

lemma abSubst_depth {dd : ℕ} (hxa' : xa - arr a ∈ (M (dd + 1) : Submodule k (CPA Q k)))
    (hxb' : xb - arr b ∈ (M (dd + 1) : Submodule k (CPA Q k))) :
    (abSubst a b xa xb hxa hxac hxb hxbc).IsDepth dd := by
  intro c
  simp only [abSubst]
  split_ifs with h1 h2
  · subst h1; exact hxa'
  · subst h2; exact hxb'
  · simp

end AbSubst

variable (a b : Q.Arr)

/-- A `dd`-split potential `ab + a u + v b + S'` (DWZ, before Lemma 4.8). -/
structure SplitData (d : Q.Arr → G) (r : G) (dd : ℕ) where
  /-- `u` -/
  u : CPA Q k
  /-- `v` -/
  v : CPA Q k
  /-- the part avoiding `a, b` -/
  S' : CPA Q k
  hu : u ∈ (M (dd + 1) : Submodule k (CPA Q k))
  hv : v ∈ (M (dd + 1) : Submodule k (CPA Q k))
  huc : IsCorner (Q.tl a) (Q.hd a) u
  hvc : IsCorner (Q.hd a) (Q.tl a) v
  hug : IsHomog d (d b) u
  hvg : IsHomog d (d a) v
  hSp : S'.IsPot
  hSa : Avoids (fun c => c = a ∨ c = b) S'
  hSg : IsHomog d r S'

namespace SplitData

variable {a b}

/-- The potential `ab + a u + v b + S'`. -/
def assemble {dd : ℕ} (st : SplitData (k := k) a b d r dd) : CPA Q k :=
  arr a * arr b + arr a * st.u + st.v * arr b + st.S'

end SplitData

end Pair

lemma rotate_two {α : Type} (a b : α) (n : ℕ) : [a, b].rotate n = [a, b] ∨ [a, b].rotate n = [b, a] := by
  rw [← List.rotate_mod]
  have : n % [a, b].length < 2 := by simp; omega
  interval_cases h : n % [a, b].length <;> simp

section Step

variable {Q : Quiv V} {G : Type} [AddCommGroup G] [DecidableEq G] {d : Q.Arr → G} {r : G}
  {a b : Q.Arr} (hQ : Q.NoLoops) (hab : a ≠ b) (h1 : Q.tl a = Q.hd b) (h2 : Q.tl b = Q.hd a)
  (hr : d a + d b = r)
include hQ hab h1 h2 hr

/-- **DWZ Lemma 4.8** (graded, with `2dd` weakened to `dd + 1`): a `dd`-split potential is mapped by a graded
unitriangular substitution of depth `dd` to a potential cyclically equivalent to a `(dd+1)`-split one, the
difference lying in `𝔪^{dd+2}`. -/
theorem SplitData.step {dd : ℕ} (hdd : 1 ≤ dd) (st : SplitData (k := k) a b d r dd) :
    ∃ φ : SubstData Q Q k, φ.IsDepth dd ∧ φ.IsGraded d d ∧ ∃ st' : SplitData (k := k) a b d r (dd + 1),
      CycEquiv (φ.hom st.assemble) st'.assemble ∧
      φ.hom st.assemble - st'.assemble ∈ (M (dd + 2) : Submodule k (CPA Q k)) := by
  have huc' : IsCorner (Q.hd b) (Q.tl b) st.u := by have := st.huc; rw [h1, ← h2] at this; exact this
  have hxa : arr a - st.v ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.sub_mem _ (arr_mem_M_one a) (M_anti (by omega) st.hv)
  have hxb : arr b - st.u ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.sub_mem _ (arr_mem_M_one b) (M_anti (by omega) st.hu)
  set φ := abSubst a b (arr a - st.v) (arr b - st.u) hxa ((isCorner_arr a).sub st.hvc) hxb
    ((isCorner_arr b).sub huc')
  have hφa : φ.hom (arr a) = arr a - st.v := abSubst_a
  have hφb : φ.hom (arr b) = arr b - st.u := abSubst_b hab
  have hφS : φ.hom st.S' = st.S' := abSubst_fix st.hSa
  have hdepth : φ.IsDepth dd := abSubst_depth (by simpa using (M (dd + 1) : Submodule k (CPA Q k)).neg_mem st.hv)
    (by simpa using (M (dd + 1) : Submodule k (CPA Q k)).neg_mem st.hu)
  have hgr : φ.IsGraded d d := abSubst_isGraded ((isHomog_arr a).sub st.hvg) ((isHomog_arr b).sub st.hug)
  refine ⟨φ, hdepth, hgr, ?_⟩
  set u' := φ.hom st.u - st.u with hu'
  set v' := φ.hom st.v - st.v with hv'
  have hu'M : u' ∈ (M (dd + 1 + dd) : Submodule k (CPA Q k)) := depth_approx hdepth st.hu
  have hv'M : v' ∈ (M (dd + 1 + dd) : Submodule k (CPA Q k)) := depth_approx hdepth st.hv
  have hu'c : IsCorner (Q.tl a) (Q.hd a) u' := (st.huc.map φ).sub st.huc
  have hv'c : IsCorner (Q.hd a) (Q.tl a) v' := (st.hvc.map φ).sub st.hvc
  have hu'g : IsHomog d (d b) u' := (hgr.hom _ _ st.hug).sub st.hug
  have hv'g : IsHomog d (d a) v' := (hgr.hom _ _ st.hvg).sub st.hvg
  set S₁ := -(st.v * st.u + st.v * u' + v' * st.u) with hS₁
  have key : φ.hom st.assemble = arr a * arr b + arr a * u' + v' * arr b + S₁ + st.S' := by
    have eu : φ.hom st.u = st.u + u' := by rw [hu']; abel
    have ev' : φ.hom st.v = st.v + v' := by rw [hv']; abel
    simp only [SplitData.assemble, map_add, map_mul, hφa, hφb, hφS, eu, ev', hS₁]
    noncomm_ring
  have hS₁M : S₁ ∈ (M (2 * dd + 2) : Submodule k (CPA Q k)) := by
    refine Submodule.neg_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_)
    · exact M_anti (by omega) (mul_mem_M st.hv st.hu)
    · exact M_anti (by omega) (mul_mem_M st.hv hu'M)
    · exact M_anti (by omega) (mul_mem_M hv'M st.hu)
  have hS₁c : IsCorner (Q.hd a) (Q.hd a) S₁ :=
    ((st.hvc.mul st.huc).add (st.hvc.mul hu'c)).add (hv'c.mul st.huc) |>.neg
  have hS₁p : S₁.IsPot := isPot_of_corner hS₁c (M_anti (by omega) hS₁M)
  have hS₁g : IsHomog d r S₁ := by
    rw [← hr]
    exact (((st.hvg.mul st.hug).add (st.hvg.mul hu'g)).add (hv'g.mul st.hug)).neg
  set S₁₀ := pushF (rho a b) S₁ with hS₁₀
  have hdec : S₁₀ = arr a * stripA a S₁₀ + stripB a b S₁₀ * arr b + avoidPart a b S₁₀ := decomp_eq a b hab hS₁p
  have hS₁₀M : S₁₀ ∈ (M (2 * dd + 2) : Submodule k (CPA Q k)) := pushF_mem (rho_mem_orbit a b) hS₁M
  have hS₁₀p : S₁₀.IsPot := hS₁p.pushF (rho_mem_orbit a b)
  have hS₁₀g : IsHomog d r S₁₀ := hS₁g.pushF (rho_deg a b d)
  have hrb : r - d a = d b := by rw [← hr]; abel
  have hra : r - d b = d a := by rw [← hr]; abel
  have hU₁c : IsCorner (Q.tl a) (Q.hd a) (stripA a S₁₀) := stripA_corner a hS₁₀p
  have hV₁c : IsCorner (Q.hd a) (Q.tl a) (stripB a b S₁₀) := by
    have := stripB_corner a b hS₁₀p; rw [h2, ← h1] at this; exact this
  refine ⟨⟨u' + stripA a S₁₀, v' + stripB a b S₁₀, st.S' + avoidPart a b S₁₀,
    Submodule.add_mem _ (M_anti (by omega) hu'M) (stripA_mem a (M_anti (by omega) hS₁₀M)),
    Submodule.add_mem _ (M_anti (by omega) hv'M) (stripB_mem a b (M_anti (by omega) hS₁₀M)),
    hu'c.add hU₁c, hv'c.add hV₁c,
    hu'g.add (hrb ▸ stripA_homog a hS₁₀g), hv'g.add (hra ▸ stripB_homog a b hS₁₀g),
    st.hSp.add (avoidPart_isPot a b hS₁₀p), st.hSa.add (avoids_avoidPart a b S₁₀),
    st.hSg.add (avoidPart_homog a b hS₁₀g)⟩, ?_, ?_⟩
  · have e : φ.hom st.assemble - (arr a * arr b + arr a * (u' + stripA a S₁₀) + (v' + stripB a b S₁₀) * arr b +
        (st.S' + avoidPart a b S₁₀)) = S₁ - S₁₀ := by
      conv_rhs => rw [hdec]
      rw [key]; noncomm_ring
    show φ.hom st.assemble - _ ∈ _
    simp only [SplitData.assemble] at e ⊢
    rw [e]
    exact (cycEquiv_pushF (rho_mem_orbit a b) hS₁p).symm
  · have e : φ.hom st.assemble - (arr a * arr b + arr a * (u' + stripA a S₁₀) + (v' + stripB a b S₁₀) * arr b +
        (st.S' + avoidPart a b S₁₀)) = S₁ - S₁₀ := by
      conv_rhs => rw [hdec]
      rw [key]; noncomm_ring
    simp only [SplitData.assemble] at e ⊢
    rw [e]
    exact M_anti (by omega) (Submodule.sub_mem _ hS₁M hS₁₀M)

lemma SplitData.assemble_mem {dd : ℕ} (st : SplitData (k := k) a b d r dd) :
    st.assemble ∈ (M 2 : Submodule k (CPA Q k)) := by
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) (st.hSp.mem_M_two hQ)
  · exact mul_mem_M (arr_mem_M_one a) (arr_mem_M_one b)
  · exact M_anti (by omega) (mul_mem_M (arr_mem_M_one a) st.hu)
  · exact M_anti (by omega) (mul_mem_M st.hv (arr_mem_M_one b))

/-- **DWZ Lemma 4.7** (graded, one pair): every `1`-split potential is mapped by a graded unitriangular
substitution to a potential cyclically equivalent to `ab + S''` with `S''` involving neither `a` nor `b`. The
substitution is the limit of the compositions `φₙ ∘ ⋯ ∘ φ₁` of the substitutions of Lemma 4.8. -/
theorem SplitData.limit (st0 : SplitData (k := k) a b d r 1) :
    ∃ Φ : SubstData Q Q k, Φ.IsUnitri ∧ Φ.IsGraded d d ∧ ∃ S'' : CPA Q k, S''.IsPot ∧
      Avoids (fun c => c = a ∨ c = b) S'' ∧ IsHomog d r S'' ∧
      CycEquiv (Φ.hom st0.assemble) (arr a * arr b + S'') := by
  have hstep := fun (dd : ℕ) (hdd : 1 ≤ dd) (st : SplitData (k := k) a b d r dd) =>
    SplitData.step hQ hab h1 h2 hr hdd st
  choose φf hφd hφg stf hcyc hclose using hstep
  let seq : (n : ℕ) → SplitData (k := k) a b d r (n + 1) := fun n =>
    Nat.rec (motive := fun n => SplitData (k := k) a b d r (n + 1)) st0 (fun n st => stf (n + 1) (by omega) st) n
  let φs : ℕ → SubstData Q Q k := fun n => φf (n + 1) (by omega) (seq n)
  let Φ : ℕ → SubstData Q Q k := fun n => Nat.rec (SubstData.id Q k) (fun n Φn => SubstData.comp (φs n) Φn) n
  have hΦs : ∀ n, Φ (n + 1) = SubstData.comp (φs n) (Φ n) := fun n => rfl
  have hconv2 : ∀ n c, (Φ (n + 1)).x c - (Φ n).x c ∈ (M (n + 2) : Submodule k (CPA Q k)) := by
    intro n c
    rw [hΦs]
    show (φs n).hom ((Φ n).x c) - (Φ n).x c ∈ _
    have := depth_approx (hφd (n + 1) (by omega) (seq n)) ((Φ n).mem c)
    exact M_anti (by omega) this
  have hconv : ∀ n c, (Φ (n + 1)).x c - (Φ n).x c ∈ (M (n + 1) : Submodule k (CPA Q k)) :=
    fun n c => M_anti (by omega) (hconv2 n c)
  have hunit : ∀ n c, (Φ n).x c - arr c ∈ (M 2 : Submodule k (CPA Q k)) := by
    intro n c
    induction n with
    | zero => show arr c - arr c ∈ _; simp
    | succ n ih =>
      have e : (Φ (n + 1)).x c - arr c = ((Φ (n + 1)).x c - (Φ n).x c) + ((Φ n).x c - arr c) := by abel
      rw [e]
      exact Submodule.add_mem _ (M_anti (by omega) (hconv2 n c)) ih
  have hgrad : ∀ n, (Φ n).IsGraded d d := by
    intro n
    induction n with
    | zero => exact isGraded_id d
    | succ n ih => rw [hΦs]; exact (hφg (n + 1) (by omega) (seq n)).comp ih
  set Φinf := limData Φ hconv with hΦinf
  refine ⟨Φinf, fun c => ?_, isGraded_limData Φ hconv hgrad, ?_⟩
  · have e : Φinf.x c - arr c = (Φinf.x c - (Φ 1).x c) + ((Φ 1).x c - arr c) := by abel
    rw [e]
    exact Submodule.add_mem _ (limData_close Φ hconv 1 c) (hunit 1 c)
  -- potentials
  set X := st0.assemble
  let S : ℕ → CPA Q k := fun n => (seq n).assemble
  have hcycn : ∀ n, CycEquiv ((Φ n).hom X) (S n) := by
    intro n
    induction n with
    | zero =>
      show CycEquiv ((SubstData.id Q k).hom X) X
      rw [id_hom]; exact CycEquiv.refl _
    | succ n ih =>
      rw [hΦs, comp_hom, AlgHom.comp_apply]
      exact (ih.map (φs n)).trans (hcyc (n + 1) (by omega) (seq n))
  have hSc : ∀ n, S (n + 1) - S n ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
    intro n
    have e1 := hclose (n + 1) (by omega) (seq n)
    have e2 := depth_approx (hφd (n + 1) (by omega) (seq n)) (SplitData.assemble_mem hQ hab h1 h2 hr (seq n))
    have e : S (n + 1) - S n = -((φs n).hom (S n) - S (n + 1)) + ((φs n).hom (S n) - S n) := by abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (M_anti (by omega) e1)) (M_anti (by omega) e2)
  set Sinf := limSeq S
  have hcycInf : CycEquiv (Φinf.hom X) Sinf := by
    have hmem : Φinf.hom X - Sinf ∈ cl (cl ((Submodule.span k (cycGen : Set (CPA Q k)) : Submodule k _) :
        Set (CPA Q k))) := by
      intro N
      refine ⟨(Φ N).hom X - S N, hcycn N, ?_⟩
      have e : Φinf.hom X - Sinf - ((Φ N).hom X - S N) = (Φinf.hom X - (Φ N).hom X) - (Sinf - S N) := by abel
      rw [e]
      exact M_anti (Nat.le_succ N) (Submodule.sub_mem _ (limData_hom_close Φ hconv N X) (limSeq_sub_mem hSc N))
    rw [cl_cl] at hmem
    exact hmem
  let S' : ℕ → CPA Q k := fun n => (seq n).S'
  have hS'c : ∀ n, S' (n + 1) - S' n ∈ (M (n + 1) : Submodule k (CPA Q k)) := by
    intro n
    have e : S' (n + 1) - S' n = (S (n + 1) - S n) - arr a * ((seq (n + 1)).u - (seq n).u) -
        ((seq (n + 1)).v - (seq n).v) * arr b := by
      simp only [S, S', SplitData.assemble]; noncomm_ring
    rw [e]
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (hSc n) ?_) ?_
    · exact M_anti (by omega) (mul_mem_M_left _ (Submodule.sub_mem _ (M_anti (by omega) (seq (n + 1)).hu) (seq n).hu))
    · exact M_anti (by omega) (mul_mem_M_right _ (Submodule.sub_mem _ (M_anti (by omega) (seq (n + 1)).hv) (seq n).hv))
  set S'' := limSeq S'
  have hSinf : Sinf = arr a * arr b + S'' := by
    refine eq_of_forall_mem_M fun N => ?_
    have e : Sinf - (arr a * arr b + S'') = (Sinf - S N) + (arr a * (seq N).u + (seq N).v * arr b) -
        (S'' - S' N) := by
      simp only [S, S', SplitData.assemble]; noncomm_ring
    rw [e]
    refine M_anti (Nat.le_succ N) (Submodule.sub_mem _ (Submodule.add_mem _ (limSeq_sub_mem hSc N) ?_)
      (limSeq_sub_mem hS'c N))
    exact Submodule.add_mem _ (M_anti (by omega) (mul_mem_M (arr_mem_M_one a) (seq N).hu))
      (M_anti (by omega) (mul_mem_M (seq N).hv (arr_mem_M_one b)))
  refine ⟨S'', isPot_limSeq fun n => (seq n).hSp, avoids_limSeq fun n => (seq n).hSa,
    isHomog_limSeq fun n => (seq n).hSg, ?_⟩
  rw [← hSinf]; exact hcycInf


/-- The cyclic path `ab`. -/
def pathAB : Path Q := (Path.ofArr a).comp (Path.ofArr b) h1

omit hQ hab hr in
lemma pathAB_isCyc : (pathAB h1).IsCyc := ⟨h2.symm, by simp [pathAB, Path.len_comp]⟩

omit hQ hr in
/-- The coefficient of `ab` in the push-forward is the orbit sum of `ab`. -/
lemma pushF_coeff_pathAB {S : CPA Q k} (hS : S.IsPot) :
    (pushF (rho a b) S).coeff (pathAB h1) = osum S (pathAB h1) := by
  have hc := cycEquiv_pushF (rho_mem_orbit a b) hS
  rw [cycEquiv_iff_osum (hS.pushF (rho_mem_orbit a b)) hS] at hc
  rw [← hc _ (pathAB_isCyc h1 h2), osum, Finset.sum_eq_single (pathAB h1)]
  · intro x hx hne
    obtain ⟨n, hn⟩ := mem_orbit_w (pathAB_isCyc h1 h2) hx
    have hxc := isCyc_of_mem_orbit (pathAB_isCyc h1 h2) hx
    simp only [pathAB, Path.comp_w, Path.ofArr, List.singleton_append] at hn
    rcases rotate_two a b n with h | h
    · exact absurd ((hxc.ext (pathAB_isCyc h1 h2) (by rw [hn, h]; rfl))) hne
    · by_contra h0
      obtain ⟨w, hw⟩ := (pushF_rho_support a b hS h0).1 (by rw [hn, h]; simp)
      rw [hn, h] at hw
      simp at hw
      exact hab hw.1.symm
  · intro h; exact absurd (self_mem_orbit _) h

/-- **The initial step**: if the orbit sum of `ab` in `S` is nonzero, a graded change of arrows maps `S` to a
potential cyclically equivalent to a `1`-split one. -/
theorem pairStep {S : CPA Q k} (hS : S.IsPot) (hSg : IsHomog d r S) (hc : osum S (pathAB h1) ≠ 0) :
    ∃ ψ : SubstData Q Q k, Function.Bijective ψ.hom ∧ ψ.IsGraded d d ∧
      ∃ st0 : SplitData (k := k) a b d r 1, CycEquiv (ψ.hom S) st0.assemble := by
  have hrb : r - d a = d b := by rw [← hr]; abel
  have hra : r - d b = d a := by rw [← hr]; abel
  set T₀ := pushF (rho a b) S with hT₀
  have hT₀p : T₀.IsPot := hS.pushF (rho_mem_orbit a b)
  have hT₀M : T₀ ∈ (M 2 : Submodule k (CPA Q k)) := hT₀p.mem_M_two hQ
  have hT₀g : IsHomog d r T₀ := hSg.pushF (rho_deg a b d)
  set U := stripA a T₀ with hU
  set Vv := stripB a b T₀ with hVv
  set S' := avoidPart a b T₀ with hS'
  have hdec : T₀ = arr a * U + Vv * arr b + S' := decomp_eq a b hab hS
  have hUM : U ∈ (M 1 : Submodule k (CPA Q k)) := stripA_mem a hT₀M
  have hVM : Vv ∈ (M 1 : Submodule k (CPA Q k)) := stripB_mem a b hT₀M
  have hUc : IsCorner (Q.tl a) (Q.hd a) U := stripA_corner a hT₀p
  have hVc : IsCorner (Q.hd a) (Q.tl a) Vv := by
    have := stripB_corner a b hT₀p; rw [h2, ← h1] at this; exact this
  have hUg : IsHomog d (d b) U := hrb ▸ stripA_homog a hT₀g
  have hVg : IsHomog d (d a) Vv := hra ▸ stripB_homog a b hT₀g
  set c := U.coeff (Path.ofArr b) with hcdef
  have hc' : c ≠ 0 := by
    have e : c = T₀.coeff (pathAB h1) := by
      simp only [hcdef, hU, stripA, pathAB]
      rw [dif_pos (show Q.tl a = (Path.ofArr b).hd from h1)]
    rw [e, hT₀, pushF_coeff_pathAB hab h1 h2 hS]; exact hc
  have hab' : ∀ x : Q.Arr, Q.hd x = Q.hd a → x ≠ b := by
    rintro x hx rfl; exact hQ a (hx.symm.trans h1.symm)
  -- A' and B''
  set A' := lenComp 1 Vv with hA'
  set B'' := lenComp 1 U - c • arr b with hB''
  have hA'M : A' ∈ (M 1 : Submodule k (CPA Q k)) := lenComp_mem 1
  have hA'c : IsCorner (Q.hd a) (Q.tl a) A' := hVc.lenComp 1
  have hA'g : IsHomog d (d a) A' := isHomog_lenComp 1 hVg
  have hA'a : Avoids (fun e => e = a ∨ e = b) A' := by
    intro p hp e he hab2
    have hlen : p.len = 1 := by
      by_contra hne; apply hp; simp [hA', coeff_lenComp, hne]
    obtain ⟨x, rfl⟩ := Path.eq_ofArr_of_len_one hlen
    have hV0 : Vv.coeff (Path.ofArr x) ≠ 0 := coeff_ne_zero_of_lenComp hp
    simp only [Path.ofArr, List.mem_singleton] at he
    rw [he] at hab2
    rcases hab2 with hx | hx
    · exact stripB_not_mem a b hV0 (by simp [Path.ofArr, hx])
    · exact hab' _ (hVc _ hV0).1 hx
  have hB''M : B'' ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.sub_mem _ (lenComp_mem 1) (Submodule.smul_mem _ _ (arr_mem_M_one b))
  have hUc' : IsCorner (Q.hd b) (Q.tl b) U := by rw [← h1, h2]; exact hUc
  have hB''c : IsCorner (Q.hd b) (Q.tl b) B'' := (hUc'.lenComp 1).sub ((isCorner_arr b).smul c)
  have hB''g : IsHomog d (d b) B'' := (isHomog_lenComp 1 hUg).sub ((isHomog_arr b).smul c)
  have hB''a : Avoids (fun e => e = a ∨ e = b) B'' := by
    intro p hp e he hab2
    have hlen : p.len = 1 := by
      by_contra hne; apply hp
      have h0 : (arr b : CPA Q k).coeff p = 0 := by
        rw [arr, coeff_single, if_neg]; rintro rfl; exact hne rfl
      simp [hB'', coeff_lenComp, hne, h0]
    obtain ⟨y, rfl⟩ := Path.eq_ofArr_of_len_one hlen
    simp only [Path.ofArr, List.mem_singleton] at he
    rw [he] at hab2
    rcases hab2 with hy | hy
    · apply hp
      rw [hy]
      have hU0 : U.coeff (Path.ofArr a) = 0 := by
        by_contra hne; exact hQ a (hUc _ hne).1
      simp [hB'', coeff_lenComp, hU0, coeff_arr_ofArr, Ne.symm hab]
    · apply hp
      rw [hy]
      simp [hB'', coeff_lenComp, hcdef, coeff_arr_ofArr]
  -- the change of arrows ψ and its inverse φ
  have hψa : arr a - c⁻¹ • A' ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.sub_mem _ (arr_mem_M_one a) (Submodule.smul_mem _ _ hA'M)
  have hψb : c⁻¹ • (arr b - B'') ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (arr_mem_M_one b) hB''M)
  have hφa : arr a + c⁻¹ • A' ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.add_mem _ (arr_mem_M_one a) (Submodule.smul_mem _ _ hA'M)
  have hφb : c • arr b + B'' ∈ (M 1 : Submodule k (CPA Q k)) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (arr_mem_M_one b)) hB''M
  set ψ := abSubst a b (arr a - c⁻¹ • A') (c⁻¹ • (arr b - B'')) hψa ((isCorner_arr a).sub (hA'c.smul _)) hψb
    (((isCorner_arr b).sub hB''c).smul _) with hψ
  set φ := abSubst a b (arr a + c⁻¹ • A') (c • arr b + B'') hφa ((isCorner_arr a).add (hA'c.smul _)) hφb
    (((isCorner_arr b).smul _).add hB''c) with hφ
  have hψA : ψ.hom A' = A' := abSubst_fix hA'a
  have hψB : ψ.hom B'' = B'' := abSubst_fix hB''a
  have hφA : φ.hom A' = A' := abSubst_fix hA'a
  have hφB : φ.hom B'' = B'' := abSubst_fix hB''a
  have hψ_a : ψ.hom (arr a) = arr a - c⁻¹ • A' := abSubst_a
  have hψ_b : ψ.hom (arr b) = c⁻¹ • (arr b - B'') := abSubst_b hab
  have hφ_a : φ.hom (arr a) = arr a + c⁻¹ • A' := abSubst_a
  have hφ_b : φ.hom (arr b) = c • arr b + B'' := abSubst_b hab
  have hcomp1 : SubstData.comp φ ψ = SubstData.id Q k := by
    refine SubstData.ext (funext fun e => ?_)
    show φ.hom (ψ.x e) = arr e
    by_cases hea : e = a
    · subst hea
      rw [show ψ.x e = arr e - c⁻¹ • A' from by simp [hψ, abSubst], map_sub, map_smul, hφ_a, hφA]
      abel
    · by_cases heb : e = b
      · subst heb
        rw [show ψ.x e = c⁻¹ • (arr e - B'') from by simp [hψ, abSubst, hea], map_smul, map_sub, hφ_b, hφB,
          add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hc', one_smul]
      · rw [show ψ.x e = arr e from by simp [hψ, abSubst, hea, heb], hom_arr]
        simp [hφ, abSubst, hea, heb]
  have hcomp2 : SubstData.comp ψ φ = SubstData.id Q k := by
    refine SubstData.ext (funext fun e => ?_)
    show ψ.hom (φ.x e) = arr e
    by_cases hea : e = a
    · subst hea
      rw [show φ.x e = arr e + c⁻¹ • A' from by simp [hφ, abSubst], map_add, map_smul, hψ_a, hψA]
      abel
    · by_cases heb : e = b
      · subst heb
        rw [show φ.x e = c • arr e + B'' from by simp [hφ, abSubst, hea], map_add, map_smul, hψ_b, hψB,
          smul_smul, mul_inv_cancel₀ hc', one_smul, sub_add_cancel]
      · rw [show φ.x e = arr e from by simp [hφ, abSubst, hea, heb], hom_arr]
        simp [hψ, abSubst, hea, heb]
  have hbij : Function.Bijective ψ.hom := by
    have h1' : φ.hom.comp ψ.hom = AlgHom.id k (CPA Q k) := by rw [← comp_hom, hcomp1, id_hom]
    have h2' : ψ.hom.comp φ.hom = AlgHom.id k (CPA Q k) := by rw [← comp_hom, hcomp2, id_hom]
    exact ⟨fun f g hfg => by
      have := congrArg φ.hom hfg
      rwa [← AlgHom.comp_apply, h1', ← AlgHom.comp_apply, h1'] at this,
      fun g => ⟨φ.hom g, by rw [← AlgHom.comp_apply, h2']; rfl⟩⟩
  have hgr : ψ.IsGraded d d := abSubst_isGraded ((isHomog_arr a).sub (hA'g.smul _))
    (((isHomog_arr b).sub hB''g).smul _)
  refine ⟨ψ, hbij, hgr, ?_⟩
  -- the image of T₀
  set U₂ := U - lenComp 1 U with hU₂
  set V₂ := Vv - A' with hV₂
  have hU₂M : U₂ ∈ (M 2 : Submodule k (CPA Q k)) := sub_lenComp_mem hUM
  have hV₂M : V₂ ∈ (M 2 : Submodule k (CPA Q k)) := sub_lenComp_mem hVM
  have hU₂c : IsCorner (Q.tl a) (Q.hd a) U₂ := hUc.sub (hUc.lenComp 1)
  have hV₂c : IsCorner (Q.hd a) (Q.tl a) V₂ := hVc.sub hA'c
  have hU₂g : IsHomog d (d b) U₂ := hUg.sub (isHomog_lenComp 1 hUg)
  have hV₂g : IsHomog d (d a) V₂ := hVg.sub hA'g
  have hψU1 : ψ.hom (lenComp 1 U) = arr b := by
    have e : lenComp 1 U = c • arr b + B'' := by rw [hB'']; abel
    rw [e, map_add, map_smul, hψ_b, hψB, smul_smul, mul_inv_cancel₀ hc', one_smul, sub_add_cancel]
  set u₁ := ψ.hom U₂ with hu₁
  set W := c⁻¹ • ψ.hom V₂ with hW
  set A₁ := c⁻¹ • A' with hA₁
  set R := S' - A₁ * u₁ - A₁ * B'' - W * B'' with hR
  have hS₁ : ψ.hom T₀ = arr a * arr b + arr a * u₁ + W * arr b + R := by
    have eU : U = lenComp 1 U + U₂ := by rw [hU₂]; abel
    have eV : Vv = A' + V₂ := by rw [hV₂]; abel
    have hS'fix : ψ.hom S' = S' := abSubst_fix (avoids_avoidPart a b T₀)
    have key : ∀ X Y : CPA Q k, (arr a - X) * (arr b + u₁) + (X + Y) * (arr b - B'') + S' =
        arr a * arr b + arr a * u₁ + Y * arr b + (S' - X * u₁ - X * B'' - Y * B'') := by
      intro X Y; noncomm_ring
    conv_lhs => rw [hdec]
    rw [map_add, map_add, map_mul, map_mul, hψ_a, hψ_b, hS'fix, eU, map_add, hψU1, eV, map_add, hψA,
      mul_smul_comm, ← smul_mul_assoc, smul_add]
    exact key _ _
  have hu₁M : u₁ ∈ (M 2 : Submodule k (CPA Q k)) := ψ.hom_mem hU₂M
  have hWM : W ∈ (M 2 : Submodule k (CPA Q k)) := Submodule.smul_mem _ _ (ψ.hom_mem hV₂M)
  have hA₁M : A₁ ∈ (M 1 : Submodule k (CPA Q k)) := Submodule.smul_mem _ _ hA'M
  have hu₁c : IsCorner (Q.tl a) (Q.hd a) u₁ := hU₂c.map ψ
  have hWc : IsCorner (Q.hd a) (Q.tl a) W := (hV₂c.map ψ).smul _
  have hA₁c : IsCorner (Q.hd a) (Q.tl a) A₁ := hA'c.smul _
  have hB''c' : IsCorner (Q.tl a) (Q.hd a) B'' := by rw [h1, ← h2]; exact hB''c
  have hu₁g : IsHomog d (d b) u₁ := hgr.hom _ _ hU₂g
  have hWg : IsHomog d (d a) W := (hgr.hom _ _ hV₂g).smul _
  have hA₁g : IsHomog d (d a) A₁ := hA'g.smul _
  have hRp : R.IsPot := by
    refine (((avoidPart_isPot a b hT₀p).sub ?_).sub ?_).sub ?_
    · exact isPot_of_corner (hA₁c.mul hu₁c) (M_anti (by omega) (mul_mem_M hA₁M hu₁M))
    · exact isPot_of_corner (hA₁c.mul hB''c') (M_anti (by omega) (mul_mem_M hA₁M hB''M))
    · exact isPot_of_corner (hWc.mul hB''c') (M_anti (by omega) (mul_mem_M hWM hB''M))
  have hRg : IsHomog d r R := by
    refine (((avoidPart_homog a b hT₀g).sub ?_).sub ?_).sub ?_ <;> rw [← hr]
    · exact hA₁g.mul hu₁g
    · exact hA₁g.mul hB''g
    · exact hWg.mul hB''g
  have hR2 : ∀ p : Path Q, p.len = 2 → (a ∈ p.w ∨ b ∈ p.w) → R.coeff p = 0 := by
    intro p hp hab2
    have e1 : S'.coeff p = 0 := by
      by_contra hne
      rcases hab2 with h | h
      · exact avoids_avoidPart a b T₀ p hne a h (Or.inl rfl)
      · exact avoids_avoidPart a b T₀ p hne b h (Or.inr rfl)
    have e2 : (A₁ * u₁).coeff p = 0 := mul_mem_M hA₁M hu₁M p (by omega)
    have e3 : (A₁ * B'').coeff p = 0 := by
      by_contra hne
      have hav := ((hA'a.smul c⁻¹).mul hB''a) p hne
      rcases hab2 with h | h
      · exact hav a h (Or.inl rfl)
      · exact hav b h (Or.inr rfl)
    have e4 : (W * B'').coeff p = 0 := mul_mem_M hWM hB''M p (by omega)
    simp only [hR, coeff_sub, e1, e2, e3, e4, sub_zero]
  set R₀ := pushF (rho a b) R with hR₀
  have hR₀p : R₀.IsPot := hRp.pushF (rho_mem_orbit a b)
  have hR₀M : R₀ ∈ (M 2 : Submodule k (CPA Q k)) := hR₀p.mem_M_two hQ
  have hR₀g : IsHomog d r R₀ := hRg.pushF (rho_deg a b d)
  have hdecR : R₀ = arr a * stripA a R₀ + stripB a b R₀ * arr b + avoidPart a b R₀ := decomp_eq a b hab hRp
  have hR0 : ∀ C : Path Q, C.len ≤ 2 → (a ∈ C.w ∨ b ∈ C.w) → R₀.coeff C = 0 := by
    intro C hC hab2
    rcases Nat.lt_or_eq_of_le hC with hlt | heq
    · exact hR₀M C hlt
    · refine pushF_coeff_eq_zero (rho_mem_orbit a b) fun p hp => hR2 p ?_ ?_
      · rw [len_of_mem_orbit hp, heq]
      · by_cases hCc : C.IsCyc
        · obtain ⟨n, hn⟩ := mem_orbit_w hCc hp
          rw [hn, List.mem_rotate, List.mem_rotate]; exact hab2
        · rw [orbit_of_not hCc, Finset.mem_singleton] at hp
          rw [hp]; exact hab2
  have hURM : stripA a R₀ ∈ (M 2 : Submodule k (CPA Q k)) := by
    intro q hq
    simp only [stripA]
    split_ifs with h
    · exact hR0 _ (by simp [Path.len_comp]; omega) (Or.inl (by simp [Path.comp, Path.ofArr]))
    · rfl
  have hVRM : stripB a b R₀ ∈ (M 2 : Submodule k (CPA Q k)) := by
    intro q hq
    simp only [stripB]
    split_ifs with h
    · exact hR0 _ (by simp [Path.len_comp]; omega) (Or.inr (by simp [Path.comp, Path.ofArr]))
    · rfl
  have hVRc : IsCorner (Q.hd a) (Q.tl a) (stripB a b R₀) := by
    have := stripB_corner a b hR₀p; rw [h2, ← h1] at this; exact this
  refine ⟨⟨u₁ + stripA a R₀, W + stripB a b R₀, avoidPart a b R₀,
    Submodule.add_mem _ hu₁M hURM, Submodule.add_mem _ hWM hVRM,
    hu₁c.add (stripA_corner a hR₀p), hWc.add hVRc,
    hu₁g.add (hrb ▸ stripA_homog a hR₀g), hWg.add (hra ▸ stripB_homog a b hR₀g),
    avoidPart_isPot a b hR₀p, avoids_avoidPart a b R₀, avoidPart_homog a b hR₀g⟩, ?_⟩
  have h1' : CycEquiv (ψ.hom S) (ψ.hom T₀) := (cycEquiv_pushF (rho_mem_orbit a b) hS).symm.map ψ
  have h2' : CycEquiv (ψ.hom T₀) (arr a * arr b + arr a * u₁ + W * arr b + R₀) := by
    rw [hS₁]
    exact (CycEquiv.refl _).add (cycEquiv_pushF (rho_mem_orbit a b) hRp).symm
  refine h1'.trans (h2'.trans ?_)
  have e : arr a * arr b + arr a * u₁ + W * arr b + R₀ =
      arr a * arr b + arr a * (u₁ + stripA a R₀) + (W + stripB a b R₀) * arr b + avoidPart a b R₀ := by
    conv_lhs => rw [hdecR]
    noncomm_ring
  rw [e]
  exact CycEquiv.refl _

/-- **Splitting off one trivial pair** (DWZ Lemmas 4.7, 4.8 with the normal form (4.5)): if the orbit sum of
`ab` in `S` is nonzero, a graded automorphism maps `S` to a potential cyclically equivalent to `ab + S''` with `S''`
involving neither `a` nor `b`. -/
theorem onePair {S : CPA Q k} (hS : S.IsPot) (hSg : IsHomog d r S) (hc : osum S (pathAB h1) ≠ 0) :
    ∃ ψ : SubstData Q Q k, Function.Bijective ψ.hom ∧ ψ.IsGraded d d ∧ ∃ S'' : CPA Q k, S''.IsPot ∧
      Avoids (fun c => c = a ∨ c = b) S'' ∧ IsHomog d r S'' ∧ CycEquiv (ψ.hom S) (arr a * arr b + S'') := by
  obtain ⟨ψ, hψb, hψg, st0, hst0⟩ := pairStep hQ hab h1 h2 hr hS hSg hc
  obtain ⟨Φ, hΦu, hΦg, S'', h1'', h2'', h3'', h4''⟩ := SplitData.limit hQ hab h1 h2 hr st0
  refine ⟨SubstData.comp Φ ψ, ?_, hΦg.comp hψg, S'', h1'', h2'', h3'', ?_⟩
  · rw [comp_hom]
    exact (bijective_of_unitri hΦu).comp hψb
  · rw [comp_hom, AlgHom.comp_apply]
    exact (hst0.map Φ).trans h4''

end Step

end QuiverMutation.QP
