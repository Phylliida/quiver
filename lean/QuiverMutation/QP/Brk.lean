import QuiverMutation.QP.PreMut

/-!
# The bracket `[·]` as an isomorphism (DWZ I, §5)

For a vertex `v` (no loops in `Q`), the star-free paths of `μ̃_v Q` correspond bijectively to the paths of `Q` that
neither start nor end at `v` ("nice" paths): `[ba] ↦ b a`. We define
* `expD : SubstData (μ̃_v Q) Q` (`c ↦ c`, `[ba] ↦ b a`, `a*, b* ↦ 0`) — an algebra homomorphism;
* `brk : CPA Q → CPA (μ̃_v Q)` (coefficientwise pull-back; `bracket v S = brk (pushF (rotOff v) S)`),
and prove that they are mutually inverse between star-free and nice elements, that `brk` is multiplicative on nice
elements, and that `brk` respects cyclic equivalence of nice potentials.
-/

namespace QuiverMutation.QP

open Finset Quiv CPA SubstData Path

variable {V : Type} [Fintype V] [DecidableEq V] {k : Type} [Field k] {G : Type} [AddCommGroup G] [DecidableEq G]

section PathLevel

variable {Q : Quiv V} {v : V}

/-- A path of `μ̃_v Q` is star-free if it contains no arrow `a*`, `b*`. -/
def SF (p : Path (preMutQuiv Q v)) : Prop := ∀ x ∈ p.w, ¬ IsStar x

instance (p : Path (preMutQuiv Q v)) : Decidable (SF p) := by unfold SF; infer_instance

lemma expandArr_ne_nil {x : (preMutQuiv Q v).Arr} (hx : ¬ IsStar x) : expandArr x ≠ [] := by
  rcases x with (c | x | a | b)
  · simp [expandArr]
  · simp [expandArr]
  · exact absurd trivial hx
  · exact absurd trivial hx

lemma flatMap_expand_inj : ∀ (w w' : List (preMutQuiv Q v).Arr), (∀ x ∈ w, ¬ IsStar x) →
    (∀ x ∈ w', ¬ IsStar x) → w.flatMap expandArr = w'.flatMap expandArr → w = w'
  | [], [], _, _, _ => rfl
  | [], x' :: t', _, h', h => by
    exfalso; rw [List.flatMap_nil, List.flatMap_cons] at h
    exact expandArr_ne_nil (h' x' List.mem_cons_self) (List.append_eq_nil_iff.mp h.symm).1
  | x :: t, [], h, _, h' => by
    exfalso; rw [List.flatMap_nil, List.flatMap_cons] at h'
    exact expandArr_ne_nil (h x List.mem_cons_self) (List.append_eq_nil_iff.mp h').1
  | x :: t, x' :: t', h, h', he => by
    have ht := flatMap_expand_inj t t' (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => h' y (List.mem_cons_of_mem _ hy))
    have hx := h x List.mem_cons_self
    have hx' := h' x' List.mem_cons_self
    rw [List.flatMap_cons, List.flatMap_cons] at he
    rcases x with (c | ⟨⟨b, a⟩, hb, ha⟩ | a | b) <;> rcases x' with (c' | ⟨⟨b', a'⟩, hb', ha'⟩ | a' | b')
    all_goals first | exact absurd trivial hx | exact absurd trivial hx' | skip
    · simp only [expandArr, List.singleton_append, List.cons.injEq] at he
      rw [Subtype.ext he.1, ht he.2]
    · simp only [expandArr, List.singleton_append, List.cons_append, List.cons.injEq] at he
      exact absurd (he.1 ▸ hb') c.2.2
    · simp only [expandArr, List.singleton_append, List.cons_append, List.cons.injEq] at he
      exact absurd (he.1 ▸ hb) c'.2.2
    · simp only [expandArr, List.cons_append, List.cons.injEq, List.singleton_append] at he
      obtain ⟨h1, h2, h3⟩ := he
      subst h1 h2
      rw [ht h3]

lemma expandPath_injective {p q : Path (preMutQuiv Q v)} (hp : SF p) (hq : SF q)
    (h : expandPath p hp = expandPath q hq) : p = q := by
  have h1 := congrArg Path.hd h
  have h2 := congrArg Path.tl h
  have h3 := congrArg Path.w h
  exact Path.ext h1 h2 (flatMap_expand_inj _ _ hp hq h3)

variable (hQ : Q.NoLoops)
include hQ

lemma sf_hd_tl {x : (preMutQuiv Q v).Arr} (hx : ¬ IsStar x) :
    (preMutQuiv Q v).hd x ≠ v ∧ (preMutQuiv Q v).tl x ≠ v := by
  rcases x with (c | ⟨⟨b, a⟩, hb, ha⟩ | a | b)
  · exact ⟨c.2.1, c.2.2⟩
  · refine ⟨fun h => hQ b (h.trans hb.symm), fun h => hQ a (ha.trans h.symm)⟩
  · exact absurd trivial hx
  · exact absurd trivial hx

lemma exists_expand_word : ∀ (n : ℕ) (w : List Q.Arr) (i j : V), w.length = n → Q.IsPath i w j → i ≠ v → j ≠ v →
    ∃ w' : List (preMutQuiv Q v).Arr, (∀ x ∈ w', ¬ IsStar x) ∧ (preMutQuiv Q v).IsPath i w' j ∧
      w'.flatMap expandArr = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w i j hn hw hi hj
  match w, hw with
  | [], hw => exact ⟨[], by simp, hw, rfl⟩
  | x :: t, ⟨hx, ht⟩ =>
    by_cases htl : Q.tl x = v
    · match t, ht with
      | [], ht => exact absurd (htl.symm.trans ht).symm hj
      | y :: t', ⟨hy, ht'⟩ =>
        have hyv : Q.hd y = v := hy.trans htl
        have hty : Q.tl y ≠ v := fun h => hQ y (hyv.trans h.symm)
        obtain ⟨w'', h1, h2, h3⟩ := ih t'.length (by simp at hn; omega) t' (Q.tl y) j rfl ht' hty hj
        refine ⟨Sum.inr (Sum.inl ⟨(x, y), htl, hyv⟩) :: w'', ?_, ⟨hx, h2⟩, ?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · simp [IsStar]
          · exact h1 z hz
        · simp [expandArr, h3]
    · obtain ⟨w'', h1, h2, h3⟩ := ih t.length (by simp at hn; omega) t (Q.tl x) j rfl ht htl hj
      refine ⟨Sum.inl ⟨x, hx ▸ hi, htl⟩ :: w'', ?_, ⟨hx, h2⟩, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · simp [IsStar]
        · exact h1 z hz
      · simp [expandArr, h3]

/-- Every nice path of `Q` is the expansion of a star-free path of `μ̃_v Q`. -/
lemma exists_expand (q : Path Q) (hhd : q.hd ≠ v) (htl : q.tl ≠ v) :
    ∃ (p : Path (preMutQuiv Q v)) (h : SF p), expandPath p h = q := by
  obtain ⟨w', h1, h2, h3⟩ := exists_expand_word hQ _ q.w q.hd q.tl rfl q.valid hhd htl
  exact ⟨⟨q.hd, q.tl, w', h2⟩, h1, Path.ext rfl rfl h3⟩

omit hQ in
lemma sf_rot {p : Path (preMutQuiv Q v)} (hp : SF p) : SF p.rot := by
  intro x hx
  unfold Path.rot at hx
  split_ifs at hx
  · exact hp x (List.mem_rotate.mp hx)
  · exact hp x hx

omit hQ in
lemma sf_iterate {p : Path (preMutQuiv Q v)} (hp : SF p) (n : ℕ) : SF (rot^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply']; exact sf_rot ih

omit hQ in
lemma sf_of_mem_orbit {p q : Path (preMutQuiv Q v)} (hp : SF p) (hq : q ∈ p.orbit) : SF q := by
  obtain ⟨n, rfl⟩ := mem_orbit.mp hq
  exact sf_iterate hp n

omit hQ in
lemma expandPath_isCyc {p : Path (preMutQuiv Q v)} (hp : SF p) (hc : p.IsCyc) : (expandPath p hp).IsCyc := by
  refine ⟨hc.1, ?_⟩
  obtain ⟨x, t, hw⟩ := List.exists_cons_of_length_pos hc.2
  show 0 < (p.w.flatMap expandArr).length
  rw [hw, List.flatMap_cons, List.length_append]
  have := List.length_pos_of_ne_nil (expandArr_ne_nil (hp x (by rw [hw]; exact List.mem_cons_self)))
  omega

omit hQ in
lemma expandPath_rot {p : Path (preMutQuiv Q v)} (hp : SF p) (hc : p.IsCyc) {x : (preMutQuiv Q v).Arr}
    {t : List (preMutQuiv Q v).Arr} (hw : p.w = x :: t) :
    expandPath p.rot (sf_rot hp) = rot^[(expandArr x).length] (expandPath p hp) := by
  refine IsCyc.ext (expandPath_isCyc (sf_rot hp) hc.rot_cyc) ((expandPath_isCyc hp hc).iterate _) ?_
  rw [iterate_w (expandPath_isCyc hp hc)]
  show p.rot.w.flatMap expandArr = (p.w.flatMap expandArr).rotate _
  rw [rot_w hc, hw, List.rotate_cons_succ, List.rotate_zero, List.flatMap_cons, List.flatMap_append,
    List.flatMap_singleton, List.rotate_append_length_eq]

omit hQ in
lemma expandPath_iterate_mem_orbit {p : Path (preMutQuiv Q v)} (hp : SF p) (hc : p.IsCyc) (n : ℕ) :
    expandPath (rot^[n] p) (sf_iterate hp n) ∈ (expandPath p hp).orbit := by
  induction n with
  | zero => exact self_mem_orbit _
  | succ n ih =>
    have hcn : (rot^[n] p).IsCyc := hc.iterate n
    obtain ⟨x, t, hw⟩ := List.exists_cons_of_length_pos hcn.2
    have e : expandPath (rot^[n + 1] p) (sf_iterate hp (n + 1)) =
        rot^[(expandArr x).length] (expandPath (rot^[n] p) (sf_iterate hp n)) := by
      rw [← expandPath_rot (sf_iterate hp n) hcn hw]
      congr 1
      exact Function.iterate_succ_apply' _ _ _
    rw [e]
    obtain ⟨m, hm⟩ := mem_orbit.mp ih
    rw [← hm, ← Function.iterate_add_apply]
    exact mem_orbit.mpr ⟨_, rfl⟩

/-- The nice rotations of the expansion of a star-free cyclic path are expansions of its rotations. -/
lemma exists_of_mem_orbit_expand : ∀ (m : ℕ) {p : Path (preMutQuiv Q v)} (hp : SF p), p.IsCyc →
    (rot^[m] (expandPath p hp)).hd ≠ v → ∃ n, expandPath (rot^[n] p) (sf_iterate hp n) = rot^[m] (expandPath p hp) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hp hc hq
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, rfl⟩
  obtain ⟨x, t, hw⟩ := List.exists_cons_of_length_pos hc.2
  have hx : ¬ IsStar x := hp x (by rw [hw]; exact List.mem_cons_self)
  by_cases hl : (expandArr x).length ≤ m
  · have e : rot^[m] (expandPath p hp) = rot^[m - (expandArr x).length] (expandPath p.rot (sf_rot hp)) := by
      rw [expandPath_rot hp hc hw, ← Function.iterate_add_apply, Nat.sub_add_cancel hl]
    have hlpos : 0 < (expandArr x).length := List.length_pos_of_ne_nil (expandArr_ne_nil hx)
    rw [e] at hq ⊢
    obtain ⟨n, hn⟩ := ih _ (by omega) (sf_rot hp) hc.rot_cyc hq
    refine ⟨n + 1, ?_⟩
    rw [← hn]
    congr 1
  · exfalso
    rcases x with (c | ⟨⟨b, a⟩, hb, ha⟩ | a | b)
    · simp only [expandArr, List.length_singleton] at hl; omega
    · have hm1 : m = 1 := by simp [expandArr] at hl; omega
      subst hm1
      apply hq
      have hc' := expandPath_isCyc hp hc
      show (expandPath p hp).rot.hd = v
      unfold Path.rot
      rw [dif_pos hc']
      show (expandPath p hp).mid 1 = v
      have hw' : (expandPath p hp).w = b :: a :: t.flatMap expandArr := by
        show p.w.flatMap expandArr = _; rw [hw]; rfl
      have hv := (expandPath p hp).valid
      unfold Path.mid
      rw [hw'] at hv ⊢
      simp only [midV_cons_succ, midV_zero]
      exact hb
    · exact absurd trivial hx
    · exact absurd trivial hx

end PathLevel

section Alg

variable {Q : Quiv V} {v : V}

/-- The arrow images of `expD`. -/
noncomputable def expX : (preMutQuiv Q v).Arr → CPA Q k
  | Sum.inl c => arr c.1
  | Sum.inr (Sum.inl x) => arr x.1.1 * arr x.1.2
  | Sum.inr (Sum.inr _) => 0

variable (Q v k) in
/-- The expansion homomorphism `R⟨⟨Ã⟩⟩ → R⟨⟨A⟩⟩`: `c ↦ c`, `[ba] ↦ b a`, `a*, b* ↦ 0`. -/
noncomputable def expD : SubstData (preMutQuiv Q v) Q k where
  x := expX
  mem x := by
    rcases x with (c | x | a | b)
    · exact arr_mem_M_one _
    · exact mul_mem_M_right _ (arr_mem_M_one _)
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
  left x := by
    rcases x with (c | x | a | b)
    · exact ev_mul_arr _
    · show ev (Q.hd x.1.1) * (arr x.1.1 * arr x.1.2) = arr x.1.1 * arr x.1.2
      rw [← mul_assoc, ev_mul_arr]
    · exact mul_zero _
    · exact mul_zero _
  right x := by
    rcases x with (c | x | a | b)
    · exact arr_mul_ev _
    · show arr x.1.1 * arr x.1.2 * ev (Q.tl x.1.2) = arr x.1.1 * arr x.1.2
      rw [mul_assoc, arr_mul_ev]
    · exact zero_mul _
    · exact zero_mul _

lemma prod_expX : ∀ w : List (preMutQuiv Q v).Arr, (∀ x ∈ w, ¬ IsStar x) →
    (w.map (expX (k := k))).prod = ((w.flatMap expandArr).map arr).prod
  | [], _ => rfl
  | x :: t, h => by
    rw [List.map_cons, List.prod_cons, prod_expX t (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      List.flatMap_cons, List.map_append, List.prod_append]
    have hx := h x List.mem_cons_self
    rcases x with (c | x | a | b)
    · simp [expX, expandArr]
    · simp [expX, expandArr, mul_assoc]
    · exact absurd trivial hx
    · exact absurd trivial hx

lemma expD_pathImg (p : Path (preMutQuiv Q v)) :
    (expD k Q v).pathImg p = if h : SF p then single (expandPath p h) else 0 := by
  unfold pathImg
  split_ifs with h
  · show ev p.hd * (p.w.map expX).prod = _
    rw [prod_expX _ h]
    exact ev_mul_prod_arr (expandPath p h)
  · simp only [SF, not_forall, not_not] at h
    obtain ⟨x, hx, hs⟩ := h
    rcases x with (c | x | a | b)
    · exact absurd hs id
    · exact absurd hs id
    all_goals
      show ev p.hd * (p.w.map expX).prod = 0
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hx, rfl⟩), mul_zero]

lemma len_expandPath_ge (p : Path (preMutQuiv Q v)) (h : SF p) : p.len ≤ (expandPath p h).len := by
  show p.w.length ≤ (p.w.flatMap expandArr).length
  have : ∀ w : List (preMutQuiv Q v).Arr, (∀ x ∈ w, ¬ IsStar x) → w.length ≤ (w.flatMap expandArr).length := by
    intro w hw
    induction w with
    | nil => simp
    | cons x t ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      have := List.length_pos_of_ne_nil (expandArr_ne_nil (hw x List.mem_cons_self))
      have := ih (fun y hy => hw y (List.mem_cons_of_mem _ hy))
      omega
  exact this p.w h

/-- `expD(g)` at the expansion of a star-free path `p` is `g(p)`. -/
lemma coeff_expD_expand (g : CPA (preMutQuiv Q v) k) (p : Path (preMutQuiv Q v)) (h : SF p) :
    ((expD k Q v).hom g).coeff (expandPath p h) = g.coeff p := by
  rw [hom_apply, lin'_apply_coeff, Finset.sum_eq_single p]
  · rw [expD_pathImg, dif_pos h, coeff_single, if_pos rfl, mul_one]
  · intro q _ hqp
    rw [expD_pathImg]
    split_ifs with hq
    · rw [coeff_single, if_neg (fun he => hqp (expandPath_injective h hq he).symm), mul_zero]
    · rw [coeff_zero, mul_zero]
  · intro hp; exfalso; apply hp
    rw [Path.mem_pathsLT]; have := len_expandPath_ge p h; omega

/-- Elements supported on star-free paths. -/
def IsSF (g : CPA (preMutQuiv Q v) k) : Prop := ∀ p, g.coeff p ≠ 0 → SF p

/-- Elements supported on nice paths (neither starting nor ending at `v`). -/
def IsNice (v : V) (f : CPA Q k) : Prop := ∀ p : Path Q, f.coeff p ≠ 0 → p.hd ≠ v ∧ p.tl ≠ v

variable (v) in
/-- The bracket: coefficientwise pull-back along the expansion of star-free paths. -/
noncomputable def brk (f : CPA Q k) : CPA (preMutQuiv Q v) k :=
  ⟨fun p => if h : SF p then f.coeff (expandPath p h) else 0⟩

lemma bracket_eq_brk (S : CPA Q k) : bracket v S = brk v (pushF (rotOff v) S) := rfl

lemma coeff_brk (f : CPA Q k) (p : Path (preMutQuiv Q v)) :
    (brk v f).coeff p = if h : SF p then f.coeff (expandPath p h) else 0 := rfl

lemma isSF_brk (f : CPA Q k) : IsSF (brk v f) := fun p hp => by
  rw [coeff_brk] at hp; split_ifs at hp with h
  · exact h
  · exact absurd rfl hp

variable (v) in
/-- `brk` as a linear map. -/
noncomputable def brkLin : CPA Q k →ₗ[k] CPA (preMutQuiv Q v) k where
  toFun := brk v
  map_add' f g := by ext p; simp only [coeff_brk, coeff_add]; split_ifs <;> simp
  map_smul' c f := by ext p; simp only [coeff_brk, coeff_smul, RingHom.id_apply]; split_ifs <;> simp

lemma brk_add (f g : CPA Q k) : brk v (f + g) = brk v f + brk v g := (brkLin v).map_add f g
lemma brk_sub (f g : CPA Q k) : brk v (f - g) = brk v f - brk v g := (brkLin v).map_sub f g
lemma brk_smul (c : k) (f : CPA Q k) : brk v (c • f) = c • brk v f := (brkLin v).map_smul c f
lemma brk_zero : brk v (0 : CPA Q k) = 0 := (brkLin v).map_zero
lemma brk_sum {ι : Type*} (s : Finset ι) (f : ι → CPA Q k) : brk v (∑ i ∈ s, f i) = ∑ i ∈ s, brk v (f i) :=
  map_sum (brkLin v) f s

/-- `brk ∘ expD = id` on star-free elements. -/
lemma brk_expD {g : CPA (preMutQuiv Q v) k} (hg : IsSF g) : brk v ((expD k Q v).hom g) = g := by
  ext p
  rw [coeff_brk]
  split_ifs with h
  · exact coeff_expD_expand g p h
  · by_contra hne; exact h (hg p (Ne.symm hne))

lemma IsSF.mul {g g' : CPA (preMutQuiv Q v) k} (hg : IsSF g) (hg' : IsSF g') : IsSF (g * g') := by
  intro p hp
  rw [coeff_mul] at hp
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  have h1 := hg _ (left_ne_zero_of_mul hi)
  have h2 := hg' _ (right_ne_zero_of_mul hi)
  intro x hx
  rw [← List.take_append_drop i p.w] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h1 x hx
  · exact h2 x hx

lemma IsNice.mul {f f' : CPA Q k} (hf : IsNice v f) (hf' : IsNice v f') : IsNice v (f * f') := by
  intro p hp
  rw [coeff_mul] at hp
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  exact ⟨(hf _ (left_ne_zero_of_mul hi)).1, (hf' _ (right_ne_zero_of_mul hi)).2⟩

variable (hQ : Q.NoLoops)
include hQ

/-- `expD ∘ brk = id` on nice elements. -/
lemma expD_brk {f : CPA Q k} (hf : IsNice v f) : (expD k Q v).hom (brk v f) = f := by
  ext q
  by_cases hq : q.hd ≠ v ∧ q.tl ≠ v
  · obtain ⟨p, hp, rfl⟩ := exists_expand hQ q hq.1 hq.2
    rw [coeff_expD_expand, coeff_brk, dif_pos hp]
  · have hfq : f.coeff q = 0 := by by_contra h; exact hq (hf q h)
    rw [hfq, hom_apply, lin'_apply_coeff]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [expD_pathImg, coeff_brk]
    split_ifs with h
    · rw [coeff_single]; split_ifs with he
      · rw [← he, hfq, zero_mul]
      · rw [mul_zero]
    · rw [zero_mul]

/-- `brk` is multiplicative on nice elements. -/
lemma brk_mul {f g : CPA Q k} (hf : IsNice v f) (hg : IsNice v g) : brk v (f * g) = brk v f * brk v g := by
  conv_lhs => rw [← expD_brk hQ hf, ← expD_brk hQ hg, ← map_mul]
  exact brk_expD ((isSF_brk f).mul (isSF_brk g))

end Alg

section Cyc

variable {Q : Quiv V} {v : V}

lemma sf_of_rot {p : Path (preMutQuiv Q v)} (hp : SF p.rot) : SF p := by
  intro x hx
  unfold Path.rot at hp
  split_ifs at hp
  · exact hp x (List.mem_rotate.mpr hx)
  · exact hp x hx

lemma sf_of_iterate {p : Path (preMutQuiv Q v)} (n : ℕ) (hp : SF (rot^[n] p)) : SF p := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih => rw [Function.iterate_succ_apply] at hp; exact sf_of_rot (ih hp)

lemma brk_isPot {f : CPA Q k} (hf : f.IsPot) : (brk v f).IsPot := by
  intro p hp
  rw [coeff_brk] at hp
  split_ifs at hp with h
  · have hc := hf _ hp
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [expandPath, Path.len] at h2 ⊢
    rcases hw : p.w with _ | ⟨x, w⟩
    · rw [hw] at h2; simp at h2
    · simp
  · exact absurd rfl hp

lemma brk_homog (d : Q.Arr → G) (ra rb : G) {g : G} {f : CPA Q k} (hf : IsHomog d g f) :
    IsHomog (pmDeg Q v d ra rb) g (brk v f) := by
  intro p hp
  rw [coeff_brk] at hp
  split_ifs at hp with h
  · have := hf _ hp
    simp only [Path.deg, expandPath] at this
    rw [deg_expand d ra rb h] at this
    exact this
  · exact absurd rfl hp

lemma osum_brk_of_not_sf (f : CPA Q k) {p : Path (preMutQuiv Q v)} (hp : ¬ SF p) : osum (brk v f) p = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨n, rfl⟩ := mem_orbit.mp hq
  rw [coeff_brk, dif_neg (fun h => hp (sf_of_iterate n h))]

variable (hQ : Q.NoLoops)
include hQ

lemma osum_brk {Z : CPA Q k} (hZ : IsNice v Z) {p : Path (preMutQuiv Q v)} (hp : SF p) (hc : p.IsCyc) :
    osum (brk v Z) p = osum Z (expandPath p hp) := by
  unfold osum
  refine Finset.sum_bij_ne_zero (fun q hq _ => expandPath q (sf_of_mem_orbit hp hq)) ?_ ?_ ?_ ?_
  · intro q hq _
    obtain ⟨n, rfl⟩ := mem_orbit.mp hq
    exact expandPath_iterate_mem_orbit hp hc n
  · intro q₁ _ _ q₂ _ _ he
    exact expandPath_injective _ _ he
  · intro q hq hZq
    obtain ⟨m, rfl⟩ := mem_orbit.mp hq
    obtain ⟨n, hn⟩ := exists_of_mem_orbit_expand hQ m hp hc (hZ _ hZq).1
    refine ⟨rot^[n] p, mem_orbit.mpr ⟨n, rfl⟩, ?_, hn⟩
    rw [coeff_brk, dif_pos (sf_iterate hp n), hn]; exact hZq
  · intro q hq _
    rw [coeff_brk, dif_pos (sf_of_mem_orbit hp hq)]

/-- `brk` respects cyclic equivalence of nice potentials. -/
theorem brk_cycEquiv {X Y : CPA Q k} (hX : X.IsPot) (hY : Y.IsPot) (hXn : IsNice v X) (hYn : IsNice v Y)
    (h : CycEquiv X Y) : CycEquiv (brk v X) (brk v Y) := by
  rw [cycEquiv_iff_osum (brk_isPot hX) (brk_isPot hY)]
  intro p hc
  by_cases hp : SF p
  · rw [osum_brk hQ hXn hp hc, osum_brk hQ hYn hp hc]
    exact (cycEquiv_iff_osum hX hY).mp h _ (expandPath_isCyc hp hc)
  · rw [osum_brk_of_not_sf X hp, osum_brk_of_not_sf Y hp]

end Cyc

section Helpers

variable {Q : Quiv V} {v : V}

lemma isSF_arr {x : (preMutQuiv Q v).Arr} (hx : ¬ IsStar x) : IsSF (arr x : CPA (preMutQuiv Q v) k) := by
  intro p hp
  rw [arr, coeff_single] at hp
  split_ifs at hp with h
  · subst h; intro y hy; simp only [Path.ofArr, List.mem_singleton] at hy; subst hy; exact hx
  · exact absurd rfl hp

lemma isSF_ev (i : V) : IsSF (ev i : CPA (preMutQuiv Q v) k) := by
  intro p hp
  rw [ev, coeff_single] at hp
  split_ifs at hp with h
  · subst h; intro y hy; simp [Path.vtx] at hy
  · exact absurd rfl hp

lemma IsSF.mul_prod : ∀ (l : List (CPA (preMutQuiv Q v) k)) {z : CPA (preMutQuiv Q v) k}, IsSF z →
    (∀ y ∈ l, IsSF y) → IsSF (z * l.prod)
  | [], z, hz, _ => by rw [List.prod_nil, mul_one]; exact hz
  | y :: t, z, hz, hl => by
    rw [List.prod_cons, ← mul_assoc]
    exact IsSF.mul_prod t (hz.mul (hl y List.mem_cons_self)) (fun y' hy' => hl y' (List.mem_cons_of_mem _ hy'))

/-- A substitution sending star-free arrows to star-free elements preserves star-free elements. -/
lemma IsSF.hom {Q' : Quiv V} (y : SubstData (preMutQuiv Q v) (preMutQuiv Q' v) k)
    (hy : ∀ x, ¬ IsStar x → IsSF (y.x x)) {g : CPA (preMutQuiv Q v) k} (hg : IsSF g) : IsSF (y.hom g) := by
  intro q hq
  rw [hom_apply, lin'_apply_coeff] at hq
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 := hg _ (left_ne_zero_of_mul hp)
  have h2 : IsSF (y.pathImg p) := IsSF.mul_prod _ (isSF_ev _) (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact hy x (h1 x hx))
  exact h2 q (right_ne_zero_of_mul hp)

lemma isNice_iff (f : CPA Q k) : IsNice v f ↔ ev v * f = 0 ∧ f * ev v = 0 := by
  constructor
  · intro hf
    constructor
    · ext p; rw [coeff_ev_mul, coeff_zero]; split_ifs with h
      · by_contra hne; exact (hf p hne).1 h
      · rfl
    · ext p; rw [coeff_mul_ev, coeff_zero]; split_ifs with h
      · by_contra hne; exact (hf p hne).2 h
      · rfl
  · rintro ⟨h1, h2⟩ p hp
    refine ⟨fun h => hp ?_, fun h => hp ?_⟩
    · have := congrArg (fun F => CPA.coeff F p) h1
      simpa [coeff_ev_mul, h] using this
    · have := congrArg (fun F => CPA.coeff F p) h2
      simpa [coeff_mul_ev, h] using this

lemma IsNice.map {Q' : Quiv V} (φ : CPA Q k →ₐ[k] CPA Q' k) (hφ : ∀ i, φ (ev i) = ev i) {f : CPA Q k}
    (hf : IsNice v f) : IsNice v (φ f) := by
  rw [isNice_iff] at hf ⊢
  rw [← hφ v, ← map_mul, ← map_mul, hf.1, hf.2, map_zero]
  exact ⟨rfl, rfl⟩

lemma brk_ev (i : V) : brk v (ev i : CPA Q k) = ev i := by
  have := brk_expD (k := k) (Q := Q) (v := v) (isSF_ev i)
  rwa [hom_ev] at this

lemma brk_arr_old (c : Q.Arr) (h1 : Q.hd c ≠ v) (h2 : Q.tl c ≠ v) :
    brk v (arr c : CPA Q k) = arr (Q := preMutQuiv Q v) (Sum.inl ⟨c, h1, h2⟩) := by
  have := brk_expD (k := k) (isSF_arr (Q := Q) (v := v) (x := Sum.inl ⟨c, h1, h2⟩) (by simp [IsStar]))
  rw [hom_arr] at this
  exact this

lemma brk_arr_mul_arr (b a : Q.Arr) (hb : Q.tl b = v) (ha : Q.hd a = v) :
    brk v (arr b * arr a : CPA Q k) = arr (Q := preMutQuiv Q v) (Sum.inr (Sum.inl ⟨(b, a), hb, ha⟩)) := by
  have := brk_expD (k := k) (isSF_arr (Q := Q) (v := v) (x := Sum.inr (Sum.inl ⟨(b, a), hb, ha⟩)) (by simp [IsStar]))
  rw [hom_arr] at this
  exact this

end Helpers

end QuiverMutation.QP
