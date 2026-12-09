import QuiverMutation.KDesc.Frozen

/-!
# Restoring groups and kernel determination (RESTO, theorem T1)

See `docs/formalization-survey/resto/PLAN.md` and `docs/wiki/RESTORING-GROUPS.md`.

* `Ext P`: all frozen extensions of the labelled principal matrix `P` (any number `m` of frozen indices,
  skew-symmetric, frozen–frozen block included).
* `Restores P w`: the active word `w` returns `P` to itself (labelled).
* `actPerm`: the permutation of `Ext P` induced by a restoring word; `restoringGroup P` is the subgroup of
  `Equiv.Perm (Ext P)` of all such permutations. This is the prover's definition (improved-gadget-3.txt,
  line 3792): restoring words, identified when they act identically on every frozen extension.
* `tr P w`: kernel transport along `w` (linear), `kerLat P = ker P` (a `ℤ`-submodule of `ℤⁿ`).
* `tr_eq_of_actPerm_eq` (charge conservation): words with the same action have the same kernel transport.
* `kernelRep`: the representation `restoringGroup P →* (kerLat P ≃ₗ[ℤ] kerLat P)`.
* `kernel_determination` (**T1**, wiki "kernel determination"; prover Theorem 1, line 3756): for a strict source
  `(P, v)`, a restoring word fixing `v` acts trivially on every frozen extension; hence two restoring words
  transporting `v` to the same vector act identically (`actPerm_eq_of_tr_eq`).
* `kernelRep_injective`, `orbit_injective` and `restoringGroup_embeds_GL`: the restoring group embeds in
  `GL_r(ℤ)`, `r = finrank ℤ (ker P)`; `finrank_kerLat_add_rank`: `r + rank P = n` (`r` is the corank).
-/

namespace Restoring

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-! ### Frozen extensions and restoring words -/

/-- The frozen extensions of `P`: skew matrices on `Fin n ⊕ Fin m` (any `m`) with active block `P`. -/
def Ext (P : Mat n) : Type := Σ m : ℕ, {E : XMat n m // GIsSkew E ∧ actBlock E = P}

/-- `w` restores the labelled principal matrix `P`. -/
def Restores (P : Mat n) (w : List (Fin n)) : Prop := mutateSeq w P = P

/-- The action of an active word on an extended matrix. -/
abbrev actW {m : ℕ} (w : List (Fin n)) (E : XMat n m) : XMat n m := gmutateSeq (w.map Sum.inl) E

lemma Restores.nil (P : Mat n) : Restores P [] := rfl

lemma Restores.append {P : Mat n} {w₁ w₂ : List (Fin n)} (h₁ : Restores P w₁) (h₂ : Restores P w₂) :
    Restores P (w₁ ++ w₂) := by
  unfold Restores at *; rw [mutateSeq_append, h₁, h₂]

lemma mutateSeq_reverse_mutateSeq (w : List (Fin n)) (B : Mat n) :
    mutateSeq w.reverse (mutateSeq w B) = B := by
  rw [mutateSeq_eq_gmutateSeq, mutateSeq_eq_gmutateSeq, gmutateSeq_reverse]

lemma Restores.reverse {P : Mat n} {w : List (Fin n)} (h : Restores P w) : Restores P w.reverse := by
  unfold Restores at *
  conv_lhs => rw [← h]
  exact mutateSeq_reverse_mutateSeq w P

lemma actW_append {m : ℕ} (w₁ w₂ : List (Fin n)) (E : XMat n m) :
    actW (w₁ ++ w₂) E = actW w₂ (actW w₁ E) := by
  simp [actW, List.map_append, gmutateSeq_append]

lemma actW_reverse_actW {m : ℕ} (w : List (Fin n)) (E : XMat n m) : actW w.reverse (actW w E) = E := by
  simp [actW, List.map_reverse]

lemma actW_actW_reverse {m : ℕ} (w : List (Fin n)) (E : XMat n m) : actW w (actW w.reverse E) = E := by
  have := actW_reverse_actW w.reverse E
  rwa [List.reverse_reverse] at this

/-- Two points of `Ext P` with the same number of frozen indices and the same matrix are equal. -/
lemma ext_eq {P : Mat n} {m : ℕ} {E E' : XMat n m} {h : GIsSkew E ∧ actBlock E = P}
    {h' : GIsSkew E' ∧ actBlock E' = P} (he : E = E') : (⟨m, E, h⟩ : Ext P) = ⟨m, E', h'⟩ := by
  subst he; rfl

/-- The map of `Ext P` induced by a restoring word. -/
def extMap {P : Mat n} {w : List (Fin n)} (hw : Restores P w) : Ext P → Ext P
  | ⟨m, E, hE⟩ => ⟨m, actW w E, hE.1.gmutateSeq _, by rw [actBlock_gmutateSeq, hE.2]; exact hw⟩

@[simp] lemma extMap_mk {P : Mat n} {w : List (Fin n)} (hw : Restores P w) (m : ℕ) (E : XMat n m)
    (hE : GIsSkew E ∧ actBlock E = P) :
    extMap hw ⟨m, E, hE⟩ = ⟨m, actW w E, hE.1.gmutateSeq _, by rw [actBlock_gmutateSeq, hE.2]; exact hw⟩ :=
  rfl

/-- The permutation of `Ext P` induced by a restoring word. -/
def actPerm {P : Mat n} {w : List (Fin n)} (hw : Restores P w) : Equiv.Perm (Ext P) where
  toFun := extMap hw
  invFun := extMap hw.reverse
  left_inv := by
    rintro ⟨m, E, hE⟩
    exact ext_eq (actW_reverse_actW w E)
  right_inv := by
    rintro ⟨m, E, hE⟩
    exact ext_eq (actW_actW_reverse w E)

lemma actPerm_apply {P : Mat n} {w : List (Fin n)} (hw : Restores P w) (x : Ext P) :
    actPerm hw x = extMap hw x := rfl

lemma actPerm_nil (P : Mat n) : actPerm (Restores.nil P) = 1 := by
  ext1 x; rcases x with ⟨m, E, hE⟩; rfl

lemma actPerm_append {P : Mat n} {w₁ w₂ : List (Fin n)} (h₁ : Restores P w₁) (h₂ : Restores P w₂) :
    actPerm (h₁.append h₂) = actPerm h₂ * actPerm h₁ := by
  ext1 x; rcases x with ⟨m, E, hE⟩
  exact ext_eq (actW_append w₁ w₂ E)

lemma actPerm_reverse {P : Mat n} {w : List (Fin n)} (hw : Restores P w) :
    actPerm hw.reverse = (actPerm hw)⁻¹ := by
  ext1 x; rfl

/-- **The restoring group** of `P`: the permutations of the frozen extensions of `P` induced by
restoring words. -/
def restoringGroup (P : Mat n) : Subgroup (Equiv.Perm (Ext P)) where
  carrier := {σ | ∃ w, ∃ hw : Restores P w, actPerm hw = σ}
  mul_mem' := by
    rintro _ _ ⟨w₁, h₁, rfl⟩ ⟨w₂, h₂, rfl⟩
    exact ⟨w₂ ++ w₁, h₂.append h₁, actPerm_append h₂ h₁⟩
  one_mem' := ⟨[], Restores.nil P, actPerm_nil P⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.reverse, hw.reverse, actPerm_reverse hw⟩

lemma actPerm_mem {P : Mat n} {w : List (Fin n)} (hw : Restores P w) :
    actPerm hw ∈ restoringGroup P := ⟨w, hw, rfl⟩

/-! ### Kernel transport -/

/-- Kernel transport along a word, as a function of the starting vector. -/
def tr : Mat n → List (Fin n) → Vec n → Vec n
  | _, [], x => x
  | P, k :: w, x => tr (mutate k P) w (transport P x k)

lemma run_eq (P : Mat n) (x : Vec n) :
    ∀ w : List (Fin n), (⟨P, x⟩ : St (Fin n)).run w = ⟨mutateSeq w P, tr P w x⟩
  | [] => rfl
  | k :: w => by
    rw [St.run_cons, mutateSeq_cons, tr]
    exact run_eq (mutate k P) (transport P x k) w

lemma budget_add' (B : Mat n) (x y : Vec n) (k : Fin n) : budget B (x + y) k = budget B x k + budget B y k := by
  simp only [budget, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma transport_add' (B : Mat n) (x y : Vec n) (k : Fin n) :
    transport B (x + y) k = transport B x k + transport B y k := by
  funext j
  by_cases hj : j = k
  · subst hj; simp only [transport_apply_self, Pi.add_apply, budget_add']; ring
  · simp [transport_apply_of_ne _ _ hj]

lemma tr_add : ∀ (P : Mat n) (w : List (Fin n)) (x y : Vec n), tr P w (x + y) = tr P w x + tr P w y
  | _, [], _, _ => rfl
  | P, k :: w, x, y => by simp only [tr, transport_add', tr_add]

lemma tr_smul : ∀ (P : Mat n) (w : List (Fin n)) (c : ℤ) (x : Vec n), tr P w (c • x) = c • tr P w x
  | _, [], _, _ => rfl
  | P, k :: w, c, x => by simp only [tr, transport_smul, tr_smul]

lemma tr_append (P : Mat n) (w₁ w₂ : List (Fin n)) (x : Vec n) :
    tr P (w₁ ++ w₂) x = tr (mutateSeq w₁ P) w₂ (tr P w₁ x) := by
  have h := run_eq P x (w₁ ++ w₂)
  rw [St.run_append, run_eq P x w₁, run_eq] at h
  exact (congrArg St.v h).symm

/-- The kernel lattice `ker P ⊆ ℤⁿ`. -/
def kerLat (P : Mat n) : Submodule ℤ (Vec n) := LinearMap.ker P.mulVecLin

lemma mem_kerLat {P : Mat n} {x : Vec n} : x ∈ kerLat P ↔ P *ᵥ x = 0 := Iff.rfl

/-- An even skew matrix with a kernel vector is a good state. -/
lemma good_of {P : Mat n} (hs : IsSkew P) (he : AllEven P) {x : Vec n} (hx : P *ᵥ x = 0) :
    Good allAct (⟨P, x⟩ : St (Fin n)) :=
  (good_allAct_iff _).2 ⟨hs, he, hx⟩

lemma tr_mem {P : Mat n} (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w)
    {x : Vec n} (hx : x ∈ kerLat P) : tr P w x ∈ kerLat P := by
  have h := run_mulVec (good_of hs he hx) (allAct_mem w)
  rw [run_eq] at h
  simp only at h
  rw [hw] at h
  rw [mem_kerLat, h]; exact hx

lemma tr_reverse_tr {P : Mat n} (hs : IsSkew P) (he : AllEven P) {w : List (Fin n)} (hw : Restores P w)
    {x : Vec n} (hx : x ∈ kerLat P) : tr P w.reverse (tr P w x) = x := by
  have h := St.run_reverse (good_of hs he hx) (allAct_mem w)
  rw [run_eq P x w] at h
  rw [hw, run_eq] at h
  exact congrArg St.v h

/-! ### Charge conservation: the action on `Ext P` determines the kernel transport -/

/-- The extension of `P` by one frozen row `r` (frozen–frozen entry `0`). -/
def ext1 (P : Mat n) (r : Vec n) : XMat n 1 := fun a b =>
  match a, b with
  | Sum.inl i, Sum.inl j => P i j
  | Sum.inl i, Sum.inr _ => -r i
  | Sum.inr _, Sum.inl j => r j
  | Sum.inr _, Sum.inr _ => 0

lemma ext1_skew {P : Mat n} (hs : IsSkew P) (r : Vec n) : GIsSkew (ext1 P r) := by
  intro a b
  rcases a with i | f <;> rcases b with j | g
  · exact hs i j
  · simp [ext1]
  · simp [ext1]
  · simp [ext1]

lemma actBlock_ext1 (P : Mat n) (r : Vec n) : actBlock (ext1 P r) = P := by
  ext i j; rfl

lemma mulVec_extV_inr {m : ℕ} (E : XMat n m) (y : Vec n) (f : Fin m) :
    (E *ᵥ extV y) (Sum.inr f) = ∑ j, E (Sum.inr f) (Sum.inl j) * y j := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type]

/-- Charge conservation for an extension of `P` and a kernel vector, along a restoring word. -/
lemma charge {P : Mat n} (he : AllEven P) {w : List (Fin n)} {m : ℕ} (E : XMat n m)
    (hE : GIsSkew E ∧ actBlock E = P) {x : Vec n} (hx : x ∈ kerLat P) (f : Fin m) :
    (actW w E *ᵥ extV (tr P w x)) (Sum.inr f) = (E *ᵥ extV x) (Sum.inr f) := by
  have hg : Good isAct (⟨E, extV x⟩ : St (Fin n ⊕ Fin m)) :=
    good_extV hE.1 (by rw [hE.2]; exact he) (by rw [hE.2]; exact hx)
  have hact : ∀ k ∈ w.map Sum.inl, isAct (m := m) k := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    trivial
  have h := run_mulVec hg hact
  rw [run_extV, hE.2, run_eq] at h
  exact congrFun h (Sum.inr f)

/-- Words with the same action on `Ext P` have the same kernel transport on `ker P`. -/
theorem tr_eq_of_actPerm_eq {P : Mat n} (hs : IsSkew P) (he : AllEven P) {w₁ w₂ : List (Fin n)}
    (h₁ : Restores P w₁) (h₂ : Restores P w₂) (h : actPerm h₁ = actPerm h₂) {x : Vec n}
    (hx : x ∈ kerLat P) : tr P w₁ x = tr P w₂ x := by
  funext j
  -- the extension that `w₁` (equivalently `w₂`) maps to the one with frozen row `e_j`
  set r : Vec n := Pi.single j 1 with hr
  set E₀ := ext1 P r
  have hE₀ : GIsSkew E₀ ∧ actBlock E₀ = P := ⟨ext1_skew hs r, actBlock_ext1 P r⟩
  set E := actW w₁.reverse E₀
  have hE : GIsSkew E ∧ actBlock E = P :=
    ⟨hE₀.1.gmutateSeq _, by rw [actBlock_gmutateSeq, hE₀.2]; exact h₁.reverse⟩
  have e1 : actW w₁ E = E₀ := actW_actW_reverse w₁ E₀
  have e2 : actW w₂ E = E₀ := by
    have := congrArg (fun σ : Equiv.Perm (Ext P) => σ ⟨1, E, hE⟩) h
    simp only [actPerm_apply, extMap_mk] at this
    have h2 := congrArg (fun x : Ext P => x.1) this
    -- compare the matrices
    have h3 : actW w₁ E = actW w₂ E := by
      have := Sigma.ext_iff.1 this
      exact Subtype.ext_iff.1 (eq_of_heq this.2)
    rw [← h3, e1]
  have c1 := charge (w := w₁) he E hE hx 0
  have c2 := charge (w := w₂) he E hE hx 0
  rw [e1] at c1; rw [e2] at c2
  have key : ∀ y : Vec n, (E₀ *ᵥ extV y) (Sum.inr 0) = y j := by
    intro y
    rw [mulVec_extV_inr]
    simp [E₀, ext1, hr, Pi.single_apply]
  rw [key] at c1 c2
  rw [c1, c2]

/-! ### Kernel determination (T1) -/

section Strict

variable {P : Mat n} {v : Vec n}

lemma strict_mem_kerLat (hP : IsStrictSource P v) : v ∈ kerLat P := hP.ker

/-- **Kernel determination** (wiki "kernel determination"; prover Theorem 1, improved-gadget-3.txt
line 3756; `PROVER-PROMPT-DECIDE.md` F9). For a strict source `(P, v)`, a restoring word whose kernel transport
fixes `v` acts trivially on every frozen extension of `P`, frozen–frozen block included. -/
theorem kernel_determination (hP : IsStrictSource P v) {w : List (Fin n)} (hw : Restores P w)
    (hv : tr P w v = v) {m : ℕ} (E : XMat n m) (hE : GIsSkew E ∧ actBlock E = P) : actW w E = E := by
  set s : St (Fin n ⊕ Fin m) := ⟨E, extV v⟩ with hsdef
  have hg : Good isAct s := good_extV hE.1 (by rw [hE.2]; exact hP.even) (by rw [hE.2]; exact hP.ker)
  have hnn : ∀ i, 0 ≤ s.v i := by
    intro i; rcases i with i | f
    · exact le_of_lt (hP.pos i)
    · exact le_refl 0
  have hpos : ∀ i, isAct i → 0 < s.v i := by
    intro i hi; rcases i with i | f
    · exact hP.pos i
    · exact (hi : False).elim
  have hb : ∀ k, isAct k → SInc s k := by
    intro k hk; rcases k with k | f
    · rw [hsdef, sInc_extV_iff, hE.2]; exact hP.strict k
    · exact (hk : False).elim
  have hact : ∀ k ∈ w.map Sum.inl, isAct (m := m) k := by
    intro k hk
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    trivial
  obtain ⟨ks, hks, hrun⟩ := normalize_strict hg hnn hpos hb _ hact
  have hend : s.run (w.map Sum.inl) = ⟨actW w E, extV v⟩ := by
    rw [hsdef, run_extV, hE.2, run_eq, hv]
  have hsum := hks.sum_add_length_le
  rw [hrun, hend] at hsum
  have hlen : ks.length = 0 := by
    have : (ks.length : ℤ) ≤ 0 := by simp only [hsdef] at hsum; linarith
    omega
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  have h2 : s = ⟨actW w E, extV v⟩ := hrun.trans hend
  exact (congrArg St.B h2).symm

/-- Two restoring words transporting `v` to the same vector act identically on every frozen extension. -/
theorem actPerm_eq_of_tr_eq (hP : IsStrictSource P v) {w₁ w₂ : List (Fin n)} (h₁ : Restores P w₁)
    (h₂ : Restores P w₂) (h : tr P w₁ v = tr P w₂ v) : actPerm h₁ = actPerm h₂ := by
  have hrev : tr P (w₁ ++ w₂.reverse) v = v := by
    rw [tr_append, h₁, h, tr_reverse_tr hP.skew hP.even h₂ (strict_mem_kerLat hP)]
  ext1 x; rcases x with ⟨m, E, hE⟩
  refine ext_eq ?_
  have hk := kernel_determination hP (h₁.append h₂.reverse) hrev E hE
  rw [actW_append] at hk
  have := congrArg (actW w₂) hk
  rwa [actW_actW_reverse] at this

end Strict

end Restoring
