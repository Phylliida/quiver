import QuiverMutation.ClusterCat

/-!
# Mutation of cluster-tilting objects

From the uniqueness of complements: mutation is characterised by any complement (`mutCT_eq`), is
involutive (`mutCT_mutCT`), and paths followed by their reverses cancel (`foldl_append_reverse`).
`τ_C` is injective on lifts (`tauC_injOn`), maps cluster-tilting objects to cluster-tilting objects
(`isCT_tauC`), and commutes with mutation (`mutCT_tauC`, `foldl_tauC`).
-/

namespace QuiverMutation

open Matrix

variable {n : ℕ}

namespace DerivedModel

variable {B0 : Mat n} {D : DerivedModel B0}

lemma mutCT_spec (hc : D.ComplementUnique) (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n) :
    ∃ X, D.IsFD X ∧ X ≠ T.1 k ∧ D.IsCT (Function.update T.1 k X) ∧
      (mutCT hc T k).1 = Function.update T.1 k X :=
  ⟨_, (Classical.choose_spec (hc T.1 k T.2).exists).1,
    (Classical.choose_spec (hc T.1 k T.2).exists).2.1,
    (Classical.choose_spec (hc T.1 k T.2).exists).2.2, rfl⟩

/-- Mutation is given by any complement different from `T k`. -/
lemma mutCT_eq (hc : D.ComplementUnique) (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n)
    {Y : D.Obj} (hY : D.IsFD Y) (hne : Y ≠ T.1 k) (hct : D.IsCT (Function.update T.1 k Y)) :
    (mutCT hc T k).1 = Function.update T.1 k Y := by
  obtain ⟨X, hX, hXne, hXct, hmut⟩ := mutCT_spec hc T k
  rw [hmut, (hc T.1 k T.2).unique ⟨hX, hXne, hXct⟩ ⟨hY, hne, hct⟩]

lemma mutCT_mutCT (hc : D.ComplementUnique) (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n) :
    mutCT hc (mutCT hc T k) k = T := by
  obtain ⟨X, hX, hXne, hXct, hmut⟩ := mutCT_spec hc T k
  apply Subtype.ext
  have hT' : (mutCT hc T k).1 k = X := by rw [hmut, Function.update_self]
  rw [mutCT_eq hc (mutCT hc T k) k (T.2.fd k) (by rw [hT']; exact Ne.symm hXne)
    (by rw [hmut, Function.update_idem, Function.update_eq_self]; exact T.2)]
  rw [hmut, Function.update_idem, Function.update_eq_self]

lemma foldl_append_reverse (hc : D.ComplementUnique) :
    ∀ (l : List (Fin n)) (T : {T : Fin n → D.Obj // D.IsCT T}),
      (l ++ l.reverse).foldl (mutCT hc) T = T
  | [], T => rfl
  | k :: l, T => by
    rw [List.reverse_cons, List.cons_append, List.foldl_cons, ← List.append_assoc,
      List.foldl_append, foldl_append_reverse hc l, List.foldl_cons, List.foldl_nil,
      mutCT_mutCT]

lemma ctOf_append (hc : D.ComplementUnique) (l p : List (Fin n)) :
    ctOf hc (l ++ p) = p.foldl (mutCT hc) (ctOf hc l) := by
  simp [ctOf, List.foldl_append]

/-! ### `τ_C` -/

lemma tauC_of_P (i : Fin n) : D.tauC (D.P i) = D.sh (D.P i) := by
  unfold tauC; rw [if_pos ⟨i, rfl⟩]

lemma tauC_of_not_P {X : D.Obj} (h : ∀ i, X ≠ D.P i) : D.tauC X = D.tau X := by
  unfold tauC; rw [if_neg (by push Not; exact h)]

lemma sh_ne_mod_of_mod {M N : D.Obj} (hM : D.IsMod M) (hN : D.IsMod N) : D.sh M ≠ N := by
  intro h
  have := D.mod_unique M N 1 0 hM hN (by simp [h])
  omega

/-- `τ_C` is injective on lifts. -/
lemma tauC_injOn {X Y : D.Obj} (hX : D.IsFD X) (hY : D.IsFD Y) (h : D.tauC X = D.tauC Y) :
    X = Y := by
  by_cases hXP : ∃ i, X = D.P i <;> by_cases hYP : ∃ j, Y = D.P j
  · obtain ⟨i, rfl⟩ := hXP; obtain ⟨j, rfl⟩ := hYP
    rw [tauC_of_P, tauC_of_P] at h; exact D.sh.injective h
  · exfalso
    obtain ⟨i, rfl⟩ := hXP; push Not at hYP
    rw [tauC_of_P, tauC_of_not_P hYP] at h
    -- `Y = τ⁻¹ (P_i[1]) = (τ⁻¹ P_i)[1]`, not a lift
    have hY' : Y = D.sh (D.tau.symm (D.P i)) :=
      D.tau.injective (by rw [← D.sh_tau, Equiv.apply_symm_apply]; exact h.symm)
    have hm : D.IsMod (D.tau.symm (D.P i)) := by
      have := D.T_mod (-1) i (by norm_num)
      simpa [_root_.zpow_neg, zpow_one] using this
    rcases hY with hYm | ⟨j, hj⟩
    · exact sh_ne_mod_of_mod hm hYm hY'.symm
    · rw [hY'] at hj
      have h2 := D.sh.injective hj
      have := D.T_cls_inj (-1, i) (0, j) (by simp [_root_.zpow_neg, zpow_one, h2])
      simp at this
  · exfalso
    obtain ⟨j, rfl⟩ := hYP; push Not at hXP
    rw [tauC_of_P, tauC_of_not_P hXP] at h
    have hX' : X = D.sh (D.tau.symm (D.P j)) :=
      D.tau.injective (by rw [← D.sh_tau, Equiv.apply_symm_apply]; exact h)
    have hm : D.IsMod (D.tau.symm (D.P j)) := by
      have := D.T_mod (-1) j (by norm_num)
      simpa [_root_.zpow_neg, zpow_one] using this
    rcases hX with hXm | ⟨i, hi⟩
    · exact sh_ne_mod_of_mod hm hXm hX'.symm
    · rw [hX'] at hi
      have h2 := D.sh.injective hi
      have := D.T_cls_inj (-1, j) (0, i) (by simp [_root_.zpow_neg, zpow_one, h2])
      simp at this
  · push Not at hXP hYP
    rw [tauC_of_not_P hXP, tauC_of_not_P hYP] at h
    exact D.tau.injective h

/-- `τ_C` preserves cluster-tilting objects. -/
lemma isCT_tauC (C : D.ClusterModel) {T : Fin n → D.Obj} (hT : D.IsCT T) :
    D.IsCT (fun i => D.tauC (T i)) where
  fd i := C.tauC_fd _ (hT.fd i)
  inj i j h := hT.inj (tauC_injOn (hT.fd i) (hT.fd j) h)
  rigid i j := by rw [C.tauC_ext _ _ (hT.fd i) (hT.fd j)]; exact hT.rigid i j

/-- The cluster-tilting object `τ_C T`. -/
noncomputable def tauCT (C : D.ClusterModel) (T : {T : Fin n → D.Obj // D.IsCT T}) :
    {T : Fin n → D.Obj // D.IsCT T} := ⟨fun i => D.tauC (T.1 i), isCT_tauC C T.2⟩

/-- Mutation commutes with `τ_C`. -/
lemma mutCT_tauC (C : D.ClusterModel) (T : {T : Fin n → D.Obj // D.IsCT T}) (k : Fin n) :
    mutCT C.complement (tauCT C T) k = tauCT C (mutCT C.complement T k) := by
  obtain ⟨X, hX, hXne, hXct, hmut⟩ := mutCT_spec C.complement T k
  apply Subtype.ext
  have hupd : (fun i => D.tauC (Function.update T.1 k X i)) =
      Function.update (fun i => D.tauC (T.1 i)) k (D.tauC X) := by
    funext i; by_cases hi : i = k
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  rw [mutCT_eq C.complement (tauCT C T) k (C.tauC_fd X hX)
    (fun h => hXne (tauC_injOn hX (T.2.fd k) h))
    (by show D.IsCT (Function.update (fun i => D.tauC (T.1 i)) k (D.tauC X))
        rw [← hupd]; exact isCT_tauC C hXct)]
  show Function.update (fun i => D.tauC (T.1 i)) k (D.tauC X) =
    fun i => D.tauC ((mutCT C.complement T k).1 i)
  rw [hmut, hupd]

lemma foldl_tauC (C : D.ClusterModel) :
    ∀ (p : List (Fin n)) (T : {T : Fin n → D.Obj // D.IsCT T}),
      p.foldl (mutCT C.complement) (tauCT C T) = tauCT C (p.foldl (mutCT C.complement) T)
  | [], T => rfl
  | k :: p, T => by rw [List.foldl_cons, mutCT_tauC, foldl_tauC C p, List.foldl_cons]

end DerivedModel

end QuiverMutation
