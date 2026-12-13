import QuiverMutation.CounterSim.Lift

/-!
# The branch table of a machine and the maps `F_r` (P6 proof, §§1.1–1.2)

* `brD M r`: the descriptor of branch `r` (`none` for dummies).
* `tv M r`, `dsp M r`, `Fm M r`: `t_r`, `d_r`, `F_r(z) = z + t_r(z) d_r` (zero for dummies).
* `lstep_of_dom`, `exists_branch_of_lstep`: lifted steps are exactly the branch firings.
* `Fm_enc` (Lemma 1, consequence): on valid `z`, `t_r ∈ {-1,0,1}`, `F_r(z)` is valid,
  `t_r(F_r z) = -t_r(z)`, and the change is a stutter, a forward edge or a backward edge.
-/

namespace CounterSim

variable {m s : ℕ}

namespace Machine

variable (M : Machine m s)

/-- The descriptor of branch `r`. -/
def brD : Br s → Option (BrD m s)
  | none => none
  | some (q, e, k) =>
    match M q, k with
    | .inc i q', false => some ⟨.inc, some (q, e), liftQ q' (!e), i⟩
    | .inc _ _, true => none
    | .jzdec i q' _, false => some ⟨.dec, some (q, e), liftQ q' (!e), i⟩
    | .jzdec i _ q'', true => some ⟨.zero, some (q, e), liftQ q'' (!e), i⟩

lemma brD_ab {r : Br s} {d : BrD m s} (h : M.brD r = some d) : d.a ≠ d.b := by
  rcases r with _ | ⟨q, e, k⟩
  · simp [brD] at h
  · simp only [brD] at h
    cases hM : M q with
    | inc i q' =>
      rw [hM] at h
      cases k <;> simp at h
      subst h; exact (liftQ_ne_some _ _ _).symm
    | jzdec i q' q'' =>
      rw [hM] at h
      cases k <;> simp at h <;> subst h <;> exact (liftQ_ne_some _ _ _).symm

lemma lstep_of_dom {r : Br s} {d : BrD m s} (h : M.brD r = some d) {c : LConfig m s}
    (hc : d.Dom c) : M.lstep c = some (d.fwd c) := by
  rcases r with _ | ⟨q, e, k⟩
  · simp [brD] at h
  rcases c with ⟨cq, cr⟩
  obtain ⟨hq, hk⟩ := hc
  simp only [brD] at h
  cases hM : M q with
  | inc i q' =>
    rw [hM] at h
    cases k <;> simp at h
    subst h; simp only at hq; subst hq
    simp [lstep, hM, BrD.fwd, BrD.upd]
  | jzdec i q' q'' =>
    rw [hM] at h
    cases k <;> simp at h <;> subst h <;> simp only at hq hk <;> subst hq
    · have : cr i ≠ 0 := by omega
      simp [lstep, hM, BrD.fwd, BrD.upd, this]
    · simp [lstep, hM, BrD.fwd, BrD.upd, hk]

lemma exists_branch_of_lstep {c c' : LConfig m s} (h : M.lstep c = some c') :
    ∃ r d, M.brD r = some d ∧ d.Dom c ∧ d.fwd c = c' := by
  rcases c with ⟨cq, cr⟩
  rcases cq with _ | ⟨q, e⟩
  · simp [lstep] at h
  cases hM : M q with
  | inc i q' =>
    refine ⟨some (q, e, false), ⟨.inc, some (q, e), liftQ q' (!e), i⟩, by simp [brD, hM], ⟨rfl, trivial⟩, ?_⟩
    simp only [lstep, hM, Option.some.injEq] at h
    rw [← h]; rfl
  | jzdec i q' q'' =>
    by_cases h0 : cr i = 0
    · refine ⟨some (q, e, true), ⟨.zero, some (q, e), liftQ q'' (!e), i⟩, by simp [brD, hM], ⟨rfl, h0⟩, ?_⟩
      simp only [lstep, hM, h0, if_true, Option.some.injEq] at h
      rw [← h]; rfl
    · refine ⟨some (q, e, false), ⟨.dec, some (q, e), liftQ q' (!e), i⟩, by simp [brD, hM],
      ⟨rfl, Nat.pos_of_ne_zero h0⟩, ?_⟩
      simp only [lstep, hM, h0, if_false, Option.some.injEq] at h
      rw [← h]; rfl

/-! ### Tests and maps per branch index (dummies are zero) -/

/-- `ℓ_{rg}` (zero for dummies). -/
def ell (r : Br s) (g : Fin 3) (z : Coord m s → ℤ) : ℤ :=
  match M.brD r with | none => 0 | some d => d.ell g z

/-- `λ_{rg}` (zero for dummies). -/
def lam (r : Br s) (g : Fin 3) : ℤ :=
  match M.brD r with | none => 0 | some d => d.lam g

/-- `d_r` (zero for dummies). -/
def dsp (r : Br s) : Coord m s → ℤ :=
  match M.brD r with | none => 0 | some d => d.disp

/-- `t_r` (zero for dummies). -/
def tv (r : Br s) (z : Coord m s → ℤ) : ℤ :=
  match M.brD r with | none => 0 | some d => d.tval z

/-- `F_r(z) = z + t_r(z) d_r`. -/
def Fm (r : Br s) (z : Coord m s → ℤ) : Coord m s → ℤ := z + M.tv r z • M.dsp r

lemma tv_eq_sum (r : Br s) (z : Coord m s → ℤ) :
    M.tv r z = ∑ g : Fin 3, M.lam r g * (M.ell r g z).sign := by
  unfold tv lam ell
  cases M.brD r with
  | none => simp
  | some d => simp [BrD.tval, Fin.sum_univ_three]

lemma ell_add_smul (r : Br s) (g : Fin 3) (z w : Coord m s → ℤ) (c : ℤ) :
    M.ell r g (z + c • w) = M.ell r g z + c * M.ell r g w := by
  unfold ell
  cases M.brD r with
  | none => simp
  | some d => exact d.ell_add_smul g z w c

lemma ell_sub (r : Br s) (g : Fin 3) (z w : Coord m s → ℤ) :
    M.ell r g (z - w) = M.ell r g z - M.ell r g w := by
  have := M.ell_add_smul r g z w (-1)
  simp only [neg_smul, one_smul, ← sub_eq_add_neg, neg_mul, one_mul] at this
  exact this

/-- **Lemma 1** (consequences used by the gates). For a valid `z = enc c`: `F_r(z)` is valid,
`t_r` is `0`, `1` or `-1`, flips sign under `F_r`, and the change is a stutter (`t = 0`), a forward
lifted step (`t = 1`) or a backward lifted step (`t = -1`). -/
theorem Fm_enc (r : Br s) (c : LConfig m s) :
    ∃ c', M.Fm r (enc c) = enc c' ∧ M.tv r (enc c') = -M.tv r (enc c) ∧
      ((M.tv r (enc c) = 0 ∧ c' = c) ∨ (M.tv r (enc c) = 1 ∧ M.lstep c = some c') ∨
        (M.tv r (enc c) = -1 ∧ M.lstep c' = some c)) := by
  classical
  unfold Fm tv dsp
  cases hd : M.brD r with
  | none => exact ⟨c, by simp, by simp, Or.inl ⟨rfl, rfl⟩⟩
  | some d =>
    simp only
    have hab := M.brD_ab hd
    by_cases hD : d.Dom c
    · have ht : d.tval (enc c) = 1 := by rw [d.tval_enc hab, if_pos hD]
      obtain ⟨hI, hnD⟩ := d.img_fwd hab hD
      have ht' : d.tval (enc (d.fwd c)) = -1 := by rw [d.tval_enc hab, if_neg hnD, if_pos hI]
      refine ⟨d.fwd c, by rw [ht, one_smul, d.enc_fwd hab hD], by rw [ht, ht'], ?_⟩
      exact Or.inr (Or.inl ⟨ht, M.lstep_of_dom hd hD⟩)
    · by_cases hI : d.Img c
      · have ht : d.tval (enc c) = -1 := by rw [d.tval_enc hab, if_neg hD, if_pos hI]
        obtain ⟨hD', hfb⟩ := d.dom_bwd hI
        have ht' : d.tval (enc (d.bwd c)) = 1 := by rw [d.tval_enc hab, if_pos hD']
        refine ⟨d.bwd c, ?_, by rw [ht, ht']; rfl, ?_⟩
        · have := d.enc_fwd hab hD'
          rw [hfb] at this
          rw [ht, this]; simp
        · refine Or.inr (Or.inr ⟨ht, ?_⟩)
          have := M.lstep_of_dom hd hD'
          rwa [hfb] at this
      · have ht : d.tval (enc c) = 0 := by rw [d.tval_enc hab, if_neg hD, if_neg hI]
        exact ⟨c, by rw [ht, zero_smul, add_zero], by rw [ht, neg_zero], Or.inl ⟨ht, rfl⟩⟩

lemma tv_enc_cases (r : Br s) (c : LConfig m s) :
    M.tv r (enc c) = 0 ∨ M.tv r (enc c) = 1 ∨ M.tv r (enc c) = -1 := by
  obtain ⟨_, _, _, h⟩ := M.Fm_enc r c
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]

/-- Every lifted step is `F_r` for a branch with `t_r = 1`. -/
theorem exists_Fm_of_lstep {c c' : LConfig m s} (h : M.lstep c = some c') :
    ∃ r, M.tv r (enc c) = 1 ∧ M.Fm r (enc c) = enc c' := by
  classical
  obtain ⟨r, d, hd, hD, rfl⟩ := M.exists_branch_of_lstep h
  have hab := M.brD_ab hd
  have ht : d.tval (enc c) = 1 := by rw [d.tval_enc hab, if_pos hD]
  refine ⟨r, ?_, ?_⟩
  · simp [tv, hd, ht]
  · simp only [Fm, tv, dsp, hd, ht, one_smul]
    exact (d.enc_fwd hab hD).symm

end Machine

end CounterSim
