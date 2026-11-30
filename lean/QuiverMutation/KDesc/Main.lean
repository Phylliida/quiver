import QuiverMutation.KDesc.Compute

/-!
# Kernel-vector descent, part 4: the main theorems (BLUEPRINT-K, milestone K4)

See `docs/kernel-descent/BLUEPRINT-K.md`, §2.3 (Theorem B), §2.5 (normal form), §2.6 (correctness).

The class 𝒦 (`InKD B`): `B` is mutation equivalent (up to simultaneous relabelling) to a strict source `S`
(even skew, positive kernel vector, strict budgets) with `dim_ℚ ker S = 1`.

* `strictSource_unique` (**Theorem B, matrix level**): two mutation-equivalent strict sources, one with a
  one-dimensional kernel, are relabellings of each other. Without `KerDimOne` this fails:
  `not_unique_dim2` (by `decide`).
* `kdSource_sound`, `kdSource_complete`, and the unconditional main theorems
  `kdMem_iff : kdMem B = true ↔ InKD B` and `kdDecide_iff : kdDecide B B' = true ↔ InKD B ∧ MutEquiv B B'`.
* `inKD_iff`: `InKD B ↔ (∃ S v, IsStrictSource S v ∧ MutEquiv S B) ∧ KerDimOne B`.
-/

namespace KDesc

open QuiverMutation Matrix Tang

variable {n : ℕ}

/-- **The class 𝒦**: mutation equivalent to a strict source with one-dimensional kernel. -/
def InKD (B : Mat n) : Prop := ∃ S v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B

/-! ### Small facts -/

/-- `KerDimOne` forces `n ≥ 1` (for `n = 0` the kernel is `0`-dimensional). -/
lemma kerDimOne_pos {B : Mat n} (h : KerDimOne B) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    unfold KerDimOne at h
    have := Submodule.finrank_le (LinearMap.ker (B.map (Int.cast : ℤ → ℚ)).mulVecLin)
    rw [h, Module.finrank_fin_fun] at this
    omega
  · exact hn

lemma IsStrictSource.ne_zero {B : Mat n} {v : Vec n} (hS : IsStrictSource B v) (hn : 0 < n) : v ≠ 0 := by
  intro h0
  have := hS.pos ⟨0, hn⟩
  rw [h0] at this
  exact lt_irrefl _ this

lemma MutEquiv.refl' (B : Mat n) : MutEquiv B B := ⟨[], 1, rfl⟩

/-- 𝒦 is closed under mutation equivalence. -/
lemma InKD.of_mutEquiv {B B' : Mat n} (h : InKD B) (h' : MutEquiv B B') : InKD B' := by
  obtain ⟨S, v, hS, hk, hSB⟩ := h
  exact ⟨S, v, hS, hk, hSB.trans h'⟩

/-- **Normal form of 𝒦** (BLUEPRINT-K §2.5): no relabelling is needed. -/
theorem inKD_normal_form {B : Mat n} (h : InKD B) :
    ∃ S v ks, IsStrictSource S v ∧ KerDimOne S ∧ mutateSeq ks S = B := by
  obtain ⟨S, v, hS, hk, ks, π, hks⟩ := h
  have hn := kerDimOne_pos hk
  refine ⟨relabel π.symm S, v ∘ π.symm, ks.map π, hS.relabel π.symm, ?_, ?_⟩
  · exact (kerDimOne_relabel_iff hS.skew hS.ker (hS.ne_zero hn) π.symm).2 hk
  · have e := relabel_mutateSeq π.symm (ks.map π) S
    rw [List.map_map, Equiv.symm_comp_self, List.map_id, hks, relabel_symm] at e
    exact e.symm

/-! ### Theorem B, matrix level -/

/-- **Theorem B (matrix level).** Two mutation-equivalent strict sources, the first with
`dim_ℚ ker = 1`, are relabellings of each other. (False without `KerDimOne`: `not_unique_dim2`.) -/
theorem strictSource_unique {S S' : Mat n} {v v' : Vec n} (hS : IsStrictSource S v) (hk : KerDimOne S)
    (hS' : IsStrictSource S' v') (h : MutEquiv S S') : ∃ π : Equiv.Perm (Fin n), relabel π S' = S := by
  obtain ⟨ws, π, hws⟩ := h
  refine ⟨π, ?_⟩
  have hn := kerDimOne_pos hk
  have hsB : ((⟨S, v⟩ : St (Fin n)).run ws).B = relabel π S' := by
    rw [run_B_eq_mutateSeq]; exact hws
  have hT : IsStrictSource (relabel π S') (v' ∘ π) := hS'.relabel π
  have hadjS : adjugate S ≠ 0 := (kerDimOne_iff hS.skew hS.ker (hS.ne_zero hn)).1 hk
  have hadjT : adjugate (relabel π S') ≠ 0 := by
    rw [← hws]; exact (adjugate_mutateSeq_ne_zero_iff hS.skew ws).2 hadjS
  have hw : relabel π S' *ᵥ ((⟨S, v⟩ : St (Fin n)).run ws).v = 0 := by
    rw [← hsB]; exact run_ker hS ws
  obtain ⟨a, b, ha, hb, hab⟩ := pos_ker_proportional hadjT hw hT.ker (run_pos hS ws) hT.pos
  have hSa : IsStrictSource S (a • v) := (isStrictSource_smul_iff ha).2 hS
  have hrun : (⟨S, a • v⟩ : St (Fin n)).run ws = ⟨relabel π S', b • (v' ∘ π)⟩ := by
    have e : (⟨S, a • v⟩ : St (Fin n)) = (⟨S, v⟩ : St (Fin n)).smul a := rfl
    rw [e, St.run_smul]
    ext1
    · simp only [St.smul_B]; exact hsB
    · simp only [St.smul_v]; exact hab
  have hstrict : IsStrictSource ((⟨S, a • v⟩ : St (Fin n)).run ws).B
      ((⟨S, a • v⟩ : St (Fin n)).run ws).v := by
    rw [hrun]; exact (isStrictSource_smul_iff hb).2 hT
  have hfin := strictSource_unique_state' hSa ws hstrict
  rw [hrun] at hfin
  exact congrArg St.B hfin

/-! ### Soundness and completeness of `kdSource` -/

/-- **Soundness**: an accepted input lies in 𝒦, and the output is a strict source of its class. -/
theorem kdSource_sound {B S : Mat n} (h : kdSource B = some S) :
    ∃ v, IsStrictSource S v ∧ KerDimOne S ∧ MutEquiv S B := by
  obtain ⟨hskew, heven, p, hp, hstrict, hSB⟩ := kdSource_eq_some.1 h
  subst hSB
  obtain ⟨hBp, -, hadj⟩ := posKer_sound hp
  obtain ⟨ds, -, hrun, -, -⟩ := descend_spec (∑ i, p i).toNat ⟨B, p⟩
  have hgood : Good allAct (⟨B, p⟩ : St (Fin n)) := (good_allAct_iff _).2 ⟨hskew, heven, hBp⟩
  have hback := St.run_reverse hgood (allAct_mem ds)
  rw [hrun] at hback
  have hB : mutateSeq ds.reverse (descend (∑ i, p i).toNat ⟨B, p⟩).B = B := by
    have := congrArg St.B hback; rwa [run_B_eq_mutateSeq] at this
  have hsfB : (descend (∑ i, p i).toNat ⟨B, p⟩).B = mutateSeq ds B := by
    rw [← hrun, run_B_eq_mutateSeq]
  obtain ⟨j, -, -⟩ := adjugate_ne_zero_iff_exists.1 hadj
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  refine ⟨_, hstrict, ?_, ds.reverse, 1, ?_⟩
  · have hadj' : adjugate (descend (∑ i, p i).toNat ⟨B, p⟩).B ≠ 0 := by
      rw [hsfB]; exact (adjugate_mutateSeq_ne_zero_iff hskew ds).2 hadj
    exact (kerDimOne_iff hstrict.skew hstrict.ker (hstrict.ne_zero hn)).2 hadj'
  · rw [hB]; rfl

/-- **Completeness**: every member of 𝒦 is accepted. -/
theorem kdSource_complete {B : Mat n} (h : InKD B) : ∃ S, kdSource B = some S := by
  obtain ⟨S₁, v₁, ks, hS₁, hk₁, hB⟩ := inKD_normal_form h
  have hn := kerDimOne_pos hk₁
  -- the transported vector at `B`
  have hsB : ((⟨S₁, v₁⟩ : St (Fin n)).run ks).B = B := by rw [run_B_eq_mutateSeq]; exact hB
  obtain ⟨hskew, heven, hw⟩ := (good_allAct_iff _).1 (hS₁.good_run ks)
  rw [hsB] at hskew heven hw
  have hwpos : ∀ i, 0 < ((⟨S₁, v₁⟩ : St (Fin n)).run ks).v i := run_pos hS₁ ks
  have hadj : adjugate B ≠ 0 := by
    rw [← hB]
    exact (adjugate_mutateSeq_ne_zero_iff hS₁.skew ks).2
      ((kerDimOne_iff hS₁.skew hS₁.ker (hS₁.ne_zero hn)).1 hk₁)
  obtain ⟨p, a, b, hp, ha, hb, hab⟩ := posKer_complete hadj hw hwpos
  -- the greedy run
  obtain ⟨ds, hds, hrun, -, hstop⟩ := descend_spec (∑ i, p i).toNat ⟨B, p⟩
  have hS₂ : IsStrictSource S₁ (b • v₁) := (isStrictSource_smul_iff hb).2 hS₁
  have heq : (⟨S₁, b • v₁⟩ : St (Fin n)).run ks = (⟨B, p⟩ : St (Fin n)).smul a := by
    have e : (⟨S₁, b • v₁⟩ : St (Fin n)) = (⟨S₁, v₁⟩ : St (Fin n)).smul b := rfl
    rw [e, St.run_smul]
    ext1
    · simp only [St.smul_B]; exact hsB
    · simp only [St.smul_v]; exact hab.symm
  have hds' : DescPath allAct ds ((⟨S₁, b • v₁⟩ : St (Fin n)).run ks) := by
    rw [heq]; exact (descPath_smul_iff ha ds _).2 hds
  have hend : ((⟨S₁, b • v₁⟩ : St (Fin n)).run ks).run ds =
      (descend (∑ i, p i).toNat ⟨B, p⟩).smul a := by
    rw [heq, St.run_smul, hrun]
  -- the final state is positive
  have hsfpos : ∀ i, 0 < (descend (∑ i, p i).toNat ⟨B, p⟩).v i := by
    intro i
    have h1 := descPath_end_ge' hS₂ ks hds' i
    rw [hend] at h1
    have h2 := hS₂.pos i
    simp only [St.smul_v, Pi.smul_apply, smul_eq_mul] at h1 h2
    exact pos_of_mul_pos_right (lt_of_lt_of_le h2 h1) ha.le
  -- the fuel suffices
  have hlt : ds.length < (∑ i, p i).toNat := by
    have h1 := hds.length_add_sum_le
    rw [hrun] at h1
    have h2 : 0 < ∑ i, (descend (∑ i, p i).toNat ⟨B, p⟩).v i :=
      Finset.sum_pos (fun i _ => hsfpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Int.lt_toNat.2 (by linarith)
  have hno : NoDesc allAct (descend (∑ i, p i).toNat ⟨B, p⟩) := hstop hlt
  obtain ⟨L, -, hmax, -, -⟩ := descent_theorem hS₂ ks
  have hfin := (hmax ds hds' (by rw [hend]; exact (noDesc_smul_iff ha _).2 hno)).2
  rw [hend] at hfin
  have hsfB : (descend (∑ i, p i).toNat ⟨B, p⟩).B = S₁ := congrArg St.B hfin
  have hsfv : a • (descend (∑ i, p i).toNat ⟨B, p⟩).v = b • v₁ := congrArg St.v hfin
  have hstrict : IsStrictSource (descend (∑ i, p i).toNat ⟨B, p⟩).B
      (descend (∑ i, p i).toNat ⟨B, p⟩).v := by
    rw [hsfB]; apply (isStrictSource_smul_iff ha).1; rw [hsfv]; exact hS₂
  exact ⟨_, kdSource_eq_some.2 ⟨hskew, heven, p, hp, hstrict, rfl⟩⟩

/-! ### Main theorems -/

/-- **Main theorem (membership).** `kdMem` decides the class 𝒦. -/
theorem kdMem_iff (B : Mat n) : kdMem B = true ↔ InKD B := by
  rw [kdMem_eq_true_iff]
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨v, hv, hk, hSB⟩ := kdSource_sound hS
    exact ⟨S, v, hv, hk, hSB⟩
  · exact kdSource_complete

/-- **Main theorem (equivalence).** `kdDecide B B'` holds iff `B ∈ 𝒦` and `B, B'` are mutation
equivalent up to simultaneous relabelling. Unconditional. -/
theorem kdDecide_iff (B B' : Mat n) : kdDecide B B' = true ↔ InKD B ∧ MutEquiv B B' := by
  rw [kdDecide_eq_true_iff]
  constructor
  · rintro ⟨S, S', h1, h2, π, hπ⟩
    obtain ⟨v, hv, hk, hSB⟩ := kdSource_sound h1
    obtain ⟨v', hv', hk', hS'B'⟩ := kdSource_sound h2
    have hSS' : MutEquiv S S' := ⟨[], π, hπ.symm⟩
    exact ⟨⟨S, v, hv, hk, hSB⟩, hSB.symm.trans (hSS'.trans hS'B')⟩
  · rintro ⟨hB, hBB'⟩
    obtain ⟨S, h1⟩ := kdSource_complete hB
    obtain ⟨S', h2⟩ := kdSource_complete (hB.of_mutEquiv hBB')
    obtain ⟨v, hv, hk, hSB⟩ := kdSource_sound h1
    obtain ⟨v', hv', -, hS'B'⟩ := kdSource_sound h2
    obtain ⟨π, hπ⟩ := strictSource_unique hv hk hv' (hSB.trans (hBB'.trans hS'B'.symm))
    exact ⟨S, S', h1, h2, π, hπ⟩

/-- On 𝒦, `kdDecide` decides mutation equivalence. -/
theorem kdDecide_iff_of_mem {B B' : Mat n} (hB : InKD B) : kdDecide B B' = true ↔ MutEquiv B B' := by
  rw [kdDecide_iff]; exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩

/-- The output of `kdSource` is the unique strict source of the class, up to relabelling. -/
theorem kdSource_unique {B S S' : Mat n} {v' : Vec n} (h : kdSource B = some S)
    (hS' : IsStrictSource S' v') (hS'B : MutEquiv S' B) : ∃ π : Equiv.Perm (Fin n), relabel π S' = S := by
  obtain ⟨v, hv, hk, hSB⟩ := kdSource_sound h
  exact strictSource_unique hv hk hS' (hSB.trans hS'B.symm)

/-- 𝒦 with the kernel condition on `B` itself. -/
theorem inKD_iff (B : Mat n) :
    InKD B ↔ (∃ S v, IsStrictSource S v ∧ MutEquiv S B) ∧ KerDimOne B := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨S, v, hS, -, hSB⟩ := h
      exact ⟨S, v, hS, hSB⟩
    · obtain ⟨S₁, v₁, ks, hS₁, hk₁, hB⟩ := inKD_normal_form h
      rw [← hB]
      exact (kerDimOne_mutateSeq_iff hS₁.skew hS₁.ker (hS₁.ne_zero (kerDimOne_pos hk₁)) ks).2 hk₁
  · rintro ⟨⟨S, v, hS, ks, π, hks⟩, hkB⟩
    have hn := kerDimOne_pos hkB
    refine ⟨S, v, hS, ?_, ks, π, hks⟩
    obtain ⟨w, hw, hw0⟩ := exists_ker_mutateSeq hS.skew hS.ker (hS.ne_zero hn) ks
    have e1 := kerDimOne_relabel_iff (mutateSeq_isSkew ks hS.skew) hw hw0 π.symm
    rw [hks, relabel_symm] at e1
    have e2 := kerDimOne_mutateSeq_iff hS.skew hS.ker (hS.ne_zero hn) ks
    rw [hks] at e2
    exact e2.1 (e1.1 hkB)

/-! ### The kernel-dimension-2 counterexample (BLUEPRINT-K §2.3) -/

/-- Rank 2, kernel dimension 2; a strict source for `(5,6,6,3)`. -/
def S4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 4, 2; 6, -4, 0, -2; 0, -2, 2, 0]
/-- `T4 = μ₄ S4`; a strict source for `(7,6,6,3)`. -/
def T4 : Mat 4 := !![0, 6, -6, 0; -6, 0, 8, -2; 6, -8, 0, 2; 0, 2, -2, 0]

/-- **Matrix-level uniqueness fails without `KerDimOne`.** `S4` and `T4 = μ₄ S4` are strict sources
(for suitable vectors), mutation equivalent, and not relabellings of each other. -/
theorem not_unique_dim2 : IsStrictSource S4 ![5, 6, 6, 3] ∧ IsStrictSource T4 ![7, 6, 6, 3] ∧
    mutate 3 S4 = T4 ∧ ¬ ∃ π : Equiv.Perm (Fin 4), relabel π T4 = S4 := by
  decide

/-- The same statement with `MutEquiv`. -/
theorem not_unique_dim2' : ∃ (S T : Mat 4) (v w : Vec 4), IsStrictSource S v ∧ IsStrictSource T w ∧
    MutEquiv S T ∧ ¬ ∃ π : Equiv.Perm (Fin 4), relabel π T = S := by
  obtain ⟨h1, h2, h3, h4⟩ := not_unique_dim2
  exact ⟨S4, T4, _, _, h1, h2, ⟨[3], 1, by rw [mutateSeq_cons, mutateSeq_nil, h3]; rfl⟩, h4⟩

end KDesc
