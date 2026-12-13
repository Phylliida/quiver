import QuiverMutation.IceComp.Chain

/-!
# Compression (`ICEC-PROOF.md` Theorem 6.1) and ice-reachable base matrices

`compress`: for every word `ks` over principal indices there are a whole-block word `β` and an escape
sequence `E` (possibly empty) from the base `X = μ_β(B)` with `μ_ks(B) = μ_E(X)`.
`base_blockReach`: if `μ_ks(B)` is a base matrix (its principal part is `P0 A L o''` for some `o''`), then
`μ_ks(B) = μ_β(B)` for a whole-block word `β` (Corollary 6.2, base case).
-/

namespace IceComp

open Tang Matrix QuiverMutation

variable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} {L : ℤ} {o : Fin m → Fin m → ℤ}

/-- Mutations at pairwise non-adjacent vertices: only the set matters. -/
lemma gmutateSeq_perm {ι : Type*} [DecidableEq ι] {ks ks' : List ι} {B : Matrix ι ι ℤ} (hp : ks.Perm ks')
    (hnd : ks.Nodup) (hz : ∀ a ∈ ks, ∀ b ∈ ks, B a b = 0) : gmutateSeq ks B = gmutateSeq ks' B := by
  ext x y
  rw [gmutateSeq_indep ks B hnd hz, gmutateSeq_indep ks' B (hp.nodup_iff.1 hnd)
    (fun a ha b hb => hz a (hp.mem_iff.2 ha) b (hp.mem_iff.2 hb))]
  simp only [hp.mem_iff, (hp.map _).sum_eq]

/-- The chronological word of an escape sequence (stored latest first). -/
def flatE : List (Mov m) → List (Vx m)
  | [] => []
  | (_, S) :: E => flatE E ++ S

/-- The word of a list of whole-block moves. -/
def bw (β : List (Fin m)) : List (Idx m) := β.flatMap blk

/-- Orientation and data after whole-block moves. -/
def bst (A : Matrix (Fin m) (Fin m) ℤ) : (Fin m → Fin m → ℤ) × (Fin m → ℤ) → List (Fin m) →
    (Fin m → Fin m → ℤ) × (Fin m → ℤ)
  | ox, [] => ox
  | ox, i :: β => bst A (togg ox.1 i, rx A ox.2 i) β

lemma IsOrient.togg (ho : IsOrient o) (i : Fin m) : IsOrient (togg o i) := by
  intro j l hjl
  obtain ⟨h1, h2⟩ := ho j l hjl
  unfold IceComp.togg
  by_cases h : j = i ∨ l = i
  · rw [if_pos h, if_pos (by tauto)]; exact ⟨by rw [h1], by rcases h2 with e | e <;> simp [e]⟩
  · rw [if_neg h, if_neg (by tauto)]; exact ⟨h1, h2⟩

lemma bst_orient (A : Matrix (Fin m) (Fin m) ℤ) : ∀ (β : List (Fin m)) (ox : (Fin m → Fin m → ℤ) × (Fin m → ℤ)),
    IsOrient ox.1 → IsOrient (bst A ox β).1
  | [], _, h => h
  | i :: β, ox, h => bst_orient A β _ (h.togg i)

lemma bw_base (hA : PairHyp A L) : ∀ (β : List (Fin m)) (ox : (Fin m → Fin m → ℤ) × (Fin m → ℤ)),
    IsOrient ox.1 → gmutateSeq (bw β) (baseM A L ox.1 ox.2) = baseM A L (bst A ox β).1 (bst A ox β).2
  | [], _, _ => rfl
  | i :: β, ox, h => by
    rw [show bw (i :: β) = blk i ++ bw β from rfl, gmutateSeq_append, block_move hA h]
    exact bw_base hA β (togg ox.1 i, rx A ox.2 i) (h.togg i)

lemma prin_baseM (o : Fin m → Fin m → ℤ) (x : Fin m → ℤ) : prin (baseM A L o x) = P0 A L o := by
  ext ⟨i, a⟩ ⟨j, b⟩; rfl

lemma cfgE_eq_run (A : Matrix (Fin m) (Fin m) ℤ) (L : ℤ) (o : Fin m → Fin m → ℤ) :
    ∀ E : List (Mov m), cfgE A L o E = run A L o c0 (flatE E)
  | [] => rfl
  | (_, S) :: E => by
    rw [cfgE, flatE, cfgE_eq_run A L o E, run, run, run, List.foldl_append]

section
variable (hA : PairHyp A L)
include hA

lemma prin_flat (ho : IsOrient o) (x : Fin m → ℤ) (E : List (Mov m)) :
    prin (gmutateSeq ((flatE E).map some) (baseM A L o x)) = mat A L o (cfgE A L o E) := by
  rw [prin_gmutateSeq, prin_baseM, cfgE_eq_run, (mat_run hA ho _ signOK_c0).2, mat_c0]

lemma flat_zero (ho : IsOrient o) (x : Fin m → ℤ) {E : List (Mov m)} {a b : Vx m}
    (h : SL (cfgE A L o E) a b) : gmutateSeq ((flatE E).map some) (baseM A L o x) (some a) (some b) = 0 := by
  have := congrFun (congrFun (prin_flat hA ho x E) a) b
  rw [prin, submatrix_apply] at this
  rw [this]; exact mat_eq_zero_of_SL hA ho h

variable (ho : IsOrient o) {V : ℤ} (hB : Big A L V)
include ho hB

/-- **Theorem 6.1** (compression). -/
theorem compress (x : Fin m → ℤ) : ∀ ks : List (Vx m), ∃ (β : List (Fin m)) (E : List (Mov m)),
    gmutateSeq (ks.map some) (baseM A L o x) =
      gmutateSeq ((flatE E).map some) (gmutateSeq (bw β) (baseM A L o x)) ∧
    (E = [] ∨ Ev A L (bst A (o, x) β).1 E) := by
  intro ks
  induction ks using List.reverseRecOn with
  | nil => exact ⟨[], [], rfl, Or.inl rfl⟩
  | append_singleton ks k ih =>
    obtain ⟨β, E, hEq, hE⟩ := ih
    set o' := (bst A (o, x) β).1
    set x' := (bst A (o, x) β).2
    have ho' : IsOrient o' := bst_orient A β (o, x) ho
    have hX : gmutateSeq (bw β) (baseM A L o x) = baseM A L o' x' := bw_base hA β (o, x) ho
    rw [hX] at hEq
    have hstep : gmutateSeq ((ks ++ [k]).map some) (baseM A L o x) =
        gmutate (some k) (gmutateSeq ((flatE E).map some) (baseM A L o' x')) := by
      rw [List.map_append, gmutateSeq_append, hEq]; rfl
    rcases hE with rfl | hE
    · -- start an escape sequence
      refine ⟨β, [(k, [k])], by rw [hX, hstep]; rfl, Or.inr ?_⟩
      exact ⟨List.cons_ne_nil _ _, List.nodup_singleton _, by simp,
        ⟨if k.2 = 0 then 1 else 0, by
          split_ifs with h
          · simp [Prod.ext_iff, h]
          · simp [Prod.ext_iff, h]; exact fun e => h e.symm⟩⟩
    match E, hE with
    | (q, S) :: E', hE =>
    -- the state before the last move, and residents of its packet
    have hres : ∀ a ∈ S, SL (cfgE A L o' E') q a := by
      cases E' with
      | nil => intro a ha; exact ⟨(hE.blk a ha).symm, 0, by simp [cfgE, c0, ofi_zero]⟩
      | cons e E'' => exact hE.2.2.2.2
    have hSL_back : SL (cfgE A L o' ((q, S) :: E')) q k → SL (cfgE A L o' E') q k := by
      cases E' with
      | nil => intro h; exact ⟨h.1, 0, by simp [cfgE, c0, ofi_zero]⟩
      | cons e E'' =>
        obtain ⟨q', S'⟩ := e
        obtain ⟨ρ₀, hI⟩ := ev_inv hA ho' hB E'' q' S' hE.1
        exact ((MoveHyp.SL_q hA ho' hB ⟨hI, hE.2.1, hE.2.2.1, hE.2.2.2.1, hE.2.2.2.2⟩ k).1)
    have hnd : S.Nodup := by
      cases E' with
      | nil => exact hE.nd
      | cons e E'' => exact hE.2.2.2.1
    by_cases hk : SL (cfgE A L o' ((q, S) :: E')) q k
    swap
    · -- a new move at the packet of `k`
      refine ⟨β, (k, [k]) :: (q, S) :: E', by rw [hX, hstep]; simp [flatE, gmutateSeq_append], Or.inr ?_⟩
      exact ⟨hE, hk, List.cons_ne_nil _ _, List.nodup_singleton _, by simp [SL.refl]⟩
    have hk0 := hSL_back hk
    set M₀ := gmutateSeq ((flatE E').map some) (baseM A L o' x')
    have hcur : gmutateSeq ((flatE ((q, S) :: E')).map some) (baseM A L o' x') = gmutateSeq (S.map some) M₀ := by
      simp [flatE, gmutateSeq_append, M₀]
    have hz : ∀ a, SL (cfgE A L o' E') q a → ∀ b, SL (cfgE A L o' E') q b → M₀ (some a) (some b) = 0 :=
      fun a ha b hb => flat_zero hA ho' x' (ha.symm.trans hb)
    have hrest : E' = [] ∨ Ev A L o' E' := by
      cases E' with
      | nil => exact Or.inl rfl
      | cons e E'' => exact Or.inr hE.1
    -- validity of a modified last move
    have hvalid : ∀ S' : List (Vx m), S' ≠ [] → S'.Nodup → (∀ a ∈ S', SL (cfgE A L o' E') q a) →
        (E' = [] → ∃ b, (q.1, b) ∉ S') → Ev A L o' ((q, S') :: E') := by
      intro S' hne hnd' hres' hprop
      cases E' with
      | nil => exact ⟨hne, hnd', fun a ha => (hres' a ha).1.symm, hprop rfl⟩
      | cons e E'' => exact ⟨hE.1, hE.2.1, hne, hnd', hres'⟩
    by_cases hkS : k ∈ S
    · -- cancel `k` against its earlier firing
      have hm : gmutate (some k) (gmutateSeq (S.map some) M₀) = gmutateSeq ((S.erase k).map some) M₀ := by
        have hp : (S.map some).Perm (((S.erase k) ++ [k]).map some) :=
          ((List.perm_cons_erase hkS).trans (List.perm_append_comm (l₁ := [k]))).map _
        rw [gmutateSeq_perm hp (hnd.map (Option.some_injective _)) (by
          intro a ha b hb
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
          obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
          exact hz a' (hres a' ha') b' (hres b' hb'))]
        rw [List.map_append, gmutateSeq_append]; simp
      by_cases he : S.erase k = []
      · refine ⟨β, E', by rw [hX, hstep, hcur, hm, he]; rfl, hrest⟩
      · refine ⟨β, (q, S.erase k) :: E', by rw [hX, hstep, hcur, hm]; simp [flatE, gmutateSeq_append, M₀], Or.inr ?_⟩
        refine hvalid _ he (hnd.erase k) (fun a ha => hres a (List.mem_of_mem_erase ha)) ?_
        intro h0; subst h0
        obtain ⟨b, hb⟩ := hE.proper
        exact ⟨b, fun h => hb (List.mem_of_mem_erase h)⟩
    · have hm : gmutate (some k) (gmutateSeq (S.map some) M₀) = gmutateSeq ((S ++ [k]).map some) M₀ := by
        rw [List.map_append, gmutateSeq_append]; rfl
      have hnd2 : (S ++ [k]).Nodup := by
        exact (List.perm_append_singleton k S).nodup_iff.2 (List.nodup_cons.2 ⟨hkS, hnd⟩)
      have hres2 : ∀ a ∈ S ++ [k], SL (cfgE A L o' E') q a := by
        intro a ha; rcases List.mem_append.1 ha with ha | ha
        · exact hres a ha
        · rw [List.mem_singleton.1 ha]; exact hk0
      by_cases hW : E' = [] ∧ ∀ b, (q.1, b) ∈ S ++ [k]
      · -- a whole block: absorb it into `β`
        obtain ⟨rfl, hall⟩ := hW
        refine ⟨β ++ [q.1], [], ?_, Or.inl rfl⟩
        have hperm : ((S ++ [k]).map some).Perm (blk q.1) := by
          rw [List.perm_ext_iff_of_nodup (hnd2.map (Option.some_injective _)) (by
            unfold blk; exact List.nodup_ofFn.2 (fun a b h => by simpa using h))]
          intro y
          rw [mem_blk]
          constructor
          · intro hy
            obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
            exact ⟨a.2, by rw [show a = (q.1, a.2) from Prod.ext (hres2 a ha).1.symm rfl]⟩
          · rintro ⟨b, rfl⟩; exact List.mem_map.2 ⟨_, hall b, rfl⟩
        have hzb : ∀ a ∈ (S ++ [k]).map some, ∀ b ∈ (S ++ [k]).map some, M₀ a b = 0 := by
          intro a ha b hb
          obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
          obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
          exact hz a' (hres2 a' ha') b' (hres2 b' hb')
        rw [hstep, hcur, hm, gmutateSeq_perm hperm (hnd2.map (Option.some_injective _)) hzb]
        show _ = gmutateSeq [] (gmutateSeq (bw (β ++ [q.1])) (baseM A L o x))
        rw [show bw (β ++ [q.1]) = bw β ++ blk q.1 by simp [bw], gmutateSeq_append, hX]; rfl
      · refine ⟨β, (q, S ++ [k]) :: E', by rw [hX, hstep, hcur, hm]; simp [flatE, gmutateSeq_append, M₀], Or.inr ?_⟩
        refine hvalid _ (by simp) hnd2 hres2 ?_
        intro h0
        by_contra hc; push_neg at hc
        exact hW ⟨h0, hc⟩

/-- **Corollary 6.2 (base case)**: a base matrix in the ice orbit of a base matrix is reached by whole
blocks. -/
theorem base_blockReach (hm : 1 < m) (x : Fin m → ℤ) (ks : List (Vx m)) (o'' : Fin m → Fin m → ℤ)
    (h : prin (gmutateSeq (ks.map some) (baseM A L o x)) = P0 A L o'') :
    ∃ β : List (Fin m), gmutateSeq (ks.map some) (baseM A L o x) = gmutateSeq (bw β) (baseM A L o x) := by
  obtain ⟨β, E, hEq, hE⟩ := compress hA ho hB x ks
  refine ⟨β, ?_⟩
  rcases hE with rfl | hE
  · rw [hEq]; rfl
  · exfalso
    have ho' := bst_orient A β (o, x) ho
    rw [hEq, bw_base hA β (o, x) ho, prin_flat hA ho'] at h
    exact ev_ne_P0 hA ho' hB hm hE o'' h

end

end IceComp
