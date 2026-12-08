import QuiverMutation.KDescWeak.Shortest
import QuiverMutation.KDescWeak.Closure

/-!
# Weak-source decidability, part 5: the decision procedures (Theorems 3 and 4)

`docs/formalization-survey/weak/NOTE.md` §§4, 7; prover log `improved-gadget-3.txt` §§5–6.

**Flat orbits.** `flatOrbit A v` is the breadth-first closure of `[A]` under flat steps, with fuel
`(2K+1)^(n²)`, `K = flatBound A v` (Theorem 2). `mem_flatOrbit`: exactly the flat-reachable matrices.

**Theorem 4.** `flatDecide B v T` tests whether some relabelling of `T` lies in the flat orbit of `(B, v)`.
`flatDecide_iff`: for a weak source `(B, v)` (any corank) and a target `T` that is universally nondecreasing on
its nonnegative kernel, `flatDecide B v T = true ↔ MutEquiv B T`.

**Theorem 3.** `wkSource B`: greedy kernel descent (`KDesc.cdescend`) from the positive adjugate kernel vector
(`KDesc.posKer`), accepted if it ends at a weak source. `wkDecide B B'` descends both inputs and compares by the
flat orbit. Unconditional main theorem `wkDecide_iff : wkDecide B B' = true ↔ InWK B ∧ MutEquiv B B'`, where
`InWK B` = mutation equivalent to a weak source with one-dimensional kernel; Theorem 3 is
`weakSource_decide_iff`. Generalizes `KDesc.kdDecide_iff` (strict sources).
-/

namespace KDescWeak

open QuiverMutation Matrix Tang KDesc

variable {n : ℕ}

/-! ### Materialized matrices -/

/-- Matrices stored as data (see the performance note in `KDesc/Compute.lean`). -/
abbrev MV (n : ℕ) := Vector (Vector ℤ n) n

lemma ofVec_injective {a b : MV n} (h : ofVec a = ofVec b) : a = b := by
  apply Vector.ext; intro i hi; apply Vector.ext; intro j hj
  have := congrFun (congrFun h ⟨i, hi⟩) ⟨j, hj⟩
  simpa [ofVec, Vector.get] using this

@[simp] lemma matOf_ofVec (a : MV n) : matOf (ofVec a) = a := ofVec_injective (ofVec_matOf _)

/-! ### Flat orbits -/

/-- The flat neighbours of a materialized matrix. -/
def flatNbrs (v : Vec n) (a : MV n) : List (MV n) :=
  (List.finRange n).filterMap fun k =>
    if FlatAt v (ofVec a) k then some (matOf (mutate k (ofVec a))) else none

lemma mem_flatNbrs {v : Vec n} {a b : MV n} :
    b ∈ flatNbrs v a ↔ ∃ k, FlatAt v (ofVec a) k ∧ b = matOf (mutate k (ofVec a)) := by
  unfold flatNbrs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, -, hk⟩
    split_ifs at hk with hf
    · cases hk; exact ⟨k, hf, rfl⟩
  · rintro ⟨k, hf, rfl⟩
    exact ⟨k, List.mem_finRange k, by rw [if_pos hf]⟩

/-- The fuel: the number of matrices in the box of Theorem 2. -/
def flatFuel (A : Mat n) (v : Vec n) : ℕ := (2 * flatBound A v + 1) ^ (n * n)

/-- **The flat orbit** of `(A, v)`, as a list of materialized matrices. -/
def flatOrbit (A : Mat n) (v : Vec n) : List (MV n) := closure (flatNbrs v) (flatFuel A v) [matOf A]

/-- Flat reachability from `A`, for a materialized matrix. -/
def FlatReach (A : Mat n) (v : Vec n) (a : MV n) : Prop :=
  ∃ w : List (Fin n), FlatPath v w A ∧ ofVec a = mutateSeq w A

lemma flatReach_step {A : Mat n} {v : Vec n} (a b : MV n) (ha : FlatReach A v a) (hb : b ∈ flatNbrs v a) :
    FlatReach A v b := by
  obtain ⟨w, hw, he⟩ := ha
  obtain ⟨k, hk, rfl⟩ := mem_flatNbrs.1 hb
  refine ⟨w ++ [k], ?_, ?_⟩
  · rw [flatPath_append, flatPath_singleton, ← he]; exact ⟨hw, hk⟩
  · rw [ofVec_matOf, he, mutateSeq_append]; rfl

/-- Soundness of the flat orbit (no hypotheses). -/
theorem flatReach_of_mem_flatOrbit {A : Mat n} {v : Vec n} {a : MV n} (h : a ∈ flatOrbit A v) :
    FlatReach A v a :=
  closure_sound (flatNbrs v) (FlatReach A v) flatReach_step _ _
    (fun x hx => by simp at hx; subst hx; exact ⟨[], trivial, by simp⟩) a h

/-- **Correctness of the flat orbit** (Theorem 2 gives the fuel). -/
theorem mem_flatOrbit {A : Mat n} {v : Vec n} (h : Kst v A) (hv : ∀ i, 0 < v i) (a : MV n) :
    a ∈ flatOrbit A v ↔ FlatReach A v a := by
  refine ⟨flatReach_of_mem_flatOrbit, fun ha => ?_⟩
  -- the closure is closed under flat steps
  have hN : ∀ T : List (MV n), T.Nodup → (∀ x ∈ T, FlatReach A v x) → T.length ≤ flatFuel A v := by
    intro T hT hPT
    have hbox : ∀ x ∈ T, InBox (flatBound A v) (ofVec x) := by
      intro x hx
      obtain ⟨w, hw, he⟩ := hPT x hx
      rw [he]; exact flat_inBox h hv w hw
    have := length_le_of_injOn (fun x : MV n => boxCode (flatBound A v) (ofVec x)) hT
      (fun x hx y hy hxy => ofVec_injective (boxCode_inj (hbox x hx) (hbox y hy) hxy))
    rwa [card_boxCodes] at this
  have hcl := closure_closed (flatNbrs v) (FlatReach A v) flatReach_step (flatFuel A v) hN
    (flatFuel A v) [matOf A] (List.nodup_singleton _)
    (fun x hx => by simp at hx; subst hx; exact ⟨[], trivial, by simp⟩) (by simp)
  -- everything flat-reachable is in a closed set containing `A`
  have hreach : ∀ (w : List (Fin n)) (B : Mat n), matOf B ∈ flatOrbit A v → FlatPath v w B →
      matOf (mutateSeq w B) ∈ flatOrbit A v := by
    intro w
    induction w with
    | nil => intro B hB _; exact hB
    | cons k w ih =>
      intro B hB hw
      refine ih (mutate k B) ?_ hw.2
      have := hcl (matOf B) hB (matOf (mutate k B)) (mem_flatNbrs.2 ⟨k, by rw [ofVec_matOf]; exact hw.1,
        by rw [ofVec_matOf]⟩)
      exact this
  obtain ⟨w, hw, he⟩ := ha
  have := hreach w A (subset_closure _ _ _ _ (by simp)) hw
  rwa [← he, matOf_ofVec] at this

/-! ### Theorem 4: the procedure -/

/-- Is some relabelling of `T` in the list `O`? -/
def memRelabel (O : List (MV n)) (T : Mat n) : Bool :=
  decide (∃ π : Equiv.Perm (Fin n), matOf (relabel π T) ∈ O)

lemma memRelabel_eq_true {O : List (MV n)} {T : Mat n} :
    memRelabel O T = true ↔ ∃ π : Equiv.Perm (Fin n), matOf (relabel π T) ∈ O := by
  simp [memRelabel]

/-- **Decision procedure for Theorem 4**: is a relabelling of `T` flat-reachable from `(B, v)`? -/
def flatDecide (B : Mat n) (v : Vec n) (T : Mat n) : Bool := memRelabel (flatOrbit B v) T

/-- Soundness of `flatDecide`, with no hypotheses at all. -/
theorem flatDecide_sound {B T : Mat n} {v : Vec n} (h : flatDecide B v T = true) : MutEquiv B T := by
  obtain ⟨π, hπ⟩ := memRelabel_eq_true.1 h
  obtain ⟨w, -, he⟩ := flatReach_of_mem_flatOrbit hπ
  rw [ofVec_matOf] at he
  exact ⟨w, π, he.symm⟩

/-- **Theorem 4, decision form (positive-kernel version).** For a weak source `(B, v)` (any corank) and a target
`T` all of whose positive kernel vectors have weak budgets, `flatDecide` decides `B ∼ T`. -/
theorem flatDecide_iff_of_posNonDec {B T : Mat n} {v : Vec n} (hB : IsWeakSource B v) (hT : PosNonDec T) :
    flatDecide B v T = true ↔ MutEquiv B T := by
  refine ⟨flatDecide_sound, fun h => ?_⟩
  obtain ⟨w, π, hw, he⟩ := flat_of_mutEquiv hB hT h
  refine memRelabel_eq_true.2 ⟨π, (mem_flatOrbit hB.kst hB.pos _).2 ⟨w, hw, ?_⟩⟩
  rw [ofVec_matOf, he]

/-- **Theorem 4** (prover log `improved-gadget-3.txt`, §6): if the source `(B, v)` is a weak source (positive
kernel vector with weak budgets, any corank) and the target `T` is universally nondecreasing on its nonnegative
kernel, then `flatDecide B v T` decides mutation equivalence. -/
theorem flatDecide_iff {B T : Mat n} {v : Vec n} (hB : IsWeakSource B v) (hT : UnivNonDec T) :
    flatDecide B v T = true ↔ MutEquiv B T :=
  flatDecide_iff_of_posNonDec hB hT.posNonDec

/-! ### Theorem 3: descent to a weak source -/

/-- Descent to a weak source, on a materialized input. -/
def wkSourceV (a : MV n) : Option (Mat n × Vec n) :=
  let B := ofVec a
  if IsSkew B ∧ AllEven B then
    (posKer B).bind fun p =>
      let c := cdescend (∑ i, p i).toNat (CSt.ofSt ⟨B, p⟩)
      if IsWeakSource c.toSt.B c.toSt.v then some (c.toSt.B, c.toSt.v) else none
  else none

/-- **Greedy kernel descent to a weak source**: a weak source `(S, p)` of the class of `B`, or `none`. -/
def wkSource (B : Mat n) : Option (Mat n × Vec n) := wkSourceV (matOf B)

/-- Membership in the class `InWK` (correctness: `wkMem_iff`). -/
def wkMem (B : Mat n) : Bool := (wkSource B).isSome

/-- **Decision procedure for Theorem 3** (and its class version): descend both inputs to weak sources and
compare them by the flat orbit of the first (correctness: `wkDecide_iff`). -/
def wkDecide (B B' : Mat n) : Bool :=
  match wkSource B, wkSource B' with
  | some (S, p), some (S', _) => memRelabel (flatOrbit S p) S'
  | _, _ => false

/-- The class: mutation equivalent to a weak source with one-dimensional kernel. -/
def InWK (B : Mat n) : Prop := ∃ S v, IsWeakSource S v ∧ KerDimOne S ∧ MutEquiv S B

theorem wkSource_eq_some {B S : Mat n} {p : Vec n} :
    wkSource B = some (S, p) ↔ IsSkew B ∧ AllEven B ∧ ∃ q, posKer B = some q ∧
      IsWeakSource (descend (∑ i, q i).toNat ⟨B, q⟩).B (descend (∑ i, q i).toNat ⟨B, q⟩).v ∧
      (descend (∑ i, q i).toNat ⟨B, q⟩).B = S ∧ (descend (∑ i, q i).toNat ⟨B, q⟩).v = p := by
  simp only [wkSource, wkSourceV, ofVec_matOf, toSt_cdescend, CSt.toSt_ofSt]
  split_ifs with h
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨q, hq, hs⟩
      split_ifs at hs with hw
      cases hs
      exact ⟨h.1, h.2, q, hq, hw, rfl, rfl⟩
    · rintro ⟨-, -, q, hq, hw, rfl, rfl⟩
      exact ⟨q, hq, by rw [if_pos hw]⟩
  · simp only [false_iff]
    rintro ⟨h1, h2, -⟩
    exact h ⟨h1, h2⟩

lemma IsWeakSource.ne_zero {B : Mat n} {v : Vec n} (h : IsWeakSource B v) (hn : 0 < n) : v ≠ 0 := by
  intro h0
  have := h.pos ⟨0, hn⟩
  rw [h0] at this
  exact lt_irrefl _ this

lemma InWK.of_mutEquiv {B B' : Mat n} (h : InWK B) (h' : MutEquiv B B') : InWK B' := by
  obtain ⟨S, v, hS, hk, hSB⟩ := h
  exact ⟨S, v, hS, hk, hSB.trans h'⟩

/-- **Normal form of `InWK`**: no relabelling is needed. -/
theorem inWK_normal_form {B : Mat n} (h : InWK B) :
    ∃ S v ks, IsWeakSource S v ∧ KerDimOne S ∧ mutateSeq ks S = B := by
  obtain ⟨S, v, hS, hk, ks, π, hks⟩ := h
  have hn := kerDimOne_pos hk
  refine ⟨relabel π.symm S, v ∘ π.symm, ks.map π, hS.relabel π.symm, ?_, ?_⟩
  · exact (kerDimOne_relabel_iff hS.skew hS.ker (hS.ne_zero hn) π.symm).2 hk
  · have e := relabel_mutateSeq π.symm (ks.map π) S
    rw [List.map_map, Equiv.symm_comp_self, List.map_id, hks, relabel_symm] at e
    exact e.symm

/-- **Soundness of `wkSource`**: the output is a weak source with one-dimensional kernel, equivalent to `B`. -/
theorem wkSource_sound {B S : Mat n} {p : Vec n} (h : wkSource B = some (S, p)) :
    IsWeakSource S p ∧ KerDimOne S ∧ MutEquiv S B := by
  obtain ⟨hskew, heven, q, hq, hweak, hSB, hpv⟩ := wkSource_eq_some.1 h
  subst hSB hpv
  obtain ⟨hBq, -, hadj⟩ := posKer_sound hq
  obtain ⟨ds, -, hrun, -, -⟩ := descend_spec (∑ i, q i).toNat ⟨B, q⟩
  have hgood : Good allAct (⟨B, q⟩ : St (Fin n)) := (good_allAct_iff _).2 ⟨hskew, heven, hBq⟩
  have hback := St.run_reverse hgood (allAct_mem ds)
  rw [hrun] at hback
  have hB : mutateSeq ds.reverse (descend (∑ i, q i).toNat ⟨B, q⟩).B = B := by
    have := congrArg St.B hback; rwa [run_B_eq_mutateSeq] at this
  have hsfB : (descend (∑ i, q i).toNat ⟨B, q⟩).B = mutateSeq ds B := by
    rw [← hrun, run_B_eq_mutateSeq]
  obtain ⟨j, -, -⟩ := adjugate_ne_zero_iff_exists.1 hadj
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  refine ⟨hweak, ?_, ds.reverse, 1, ?_⟩
  · have hadj' : adjugate (descend (∑ i, q i).toNat ⟨B, q⟩).B ≠ 0 := by
      rw [hsfB]; exact (adjugate_mutateSeq_ne_zero_iff hskew ds).2 hadj
    exact (kerDimOne_iff hweak.skew hweak.ker (hweak.ne_zero hn)).2 hadj'
  · rw [hB]; rfl

/-- **Completeness of `wkSource`**: every member of `InWK` is accepted. -/
theorem wkSource_complete {B : Mat n} (h : InWK B) : ∃ S p, wkSource B = some (S, p) := by
  obtain ⟨S₁, v₁, ks, hS₁, hk₁, hB⟩ := inWK_normal_form h
  have hn := kerDimOne_pos hk₁
  have hsB : ((⟨S₁, v₁⟩ : St (Fin n)).run ks).B = B := by rw [run_B_eq_mutateSeq]; exact hB
  obtain ⟨hskew, heven, hw⟩ := (good_allAct_iff _).1 (hS₁.good.run (allAct_mem ks))
  rw [hsB] at hskew heven hw
  have hwpos : ∀ i, 0 < ((⟨S₁, v₁⟩ : St (Fin n)).run ks).v i := weakSource_run_pos hS₁ ks
  have hadj : adjugate B ≠ 0 := by
    rw [← hB]
    exact (adjugate_mutateSeq_ne_zero_iff hS₁.skew ks).2
      ((kerDimOne_iff hS₁.skew hS₁.ker (hS₁.ne_zero hn)).1 hk₁)
  obtain ⟨p, a, b, hp, ha, hb, hab⟩ := posKer_complete hadj hw hwpos
  -- the greedy run
  obtain ⟨ds, hds, hrun, -, hstop⟩ := descend_spec (∑ i, p i).toNat ⟨B, p⟩
  have hS₂ : IsWeakSource S₁ (b • v₁) := (isWeakSource_smul_iff hb).2 hS₁
  have heq : (⟨S₁, b • v₁⟩ : St (Fin n)).run ks = (⟨B, p⟩ : St (Fin n)).smul a := by
    have e : (⟨S₁, b • v₁⟩ : St (Fin n)) = (⟨S₁, v₁⟩ : St (Fin n)).smul b := rfl
    rw [e, St.run_smul]
    ext1
    · simp only [St.smul_B]; exact hsB
    · simp only [St.smul_v]; exact hab.symm
  have hend : ((⟨S₁, b • v₁⟩ : St (Fin n)).run ks).run ds =
      (descend (∑ i, p i).toNat ⟨B, p⟩).smul a := by
    rw [heq, St.run_smul, hrun]
  -- the final state is positive
  have hsfpos : ∀ i, 0 < (descend (∑ i, p i).toNat ⟨B, p⟩).v i := by
    intro i
    have h1 := weakSource_run_pos hS₂ (ks ++ ds) i
    rw [St.run_append, hend] at h1
    simp only [St.smul_v, Pi.smul_apply, smul_eq_mul] at h1
    exact pos_of_mul_pos_right h1 ha.le
  -- the fuel suffices
  have hlt : ds.length < (∑ i, p i).toNat := by
    have h1 := hds.length_add_sum_le
    rw [hrun] at h1
    have h2 : 0 < ∑ i, (descend (∑ i, p i).toNat ⟨B, p⟩).v i :=
      Finset.sum_pos (fun i _ => hsfpos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    exact Int.lt_toNat.2 (by linarith)
  have hno : NoDesc allAct (descend (∑ i, p i).toNat ⟨B, p⟩) := hstop hlt
  have hgood : Good allAct (descend (∑ i, p i).toNat ⟨B, p⟩) := by
    rw [← hrun]
    exact ((good_allAct_iff _).2 ⟨hskew, heven, (posKer_sound hp).1⟩).run (allAct_mem ds)
  have hweak : IsWeakSource (descend (∑ i, p i).toNat ⟨B, p⟩).B (descend (∑ i, p i).toNat ⟨B, p⟩).v := by
    refine (isWeakSource_iff _).2 ⟨hgood, hsfpos, fun k => ?_⟩
    have := hno k trivial
    unfold IsDesc at this; unfold Inc; omega
  exact ⟨_, _, wkSource_eq_some.2 ⟨hskew, heven, p, hp, hweak, rfl, rfl⟩⟩

theorem wkMem_iff (B : Mat n) : wkMem B = true ↔ InWK B := by
  unfold wkMem
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨S, p⟩, h⟩
    obtain ⟨hS, hk, hSB⟩ := wkSource_sound h
    exact ⟨S, p, hS, hk, hSB⟩
  · intro h
    obtain ⟨S, p, h'⟩ := wkSource_complete h
    exact ⟨(S, p), h'⟩

theorem wkDecide_eq_true_iff (B B' : Mat n) :
    wkDecide B B' = true ↔ ∃ S p S' p', wkSource B = some (S, p) ∧ wkSource B' = some (S', p') ∧
      memRelabel (flatOrbit S p) S' = true := by
  unfold wkDecide
  split
  · rename_i S p S' p' h1 h2
    constructor
    · intro h; exact ⟨S, p, S', p', h1, h2, h⟩
    · rintro ⟨T, q, T', q', e1, e2, h⟩
      rw [h1] at e1; rw [h2] at e2
      cases e1; cases e2; exact h
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨S, p, S', p', e1, e2, -⟩
    exact h S p S' p' e1 e2

/-- **Main theorem (class version of Theorem 3).** `wkDecide B B'` holds iff `B` is mutation equivalent to a
weak source with one-dimensional kernel and `B ∼ B'`. Unconditional. -/
theorem wkDecide_iff (B B' : Mat n) : wkDecide B B' = true ↔ InWK B ∧ MutEquiv B B' := by
  rw [wkDecide_eq_true_iff]
  constructor
  · rintro ⟨S, p, S', p', h1, h2, h3⟩
    obtain ⟨hS, hk, hSB⟩ := wkSource_sound h1
    obtain ⟨-, -, hS'B'⟩ := wkSource_sound h2
    obtain ⟨π, hπ⟩ := memRelabel_eq_true.1 h3
    obtain ⟨w, -, he⟩ := flatReach_of_mem_flatOrbit hπ
    rw [ofVec_matOf] at he
    have hSS' : MutEquiv S S' := ⟨w, π, he.symm⟩
    exact ⟨⟨S, p, hS, hk, hSB⟩, hSB.symm.trans (hSS'.trans hS'B')⟩
  · rintro ⟨hB, hBB'⟩
    obtain ⟨S, p, h1⟩ := wkSource_complete hB
    obtain ⟨S', p', h2⟩ := wkSource_complete (hB.of_mutEquiv hBB')
    obtain ⟨hS, -, hSB⟩ := wkSource_sound h1
    obtain ⟨hS', hk', hS'B'⟩ := wkSource_sound h2
    have hn := kerDimOne_pos hk'
    have hadj' : adjugate S' ≠ 0 := (kerDimOne_iff hS'.skew hS'.ker (hS'.ne_zero hn)).1 hk'
    obtain ⟨w, π, hw, he⟩ := flat_of_weakSources hS hS' hadj' (hSB.trans (hBB'.trans hS'B'.symm))
    refine ⟨S, p, S', p', h1, h2, memRelabel_eq_true.2 ⟨π, ?_⟩⟩
    exact (mem_flatOrbit hS.kst hS.pos _).2 ⟨w, hw, by rw [ofVec_matOf, he]⟩

/-- **Theorem 3** (prover log `improved-gadget-3.txt`, §5; `docs/kernel-descent/FLAT-DECIDABILITY.md`, claim 4):
let `B` be an all-even skew-symmetric matrix of corank one (`KerDimOne B`) with a positive kernel vector `v` with
weak budgets `S_k(B, v) ≥ 2 v_k` (equivalently, its primitive positive kernel generator has weak budgets). Then
mutation equivalence (up to relabelling) between `B` and an arbitrary `B'` is decided by `wkDecide B B'`. -/
theorem weakSource_decide_iff {B : Mat n} {v : Vec n} (hB : IsWeakSource B v) (hk : KerDimOne B) (B' : Mat n) :
    wkDecide B B' = true ↔ MutEquiv B B' := by
  rw [wkDecide_iff]
  exact ⟨fun h => h.2, fun h => ⟨⟨B, v, hB, hk, ⟨[], 1, rfl⟩⟩, h⟩⟩

/-- On the class `InWK`, `wkDecide` decides mutation equivalence. -/
theorem wkDecide_iff_of_mem {B B' : Mat n} (hB : InWK B) : wkDecide B B' = true ↔ MutEquiv B B' := by
  rw [wkDecide_iff]; exact ⟨fun h => h.2, fun h => ⟨hB, h⟩⟩

end KDescWeak
