import QuiverMutation.Seven.Support

/-! One allowed source firing in the pivot game. `B` is the before matrix and
`M` the after matrix. Work backwards from an arbitrary induced path in `M`. -/
namespace QuiverMutation.Seven
variable {n d : ℕ} {B M S : Mat n} {p k : Fin n} {f : ℕ → Fin n}

structure Step (B M : Mat n) (p k : Fin n) : Prop where
  sk : IsSkew B
  sm : IsSkew M
  ne : k ≠ p
  sink : ∀ j, j ≠ p → M k j ≤ 0
  neg : M p k ≤ 0
  flip : ∀ j, B k j = -M k j
  same : ∀ i j, i ≠ p → j ≠ p → i ≠ k → j ≠ k → B i j = M i j
  row : ∀ j, j ≠ p → j ≠ k → B p j = M p j - M p k * M k j

lemma step_mutate (sk : IsSkew B) (kp : k ≠ p) (src : ∀ i, i ≠ p → B i k ≤ 0)
    (pos : 0 ≤ B p k) : Step B (mutate k B) p k := by
  have out (j) (hj : j ≠ p) : 0 ≤ B k j := by rw [sk]; linarith [src j hj]
  refine ⟨sk,mutate_isSkew sk,kp,fun i hi => by rw [mutate_apply_k_left];linarith [out i hi],
    by rw [mutate_apply_k_right];omega,by simp [mutate],?_,?_⟩
  · intro i j ip jp ik jk
    have a := src i ip;have b := out j jp
    simp [mutate,QuiverMutation.pos,ik,jk,max_eq_right a,max_eq_right (neg_nonpos.mpr b)]
  · intro j jp jk
    have b := out j jp
    simp [mutate,QuiverMutation.pos,kp.symm,jk,max_eq_left pos,max_eq_left b,
      max_eq_right (neg_nonpos.mpr b)]

namespace Step
variable (s : Step B M p k)
include s

lemma flipR (i) : B i k = -M i k := by rw [s.sk k i,s.flip,s.sm k i]

lemma stayed (i) (ip : i ≠ p) (ik : i ≠ k) (zero : M i k = 0) : B p i = M p i := by
  rw [s.row i ip ik,s.sm i k,zero]; ring

lemma same_nz (i j) (ip : i ≠ p) (jp : j ≠ p) : B i j ≠ 0 ↔ M i j ≠ 0 := by
  by_cases h : i = k
  · subst i;rw [s.flip,neg_ne_zero]
  by_cases e : j = k
  · subst j;rw [s.flipR,neg_ne_zero]
  rw [s.same i j ip jp h e]

lemma off (h : Off B p) : Off M p := by
  intro l w hw away ori
  have nk : ∀ i, w i ≠ k := by
    intro i eq
    rcases ori with hf|hb
    · have := hf i; rw [eq] at this;exact (s.sink _ (away _)).not_gt this
    · let j := (finRotate l).symm i
      have t := hb j
      rw [show finRotate l j = i from Equiv.apply_symm_apply _ _,eq,s.sm k] at t
      linarith [s.sink _ (away j)]
  have same (i j) := s.same _ _ (away i) (away j) (nk i) (nk j)
  have c : IsChordlessCycle B w := ⟨hw.three,hw.inj,
    fun i => by rw [same];exact hw.adj i,fun i j a b c => by rw [same];exact hw.chordless i j a b c⟩
  apply h c away
  exact ori.imp (fun hf i => by rw [same];exact hf i) (fun hb i => by rw [same];exact hb i)

lemma no_link (z : M p k = 0) (h : Forced B p) (a : Arc M p f d)
    (neg : M p (f 0) < 0) (pos : 0 < M p (f d)) :
    ∀ i, i < d → M (f i) (f (i+1)) < 0 := by
  have row (i) (ip : i ≠ p) : B p i = M p i := by
    by_cases e : i = k
    · rw [e,s.flipR,z,neg_zero]
    · rw [s.row i ip e,z,zero_mul,sub_zero]
  have e0 := row _ (a.off 0 (by omega)); have ed := row _ (a.off d le_rfl)
  have b : Arc B p f d := by
    refine ⟨a.len,a.off,a.inj,fun i hi => (s.same_nz _ _ (a.off _ hi.le) (a.off _ hi)).mpr
      (a.edge i hi),?_,by rw [e0]; exact a.left,by rw [ed]; exact a.right,?_⟩
    · intro i j e l
      by_contra nz
      exact (s.same_nz _ _ (a.off i (by omega)) (a.off j l)).mp nz (a.chord i j e l)
    · intro i e l;rw [row _ (a.off i l.le),a.mid i e l]
  have g := h b (e0.symm ▸ neg) (ed.symm ▸ pos)
  have nk (i) (hi : i ≤ d) : f i ≠ k := by
    intro e
    rcases hi.lt_or_eq with l|l
    · have t := g i l;rw [e,s.flip] at t; linarith [s.sink _ (a.off (i+1) l)]
    · subst i;rw [e,z] at pos;omega
  intro i hi
  rw [←s.same _ _ (a.off i hi.le) (a.off _ hi) (nk _ hi.le) (nk _ hi)]
  exact g i hi

/-- If the mutated vertex starts the path, remove it before the mutation. -/
lemma at_start (zero : f 0 = k) (h : Forced B p) (a : Arc M p f d)
    (neg : M p (f 0) < 0) (pos : 0 < M p (f d)) :
    ∀ i, i < d → M (f i) (f (i+1)) < 0 := by
  have dl := a.len
  have first : M (f 0) (f 1) < 0 := lt_of_le_of_ne
    (by rw [zero];exact s.sink _ (a.off _ dl)) (a.edge 0 dl)
  by_cases e : d = 1
  · intro i hi;obtain rfl : i = 0 := by omega
    exact first
  have nk (i : ℕ) (hi : 0 < i) (le : i ≤ d) : f i ≠ k := by rw [←zero]; exact (a.inj 0 i hi le).symm
  have before (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (li : i ≤ d) (lj : j ≤ d) :=
    s.same _ _ (a.off i li) (a.off j lj) (nk _ ip li) (nk _ jp lj)
  have tailrow (i) (ge : 2 ≤ i) (le : i ≤ d) : B p (f i) = M p (f i) := by
    apply s.stayed _ (a.off i le) (nk i (by omega) le)
    rw [←zero,s.sm (f 0),a.chord 0 i ge le,neg_zero]
  have hn : B p (f 1) < 0 := by
    rw [s.row _ (a.off _ dl) (nk 1 (by omega) dl),←zero,a.mid 1 (by omega) (by omega)]
    exact sub_neg.mpr (mul_pos_of_neg_of_neg neg first)
  have hp : 0 < B p (f ((d-1)+1)) := by rw [Nat.sub_add_cancel dl,tailrow d (by omega) le_rfl];exact pos
  have b : Arc B p (fun i => f (i+1)) (d-1) := by
    refine ⟨by omega,fun i l => a.off (i+1) (by omega),fun i j u l => a.inj _ _ (by omega) (by omega),
      ?_,?_,hn.ne,hp.ne',?_⟩
    · intro i l; rw [before _ _ (by omega) (by omega) (by omega) (by omega)]; exact a.edge _ (by omega)
    · intro i j u l; rw [before _ _ (by omega) (by omega) (by omega) (by omega)];exact a.chord _ _ (by omega) (by omega)
    · intro i u l;rw [tailrow (i+1) (by omega) (by omega)];exact a.mid _ (by omega) (by omega)
  rintro (_|i) hi
  · exact first
  · rw [← before (i+1) (i+2) (by omega) (by omega) (by omega) (by omega)]
    exact h b hn hp i (by omega)
end Step
end QuiverMutation.Seven
