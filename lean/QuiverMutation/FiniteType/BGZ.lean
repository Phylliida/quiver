import QuiverMutation.FiniteType.BGZExc

/-!
# The Barot–Geiss–Zelevinsky criterion (FZFT, Theorem 3)

[BGZ] M. Barot, C. Geiss, A. Zelevinsky, *Cluster algebras of finite type and positive symmetrizable matrices*,
J. London Math. Soc. 73 (2006), arXiv:math/0411341, Theorem 1.2, skew-symmetric case:
a quiver `B` is 2-finite iff every chordless cycle is cyclically oriented and `B` has a positive quasi-Cartan
companion. (With FZ II, Thm 1.8, 2-finite = finite type; see `FiniteType/Classification.lean`.)

Proof of (⇐) ([BGZ, Prop. 3.2, Lemma 4.4]): the property "chordless cycles oriented ∧ positive companion" is
preserved by every mutation (`bgz_step`), and positive companions force `|b_ij| ≤ 1`.
-/

namespace QuiverMutation

namespace FiniteType

open Matrix

variable {n : ℕ}

/-- If chordless cycles are oriented, `i → k → j` forbids `i → j`. -/
lemma tri_cond {B : Mat n} (hB : IsSkew B) (hco : CyclesOriented B) {i j k : Fin n}
    (h1 : 0 < B i k) (h2 : 0 < B k j) : B i j ≤ 0 := by
  by_contra h
  push_neg at h
  have hik : i ≠ k := fun e => by subst e; have := hB i i; omega
  have hkj : k ≠ j := fun e => by subst e; have := hB k k; omega
  have hij : i ≠ j := fun e => by subst e; have := hB i i; omega
  have hc := tri_chordless (B := B) hik hkj hij h1.ne' h2.ne' (by rw [hB i j]; omega)
  rcases tri_signs (hco _ _ hc) with ⟨_, _, c⟩ | ⟨a, _, _⟩
  · rw [hB i j] at c; omega
  · omega

/-- **One mutation step** ([BGZ, Prop. 3.2 and Lemma 4.4], skew-symmetric case): oriented chordless cycles
and a positive quasi-Cartan companion survive mutation. -/
theorem bgz_step {B : Mat n} (hB : IsSkew B) (hco : CyclesOriented B) {A : Mat n} (hA : PosComp A B)
    (k : Fin n) : CyclesOriented (mutate k B) ∧ PosComp (compMut A B k) (mutate k B) := by
  have hA' := PosComp.mutate hB hA (k := k) (fun i j h1 h2 => tri_cond hB hco h1 h2)
    (fun i j h1 h2 => by
      have := tri_cond hB hco (i := j) (j := i) (k := k) (by rw [hB k j]; omega) (by rw [hB i k]; omega)
      rw [hB i j] at this; omega)
  refine ⟨fun ℓ w hw => ?_, hA'⟩
  by_contra hno
  have hB' : IsSkew (mutate k B) := mutate_isSkew hB
  have hco' : CyclesOriented (mutate k (mutate k B)) := by rwa [mutate_mutate]
  have hle : ∀ i j, |mutate k (mutate k B) i j| ≤ 1 := by rw [mutate_mutate]; exact hA.abs_le hB
  have hok : OrientedAt (mutate k B) k := fun m v hv hk => by
    by_contra hno'
    exact case_on hB' hco' hle hv hno' hk
  by_cases hk : ∃ i, w i = k
  · exact case_on hB' hco' hle hw hno hk
  · push_neg at hk
    exact case_off hB' hA' hco' hok hw hno hk

/-- Oriented chordless cycles and a positive quasi-Cartan companion imply 2-finiteness. -/
theorem twoFinite_of_bgz {B : Mat n} (hB : IsSkew B) (hco : CyclesOriented B) {A : Mat n}
    (hA : PosComp A B) : TwoFinite B := by
  intro ks
  induction ks generalizing B A with
  | nil => intro i j; exact hA.abs_le hB i j
  | cons k ks ih =>
    obtain ⟨hco', hA'⟩ := bgz_step hB hco hA k
    rw [mutateSeq_cons]; exact ih (mutate_isSkew hB) hco' hA'

/-- **Barot–Geiss–Zelevinsky criterion** ([BGZ, Thm 1.2], skew-symmetric case, with "finite type" in the
form "2-finite" of [FZII, Thm 1.8 (iii)]): a quiver is 2-finite iff every chordless cycle is cyclically
oriented and it has a positive (definite) quasi-Cartan companion. -/
theorem bgz_criterion_twoFinite {B : Mat n} (hB : IsSkew B) :
    TwoFinite B ↔ CyclesOriented B ∧ ∃ A : Mat n, IsQuasiCartanCompanion A B ∧ PosDef A := by
  constructor
  · intro h2
    exact ⟨fun ℓ w hw => TwoFinite.chordless_oriented hB h2 hw, posCompanion_of_twoFinite hB h2⟩
  · rintro ⟨hco, A, hA, hpd⟩
    exact twoFinite_of_bgz hB hco ⟨hA, hpd⟩

/-- The same with Fomin–Zelevinsky's definition of 2-finiteness (`|b'_ij b'_ji| ≤ 3` for all mutation
equivalent `B'`). -/
theorem bgz_criterion_twoFiniteFZ {B : Mat n} (hB : IsSkew B) :
    TwoFiniteFZ B ↔ CyclesOriented B ∧ ∃ A : Mat n, IsQuasiCartanCompanion A B ∧ PosDef A := by
  rw [twoFiniteFZ_iff hB]; exact bgz_criterion_twoFinite hB

end FiniteType

end QuiverMutation
