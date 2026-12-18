import QuiverMutation.Seven.Pivot

/-! Local consequences of a symmetric admissible PSD companion with at most
one radical direction. In the proof of pivot persistence only the target
of the transition needs this hypothesis. -/
namespace QuiverMutation.Seven
variable {n d : ℕ} {B S : Mat n} {p k : Fin n} {f : ℕ → Fin n}

/-- `regular` is automatic in the positive definite case (for n > 0).
In the singular case it says the kernel is a line: choose a nonzero
coordinate on a generator. -/
structure Thin (B S : Mat n) : Prop where
  adm : Admissible S B
  sym : ∀ i j, S i j = S j i
  psd : IsPSD S
  regular : ∃ v, RadAt S v

/-- A mixed chordless cycle, with the traversal beginning at `p`. -/
def Mixed (B : Mat n) {m : ℕ} (w : Fin m → Fin n) : Prop :=
  ¬ (IsFwd B w ∨ IsBwd B w)

/-- Every vertex of a mixed cycle has a finite-type deletion. -/
lemma Thin.essential (s : Thin B S) (sk : IsSkew B) {l} {w : Fin l → Fin n}
    (h : IsChordlessCycle B w) (mix : Mixed B w) (a : Fin l) :
    FiniteType.TwoFinite (restrictM B (Finset.univ.erase (w a))) := by
  obtain ⟨v,hv⟩ := s.regular
  obtain ⟨x,-,hx,sx⟩ := blocking_radical s.adm s.sym sk s.psd h mix
  exact (radAt_iff sk s.adm s.sym s.psd _).mp
    (hv.transfer s.sym s.psd hx ((sx _).mpr ⟨a,rfl⟩))

lemma Thin.unit (s : Thin B S) (sk : IsSkew B) {l} {w : Fin l → Fin n}
    (h : IsChordlessCycle B w) (mix : Mixed B w) (i j : Fin n) : |B i j| ≤ 1 := by
  obtain ⟨a,ha,hb⟩ : ∃ a, w a ≠ i ∧ w a ≠ j := by
    by_contra! fail
    have sub : Finset.univ.image w ⊆ ({i,j} : Finset (Fin n)) := by
      intro v hv
      obtain ⟨a,-,rfl⟩ := Finset.mem_image.mp hv
      simp only [Finset.mem_insert,Finset.mem_singleton]
      exact or_iff_not_imp_left.mpr (fail a)
    have big := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ h.inj,Finset.card_univ,Fintype.card_fin] at big
    have small := Finset.card_insert_le i ({j} : Finset (Fin n))
    rw [Finset.card_singleton] at small
    have := h.three
    omega
  simpa [restrictM,ha.symm,hb.symm] using (s.essential sk h mix a).abs_le i j

/-- A vertex of one mixed chordless cycle belongs to any other one. -/
lemma Thin.same (s : Thin B S) (sk : IsSkew B) {l m} {w : Fin l → Fin n} {z : Fin m → Fin n}
    (h : IsChordlessCycle B w) (hw : Mixed B w) (g : IsChordlessCycle B z) (hz : Mixed B z)
    (i : Fin l) : ∃ j, z j = w i := by
  obtain ⟨v,hv⟩ := s.regular
  obtain ⟨x,-,hx,sx⟩ := blocking_radical s.adm s.sym sk s.psd h hw
  obtain ⟨y,ne,hy,sy⟩ := blocking_radical s.adm s.sym sk s.psd g hz
  exact (sy _).mp (hv.supp s.sym s.psd ne hy hx ((sx _).mpr ⟨i,rfl⟩))

def extend (f : ℕ → Fin n) (r : ℕ) (k : Fin n) (i : ℕ) := if i ≤ r then f i else k

/-- Close the first `r+1` vertices of an arc by adding a new vertex `k`.
The new vertex is joined to `f r` but to none of its predecessors. -/
lemma extend_arc {r : ℕ} (adj : ∀ i, i < r → B (f i) (f (i+1)) ≠ 0)
    (non : ∀ i j, i+2 ≤ j → j ≤ r → B (f i) (f j) = 0)
    (off : ∀ i, i ≤ r → f i ≠ p) (inj : ∀ i j, i < j → j ≤ r → f i ≠ f j)
    (l : B p (f 0) ≠ 0) (mid : ∀ i, 0 < i → i ≤ r → B p (f i) = 0)
    (kp : k ≠ p) (fresh : ∀ i, i ≤ r → f i ≠ k)
    (e : B (f r) k ≠ 0) (nc : ∀ i, i < r → B (f i) k = 0) (pk : B p k ≠ 0) :
    Arc B p (extend f r k) (r+1) := by
  unfold extend
  refine ⟨by omega,?_,?_,?_,?_,by simpa using l,by simpa using pk,?_⟩
  · intro i hi; split <;> first | exact off _ (by omega) | exact kp
  · intro i j a b; rw [if_pos (by omega)];split
    · exact inj _ _ a (by omega)
    · exact fresh _ (by omega)
  · intro i hi; rw [if_pos (by omega)];split
    · exact adj _ (by omega)
    · obtain rfl : i = r := by omega
      exact e
  · intro i j a b;rw [if_pos (by omega)];split
    · exact non _ _ a (by omega)
    · exact nc _ (by omega)
  · intro i hi li; rw [if_pos (by omega)]; exact mid i hi (by omega)

/-- A second incoming neighbor of the pivot cannot see a mixed arc before
its positive end. A first such contact would cut out a different mixed cycle. -/
theorem Thin.no_early (s : Thin B S) (sk : IsSkew B) (a : Arc B p f d)
    (mix : Mixed B (rim p f d)) (neg : B p (f 0) < 0) (kp : k ≠ p)
    (pk : B p k < 0) (fresh : ∀ i, i ≤ d → f i ≠ k) : ∀ r, r < d → B (f r) k = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rd
    by_contra e
    have b := extend_arc (r := r) (fun i hi => a.edge i (by omega))
      (fun i j h l => a.chord i j h (by omega)) (fun i l => a.off i (by omega))
      (fun i j h l => a.inj i j h (by omega)) a.left (fun i h l => a.mid i h (by omega))
      kp (fun i h => fresh i (by omega)) e (fun i hi => ih i hi (by omega)) pk.ne
    have hm : Mixed B (rim p (extend f r k) (r+1)) := by
      rintro (hf|hb)
      · have g := ((rim_edges (0 < ·)).mp hf).1
        exact (not_lt.mpr neg.le) (by simpa [extend] using g)
      · have g := ((rim_edges (· < 0)).mp hb).2.2
        simp [extend,sk p k] at g
        omega
    obtain ⟨i,eq⟩ := s.same sk (b.cycle sk) hm (a.cycle sk) mix ⟨(r+1)+1,by omega⟩
    rw [rim_succ, extend,if_neg (by omega)] at eq
    rcases rim_cases i with rfl|⟨i,hi,rfl⟩
    · exact kp eq.symm
    · rw [rim_succ] at eq; exact fresh i (by omega) eq
end QuiverMutation.Seven
