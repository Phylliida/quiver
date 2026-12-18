import QuiverMutation.Seven.Transition

/-! Pivot persistence without any cluster-acyclicity hypothesis.
A bad path in the result of a source step can be pulled back to one in
the original quiver. The difficult case is a firing outside the path:
its only possible contact is the positive end, where a unit triangle
cancels on reversing the mutation. -/
namespace QuiverMutation.Seven
variable {n d : ℕ} {B M S T : Mat n} {p k : Fin n} {f : ℕ → Fin n}

namespace Step
variable (s : Step B M p k)
include s

lemma outside (t : Thin M T) (pk : M p k < 0) (h : Forced B p) (a : Arc M p f d)
    (neg : M p (f 0) < 0) (pos : 0 < M p (f d)) (nk : ∀ i, i ≤ d → f i ≠ k)
    (mix : Mixed M (rim p f d)) : ∀ i, i < d → M (f i) (f (i+1)) < 0 := by
  have avoid := t.no_early s.sm a mix neg s.ne pk nk
  have eq (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d) := s.same _ _ (a.off i hi) (a.off j hj) (nk i hi) (nk j hj)
  have prev (i) (hi : i < d) := s.stayed _ (a.off i hi.le) (nk i hi.le) (avoid i hi)
  have hn : B p (f 0) < 0 := by rw [prev 0 a.len];exact neg
  have mid (i) (hi : 0 < i) (l : i < d) : B p (f i) = 0 := by rw [prev i l]; exact a.mid i hi l
  have edge (i) (hi : i < d) : B (f i) (f (i+1)) ≠ 0 := by rw [eq i _ hi.le hi]; exact a.edge i hi
  have chord (i j) (hij : i+2 ≤ j) (l : j ≤ d) : B (f i) (f j) = 0 := by
    rw [eq i _ (by omega) l]; exact a.chord i j hij l
  intro i hi
  rw [← eq i _ hi.le hi]
  by_cases endzero : M (f d) k = 0
  · have hp : 0 < B p (f d) := by rw [s.stayed _ (a.off _ le_rfl) (nk _ le_rfl) endzero];exact pos
    exact h (f := f) (d := d) ⟨a.len,a.off,a.inj,edge,chord,hn.ne,hp.ne',mid⟩ hn hp i hi
  have unit := t.unit s.sm (a.cycle s.sm) mix
  have pq : M p k = -1 := by have := abs_le.mp (unit p k);omega
  have pe : M p (f d) = 1 := by have := abs_le.mp (unit p (f d));omega
  have ke : M k (f d) = -1 := by
    have := abs_le.mp (unit k (f d));have := s.sink _ (a.off d le_rfl)
    rw [s.sm k (f d)] at endzero
    omega
  have bz : B p (f d) = 0 := by rw [s.row _ (a.off d le_rfl) (nk _ le_rfl),pq,pe,ke];norm_num
  have bp : 0 < B p k := by rw [s.flipR];omega
  have be : B (f d) k ≠ 0 := by rw [s.flipR];exact neg_ne_zero.mpr endzero
  have e := extend_arc (f := f) (r := d) edge chord a.off a.inj hn.ne
    (fun j hj l => by rcases l.lt_or_eq with h'|rfl;exact mid _ hj h';exact bz)
    s.ne nk be (fun j hj => by rw [s.flipR,avoid j hj,neg_zero]) bp.ne'
  have h1 := h e (by simpa [extend] using hn) (by simpa [extend] using bp) i (by omega)
  simpa only [extend,if_pos hi.le,if_pos (show i+1 ≤ d from hi)] using h1

lemma forced (t : Thin M T) (h : Forced B p) : Forced M p := by
  intro f d a neg pos
  by_cases z : M p k = 0
  · exact s.no_link z h a neg pos
  by_cases start : f 0 = k
  · exact s.at_start start h a neg pos
  by_cases mix : Mixed M (rim p f d)
  · have nk : ∀ i, i ≤ d → f i ≠ k := by
      intro i hi eq
      by_cases first : i = 0
      · subst i; exact start eq
      rcases hi.lt_or_eq with l|l
      · exact z (eq ▸ (a.mid i (by omega) l))
      · subst i; rw [eq] at pos; exact s.neg.not_gt pos
    exact s.outside t (lt_of_le_of_ne s.neg z) h a neg pos nk mix
  · unfold Mixed at mix
    rcases not_not.mp mix with fw|bw
    · have := ((rim_edges (0 < ·)).mp fw).1;omega
    · exact ((rim_edges (· < 0)).mp bw).2.1
end Step

/-- Admissibility of the distinguished signing survives a source firing if
the destination admits *some* symmetric PSD companion of corank at most one. -/
theorem pivot_mutate (sk : IsSkew B) (kp : k ≠ p) (src : ∀ j, j ≠ p → B j k ≤ 0)
    (pos : 0 ≤ B p k) (h : Admissible (Dmat B p) B) (t : Thin (mutate k B) T) :
    Admissible (Dmat (mutate k B) p) (mutate k B) := by
  have s := step_mutate sk kp src pos
  obtain ⟨ho,hf⟩ := (pivot_iff sk).mp h
  exact (pivot_iff s.sm).mpr ⟨s.off ho,s.forced t hf⟩

theorem dform_step (sk : IsSkew B) (kp : k ≠ p) (src : ∀ j, j ≠ p → B j k ≤ 0)
    (pos : 0 ≤ B p k) (adm : Admissible S B) (h : DForm S B p)
    (t : Thin (mutate k B) T) : DForm T (mutate k B) p := by
  obtain ⟨e,he,eq⟩ := h
  have hD := pivot_mutate sk kp src pos (admissible_conj he eq sk adm) t
  exact admissible_unique (mutate_isSkew sk) hD t.adm (Dmat_symm (mutate_isSkew sk) p) t.sym
end QuiverMutation.Seven
