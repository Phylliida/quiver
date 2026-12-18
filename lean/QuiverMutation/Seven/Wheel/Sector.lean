import QuiverMutation.Seven.Wheel.Adjacent

/-! # Consequences of a single mixed sector

The rim is not assumed to have good parity! Use the through-hub test only.
The sector gives an integral null vector, so an exterior vertex cannot touch
it at just one vertex. -/
namespace QuiverMutation.Seven.Wheel
open FiniteType
open scoped Matrix
variable {n d r : ℕ} {M T : Mat n} {k : Fin n} {f : ℕ → Fin n}

structure Sector (M T : Mat n) (k : Fin n) (f : ℕ → Fin n) (d r : ℕ) : Prop extends Cut M T k f d r where
  hub : Hub M T k
  short : r+2 ≤ d

lemma Hub.no_single (h : Hub M T k) {y : Vec n} (q : bil T y y = 0)
    {x z} (a : y x ≠ 0) (b : y z = 0) (c : M z x ≠ 0)
    (iso : ∀ i, y i ≠ 0 → i ≠ x → M z i = 0) : False := by
  have e := congrFun (ker_of_isotropic h.cp.1 h.ps q) z
  change ∑ i, T z i * y i = 0 at e
  rw [Finset.sum_eq_single x] at e
  · have neq : z ≠ x := by rintro rfl; exact a b
    have ne : T z x ≠ 0 := by rw [←abs_ne_zero,h.cp.2.2 z x neq];exact abs_ne_zero.mpr c
    exact mul_ne_zero ne a e
  · intro i _ ne;by_cases u : y i = 0
    · rw [u,mul_zero]
    have zi : z ≠ i := by rintro rfl;exact u b
    have j : T z i = 0 := by rw [←abs_eq_zero,h.cp.2.2 z i zi,iso i u ne,abs_zero]
    rw [j,zero_mul]
  · simp

lemma Hub.null (h : Hub M T k) {g l} (a : Arc M k g l) (bad : Mixed M (rim k g l)) :
    ∃ y : Vec n, y ≠ 0 ∧ bil T y y = 0 ∧ ∀ x, y x ≠ 0 ↔ x = k ∨ ∃ i ≤ l, g i = x := by
  have ev := Nat.not_odd_iff_even.mp (mt (h.rule _ a).mp bad)
  obtain ⟨y,ny,v,p⟩ := blocking_vector' h.cp.2.1 h.cp.2.2 h.cp.1 h.sk (a.cycle h.sk) ev
  refine ⟨y,ny,le_antisymm v (h.ps _),fun x => (p x).trans ?_⟩
  constructor
  · rintro ⟨i,rfl⟩
    rcases rim_cases i with rfl|⟨j,t,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j,by omega,(rim_succ t).symm⟩
  rintro (rfl|⟨i,hi,rfl⟩)
  · exact ⟨0,rfl⟩
  exact ⟨⟨i+1,by omega⟩,rim_succ _⟩

namespace Sector
variable (s : Sector M T k f d r)
include s
lemma arc : Arc M k f r := by
  have l := s.short
  exact ⟨s.pos,fun i h => s.away i (by omega),fun i j h u => s.inj i j h (by omega) (by omega),
    fun i h => s.edge _ (by omega),fun i j l' u => s.gap _ _ l' (by omega) (by omega),s.out.ne',s.into.ne,s.mid⟩

lemma mixed : Mixed M (rim k f r) := by
  obtain ⟨i,l,z⟩ := s.wrong s.short
  rintro (a|a)
  · exact z.not_ge (((rim_edges (0 < ·)).mp a).2.1 _ l).le
  exact s.out.not_ge (((rim_edges (· < 0)).mp a).1.le)

lemma null : ∃ y : Vec n, y ≠ 0 ∧ bil T y y = 0 ∧ ∀ x, y x ≠ 0 ↔ x = k ∨ ∃ i ≤ r, f i = x :=
  s.hub.null s.arc s.mixed

lemma essential (x) (h : x = k ∨ ∃ i ≤ r, f i = x) : RadAt T x := by
  obtain ⟨y,_,q,b⟩ := s.null
  obtain ⟨⟨_,reg⟩,_⟩ := (corank_one_iff s.hub.cp.1 s.hub.ps).mp s.hub.one
  exact reg.transfer s.hub.cp.1 s.hub.ps q ((b x).mpr h)

lemma simple (a b : Fin n) : |M a b| ≤ 1 := by
  let w := rim k f r
  have cyc := s.arc.cycle s.hub.sk
  obtain ⟨i,u,v⟩ : ∃ i, w i ≠ a ∧ w i ≠ b := by
    by_contra! fail
    have sub : Finset.univ.image w ⊆ ({a,b} : Finset (Fin n)) := by
      intro v hv;obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      simpa using or_iff_not_imp_left.mpr (fail j)
    have big := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ cyc.inj,Finset.card_univ,Fintype.card_fin] at big
    have small := Finset.card_insert_le a ({b} : Finset (Fin n))
    rw [Finset.card_singleton] at small;have := s.pos;omega
  have rr : RadAt T (w i) := by
    apply s.essential
    rcases rim_cases i with rfl|⟨j,h,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨j,by omega,(rim_succ h).symm⟩
  let I := Finset.univ.erase (w i)
  have pd : PosDef (restrictC T I) := (restrict_pos T I).mpr fun y ny h =>
    rr.pos s.hub.ps ny (h _ (Finset.notMem_erase _ _))
  by_cases ab : a = b
  · subst b;have := s.hub.sk a a;rw [abs_le];omega
  have diag (i) : restrictC T I i i = 2 := by simp [restrictC,s.hub.cp.2.1]
  have le := abs_le_one_of_posDef (restrictC_symm s.hub.cp.1 I) diag pd a b ab
  rw [←s.hub.cp.2.2 a b ab];simpa [restrictC,I,Ne.symm u,Ne.symm v] using le

lemma outside {y : Vec n} (p : ∀ x, y x ≠ 0 ↔ x = k ∨ ∃ i ≤ r, f i = x)
    (j) (l : r < j) (h : j < d) : y (f j) = 0 := by
  by_contra ne;rcases (p _).mp ne with u|⟨i,t,u⟩
  · exact s.away j h.le u
  exact s.inj i j (by omega) h.le (by omega) u

/-- Interior of the complementary path, excluding its first and last
vertices, has no spoke. -/
lemma no_inner (j) (lo : r+2 ≤ j) (hi : j+2 ≤ d) : M k (f j) = 0 := by
  by_contra ne
  obtain ⟨y,_,q,p⟩ := s.null
  have nz := (p k).mpr (.inl rfl)
  apply s.hub.no_single q nz (s.outside p j (by omega) (by omega)) (by rw [s.hub.sk];exact neg_ne_zero.mpr ne)
  intro i t a;obtain ⟨i,l,rfl⟩ := ((p _).mp t).resolve_left a
  rw [s.hub.sk,s.gap _ _ (by omega) (by omega) (by omega),neg_zero]
end Sector
end QuiverMutation.Seven.Wheel
