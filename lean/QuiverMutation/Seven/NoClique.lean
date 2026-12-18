import QuiverMutation.Seven.AtPivot

/-! # No new tetrahedron on straddling spokes

Two like spokes and the edge between them already form a transitive
triangle at the old point. Its support is the radical support. Each
opposite spoke adjacent to both in the target would have met just the
pivot of this triangle in the source. -/
namespace QuiverMutation.Seven
open FiniteType
open scoped Matrix
variable {n : ℕ} {B S : Mat n} {k i j z : Fin n}

theorem no_single_neighbor (a : Admissible S B) (sy : ∀ i j, S i j = S j i) (ps : IsPSD S)
    {x : Vec n} (q : bil S x x = 0) (i0 : x i ≠ 0) (z0 : x z = 0)
    (e : B z i ≠ 0) : ∃ j, j ≠ i ∧ x j ≠ 0 ∧ B z j ≠ 0 := by
  have h := congrFun (ker_of_isotropic sy ps q) z
  change ∑ j, S z j * x j = 0 at h
  have off : z ≠ i := by rintro rfl;exact i0 z0
  have nz := spoke_ne a off.symm e
  by_contra! bad
  rw [Finset.sum_eq_single i] at h
  · exact mul_ne_zero nz i0 h
  · intro j _ ne;by_cases b : x j = 0
    · rw [b,mul_zero]
    have d : z ≠ j := by rintro rfl;exact b z0
    have s : S z j = 0 := by rw [←abs_eq_zero,a.2.1 z j d,bad j ne b,abs_zero]
    rw [s,zero_mul]
  · simp

lemma linked_old (sk : IsSkew B) (ik : i ≠ k) (jk : j ≠ k) (non : mutate k B i j ≠ 0)
    (u : B k i < 0 ∧ B k j < 0 ∨ 0 < B k i ∧ 0 < B k j) :
    IsChordlessCycle B ![k,i,j] ∧ Mixed B ![k,i,j] := by
  have ij : i ≠ j := by rintro rfl;exact non (by have := mutate_isSkew (k := k) sk i i;omega)
  rw [mutate_apply_of_same sk ik jk (by omega)] at non
  refine ⟨tri_chordless ik.symm ij jk.symm (by omega) non (by rw [sk k j];omega),?_⟩
  intro h;have := sk k j;rcases tri_signs h with g|g <;> omega

namespace Thin
variable (t : Thin B S) (sk : IsSkew B)
include t sk

lemma missing_old (tri : IsChordlessCycle B ![k,i,j]) (mi : Mixed B ![k,i,j])
    (zk : z ≠ k) (zi : z ≠ i) (zj : z ≠ j)
    (op : B k i < 0 ∧ 0 < B k z ∨ 0 < B k i ∧ B k z < 0)
    (e : mutate k B i z ≠ 0) : B i z = 0 := by
  by_contra ne
  have a := tri_chordless (B := B) (x := k) (y := i) (z := z)
    (cyc_ne sk tri 0) zi.symm zk.symm (by omega) ne (by rw [sk k z];omega)
  have oriented : IsFwd B ![k,i,z] ∨ IsBwd B ![k,i,z] := by
    by_contra mix
    obtain ⟨r,eq⟩ := t.same sk a mix tri mi 2
    fin_cases r
    · exact zk eq.symm
    · exact zi eq.symm
    · exact zj eq.symm
  have u := t.unit sk tri mi k i
  have v := t.unit sk tri mi k z
  have w := t.unit sk tri mi i z
  rw [abs_le] at u v w
  have q := sk k z
  rw [mutate,if_neg (not_or_intro (show i ≠ k from (cyc_ne sk tri 0).symm) zk),sk k i] at e
  rcases tri_signs oriented with g|g
  · rw [show B k i = 1 by omega,show B k z = -1 by omega,show B i z = 1 by omega] at e
    exact e (by norm_num [pos])
  · rw [show B k i = -1 by omega,show B k z = 1 by omega,show B i z = -1 by omega] at e
    exact e (by norm_num [pos])

theorem no_triple (ik : i ≠ k) (jk : j ≠ k) (zk : z ≠ k)
    (ij : mutate k B i j ≠ 0) (iz : mutate k B i z ≠ 0) (jz : mutate k B j z ≠ 0)
    (u : B k i < 0 ∧ B k j < 0 ∨ 0 < B k i ∧ 0 < B k j)
    (op : B k i < 0 ∧ 0 < B k z ∨ 0 < B k i ∧ B k z < 0) : False := by
  have zi : z ≠ i := by intro h;subst z;have := mutate_isSkew (k := k) sk i i;omega
  have zj : z ≠ j := by intro h;subst z;have := mutate_isSkew (k := k) sk j j;omega
  obtain ⟨tri,mix⟩ := linked_old sk ik jk ij u
  have e := t.missing_old sk tri mix zk zi zj op iz
  have e' : mutate k B j i ≠ 0 := by rw [mutate_isSkew sk i j];exact neg_ne_zero.mpr ij
  obtain ⟨tri',mix'⟩ := linked_old sk jk ik e' (by omega)
  have f := t.missing_old sk tri' mix' zk zj zi (by omega) jz
  obtain ⟨x,_,q,p⟩ := blocking_radical t.adm t.sym sk t.psd tri mix
  have xz : x z = 0 := by
    by_contra h;obtain ⟨r,g⟩ := (p z).mp h
    fin_cases r
    · exact zk g.symm
    · exact zi g.symm
    · exact zj g.symm
  obtain ⟨y,ne,h,a⟩ := no_single_neighbor t.adm t.sym t.psd q
    ((p k).mpr ⟨0,rfl⟩) xz (by rw [sk k z];omega)
  obtain ⟨r,rfl⟩ := (p y).mp h
  fin_cases r
  · exact ne rfl
  · exact a (by change B z i = 0;rw [sk i z,e,neg_zero])
  · exact a (by change B z j = 0;rw [sk j z,f,neg_zero])
end Thin
end QuiverMutation.Seven
