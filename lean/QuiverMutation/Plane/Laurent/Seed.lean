import QuiverMutation.Plane.Laurent.Indefinite
import QuiverMutation.Plane.Laurent.Inertia
import QuiverMutation.UnitUnique

/-! Signature and the reserved vertex. The computed companion is in vertex
labels; the seed form and the Euler form may use different permutations. -/
namespace QuiverMutation.Plane.Laurent
open Matrix
variable {m n : ℕ}

structure Signed (A S : Mat n) where
  ε : Fin n → ℤ
  sq : ∀ i, ε i * ε i = 1
  eq : ∀ i j, S i j = ε i * ε j * A i j

namespace Signed
variable {A S : Mat n} (s : Signed A S)

def rev (s : Signed A S) : Signed S A where
  ε := s.ε
  sq := s.sq
  eq i j := by
    rw [s.eq]
    calc _ = s.ε i*s.ε i*(s.ε j*s.ε j)*A i j := by rw [s.sq,s.sq,one_mul,one_mul]
         _ = _ := by ring

def changeV (x : Vec n) := fun i => s.ε i*x i
lemma invol (x : Vec n) : s.changeV (s.changeV x) = x := by
  funext i;rw [changeV,changeV,←mul_assoc,s.sq,one_mul]
lemma eval (x : Vec n) : bil S x x = bil A (s.changeV x) (s.changeV x) := by
  rw [bil_eq_sum,bil_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [s.eq];unfold changeV;ring
include s in
lemma psd (h : IsPSD A) : IsPSD S := by intro x;rw [s.eval];exact h _
include s in
lemma rad {v} (h : RadAt A v) : RadAt S v := by
  intro x nz hx z
  rw [s.eval] at hx
  apply h _ _ hx
  · rw [changeV,z,mul_zero]
  · intro e;apply nz;rw [←s.invol x,e];funext j;simp [changeV]
end Signed

variable {B Q L : Mat (m+1)} {o : Equiv.Perm (Fin (m+1))}

def byLabel (B : Mat n) (o : Equiv.Perm (Fin n)) : Mat n := fun i j => compV B o i j + compV B o j i

def signed_label (hb : IsSkew B) (conn : IsConnected B) (ho : InLambda B o) : Signed (byLabel B o) (sym B) where
  ε := phase B o
  sq := phase_sq B o
  eq i j := by rw [sym_gauge hb conn ho];unfold byLabel;ring

lemma label_sym (hb : IsSkew B) (conn : IsConnected B) (ho : InLambda B o) :
    ∀ i j, sym B i j = sym B j i := by
  intro i j;rw [sym_gauge hb conn ho,sym_gauge hb conn ho j i];ring

lemma label_eq (B : Mat n) (o : Equiv.Perm (Fin n)) :
    relabel o (byLabel B o) = companionAt B o + (companionAt B o)ᵀ := by
  ext i j;simp [byLabel,compV_eq_companionAt,relabel_apply]

lemma not_psd (hb : IsSkew B) (conn : IsConnected B) (ho : InLambda B o)
    (sk : IsSkew Q) (up : UpperLabelled Q) (tr : IsTransport Q (companionAt B o) L)
    (neg : ¬ IsPSD (cartan Q)) : ¬ IsPSD (sym B) := by
  intro h
  have ps := (signed_label hb conn ho).rev.psd h
  have hd := det_isUnit_of_gram (companion_isUnitri Q) (companion_isUnitri _) tr.1
  apply neg; intro v
  let x := L⁻¹ *ᵥ v
  have hq : 0 ≤ bil (relabel o (byLabel B o)) x x := by rw [bil_relabel];exact ps _
  have hg : companionAt B o + (companionAt B o)ᵀ = Lᵀ * cartan Q * L := by
    rw [←tr.1,cartan_eq_companion_add sk up,mul_add,add_mul,transpose_mul,transpose_mul,transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [label_eq,hg,←bil_mulVec_mulVec,show L *ᵥ x = v by rw [show x = _ from rfl,mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]] at hq
  exact hq

lemma seed_label (sk : IsSkew Q) (up : UpperLabelled Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (he : mutateSeq ks Q = relabel π B) :
    ∃ o, InLambda B o ∧ byLabel B o = relabel π.symm (cGram Q ks) := by
  obtain ⟨σ,gram,_⟩ := seedOrder sk up ks
  have ht : (seedOf Q ks).B = relabel π B := by rw [seedOf_B,he]
  have hc := thmP sk up ks gram
  rw [ht] at hc
  refine ⟨σ.trans π,hc.of_relabel,?_⟩
  have u : companionAt (seedOf Q ks).B σ = companionAt B (σ.trans π) := by
    rw [ht];simp only [companionAt,relabel_relabel]
  have key (i j) : compV B (σ.trans π) i j =
      bil (companion Q) ((seedOf Q ks).cvec (π.symm i)) ((seedOf Q ks).cvec (π.symm j)) := by
    rw [compV_eq_companionAt,←u,←gram];simp
  ext i j
  rw [byLabel,key,key,relabel_apply,cGram,cartan_eq_companion_add sk up,bil_add_transpose]

lemma comp_label (hb : IsSkew B) (sk : IsSkew Q) (up : UpperLabelled Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (he : mutateSeq ks Q = relabel π B)
    (C : CompSys B) : ∃ o, InLambda B o ∧ Nonempty (Signed (C.S []) (byLabel B o)) := by
  obtain ⟨o,ho,eq⟩ := seed_label sk up he
  have h : Admissible (byLabel B o) B := by
    have e := admissible_relabel (cGram_admissible sk up ks) π.symm
    rw [seedOf_B,he,relabel_symm] at e;rw [eq];exact e
  obtain ⟨ε,pm,sg⟩ := admissible_unique hb (C.adm []) h (C.sym [])
    (by intro i j;unfold byLabel;ring)
  exact ⟨o,ho,⟨⟨ε,fun i => by rcases pm i with u|u <;> rw [u] <;> norm_num,sg⟩⟩⟩

lemma reserved (hb : IsSkew B) (conn : IsConnected B) (sk : IsSkew Q) (up : UpperLabelled Q)
    {ks : List (Fin (m+1))} {π : Equiv.Perm (Fin (m+1))} (he : mutateSeq ks Q = relabel π B)
    (C : CompSys B) : ∃ v, branch (sym B) = .regular v ∧ RadAt (C.S []) (v.getD 0) := by
  obtain ⟨o,ho,⟨s⟩⟩ := comp_label hb sk up he C
  let t := signed_label hb conn ho
  obtain ⟨i,hi⟩ := C.base
  obtain ⟨v,e,r⟩ := branch_regular (label_sym hb conn ho) (t.psd (s.psd (C.psd []))) (t.rad (s.rad hi)) 0
  exact ⟨v,e,s.rev.rad (t.rev.rad r)⟩
end QuiverMutation.Plane.Laurent
