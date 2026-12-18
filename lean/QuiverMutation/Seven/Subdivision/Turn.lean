import QuiverMutation.Seven.Subdivision.Flip

/-! # Source or sink moves at vertices of degree at most two

Both `Forbidden` and `Pass` are invariant under these moves. -/
namespace QuiverMutation.Seven
open Patterns FiniteType
variable {n m : ℕ} {B : Mat n} {Q : Mat m} {H : Finset (Fin m)} {z : Fin n} {L : Layout m n}

lemma fork_flip {h : Head} {s : Stem} {t : Tip} {i : Fin (size h s t)}
    (u : LeafOK (matrix h s t) (slots h s t) i)
    (v : Stretch B (switchAt (matrix h s t) i) (slots h s t)) : Forbidden B := by
  have g := (leaves h s t i u).2
  have b : slots h s .outIn = slots h s .out := by unfold slots;congr 1;funext i;simp
  have c : slots h s .inOut = slots h s .out := by unfold slots;congr 1;funext i;simp
  have d : slots h s .inward = slots h s .out := by unfold slots;congr 1;funext i;simp
  have done {q : Mat (tip h s + 2)} (t : Fork h s q) (a : Stretch B q (slots h s .out)) : Forbidden B := by
    rcases t with e|e|e|e <;> rw [e] at a
    · exact .inl ⟨h,s,.out,a⟩
    · exact .inl ⟨h,s,.outIn,by rwa [b]⟩
    · exact .inl ⟨h,s,.inOut,by rwa [c]⟩
    · exact .inl ⟨h,s,.inward,by rwa [d]⟩
  cases t
  · exact done g v
  · rw [b] at v;exact done g v
  · rw [c] at v;exact done g v
  · rw [d] at v;exact done g v
  · exact False.elim g

theorem Patterns.Forbidden.flip (bad : Forbidden B) (sk : IsSkew B) (pole : Pole B z) (sl : Slim B z) :
    Forbidden (mutate z B) := by
  rcases bad with ⟨a,b,c,L,g⟩|⟨L,g⟩
  · by_cases h : ∃ i, i ∉ slots a b c ∧ L.e i = z
    · obtain ⟨i,h,rfl⟩ := h
      have sq := (branches a b c).1
      have t := g.leaf sk sq h pole sl
      exact fork_flip t ⟨_,g.flip_leaf sk sq (socket_check _ _ _) h pole (leaves a b c i t).1⟩
    push Not at h;exact .inl ⟨_,_,_,L,g.flip_other sk pole h⟩
  refine .inr ⟨L,g.flip_other sk pole ?_⟩
  rintro i h rfl;exact no_twin i (g.leaf sk twin_branches.1 h pole sl)

theorem flip_iff (sk : IsSkew B) (pole : Pole B z) (sl : Slim B z) :
    Forbidden (mutate z B) ↔ Forbidden B :=
  ⟨fun bad => by simpa using bad.flip (mutate_isSkew sk) pole.back sl.after_pole,
    fun bad => bad.flip sk pole sl⟩

lemma Pass.thin_step (p : Pass B) (sk : IsSkew B) (z : Fin n) : ∃ S, Thin (mutate z B) S := by
  obtain ⟨S,t⟩ := p.1
  by_cases pd : PosDef S
  · have fin := (positive_iff_twoFinite sk t.adm t.sym).mp pd
    exact everywhere_of_finite sk (by have := z.isLt;omega) fin _ (mutEquiv_mutateSeq _ [z])
  have one := (corank_one_iff t.sym t.psd).mpr ⟨t.regular,pd⟩
  exact ⟨_,t.move sk (local_transport sk t one p.2 z)⟩

lemma Pass.flip (p : Pass B) (sk : IsSkew B) (pole : Pole B z) (sl : Slim B z) : Pass (mutate z B) :=
  ⟨p.thin_step sk _,mt (flip_iff sk pole sl).mp p.2⟩
end QuiverMutation.Seven
