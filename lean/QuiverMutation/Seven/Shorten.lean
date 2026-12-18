import QuiverMutation.Seven.Cord

/-! A signed string of at least three edges admits a through vertex at its
first interior site after at most two source/sink changes. Contract by
mutating there and ignoring that vertex. Everything happens inside the
ambient quiver; vertices outside the specified set can have arbitrary arrows. -/
namespace QuiverMutation.Seven
variable {n : ℕ} {A B C : Mat n} {V : Set (Fin n)} {f : ℕ → Fin n} {d : ℕ}

/-- Same principal submatrix on the protected vertices. -/
def Agree (V : Set (Fin n)) (B C : Mat n) := ∀ {i j}, i ∈ V → j ∈ V → C i j = B i j
lemma Agree.trans (h : Agree V A B) (g : Agree V B C) : Agree V A C :=
  fun x y => (g x y).trans (h x y)
lemma Agree.self (A : Mat n) (V : Set (Fin n)) : Agree V A A := fun _ _ => rfl

namespace Cord
variable (a : Cord B V f d) (sk : IsSkew B)
include a sk

lemma prepare (len : 3 ≤ d) : ∃ ks : List (Fin n), ks.length ≤ 2 ∧
    Cord (mutateSeq ks B) V f d ∧ Agree V B (mutateSeq ks B) ∧
    (∀ s, Seen (mutateSeq ks B) f d s ↔ Seen B f d s) ∧
    mutateSeq ks B (f 0) (f 1) = mutateSeq ks B (f 1) (f 2) := by
  have e0 := isUnit_sign (a.unit 0 (by omega))
  have e1 := isUnit_sign (a.unit 1 (by omega))
  have e2 := isUnit_sign (a.unit 2 (by omega))
  norm_num at e0 e1 e2
  by_cases same : B (f 0) (f 1) = B (f 1) (f 2)
  · exact ⟨[],by simp,a,Agree.self _ _,fun _ => Iff.rfl,same⟩
  have t : B (f 0) (f 1) = -B (f 1) (f 2) := by omega
  have l : 1 < d := by omega
  have m : 2 < d := by omega
  by_cases next : B (f 1) (f 2) = -B (f 2) (f 3)
  · refine ⟨[f 2],by simp,a.flip sk (by decide : 0 < 2) m next,
      a.flip_base sk (by decide : 0 < 2) m next,
      a.flip_seen sk (by decide : 0 < 2) m next,?_⟩
    change mutate (f 2) B _ _ = mutate (f 2) B _ _
    rw [a.flip_off sk (by decide : 0 < 2) m next (.inl a.left) (a.atPath 1 l.le)
      (a.inj _ _ (by decide) m.le) (a.inj _ _ (by decide) m.le),mutate_apply_k_right,t]
  · let M := mutate (f 1) B
    have b : Cord M V f d := a.flip sk (by decide : 0 < 1) l t
    have sm : IsSkew M := mutate_isSkew sk
    have t' : M (f 1) (f 2) = -M (f 2) (f 3) := by
      unfold M
      rw [mutate_apply_k_left,a.flip_off sk (by decide : 0 < 1) l t (a.atPath 2 m.le) (a.atPath 3 len)
        (a.apart m.le l.le (by decide)) (a.apart len l.le (by decide))]
      omega
    have e : Agree V B M := a.flip_base sk (by decide : 0 < 1) l t
    refine ⟨[f 1,f 2],by simp,b.flip sm (by decide : 0 < 2) m t',
      e.trans (b.flip_base sm (by decide : 0 < 2) m t'),
      fun s => (b.flip_seen sm (by decide : 0 < 2) m t' s).trans (a.flip_seen sk (by decide : 0 < 1) l t s),?_⟩
    change mutate (f 2) M _ _ = mutate (f 2) M _ _
    rw [b.flip_off sm (by decide : 0 < 2) m t' (.inl b.left) (b.atPath 1 l.le)
      (b.inj _ _ (by decide) m.le) (b.inj _ _ (by decide) m.le),mutate_apply_k_right]
    unfold M;rw [mutate_apply_k_right,mutate_apply_k_left,t]

/-- The surviving indices on the shorter string. -/
def drop (f : ℕ → Fin n) (i : ℕ) := f (if i = 0 then 0 else i+1)

section Through
variable (len : 3 ≤ d) (same : B (f 0) (f 1) = B (f 1) (f 2))
include len

lemma drop_base : Agree V B (mutate (f 1) B) := by
  intro x y hx hy
  have away {z} (hz : z ∈ V) (i) (lo : 0 < i) (l : i < d) : z ≠ f i :=
    fun e => a.fresh _ lo l (e ▸ hz)
  by_cases e : y = f 0
  · by_cases g : x = f 0
    · rw [g,e]; have t : IsSkew (mutate (f 1) B) := mutate_isSkew sk
      have := t (f 0) (f 0); have := sk (f 0) (f 0);omega
    exact unchanged (away hx 1 (by omega) (by omega)) (away hy 1 (by omega) (by omega))
      (.inl (by rw [sk,a.only 1 (by omega) (by omega) _ (.inl hx) g (away hx 2 (by omega) len),neg_zero]))
  exact unchanged (away hx 1 (by omega) (by omega)) (away hy 1 (by omega) (by omega))
    (.inr (a.only 1 (by omega) (by omega) _ (.inl hy) e (away hy 2 (by omega) len)))

lemma after (i) (hi : 3 ≤ i) (le : i ≤ d) {x} (hx : x ≠ f 1) :
    mutate (f 1) B (f i) x = B (f i) x := by
  have e := a.only 1 (by omega) (by omega) _ (a.atPath i le)
    (a.apart le (by omega) (by omega)) (a.apart le (by omega) (by omega))
  exact unchanged (a.apart le (by omega) (by omega)) hx (.inl (by rw [sk,e,neg_zero]))

include same
lemma drop_join : mutate (f 1) B (f 0) (f 2) = B (f 0) (f 1) := by
  have z := a.only 2 (by omega) (by omega) _ (.inl a.left)
    (a.apart (by omega) (by omega) (by omega)) (a.apart (by omega) (by omega) (by omega))
  have ne1 := a.inj 0 1 (by decide) (by omega)
  have ne2 := (a.inj 1 2 (by decide) (by omega)).symm
  rw [mutate,if_neg (not_or_intro ne1 ne2),sk (f 2) (f 0),z,←same]
  rcases isUnit_sign (a.unit 0 (by omega)) with h|h <;> rw [h] <;> norm_num [pos]

lemma drop_edge (i) (hi : i < d-1) :
    mutate (f 1) B (drop f i) (drop f (i+1)) =
      B (f (i+1)) (f (i+2)) := by
  rcases i with _|i
  · exact (a.drop_join sk len same).trans same
  change mutate (f 1) B (f (i+2)) (f (i+3)) = _
  rw [mutate_isSkew sk (f (i+3)),a.after sk len (i+3) (by omega) (by omega)
    (a.apart (by omega) (by omega) (by omega)), sk (f (i+2)),neg_neg]

lemma drop_seen (s : ℤ) : Seen (mutate (f 1) B) (drop f) (d-1) s ↔ Seen B f d s := by
  constructor
  · rintro ⟨i,hi,e⟩; exact ⟨i+1,by omega,(a.drop_edge sk len same i hi).symm.trans e⟩
  · rintro ⟨_|i,hi,e⟩
    · exact ⟨0,by omega,(a.drop_join sk len same).trans e⟩
    exact ⟨i,by omega,(a.drop_edge sk len same i (by omega)).trans e⟩
end Through
end Cord
end QuiverMutation.Seven
