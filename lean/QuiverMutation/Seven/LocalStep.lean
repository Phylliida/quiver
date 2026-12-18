import QuiverMutation.Seven.LongWheel
import QuiverMutation.Seven.Realization
import QuiverMutation.Seven.Sockets

/-! # From local steps to the entire mutation class

The single-diagram and one-step statements below are propositions,
not axioms. We prove their equivalence in each positive rank. We also
prove the unconditional single-diagram theorem in ranks one through four.
The higher-rank wheel and exclusion steps remain open. -/
namespace QuiverMutation.Seven
open FiniteType Patterns
variable {n : ℕ} {B M S : Mat n}

/-- One admissible signing on the input. -/
def SignedOne (B : Mat n) := ∃ S : Mat n, Admissible S B ∧
  (∀ i j, S i j = S j i) ∧ IsPSD S ∧ corank S = 1

lemma SignedOne.move (sk : IsSkew B) (a : Admissible S B) (sy : ∀ i j, S i j = S j i)
    (p : IsPSD S) (r : corank S = 1) (k : Fin n) (res : LongWheels S B k) : SignedOne (mutate k B) := by
  have t : Thin B S := ⟨a,sy,p,((corank_one_iff sy p).mp r).1⟩
  obtain ⟨q,u,v⟩ := transport_one sk a sy p r k
  exact ⟨_,(t.long_iff sk k).mpr res,q.1,u,v⟩

/-- No stability of the auxiliary invariant under relabelling is needed. -/
theorem invariant_affine {F : Mat n → Prop} (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (sign : ∀ Q, IsSkew Q → IsConnected Q → F Q → SignedOne Q)
    (step : ∀ Q, IsSkew Q → IsConnected Q → F Q → ∀ k, F (mutate k Q))
    (start : F B) : AffineClass B := by
  have all (ks : List (Fin n)) : F (mutateSeq ks B) := by
    induction ks using List.reverseRecOn with
    | nil => exact start
    | append_singleton ks k ih =>
      rw [mutateSeq_append];exact step _ (mutateSeq_isSkew ks sk) (isConnected_mutateSeq co ks) ih k
  have choices (ks) : ∃ S, Thin (mutateSeq ks B) S := by
    obtain ⟨S,a,s,p,r⟩ := sign _ (mutateSeq_isSkew ks sk) (isConnected_mutateSeq co ks) (all ks)
    exact ⟨S,a,s,p,((corank_one_iff s p).mp r).1⟩
  choose A th using choices
  obtain ⟨sys⟩ := system_of_choices sk A th
  have ma := decideUnitC_sound B sk (decideUnitC_complete B sk sys)
  obtain ⟨S,a,s,p,r⟩ := sign B sk co start
  exact affine_of_realization sk co hn ma a s p r

/-- In positive rank at most four, *one* signed PSD companion of corank
one suffices, without a single exclusion test. -/
theorem affine_iff_small (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n) (small : n ≤ 4) :
    AffineClass B ↔ SignedOne B := by
  refine ⟨fun h => (theorem_3_1_forward sk co hn h).1,
    invariant_affine (F := SignedOne) sk co hn (fun _ _ _ => id) ?_⟩
  rintro Q h _ ⟨A,a,s,p,r⟩ k
  exact SignedOne.move h a s p r k (long_small small _ _ k)

theorem theorem_3_1_small (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n) (small : n ≤ 4) :
    AffineClass B ↔ LocalAffine B :=
  ⟨theorem_3_1_forward sk co hn,fun h => (affine_iff_small sk co hn small).mpr h.1⟩

def SingleDiagram (n : ℕ) := ∀ B : Mat n, IsSkew B → IsConnected B → (AffineClass B ↔ LocalAffine B)

def OneStep (n : ℕ) := ∀ B : Mat n, IsSkew B → IsConnected B → LocalAffine B →
  ∀ k, LocalAffine (mutate k B)

/-- Exact reduction of the unrestricted criterion to one-step preservation
of the signing existence and the induced exclusions. -/
theorem single_iff_step (hn : 0 < n) : SingleDiagram n ↔ OneStep n := by
  constructor
  · intro h B sk co l k
    obtain ⟨Q,sq,u,a,e⟩ := (h B sk co).mpr l
    exact theorem_3_1_forward (mutate_isSkew sk) (isConnected_mutate co k) hn
      ⟨Q,sq,u,a,(mutEquiv_mutateSeq B [k]).symm.trans e⟩
  intro step B sk co
  exact ⟨theorem_3_1_forward sk co hn,invariant_affine (F := LocalAffine) sk co hn
    (fun _ _ _ h => h.1) step⟩

/-- A sufficient route to the remaining preservation implication. -/
theorem single_of_local (hn : 0 < n)
    (wheels : ∀ B S : Mat n, IsSkew B → IsConnected B →
      Admissible S B → (∀ i j, S i j = S j i) → IsPSD S → corank S = 1 →
        ¬ Forbidden B → ∀ k, LongWheels S B k)
    (avoid : ∀ B : Mat n, IsSkew B → IsConnected B → LocalAffine B →
      ∀ k, SignedOne (mutate k B) → ¬ Forbidden (mutate k B)) : SingleDiagram n := by
  apply (single_iff_step hn).mpr
  intro B sk co l k
  obtain ⟨⟨S,a,s,p,r⟩,free⟩ := l
  have u := SignedOne.move sk a s p r k (wheels B S sk co a s p r free k)
  exact ⟨u,avoid _ sk co ⟨⟨S,a,s,p,r⟩,free⟩ k u⟩
end QuiverMutation.Seven
