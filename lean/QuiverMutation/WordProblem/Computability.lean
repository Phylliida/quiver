import QuiverMutation.WordProblem.Defs
import QuiverMutation.WordProblem.Simulate

/-!
# Primitive recursiveness of the word builders

Milestone N8 (first half) of `docs/tang-undecidability/BLUEPRINT-N.md`, §2.11. Generic in the table
`T` and the generator count `n`:
* `primrec_bits : Primrec Nat.bits` (strong recursion: `bits n = bodd n :: bits (n / 2)` for `n ≠ 0`);
* `primrec_input T : Primrec T.input`;
* `primrec_tapeVal T : Primrec (tapeVal T)`;
* `primrec_commWord n : Primrec₂ (commWord n)` (`List.replicate k a = (range k).map fun _ => a`, since
  `Primrec.list_replicate` does not exist).
-/

namespace WordProblem

/-! ### Binary digits -/

theorem bits_eq_cons (n : ℕ) (hn : n ≠ 0) : n.bits = n.bodd :: (n / 2).bits := by
  conv_lhs => rw [← Nat.bit_bodd_div2 n]
  rw [Nat.bits_append_bit _ _ (fun h => ?_), Nat.div2_val]
  rw [Nat.div2_val] at h
  have h1 : n = 1 := by omega
  subst h1
  rfl

/-- One step of the strong recursion for `Nat.bits`. -/
def bitsStep (L : List (List Bool)) : List Bool :=
  bif L.length == 0 then [] else L.length.bodd :: L.getD (L.length / 2) []

theorem primrec_bitsStep : Primrec bitsStep :=
  Primrec.cond (Primrec.beq.comp Primrec.list_length (Primrec.const 0)) (Primrec.const [])
    (Primrec.list_cons.comp (Primrec.nat_bodd.comp Primrec.list_length)
      ((Primrec.list_getD []).comp Primrec.id
        (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))))

theorem bitsStep_spec (n : ℕ) : bitsStep ((List.range n).map Nat.bits) = n.bits := by
  unfold bitsStep
  simp only [List.length_map, List.length_range]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have hne : (n == 0) = false := by simp; omega
    rw [hne, cond_false, bits_eq_cons n (by omega)]
    have hlt : n / 2 < ((List.range n).map Nat.bits).length := by simp; omega
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_map, List.getElem_range]

theorem primrec_bits : Primrec Nat.bits := by
  have h := Primrec.nat_strong_rec (fun (_ : Unit) n => Nat.bits n)
    (g := fun _ L => some (bitsStep L))
    (Primrec.option_some.comp (primrec_bitsStep.comp Primrec.snd))
    (fun _ n => by simp only; rw [bitsStep_spec])
  exact h.comp (Primrec.const ()) Primrec.id

/-! ### Input tapes and tape values -/

theorem primrec_input (T : UnivTable) : Primrec T.input :=
  Primrec.list_cons.comp (Primrec.const T.d₀)
    (Primrec.list_reverse.comp (Primrec.list_map primrec_bits
      (Primrec.cond Primrec.snd (Primrec.const T.dBit1) (Primrec.const T.dBit0)).to₂))

theorem primrec_tapeVal (T : UnivTable) : Primrec (tapeVal T) := by
  have h := Primrec.list_foldr (f := fun L : List ℕ => L) (g := fun _ => 0)
    (h := fun _ p => p.1 + 1 + M T * p.2) Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.nat_mul.comp (Primrec.const (M T)) (Primrec.snd.comp Primrec.snd))).to₂
  exact h

/-! ### Word builders -/

theorem replicate_eq_map_range {X : Type*} (k : ℕ) (a : X) :
    List.replicate k a = (List.range k).map fun _ => a := by
  rw [List.map_const', List.length_range]

theorem primrec_replicate {X : Type*} [Primcodable X] (a : X) :
    Primrec fun k : ℕ => List.replicate k a := by
  have e : (fun k : ℕ => List.replicate k a) = fun k => (List.range k).map fun _ => a :=
    funext fun k => replicate_eq_map_range k a
  rw [e]
  exact Primrec.list_map Primrec.list_range (Primrec.const a).to₂

theorem primrec_invWord (k : ℕ) : Primrec (invWord : Word k → Word k) :=
  Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)

theorem primrec_tWord (n : ℕ) : Primrec₂ (tWord n) := by
  have hA := (primrec_replicate ((gX, false) : Fin (n + 4) × Bool)).comp (Primrec.fst (α := ℕ) (β := ℕ))
  have hB := (primrec_replicate ((gY, false) : Fin (n + 4) × Bool)).comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hD := (primrec_replicate ((gY, true) : Fin (n + 4) × Bool)).comp (Primrec.snd (α := ℕ) (β := ℕ))
  have hE := (primrec_replicate ((gX, true) : Fin (n + 4) × Bool)).comp (Primrec.fst (α := ℕ) (β := ℕ))
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp hA hB) (Primrec.const [((gT, true) : Fin (n + 4) × Bool)])) hD) hE

theorem primrec_commWord (n : ℕ) : Primrec₂ (commWord n) := by
  have ht := primrec_tWord n
  exact Primrec.list_append.comp
    (Primrec.list_cons.comp (Primrec.const ((gK, true) : Fin (n + 4) × Bool)) ht)
    (Primrec.list_cons.comp (Primrec.const ((gK, false) : Fin (n + 4) × Bool))
      ((primrec_invWord (n + 4)).comp ht))

end WordProblem
