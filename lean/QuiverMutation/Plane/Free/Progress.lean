import QuiverMutation.Plane.Free.Checks
import QuiverMutation.Plane.Sweeps

/-!
## A termination measure on the actual pair of bases

There is no list of selected pairs in the state. Take a *longest possible*
barrier history compatible with the present basis. Every completed sweep
extends even that history. Empty history works for every state. Heights
below the lower scale are discarded only in this proof, never in the search.
-/
namespace QuiverMutation.Plane.Free
open Matrix DyadicDescent Projected
variable {n : ℕ} {U : Mat n} {b c ref : Basis n} {φ : Fin n → ℝ}
  {f : Fin n → ℕ} {x y : Fin n} {δ : ℝ} {k : ℕ}

def slots (n : ℕ) := n*(n-1)/2

def Compatible (U : Mat n) (f : Fin n → ℕ) (b : Basis n) (i : ℕ) :=
  ∃ l : List (Fin n × Fin n), l.Nodup ∧ Barrier U f b l ∧
    (∀ p ∈ l, f p.1 < f p.2) ∧ i + l.length = slots n

lemma empty_history (U : Mat n) (f : Fin n → ℕ) (b : Basis n) : Compatible U f b (slots n) :=
  ⟨[],List.nodup_nil,Or.inl rfl,by simp,by simp⟩

noncomputable def slack (U : Mat n) (f : Fin n → ℕ) (b : Basis n) := by
  classical
  exact Nat.find (show ∃ i, Compatible U f b i from ⟨_,empty_history U f b⟩)

lemma slack_min {i : ℕ} (h : Compatible U f b i) : slack U f b ≤ i := by
  classical
  exact Nat.find_min' _ h

lemma slack_ok (U : Mat n) (f : Fin n → ℕ) (b : Basis n) : Compatible U f b (slack U f b) := by
  classical
  exact Nat.find_spec _

lemma slack_lt (inj : Function.Injective f) (sel : Pick U f b x y) (fin : Done U f b x y c)
    (diag : b.contact U x x = 2) : slack U f c < slack U f b := by
  obtain ⟨l,nd,bar,lt,bal⟩ := slack_ok U f b
  have fresh := guard_valid inj sel fin bar
  have nd' := List.nodup_cons.mpr ⟨fresh,nd⟩
  have bar' := barrier_step inj sel fin diag bar fresh
  have lt' : ∀ p ∈ (x,y) :: l, f p.1 < f p.2 := by
    intro p h;rcases List.mem_cons.mp h with rfl|h;exact sel.earlier;exact lt p h
  have lim : ((x,y)::l).length ≤ slots n := length_le_of_prio _ inj _ nd' lt'
  have ok : Compatible U f c (slots n - ((x,y)::l).length) :=
    ⟨_,nd',bar',lt',Nat.sub_add_cancel lim⟩
  have sm := slack_min ok
  rw [List.length_cons] at lim sm
  omega

/-- Runtime state. Neither `k`, `δ`, nor `φ` is a field. -/
structure Stage (n : ℕ) where
  ref : Basis n
  cur : Basis n

def spanCount (n k : ℕ) := (1+n*(k+1))*(slots n+1)

noncomputable def weight (U : Mat n) (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (s : Stage n) :=
  energy δ k (account δ ∘ heights φ s.ref) * (slots n+1) + slack U (rank φ s.ref) s.cur

lemma weight_lt (U : Mat n) (φ : Fin n → ℝ) (δ : ℝ) (k : ℕ) (s : Stage n) :
    weight U φ δ k s < spanCount n k := by
  have h := Nat.mul_le_mul_right (slots n+1) (energy_le δ k (account δ ∘ heights φ s.ref))
  have t := slack_min (empty_history U (rank φ s.ref) s.cur)
  rw [weight,spanCount,add_mul,one_mul];omega

lemma weight_progress (sel : Pick U (rank φ ref) b x y) (fin : Done U (rank φ ref) b x y c)
    (diag : b.contact U x x = 2) :
    weight U φ δ k ⟨ref,c⟩ < weight U φ δ k ⟨ref,b⟩ :=
  Nat.add_lt_add_left (slack_lt rank_inj sel fin diag) _

lemma weight_reset (U : Mat n) (hd : 0 < δ) (hi : ∀ i, heights φ ref i ≤ 2^k*δ)
    (le : ∀ i, heights φ c i ≤ heights φ ref i)
    (half : ∃ i, δ ≤ heights φ ref i ∧ 2*heights φ c i ≤ heights φ ref i) :
    weight U φ δ k ⟨c,c⟩ < weight U φ δ k ⟨ref,b⟩ := by
  obtain ⟨i,h1,h2⟩ := half
  have drop : Restart (account δ ∘ heights φ ref) (account δ ∘ heights φ c) := by
    refine ⟨fun j => account_mono hd (le j),i,?_⟩
    simp only [Function.comp_apply,account,if_pos h1]
    refine ⟨hd.trans_le h1,?_⟩
    split <;> linarith
  have win : ∀ j, Window δ k ((account δ ∘ heights φ ref) j) := by
    intro j;simp only [Function.comp_apply,account];split
    · exact Or.inr ⟨by assumption,hi j⟩
    · exact Or.inl rfl
  have paid := Nat.mul_le_mul_right (slots n+1) (Nat.succ_le_of_lt (drop.lt win))
  rw [Nat.succ_mul] at paid
  have t := slack_min (empty_history U (rank φ c) c)
  simp only [weight];omega

end QuiverMutation.Plane.Free
