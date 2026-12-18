import QuiverMutation.Plane.Free.ArithmeticSelect
/-! Reverse search for strict ancestors. A worklist of two materialized Boolean
rows instead of rescanning the entire predecessor closure n times. -/
namespace QuiverMutation.Plane.Free.Frontier
open Bit UnitAlgo Costed
variable {n : ℕ} {M : Mat n} {H : Finset (Fin n)} {i : Fin n}
abbrev Flags (n : ℕ) := Fin n → Bool

def mask (f : Flags n) : Flags n := fromArr (Array.ofFn f)
@[simp] lemma mask_eq (f : Flags n) : mask f = f := fromArr_eq _
def indices (f : Flags n) := Finset.univ.filter (fun i => f i)
@[simp] lemma in_idx {f : Flags n} {x : Fin n} : x ∈ indices f ↔ f x := by simp [indices]

def todo (seen done : Flags n) := (List.finRange n).find? fun x => seen x && !(done x)
lemma pending {s d : Flags n} {x} (e : todo s d = some x) : s x ∧ ¬ d x := by
  unfold todo at e;have t := List.find?_some e; simpa using t
lemma closed {s d : Flags n} (e : todo s d = none) : ∀ x, s x → d x := by
  intro x h;by_contra l
  exact List.find?_eq_none.mp e x (List.mem_finRange _) (by simp [h,l])
def visit (d : Flags n) (x : Fin n) : Flags n := mask fun j => d j || decide (j = x)
def grow (M : Mat n) (allowed seen : Flags n) (x : Fin n) : Flags n :=
  mask fun j => seen j || (allowed j && decide (0 < M j x))
lemma visits {d : Flags n} {x} (e : ¬ d x) : (indices (visit d x)).card = (indices d).card+1 := by
  have eq : indices (visit d x) = insert x (indices d) := by
    ext;simp [visit,or_comm]
  rw [eq,Finset.card_insert_of_notMem (by simpa using e)]
lemma card_le (d : Flags n) : (indices d).card ≤ n := by simpa using Finset.card_le_univ (indices d)

/-- Recursive call only on a previously unprocessed vertex. -/
def scan (M : Mat n) (allowed seen done : Flags n) : Flags n :=
  match _eq : todo seen done with
  | none => seen
  | some x => scan M allowed (grow M allowed seen x) (visit done x)
termination_by n-(indices done).card
decreasing_by have := visits (pending _eq).2;have := card_le (visit done x);omega

lemma scan_eq (allow s d : Flags n) (ha : ∀ j, allow j ↔ j ∈ H)
    (base : anc0 M H i ⊆ indices s) (sub : indices s ⊆ ancSet M H i)
    (inv : ∀ x, d x → ∀ j ∈ H, 0 < M j x → s j) :
    indices (scan M allow s d) = ancSet M H i := by
  rw [scan];split
  · rename_i eq;apply Finset.Subset.antisymm sub
    apply ancSet_subset_of
    · intro a h p;exact base (Finset.mem_filter.mpr ⟨h,p⟩)
    intro a b h;exact fun ah p => in_idx.mpr (inv b (closed eq b (in_idx.mp h)) a ah p)
  · rename_i x eq
    have yes := pending eq
    apply scan_eq _ _ _ ha
    · intro a h;have old := in_idx.mp (base h);simp [grow,old]
    · intro a h;simp only [in_idx,grow,mask_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ha] at h
      exact h.elim (fun q => sub (in_idx.mpr q)) (fun q => mem_ancSet_pred (sub (in_idx.mpr yes.1)) q.1 q.2)
    · intro y hy a ah p
      simp only [visit,mask_eq,Bool.or_eq_true,decide_eq_true_eq] at hy
      simp only [grow,mask_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ha]
      exact hy.elim (fun q => Or.inl (inv _ q _ ah p)) (fun e => Or.inr ⟨ah,e ▸ p⟩)
termination_by n-(indices d).card
decreasing_by
  rename_i x _ _ eq
  have := visits (pending eq).2;have := card_le (visit d x);omega

/-- Initial membership mask may use a quadratic preprocessing scan. -/
def anc (M : Mat n) (H : Finset (Fin n)) (i : Fin n) :=
  let a := mask fun x => decide (x ∈ H)
  let s := mask fun x => a x && decide (0 < M x i)
  indices (scan M a s (fun _ => false))
@[simp] theorem anc_eq (M : Mat n) (H : Finset (Fin n)) (i : Fin n) : anc M H i = ancSet M H i := by
  unfold anc;apply scan_eq
  · simp
  · intro a h;simpa [anc0] using h
  · intro a h;simp at h;exact mem_ancSet_base h.1 h.2
  · simp
end QuiverMutation.Plane.Free.Frontier
