import QuiverMutation.Plane.FreeGame.Ancestors
/-! Source firings strictly increase the root-count statistic on legal
histories. All proof state is erased by the evaluator. -/
namespace QuiverMutation.Plane.FreeGame
open UnitAlgo Costed
variable {n : ℕ} {H : Finset (Fin n)} {A M N : Mat n} {d i a : Fin n} {l : ℕ}
  {ms ys : List (Fin n)}

structure Trace (H : Finset (Fin n)) (d : Fin n) (A : Mat n) (l : ℕ) (M : Mat n)
    (ms : List (Fin n)) : Prop where
  start : Ready H d A
  dag : Dag H M
  len : l ≤ ms.length
  valid : ValidRun H d A (ms.drop l)
  eq : mutateSeq (ms.drop l) A = M

def count (A : Mat n) (d : Fin n) (l : ℕ) (ms : List (Fin n)) := posCount d A (ms.drop l)
lemma Trace.bound (h : Trace H d A l M ms) : count A d l ms ≤ n^3 :=
  posCount_le h.start.1 h.start.2.1 h.start.off h.valid
lemma Trace.step (h : Trace H d A l M ms) (s : StepOK H d M a) :
    Trace H d A l (mutate a M) (ms++[a]) ∧ count A d l (ms++[a]) = count A d l ms + if 0 < M d a then 1 else 0 := by
  have e : (ms++[a]).drop l = (ms.drop l)++[a] := List.drop_append_of_le_length h.len
  refine ⟨⟨h.start,h.dag.next s.2.1,h.len.trans (by simp),?_,?_⟩,?_⟩
  · rw [e];exact validRun_snoc h.valid (by rw [h.eq];exact s)
  · rw [e,mutateSeq_snoc,h.eq]
  · rw [count,e,posCount_snoc,h.eq];rfl

lemma Trace.clean (h : Trace H d A l M ms) (hi : i ∈ H) (hz : ∀ j ∈ ancSet M H i, M d j = 0)
    (f : ℕ) (run : (ancLoop H i f M ms).val = some (N,ys)) :
    Trace H d A l N ys ∧ count A d l ys = count A d l ms ∧ ancSet N H i = ∅ ∧ ∀ j, N d j = M d j := by
  induction f generalizing M ms with
  | zero =>
    rw [ancLoop_val_zero] at run;split at run
    · rename_i emp;cases run;exact ⟨h,rfl,emp,fun _ => rfl⟩
    · cases run
  | succ f ih =>
    rw [ancLoop,val_bind] at run
    split at run
    · rename_i emp;cases run;exact ⟨h,rfl,emp,fun _ => rfl⟩
    split at run
    · cases run
    rename_i k e
    obtain ⟨ak,src⟩ := picked (a:=k) (M:=M) (H:=H) (i:=i) e
    have zk := hz k ak
    have me := ancSet_subset ak
    have row := mutate_row_zero (show d ≠ k from fun eq => h.start.1 (eq ▸ me)) zk
    have sub := (shrink h.dag hi (show smaller M H i = some k from e)).1
    obtain ⟨h',cnt⟩ := h.step (a:=k) ⟨me,src,zk.ge⟩
    rw [val_bind,mutG_val] at run
    by_cases g : guardOK (mutate k M) = true
    · rw [if_pos g] at run
      obtain ⟨z,cn,emp,same⟩ := ih h' (fun j hj => (row j).trans (hz j (Finset.mem_of_mem_erase (sub hj)))) run
      exact ⟨z,cn.trans (by simpa [zk] using cnt),emp,fun j => (same j).trans (row j)⟩
    · rw [if_neg g] at run;cases run

lemma Trace.fired (h : Trace H d A l M ms) (pk : pickB M H d i = true)
    (run : (fireC H i M ms).val = some (N,ys)) :
    Trace H d A l N ys ∧ count A d l ys = count A d l ms + 1 := by
  simp only [pickB,decide_eq_true_eq] at pk
  obtain ⟨hi,z,hz⟩ := pk
  rw [fireC,val_bind] at run;split at run
  · cases run
  rename_i R zs e
  obtain ⟨h',cnt,emp,row⟩ := h.clean hi hz n e
  have src : ∀ j ∈ H, 0 ≤ R i j := by
    intro j hj;by_contra! neg
    have bad := mem_ancSet_base hj (show 0 < R j i by rw [h'.dag.sk i j];omega)
    rw [emp] at bad;exact (Finset.notMem_empty _ bad)
  rw [mutG_val] at run;split at run
  · cases run
    have pos : 0 < R d i := by rw [row]; exact z
    obtain ⟨g,c⟩ := h'.step (a:=i) ⟨hi,src,pos.le⟩
    exact ⟨g,by rw [c,if_pos pos,cnt]⟩
  · cases run
end QuiverMutation.Plane.FreeGame
