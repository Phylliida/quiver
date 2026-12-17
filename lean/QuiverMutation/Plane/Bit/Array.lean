import QuiverMutation.Plane.Bit.Choose
import QuiverMutation.MatArr
/-! Arrays passed as data (see `MatArr`). -/
namespace QuiverMutation.Plane.Bit
variable {n : ℕ}
@[noinline] def read {α : Type} (a : Array α) (h : a.size = n) : Fin n → α :=
  fun i => a[i.val]'(by rw [h];exact i.isLt)
@[simp] lemma read_of {α : Type} (v : Fin n → α) (h : (Array.ofFn v).size = n) :
    read (Array.ofFn v) h = v := by funext i;simp [read]

def storeArr (b : Basis n) : Basis n :=
  let M := matArr (Matrix.of b.X)
  let f := Array.ofFn (fun i => b.order i)
  let g := Array.ofFn (fun i => b.order.symm i)
  ⟨⟨read f (by simp [f]),read g (by simp [g]),by simp [f,g,Function.LeftInverse],
    by simp [f,g,Function.RightInverse,Function.LeftInverse]⟩,arrMat M⟩
@[csimp] theorem store_fast_eq : @store = @storeArr := by
  funext n b;rcases b with ⟨⟨_,_,_,_⟩,_⟩;simp [storeArr];rfl
end QuiverMutation.Plane.Bit
