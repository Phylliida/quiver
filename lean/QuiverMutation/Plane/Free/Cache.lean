import QuiverMutation.Plane.Free.ReplayCharge
/-! Cache both projections and all contacts. At a crossing compute only the
two linear combinations in each affected row/column. Copying untouched data
and indexing by labels do not count as field operations. -/
namespace QuiverMutation.Plane.Free.Fast
open Matrix Bit DyadicDescent Costed Sample Scalar
variable {n : ℕ}
structure Frame (n : ℕ) where
  b : Basis n
  T : Fin n → Pair
  G : Fin n → Fin n → ℤ

def cache (U : Mat n) (d : Forms n) (p : Sample.Point) (b : Basis n) : Frame n :=
  ⟨b,fun i => atQ d p (b.X i),b.contact U⟩

/-- Two linear combinations, applied to scalars, pairs or rows. -/
def two {α : Type} [Add α] [SMul ℤ α] (x y : Fin n) (a b c d : ℤ) (v : Fin n → α) : Fin n → α :=
  Function.update (Function.update v x (a • v x + b • v y)) y (c • v x + d • v y)
lemma two_map {α β : Type} [Add α] [SMul ℤ α] [Add β] [SMul ℤ β]
    (x y : Fin n) (a b c d : ℤ) (v : Fin n → α) (f : α → β)
    (l : ∀ r s u w, f (r • u + s • w) = (r:ℤ) • f u + (s:ℤ) • f w) (i) :
    two x y a b c d (fun j => f (v j)) i = f (two x y a b c d v i) := by
  unfold two;by_cases e : i = y
  · subst i; simp [l]
  by_cases g : i = x
  · subst i; simp [e,l]
  simp [e,g]

def congruence (G : Fin n → Fin n → ℤ) (x y : Fin n) (a b c d : ℤ) :=
  let R := two x y a b c d G
  matArr (fun i j => if j = y then c * R i x + d * R i y else
    if j = x then a * R i x + b * R i y else R i j)
lemma gram_eq (U : Mat n) (v : Fin n → Vec n) (x y : Fin n) (a b c d : ℤ) :
    (arrMat (congruence (fun i j => bil U (v i) (v j)) x y a b c d) : Mat n) =
      fun i j => bil U (crossT v x y a b c d i) (crossT v x y a b c d j) := by
  have e : two x y a b c d (fun i j => bil U (v i) (v j)) =
      fun i j => bil U (crossT v x y a b c d i) (v j) := by
    funext i;apply two_map x y a b c d v (fun w j => bil U w (v j))
    intro r s u w;funext j; simp only [Pi.add_apply,Pi.smul_apply,bil_add_left',bil_smul_left',smul_eq_mul]
  simp only [congruence,e,arrMat_matArr]
  funext i j
  have h := two_map x y a b c d v (fun w => bil U (crossT v x y a b c d i) w)
    (by intro r s u w;simp only [bil_add_right',bil_smul_right',smul_eq_mul]) j
  refine Eq.trans ?_ h
  unfold two;by_cases jy : j = y
  · subst j;rw [if_pos rfl,Function.update_self];rfl
  rw [if_neg jy,Function.update_of_ne jy]
  by_cases jx : j = x
  · subst j;rw [if_pos rfl,Function.update_self];rfl
  rw [if_neg jx,Function.update_of_ne jx]

def Frame.update (F : Frame n) (x y : Fin n) (m : Act) : Frame n :=
  let (a,b,c,d,_) := m.coeffs (F.G x y)
  let B := store ⟨F.b.order.trans (Equiv.swap x y),crossT F.b.X x y a b c d⟩
  ⟨B,fromArr (Array.ofFn (two x y a b c d F.T)),arrMat (congruence F.G x y a b c d)⟩
lemma update_eq (U : Mat n) (d : Forms n) (p : Sample.Point) (b : Basis n) (x y : Fin n) (m : Act) :
    (cache U d p b).update x y m = cache U d p (b.perform U x y m) := by
  simp only [cache,Frame.update,store_eq,fromArr_eq,Basis.perform]
  congr 1
  · funext i;apply two_map _ _ _ _ _ _ b.X (atQ d p);intro r s u w;rw [at_add,at_mul,at_mul]
  · exact gram_eq (U+Uᵀ) b.X ..

def Frame.step (F : Frame n) (m : Move n) : Option (Frame n) :=
  if adjacent F.b m.x m.y ∧ m.act.Legal (F.G m.x m.y) then some (F.update m.x m.y m.act) else none
lemma step_eq (U : Mat n) (d : Forms n) (p : Sample.Point) (b : Basis n) (m : Move n) :
    (cache U d p b).step m = (Plane.step U b m).map (cache U d p) := by
  rw [Frame.step,Plane.step,update_eq];split
  · rw [if_pos (by assumption)];rfl
  · rw [if_neg (by assumption)];rfl

def fromSigns (U : Mat n) (d : Forms n) (p : Sample.Point) (s : Fin n → SignType) : Frame n :=
  let a := fun i => if s i = -1 then (-1:ℤ) else 1
  let b := store (orient fun i => decide (s i = -1))
  ⟨b,fromArr (Array.ofFn fun i => atQ d p (b.X i)),arrMat (matArr (fun i j => a i * a j * (U i j + U j i)))⟩
lemma from_eq (U : Mat n) (d : Forms n) (p : Sample.Point) (s : Fin n → SignType) :
    fromSigns U d p s = cache U d p (orient (fun i => decide (s i = -1))) := by
  simp only [fromSigns,cache,fromArr_eq,arrMat_matArr,store_eq]
  congr 1;funext i j;simp only [decide_eq_true_eq,Matrix.add_apply,Matrix.transpose_apply,Basis.contact,orient,bil_smul_simple]

def terminal (U : Mat n) (b : Basis n) : Mat n :=
  let C := table (colMat b.slots)
  arrMat (matArr ((arrMat (matArr (Cᵀ * U)) : Mat n) * C))
lemma terminal_eq (U : Mat n) (b : Basis n) : terminal U b = gramM U b.slots := by
  simp only [terminal,table_eq,arrMat_matArr,gramM_eq];rfl
end QuiverMutation.Plane.Free.Fast
