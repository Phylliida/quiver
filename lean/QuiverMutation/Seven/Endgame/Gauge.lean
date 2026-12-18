import QuiverMutation.Seven.Endgame.Display

/-! # Fixing the signs on a tree

The parent function is on labels in the observed submatrix. Signing
of the whole ambient companion is changed, so the parity test continues
to hold on every chordless cycle. -/
namespace QuiverMutation.Seven.Endgame
open FiniteType
variable {n m : ℕ} {M S : Mat n} {v : ℕ → Fin n} {G : Table}

def unite (e : ℤ) := e=1 ∨ e= -1
instance (e) : Decidable (unite e) := by unfold unite;infer_instance

def matchOn (m : ℕ) (T : Mat n) (v : ℕ → Fin n) (G : Table) (r : ℕ → ℕ → Prop) :=
  ∀ i j, i < m → j < m → r i j → T (v i) (v j) = G i j

def coreTree (par : ℕ → ℕ) (i j : ℕ) := i=j ∨ par i=j ∨ par j=i
instance (par i j) : Decidable (coreTree par i j) := by unfold coreTree;infer_instance

def signer (a b : ℤ) : ℤ := if a=b then 1 else -1

lemma tree_gauge (G : Table) (S : Mat n) (v : ℕ → Fin n) (par ord : ℕ → ℕ)
    (down : ∀ i < m, par i < m ∧ (par i=i ∨ ord (par i) < ord i))
    (abs : ∀ i j, i < m → j < m → |S (v i) (v j)| = |G i j|) :
    ∃ u : ℕ → ℤ, (∀ i, unite (u i)) ∧ ∀ i < m, par i ≠ i →
      u i * u (par i) * S (v i) (v (par i)) = G i (par i) := by
  let q := fun i => signer (S (v i) (v (par i))) (G i (par i))
  let f : ℕ → ℕ → ℤ := Nat.rec (motive:=fun _ => ℕ → ℤ) (fun _ => 1)
    (fun _ a i => if par i = i then 1 else q i * a (par i))
  have unit (t i) : unite (f t i) := by
    induction t generalizing i with
    | zero => exact .inl rfl
    | succ t ih =>
      change unite (if par i=i then 1 else q i * f t (par i))
      unfold q signer unite;rcases ih (par i) with h|h <;> rw [h] <;> split_ifs <;> norm_num
  have stable (t i) (l : i < m) (b : ord i < t) : f (t+1) i = f t i := by
    induction t generalizing i with
    | zero => omega
    | succ t ih =>
      change (if par i=i then 1 else q i*f (t+1) (par i)) = if par i=i then 1 else q i*f t (par i)
      split
      · rfl
      next h =>
        obtain ⟨le,y⟩ := down i l;rw [ih _ le (by omega)]
  have fixed (t i) (l : i < m) (b : ord i < t) : f t i = f (ord i+1) i := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases h : t = ord i
      · rw [h]
      exact (stable t i l (by omega)).trans (ih (by omega))
  refine ⟨fun i => f (ord i+1) i,fun i => unit (ord i+1) i,?_⟩
  intro i l h
  obtain ⟨le,lt⟩ := down i l
  change (if par i=i then 1 else q i * f (ord i) (par i)) * _ * _ = _
  rw [if_neg h,fixed _ (par i) le (lt.resolve_left h),mul_assoc (q i),show f (ord (par i)+1) (par i)*f (ord (par i)+1) (par i) = 1 by rcases unit (ord (par i)+1) (par i) with h|h <;> rw [h] <;> norm_num,mul_one]
  have e := (sq_eq_sq_iff_abs_eq_abs _ _).mpr (abs i _ l le)
  unfold q signer;split
  next z => rw [z,one_mul]
  next z => rw [neg_one_mul];rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with u|u <;> omega

def switched (S : Mat n) (u : Fin n → ℤ) : Mat n := fun i j => u i * u j * S i j
lemma switched_adm (sk : IsSkew M) (t : Thin M S) {u : Fin n → ℤ} (s : ∀ i, unite (u i)) :
    Admissible (switched S u) M := by
  refine admissible_conj (ε:=u) s ?_ sk t.adm
  intro i j;unfold switched;rw [←mul_assoc];rcases sign_prod (ε:=u) s i j with h|h <;> rw [h] <;> ring

lemma fix_tree (sk : IsSkew M) (t : Thin M S)
    (inj : ∀ i j, i < m → j < m → v i=v j → i=j)
    (par ord : ℕ → ℕ) (down : ∀ i < m, par i < m ∧ (par i=i ∨ ord (par i) < ord i))
    (sym : ∀ i j, i < m → j < m → G i j = G j i)
    (diag : ∀ i < m, G i i = 2)
    (ab : ∀ i j, i < m → j < m → i ≠ j → |M (v i) (v j)|=|G i j|) :
    ∃ u : Fin n → ℤ, (∀ i, unite (u i)) ∧ Admissible (switched S u) M ∧
      matchOn m (switched S u) v G (coreTree par) := by
  classical
  obtain ⟨u,s,g⟩ := tree_gauge (m:=m) G S v par ord down (by
    intro i j l r;by_cases q : i=j
    · subst j;rw [t.adm.1,diag _ l]
    exact (t.adm.2.1 _ _ (fun h => q (inj _ _ l r h))).trans (ab _ _ l r q))
  let p (x) := ∃ i < m, v i = x
  let a (x) := if h : p x then u (Classical.choose h) else 1
  have atv (i) (l : i < m) : a (v i) = u i := by
    have h : p (v i) := ⟨i,l,rfl⟩
    have q : Classical.choose h < m ∧ v (Classical.choose h) = v i := Classical.choose_spec h
    rw [show a (v i) = _ from dif_pos h,inj _ _ q.1 l q.2]
  have units (x) : unite (a x) := by unfold a;split;exact s _;exact .inl rfl
  have ad := switched_adm sk t units
  refine ⟨a,units,ad,?_⟩
  intro i j l r p
  by_cases q : i=j
  · subst j;rw [ad.1,diag _ l]
  unfold switched;rw [atv _ l,atv _ r]
  rcases p with h|h|h
  · contradiction
  · subst j;exact g _ l (Ne.symm q)
  subst i;rw [mul_comm (u _),t.sym,sym _ _ l r];exact g _ r q
end QuiverMutation.Seven.Endgame
