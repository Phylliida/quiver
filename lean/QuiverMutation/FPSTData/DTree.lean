import QuiverMutation.FPSTData.DFamily
import QuiverMutation.CKFin.BGP
import QuiverMutation.DecideEquiv

/-!
# All `D_n` divide quivers are mutation equivalent to the Dynkin quiver `dynD n`

* `orD n f g`: the orientation of the `D_n` tree (labels of `dynD`) with path edge `(i, i+1)` forward iff
  `f i` and fork edge `(n-3, n-1)` forward iff `g`. Every such orientation is reached from `dynD n` by
  reflections at sinks and sources (`reflTransGen_orD`): each edge is reversed by one flip across a prefix of the
  path or across a leaf (`CKFin.reflTransGen_flipAcross`, a sink/source sweep), so no forest machinery is needed.
* The end point `slide m c 0` of the sliding sequence (`DFamily.lean`) is `orD` relabelled
  (`slide_zero_eq_relabel`), so `dq m c` is mutation equivalent to `dynD (m + 2)` (`dq_mutEquiv_dynD`).
* The quiver of a `D_n` divide whose line crosses the two free tails is the bipartite orientation `dtails n`
  (path vertices alternate node/region; the branch point is the triangle region, the two leaves are nodes), also
  equivalent to `dynD n` (`dtails_mutEquiv_dynD`).
-/

namespace QuiverMutation.FPSTData

open Matrix

/-- Entries of `orD`. -/
def odl (n : ℕ) (f : ℕ → Bool) (g : Bool) (x y : ℕ) : ℤ :=
  if y = x + 1 ∧ y + 2 ≤ n then (if f x then 1 else -1)
  else if x = y + 1 ∧ x + 2 ≤ n then (if f y then -1 else 1)
  else if x + 3 = n ∧ y + 1 = n then (if g then 1 else -1)
  else if y + 3 = n ∧ x + 1 = n then (if g then -1 else 1)
  else 0

/-- An orientation of the `D_n` tree in the labels of `dynD n`. -/
def orD (n : ℕ) (f : ℕ → Bool) (g : Bool) : Mat n := fun i j => odl n f g i j

lemma orD_isSkew (n : ℕ) (f : ℕ → Bool) (g : Bool) (hn : 4 ≤ n) : IsSkew (orD n f g) := fun i j => by
  simp only [orD, odl]; split_ifs <;> omega

lemma orD_true (n : ℕ) (hn : 4 ≤ n) : orD n (fun _ => true) true = dynD n := by
  ext i j; simp only [orD, odl, dynD, adjD]; split_ifs <;> omega

/-- The prefix `{0, …, k}`. -/
def pre (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) ≤ k

/-- The singleton `{x}`. -/
def sing1 (n x : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (i : ℕ) = x

lemma mem_pre (n k : ℕ) (i : Fin n) : i ∈ pre n k ↔ (i : ℕ) ≤ k := by simp [pre]
lemma mem_sing1 (n x : ℕ) (i : Fin n) : i ∈ sing1 n x ↔ (i : ℕ) = x := by simp [sing1]

/-- Changing `f` at `k` only affects the edge `(k, k+1)`. -/
lemma odl_update (n : ℕ) (f : ℕ → Bool) (g : Bool) (k : ℕ) (b : Bool) (x y : ℕ)
    (h : ¬ ((x = k ∧ y = k + 1) ∨ (x = k + 1 ∧ y = k))) :
    odl n (Function.update f k b) g x y = odl n f g x y := by
  unfold odl
  by_cases c1 : y = x + 1 ∧ y + 2 ≤ n
  · rw [if_pos c1, if_pos c1, Function.update_of_ne (by omega)]
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : x = y + 1 ∧ x + 2 ≤ n
    · rw [if_pos c2, if_pos c2, Function.update_of_ne (by omega)]
    · rw [if_neg c2, if_neg c2]

lemma odl_edge (n : ℕ) (f : ℕ → Bool) (g : Bool) (k : ℕ) (hk : k + 3 ≤ n) :
    odl n f g k (k + 1) = (if f k then 1 else -1) ∧ odl n f g (k + 1) k = (if f k then -1 else 1) := by
  unfold odl
  exact ⟨by rw [if_pos ⟨rfl, by omega⟩], by rw [if_neg (by omega), if_pos ⟨rfl, by omega⟩]⟩

/-- Non-adjacent pairs give `0`. -/
lemma odl_zero (n : ℕ) (f : ℕ → Bool) (g : Bool) (x y : ℕ)
    (h : ¬ ((y = x + 1 ∧ y + 2 ≤ n) ∨ (x = y + 1 ∧ x + 2 ≤ n) ∨ (x + 3 = n ∧ y + 1 = n) ∨
      (y + 3 = n ∧ x + 1 = n))) : odl n f g x y = 0 := by
  unfold odl; split_ifs <;> omega

/-- Reversing a path edge `(k, k+1)` with `k + 4 ≤ n` is a flip across the prefix `{0, …, k}`. -/
lemma flip_pre (n : ℕ) (f : ℕ → Bool) (g : Bool) (k : ℕ) (hk : k + 4 ≤ n) :
    CKFin.flipAcross (pre n k) (orD n f g) = orD n (Function.update f k (!f k)) g := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [CKFin.flipAcross, mem_pre, orD]
  obtain ⟨e1, e2⟩ := odl_edge n f g k (by omega)
  obtain ⟨e1', e2'⟩ := odl_edge n (Function.update f k (!f k)) g k (by omega)
  by_cases hb : (i = k ∧ j = k + 1) ∨ (i = k + 1 ∧ j = k)
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg (by omega), e1, e1', Function.update_self]; cases f i <;> simp
    · rw [if_neg (by omega), e2, e2', Function.update_self]; cases f j <;> simp
  · rw [odl_update n f g k _ i j hb]
    by_cases hc : (i ≤ k ↔ j ≤ k)
    · rw [if_pos hc]
    · rw [if_neg hc, odl_zero n f g i j (by omega)]; simp

/-- Reversing the last path edge `(n-3, n-2)` is a flip across the leaf `{n-2}`. -/
lemma flip_last (n : ℕ) (f : ℕ → Bool) (g : Bool) (hn : 4 ≤ n) :
    CKFin.flipAcross (sing1 n (n - 2)) (orD n f g) = orD n (Function.update f (n - 3) (!f (n - 3))) g := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [CKFin.flipAcross, mem_sing1, orD]
  obtain ⟨e1, e2⟩ := odl_edge n f g (n - 3) (by omega)
  obtain ⟨e1', e2'⟩ := odl_edge n (Function.update f (n - 3) (!f (n - 3))) g (n - 3) (by omega)
  have h32 : n - 3 + 1 = n - 2 := by omega
  rw [h32] at e1 e2 e1' e2'
  by_cases hb : (i = n - 3 ∧ j = n - 2) ∨ (i = n - 2 ∧ j = n - 3)
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [if_neg (by omega), e1, e1', Function.update_self]; cases f (n - 3) <;> simp
    · rw [if_neg (by omega), e2, e2', Function.update_self]; cases f (n - 3) <;> simp
  · rw [odl_update n f g (n - 3) _ i j (by omega)]
    by_cases hc : (i = n - 2 ↔ j = n - 2)
    · rw [if_pos hc]
    · rw [if_neg hc, odl_zero n f g i j (by omega)]; simp

/-- Reversing the fork edge `(n-3, n-1)` is a flip across the leaf `{n-1}`. -/
lemma flip_fork (n : ℕ) (f : ℕ → Bool) (g : Bool) (hn : 4 ≤ n) :
    CKFin.flipAcross (sing1 n (n - 1)) (orD n f g) = orD n f (!g) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [CKFin.flipAcross, mem_sing1, orD]
  by_cases hc : (i = n - 1 ↔ j = n - 1)
  · rw [if_pos hc]; unfold odl
    split_ifs <;> first | rfl | omega
  · rw [if_neg hc]; unfold odl
    cases g <;> split_ifs <;> first | rfl | omega | contradiction | simp_all

/-- A flip across `X` is reached by reflections if `X` has no outgoing or no incoming arrows. -/
lemma reach_flip {n : ℕ} {B : Mat n} (hB : IsSkew B) (hA : IsAcyclic B) (X : Finset (Fin n))
    (h : (∀ i ∈ X, ∀ j ∉ X, B i j ≤ 0) ∨ (∀ i ∈ X, ∀ j ∉ X, B j i ≤ 0)) :
    Relation.ReflTransGen ReflStep B (CKFin.flipAcross X B) := by
  rcases h with h | h
  · exact CKFin.reflTransGen_flipAcross hB hA h
  · exact CKFin.reflTransGen_flipAcross' hB hA h

lemma odl_leaf (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Bool) (g : Bool) (j : ℕ) :
    odl n f g (n - 2) j = if j = n - 3 then (if f (n - 3) then -1 else 1) else 0 := by
  unfold odl
  by_cases hj : j = n - 3
  · subst hj
    rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, if_pos rfl]
  · rw [if_neg hj]; split_ifs <;> omega

lemma odl_leaf' (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Bool) (g : Bool) (j : ℕ) :
    odl n f g j (n - 2) = if j = n - 3 then (if f (n - 3) then 1 else -1) else 0 := by
  unfold odl
  by_cases hj : j = n - 3
  · subst hj
    rw [if_pos ⟨by omega, by omega⟩, if_pos rfl]
  · rw [if_neg hj]; split_ifs <;> omega

/-- One edge of an orientation reached from `dynD` can be set to any direction. -/
lemma reach_update (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Bool) (g : Bool) (k : ℕ) (hk : k + 3 ≤ n) (b : Bool)
    (hreach : Relation.ReflTransGen ReflStep (dynD n) (orD n f g)) :
    Relation.ReflTransGen ReflStep (dynD n) (orD n (Function.update f k b) g) := by
  have hs : IsSkew (dynD n) := dynD_isSkew n
  have ha : IsAcyclic (dynD n) := (dynD_upper n).isAcyclic
  obtain ⟨hs', ha'⟩ := CKFin.isAcyclic_of_reflTransGen hs ha hreach
  by_cases hb : b = f k
  · rw [hb, Function.update_eq_self]; exact hreach
  have hb' : b = !f k := by cases b <;> cases h : f k <;> simp_all
  rw [hb']
  by_cases hk4 : k + 4 ≤ n
  · rw [← flip_pre n f g k hk4]
    refine hreach.trans (reach_flip hs' ha' _ ?_)
    cases hfk : f k
    · left; intro i hi j hj
      rw [mem_pre] at hi; rw [mem_pre] at hj
      simp only [orD]
      by_cases hb : (i : ℕ) = k ∧ (j : ℕ) = k + 1
      · rw [hb.1, hb.2, (odl_edge n f g k (by omega)).1, hfk]; simp
      · rw [odl_zero n f g i j (by omega)]
    · right; intro i hi j hj
      rw [mem_pre] at hi; rw [mem_pre] at hj
      simp only [orD]
      by_cases hb : (j : ℕ) = k + 1 ∧ (i : ℕ) = k
      · rw [hb.1, hb.2, (odl_edge n f g k (by omega)).2, hfk]; simp
      · rw [odl_zero n f g j i (by omega)]
  · have hkn : k = n - 3 := by omega
    subst hkn
    rw [← flip_last n f g hn]
    refine hreach.trans (reach_flip hs' ha' _ ?_)
    cases hfk : f (n - 3)
    · right; intro i hi j hj
      rw [mem_sing1] at hi; rw [mem_sing1] at hj
      simp only [orD, hi, odl_leaf' n hn, hfk]; split_ifs <;> first | contradiction | simp
    · left; intro i hi j hj
      rw [mem_sing1] at hi; rw [mem_sing1] at hj
      simp only [orD, hi, odl_leaf n hn, hfk]; split_ifs <;> first | contradiction | simp

lemma orD_congr (n : ℕ) (f f' : ℕ → Bool) (g : Bool) (h : ∀ i, i + 3 ≤ n → f i = f' i) :
    orD n f g = orD n f' g := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [orD, odl]
  by_cases c1 : j = i + 1 ∧ j + 2 ≤ n
  · rw [if_pos c1, if_pos c1, h i (by omega)]
  · rw [if_neg c1, if_neg c1]
    by_cases c2 : i = j + 1 ∧ i + 2 ≤ n
    · rw [if_pos c2, if_pos c2, h j (by omega)]
    · rw [if_neg c2, if_neg c2]

/-- **Every orientation `orD n f g` of the `D_n` tree is reached from `dynD n` by reflections.** -/
theorem reflTransGen_orD (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Bool) (g : Bool) :
    Relation.ReflTransGen ReflStep (dynD n) (orD n f g) := by
  -- set the path edges one at a time
  have key : ∀ k, k ≤ n - 2 →
      Relation.ReflTransGen ReflStep (dynD n) (orD n (fun i => if i < k then f i else true) true) := by
    intro k
    induction k with
    | zero => intro _; simp only [Nat.not_lt_zero, if_false]; rw [orD_true n hn]
    | succ k ih =>
      intro hk
      have h1 := reach_update n hn _ true k (by omega) (f k) (ih (by omega))
      have : Function.update (fun i => if i < k then f i else true) k (f k) =
          (fun i => if i < k + 1 then f i else true) := by
        funext i; simp only [Function.update_apply]; split_ifs <;> first | rfl | (subst_vars; rfl) | omega
      rwa [this] at h1
  have h2 := key (n - 2) le_rfl
  rw [orD_congr n _ f true (fun i hi => by simp only [show i < n - 2 by omega, if_true])] at h2
  cases g
  · have hs := dynD_isSkew n
    have ha : IsAcyclic (dynD n) := (dynD_upper n).isAcyclic
    obtain ⟨hs', ha'⟩ := CKFin.isAcyclic_of_reflTransGen hs ha h2
    rw [← show CKFin.flipAcross (sing1 n (n - 1)) (orD n f true) = orD n f false from flip_fork n f true hn]
    refine h2.trans (reach_flip hs' ha' _ (Or.inl ?_))
    intro i hi j hj
    rw [mem_sing1] at hi; rw [mem_sing1] at hj
    simp only [orD, odl]; split_ifs <;> simp_all <;> omega
  · exact h2

theorem orD_mutEquiv_dynD (n : ℕ) (hn : 4 ≤ n) (f : ℕ → Bool) (g : Bool) :
    MutEquiv (orD n f g) (dynD n) :=
  (ReflEquiv.mutEquiv ⟨1, by rw [relabel_one]; exact reflTransGen_orD n hn f g⟩).symm

/-! ### The tails divide -/

/-- The quiver of a `D_n` divide whose line crosses the two tails at an open end: the bipartite orientation
(nodes → regions) of the `D_n` tree, branch point `n-3` (the triangle region), leaves `n-2`, `n-1` (nodes). -/
def dtails (n : ℕ) : Mat n := orD n (fun i => decide ((i + n) % 2 = 0) && decide (i + 4 ≤ n)) false

theorem dtails_mutEquiv_dynD (n : ℕ) (hn : 4 ≤ n) : MutEquiv (dtails n) (dynD n) :=
  orD_mutEquiv_dynD n hn _ false

/-! ### The end point of the sliding sequence is an orientation of the `D_n` tree -/

/-- The relabelling: far end of the right arm `↦ 0`, …, `R ↦ m - 2 - c`, then chain `R`, chain `L`,
`L = P c ↦ m - 1`, `p ↦ m`, `q ↦ m + 1`. -/
def piD (m c x : ℕ) : ℕ :=
  if x = 0 then m else if x = 1 then m + 1 else if c + 3 ≤ x then m + 1 - x
  else if (x - 2 + c + 1) % 2 = 0 then m - 2 - c + (c + 1 - (x - 2)) / 2 else m - 1 - (c - (x - 2)) / 2

/-- The orientation of `slide m c 0` in `dynD` labels: alternating on the right arm, then linear. -/
def fD (m c : ℕ) : ℕ → Bool := fun i => decide (m - 2 - c ≤ i) || decide ((i + (m - 2 - c)) % 2 = 0)

lemma piD_lt (m c x : ℕ) (hcm : c + 2 ≤ m) (hx : x < m + 2) : piD m c x < m + 2 := by
  unfold piD; split_ifs <;> omega

lemma piD_inj (m c x y : ℕ) (hcm : c + 2 ≤ m) (hx : x < m + 2) (hy : y < m + 2)
    (h : piD m c x = piD m c y) : x = y := by
  unfold piD at h; split_ifs at h <;> omega

lemma piD_cls (m c x : ℕ) (hcm : c + 2 ≤ m) (hx : x < m + 2) :
    (x = 0 ∧ piD m c x = m) ∨ (x = 1 ∧ piD m c x = m + 1) ∨ (c + 3 ≤ x ∧ piD m c x + x = m + 1) ∨
    (2 ≤ x ∧ x ≤ c + 2 ∧ (x + c + 1) % 2 = 0 ∧ 2 * piD m c x + x + c + 1 = 2 * m) ∨
    (2 ≤ x ∧ x ≤ c + 2 ∧ (x + c + 1) % 2 = 1 ∧ 2 * piD m c x + c + 4 = 2 * m + x) := by
  unfold piD; split_ifs <;> omega

lemma lab_cases (x : ℕ) : x = 0 ∨ x = 1 ∨ ∃ x', x = x' + 2 := by
  rcases x with _ | _ | x' <;> simp

set_option maxHeartbeats 8000000 in
lemma slide_zero_entry (m c x y : ℕ) (hcm : c + 2 ≤ m) (hx : x < m + 2) (hy : y < m + 2) :
    sl m c 0 x y = odl (m + 2) (fD m c) true (piD m c x) (piD m c y) := by
  have cx := piD_cls m c x hcm hx
  have cy := piD_cls m c y hcm hy
  generalize piD m c x = a at cx ⊢
  generalize piD m c y = b at cy ⊢
  obtain ⟨w, rfl⟩ : ∃ w, m = c + 2 + w := ⟨m - c - 2, by omega⟩
  have ew : c + 2 + w - 2 - c = w := by omega
  unfold sl consV skipV gs ks odl
  simp only [fD, Bool.or_eq_true, decide_eq_true_eq, ew]
  rcases lab_cases x with rfl | rfl | ⟨x, rfl⟩ <;> rcases lab_cases y with rfl | rfl | ⟨y, rfl⟩ <;>
  simp only [Nat.add_sub_cancel] <;>
  split_ifs <;> first | contradiction | omega

/-- The relabelling as a permutation. -/
noncomputable def piPerm (m c : ℕ) (hcm : c + 2 ≤ m) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (fun i => ⟨piD m c i, piD_lt m c i hcm i.isLt⟩)
    (Finite.injective_iff_bijective.1 fun a b h => by
      apply Fin.ext
      exact piD_inj m c a b hcm a.isLt b.isLt (by simpa using congrArg Fin.val h))

theorem slide_zero_eq_relabel (m c : ℕ) (hcm : c + 2 ≤ m) :
    slide m c 0 = relabel (piPerm m c hcm) (orD (m + 2) (fD m c) true) := by
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [slide, relabel, submatrix_apply, orD, piPerm, Equiv.ofBijective_apply]
  exact slide_zero_entry m c i j hcm hi hj

/-- **Every `D_n` divide quiver whose line cuts a region is mutation equivalent to `dynD n`.** -/
theorem dq_mutEquiv_dynD (m c : ℕ) (hcm : c + 2 ≤ m) : MutEquiv (dq m c) (dynD (m + 2)) :=
  MutEquiv.trans (⟨_, piPerm m c hcm, by rw [mutateSeq_dq m c hcm, slide_zero_eq_relabel m c hcm]⟩ :
    MutEquiv (dq m c) (orD (m + 2) (fD m c) true)) (orD_mutEquiv_dynD (m + 2) (by omega) _ true)

end QuiverMutation.FPSTData
