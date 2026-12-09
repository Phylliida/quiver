import QuiverMutation.FeST.Glue
import QuiverMutation.FeST.MinNonDec

/-!
# [FeST, Prop 4.4] (razval1) via fibre-system gluing (SURF4)

If `b` separates a connected quiver `S` into a connected part `A` (`|A| ≥ 3`) and the rest `D` (`|D| ≥ 2`),
and every `S ∖ u` is block-decomposable, then `S` is block-decomposable (`razval1`).  Proof: `Φ` = a fibre
system of `S ∖ d` (`d` a non-cut vertex of `D ∪ {b}`), `Ψ` = one of `S ∖ a` (`a` a non-cut vertex of `A`
with `A ∖ a` still adjacent to `b`); no triangle crosses (`FibSys.crossing`: a crossing vertex of `A` would
have all its neighbours outside `A ∪ D`, but `A` resp. `A ∖ a` is connected); glue (`GlueData.glue_mat`).
-/

namespace QuiverMutation.FeST

open QuiverMutation Classical

variable {V : Type} [DecidableEq V]

/-- `U` spans a connected full subquiver. -/
def GConn (S : Matrix V V ℤ) (U : Finset V) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ S x y ≠ 0) a b

lemma GConn.add {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) {U : Finset V} (hU : GConn S U) {u w : V}
    (hu : u ∈ U) (huw : S u w ≠ 0) : GConn S (insert w U) := by
  have mono : ∀ a b, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ S x y ≠ 0) a b →
      Relation.ReflTransGen (fun x y => x ∈ insert w U ∧ y ∈ insert w U ∧ S x y ≠ 0) a b := by
    intro a b h
    exact Relation.ReflTransGen.mono (fun x y hxy => ⟨Finset.mem_insert_of_mem hxy.1,
      Finset.mem_insert_of_mem hxy.2.1, hxy.2.2⟩) h
  have hwu : S w u ≠ 0 := by rw [hS]; exact neg_ne_zero.2 huw
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hwu⟩
      (mono _ _ (hU u hu b hb'))
  · exact Relation.ReflTransGen.tail (mono _ _ (hU a ha' u hu))
      ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, huw⟩
  · exact mono _ _ (hU a ha' b hb')

/-- A path inside `U` from a vertex of `W ⊆ U` to a vertex outside `W` leaves `W` along an edge. -/
lemma exists_edge_out_in {S : Matrix V V ℤ} {U W : Finset V} {x y : V}
    (h : Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ S x y ≠ 0) x y) (hx : x ∈ W) (hy : y ∉ W) :
    ∃ u w, u ∈ W ∧ w ∈ U ∧ w ∉ W ∧ S u w ≠ 0 := by
  induction h with
  | refl => exact absurd hx hy
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ W
    · exact ⟨c, d, hc, hcd.2.1, hy, hcd.2.2⟩
    · exact ih hc

lemma exists_gconn_sub {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) {U : Finset V} (hU : GConn S U)
    {r : V} (hr : r ∈ U) : ∀ k, 1 ≤ k → k ≤ U.card → ∃ W ⊆ U, r ∈ W ∧ W.card = k ∧ GConn S W := by
  intro k hk1 hkU
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨{r}, by simpa using hr, Finset.mem_singleton_self r, by simp, ?_⟩
      intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb
      subst ha hb; exact Relation.ReflTransGen.refl
    · obtain ⟨W, hWU, hrW, hWc, hW⟩ := ih hk (by omega)
      obtain ⟨y, hyU, hyW⟩ : ∃ y ∈ U, y ∉ W := by
        by_contra h; push_neg at h
        have := Finset.card_le_card (show U ⊆ W from h); omega
      obtain ⟨u, w, hu, hwU, hwW, huw⟩ := exists_edge_out_in (hU r hr y hyU) hrW hyW
      refine ⟨insert w W, Finset.insert_subset hwU hWU, Finset.mem_insert_of_mem hrW,
        by rw [Finset.card_insert_of_notMem hwW, hWc], hW.add hS hu huw⟩

/-- A connected vertex set with at least two vertices has a non-cut vertex different from any given one. -/
lemma exists_noncut {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) {U : Finset V} (hU : GConn S U)
    (hU2 : 2 ≤ U.card) {r : V} (hr : r ∈ U) : ∃ x ∈ U, x ≠ r ∧ GConn S (U.erase x) := by
  obtain ⟨W, hWU, hrW, hWc, hW⟩ := exists_gconn_sub hS hU hr (U.card - 1) (by omega) (by omega)
  obtain ⟨x, hxU, hxW⟩ : ∃ x ∈ U, x ∉ W := by
    by_contra h; push_neg at h
    have := Finset.card_le_card (show U ⊆ W from h); omega
  have hWe : W = U.erase x := by
    refine Finset.eq_of_subset_of_card_le (fun y hy => Finset.mem_erase.2 ⟨fun h => hxW (h ▸ hy), hWU hy⟩) ?_
    rw [Finset.card_erase_of_mem hxU, hWc]
  exact ⟨x, hxU, fun h => hxW (h ▸ hrW), hWe ▸ hW⟩

/-- In a connected vertex set with at least two vertices, every vertex has a neighbour in the set. -/
lemma GConn.nbr {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v) {U : Finset V} (hU : GConn S U)
    (hU2 : 2 ≤ U.card) {u : V} (hu : u ∈ U) : ∃ x ∈ U, S u x ≠ 0 := by
  obtain ⟨v, hv, hvu⟩ : ∃ v ∈ U, v ≠ u := by
    by_contra h; push_neg at h
    have : U ⊆ {u} := fun v hv => Finset.mem_singleton.2 (h v hv)
    have := Finset.card_le_card this; simp at this; omega
  obtain ⟨u', w, hu', hwU, -, huw⟩ := exists_edge_out_in (W := {u}) (hU u hu v hv)
    (Finset.mem_singleton_self u) (by simpa using hvu)
  rw [Finset.mem_singleton] at hu'
  subst hu'
  exact ⟨w, hwU, huw⟩

/-- A fibre system of `S ∖ d`, pushed forward to `V`. -/
lemma exists_fibSys_off {S : Matrix V V ℤ} [Fintype V] (d : V)
    (h : Decomposable (S.submatrix (Subtype.val : {v // v ≠ d} → V) Subtype.val)) :
    ∃ Φ : FibSys V, (∀ u v, u ≠ d → v ≠ d → Φ.mat u v = S u v) ∧ ∀ j i, d ∉ Φ.F j i := by
  obtain ⟨Φ₀, hΦ₀⟩ := h.exists_fibSys
  let e : {v // v ≠ d} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨Φ₀.map e, fun u v hu hv => ?_, fun j i hd => ?_⟩
  · rw [show S u v = Φ₀.mat ⟨u, hu⟩ ⟨v, hv⟩ from by rw [hΦ₀]; rfl]
    simp only [FibSys.mat, FibSys.map]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    unfold ind01
    have key : ∀ (x : V) (hx : x ≠ d) (s : Finset {v // v ≠ d}), (x ∈ s.map e ↔ (⟨x, hx⟩ : {v // v ≠ d}) ∈ s) := by
      intro x hx s
      constructor
      · intro hm; obtain ⟨y, hy, hye⟩ := Finset.mem_map.1 hm
        have : y = ⟨x, hx⟩ := Subtype.ext hye
        rwa [← this]
      · intro hm; exact Finset.mem_map.2 ⟨_, hm, rfl⟩
    simp only [key u hu, key v hv]
  · obtain ⟨y, -, hye⟩ := Finset.mem_map.1 hd
    exact y.2 hye

lemma FibSys.exists_tri_of_ne (Φ : FibSys V) {x y : V} (h : Φ.mat x y ≠ 0) :
    ∃ j i i', x ∈ Φ.F j i ∧ y ∈ Φ.F j i' := by
  rcases lt_or_gt_of_ne h with h' | h'
  · obtain ⟨j, i, hy, hx⟩ := Φ.exists_prev h'; exact ⟨j, i + 1, i, hx, hy⟩
  · obtain ⟨j, i, hx, hy⟩ := Φ.exists_next h'; exact ⟨j, i, i + 1, hx, hy⟩

lemma FibSys.contrib_self (Φ : FibSys V) (s : Φ.J) (x : V) : Φ.contrib s x x = 0 := by
  unfold FibSys.contrib
  refine Finset.sum_eq_zero fun i _ => ?_
  ring

/-- `c` lies in at most one triangle meeting `P`, in a singleton fibre, if it also lies in a triangle `t`
which does not meet... (any triangle not of that kind). -/
lemma FibSys.one_side (Φ : FibSys V) {P : V → Prop} {c : V} {t : Φ.J} {k : Fin 3} (hct : c ∈ Φ.F t k)
    (ht : ¬ Φ.Meets P t) :
    ∀ j j' i i', Φ.Meets P j → Φ.Meets P j' → c ∈ Φ.F j i → c ∈ Φ.F j' i' → j = j' ∧ (Φ.F j i).card = 1 := by
  intro j j' i i' hj hj' hc hc'
  have hjt : j ≠ t := fun h => ht (h ▸ hj)
  have hj't : j' ≠ t := fun h => ht (h ▸ hj')
  refine ⟨?_, Φ.single j t i k c hjt hc hct⟩
  by_contra hjj
  exact Φ.three j j' t i i' k c hjj hjt hj't hc hc' hct

/-- **[FeST, Prop 4.4]** (razval1): a cut vertex `b` separating a connected part `A` with `|A| ≥ 3` from the rest
`D` with `|D| ≥ 2` (`D ∪ {b}` connected), in a quiver all of whose vertex-deleted subquivers are block-decomposable,
makes the quiver block-decomposable. -/
theorem razval1 [Fintype V] {S : Matrix V V ℤ} (hS : ∀ u v, S v u = -S u v)
    (hmin : ∀ u, Decomposable (S.submatrix (Subtype.val : {v // v ≠ u} → V) Subtype.val))
    (b : V) (A D : Finset V) (hbA : b ∉ A) (hbD : b ∉ D) (hAD : Disjoint A D)
    (hcover : ∀ v, v ≠ b → v ∈ A ∨ v ∈ D) (hsep : ∀ x y, x ∈ A → y ∈ D → S x y = 0)
    (hA3 : 3 ≤ A.card) (hD2 : 2 ≤ D.card) (hAc : GConn S A) (hDc : GConn S (insert b D))
    (hbA' : ∃ x ∈ A, S b x ≠ 0) : Decomposable S := by
  have diag : ∀ x, S x x = 0 := fun x => by have := hS x x; omega
  have hdisj : ∀ x, x ∈ A → x ∉ D := fun x hx hxD => Finset.disjoint_left.1 hAD hx hxD
  -- the vertex `d`
  have hcardD : 2 ≤ (insert b D).card := by rw [Finset.card_insert_of_notMem hbD]; omega
  obtain ⟨d, hdbD, hdb, hDd⟩ := exists_noncut hS hDc hcardD (Finset.mem_insert_self b D)
  have hdD : d ∈ D := by rcases Finset.mem_insert.1 hdbD with h | h; exact absurd h hdb; exact h
  -- the vertex `a`
  obtain ⟨x0, hx0A, hbx0⟩ := hbA'
  obtain ⟨a, haA, hax0, hAa⟩ := exists_noncut hS hAc (by omega) hx0A
  -- fibre systems of `S ∖ d` and `S ∖ a`
  obtain ⟨Φ, hΦ, hΦd⟩ := exists_fibSys_off d (hmin d)
  obtain ⟨Ψ, hΨ, hΨa⟩ := exists_fibSys_off a (hmin a)
  have hΦAD : ∀ x y, x ∈ A → y ∈ D → Φ.mat x y = 0 := by
    intro x y hx hy
    by_cases hyd : y = d
    · subst hyd; rw [FibSys.mat_eq_sum]
      exact Finset.sum_eq_zero fun j _ => Φ.contrib_of_not_mem' (hΦd j) x
    · rw [hΦ x y (fun h => hdisj x hx (h ▸ hdD)) hyd]; exact hsep x y hx hy
  have hΨAD : ∀ x y, x ∈ A → y ∈ D → Ψ.mat x y = 0 := by
    intro x y hx hy
    by_cases hxa : x = a
    · subst hxa; rw [FibSys.mat_eq_sum]
      exact Finset.sum_eq_zero fun j _ => Ψ.contrib_of_not_mem (hΨa j) y
    · rw [hΨ x y hxa (fun h => hdisj a haA (h ▸ hy))]; exact hsep x y hx hy
  have X1 : ∀ j, Φ.Meets (· ∈ A) j → ¬ Φ.Meets (· ∈ D) j := by
    rintro j ⟨i, u, hu, huA⟩ ⟨i', w, hw, hwD⟩
    have hcr := (Φ.crossing (· ∈ A) (· ∈ D) hΦAD hdisj hu hw huA hwD).1
    obtain ⟨x, hxA, hux⟩ := hAc.nbr hS (by omega) huA
    have hud : u ≠ d := fun h => hdisj u huA (h ▸ hdD)
    have hxd : x ≠ d := fun h => hdisj x hxA (h ▸ hdD)
    exact (hcr x (by rw [hΦ u x hud hxd]; exact hux)).1 hxA
  have X2 : ∀ j, Ψ.Meets (· ∈ D) j → ¬ Ψ.Meets (· ∈ A) j := by
    rintro j ⟨i', w, hw, hwD⟩ ⟨i, u, hu, huA⟩
    have hcr := (Ψ.crossing (· ∈ A) (· ∈ D) hΨAD hdisj hu hw huA hwD).1
    have hua : u ≠ a := fun h => hΨa j i (h ▸ hu)
    have hcard : 2 ≤ (A.erase a).card := by rw [Finset.card_erase_of_mem haA]; omega
    obtain ⟨x, hxA, hux⟩ := hAa.nbr hS hcard (Finset.mem_erase.2 ⟨hua, huA⟩)
    have hxa : x ≠ a := (Finset.mem_erase.1 hxA).1
    exact (hcr x (by rw [hΨ u x hua hxa]; exact hux)).1 (Finset.mem_erase.1 hxA).2
  have isb : ∀ c, c ∉ A → c ∉ D → c = b := by
    intro c hcA hcD; by_contra h; rcases hcover c h with h' | h'; exact hcA h'; exact hcD h'
  let G : GlueData V :=
    { A := (· ∈ A), D := (· ∈ D), Φ := Φ, Ψ := Ψ, disjAD := hdisj, X1 := X1, X2 := X2
      C1Φ := by
        intro c hcA hcD
        have hcb := isb c hcA hcD
        subst hcb
        have hcard : 2 ≤ ((insert c D).erase d).card := by
          rw [Finset.card_erase_of_mem hdbD, Finset.card_insert_of_notMem hbD]; omega
        obtain ⟨x, hx, hbx⟩ := hDd.nbr hS hcard (Finset.mem_erase.2 ⟨Ne.symm hdb, Finset.mem_insert_self _ _⟩)
        have hxd : x ≠ d := (Finset.mem_erase.1 hx).1
        have hxb : x ≠ c := fun h => hbx (h ▸ diag c)
        have hxD : x ∈ D := by
          rcases Finset.mem_insert.1 (Finset.mem_erase.1 hx).2 with h | h; exact absurd h hxb; exact h
        obtain ⟨t, k, k', hct, hxt⟩ := Φ.exists_tri_of_ne (by rw [hΦ c x (Ne.symm hdb) hxd]; exact hbx)
        have ht : ¬ Φ.Meets (· ∈ A) t := fun h => X1 t h ⟨k', x, hxt, hxD⟩
        exact Φ.one_side hct ht
      C1Ψ := by
        intro c hcA hcD
        have hcb := isb c hcA hcD
        subst hcb
        have hca : c ≠ a := fun h => hbA (h ▸ haA)
        obtain ⟨t, k, k', hct, hxt⟩ := Ψ.exists_tri_of_ne (by rw [hΨ c x0 hca (Ne.symm hax0)]; exact hbx0)
        have ht : ¬ Ψ.Meets (· ∈ D) t := fun h => X2 t h ⟨k', x0, hxt, hx0A⟩
        exact Ψ.one_side hct ht }
  have hm : G.sys.mat = S := by
    refine G.glue_mat S hS haA hdD hsep hΦ hΦd hΨ hΨa ?_
    intro c c' hcA hcD hc'A hc'D
    have h1 := isb c hcA hcD; have h2 := isb c' hc'A hc'D
    subst h1 h2
    simp only [GlueData.sideΦ, GlueData.sideΨ, FibSys.contrib_self, Finset.sum_const_zero, add_zero]
    exact diag _
  rw [← hm]; exact FibSys.decomposable _

end QuiverMutation.FeST
