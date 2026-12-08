import QuiverMutation.COQ.Extras

/-!
# Complete quivers: proper cyclic orderings ([FN, Prop 13.5])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).

* `IsComplete B` [FN, Def 1.4]: any two distinct vertices are joined by at least one arrow.
* `SameCyc o o'`: the linear orders `o`, `o'` are compatible with the same cyclic ordering
  ([FN, Def 2.1]: `o'` is a cyclic shift of `o`).
* **`fn_prop_13_5`** [FN, Prop 13.5]: a complete quiver has at most one proper cyclic ordering, and it
  has one iff it is vortex-free.

Proof of existence (the proof in [FN] is omitted there and attributed to Knuth and Brouwer; we give a
direct one). Fix a vertex `j`. Vortex-freeness makes `Out(j)` and `In(j)` transitive tournaments.
List `j`, then `Out(j)` and then `In(j)`, each of these by increasing in-degree inside the block; every
two-arrow path turns right. Uniqueness: in a complete proper COQ the cyclic order of three vertices
`x, y, z` is determined by the arrows among them (`cycOrd_iff_rel3`).
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- **[FN, Def 1.4]** The quiver is complete: every two distinct vertices are joined by an arrow. -/
def IsComplete (B : Mat n) : Prop := ∀ i j, i ≠ j → B i j ≠ 0

/-- The linear orders `o` and `o'` are compatible with the same cyclic ordering [FN, Def 2.1]. -/
def SameCyc (o o' : Equiv.Perm (Fin n)) : Prop := ∃ p : ℕ, o' = rot^[p] o

lemma cycOrd_rot_iter_iff (o : Equiv.Perm (Fin n)) (p : ℕ) (a b c : Fin n) :
    CycOrd (rot^[p] o) a b c ↔ CycOrd o a b c := by
  induction p with
  | zero => rfl
  | succ p ih => rw [Function.iterate_succ_apply', cycOrd_rot_iff, ih]

lemma cycOrd_rotate {o : Equiv.Perm (Fin n)} {a b c : Fin n} : CycOrd o a b c ↔ CycOrd o b c a := by
  unfold CycOrd; omega

lemma cycOrd_swap {o : Equiv.Perm (Fin n)} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    CycOrd o a b c ↔ ¬ CycOrd o a c b := by
  have h1 := opos_injective' o hab; have h2 := opos_injective' o hbc
  have h3 := opos_injective' o hac
  unfold CycOrd; omega

/-- Two linear orders inducing the same cyclic order on all triples are cyclic shifts of each other. -/
lemma sameCyc_of_cycOrd {o o' : Equiv.Perm (Fin n)}
    (h : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → (CycOrd o x y z ↔ CycOrd o' x y z)) : SameCyc o o' := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  set f := o' ⟨0, hn⟩
  have hf' : opos o' f = 0 := by simp [f, opos]
  set p := opos o f
  have hp : p ≤ n := (opos_lt o f).le
  refine ⟨p, (eq_of_opos_iff fun v w => ?_).symm⟩
  have hr : ∀ u, opos (rot^[p] o) u = if p ≤ opos o u then opos o u - p else opos o u + n - p :=
    fun u => opos_rot_iter o u hp
  have hf : opos (rot^[p] o) f = 0 := by rw [hr]; simp [p]
  have hlt := opos_lt (rot^[p] o)
  have hlt' := opos_lt o'
  by_cases hvw : v = w
  · subst hvw; simp
  by_cases hv : v = f
  · subst hv; rw [hf, hf']
    have := opos_injective' (rot^[p] o) (Ne.symm hvw)
    have := opos_injective' o' (Ne.symm hvw)
    omega
  by_cases hw : w = f
  · subst hw; rw [hf, hf']; omega
  have e1 : opos (rot^[p] o) v < opos (rot^[p] o) w ↔ CycOrd (rot^[p] o) f v w := by
    have := opos_injective' (rot^[p] o) hv; have := opos_injective' (rot^[p] o) hw
    unfold CycOrd; rw [hf]; omega
  have e2 : opos o' v < opos o' w ↔ CycOrd o' f v w := by
    have := opos_injective' o' hv; have := opos_injective' o' hw
    unfold CycOrd; rw [hf']; omega
  rw [e1, e2, cycOrd_rot_iter_iff]
  exact h f v w (Ne.symm hv) hvw (Ne.symm hw)

lemma ne_of_pos' {B : Mat n} (hB : IsSkew B) {v w : Fin n} (h : 0 < B v w) : v ≠ w := by
  rintro rfl; have := hB v v; omega

/-- In a complete quiver, wiggle equivalent orders are proper at the same vertices (all wiggle
equivalences are cyclic shifts). -/
lemma isProperAt_of_wEquiv_complete {B : Mat n} (hB : IsSkew B) (hC : IsComplete B)
    {o o' : Equiv.Perm (Fin n)} (h : WEquiv B o o') {j : Fin n} (hp : IsProperAt B o' j) :
    IsProperAt B o j := fun i k hi hk =>
  (cycOrd_wEquiv hB h hi.ne' hk.ne' (hC i k fun e => by
    subst e; have := hB j i; omega)).2 (hp i k hi hk)

/-- A proper COQ on a complete quiver is proper at every vertex (no wiggles are needed). -/
lemma isProperAt_of_isProperCOQ_complete {B : Mat n} (hB : IsSkew B) (hC : IsComplete B)
    {o : Equiv.Perm (Fin n)} (h : IsProperCOQ B o) (j : Fin n) : IsProperAt B o j := by
  obtain ⟨o', ho', hp⟩ := h j
  exact isProperAt_of_wEquiv_complete hB hC ho' hp

/-- The cyclic order of three vertices of a complete proper COQ, read off from the arrows. -/
def Rel3 (B : Mat n) (x y z : Fin n) : Prop :=
  (0 < B x y ∧ 0 < B z x) ∨ (0 < B x y ∧ 0 < B x z ∧ 0 < B y z) ∨
    (0 < B y x ∧ 0 < B z x ∧ 0 < B y z)

lemma cycOrd_iff_rel3 {B : Mat n} (hB : IsSkew B) (hC : IsComplete B) {o : Equiv.Perm (Fin n)}
    (hp : ∀ j, IsProperAt B o j) {x y z : Fin n} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    CycOrd o x y z ↔ Rel3 B x y z := by
  have cxy := hC x y hxy; have cyz := hC y z hyz; have cxz := hC x z hxz
  have syx := hB x y; have szy := hB y z; have szx := hB x z
  have p1 := opos_injective' o hxy; have p2 := opos_injective' o hyz
  have p3 := opos_injective' o hxz
  unfold Rel3
  rcases lt_or_gt_of_ne cxy with h1 | h1 <;> rcases lt_or_gt_of_ne cxz with h2 | h2 <;>
    rcases lt_or_gt_of_ne cyz with h3 | h3
  all_goals first
    | (have t := hp y z x (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)
    | (have t := hp z y x (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)
    | (have t := hp x y z (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)
    | (have t := hp x z y (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)
    | (have t := hp y x z (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)
    | (have t := hp z x y (by omega) (by omega); unfold CycOrd at t ⊢
       constructor <;> intro h <;> omega)

/-- **[FN, Prop 13.5], first claim**: a complete quiver has at most one proper cyclic ordering. -/
theorem fn_prop_13_5_unique {B : Mat n} (hB : IsSkew B) (hC : IsComplete B) {o o' : Equiv.Perm (Fin n)}
    (h : IsProperCOQ B o) (h' : IsProperCOQ B o') : SameCyc o o' :=
  sameCyc_of_cycOrd fun x y z hxy hyz hxz => by
    rw [cycOrd_iff_rel3 hB hC (isProperAt_of_isProperCOQ_complete hB hC h) hxy hyz hxz,
      cycOrd_iff_rel3 hB hC (isProperAt_of_isProperCOQ_complete hB hC h') hxy hyz hxz]

/-! ### Existence for vortex-free complete quivers -/

section VF

variable {B : Mat n}

lemma vortex_of {a b c d : Fin n} (hB : IsSkew B) (hab : 0 < B a b) (hbc : 0 < B b c) (hca : 0 < B c a)
    (hd : (0 < B d a ∧ 0 < B d b ∧ 0 < B d c) ∨ (0 < B a d ∧ 0 < B b d ∧ 0 < B c d)) :
    ContainsVortex B := by
  refine ⟨a, b, c, d, ?_, ?_, ?_, hab, hbc, hca, hd⟩ <;>
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  all_goals first
    | exact ne_of_pos' hB h1 | exact ne_of_pos' hB h2 | exact ne_of_pos' hB h3
    | exact (ne_of_pos' hB h1).symm | exact (ne_of_pos' hB h2).symm | exact (ne_of_pos' hB h3).symm

lemma pos_of_not_neg (hB : IsSkew B) (hC : IsComplete B) {x y : Fin n} (hxy : x ≠ y)
    (h : ¬ 0 < B y x) : 0 < B x y := by
  have := hC x y hxy; have := hB x y; omega

variable (hB : IsSkew B) (hC : IsComplete B) (hV : ¬ ContainsVortex B)
include hB hC hV

lemma trans_out {j x u v : Fin n} (hx : 0 < B j x) (hu : 0 < B j u) (hv : 0 < B j v)
    (hxu : 0 < B x u) (huv : 0 < B u v) : 0 < B x v := by
  have hxv : x ≠ v := fun e => by rw [e] at hxu; have := hB v u; omega
  refine pos_of_not_neg hB hC hxv fun h => hV ?_
  exact vortex_of hB hxu huv h (Or.inl ⟨hx, hu, hv⟩)

lemma trans_in {j x u v : Fin n} (hx : 0 < B x j) (hu : 0 < B u j) (hv : 0 < B v j)
    (hxu : 0 < B x u) (huv : 0 < B u v) : 0 < B x v := by
  have hxv : x ≠ v := fun e => by rw [e] at hxu; have := hB v u; omega
  refine pos_of_not_neg hB hC hxv fun h => hV ?_
  exact vortex_of hB hxu huv h (Or.inr ⟨hx, hu, hv⟩)

lemma mixed_out {j x y z : Fin n} (hx : 0 < B j x) (hy : 0 < B y j) (hz : 0 < B j z)
    (hxy : 0 < B x y) (hyz : 0 < B y z) : 0 < B z x := by
  have hxz : z ≠ x := fun e => by rw [e] at hyz; have := hB x y; omega
  refine pos_of_not_neg hB hC hxz fun h => hV ?_
  exact vortex_of hB hx hxy hy (Or.inr ⟨hz, h, hyz⟩)

lemma mixed_in {j x y z : Fin n} (hx : 0 < B x j) (hy : 0 < B j y) (hz : 0 < B z j)
    (hxy : 0 < B x y) (hyz : 0 < B y z) : 0 < B z x := by
  have hxz : z ≠ x := fun e => by rw [e] at hyz; have := hB x y; omega
  refine pos_of_not_neg hB hC hxz fun h => hV ?_
  exact vortex_of hB hy hyz hz (Or.inl ⟨hx, hxy, h⟩)

end VF

/-- In-degree of `v` inside `Out(j)`. -/
def outDeg (B : Mat n) (j v : Fin n) : ℕ := (Finset.univ.filter fun u => 0 < B j u ∧ 0 < B u v).card

/-- In-degree of `v` inside `In(j)`. -/
def inDeg (B : Mat n) (j v : Fin n) : ℕ := (Finset.univ.filter fun u => 0 < B u j ∧ 0 < B u v).card

/-- The key of the proper ordering `(j, Out(j), In(j))`. -/
def vfKey (B : Mat n) (j v : Fin n) : ℕ :=
  if v = j then 0 else if 0 < B j v then 1 + outDeg B j v else 2 * n + 2 + inDeg B j v

lemma outDeg_le (B : Mat n) (j v : Fin n) : outDeg B j v ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

section VF2

variable {B : Mat n} (hB : IsSkew B) (hC : IsComplete B) (hV : ¬ ContainsVortex B)
include hB hC hV

lemma outDeg_lt {j u v : Fin n} (hu : 0 < B j u) (hv : 0 < B j v) (huv : 0 < B u v) :
    outDeg B j u < outDeg B j v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, trans_out hB hC hV hx.1 hu hv hx.2 huv⟩
  · have : u ∈ Finset.univ.filter fun x => 0 < B j x ∧ 0 < B x v := by simp [hu, huv]
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have := hB u u; omega

lemma inDeg_lt {j u v : Fin n} (hu : 0 < B u j) (hv : 0 < B v j) (huv : 0 < B u v) :
    inDeg B j u < inDeg B j v := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, trans_in hB hC hV hx.1 hu hv hx.2 huv⟩
  · have : u ∈ Finset.univ.filter fun x => 0 < B x j ∧ 0 < B x v := by simp [hu, huv]
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have := hB u u; omega

lemma vfKey_injective (j : Fin n) : Function.Injective (vfKey B j) := by
  intro u v h
  by_contra huv
  have hu := outDeg_le B j u; have hv := outDeg_le B j v
  unfold vfKey at h
  have cuv := hC u v huv; have suv := hB u v
  by_cases a : u = j <;> by_cases b : v = j
  · exact huv (a.trans b.symm)
  · rw [if_pos a, if_neg b] at h; split_ifs at h <;> omega
  · rw [if_neg a, if_pos b] at h; split_ifs at h <;> omega
  · rw [if_neg a, if_neg b] at h
    split_ifs at h with h1 h2 h2
    · rcases lt_or_gt_of_ne cuv with c | c
      · have := outDeg_lt hB hC hV h2 h1 (by omega); omega
      · have := outDeg_lt hB hC hV h1 h2 c; omega
    · omega
    · omega
    · have h1' : 0 < B u j := pos_of_not_neg hB hC a (by have := hB u j; omega)
      have h2' : 0 < B v j := pos_of_not_neg hB hC b (by have := hB v j; omega)
      rcases lt_or_gt_of_ne cuv with c | c
      · have := inDeg_lt hB hC hV h2' h1' (by omega); omega
      · have := inDeg_lt hB hC hV h1' h2' c; omega

/-- The ordering `(j, Out(j), In(j))` of a complete vortex-free quiver is proper at every vertex. -/
lemma isProperAt_vf (j : Fin n) (y : Fin n) :
    IsProperAt B (ofKey (vfKey B j) (vfKey_injective hB hC hV j)) y := by
  intro x z hxy hyz
  unfold CycOrd
  simp only [opos_ofKey_lt_iff]
  -- facts about the keys
  have K0 : vfKey B j j = 0 := by simp [vfKey]
  have Kout : ∀ v, 0 < B j v → vfKey B j v = 1 + outDeg B j v := fun v hv => by
    have : v ≠ j := (ne_of_pos' hB hv).symm
    simp [vfKey, this, hv]
  have Kin : ∀ v, 0 < B v j → vfKey B j v = 2 * n + 2 + inDeg B j v := fun v hv => by
    have : v ≠ j := ne_of_pos' hB hv
    have : ¬ 0 < B j v := by have := hB v j; omega
    simp [vfKey, *]
  have cls : ∀ v, v ≠ j → 0 < B j v ∨ 0 < B v j := fun v hv => by
    have := hC v j hv; have := hB v j; omega
  have Lout := outDeg_le B j
  have Lin : ∀ v, inDeg B j v ≤ n := fun v => (Finset.card_filter_le _ _).trans (by simp)
  have oo := fun {u v : Fin n} (hu : 0 < B j u) (hv : 0 < B j v) (huv : 0 < B u v) =>
    outDeg_lt hB hC hV hu hv huv
  have ii := fun {u v : Fin n} (hu : 0 < B u j) (hv : 0 < B v j) (huv : 0 < B u v) =>
    inDeg_lt hB hC hV hu hv huv
  have sk := fun a b : Fin n => hB a b
  have := Lout x; have := Lout y; have := Lout z; have := Lin x; have := Lin y; have := Lin z
  by_cases ey : y = j
  · rw [ey] at hxy hyz ⊢
    rw [K0, Kin x hxy, Kout z hyz]; omega
  by_cases ex : x = j
  · rw [ex] at hxy ⊢
    rw [K0, Kout y hxy]
    by_cases ez : z = j
    · rw [ez] at hyz; have := sk j y; omega
    rcases cls z ez with hz | hz
    · rw [Kout z hz]; have := oo hxy hz hyz; omega
    · rw [Kin z hz]; omega
  by_cases ez : z = j
  · rw [ez] at hyz ⊢
    rw [K0, Kin y hyz]
    rcases cls x ex with hx | hx
    · rw [Kout x hx]; omega
    · rw [Kin x hx]; have := ii hx hyz hxy; omega
  rcases cls x ex with hx | hx <;> rcases cls y ey with hy | hy <;> rcases cls z ez with hz | hz
  · rw [Kout x hx, Kout y hy, Kout z hz]; have := oo hx hy hxy; have := oo hy hz hyz; omega
  · rw [Kout x hx, Kout y hy, Kin z hz]; have := oo hx hy hxy; omega
  · rw [Kout x hx, Kin y hy, Kout z hz]
    have := oo hz hx (mixed_out hB hC hV hx hy hz hxy hyz); omega
  · rw [Kout x hx, Kin y hy, Kin z hz]; have := ii hy hz hyz; omega
  · rw [Kin x hx, Kout y hy, Kout z hz]; have := oo hy hz hyz; omega
  · rw [Kin x hx, Kout y hy, Kin z hz]
    have := ii hz hx (mixed_in hB hC hV hx hy hz hxy hyz); omega
  · rw [Kin x hx, Kin y hy, Kout z hz]; have := ii hx hy hxy; omega
  · rw [Kin x hx, Kin y hy, Kin z hz]; have := ii hx hy hxy; have := ii hy hz hyz; omega

end VF2

/-- **[FN, Prop 13.5]** A complete quiver has at most one proper cyclic ordering. For a complete
quiver `Q` the following are equivalent: (P) `Q` has a proper cyclic ordering; (VF) `Q` is
vortex-free. -/
theorem fn_prop_13_5 {B : Mat n} (hB : IsSkew B) (hC : IsComplete B) :
    (∀ o o' : Equiv.Perm (Fin n), IsProperCOQ B o → IsProperCOQ B o' → SameCyc o o') ∧
    ((∃ o, IsProperCOQ B o) ↔ ¬ ContainsVortex B) := by
  refine ⟨fun o o' h h' => fn_prop_13_5_unique hB hC h h', ⟨fun ⟨o, ho⟩ => ?_, fun hV => ?_⟩⟩
  · exact fun hv => fn_cor_13_3 hB hv o ho
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1, fun j => j.elim0⟩
    exact ⟨_, fun y => ⟨_, WEquiv.refl B _, isProperAt_vf hB hC hV ⟨0, hn⟩ y⟩⟩

end QuiverMutation.COQ2
