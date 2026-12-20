import QuiverMutation.TLPRank4.Width

/-!
# Triangle inequalities for the frozen-pair table (TLP3, part of M3)

[P10-PROOF, "Triangle inequalities and extension across one mutation", Lemma:
`C_ij ≤ C_ik + C_kj`]. In terms of the frozen-pair intervals `A(i,j) = Allowed B g i j`
(`= [-C_ji, C_ij]`), the triangle inequalities on a triple say (`Tri B g i j k`): for every
`δ ∈ A(i,j)` there is `y ∈ A(k,j)` with `y - δ ∈ A(k,i)` (heights `p_j = 0`, `p_i = δ`, `p_k = y`).

* `allowed_of_cut`: vertices separated by a cut (no arrows across) have no tests at all.
* `allowed_adj_iff`: for adjacent vertices, the exact edge interval (width lemma).
* `allowed_common`: for vertices with a common neighbour `c`, `D = cost(u,c) - cost(v,c)` lies in
  `A(u,v) ⊆ [D-1, D+1]`.
* `tri_common`: a triple containing a common neighbour of the other two satisfies all six
  instances (the source's "common neighbor within the triple" case).
* `tri_cut`: a triple with a separated pair.
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Separated vertices -/

/-- No arrow joins `S` to its complement. -/
def IsCut (B : Mat n) (S : Fin n → Prop) : Prop := ∀ x y, S x → ¬ S y → B x y = 0

lemma IsCut.mutate {B : Mat n} {S : Fin n → Prop} (h : IsCut B S) (k : Fin n) :
    IsCut (mutate k B) S := by
  intro x y hx hy
  unfold QuiverMutation.mutate
  split_ifs with h1
  · rcases h1 with rfl | rfl
    · rw [h x y hx hy, neg_zero]
    · rw [h x y hx hy, neg_zero]
  · rw [h x y hx hy]
    by_cases hk : S k
    · rw [h k y hk hy]; simp [pos]
    · have : B x k = 0 := h x k hx hk
      rw [this]; simp [pos]

lemma IsCut.mutateSeq {B : Mat n} {S : Fin n → Prop} (h : IsCut B S) :
    ∀ ks : List (Fin n), IsCut (QuiverMutation.mutateSeq ks B) S
  | [] => h
  | k :: ks => IsCut.mutateSeq (h.mutate k) ks

lemma IsCut.compl {B : Mat n} (hB : IsSkew B) {S : Fin n → Prop} (h : IsCut B S) :
    IsCut B (fun x => ¬ S x) := fun x y hx hy => by
  have := h y x (not_not.1 hy) hx; rw [hB y x, this, neg_zero]

/-- **Separated vertices have no frozen-pair tests.** -/
lemma allowed_of_cut {B : Mat n} (hB : IsSkew B) {S : Fin n → Prop} (hS : IsCut B S)
    {g : Fin n → Fin n → ℤ} {u w : Fin n} (hu : S u) (hw : ¬ S w) (δ : ℤ) :
    Allowed B g u w δ := by
  intro ws _
  have hM := hS.mutateSeq ws
  have hsk := mutateSeq_isSkew ws hB
  set M := QuiverMutation.mutateSeq ws B
  have z1 : M u w = 0 := hM u w hu hw
  have z2 : M w u = 0 := by rw [hsk u w, z1, neg_zero]
  refine ⟨fun h => by omega, fun h => by omega, fun v _ _ => ?_⟩
  by_cases hv : S v
  · have a : M v w = 0 := hM v w hv hw
    have b : M w v = 0 := by rw [hsk v w, a, neg_zero]
    exact ⟨fun _ h => by omega, fun h _ => by omega, fun _ h => by omega⟩
  · have a : M u v = 0 := hM u v hu hv
    have b : M v u = 0 := by rw [hsk u v, a, neg_zero]
    exact ⟨fun h _ => by omega, fun _ h => by omega, fun h _ => by omega⟩

/-! ### Agreement on arrows and gauges -/

lemma Allowed_congr {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    {i j : Fin n} {δ : ℤ} : Allowed B g i j δ ↔ Allowed B g' i j δ := by
  unfold Allowed
  refine forall_congr' fun w => imp_congr_right fun _ => ?_
  exact (h.ftrans w hB).ptest_iff (mutateSeq_isSkew w hB)

/-- Two references of the totally proper class differ by a coboundary. -/
lemma IsRef.gauge {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (hg : IsRef B g)
    (hg' : IsRef B g') : ∃ q : Fin n → ℤ, EqOnArr B g (TLP.cob g' q) := by
  obtain ⟨o₁, p₁, hT₁, hd₁⟩ := hg
  obtain ⟨o₂, p₂, hT₂, hd₂⟩ := hg'
  obtain ⟨q, hq⟩ := exists_isHeight hB (fn_thm_14_3 hB hT₂ hT₁)
  refine ⟨p₂ + q - p₁, fun i j hij => ?_⟩
  have e1 : cutDeg o₁ i j = g i j + p₁ j - p₁ i := hd₁ i j hij
  have e2 : cutDeg o₂ i j = g' i j + p₂ j - p₂ i := hd₂ i j hij
  have e3 : cutDeg o₁ i j = cutDeg o₂ i j + q j - q i := hq i j hij
  simp only [TLP.cob, Pi.sub_apply, Pi.add_apply]
  linarith

/-! ### Exact intervals -/

/-- **Adjacent vertices: the exact edge interval**, in cost form: `p_c - p_u` ranges over
`[-cost(u,c), 1 - cost(u,c)]`. -/
lemma allowed_adj_iff {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {u c : Fin n} (h : B u c ≠ 0)
    (y : ℤ) : Allowed B g c u y ↔ -cost B g u c ≤ y ∧ y ≤ 1 - cost B g u c := by
  have s := hB u c
  unfold cost
  rcases lt_or_gt_of_ne h with a | a
  · have a' : 0 < B c u := by omega
    rw [allowed_edge_iff hB hMA hg hn a', if_neg (by omega)]
    constructor <;> intro h <;> omega
  · rw [Allowed_symm, allowed_edge_iff hB hMA hg hn a, if_pos a]
    constructor <;> intro h <;> omega

/-- **A common neighbour** `c` of `u, v`: `D = cost(u,c) - cost(v,c)` is allowed, and every allowed
value is within one of `D`. -/
lemma allowed_common {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {u v c : Fin n} (huv : u ≠ v)
    (hcu : c ≠ u) (hcv : c ≠ v) (hu : B u c ≠ 0) (hv : B v c ≠ 0) :
    Allowed B g u v (cost B g u c - cost B g v c) ∧
      ∀ δ, Allowed B g u v δ → cost B g u c - cost B g v c - 1 ≤ δ ∧
        δ ≤ cost B g u c - cost B g v c + 1 := by
  have bnd : ∀ δ, Allowed B g u v δ → cost B g u c - cost B g v c - 1 ≤ δ ∧
      δ ≤ cost B g u c - cost B g v c + 1 := fun δ hA => by
    have := ((hA.ptest).2.2 c hcu hcv).2.2 hu (by have := hB v c; omega)
    omega
  refine ⟨?_, bnd⟩
  obtain ⟨m, h1, h2⟩ := width hB hMA hg hn huv
  have b1 := bnd _ h1; have b2 := bnd _ h2
  rcases (show cost B g u c - cost B g v c = m ∨ cost B g u c - cost B g v c = m + 1 by omega)
    with e | e <;> rw [e]
  · exact h1
  · exact h2

/-! ### The triangle property -/

/-- **The triangle inequalities on an ordered triple** in interval form. -/
def Tri (B : Mat n) (g : Fin n → Fin n → ℤ) (i j k : Fin n) : Prop :=
  ∀ δ, Allowed B g i j δ → ∃ y, Allowed B g k j y ∧ Allowed B g k i (y - δ)

lemma Tri.shift {B : Mat n} {g : Fin n → Fin n → ℤ} {i j k : Fin n} (h : Tri B g i j k)
    (q : Fin n → ℤ) : Tri B (TLP.cob g q) i j k := by
  intro δ hδ
  rw [Allowed_cob] at hδ
  obtain ⟨y, h1, h2⟩ := h _ hδ
  refine ⟨y - (q k - q j), ?_, ?_⟩
  · rw [Allowed_cob]; convert h1 using 1; ring
  · rw [Allowed_cob]; convert h2 using 1; ring

lemma Tri.congr {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (h : EqOnArr B g g')
    {i j k : Fin n} (ht : Tri B g i j k) : Tri B g' i j k := by
  intro δ hδ
  rw [← Allowed_congr hB h] at hδ
  obtain ⟨y, h1, h2⟩ := ht δ hδ
  exact ⟨y, (Allowed_congr hB h).1 h1, (Allowed_congr hB h).1 h2⟩

/-- Transfer the triangle property between two references of the totally proper class. -/
lemma Tri.transfer {B : Mat n} (hB : IsSkew B) {g g' : Fin n → Fin n → ℤ} (hg : IsRef B g)
    (hg' : IsRef B g') {i j k : Fin n} (ht : Tri B g' i j k) : Tri B g i j k := by
  obtain ⟨q, hq⟩ := hg.gauge hB hg'
  exact (ht.shift q).congr hB hq.symm

section Common

variable {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
  (hg : IsRef B g) (hn : n ≤ 4) {u v c : Fin n} (huv : u ≠ v) (hcu : c ≠ u) (hcv : c ≠ v)
  (hu : B u c ≠ 0) (hv : B v c ≠ 0)
include hB hMA hg hn huv hcu hcv hu hv

lemma tri_common_half : Tri B g u v c ∧ Tri B g c v u ∧ Tri B g v c u := by
  have Eu := allowed_adj_iff hB hMA hg hn hu
  have Ev := allowed_adj_iff hB hMA hg hn hv
  obtain ⟨hD, hbnd⟩ := allowed_common hB hMA hg hn huv hcu hcv hu hv
  set cu := cost B g u c
  set cv := cost B g v c
  refine ⟨fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_⟩
  · have b := hbnd δ hδ
    refine ⟨if -cv ≤ δ - cu then δ - cu else -cv, (Ev _).2 ?_, (Eu _).2 ?_⟩ <;> split_ifs <;> omega
  · have b := (Ev δ).1 hδ
    refine ⟨cu - cv, hD, ?_⟩
    rw [Allowed_symm, Eu]; omega
  · have b := (Ev (-δ)).1 (Allowed_symm.1 hδ)
    refine ⟨cu - cv + δ, ?_, by convert hD using 1; ring⟩
    rw [Allowed_symm, Eu]; omega

/-- **A triple containing a common neighbour of the other two satisfies all six instances**
[P10-PROOF, Lemma, "a triple having a common neighbor within the triple"]. -/
theorem tri_common : Tri B g u v c ∧ Tri B g c v u ∧ Tri B g v c u ∧
    Tri B g v u c ∧ Tri B g c u v ∧ Tri B g u c v := by
  obtain ⟨a1, a2, a3⟩ := tri_common_half hB hMA hg hn huv hcu hcv hu hv
  obtain ⟨b1, b2, b3⟩ := tri_common_half hB hMA hg hn huv.symm hcv hcu hv hu
  exact ⟨a1, a2, a3, b1, b2, b3⟩

end Common

/-- **A triple with a separated pair** satisfies the triangle property. -/
theorem tri_cut {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B) (hMA : MutationAcyclic B)
    (hg : IsRef B g) (hn : n ≤ 4) {S : Fin n → Prop} (hS : IsCut B S) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hsep : ¬ (S k ↔ S i) ∨ ¬ (S k ↔ S j)) :
    Tri B g i j k := by
  have sep : ∀ {a b : Fin n}, ¬ (S a ↔ S b) → ∀ δ, Allowed B g a b δ := by
    intro a b h δ
    by_cases ha : S a
    · exact allowed_of_cut hB hS ha (fun hb => h ⟨fun _ => hb, fun _ => ha⟩) δ
    · have hb : S b := by
        by_contra hb; exact h ⟨fun h' => absurd h' ha, fun h' => absurd h' hb⟩
      exact allowed_of_cut hB (hS.compl hB) ha (not_not.2 hb) δ
  intro δ _
  rcases hsep with h | h
  · obtain ⟨m, hm, -⟩ := width hB hMA hg hn hjk.symm
    exact ⟨m, hm, sep h _⟩
  · obtain ⟨m, hm, -⟩ := width hB hMA hg hn hik.symm
    exact ⟨m + δ, sep h _, by simpa using hm⟩

/-- All six instances of the triangle property on a triple. -/
def Tri6 (B : Mat n) (g : Fin n → Fin n → ℤ) (x y z : Fin n) : Prop :=
  Tri B g x y z ∧ Tri B g y x z ∧ Tri B g x z y ∧ Tri B g z x y ∧ Tri B g y z x ∧ Tri B g z y x

lemma Tri6.perm {B : Mat n} {g : Fin n → Fin n → ℤ} {x y z : Fin n} (h : Tri6 B g x y z) :
    Tri6 B g y x z ∧ Tri6 B g x z y := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  exact ⟨⟨b, a, e, f, c, d⟩, ⟨c, d, a, b, f, e⟩⟩

/-- **An abstract pattern** of exact intervals: `A(x,y) = [b-1, b]`, `A(y,z) = [L, L+1]`, and
`L + b ∈ A(x,z) ⊆ [L+b-1, L+b+1]` give all six instances. -/
theorem tri_pattern {B : Mat n} {g : Fin n → Fin n → ℤ} {x y z : Fin n} {b L : ℤ}
    (hxy : ∀ δ, Allowed B g x y δ ↔ b - 1 ≤ δ ∧ δ ≤ b)
    (hyz : ∀ δ, Allowed B g y z δ ↔ L ≤ δ ∧ δ ≤ L + 1)
    (hxz1 : Allowed B g x z (L + b))
    (hxz2 : ∀ δ, Allowed B g x z δ → L + b - 1 ≤ δ ∧ δ ≤ L + b + 1) : Tri6 B g x y z := by
  have syx : ∀ δ, Allowed B g y x δ ↔ -b ≤ δ ∧ δ ≤ 1 - b := fun δ => by
    rw [Allowed_symm, hxy]; constructor <;> intro h <;> omega
  have szy : ∀ δ, Allowed B g z y δ ↔ -L - 1 ≤ δ ∧ δ ≤ -L := fun δ => by
    rw [Allowed_symm, hyz]; constructor <;> intro h <;> omega
  have szx1 : Allowed B g z x (-(L + b)) := Allowed_symm.1 hxz1
  have szx2 : ∀ δ, Allowed B g z x δ → -L - b - 1 ≤ δ ∧ δ ≤ -L - b + 1 := fun δ h => by
    have := hxz2 _ (Allowed_symm.1 h); omega
  refine ⟨fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_, fun δ hδ => ?_,
    fun δ hδ => ?_⟩
  · have := (hxy δ).1 hδ
    exact ⟨δ - (L + b), (szy _).2 (by omega), by convert szx1 using 1; ring⟩
  · have := (syx δ).1 hδ
    exact ⟨-(L + b), szx1, (szy _).2 (by omega)⟩
  · have := hxz2 δ hδ
    refine ⟨if L ≤ δ - b then δ - b else L, (hyz _).2 ?_, (syx _).2 ?_⟩ <;> split_ifs <;> omega
  · have := szx2 δ hδ
    refine ⟨if -b ≤ δ + L then δ + L else -b, (syx _).2 ?_, (hyz _).2 ?_⟩ <;> split_ifs <;> omega
  · have := (hyz δ).1 hδ
    exact ⟨L + b, hxz1, (hxy _).2 (by omega)⟩
  · have := (szy δ).1 hδ
    exact ⟨δ + (L + b), (hxy _).2 (by omega), by convert hxz1 using 1; ring⟩

/-- **A directed triangle with a pendant vertex** [P10-PROOF, Lemma, cyclic case: "two vertices of a
directed triangle and the pendant vertex of a triangle with one leaf"]: the triple formed by the
leaf and the two triangle vertices away from it satisfies all six instances. -/
theorem tri_dirtri_leaf {B : Mat n} {g : Fin n → Fin n → ℤ} (hB : IsSkew B)
    (hMA : MutationAcyclic B) (hg : IsRef B g) (hn : n ≤ 4) {h i j l : Fin n}
    (hhi : 0 < B h i) (hij : 0 < B i j) (hjh : 0 < B j h) (hl : B l h ≠ 0) (hli : B l i = 0)
    (hlj : B l j = 0) (hlh' : l ≠ h) (hli' : l ≠ i) (hlj' : l ≠ j) : Tri6 B g i j l := by
  have hw := hg.tri_fwd hB hhi hij hjh
  have nhi := ne_of_pos hB hhi; have nij := ne_of_pos hB hij; have njh := ne_of_pos hB hjh
  have slh := hB l h
  rcases lt_or_gt_of_ne hl with c | c
  · -- `h → l`
    have c' : 0 < B h l := by omega
    refine tri_pattern (b := g i j) (L := g j h + g h l - 1)
      (fun δ => allowed_edge_iff hB hMA hg hn hij δ)
      (fun δ => by rw [allowed_dir_iff hB hMA hg hn hjh c']; constructor <;> intro h <;> omega)
      ?_ ?_
    · have := (allowed_common hB hMA hg hn (u := i) (v := l) (c := h) hli'.symm nhi hlh'.symm
        (by have := hB i h; omega) hl).1
      convert this using 1
      unfold cost; rw [if_neg (by have := hB i h; omega), if_neg (by omega)]; omega
    · intro δ hδ
      have := (allowed_common hB hMA hg hn (u := i) (v := l) (c := h) hli'.symm nhi hlh'.symm
        (by have := hB i h; omega) hl).2 δ hδ
      unfold cost at this; rw [if_neg (by have := hB i h; omega), if_neg (by omega)] at this
      omega
  · -- `l → h`
    have t := tri_pattern (B := B) (g := g) (x := l) (y := i) (z := j) (b := g l h + g h i)
      (L := g i j - 1)
      (fun δ => allowed_dir_iff hB hMA hg hn c hhi δ)
      (fun δ => by rw [allowed_edge_iff hB hMA hg hn hij]; constructor <;> intro h <;> omega)
      ?_ ?_
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := t
      exact ⟨a5, a6, a2, a1, a4, a3⟩
    · have := (allowed_common hB hMA hg hn (u := l) (v := j) (c := h) hlj' hlh'.symm njh.symm hl
        (by have := hB j h; omega)).1
      convert this using 1
      unfold cost; rw [if_pos c, if_pos hjh]; omega
    · intro δ hδ
      have := (allowed_common hB hMA hg hn (u := l) (v := j) (c := h) hlj' hlh'.symm njh.symm hl
        (by have := hB j h; omega)).2 δ hδ
      unfold cost at this; rw [if_pos c, if_pos hjh] at this
      omega

end QuiverMutation.TLP
