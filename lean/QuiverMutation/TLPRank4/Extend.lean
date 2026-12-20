import QuiverMutation.TLPRank4.TriAll

/-!
# Extension across one mutation (TLP3, part of M3)

[P10-PROOF, "Triangle inequalities and extension across one mutation", proof of the theorem]:
if an order passes all frozen-pair tests, then for every vertex `k` some proper mutation at `k`
leads to an order passing all frozen-pair tests of `μ_k B`.

With `g` the degrees of the order and `g' = fstep B k g` the plus-gauge reference of `μ_k B`, the
pairs avoiding `k` keep `0` (covariance), and the new height `y` of `k` must lie in `{0, 1}` and in
every interval `A'(k,i)`. These are convex and pairwise intersecting (`tri_all` for the pairs,
`meets01` for `[0,1]`), so a one-dimensional Helly argument (`helly`) gives `y`.

`meets01`: an adjacent `i` has the edge interval, containing `g_ki` or `1 - g_ik`; otherwise an
element `≥ 0` comes from an out-neighbour of `k` (`Tri`) or, if `k` has none, from `sink_ge`, and an
element `≤ 1` from an in-neighbour or `source_le` [P10-PROOF: "For a source choose reference degrees
zero …", "For a sink reverse the arrows"].
-/

namespace QuiverMutation.TLP

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-! ### Helly's theorem on the integers -/

/-- Order-convex predicates on `ℤ`. -/
def OrdConvex (S : ℤ → Prop) : Prop := ∀ a b c, S a → S c → a ≤ b → b ≤ c → S b

lemma OrdConvex.inter {S T : ℤ → Prop} (hS : OrdConvex S) (hT : OrdConvex T) :
    OrdConvex (fun y => S y ∧ T y) := fun a b c ha hc h1 h2 =>
  ⟨hS a b c ha.1 hc.1 h1 h2, hT a b c ha.2 hc.2 h1 h2⟩

/-- Three pairwise intersecting convex sets meet (the median). -/
lemma helly3 {S T U : ℤ → Prop} (hS : OrdConvex S) (hT : OrdConvex T) (hU : OrdConvex U)
    {a b c : ℤ} (ha : S a ∧ T a) (hb : S b ∧ U b) (hc : T c ∧ U c) : ∃ y, S y ∧ T y ∧ U y := by
  refine ⟨max (min a b) (min (max a b) c), ?_, ?_, ?_⟩
  · rcases le_total a b with h | h
    · exact hS _ _ _ ha.1 hb.1 (by omega) (by omega)
    · exact hS _ _ _ hb.1 ha.1 (by omega) (by omega)
  · rcases le_total a c with h | h
    · exact hT _ _ _ ha.2 hc.1 (by omega) (by omega)
    · exact hT _ _ _ hc.1 ha.2 (by omega) (by omega)
  · rcases le_total b c with h | h
    · exact hU _ _ _ hb.2 hc.2 (by omega) (by omega)
    · exact hU _ _ _ hc.2 hb.2 (by omega) (by omega)

/-- **Helly's theorem for convex subsets of `ℤ`** (finite families). -/
theorem helly {ι : Type*} (s : Finset ι) : ∀ (F : ι → ℤ → Prop), (∀ i, OrdConvex (F i)) →
    (∀ i ∈ s, ∀ j ∈ s, ∃ y, F i y ∧ F j y) → ∃ y, ∀ i ∈ s, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro F _ _; exact ⟨0, by simp⟩
  | insert a t hat ih =>
    intro F hc hp
    by_cases ht : t = ∅
    · subst ht
      obtain ⟨y, hy, -⟩ := hp a (by simp) a (by simp)
      exact ⟨y, by simpa using hy⟩
    obtain ⟨i0, hi0⟩ := Finset.nonempty_iff_ne_empty.2 ht
    obtain ⟨y, hy⟩ := ih (fun i y => F i y ∧ F a y) (fun i => (hc i).inter (hc a))
      (fun i hi j hj => by
        obtain ⟨c, hc1, hc2⟩ := hp i (by simp [hi]) j (by simp [hj])
        obtain ⟨b, hb1, hb2⟩ := hp i (by simp [hi]) a (by simp)
        obtain ⟨d, hd1, hd2⟩ := hp j (by simp [hj]) a (by simp)
        obtain ⟨y, h1, h2, h3⟩ := helly3 (hc i) (hc j) (hc a) ⟨hc1, hc2⟩ ⟨hb1, hb2⟩ ⟨hd1, hd2⟩
        exact ⟨y, ⟨h1, h3⟩, ⟨h2, h3⟩⟩)
    refine ⟨y, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact (hy i0 hi0).2
    · exact (hy i hi).1

lemma allowed_convex {B : Mat n} {g : Fin n → Fin n → ℤ} (i j : Fin n) :
    OrdConvex (Allowed B g i j) := fun _ _ _ h1 h2 l u => h1.mid h2 l u

/-! ### Two vertices without a common neighbour -/

/-- **No common neighbour** (`n ≤ 4`): `k` and `i` are separated by a cut, or joined by an induced
path `k - a - b - i` through all four vertices. -/
lemma no_common {B : Mat n} (hB : IsSkew B) (hn : n ≤ 4) {k i : Fin n} (hki : k ≠ i)
    (hz : B k i = 0) (hnc : ∀ j, B k j ≠ 0 → B i j = 0) :
    (∃ S : Fin n → Prop, IsCut B S ∧ S k ∧ ¬ S i) ∨
    (∃ a b, a ≠ b ∧ a ≠ k ∧ a ≠ i ∧ b ≠ k ∧ b ≠ i ∧ B k a ≠ 0 ∧ B a b ≠ 0 ∧ B b i ≠ 0 ∧
      B k b = 0 ∧ B a i = 0 ∧ ∀ v, v = k ∨ v = a ∨ v = b ∨ v = i) := by
  classical
  have dg : ∀ w, B w w = 0 := fun w => by have := hB w w; omega
  have sk : ∀ u v, B u v = 0 → B v u = 0 := fun u v h => by rw [hB u v, h, neg_zero]
  obtain ⟨f, s, hfs⟩ := exists_cover hn hki
  by_cases hk0 : ∀ j, B k j = 0
  · exact Or.inl ⟨(· = k), fun x y hx hy => by simp only at hx; subst hx; exact hk0 y, rfl,
      fun h => hki h.symm⟩
  push Not at hk0
  obtain ⟨a, ha⟩ := hk0
  have hak : a ≠ k := fun e => by subst e; exact ha (dg a)
  have hai' : a ≠ i := fun e => by subst e; exact ha hz
  have hia : B i a = 0 := hnc a ha
  by_cases hi0 : ∀ j, B i j = 0
  · exact Or.inl ⟨(· ≠ i), fun x y hx hy => by
      simp only [not_not] at hy; subst hy; exact sk _ _ (hi0 x), hki, fun h => h rfl⟩
  push Not at hi0
  obtain ⟨b, hb⟩ := hi0
  have hbi : b ≠ i := fun e => by subst e; exact hb (dg b)
  have hbk : b ≠ k := fun e => by subst e; exact hb (sk _ _ hz)
  have hab : a ≠ b := fun e => by subst e; exact hb hia
  have hkb : B k b = 0 := by by_contra h; exact hb (hnc b h)
  have hall : ∀ v, v = k ∨ v = a ∨ v = b ∨ v = i := by
    intro v
    by_cases h1 : v = k; · exact Or.inl h1
    by_cases h2 : v = i; · exact Or.inr (Or.inr (Or.inr h2))
    have e1 := hfs v h1 h2; have e2 := hfs a hak hai'; have e3 := hfs b hbk hbi
    rcases e1 with rfl | rfl <;> rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      first | exact Or.inr (Or.inl e2.symm) | exact Or.inr (Or.inr (Or.inl e3.symm)) |
        exact absurd (e2.trans e3.symm) hab
  by_cases hab0 : B a b = 0
  · refine Or.inl ⟨fun v => v = k ∨ v = a, fun x y hx hy => ?_, Or.inl rfl, ?_⟩
    · push Not at hy
      rcases hx with rfl | rfl <;> rcases hall y with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hy.1 | exact absurd rfl hy.2 | assumption | exact sk _ _ hia
    · rintro (e | e)
      · exact hki e.symm
      · exact hai' e.symm
  · exact Or.inr ⟨a, b, hab, hak, hai', hbk, hbi, ha, hab0, fun h => hb (sk _ _ h), hkb,
      sk _ _ hia, hall⟩

/-! ### The new intervals at the mutated vertex -/

section Local

variable {B : Mat n} (hB : IsSkew B) (hMA : MutationAcyclic B) (hn : n ≤ 4)
  {o : Equiv.Perm (Fin n)} (hT : TotallyProper B o) (hF : FPOK B (cutDeg o)) {k : Fin n}
include hB hMA hn hT hF

omit hn hF in
lemma ext_basic : IsSkew (mutate k B) ∧ MutationAcyclic (mutate k B) ∧
    IsRef (mutate k B) (fstep B k (cutDeg o)) := step_ok hB hMA (isRef_cutDeg hT) k

omit hB hMA hn hT hF in
lemma gp_out {g : Fin n → Fin n → ℤ} {j : Fin n} (hj : j ≠ k) : fstep B k g j k = -g k j := by
  unfold fstep; rw [if_neg hj, if_pos rfl]

omit hB hMA hn hT hF in
lemma gp_in {g : Fin n → Fin n → ℤ} (i : Fin n) : fstep B k g k i = 1 - g i k := by
  unfold fstep; rw [if_pos rfl]

omit hB hMA hn hT hF in
lemma gp_off {g : Fin n → Fin n → ℤ} {u v : Fin n} (hu : u ≠ k) (hv : v ≠ k) (h : 0 < B u v) :
    fstep B k g u v = g u v := by
  unfold fstep; rw [if_neg hu, if_neg hv, if_pos h]

omit hB hMA hn hT hF in
lemma mut_off {u v : Fin n} (hu : u ≠ k) (hv : v ≠ k) (h : B u k = 0 ∨ B k v = 0) :
    mutate k B u v = B u v := by
  simp only [mutate, hu, hv, or_self, if_false]
  rcases h with h | h <;> simp [h, pos]

omit hB hMA hn hT hF in
lemma cd01 (u v : Fin n) : cutDeg o u v = 0 ∨ cutDeg o u v = 1 := cutDeg_mem o u v

/-- The new interval at an old out-neighbour `j` of `k`: `[g_kj, g_kj + 1]`. -/
lemma int_out {j : Fin n} (h : 0 < B k j) (y : ℤ) :
    Allowed (mutate k B) (fstep B k (cutDeg o)) k j y ↔
      cutDeg o k j ≤ y ∧ y ≤ cutDeg o k j + 1 := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have hjk : j ≠ k := (ne_of_pos hB h).symm
  have e : mutate k B j k = -B j k := mutate_apply_k_right k j B
  have hp : 0 < mutate k B j k := by rw [e]; have := hB k j; omega
  rw [allowed_adj_iff hB' hMA' hg' hn hp.ne']
  unfold cost; rw [if_pos hp, gp_out hjk]
  constructor <;> intro h <;> omega

/-- The new interval at an old in-neighbour `i` of `k`: `[-g_ik, 1 - g_ik]`. -/
lemma int_in {i : Fin n} (h : 0 < B i k) (y : ℤ) :
    Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ↔
      -cutDeg o i k ≤ y ∧ y ≤ 1 - cutDeg o i k := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have e : mutate k B i k = -B i k := mutate_apply_k_right k i B
  have hn' : mutate k B i k ≠ 0 := by rw [e]; omega
  rw [allowed_adj_iff hB' hMA' hg' hn hn']
  unfold cost; rw [if_neg (by omega), gp_in]
  constructor <;> intro h <;> omega

/-- The pairs avoiding `k` keep `0` (covariance). -/
lemma off_k {i j : Fin n} (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    Allowed (mutate k B) (fstep B k (cutDeg o)) i j 0 :=
  (hF i j hij).mutate hi.symm hj.symm

/-- **An element `≥ 0`** from an old out-neighbour. -/
lemma ge_of_out {j i : Fin n} (h : 0 < B k j) (hik : i ≠ k) (hij : i ≠ j) :
    ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ 0 ≤ y := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have hjk : j ≠ k := (ne_of_pos hB h).symm
  obtain ⟨y, h1, h2⟩ := tri_all hB' hMA' hg' hn hij hik hjk 0 (off_k hB hMA hn hT hF hij hik hjk)
  have := (int_out hB hMA hn hT hF h y).1 h1
  have := cd01 (o := o) k j
  exact ⟨y, by simpa using h2, by omega⟩

/-- **An element `≤ 1`** from an old in-neighbour. -/
lemma le_of_in {j i : Fin n} (h : 0 < B j k) (hik : i ≠ k) (hij : i ≠ j) :
    ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ y ≤ 1 := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have hjk : j ≠ k := ne_of_pos hB h
  obtain ⟨y, h1, h2⟩ := tri_all hB' hMA' hg' hn hij hik hjk 0 (off_k hB hMA hn hT hF hij hik hjk)
  have := (int_in hB hMA hn hT hF h y).1 h1
  have := cd01 (o := o) j k
  exact ⟨y, by simpa using h2, by omega⟩

/-- The P4 case, shared part: gauges of `B` and `μ_k B` relative to the potentials. -/
lemma p4_data {i a b : Fin n} (hab : a ≠ b) (hak : a ≠ k) (hai : a ≠ i) (hbk : b ≠ k)
    (hbi : b ≠ i) (hki : k ≠ i) (eka : B k a ≠ 0) (eab : B a b ≠ 0) (ebi : B b i ≠ 0)
    (zkb : B k b = 0) (zai : B a i = 0) (zki : B k i = 0)
    (hall : ∀ v, v = k ∨ v = a ∨ v = b ∨ v = i) :
    ∃ q : Fin n → ℤ, -1 ≤ q k - q i ∧ q k - q i ≤ 1 ∧
      EqOnArr B (cutDeg o) (cob 0 q) ∧ Allowed (mutate k B) 0 k i 0 := by
  obtain ⟨hB', -, -⟩ := ext_basic hB hMA hT (k := k)
  obtain ⟨f, hf⟩ := potential_p4 hB (z := k) (m := a) (x := b) (y := i) hak.symm hbk.symm hki hab
    hai hbi hall zkb zki zai
  obtain ⟨q, hq⟩ := (isRef_cutDeg hT).gauge hB (isRef_zero hB hf)
  have old := hF k i hki
  rw [Allowed_congr hB hq, Allowed_cob, zero_add] at old
  have bd := bound_p4 hB hak.symm hbk.symm hki hab hai hbi eka eab ebi zkb zai zki old
  -- the same path in `μ_k B`
  have z1 : mutate k B k b = 0 := by rw [mutate_apply_k_left, zkb, neg_zero]
  have z2 : mutate k B k i = 0 := by rw [mutate_apply_k_left, zki, neg_zero]
  have z3 : mutate k B a i = 0 := by rw [mut_off hak hki.symm (Or.inr zki), zai]
  obtain ⟨f', hf'⟩ := potential_p4 hB' (z := k) (m := a) (x := b) (y := i) hak.symm hbk.symm hki
    hab hai hbi hall z1 z2 z3
  have := allowed_zero_isotone hB' hf' (h := fun _ => 0) (fun _ => Or.inl rfl)
    (fun _ _ _ => le_rfl) k i
  exact ⟨q, bd.1, bd.2, hq, by simpa using this⟩

/-- **Old source, nonadjacent vertex: an element `≤ 1`.** -/
lemma source_le (hsrc : ∀ v, ¬ 0 < B v k) {i : Fin n} (hik : i ≠ k) (hz : B k i = 0) :
    ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ y ≤ 1 := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have hzi : B i k = 0 := by rw [hB k i, hz, neg_zero]
  by_cases hc : ∃ j0, B k j0 ≠ 0 ∧ B i j0 ≠ 0
  · obtain ⟨j0, h1, h2⟩ := hc
    have hkj0 : 0 < B k j0 := by
      have := hsrc j0; have := hB k j0; rcases lt_or_gt_of_ne h1 with c | c
      · exfalso; apply hsrc j0; omega
      · exact c
    have hj0k : j0 ≠ k := (ne_of_pos hB hkj0).symm
    have hj0i : j0 ≠ i := fun e => by subst e; exact h1 hz
    have mij : mutate k B i j0 = B i j0 := mut_off hik hj0k (Or.inl hzi)
    have mkj : mutate k B k j0 = -B k j0 := mutate_apply_k_left k j0 B
    rcases lt_or_gt_of_ne h2 with c | c
    · -- `k → j0 → i` before, `j0` a source for `k, i` after
      have cji : 0 < B j0 i := by have := hB i j0; omega
      have old := (allowed_dir_iff hB hMA (isRef_cutDeg hT) hn hkj0 cji 0).1 (hF k i hik.symm)
      have nw := (allowed_common hB' hMA' hg' hn (u := k) (v := i) (c := j0) hik.symm hj0k hj0i
        (by rw [mkj]; omega) (by rw [mij]; exact h2)).1
      unfold cost at nw
      rw [if_neg (by rw [mkj]; omega), if_neg (by rw [mij]; omega), gp_out hj0k,
        gp_off hj0k hik cji] at nw
      exact ⟨_, nw, by omega⟩
    · -- a new directed path `i → j0 → k`
      have e2 : 0 < mutate k B j0 k := by rw [mutate_apply_k_right]; have := hB k j0; omega
      have hd := allowed_dir_iff hB' hMA' hg' hn (x := i) (v := j0) (y := k) (by rw [mij]; exact c)
        e2
      refine ⟨cutDeg o k j0 - cutDeg o i j0, ?_, ?_⟩
      · rw [Allowed_symm, hd, gp_off hik hj0k c, gp_out hj0k]; omega
      · have := cd01 (o := o) k j0; have := cd01 (o := o) i j0; omega
  · push Not at hc
    rcases no_common hB hn hik.symm hz hc with ⟨S, hS, hSk, hSi⟩ |
      ⟨a, b, hab, hak, hai, hbk, hbi, eka, eab, ebi, zkb, zai, hall⟩
    · exact ⟨0, allowed_of_cut hB' (hS.mutate k) hSk hSi 0, by norm_num⟩
    · obtain ⟨q, b1, b2, hq, h0⟩ := p4_data hB hMA hn hT hF hab hak hai hbk hbi hik.symm eka eab
        ebi zkb zai hz hall
      have e : EqOnArr (mutate k B) (fstep B k (cutDeg o)) (cob 0 q) := by
        refine (hq.fstep hB k).trans ?_
        rw [fstep_cob]
        refine EqOnArr.cob (fun u v huv => ?_) q
        rw [fstep_zero, if_neg]; · rfl
        rintro rfl
        rw [mutate_apply_k_left] at huv
        exact hsrc v (by have := hB u v; omega)
      refine ⟨q i - q k, ?_, by omega⟩
      rw [Allowed_congr hB' e, Allowed_cob]
      convert h0 using 1; ring

/-- **Old sink, nonadjacent vertex: an element `≥ 0`.** -/
lemma sink_ge (hsnk : ∀ v, ¬ 0 < B k v) {i : Fin n} (hik : i ≠ k) (hz : B k i = 0) :
    ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ 0 ≤ y := by
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  have hzi : B i k = 0 := by rw [hB k i, hz, neg_zero]
  by_cases hc : ∃ j0, B k j0 ≠ 0 ∧ B i j0 ≠ 0
  · obtain ⟨j0, h1, h2⟩ := hc
    have hj0k' : 0 < B j0 k := by
      have := hsnk j0; have := hB k j0; rcases lt_or_gt_of_ne h1 with c | c
      · omega
      · exact absurd c (hsnk j0)
    have hj0k : j0 ≠ k := ne_of_pos hB hj0k'
    have hj0i : j0 ≠ i := fun e => by subst e; exact h1 hz
    have mij : mutate k B i j0 = B i j0 := mut_off hik hj0k (Or.inl hzi)
    have mkj : mutate k B k j0 = -B k j0 := mutate_apply_k_left k j0 B
    have skj := hB k j0
    rcases lt_or_gt_of_ne h2 with c | c
    · -- a new directed path `k → j0 → i`
      have cji : 0 < B j0 i := by have := hB i j0; omega
      have hd := allowed_dir_iff hB' hMA' hg' hn (x := k) (v := j0) (y := i) (by rw [mkj]; omega)
        (by rw [mut_off hj0k hik (Or.inr hz)]; exact cji)
      refine ⟨1 - cutDeg o j0 k + cutDeg o j0 i, ?_, ?_⟩
      · rw [hd, gp_in, gp_off hj0k hik cji]; omega
      · have := cd01 (o := o) j0 k; have := cd01 (o := o) j0 i; omega
    · -- `i → j0 → k` before, `j0` a sink for `k, i` after
      have old := (allowed_dir_iff hB hMA (isRef_cutDeg hT) hn c hj0k' 0).1 (hF i k hik)
      have nw := (allowed_common hB' hMA' hg' hn (u := k) (v := i) (c := j0) hik.symm hj0k hj0i
        (by rw [mkj]; omega) (by rw [mij]; omega)).1
      unfold cost at nw
      rw [if_pos (by rw [mkj]; omega), if_pos (by rw [mij]; exact c), gp_in,
        gp_off hik hj0k c] at nw
      exact ⟨_, nw, by omega⟩
  · push Not at hc
    rcases no_common hB hn hik.symm hz hc with ⟨S, hS, hSk, hSi⟩ |
      ⟨a, b, hab, hak, hai, hbk, hbi, eka, eab, ebi, zkb, zai, hall⟩
    · exact ⟨0, allowed_of_cut hB' (hS.mutate k) hSk hSi 0, le_rfl⟩
    · obtain ⟨q, b1, b2, hq, h0⟩ := p4_data hB hMA hn hT hF hab hak hai hbk hbi hik.symm eka eab
        ebi zkb zai hz hall
      have e : EqOnArr (mutate k B) (fstep B k (cutDeg o)) (cob 0 (ind k (-1) + q)) := by
        refine (hq.fstep hB k).trans ?_
        rw [fstep_cob, ← cob_cob]
        refine EqOnArr.cob (fun u v huv => ?_) q
        have hne := ne_of_pos (mutate_isSkew hB) huv
        rw [fstep_zero]
        simp only [cob, Pi.zero_apply, zero_add]
        by_cases hu : u = k
        · subst hu; rw [if_pos rfl, ind_self, ind_ne hne.symm]; ring
        · rw [if_neg hu, ind_ne hu]
          by_cases hv : v = k
          · subst hv
            rw [mutate_apply_k_right] at huv
            exact absurd (by have := hB u v; omega) (hsnk u)
          · rw [ind_ne hv]; ring
      refine ⟨q i - q k + 1, ?_, by omega⟩
      rw [Allowed_congr hB' e, Allowed_cob]
      convert h0 using 1
      simp only [Pi.add_apply, ind_self, ind_ne hik]; ring

/-- **Every new interval at `k` meets `[0, 1]`.** -/
lemma meets01 {i : Fin n} (hik : i ≠ k) :
    ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ 0 ≤ y ∧ y ≤ 1 := by
  by_cases h1 : 0 < B k i
  · have := cd01 (o := o) k i
    exact ⟨cutDeg o k i, (int_out hB hMA hn hT hF h1 _).2 (by omega), by omega, by omega⟩
  by_cases h2 : 0 < B i k
  · have := cd01 (o := o) i k
    exact ⟨1 - cutDeg o i k, (int_in hB hMA hn hT hF h2 _).2 (by omega), by omega, by omega⟩
  have hz : B k i = 0 := by have := hB k i; omega
  obtain ⟨y1, a1, b1⟩ : ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ 0 ≤ y := by
    by_cases ho : ∃ j, 0 < B k j
    · obtain ⟨j, hj⟩ := ho
      exact ge_of_out hB hMA hn hT hF hj hik (fun e => by subst e; omega)
    · push Not at ho
      exact sink_ge hB hMA hn hT hF (fun v h => by have := ho v; omega) hik hz
  obtain ⟨y2, a2, b2⟩ : ∃ y, Allowed (mutate k B) (fstep B k (cutDeg o)) k i y ∧ y ≤ 1 := by
    by_cases hi : ∃ j, 0 < B j k
    · obtain ⟨j, hj⟩ := hi
      exact le_of_in hB hMA hn hT hF hj hik (fun e => by subst e; omega)
    · push Not at hi
      exact source_le hB hMA hn hT hF (fun v h => by have := hi v; omega) hik hz
  by_cases c1 : y1 ≤ 1
  · exact ⟨y1, a1, b1, c1⟩
  by_cases c2 : 0 ≤ y2
  · exact ⟨y2, a2, c2, b2⟩
  exact ⟨0, a2.mid a1 (by omega) (by omega), le_rfl, by norm_num⟩

/-- **The new height of `k`** [P10-PROOF: "the possible extensions of the unchanged potentials are
exactly the nonempty integer interval … It remains to meet `0 ≤ p'_k - p_k ≤ 1`"]. -/
lemma exists_new_height : ∃ y, 0 ≤ y ∧ y ≤ 1 ∧
    ∀ i, i ≠ k → Allowed (mutate k B) (fstep B k (cutDeg o)) k i y := by
  classical
  obtain ⟨hB', hMA', hg'⟩ := ext_basic hB hMA hT (k := k)
  set F : Fin n → ℤ → Prop := fun i => if i = k then (fun y => 0 ≤ y ∧ y ≤ 1) else
    Allowed (mutate k B) (fstep B k (cutDeg o)) k i with hF'
  have conv : ∀ i, OrdConvex (F i) := fun i => by
    simp only [hF']
    split_ifs
    · exact fun a b c ha hc h1 h2 => ⟨by omega, by omega⟩
    · exact allowed_convex k i
  have pair : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ∃ y, F i y ∧ F j y := by
    intro i _ j _
    simp only [hF']
    by_cases hi : i = k <;> by_cases hj : j = k
    · exact ⟨0, by simp [hi, hj]⟩
    · obtain ⟨y, h1, h2, h3⟩ := meets01 hB hMA hn hT hF hj
      exact ⟨y, by simp [hi]; omega, by simp [hj]; exact h1⟩
    · obtain ⟨y, h1, h2, h3⟩ := meets01 hB hMA hn hT hF hi
      exact ⟨y, by simp [hi]; exact h1, by simp [hj]; omega⟩
    · rw [if_neg hi, if_neg hj]
      by_cases hij : i = j
      · subst hij
        obtain ⟨y, h1, -⟩ := meets01 hB hMA hn hT hF hi
        exact ⟨y, h1, h1⟩
      · obtain ⟨y, h1, h2⟩ := tri_all hB' hMA' hg' hn hij hi hj 0
          (off_k hB hMA hn hT hF hij hi hj)
        exact ⟨y, by simpa using h2, h1⟩
  obtain ⟨y, hy⟩ := helly Finset.univ F conv pair
  have hk := hy k (Finset.mem_univ k)
  simp only [hF', if_pos rfl] at hk
  refine ⟨y, hk.1, hk.2, fun i hi => ?_⟩
  have := hy i (Finset.mem_univ i)
  simp only [hF', if_neg hi] at this
  exact this

/-- **Extension across one mutation** [P10-PROOF, proof of the theorem]: from an order of the
totally proper class passing all frozen-pair tests, every letter `k` has a proper mutation leading
to an order of the totally proper class of `μ_k B` passing all its frozen-pair tests. -/
theorem extend : ∃ o', LRun B o [k] o' ∧ TotallyProper (mutate k B) o' ∧
    FPOK (mutate k B) (cutDeg o') := by
  obtain ⟨hB', -, -⟩ := ext_basic hB hMA hT (k := k)
  obtain ⟨y, hy0, hy1, hy⟩ := exists_new_height hB hMA hn hT hF (k := k)
  have hΛ := fn_cor_14_10 hB hT
  have hd0 : HasDeg B o (cutDeg o) 0 := fun i j _ => by simp
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · -- the plus move
    have hout : ∀ j, 0 < B k j → cutDeg o k j = 0 := fun j hj => by
      have := (int_out hB hMA hn hT hF hj 0).1 (hy j (ne_of_pos hB hj).symm)
      have := cd01 (o := o) k j; omega
    obtain ⟨o₁, h1, hp⟩ := exists_plusAt hB hΛ hout
    refine ⟨mutPlus B o₁ k, .cons h1 (.plus hp) (.nil (LWEquiv.refl _ _)),
      TotallyProper.of_pmClass (TotallyProper.of_lwEquiv hT h1) ((LStep.plus hp).pmClass hB), ?_⟩
    have hd := hasDeg_mutPlus hB hp (hd0.of_lwEquiv hB h1)
    have e : EqOnArr (mutate k B) (cutDeg (mutPlus B o₁ k)) (fstep B k (cutDeg o)) :=
      fun u v huv => by rw [hd u v huv]; simp
    intro i j hij
    rw [Allowed_congr hB' e]
    by_cases hi : i = k
    · subst hi; exact hy j (Ne.symm hij)
    by_cases hj : j = k
    · subst hj; have := Allowed_symm.1 (hy i hi); simpa using this
    exact off_k hB hMA hn hT hF hij hi hj
  · -- the minus move
    have hin : ∀ i, 0 < B i k → cutDeg o i k = 0 := fun i hi => by
      have := (int_in hB hMA hn hT hF hi 1).1 (hy i (ne_of_pos hB hi))
      have := cd01 (o := o) i k; omega
    obtain ⟨o₁, h1, hm⟩ := exists_minusAt hB hΛ hin
    refine ⟨mutMinus B o₁ k, .cons h1 (.minus hm) (.nil (LWEquiv.refl _ _)),
      TotallyProper.of_pmClass (TotallyProper.of_lwEquiv hT h1) ((LStep.minus hm).pmClass hB), ?_⟩
    have hd := hasDeg_mutMinus hB hm (hd0.of_lwEquiv hB h1)
    have hp : Function.update (0 : Fin n → ℤ) k ((0 : Fin n → ℤ) k + 1) = ind k 1 := by
      funext v; by_cases hv : v = k
      · subst hv; simp [ind]
      · simp [ind, hv]
    rw [hp] at hd
    have e : EqOnArr (mutate k B) (cutDeg (mutMinus B o₁ k)) (cob (fstep B k (cutDeg o)) (ind k 1)) :=
      fun u v huv => by rw [hd u v huv]; rfl
    intro i j hij
    rw [Allowed_congr hB' e, Allowed_cob]
    by_cases hi : i = k
    · subst hi
      rw [ind_self, ind_ne (Ne.symm hij)]; simpa using hy j (Ne.symm hij)
    by_cases hj : j = k
    · subst hj
      rw [ind_self, ind_ne hi]
      have := Allowed_symm.1 (hy i hi); simpa using this
    rw [ind_ne hi, ind_ne hj]; simpa using off_k hB hMA hn hT hF hij hi hj

end Local

end QuiverMutation.TLP
