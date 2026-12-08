import QuiverMutation.COQ2.Propagation

/-!
# Forks ([FN, Def 15.5, Cor 15.12]; [Warkentin, Def 2.1, Lemma 2.5])

[FN] S. Fomin, S. Neville, *Cyclically ordered quivers*, arXiv:2406.03604 (version of May 15, 2026).
[W] M. Warkentin, *Exchange graphs via quiver mutation*, Ph.D. thesis, TU Chemnitz, 2014.

* `IsFork B r` [FN, Def 15.5] = [W, Def 2.1]: `B` is abundant (`|b_ij| ≥ 2` for `i ≠ j`); whenever
  `b_ir, b_rj > 0` we have `b_ji > max(b_ir, b_rj)`; and the full subquiver on the vertices `≠ r` is
  acyclic (it has a topological order, i.e. a height function increasing along its arrows).
* `fork_mutate` [W, Lemma 2.5]: if `B` is a fork with point of return `r` and `k ≠ r`, then `μ_k B` is a
  fork with point of return `k` (proof written out here).
* `IsFork.not_containsVortex`: forks are complete and vortex-free.
* **`fn_cor_15_12`** [FN, Cor 15.12]: a complete quiver `Q` such that `μ_k Q` is a fork with point of
  return `k` for every vertex `k` is totally proper.
-/

namespace QuiverMutation.COQ2

open Matrix QuiverMutation QuiverMutation.COQ

variable {n : ℕ}

/-- **[FN, Def 15.5]** (= [W, Def 2.1]) `B` is a fork with point of return `r`. -/
def IsFork (B : Mat n) (r : Fin n) : Prop :=
  (∀ i j, i ≠ j → 2 ≤ |B i j|) ∧
    (∀ i j, 0 < B i r → 0 < B r j → max (B i r) (B r j) < B j i) ∧
    ∃ h : Fin n → ℕ, ∀ a b, a ≠ r → b ≠ r → 0 < B a b → h a < h b

lemma IsFork.complete {B : Mat n} {r : Fin n} (hF : IsFork B r) : IsComplete B := fun i j hij => by
  have := hF.1 i j hij; intro h; rw [h] at this; simp at this

/-- An oriented triangle of a fork passes through the point of return. -/
lemma IsFork.tri {B : Mat n} {r : Fin n} (hF : IsFork B r) {a b c : Fin n} (hab : 0 < B a b)
    (hbc : 0 < B b c) (hca : 0 < B c a) : a = r ∨ b = r ∨ c = r := by
  obtain ⟨h, hh⟩ := hF.2.2
  by_contra hc; push_neg at hc
  have := hh a b hc.1 hc.2.1 hab; have := hh b c hc.2.1 hc.2.2 hbc; have := hh c a hc.2.2 hc.1 hca
  omega

/-- Forks are vortex-free. -/
lemma IsFork.not_containsVortex {B : Mat n} (hB : IsSkew B) {r : Fin n} (hF : IsFork B r) :
    ¬ ContainsVortex B := by
  rintro ⟨a, b, c, d, hda, hdb, hdc, hab, hbc, hca, hd⟩
  have sk := fun x y : Fin n => hB x y
  -- the oriented triangle `a → b → c → a` contains `r`; `x → r → y` is the part through `r`
  have key : ∀ x y : Fin n, 0 < B x r → 0 < B r y →
      ((0 < B d x ∧ 0 < B d r ∧ 0 < B d y) ∨ (0 < B x d ∧ 0 < B r d ∧ 0 < B y d)) → False := by
    intro x y hx hy hd'
    rcases hd' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have := hF.2.1 d y h2 hy; have := sk d y; omega
    · have := hF.2.1 x d hx h2; have := sk x d; omega
  rcases hF.tri hab hbc hca with rfl | rfl | rfl
  · exact key c b hca hab (by rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [left; right] <;> exact ⟨‹_›, ‹_›, ‹_›⟩)
  · exact key a c hab hbc (by rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [left; right] <;> exact ⟨‹_›, ‹_›, ‹_›⟩)
  · exact key b a hbc hca (by rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> [left; right] <;> exact ⟨‹_›, ‹_›, ‹_›⟩)

/-! ### [W, Lemma 2.5] -/

lemma mutate_path_pos (F : Mat n) {k a b : Fin n} (ha : a ≠ k) (hb : b ≠ k) (h1 : 0 < F a k)
    (h2 : 0 < F k b) : mutate k F a b = F a b + F a k * F k b := by
  simp only [mutate, ha, hb, or_self, if_false, pos, max_eq_left h1.le, max_eq_left h2.le,
    max_eq_right (by linarith : -F a k ≤ 0), zero_mul, sub_zero]

section W

variable {F : Mat n} {r k : Fin n} (hS : IsSkew F) (hF : IsFork F r) (hkr : k ≠ r)
include hS hF hkr

/-- The key estimate: along a path `a → k → b` of the fork, `μ_k` creates more than
`max(b_ak, b_kb)` arrows `a → b`. -/
lemma fork_cross {a b : Fin n} (ha : a ≠ k) (hb : b ≠ k) (h1 : 0 < F a k) (h2 : 0 < F k b) :
    max (F a k) (F k b) < mutate k F a b := by
  have hab : a ≠ b := fun e => by rw [e] at h1; have := hS b k; omega
  have p2 : 2 ≤ F a k := by have := hF.1 a k ha; rwa [abs_of_pos h1] at this
  have q2 : 2 ≤ F k b := by have := hF.1 k b (Ne.symm hb); rwa [abs_of_pos h2] at this
  rw [mutate_path_pos F ha hb h1 h2]
  rcases le_or_gt 0 (F a b) with h0 | h0
  · rw [max_lt_iff]; constructor <;> nlinarith
  · have hba : 0 < F b a := by have := hS a b; omega
    rcases hF.tri h1 h2 hba with rfl | rfl | rfl
    · have := hF.2.1 b k hba h1
      rw [max_lt_iff] at this ⊢
      have := hS a b
      constructor <;> nlinarith
    · exact absurd rfl hkr
    · have := hF.2.1 k a h2 hba
      rw [max_lt_iff] at this ⊢
      have := hS a b
      constructor <;> nlinarith

lemma fork_abundant' : ∀ i j, i ≠ j → 2 ≤ |mutate k F i j| := by
  have hM := mutate_isSkew (k := k) hS
  intro a b hab
  by_cases ha : a = k
  · subst ha; rw [mutate_apply_k_left, abs_neg]; exact hF.1 _ _ hab
  by_cases hb : b = k
  · subst hb; rw [mutate_apply_k_right, abs_neg]; exact hF.1 _ _ hab
  by_cases p1 : 0 < F a k ∧ 0 < F k b
  · have hc := fork_cross hS hF hkr ha hb p1.1 p1.2
    have p2' : 2 ≤ F a k := by have := hF.1 a k ha; rwa [abs_of_pos p1.1] at this
    have hpos : 2 < mutate k F a b := lt_of_le_of_lt (le_trans p2' (le_max_left _ _)) hc
    rw [abs_of_pos (by linarith)]; linarith
  by_cases p2 : F a k < 0 ∧ F k b < 0
  · have h1 : 0 < F b k := by have := hS b k; omega
    have h2 : 0 < F k a := by have := hS k a; omega
    have hc := fork_cross hS hF hkr hb ha h1 h2
    have h2' : 2 ≤ F b k := by have := hF.1 b k hb; rwa [abs_of_pos h1] at this
    have hpos : 2 < mutate k F b a := lt_of_le_of_lt (le_trans h2' (le_max_left _ _)) hc
    rw [hM b a, abs_neg, abs_of_pos (by linarith)]; linarith
  · rw [mutate_eq_of_no_path F ha hb p1 p2]; exact hF.1 a b hab

lemma fork_return' : ∀ i j, 0 < mutate k F i k → 0 < mutate k F k j →
    max (mutate k F i k) (mutate k F k j) < mutate k F j i := by
  intro i j h1 h2
  rw [mutate_apply_k_right] at h1 ⊢; rw [mutate_apply_k_left] at h2 ⊢
  have hi : i ≠ k := fun e => by rw [e] at h1; have := hS k k; omega
  have hj : j ≠ k := fun e => by rw [e] at h2; have := hS k k; omega
  have h1' : 0 < F k i := by have := hS k i; omega
  have h2' : 0 < F j k := by have := hS j k; omega
  have := fork_cross hS hF hkr hj hi h2' h1'
  have e1 : -F i k = F k i := by have := hS k i; omega
  have e2 : -F k j = F j k := by have := hS j k; omega
  rw [e1, e2, max_comm]; exact this

/-- Vertices other than `k` are on the `In(k)` or the `Out(k)` side. -/
lemma fork_side {v : Fin n} (hv : v ≠ k) : 0 < F v k ∨ 0 < F k v := by
  have h0 := hF.1 v k hv; have := hS v k
  rcases lt_trichotomy (F v k) 0 with h | h | h
  · right; omega
  · rw [h] at h0; simp at h0
  · left; exact h

lemma fork_outIn {x y : Fin n} (hx : x ≠ k) (hy : y ≠ k) (hxo : 0 < F k x) (hyi : 0 < F y k) :
    mutate k F x y < 0 := by
  have := fork_cross hS hF hkr hy hx hyi hxo
  have := (mutate_isSkew (k := k) hS) y x
  have := le_max_left (F y k) (F k x)
  linarith

lemma fork_same {x y : Fin n} (hx : x ≠ k) (hy : y ≠ k)
    (hs : (0 < F x k ∧ 0 < F y k) ∨ (0 < F k x ∧ 0 < F k y)) : mutate k F x y = F x y := by
  apply mutate_eq_of_no_path F hx hy
  · rintro ⟨_, h2⟩; rcases hs with ⟨_, h3⟩ | ⟨h3, _⟩
    · have := hS y k; omega
    · have := hS x k; omega
  · rintro ⟨h1, _⟩; rcases hs with ⟨h3, _⟩ | ⟨_, h3⟩
    · omega
    · have := hS k y; omega

/-- `μ_k F` has no oriented triangle avoiding `k`. -/
lemma fork_noTri {a b c : Fin n} (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k)
    (hab : 0 < mutate k F a b) (hbc : 0 < mutate k F b c) (hca : 0 < mutate k F c a) : False := by
  have sk := fun x y : Fin n => hS x y
  -- an arrow of the triangle never goes from `Out(k)` to `In(k)`
  have nOI : ∀ {x y : Fin n}, x ≠ k → y ≠ k → 0 < mutate k F x y → 0 < F k x → 0 < F y k → False :=
    fun hx hy hxy h1 h2 => by have := fork_outIn hS hF hkr hx hy h1 h2; omega
  -- the part of an oriented triangle of `F` through `r`
  have allIn : ∀ {x y : Fin n}, 0 < F x r → 0 < F r y → 0 < F x k → 0 < F r k → False :=
    fun {x _} hx _ hxk hrk => by have := hF.2.1 x k hx hrk; have := sk x k; omega
  have allOut : ∀ {x y : Fin n}, 0 < F x r → 0 < F r y → 0 < F k y → 0 < F k r → False :=
    fun {_ y} _ hy hky hkr' => by have := hF.2.1 k y hkr' hy; have := sk k y; omega
  rcases fork_side hS hF hkr ha with sa | sa <;> rcases fork_side hS hF hkr hb with sb | sb <;>
    rcases fork_side hS hF hkr hc with sc | sc
  · -- all in `In(k)`
    rw [fork_same hS hF hkr ha hb (Or.inl ⟨sa, sb⟩)] at hab
    rw [fork_same hS hF hkr hb hc (Or.inl ⟨sb, sc⟩)] at hbc
    rw [fork_same hS hF hkr hc ha (Or.inl ⟨sc, sa⟩)] at hca
    rcases hF.tri hab hbc hca with rfl | rfl | rfl
    · exact allIn hca hab sc sa
    · exact allIn hab hbc sa sb
    · exact allIn hbc hca sb sc
  · exact nOI hc ha hca sc sa
  · exact nOI hb hc hbc sb sc
  · exact nOI hc ha hca sc sa
  · exact nOI ha hb hab sa sb
  · exact nOI ha hb hab sa sb
  · exact nOI hb hc hbc sb sc
  · -- all in `Out(k)`
    rw [fork_same hS hF hkr ha hb (Or.inr ⟨sa, sb⟩)] at hab
    rw [fork_same hS hF hkr hb hc (Or.inr ⟨sb, sc⟩)] at hbc
    rw [fork_same hS hF hkr hc ha (Or.inr ⟨sc, sa⟩)] at hca
    rcases hF.tri hab hbc hca with rfl | rfl | rfl
    · exact allOut hca hab sb sa
    · exact allOut hab hbc sc sb
    · exact allOut hbc hca sa sc

lemma fork_trans {a b c : Fin n} (ha : a ≠ k) (hb : b ≠ k) (hc : c ≠ k)
    (hab : 0 < mutate k F a b) (hbc : 0 < mutate k F b c) : 0 < mutate k F a c := by
  have hM := mutate_isSkew (k := k) hS
  have hac : a ≠ c := fun e => by rw [e] at hab; have := hM c b; omega
  have h2 := fork_abundant' hS hF hkr a c hac
  have hne : mutate k F a c ≠ 0 := fun e => by rw [e] at h2; simp at h2
  by_contra hneg
  have hca : 0 < mutate k F c a := by have := hM a c; omega
  exact fork_noTri hS hF hkr ha hb hc hab hbc hca

/-- **[W, Lemma 2.5]** (as used in [FN, Cor 15.12]): if `F` is a fork with point of return `r` and
`k ≠ r`, then `μ_k F` is a fork with point of return `k`. -/
theorem fork_mutate : IsFork (mutate k F) k := by
  have hM := mutate_isSkew (k := k) hS
  refine ⟨fork_abundant' hS hF hkr, fork_return' hS hF hkr, ?_⟩
  classical
  refine ⟨fun v => (Finset.univ.filter fun u => u ≠ k ∧ 0 < mutate k F u v).card, fun a b ha hb hab => ?_⟩
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun he => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.1, fork_trans hS hF hkr hx.1 ha hb hx.2 hab⟩
  · have : a ∈ Finset.univ.filter fun u => u ≠ k ∧ 0 < mutate k F u b := by simp [ha, hab]
    rw [← he] at this
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have := hM a a; omega

end W

/-! ### [FN, Cor 15.12] -/

lemma isComplete_of_relabel {A : Mat n} (π : Equiv.Perm (Fin n)) (h : IsComplete (relabel π A)) :
    IsComplete A := fun x y hxy => by
  have := h (π.symm x) (π.symm y) (fun e => hxy (π.symm.injective e))
  simpa [relabel_apply] using this

lemma containsVortex_relabel {A : Mat n} (π : Equiv.Perm (Fin n)) (h : ContainsVortex A) :
    ContainsVortex (relabel π A) := by
  obtain ⟨a, b, c, d, hda, hdb, hdc, hab, hbc, hca, hd⟩ := h
  refine ⟨π.symm a, π.symm b, π.symm c, π.symm d, fun e => hda (π.symm.injective e),
    fun e => hdb (π.symm.injective e), fun e => hdc (π.symm.injective e), ?_, ?_, ?_, ?_⟩ <;>
    simpa [relabel_apply] using ‹_›

/-- Mutating a quiver at the apex of a vortex gives a quiver containing a vortex. -/
lemma containsVortex_mutate_apex {B : Mat n} (hB : IsSkew B) {a b c d : Fin n} (hda : d ≠ a)
    (hdb : d ≠ b) (hdc : d ≠ c) (hab : 0 < B a b) (hbc : 0 < B b c) (hca : 0 < B c a)
    (hd : (0 < B d a ∧ 0 < B d b ∧ 0 < B d c) ∨ (0 < B a d ∧ 0 < B b d ∧ 0 < B c d)) :
    ContainsVortex (mutate d B) := by
  have sk := fun x y : Fin n => hB x y
  have keep : ∀ x y : Fin n, x ≠ d → y ≠ d →
      ((0 < B d x ∧ 0 < B d y) ∨ (0 < B x d ∧ 0 < B y d)) → mutate d B x y = B x y := by
    intro x y hx hy h
    apply mutate_eq_of_no_path B hx hy
    · rintro ⟨h1, h2⟩; rcases h with ⟨h3, _⟩ | ⟨_, h3⟩
      · have := sk d x; omega
      · have := sk y d; omega
    · rintro ⟨h1, h2⟩; rcases h with ⟨_, h3⟩ | ⟨h3, _⟩
      · omega
      · omega
  refine ⟨a, b, c, d, hda, hdb, hdc, ?_, ?_, ?_, ?_⟩
  · rw [keep a b (Ne.symm hda) (Ne.symm hdb) (by rcases hd with h | h <;> [left; right] <;> exact ⟨h.1, h.2.1⟩)]; exact hab
  · rw [keep b c (Ne.symm hdb) (Ne.symm hdc) (by rcases hd with h | h <;> [left; right] <;> exact ⟨h.2.1, h.2.2⟩)]; exact hbc
  · rw [keep c a (Ne.symm hdc) (Ne.symm hda) (by rcases hd with h | h <;> [left; right] <;> exact ⟨h.2.2, h.1⟩)]; exact hca
  · simp only [mutate_apply_k_left, mutate_apply_k_right, neg_pos]
    rcases hd with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · right; exact ⟨by have := sk d a; omega, by have := sk d b; omega, by have := sk d c; omega⟩
    · left; exact ⟨by have := sk a d; omega, by have := sk b d; omega, by have := sk c d; omega⟩

/-- The mutation class of a quiver all of whose single mutations `μ_k Q` are forks with point of
return `k` consists of `Q` and forks. -/
lemma mutClass_fork {B : Mat n} (hB : IsSkew B) (hfork : ∀ k, IsFork (mutate k B) k) :
    ∀ ks : List (Fin n), mutateSeq ks B = B ∨ ∃ r, IsFork (mutateSeq ks B) r ∧
      ∃ ks' : List (Fin n), ks'.length < ks.length ∧ mutate r (mutateSeq ks B) = mutateSeq ks' B := by
  intro ks
  induction h : ks.length using Nat.strong_induction_on generalizing ks with
  | _ N ih =>
  induction ks using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton ks k _ =>
    subst h
    have hl : (ks ++ [k]).length = ks.length + 1 := by simp
    simp only [List.length_append, List.length_singleton]
    rw [mutateSeq_append]
    simp only [mutateSeq_cons, mutateSeq_nil]
    rcases ih ks.length (by omega) ks rfl with hA | ⟨r, hr, ks', hlen, hks'⟩
    · rw [hA]
      exact Or.inr ⟨k, hfork k, [], by simp, by simp⟩
    · by_cases hkr : k = r
      · subst hkr
        rw [hks']
        rcases ih ks'.length (by omega) ks' rfl with hA' | ⟨r', hr', ks'', hlen', hks''⟩
        · exact Or.inl hA'
        · exact Or.inr ⟨r', hr', ks'', by omega, hks''⟩
      · exact Or.inr ⟨k, fork_mutate (mutateSeq_isSkew ks hB) hr hkr, ks, by omega,
          by rw [mutate_mutate]⟩

/-- **[FN, Cor 15.12]** Let `Q` be a complete quiver such that for every vertex `k` the quiver
`μ_k(Q)` is a fork with point of return `k`. Then `Q` is totally proper. -/
theorem fn_cor_15_12 {B : Mat n} (hB : IsSkew B) (hC : IsComplete B)
    (hfork : ∀ k, IsFork (mutate k B) k) : IsTotallyProperQuiver B := by
  -- `Q` itself is vortex-free: mutating at the apex of a vortex would give a vortex in a fork
  have hVB : ¬ ContainsVortex B := by
    rintro ⟨a, b, c, d, hda, hdb, hdc, hab, hbc, hca, hd⟩
    exact (hfork d).not_containsVortex (mutate_isSkew hB)
      (containsVortex_mutate_apex hB hda hdb hdc hab hbc hca hd)
  have hMV : ∀ B' : Mat n, MutEquiv B B' → IsComplete B' ∧ ¬ ContainsVortex B' := by
    rintro B' ⟨ks, π, hks⟩
    have hA : IsComplete (mutateSeq ks B) ∧ ¬ ContainsVortex (mutateSeq ks B) := by
      rcases mutClass_fork hB hfork ks with h | ⟨r, hr, -⟩
      · rw [h]; exact ⟨hC, hVB⟩
      · exact ⟨hr.complete, hr.not_containsVortex (mutateSeq_isSkew ks hB)⟩
    rw [hks] at hA
    exact ⟨isComplete_of_relabel π hA.1, fun hv => hA.2 (containsVortex_relabel π hv)⟩
  obtain ⟨o, ho⟩ := (fn_prop_13_5 hB hC).2.2 hVB
  exact fn_thm_15_7' hB hMV ⟨o, ho⟩

end QuiverMutation.COQ2
