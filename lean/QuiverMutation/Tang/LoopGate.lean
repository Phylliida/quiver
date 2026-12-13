import QuiverMutation.Tang.IceSlice
import QuiverMutation.Restoring.Moves

/-!
# Every returning word with nonidentity flat holonomy hits the zero slice

`loop_hits_zero` is a group-valued, combinatorial version of GATES.md §6.
An edge labelling must respect the backtracks and commuting squares on the
orbit. We mask edges in the zero slice, which still respects the relations
because no commuting square uses f. No frozen vertices, no CAT(0) assumption.
-/
namespace Tang.LoopGate
open QuiverMutation Matrix Restoring IceSlice
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {G : Type*} [Group G]
  {B C : Matrix ι ι ℤ} {f : ι} {s : St ι}

abbrev Edge (ι G : Type*) := Matrix ι ι ℤ → ι → G

def path (F : Edge ι G) (B : Matrix ι ι ℤ) : List ι → G
  | [] => 1
  | k :: w => F B k * path F (gmutate k B) w

def Reach (B C : Matrix ι ι ℤ) : Prop := ∃ u, gmutateSeq u B = C

structure Flat (F : Edge ι G) (B : Matrix ι ι ℤ) : Prop where
  back : ∀ C, Reach B C → ∀ i, F C i * F (gmutate i C) i = 1
  square : ∀ C, Reach B C → ∀ i j, i ≠ j → C i j = 0 →
    F C i * F (gmutate i C) j = F C j * F (gmutate j C) i

def Universal (B : Matrix ι ι ℤ) (f : ι) : Prop :=
  ∀ C, Reach B C → ∀ i, i ≠ f → C f i ≠ 0

variable {F : Edge ι G}

omit [Fintype ι] in
lemma path_append (F : Edge ι G) (B : Matrix ι ι ℤ) (u w : List ι) :
    path F B (u++w) = path F B u * path F (gmutateSeq u B) w := by
  induction u generalizing B with
  | nil => simp [path]
  | cons k u ih => simp [path, ih, mul_assoc]

omit [Fintype ι] in
lemma flat_reduces (hB : GIsSkew B) (hF : Flat F B) {u w : List ι}
    (h : Reduces B u w) : path F B u = path F B w := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    rw [ih]
    cases step with
    | cancel a b i =>
      rw [path_append, path_append F B a b, path, path, ← mul_assoc (F _ _),
        hF.back _ ⟨a, rfl⟩, gmutate_gmutate, one_mul]
    | comm a b i j hz =>
      by_cases e : i = j
      · subst j; rfl
      have hz' : gmutateSeq a B j i = 0 := by rw [hB.gmutateSeq a i j, hz,neg_zero]
      rw [path_append, path_append F B a, path, path, path, path,
        ← mul_assoc (F _ i), ← mul_assoc (F _ j), hF.square _ ⟨a, rfl⟩ i j e hz,
        gmutate_comm e hz hz']

lemma zero_step (hB : GIsSkew B) {k : ι} (hk : k ≠ f) (hz : ZeroAt B f) :
    ZeroAt (gmutate k B) f := by
  intro x hx
  have he := mulVec_gmutate_transport (v := x) (k := k) (hB.gmutate k)
    (show (gmutate k B *ᵥ x) k = 0 from congrFun hx k)
  rw [gmutate_gmutate, hx] at he
  have := hz _ he
  rwa [transport_apply_of_ne _ _ (Ne.symm hk)] at this

noncomputable def erase (f : ι) (F : Edge ι G) : Edge ι G := by
  classical
  exact fun C i => if ZeroAt C f ∧ i ≠ f then 1 else F C i

lemma erase_flat (hB : GIsSkew B) (hu : Universal B f) (hF : Flat F B) : Flat (erase f F) B := by
  classical
  have sk : ∀ C, Reach B C → GIsSkew C := by
    rintro _ ⟨w,rfl⟩; exact hB.gmutateSeq w
  have pivot : ∀ C, Reach B C → ∀ i, i ≠ f → (ZeroAt (gmutate i C) f ↔ ZeroAt C f) := by
    intro C hC i hi
    refine ⟨fun h => ?_, zero_step (sk C hC) hi⟩
    simpa using zero_step ((sk C hC).gmutate i) hi h
  constructor
  · intro C hC i
    by_cases hi : i = f
    · simp [erase,hi,hF.back C hC]
    by_cases hz : ZeroAt C f <;> simp [erase, hi,pivot C hC i hi,hz,hF.back C hC]
  · intro C hC i j he h0
    have hi : i ≠ f := by rintro rfl; exact hu C hC j (Ne.symm he) h0
    have hj : j ≠ f := by
      rintro rfl; apply hu C hC i he
      rw [sk C hC i j,h0,neg_zero]
    by_cases hz : ZeroAt C f <;>
      simp [erase, hi,hj, pivot C hC i hi,pivot C hC j hj,hz,hF.square C hC i j he h0]

lemma erased_off (F : Edge ι G) (hB : GIsSkew B) (hz : ZeroAt B f)
    {ks : List ι} (hks : f ∉ ks) : path (erase f F) B ks = 1 := by
  induction ks generalizing B with
  | nil => rfl
  | cons k ks ih =>
    rw [List.mem_cons,not_or] at hks
    have h := Ne.symm hks.1
    rw [path,ih (hB.gmutate k) (zero_step hB h hz) hks.2]
    simp [erase,hz,h]

lemma erased_all (hF : Flat F s.B) (hu : Universal s.B f)
    (hs : Good (fun _ => True) s) (hz : ZeroAt s.B f)
    (hv : s.v f = 0) (hp : ∀ i, i ≠ f → 0 < s.v i) (hi : ∀ k, Inc s k)
    (hn : ∃ a, a ≠ f) {ks : List ι} (he : gmutateSeq ks s.B = s.B) :
    path (erase f F) s.B ks = 1 := by
  have hnn : ∀ i, 0 ≤ s.v i := by
    intro i; by_cases h : i = f
    · rw [h,hv]
    · exact (hp i h).le
  obtain ⟨w,hw,hr,hred⟩ := normalize_reduces hs hnn (fun k _ => hi k) ks (fun _ _ => trivial)
  have hm : (s.run w).B = s.B := by rw [hr,St.run_B,he]
  have h0 : (s.run w).v f = 0 := by
    apply hz
    nth_rw 1 [← hm]
    exact funext fun j => (hs.run hw.active).ker j trivial
  rw [flat_reduces hs.skew (erase_flat hs.skew hu hF) hred]
  apply erased_off _ hs.skew hz
  intro hmem
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hmem
  have hpre := hw.v_le f
  have hzero : (s.run l).v f = 0 := le_antisymm (hpre.2.trans h0.le) (hv.ge.trans hpre.1)
  obtain ⟨a,ha⟩ := hn
  have hu' := hu (s.run l).B ⟨l,(St.run_B _ _).symm⟩ a ha
  have hnn' : ∀ j, 0 ≤ (s.run l).v j := fun j => (hnn j).trans (hw.v_le j).1
  have hb : 0 < budget (s.run l).B (s.run l).v f :=
    lt_of_lt_of_le (mul_pos (abs_pos.mpr hu') ((hp a ha).trans_le (hw.v_le a).1))
      (abs_mul_le_budget ((hs.run (fun _ _ => trivial)).ker f trivial) hnn' a)
  rw [St.run_append,St.run_cons] at h0
  rw [NonDecPath.append_iff] at hw
  have hg := hw.2.2.2.v_le_run f
  rw [St.mut_v_self,hzero] at hg
  omega

lemma unerase (F : Edge ι G) (f : ι) (B : Matrix ι ι ℤ) (w : List ι)
    (h : ∀ a b : List ι, w = a++b → ¬ZeroAt (gmutateSeq a B) f) :
    path (erase f F) B w = path F B w := by
  induction w generalizing B with
  | nil => rfl
  | cons k w ih =>
    have hstart : ¬ZeroAt B f := h [] _ rfl
    have htail : ∀ a b, w = a++b → ¬ZeroAt (gmutateSeq a (gmutate k B)) f := by
      rintro a b rfl; exact h (k::a) b rfl
    rw [path,path,ih _ htail]
    simp [erase,hstart]

/-- A loop with nonidentity holonomy must have a prefix ending in the zero slice. -/
theorem loop_hits_zero (hF : Flat F s.B) (hu : Universal s.B f)
    (hs : Good (fun _ => True) s) (hz : ZeroAt s.B f)
    (hv : s.v f = 0) (hp : ∀ i, i ≠ f → 0 < s.v i) (hi : ∀ k, Inc s k)
    (hn : ∃ a, a ≠ f) (hc : Reach s.B C) (w : List ι) (hw : gmutateSeq w C = C)
    (hne : path F C w ≠ 1) : ∃ a b : List ι, w = a++b ∧ ZeroAt (gmutateSeq a C) f := by
  obtain ⟨u,rfl⟩ := hc
  have hall := fun {ks : List ι} => erased_all hF hu hs hz hv hp hi hn (ks := ks)
  have h1 := hall (ks := u ++ u.reverse) (by rw [gmutateSeq_append,gmutateSeq_reverse])
  have h2 := hall (ks := u ++ (w ++ u.reverse)) (by
    rw [gmutateSeq_append,gmutateSeq_append,hw,gmutateSeq_reverse])
  rw [path_append] at h1
  rw [path_append,path_append _ _ w,hw] at h2
  have h3 := mul_right_cancel (mul_left_cancel (h2.trans h1.symm) |>.trans (one_mul _).symm)
  by_contra! hh
  apply hne
  rw [← unerase F f _ w hh]
  exact h3

end Tang.LoopGate
#print axioms Tang.LoopGate.loop_hits_zero
