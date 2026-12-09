import QuiverMutation.FeST.Enum.Search
import QuiverMutation.FeST.Exceptional
import QuiverMutation.ConnMut

/-!
# The induction frame for certified enumerations (SURF4)

* `exists_connOn`: a connected quiver on `n` vertices has a connected full subquiver of every order `1 ≤ k ≤ n`
  (grow by one neighbour at a time); `exists_perm_init_conn`: after relabelling, deleting the last vertex
  keeps a connected quiver.
* `transport` ([FeST, Lemma 6.4] in the form needed here): if `init B` (the full subquiver on the first `m`
  vertices) is mutation equivalent to `R`, some `B'` mutation equivalent to `B` has `init B' = R`.
* `enum_step`: classification up to mutation at order `m` plus certified extensions of the representatives
  give the classification at order `m + 1`.
-/

namespace QuiverMutation.FeST.Enum

open QuiverMutation QuiverMutation.FeST QuiverMutation.FeST.Cert

/-! ### Transfer along mutation equivalence -/

lemma MutEquiv.refl' {n : ℕ} (B : Mat n) : MutEquiv B B := ⟨[], 1, rfl⟩

lemma mutEquiv_relabel {n : ℕ} (B : Mat n) (π : Equiv.Perm (Fin n)) : MutEquiv B (relabel π B) :=
  ⟨[], π.symm, (relabel_symm π B).symm⟩

lemma me_isSkew {n : ℕ} {B B' : Mat n} (h : MutEquiv B B') (hB : IsSkew B) : IsSkew B' := by
  obtain ⟨ks, π, hks⟩ := h
  have h1 : B' = relabel π.symm (mutateSeq ks B) := by rw [hks, relabel_symm]
  rw [h1]; intro i j; exact mutateSeq_isSkew ks hB _ _

lemma me_qconn {n : ℕ} {B B' : Mat n} (h : MutEquiv B B') (hB : QConn B) : QConn B' := by
  obtain ⟨ks, π, hks⟩ := h
  exact isConnected_of_mutateSeq_eq hB hks

lemma me_mutFinite {n : ℕ} {B B' : Mat n} (h : MutEquiv B B') (hB : MutFinite B) : MutFinite B' := by
  obtain ⟨ks, π, hks⟩ := h.symm
  exact MutFinite.of_gmutateSeq_eq ks π hks hB

lemma me_decomposable {n : ℕ} {B B' : Mat n} (h : MutEquiv B B') (hB' : Decomposable B') :
    Decomposable B := by
  obtain ⟨ks, π, hks⟩ := h.symm
  have h1 := (hB'.gmutateSeq ks).grelabel π.symm
  have h2 : Tang.grelabel π.symm (Tang.gmutateSeq ks B') = B := by
    rw [← Tang.mutateSeq_eq_gmutateSeq, hks]; exact relabel_symm π B
  rwa [h2] at h1

/-! ### Connected full subquivers -/

/-- `U` spans a connected full subquiver of `B`. -/
def ConnOn {n : ℕ} (B : Mat n) (U : Finset (Fin n)) : Prop :=
  ∀ a ∈ U, ∀ b ∈ U, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ B x y ≠ 0) a b

lemma ConnOn.add {n : ℕ} {B : Mat n} (hB : IsSkew B) {U : Finset (Fin n)} (hU : ConnOn B U) {u w : Fin n}
    (hu : u ∈ U) (huw : B u w ≠ 0) : ConnOn B (insert w U) := by
  have mono : ∀ a b, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ B x y ≠ 0) a b →
      Relation.ReflTransGen (fun x y => x ∈ insert w U ∧ y ∈ insert w U ∧ B x y ≠ 0) a b := by
    intro a b h
    exact Relation.ReflTransGen.mono (fun x y hxy => ⟨Finset.mem_insert_of_mem hxy.1,
      Finset.mem_insert_of_mem hxy.2.1, hxy.2.2⟩) h
  have hwu : B w u ≠ 0 := by rw [hB]; exact neg_ne_zero.2 huw
  intro a ha b hb
  rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.head ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hu, hwu⟩
      (mono _ _ (hU u hu b hb'))
  · exact Relation.ReflTransGen.tail (mono _ _ (hU a ha' u hu))
      ⟨Finset.mem_insert_of_mem hu, Finset.mem_insert_self _ _, huw⟩
  · exact mono _ _ (hU a ha' b hb')

/-- A connected quiver has connected full subquivers of every order. -/
theorem exists_connOn {n : ℕ} {B : Mat n} (hB : IsSkew B) (hc : QConn B) :
    ∀ k, 1 ≤ k → k ≤ n → ∃ U : Finset (Fin n), U.card = k ∧ ConnOn B U := by
  intro k hk1 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine ⟨{⟨0, by omega⟩}, by simp, ?_⟩
      intro a ha b hb
      simp only [Finset.mem_singleton] at ha hb
      subst ha hb; exact Relation.ReflTransGen.refl
    · obtain ⟨U, hUc, hU⟩ := ih hk (by omega)
      have hne : U.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨a, ha⟩ := hne
      have : ∃ b, b ∉ U := by
        by_contra h; push_neg at h
        have : U = Finset.univ := Finset.eq_univ_of_forall h
        rw [this, Finset.card_univ, Fintype.card_fin] at hUc; omega
      obtain ⟨b, hb⟩ := this
      obtain ⟨u, w, hu, hw, huw⟩ := exists_edge_out hc (· ∈ U) ha hb
      refine ⟨insert w U, by rw [Finset.card_insert_of_notMem hw, hUc], hU.add hB hu huw⟩

lemma qconn_of_connOn {m n : ℕ} {B : Mat n} {U : Finset (Fin n)} (hU : ConnOn B U) (f : Fin m → Fin n)
    (hf : Function.Injective f) (hrange : ∀ x, x ∈ U ↔ ∃ i, f i = x) :
    QConn (fun i j => B (f i) (f j)) := by
  intro i j
  have key : ∀ y, Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ B x y ≠ 0) (f i) y →
      ∀ j, f j = y → Relation.ReflTransGen (fun a b => (fun i j => B (f i) (f j)) a b ≠ 0) i j := by
    intro y hy
    induction hy with
    | refl => intro j hj; rw [hf hj]
    | @tail y z _ hyz ih =>
      intro j hj
      obtain ⟨j', hj'⟩ := (hrange y).1 hyz.1
      refine Relation.ReflTransGen.tail (ih j' hj') ?_
      show B (f j') (f j) ≠ 0
      rw [hj', hj]; exact hyz.2.2
  exact key (f j) (hU _ ((hrange _).2 ⟨i, rfl⟩) _ ((hrange _).2 ⟨j, rfl⟩)) j rfl

/-- The full subquiver on the first `m` vertices. -/
def init {m : ℕ} (B : Mat (m + 1)) : Mat m := fun i j => B i.castSucc j.castSucc

/-- **Graph lemma**: after relabelling, deleting the last vertex of a connected quiver keeps it connected. -/
theorem exists_perm_init_conn {m : ℕ} (hm : 1 ≤ m) {B : Mat (m + 1)} (hB : IsSkew B) (hc : QConn B) :
    ∃ π : Equiv.Perm (Fin (m + 1)), QConn (init (relabel π B)) := by
  obtain ⟨U, hUc, hU⟩ := exists_connOn hB hc m hm (by omega)
  have : ∃ v, v ∉ U := by
    by_contra h; push_neg at h
    have : U = Finset.univ := Finset.eq_univ_of_forall h
    rw [this, Finset.card_univ, Fintype.card_fin] at hUc; omega
  obtain ⟨v, hv⟩ := this
  have hUe : U = Finset.univ.erase v := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.2 ⟨fun h => hv (h ▸ hx), Finset.mem_univ _⟩) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hUc]; omega
  refine ⟨Equiv.swap v (Fin.last m), ?_⟩
  have hinj : Function.Injective (fun i : Fin m => Equiv.swap v (Fin.last m) i.castSucc) :=
    (Equiv.injective _).comp (Fin.castSucc_injective m)
  refine qconn_of_connOn hU _ hinj (fun x => ?_)
  rw [hUe, Finset.mem_erase]
  constructor
  · rintro ⟨hxv, -⟩
    have hx : Equiv.swap v (Fin.last m) x ≠ Fin.last m := by
      intro h; apply hxv
      have := congrArg (Equiv.swap v (Fin.last m)) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
    refine ⟨⟨(Equiv.swap v (Fin.last m) x).1, ?_⟩, ?_⟩
    · have := (Equiv.swap v (Fin.last m) x).2
      have h2 : (Equiv.swap v (Fin.last m) x).1 ≠ m := fun h => hx (Fin.ext h)
      omega
    · simp only [Fin.castSucc_mk, Fin.eta, Equiv.swap_apply_self]
  · rintro ⟨i, rfl⟩
    refine ⟨fun h => ?_, Finset.mem_univ _⟩
    have := congrArg (Equiv.swap v (Fin.last m)) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    exact Fin.castSucc_ne_last i this

/-! ### Transport (Lemma 6.4) -/

/-- Extension of a permutation of `Fin m` fixing the last vertex of `Fin (m + 1)`. -/
def liftPerm {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm

@[simp] lemma liftPerm_castSucc {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPerm π i.castSucc = (π i).castSucc := by
  simp [liftPerm, finSuccEquivLast_castSucc, finSuccEquivLast_symm_some]

lemma init_mutateSeq {m : ℕ} (B : Mat (m + 1)) (ks : List (Fin m)) :
    init (mutateSeq (ks.map Fin.castSucc) B) = mutateSeq ks (init B) := by
  have := gmutateSeq_submatrix (Fin.castSuccEmb (n := m)) B ks
  rw [← Tang.mutateSeq_eq_gmutateSeq, ← Tang.mutateSeq_eq_gmutateSeq] at this
  exact this.symm

theorem transport {m : ℕ} {B : Mat (m + 1)} {R : Mat m} (h : MutEquiv (init B) R) :
    ∃ B' : Mat (m + 1), MutEquiv B B' ∧ init B' = R := by
  obtain ⟨ks, π, hks⟩ := h
  set M := mutateSeq (ks.map Fin.castSucc) B with hM
  refine ⟨relabel (liftPerm π.symm) M, ⟨ks.map Fin.castSucc, (liftPerm π.symm).symm, ?_⟩, ?_⟩
  · rw [relabel_relabel, Equiv.symm_trans_self]; rfl
  · have h1 : init M = relabel π R := by rw [hM, init_mutateSeq, hks]
    funext a b
    have := congrFun (congrFun h1 (π.symm a)) (π.symm b)
    simp only [init, relabel_apply, Equiv.apply_symm_apply] at this
    simp only [init, relabel_apply, liftPerm_castSucc]
    exact this

/-! ### The induction step -/

/-- Classification at order `m` (connected, entries in `[-2, 2]`, mutation-finite) up to mutation. -/
def Classified (m : ℕ) (reps : List ℕ) : Prop :=
  ∀ R : Mat m, IsSkew R → QConn R → (∀ i j, |R i j| ≤ 2) → MutFinite R → ∃ c ∈ reps, MutEquiv R (dec m c)

/-- Certified extensions of all representatives of order `m`. -/
def Extends (m : ℕ) (reps reps' : List ℕ) : Prop :=
  ∀ c ∈ reps, ∀ B : Mat (m + 1), IsSkew B → QConn B → (∀ i j : Fin m, B i.castSucc j.castSucc = dec m c i j) →
    MutFinite B → ∃ cT ∈ reps', MutEquiv B (dec (m + 1) cT)

theorem enum_step {m : ℕ} (hm : 2 ≤ m) {reps reps' : List ℕ} (hprev : Classified m reps)
    (hext : Extends m reps reps') : Classified (m + 1) reps' := by
  intro B hB hc _ hf
  obtain ⟨π, hπ⟩ := exists_perm_init_conn (by omega) hB hc
  set B1 := relabel π B with hB1
  have e1 : MutEquiv B B1 := mutEquiv_relabel B π
  have hB1s : IsSkew B1 := me_isSkew e1 hB
  have hB1c : QConn B1 := me_qconn e1 hc
  have hB1f : MutFinite B1 := me_mutFinite e1 hf
  have h2 := abs_le_two_of_mutFinite hB1s hB1c (by omega) hB1f
  have hRf : MutFinite (init B1) := by
    have := hB1f.submatrix (Fin.castSuccEmb (n := m))
    exact this
  obtain ⟨c, hc', hR⟩ := hprev (init B1) (fun i j => hB1s _ _) hπ (fun i j => h2 _ _) hRf
  obtain ⟨B2, e2, hB2⟩ := transport hR
  obtain ⟨cT, hcT, e3⟩ := hext c hc' B2 (me_isSkew e2 hB1s) (me_qconn e2 hB1c)
    (fun i j => congrFun (congrFun hB2 i) j) (me_mutFinite e2 hB1f)
  exact ⟨cT, hcT, e1.trans (e2.trans e3)⟩

end QuiverMutation.FeST.Enum
