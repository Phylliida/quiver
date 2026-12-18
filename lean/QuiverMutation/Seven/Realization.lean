import QuiverMutation.Seven.Critical

/-! # Separating the realization question from the affine type check

For a mutation-acyclic input, one admissible symmetric PSD companion of
corank one forces affine type, without any graph conditions. Thus the
remaining direction in the local criterion is precisely realization. -/
namespace QuiverMutation.Seven
open FiniteType
open scoped Matrix
variable {n : ℕ} {Q B S : Mat n}

lemma seed_span (sk : IsSkew Q) (up : UpperLabelled Q) (ks : List (Fin n)) (x : Vec n) :
    ∃ y : Vec n, ∑ i, y i • (seedOf Q ks).cvec i = x := by
  induction ks using List.reverseRecOn with
  | nil =>
    have hc : (seedOf Q []).cvec = simple := by
      funext a;ext j;simp [Seed.cvec,simple,Pi.single_apply,Matrix.one_apply,eq_comm]
    refine ⟨x,?_⟩;rw [hc]; funext j;simp [simple,Pi.single_apply]
  | append_singleton ks k ih =>
    obtain ⟨y,rfl⟩ := ih
    let t := seedOf Q ks
    have sc := cvec_signCoherent sk up ks k
    let N := Finset.univ.erase k
    let z := Function.update y k (∑ i ∈ N, mcoef t k i * y i - y k)
    refine ⟨z,?_⟩
    rw [seedOf_append_singleton]
    change (∑ i, z i • (t.mutate k).cvec i) = ∑ i, y i • t.cvec i
    have step (i) (hi : i ∈ N) : z i • (t.mutate k).cvec i =
        y i • t.cvec i + (mcoef t k i * y i) • t.cvec k := by
      have ne := Finset.ne_of_mem_erase hi
      rw [cvec_mutate _ _ sc ne,show z i = y i from Function.update_of_ne ne _ _,smul_add,smul_smul,mul_comm]
    rw [←Finset.add_sum_erase _ _ (Finset.mem_univ k),←Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_congr rfl step,Finset.sum_add_distrib,← Finset.sum_smul,cvec_mutate_k',smul_neg]
    dsimp only [z,N];rw [Function.update_self,sub_smul];abel

theorem psd_of_seed_signing (sk : IsSkew Q) (up : UpperLabelled Q) {ks : List (Fin n)}
    {π : Equiv.Perm (Fin n)} (e : mutateSeq ks Q = relabel π B) (a : Admissible S B)
    (s : ∀ i j, S i j = S j i) (p : IsPSD S) : IsPSD (cartan Q) := by
  have ad := cGram_admissible sk up ks
  rw [seedOf_B,e] at ad
  have sy : ∀ i j, cGram Q ks i j = cGram Q ks j i :=
    fun _ _ => bil_comm (isCartanLike_cartan sk) _ _
  have q := mutateSeq_isSkew ks sk
  rw [e] at q
  obtain ⟨u,_,z⟩ := admissible_unique q (admissible_relabel a π) ad (fun i j => s _ _) sy
  intro x
  obtain ⟨y,rfl⟩ := seed_span sk up ks x
  let v : Vec n := fun i => u i * y i
  have eq : bil (cGram Q ks) y y = bil (relabel π S) v v := by
    rw [bil_eq_sum,bil_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [z];dsimp [v];ring
  rw [←bil_cGram,eq,bil_relabel];exact p _

theorem affine_of_realization (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (ma : MutationAcyclic B) (a : Admissible S B) (s : ∀ i j, S i j = S j i)
    (p : IsPSD S) (one : corank S = 1) : AffineClass B := by
  obtain ⟨Q,ks,π,sq,up,e,m⟩ := exists_acyclic_seed sk ma
  refine (affine_iff_everywhere sk co hn).mpr ⟨(everywhere_iff sk co hn).mpr
    ⟨Q,sq,up,psd_of_seed_signing sq up e a s p,m⟩,?_⟩
  exact fun h => ((corank_one_iff s p).mp one).2 ((positive_iff_twoFinite sk a s).mpr h)

lemma AffineClass.ma (aff : AffineClass B) : MutationAcyclic B := by
  obtain ⟨Q,_,up,_,ks,π,h⟩ := aff
  exact ⟨ks,h.symm ▸ (isAcyclic_relabel_iff π Q).mpr up.isAcyclic⟩

theorem local_iff_ma (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (h : LocalAffine B) : AffineClass B ↔ MutationAcyclic B := by
  obtain ⟨⟨S,a,s,p,k⟩,_⟩ := h
  exact ⟨AffineClass.ma, fun t => affine_of_realization sk co hn t a s p k⟩

/-- In particular every occurrence of a forbidden pattern at a signed
PSD corank-one input is a certificate of mutation-cyclicity. -/
theorem forbidden_not_ma (sk : IsSkew B) (co : IsConnected B) (hn : 0 < n)
    (a : Admissible S B) (s : ∀ i j, S i j = S j i) (p : IsPSD S) (one : corank S = 1)
    (bad : Patterns.Forbidden B) : ¬ MutationAcyclic B :=
  fun ma => (theorem_3_1_forward sk co hn (affine_of_realization sk co hn ma a s p one)).2 bad
end QuiverMutation.Seven
