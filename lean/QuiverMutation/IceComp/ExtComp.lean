import QuiverMutation.IceComp.Ext
import Mathlib.Computability.RE

/-!
# `WP(E) ≤_T WP(J)` (`ICEC-PROOF.md` Lemma 8.4 (e))

**`nmem_le_kmem`**: membership in `N` is Turing reducible to membership in `K = ⟨⟨R_J⟩⟩`. Equality in the free
group `F` is decided through the faithful representation `φ : F → SL₂(ℤ)` (`wmatF`).
-/

namespace IceComp

open QuiverMutation Tang Encodable

variable {k : ℕ}

/-- The matrix of a word, as a left fold. -/
def wmatF (w : LW k) : Mat 2 := w.foldl (fun M q => M * (Rk k).wletter q) 1

lemma wmatF_eq (w : LW k) : wmatF w = (Rk k).wmat w := by
  have key : ∀ (w : LW k) (M : Mat 2), w.foldl (fun M q => M * (Rk k).wletter q) M = M * (Rk k).wmat w := by
    intro w
    induction w with
    | nil => intro M; simp [RepJ.wmat]
    | cons q w ih =>
      intro M
      rw [List.foldl_cons, ih]
      simp [RepJ.wmat, Matrix.mul_assoc]
  rw [wmatF, key, Matrix.one_mul]

lemma mk_eq_of_wmatF {w w' : LW k} (h : wmatF w = wmatF w') : FreeGroup.mk w = FreeGroup.mk w' := by
  rw [wmatF_eq, wmatF_eq, (Rk k).wmat_eq_phi, (Rk k).wmat_eq_phi] at h
  exact (Rk k).phi_injective (Subtype.ext h)

lemma primrec_wmatF : Primrec (wmatF : LW k → Mat 2) := by
  have hl : Primrec fun q : Ltr k × Bool => ((Rk k).wletter q : Mat 2) := Primrec.dom_finite _
  exact Primrec.list_foldl Primrec.id (Primrec.const 1)
    (pr_mul (Primrec.fst.comp Primrec.snd) (hl.comp (Primrec.snd.comp Primrec.snd))).to₂

lemma primrec_invA {A : Type} [Primcodable A] : Primrec (invA : AWord A → AWord A) :=
  Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.not.comp (Primrec.snd.comp Primrec.snd))).to₂)

variable (R : List (WordProblem.Word k))

lemma primrec_prodE : Primrec (prodE R) := by
  have hm : Primrec fun p : Fin (nR R) × Bool => if p.2 then rwJ R p.1 else invA (rwJ R p.1) :=
    Primrec.dom_finite _
  have hx : Primrec (exW R) :=
    Primrec.list_append.comp (Primrec.list_append.comp Primrec.fst (hm.comp Primrec.snd))
      (primrec_invA.comp Primrec.fst)
  exact Primrec.list_flatMap Primrec.id (hx.comp Primrec.snd).to₂

lemma foldl_add_sum {β : Type*} (f : β → Fin (nR R) → ℤ) :
    ∀ (l : List β) (a : Fin (nR R) → ℤ), l.foldl (fun acc x => acc + f x) a = a + (l.map f).sum
  | [], a => by simp
  | x :: l, a => by rw [List.foldl_cons, foldl_add_sum f l, List.map_cons, List.sum_cons, add_assoc]

lemma primrec_cvec : Primrec (cvec R) := by
  have ht : Primrec fun p : Fin (nR R) × Bool => (bs p.2 • Pi.single p.1 (1 : ℤ) : Fin (nR R) → ℤ) :=
    Primrec.dom_finite _
  refine (Primrec.list_foldl Primrec.id (Primrec.const (0 : Fin (nR R) → ℤ))
    (primrec_vadd (Primrec.fst.comp Primrec.snd) (ht.comp (Primrec.snd.comp (Primrec.snd.comp
      Primrec.snd)))).to₂).of_eq fun e => ?_
  have := foldl_add_sum R (fun x : LW k × Fin (nR R) × Bool => (bs x.2.2 • Pi.single x.2.1 (1 : ℤ) :
    Fin (nR R) → ℤ)) e 0
  rw [zero_add] at this
  exact this

/-- One step of the expression search. -/
def srch (w : LW k) (n : ℕ) : Option (Fin (nR R) → ℤ) :=
  (decode (α := Exs R) n).bind fun e => if wmatF (prodE R e) = wmatF w then some (cvec R e) else none

lemma primrec_srch : Primrec₂ (srch R) := by
  refine Primrec.option_bind (Primrec.decode.comp Primrec.snd) ?_
  refine (Primrec.ite (Primrec.eq.comp (primrec_wmatF.comp ((primrec_prodE R).comp Primrec.snd))
    (primrec_wmatF.comp (Primrec.fst.comp Primrec.fst))) (Primrec.option_some.comp
      ((primrec_cvec R).comp Primrec.snd)) (Primrec.const none)).to₂

/-- The membership test for `Λ = ker ψ` (a fixed table). -/
noncomputable def fL : (Fin (nR R) → ℤ) → Bool := Classical.choose (addSubgroup_dec (nR R) (psi R).ker)

lemma fL_spec : Primrec (fL R) ∧ ∀ c, fL R c = true ↔ c ∈ (psi R).ker :=
  Classical.choose_spec (addSubgroup_dec (nR R) (psi R).ker)

/-- The final stage: if `v ∈ K`, search an expression and test its exponent vector. -/
noncomputable def gE (w : LW k) (s : Bool) : Part Bool :=
  cond s ((Nat.rfindOpt (srch R w)).map (fL R)) (Part.some false)

/-- **Lemma 8.4 (e)**: `N`-membership is Turing reducible to `K`-membership (the word problem of `J`). -/
theorem nmem_le_kmem :
    TuringReducible (CEFam.chiP fun w : LW k => FreeGroup.mk w ∈ NsubJ (TL R))
      (CEFam.chiP fun w : LW k => FreeGroup.mk w ∈ KJ R) := by
  classical
  have hg : Partrec₂ (gE R) := by
    refine Partrec.cond Computable.snd ?_ (Computable.const _).partrec
    exact Partrec.map (Partrec.rfindOpt ((primrec_srch R).to_comp.comp
      (Computable.fst.comp Computable.fst) Computable.snd).to₂) ((fL_spec R).1.to_comp.comp Computable.snd).to₂
  refine turing_of_fold (β := LW k) (γ := Unit) (σ := Bool) (fun w => decide (FreeGroup.mk w ∈ KJ R))
    (fun q => by simp) (fun _ => [()]) (fun _ => false) (fun w _ _ => w) (fun _ _ _ ans => ans) (gE R)
    (Computable.const _) (Computable.const _) Computable.fst
    (Computable.snd.comp (Computable.snd.comp Computable.snd)) hg fun w => ?_
  simp only [ofold, List.foldl_cons, List.foldl_nil]
  by_cases hK : FreeGroup.mk w ∈ KJ R
  · rw [decide_eq_true hK]
    obtain ⟨e₀, he₀⟩ := exists_expr R hK
    have hdom : (Nat.rfindOpt (srch R w)).Dom := by
      rw [Nat.rfindOpt_dom]
      refine ⟨encode e₀, cvec R e₀, ?_⟩
      simp only [srch, encodek, Option.bind_some]
      rw [if_pos (by rw [wmatF_eq, wmatF_eq, (Rk k).wmat_eq_phi, (Rk k).wmat_eq_phi, he₀])]
      rfl
    obtain ⟨c, hc⟩ := Part.dom_iff_mem.1 hdom
    refine ⟨fL R c, Part.mem_map _ hc, ?_⟩
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hc
    simp only [srch] at hn
    rcases hd : decode (α := Exs R) n with _ | e
    · rw [hd] at hn; simp at hn
    · rw [hd, Option.bind_some] at hn
      split_ifs at hn with heq
      · simp at hn; subst hn
        rw [(fL_spec R).2, nmem_iff R (mk_eq_of_wmatF heq)]
      · simp at hn
  · rw [decide_eq_false hK]
    exact ⟨false, Part.mem_some _, by simp only [Bool.false_eq_true, false_iff]; exact fun h => hK (N_le_K R h)⟩

end IceComp
