import QuiverMutation.CMatDichotomy.COnly
import QuiverMutation.DecideExp

/-!
# Primitive recursive building blocks for the certificate checker

Mathlib's `Primrec` / `PrimrecPred` for the pieces of `Certificate.check` (`Checker.lean`):

* finite quantifiers over a `Fintype` index (`primrecPred_exists_fintype`, `primrecPred_forall_fintype`),
  bounded search over a primitive recursive list (`primrecPred_exists_mem`);
* integer comparisons (`primrecPred_int_le`, `primrecPred_int_lt`);
* vectors and matrices: `mulVec`, `vecMul`, `dotProduct`, `cartan`, `reflMat`, `reflProd`, `coxeter`;
* the root descent `rootDescent` (as an iteration, `rootDescent_eq_iterate`) and `isRealRootB`.
-/

namespace CompMA

open QuiverMutation Tang KDesc CMatDichotomy Matrix

variable {n : ℕ} {α β : Type*} [Primcodable α] [Primcodable β]

/-! ### Predicates: constants, finite quantifiers, bounded search -/

theorem primrecPred_const (P : Prop) : PrimrecPred fun _ : α => P := by
  classical exact ⟨inferInstance, Primrec.const (decide P)⟩

/-- A finite existential of primitive recursive predicates is primitive recursive. -/
theorem primrecPred_exists_fintype {γ : Type*} [Fintype γ] {R : α → γ → Prop}
    (h : ∀ c, PrimrecPred fun a => R a c) : PrimrecPred fun a => ∃ c, R a c := by
  have hl : ∀ l : List γ, PrimrecPred fun a => ∃ c ∈ l, R a c := by
    intro l
    induction l with
    | nil => exact (primrecPred_const False).of_eq fun a => by simp
    | cons c l ih => exact ((h c).or ih).of_eq fun a => by simp
  exact (hl Finset.univ.toList).of_eq fun a => by simp

/-- A finite universal of primitive recursive predicates is primitive recursive. -/
theorem primrecPred_forall_fintype {γ : Type*} [Fintype γ] {R : α → γ → Prop}
    (h : ∀ c, PrimrecPred fun a => R a c) : PrimrecPred fun a => ∀ c, R a c :=
  (primrecPred_exists_fintype fun c => (h c).not).not.of_eq fun a => by simp

theorem primrecPred_imp {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a → q a :=
  (hp.not.or hq).of_eq fun a => by tauto

/-- Search of a primitive recursive predicate over a primitive recursive list. -/
theorem primrecPred_exists_mem {L : α → List β} {R : α → β → Prop} (hL : Primrec L)
    (hR : PrimrecPred fun p : α × β => R p.1 p.2) : PrimrecPred fun a => ∃ b ∈ L a, R a b := by
  have h1 : PrimrecRel fun (b : β) (a : α) => R a b := hR.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact PrimrecRel.comp (PrimrecRel.exists_mem_list h1) hL Primrec.id

theorem primrecPred_bool {f : α → Bool} (hf : Primrec f) : PrimrecPred fun a => f a = true :=
  Primrec.eq.comp hf (Primrec.const true)

/-! ### Integers -/

theorem primrecPred_int_le {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ≤ g a :=
  (Primrec.eq.comp (primrec_int_toNat.comp (hf.int_sub hg)) (Primrec.const 0)).of_eq fun a => by
    simp only [Int.toNat_eq_zero, sub_nonpos]

theorem primrecPred_int_lt {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a < g a :=
  (primrecPred_int_le (hf.int_add (Primrec.const 1)) hg).of_eq fun a => by omega

theorem primrecPred_int_eq {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a = g a :=
  Primrec.eq.comp hf hg

theorem primrec_int_abs {f : α → ℤ} (hf : Primrec f) : Primrec fun a => |f a| :=
  (primrec_int_ofNat.comp (primrec_natAbs.comp hf)).of_eq fun _ => Int.natCast_natAbs _

/-! ### Functions out of `Fin n` -/

/-- A function into `Fin n → σ` is primitive recursive if each coordinate is. -/
theorem primrec_fun_of_forall {σ : Type*} [Primcodable σ] {g : α → Fin n → σ}
    (h : ∀ i, Primrec fun a => g a i) : Primrec g :=
  (Primrec.vector_get'.comp (Primrec.vector_ofFn h)).of_eq fun a => by
    funext i; simp

theorem primrec_app {σ : Type*} [Primcodable σ] {g : α → Fin n → σ} (hg : Primrec g) (i : Fin n) :
    Primrec fun a => g a i :=
  Primrec.fin_app.comp hg (Primrec.const i)

/-- A matrix-valued function is primitive recursive if each entry is. -/
theorem primrec_mat_of_forall {M : α → Mat n} (h : ∀ i j, Primrec fun a => M a i j) : Primrec M :=
  primrec_fun_of_forall fun i => primrec_fun_of_forall fun j => h i j

theorem primrec_entry {M : α → Mat n} (hM : Primrec M) (i j : Fin n) : Primrec fun a => M a i j :=
  primrec_app (primrec_app hM i) j

theorem primrec_sum_fin {f : α → Fin n → ℤ} (h : ∀ i, Primrec fun a => f a i) :
    Primrec fun a => ∑ i, f a i :=
  primrec_int_sum (Primrec.fin_curry.1 (primrec_fun_of_forall h))

/-! ### Vectors and matrices -/

section Mats

variable {S M : α → Mat n} {v w : α → Vec n}

theorem primrec_dotProduct (hv : Primrec v) (hw : Primrec w) : Primrec fun a => v a ⬝ᵥ w a :=
  primrec_sum_fin fun i => (primrec_app hv i).int_mul (primrec_app hw i)

theorem primrec_mulVec (hS : Primrec S) (hv : Primrec v) : Primrec fun a => S a *ᵥ v a :=
  primrec_fun_of_forall fun i => primrec_dotProduct (primrec_app hS i) hv

theorem primrec_vecMul (hv : Primrec v) (hS : Primrec S) : Primrec fun a => v a ᵥ* S a :=
  primrec_fun_of_forall fun j =>
    (primrec_sum_fin fun i => (primrec_app hv i).int_mul (primrec_entry hS i j)).of_eq fun _ => rfl

theorem primrec_vecMulVec (hv : Primrec v) (hw : Primrec w) : Primrec fun a => vecMulVec (v a) (w a) :=
  primrec_mat_of_forall fun i j => ((primrec_app hv i).int_mul (primrec_app hw j)).of_eq fun _ => rfl

theorem primrec_matSub (hS : Primrec S) (hM : Primrec M) : Primrec fun a => S a - M a :=
  primrec_mat_of_forall fun i j => ((primrec_entry hS i j).int_sub (primrec_entry hM i j)).of_eq
    fun _ => rfl

theorem primrec_matMul' (hS : Primrec S) (hM : Primrec M) : Primrec fun a => S a * M a :=
  primrec_matMul.comp hS hM

theorem primrec_cartan (hS : Primrec S) : Primrec fun a => cartan (S a) :=
  primrec_mat_of_forall fun i j => by
    by_cases hij : i = j
    · exact (Primrec.const 2).of_eq fun a => by simp [cartan, hij]
    · exact (primrec_int_abs (primrec_entry hS i j)).int_neg.of_eq fun a => by simp [cartan, hij]

theorem primrec_reflMat (hS : Primrec S) (hv : Primrec v) : Primrec fun a => reflMat (S a) (v a) :=
  primrec_matSub (Primrec.const 1) (primrec_vecMulVec hv (primrec_vecMul hv hS))

/-- The product of a fixed list of primitive recursive matrices. -/
theorem primrec_prod_map {γ : Type*} (L : List γ) {f : α → γ → Mat n}
    (h : ∀ c, Primrec fun a => f a c) : Primrec fun a => (L.map (f a)).prod := by
  induction L with
  | nil => exact (Primrec.const 1).of_eq fun a => by simp
  | cons c L ih => exact (primrec_matMul' (h c) ih).of_eq fun a => by simp

theorem primrec_reflProd (hS : Primrec S) {r : α → Fin n → Vec n} (hr : Primrec r) :
    Primrec fun a => reflProd (S a) (r a) :=
  primrec_prod_map (List.finRange n) fun c => primrec_reflMat hS (primrec_app hr c)

theorem primrec_coxeter (hS : Primrec S) : Primrec fun a => coxeter (S a) :=
  primrec_reflProd (primrec_cartan hS) (Primrec.const simple)

end Mats

/-! ### Searching a fixed list -/

theorem primrec_find?_const {γ : Type*} (L : List γ) [Primcodable γ] {p : α → γ → Bool}
    (h : ∀ c, Primrec fun a => p a c) : Primrec fun a => L.find? (p a) := by
  induction L with
  | nil => exact (Primrec.const none).of_eq fun a => by simp
  | cons c L ih =>
    exact (Primrec.cond (h c) (Primrec.const (some c)) ih).of_eq fun a => by
      simp only [List.find?_cons]; cases p a c <;> rfl

theorem primrec_all_const {γ : Type*} (L : List γ) {p : α → γ → Bool}
    (h : ∀ c, Primrec fun a => p a c) : Primrec fun a => L.all (p a) := by
  induction L with
  | nil => exact (Primrec.const true).of_eq fun a => by simp
  | cons c L ih => exact (Primrec.and.comp (h c) ih).of_eq fun a => by simp

/-! ### The root descent as an iteration -/

/-- One step of `rootDescent` from an unfinished state `v`. -/
def rdStepL (S : Mat n) (v : Vec n) : Vec n ⊕ Bool :=
  if ∃ i, v = simple i then .inr true
  else match (List.finRange n).find? (fun i => 0 < (S *ᵥ v) i) with
    | some i => .inl (reflMat S (simple i) *ᵥ v)
    | none => .inr false

/-- One step of `rootDescent`, as a state machine on `Vec n ⊕ Bool` (`inr b`: finished, answer `b`). -/
def rdStep (S : Mat n) : Vec n ⊕ Bool → Vec n ⊕ Bool := Sum.elim (rdStepL S) Sum.inr

/-- The answer of a state (`false` if unfinished). -/
def rdOut : Vec n ⊕ Bool → Bool := Sum.elim (fun _ => false) id

lemma rdStep_iterate_inr (S : Mat n) (b : Bool) : ∀ k, (rdStep S)^[k] (.inr b) = .inr b
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply]; exact rdStep_iterate_inr S b k

theorem rootDescent_eq_iterate (S : Mat n) : ∀ (fuel : ℕ) (v : Vec n),
    rootDescent S fuel v = rdOut ((rdStep S)^[fuel] (.inl v))
  | 0, v => rfl
  | fuel + 1, v => by
    rw [Function.iterate_succ_apply, show rdStep S (.inl v) = rdStepL S v from rfl]
    unfold rootDescent
    by_cases hs : ∃ i, v = simple i
    · simp only [rdStepL, if_pos hs]
      rw [rdStep_iterate_inr]; rfl
    · simp only [rdStepL, if_neg hs]
      rcases hf : (List.finRange n).find? (fun i => decide (0 < (S *ᵥ v) i)) with _ | i
      · simp only
        rw [rdStep_iterate_inr]; rfl
      · simp only
        exact rootDescent_eq_iterate S fuel _

theorem primrec_rdStepL : Primrec₂ (rdStepL : Mat n → Vec n → Vec n ⊕ Bool) := by
  have hc : PrimrecPred fun p : Mat n × Vec n => ∃ i, p.2 = simple i :=
    primrecPred_exists_fintype fun i => Primrec.eq.comp Primrec.snd (Primrec.const (simple i))
  have ho : Primrec fun p : Mat n × Vec n =>
      (List.finRange n).find? (fun i => decide (0 < (p.1 *ᵥ p.2) i)) :=
    primrec_find?_const _ fun i =>
      (primrecPred_int_lt (Primrec.const 0) (primrec_app (primrec_mulVec Primrec.fst Primrec.snd) i)).decide
  have hg : Primrec₂ fun (p : Mat n × Vec n) (i : Fin n) =>
      (Sum.inl (reflMat p.1 (simple i) *ᵥ p.2) : Vec n ⊕ Bool) :=
    Primrec.sumInl.comp (primrec_mulVec (primrec_reflMat (Primrec.fst.comp Primrec.fst)
      ((Primrec.dom_finite simple).comp Primrec.snd)) (Primrec.snd.comp Primrec.fst))
  refine (Primrec.ite hc (Primrec.const (Sum.inr true))
    (Primrec.option_casesOn ho (Primrec.const (Sum.inr false)) hg)).of_eq fun p => ?_
  simp only [rdStepL]
  split_ifs
  · rfl
  · rcases (List.finRange n).find? (fun i => decide (0 < (p.1 *ᵥ p.2) i)) with _ | i <;> rfl

theorem primrec_rdStep : Primrec₂ (rdStep : Mat n → Vec n ⊕ Bool → Vec n ⊕ Bool) :=
  (Primrec.sumCasesOn Primrec.snd (primrec_rdStepL.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    (Primrec.sumInr.comp Primrec.snd).to₂).of_eq fun p => by cases p.2 <;> rfl

theorem primrec_rdOut : Primrec (rdOut : Vec n ⊕ Bool → Bool) :=
  (Primrec.sumCasesOn Primrec.id (Primrec.const false).to₂ Primrec.snd.to₂).of_eq fun x => by
    cases x <;> rfl

theorem primrec_rootDescent {S : α → Mat n} {f : α → ℕ} {v : α → Vec n} (hS : Primrec S)
    (hf : Primrec f) (hv : Primrec v) : Primrec fun a => rootDescent (S a) (f a) (v a) :=
  (primrec_rdOut.comp (Primrec.nat_iterate hf (Primrec.sumInl.comp hv)
    (primrec_rdStep.comp (hS.comp Primrec.fst) Primrec.snd).to₂)).of_eq fun a =>
      (rootDescent_eq_iterate (S a) (f a) (v a)).symm

theorem primrecPred_nonneg {v : α → Vec n} (hv : Primrec v) : PrimrecPred fun a => Nonneg (v a) :=
  primrecPred_forall_fintype fun i => primrecPred_int_le (Primrec.const 0) (primrec_app hv i)

theorem primrecPred_nonpos {v : α → Vec n} (hv : Primrec v) : PrimrecPred fun a => Nonpos (v a) :=
  primrecPred_forall_fintype fun i => primrecPred_int_le (primrec_app hv i) (Primrec.const 0)

theorem primrec_height {v : α → Vec n} (hv : Primrec v) : Primrec fun a => height (v a) :=
  primrec_sum_fin fun i => primrec_app hv i

theorem primrec_vecNeg {v : α → Vec n} (hv : Primrec v) : Primrec fun a => -v a :=
  primrec_fun_of_forall fun i => (primrec_app hv i).int_neg

theorem primrec_isRealRootB {S : α → Mat n} {v : α → Vec n} (hS : Primrec S) (hv : Primrec v) :
    Primrec fun a => isRealRootB (S a) (v a) :=
  (Primrec.ite (primrecPred_nonneg hv)
    (primrec_rootDescent hS (primrec_int_toNat.comp (primrec_height hv)) hv)
    (Primrec.ite (primrecPred_nonpos hv)
      (primrec_rootDescent hS (primrec_int_toNat.comp (primrec_height (primrec_vecNeg hv)))
        (primrec_vecNeg hv))
      (Primrec.const false))).of_eq fun _ => rfl

/-! ### The certificate checker -/

section Check

variable {B0 B : α → Mat n} {r : α → Fin n → Vec n}

theorem primrecPred_isSkew (h0 : Primrec B0) : PrimrecPred fun a => IsSkew (B0 a) :=
  primrecPred_forall_fintype fun i => primrecPred_forall_fintype fun j =>
    primrecPred_int_eq (primrec_entry h0 j i) (primrec_entry h0 i j).int_neg

theorem primrecPred_upperLabelled (h0 : Primrec B0) : PrimrecPred fun a => UpperLabelled (B0 a) :=
  primrecPred_forall_fintype fun i => primrecPred_forall_fintype fun j =>
    primrecPred_imp (primrecPred_const (i < j)) (primrecPred_int_le (Primrec.const 0) (primrec_entry h0 i j))

theorem primrecPred_sameSign {v w : α → Vec n} (hv : Primrec v) (hw : Primrec w) :
    PrimrecPred fun a => SameSign (v a) (w a) :=
  (((primrecPred_nonneg hv).and (primrecPred_nonneg hw)).or
    ((primrecPred_nonpos hv).and (primrecPred_nonpos hw))).of_eq fun _ => Iff.rfl

theorem primrec_bil {S : α → Mat n} {v w : α → Vec n} (hS : Primrec S) (hv : Primrec v) (hw : Primrec w) :
    Primrec fun a => bil (S a) (v a) (w a) :=
  primrec_dotProduct hv (primrec_mulVec hS hw)

/-- **The certificate checker is primitive recursive** (for a fixed permutation `σ`). -/
theorem primrec_check (σ : Equiv.Perm (Fin n)) (h0 : Primrec B0) (hr : Primrec r) (hB : Primrec B) :
    Primrec fun a => (Certificate.mk (B0 a) (r a) σ).check (B a) := by
  have h1 := (primrecPred_isSkew h0).decide
  have h2 := (primrecPred_upperLabelled h0).decide
  have h3 : Primrec fun a => (List.finRange n).all fun c => isRealRootB (cartan (B0 a)) (r a c) :=
    primrec_all_const _ fun c => primrec_isRealRootB (primrec_cartan h0) (primrec_app hr c)
  have h4 : PrimrecPred fun a => ∀ c d : Fin n, c ≠ d → SameSign (r a c) (r a d) →
      bil (cartan (B0 a)) (r a c) (r a d) ≤ 0 :=
    primrecPred_forall_fintype fun c => primrecPred_forall_fintype fun d =>
      primrecPred_imp (primrecPred_const (c ≠ d)) (primrecPred_imp
        (primrecPred_sameSign (primrec_app hr c) (primrec_app hr d))
        (primrecPred_int_le (primrec_bil (primrec_cartan h0) (primrec_app hr c) (primrec_app hr d))
          (Primrec.const 0)))
  have h5 : PrimrecPred fun a => ∀ c d : Fin n, c < d → ¬ (Nonpos (r a c) ∧ Nonneg (r a d)) :=
    primrecPred_forall_fintype fun c => primrecPred_forall_fintype fun d =>
      primrecPred_imp (primrecPred_const (c < d))
        ((primrecPred_nonpos (primrec_app hr c)).and (primrecPred_nonneg (primrec_app hr d))).not
  have h6 : PrimrecPred fun a => reflProd (cartan (B0 a)) (r a) = coxeter (B0 a) :=
    Primrec.eq.comp (primrec_reflProd (primrec_cartan h0) hr) (primrec_coxeter h0)
  have h7 : PrimrecPred fun a => ∀ c d : Fin n, B a (σ c) (σ d) = r a c ⬝ᵥ (B0 a *ᵥ r a d) :=
    primrecPred_forall_fintype fun c => primrecPred_forall_fintype fun d =>
      primrecPred_int_eq (primrec_entry hB (σ c) (σ d))
        (primrec_dotProduct (primrec_app hr c) (primrec_mulVec h0 (primrec_app hr d)))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp h1 h2) h3) h4.decide) h5.decide) h6.decide) h7.decide).of_eq fun _ => rfl

end Check

end CompMA
