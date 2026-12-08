import QuiverMutation.Kac.Fund
import Mathlib.ModelTheory.Algebra.Field.IsAlgClosed
import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing

/-!
# Kac's theorem, S4: transfer to every algebraically closed field

* `phiF B0 α N`: a first-order sentence in the language of rings with `K ⊨ phiF ↔ PhiN K B0 α N` for every
  field `K` (`realize_phiF`): the variables are the entries of `N` matrix representations of dimension `α`;
  indecomposability is "every idempotent endomorphism is `0` or `1`" and isomorphism is "there are mutually
  inverse intertwiners" (polynomial equations in the entries).
* `transfer_sentence`: a sentence true in `\bar F_p` for every prime `p` is true in every algebraically
  closed field (completeness of `ACF_p`, Lefschetz principle; Mathlib).
* `kac_theorem`: **Kac's theorem** over every algebraically closed field.
-/

namespace QuiverMutation.KacThm

open FirstOrder FirstOrder.Language FirstOrder.Ring Matrix ST Gabriel

noncomputable section

variable {n : ℕ} (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ)

/-- Variables for the entries of one matrix representation. -/
abbrev Xv := (q : ST.Arrow B0) × Fin (α q.2.1) × Fin (α q.1)
/-- Variables for the entries of vertexwise matrices. -/
abbrev Ev := (i : Fin n) × Fin (α i) × Fin (α i)
/-- Variables for `N` representations. -/
abbrev Av := Fin N × Xv B0 α
/-- Variables for two vertexwise matrices `g`, `h`. -/
abbrev Wv := Ev α ⊕ Ev α
/-- All variables of the quantifier-free parts. -/
abbrev Vv := Av B0 α N ⊕ Wv α

variable {B0 α N}

/-- The equation `P = Q` as a formula. -/
def eqF {V : Type} (P Q : FreeCommRing V) : Language.ring.Formula V :=
  Term.equal (termOfFreeCommRing P) (termOfFreeCommRing Q)

lemma realize_eqF {K : Type} [CommRing K] [CompatibleRing K] {V : Type} (P Q : FreeCommRing V)
    (v : V → K) : (eqF P Q).Realize v ↔ FreeCommRing.lift v P = FreeCommRing.lift v Q := by
  simp [eqF]

/-- Entry variables. -/
def xV (k : Fin N) (q : ST.Arrow B0) (a : Fin (α q.2.1)) (b : Fin (α q.1)) : FreeCommRing (Vv B0 α N) :=
  FreeCommRing.of (Sum.inl (k, ⟨q, a, b⟩))
def gV (i : Fin n) (a b : Fin (α i)) : FreeCommRing (Vv B0 α N) := FreeCommRing.of (Sum.inr (Sum.inl ⟨i, a, b⟩))
def hV (i : Fin n) (a b : Fin (α i)) : FreeCommRing (Vv B0 α N) := FreeCommRing.of (Sum.inr (Sum.inr ⟨i, a, b⟩))

/-- `E` intertwines the `k`-th and `k'`-th representation. -/
def homF (k k' : Fin N) (E : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    Language.ring.Formula (Vv B0 α N) :=
  Formula.iInf fun x : Xv B0 α =>
    eqF (∑ c, E x.1.2.1 x.2.1 c * xV k x.1 c x.2.2) (∑ c, xV k' x.1 x.2.1 c * E x.1.1 c x.2.2)

/-- `E * E' = C` vertexwise (entries `C i a b`). -/
def prodF (E E' : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N))
    (C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    Language.ring.Formula (Vv B0 α N) :=
  Formula.iInf fun x : Ev α => eqF (∑ c, E x.1 x.2.1 c * E' x.1 c x.2.2) (C x.1 x.2.1 x.2.2)

/-- `E = C` vertexwise. -/
def eqMF (E C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    Language.ring.Formula (Vv B0 α N) :=
  Formula.iInf fun x : Ev α => eqF (E x.1 x.2.1 x.2.2) (C x.1 x.2.1 x.2.2)

/-- The identity pattern. -/
def oneV (i : Fin n) (a b : Fin (α i)) : FreeCommRing (Vv B0 α N) := if a = b then 1 else 0

/-- The `k`-th representation is indecomposable. -/
def indecF (k : Fin N) : Language.ring.Formula (Av B0 α N) := by
  classical
  exact if α = 0 then ⊥ else
    Formula.iAlls (Wv α) ((homF k k gV ⊓ prodF gV gV gV).imp (eqMF gV (fun _ _ _ => 0) ⊔ eqMF gV oneV))

/-- The `k`-th and `k'`-th representations are isomorphic. -/
def isoF (k k' : Fin N) : Language.ring.Formula (Av B0 α N) :=
  Formula.iExs (Wv α) (homF k k' gV ⊓ homF k' k hV ⊓ prodF hV gV oneV ⊓ prodF gV hV oneV)

/-- `N` pairwise non-isomorphic indecomposables. -/
def bodyF : Language.ring.Formula (Av B0 α N) :=
  Formula.iInf (fun k => indecF k) ⊓
    Formula.iInf (fun kk : {kk : Fin N × Fin N // kk.1 ≠ kk.2} => (isoF kk.1.1 kk.1.2).not)

variable (B0 α N) in
/-- The sentence "there are `N` pairwise non-isomorphic indecomposable representations of dimension `α`". -/
def phiF : Language.ring.Sentence :=
  Formula.iExs (Av B0 α N) (bodyF.relabel (Sum.inr : Av B0 α N → Empty ⊕ Av B0 α N))

/-! ### Realization -/

section Realize

variable {K : Type} [Field K] [CompatibleRing K]

/-- The `k`-th representation of a valuation. -/
def repOf (x : Av B0 α N → K) (k : Fin N) : MR K B0 α := fun q => Matrix.of fun a b => x (k, ⟨q, a, b⟩)

/-- The first vertexwise matrix of a valuation. -/
def gOf (w : Wv α → K) : VM K α α := fun i => Matrix.of fun a b => w (Sum.inl ⟨i, a, b⟩)
/-- The second vertexwise matrix of a valuation. -/
def hOf (w : Wv α → K) : VM K α α := fun i => Matrix.of fun a b => w (Sum.inr ⟨i, a, b⟩)

lemma realize_homF (x : Av B0 α N → K) (w : Wv α → K) (k k' : Fin N) (useH : Bool) :
    (homF k k' (if useH then hV else gV)).Realize (Sum.elim x w) ↔
      IsHomM (repOf x k) (repOf x k') (if useH then hOf w else gOf w) := by
  simp only [homF, Formula.realize_iInf, realize_eqF, map_sum, map_mul]
  constructor
  · intro h q
    ext a b
    have := h ⟨q, a, b⟩
    cases useH <;> simpa [xV, gV, hV, repOf, gOf, hOf, Matrix.mul_apply] using this
  · intro h x0
    have := congrFun (congrFun (h x0.1) x0.2.1) x0.2.2
    cases useH <;> simpa [xV, gV, hV, repOf, gOf, hOf, Matrix.mul_apply] using this

lemma realize_prodF (v : Vv B0 α N → K) (E E' C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    (prodF E E' C).Realize v ↔ ∀ i a b, ∑ c, FreeCommRing.lift v (E i a c) * FreeCommRing.lift v (E' i c b) =
      FreeCommRing.lift v (C i a b) := by
  simp only [prodF, Formula.realize_iInf, realize_eqF, map_sum, map_mul]
  exact ⟨fun h i a b => h ⟨i, a, b⟩, fun h x => h x.1 x.2.1 x.2.2⟩

lemma realize_eqMF (v : Vv B0 α N → K) (E C : (i : Fin n) → Fin (α i) → Fin (α i) → FreeCommRing (Vv B0 α N)) :
    (eqMF E C).Realize v ↔ ∀ i a b, FreeCommRing.lift v (E i a b) = FreeCommRing.lift v (C i a b) := by
  simp only [eqMF, Formula.realize_iInf, realize_eqF]
  exact ⟨fun h i a b => h ⟨i, a, b⟩, fun h x => h x.1 x.2.1 x.2.2⟩

lemma lift_oneV (v : Vv B0 α N → K) (i : Fin n) (a b : Fin (α i)) :
    FreeCommRing.lift v (oneV i a b) = (1 : Matrix (Fin (α i)) (Fin (α i)) K) a b := by
  unfold oneV
  split_ifs with h
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

lemma realize_indecF (x : Av B0 α N → K) (k : Fin N) :
    (indecF k).Realize x ↔ IsIndec (ofM (repOf x k)) := by
  classical
  rw [isIndec_ofM_iff]
  unfold indecF
  by_cases hα : α = 0
  · simp [hα]
  rw [if_neg hα, Formula.realize_iAlls]
  simp only [hα, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h e he hee
    set w : Wv α → K := Sum.elim (fun y : Ev α => e y.1 y.2.1 y.2.2) (fun _ => 0)
    have hgw : gOf w = e := by funext i; ext a b; rfl
    have h1 := h w
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_sup] at h1
    have hh := (realize_homF (B0 := B0) x w k k false).2 (by simpa [hgw] using he)
    simp only [Bool.false_eq_true, if_false] at hh
    have hp : (prodF gV gV gV).Realize (Sum.elim x w) := by
      rw [realize_prodF]
      intro i a b
      have := congrFun (congrFun (hee i) a) b
      simpa [gV, w, Matrix.mul_apply] using this
    rcases h1 ⟨hh, hp⟩ with h0 | h1
    · left
      rw [realize_eqMF] at h0
      funext i; ext a b
      simpa [gV, w] using h0 i a b
    · right
      rw [realize_eqMF] at h1
      funext i; ext a b
      have := h1 i a b
      rw [lift_oneV] at this
      simpa [gV, w] using this
  · intro h w
    simp only [Formula.realize_imp, Formula.realize_inf, Formula.realize_sup]
    rintro ⟨hh, hp⟩
    have hh' := (realize_homF (B0 := B0) x w k k false).1 (by simpa using hh)
    simp only [Bool.false_eq_true, if_false] at hh'
    rw [realize_prodF] at hp
    have hee : ∀ i, gOf w i * gOf w i = gOf w i := by
      intro i; ext a b
      simpa [gV, gOf, Matrix.mul_apply] using hp i a b
    rcases h (gOf w) hh' hee with h0 | h1
    · left
      rw [realize_eqMF]
      intro i a b
      have := congrFun (congrFun (congrFun h0 i) a) b
      simpa [gV, gOf] using this
    · right
      rw [realize_eqMF]
      intro i a b
      rw [lift_oneV]
      have := congrFun (congrFun (congrFun h1 i) a) b
      simpa [gV, gOf] using this

lemma realize_isoF (x : Av B0 α N → K) (k k' : Fin N) :
    (isoF k k').Realize x ↔ Nonempty (RepIso (ofM (repOf x k)) (ofM (repOf x k'))) := by
  rw [iso_ofM_iff]
  unfold isoF
  rw [Formula.realize_iExs]
  simp only [Formula.realize_inf]
  constructor
  · rintro ⟨w, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hg := (realize_homF (B0 := B0) x w k k' false).1 (by simpa using h1)
    have hh := (realize_homF (B0 := B0) x w k' k true).1 (by simpa using h2)
    simp only [Bool.false_eq_true, if_false, if_true] at hg hh
    rw [realize_prodF] at h3 h4
    refine ⟨gOf w, hOf w, hg, hh, fun i => ?_, fun i => ?_⟩
    · ext a b
      have := h3 i a b
      rw [lift_oneV] at this
      simpa [gV, hV, gOf, hOf, Matrix.mul_apply] using this
    · ext a b
      have := h4 i a b
      rw [lift_oneV] at this
      simpa [gV, hV, gOf, hOf, Matrix.mul_apply] using this
  · rintro ⟨g, h, hg, hh, hhg, hgh⟩
    set w : Wv α → K := Sum.elim (fun y : Ev α => g y.1 y.2.1 y.2.2) (fun y : Ev α => h y.1 y.2.1 y.2.2)
    have hgw : gOf w = g := by funext i; ext a b; rfl
    have hhw : hOf w = h := by funext i; ext a b; rfl
    refine ⟨w, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have := (realize_homF (B0 := B0) x w k k' false).2 (by simpa [hgw] using hg)
      simpa using this
    · have := (realize_homF (B0 := B0) x w k' k true).2 (by simpa [hhw] using hh)
      simpa using this
    · rw [realize_prodF]
      intro i a b
      rw [lift_oneV]
      have := congrFun (congrFun (hhg i) a) b
      simpa [gV, hV, w, Matrix.mul_apply] using this
    · rw [realize_prodF]
      intro i a b
      rw [lift_oneV]
      have := congrFun (congrFun (hgh i) a) b
      simpa [gV, hV, w, Matrix.mul_apply] using this

/-- **The encoding**: `K ⊨ phiF B0 α N ↔ PhiN K B0 α N`. -/
theorem realize_phiF : (phiF B0 α N).Realize K ↔ PhiN K B0 α N := by
  classical
  unfold Sentence.Realize phiF
  rw [Formula.realize_iExs]
  simp only [Formula.realize_relabel, bodyF, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_not]
  have hcomp : ∀ x : Av B0 α N → K, (Sum.elim (default : Empty → K) x ∘ Sum.inr) = x := fun x => rfl
  simp only [hcomp, realize_indecF, realize_isoF]
  constructor
  · rintro ⟨x, hind, hiso⟩
    refine ⟨fun k => RepCl.mk (ofM (repOf x k)), fun k k' hkk => ?_, fun k => ⟨hind k, ?_⟩⟩
    · by_contra hne
      exact hiso ⟨(k, k'), hne⟩ (RepCl.mk_eq_iff.1 hkk)
    · rw [RepCl.dim_mk, dimN_ofM]
  · rintro ⟨f, hf, hfi⟩
    have hM : ∀ k, ∃ M : MR K B0 α, Nonempty (RepIso (Quotient.out (f k)) (ofM M)) := fun k =>
      exists_ofM _ (by have := (hfi k).2; rw [← RepCl.mk_out (f k)] at this; exact this)
    choose M hMi using hM
    refine ⟨fun y => M y.1 y.2.1 y.2.2.1 y.2.2.2, fun k => ?_, fun kk hiso => ?_⟩
    · have hrep : repOf (fun y : Av B0 α N => M y.1 y.2.1 y.2.2.1 y.2.2.2) k = M k := by
        funext q; ext a b; rfl
      rw [hrep]
      have := (hfi k).1
      rw [← RepCl.mk_out (f k)] at this
      exact IsIndec.of_iso this (hMi k).some
    · apply kk.2
      apply hf
      have hrep : ∀ k, repOf (fun y : Av B0 α N => M y.1 y.2.1 y.2.2.1 y.2.2.2) k = M k := by
        intro k; funext q; ext a b; rfl
      rw [hrep, hrep] at hiso
      rw [← RepCl.mk_out (f kk.1.1), ← RepCl.mk_out (f kk.1.2)]
      exact RepCl.mk_eq_iff.2 ⟨((hMi _).some.trans hiso.some).trans (hMi _).some.symm⟩

end Realize

/-! ### Transfer -/

/-- A sentence true in `\bar F_p` for every prime `p` holds in every algebraically closed field. -/
theorem transfer_sentence (ψ : Language.ring.Sentence)
    (h : ∀ (p : ℕ) [Fact p.Prime], letI := compatibleRingOfRing (Ω p); ψ.Realize (Ω p))
    (K : Type) [Field K] [IsAlgClosed K] : letI := compatibleRingOfRing K; ψ.Realize K := by
  letI := compatibleRingOfRing K
  have hACF : ∀ p : ℕ, p.Prime → Theory.ACF p ⊨ᵇ ψ := by
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    letI := compatibleRingOfRing (Ω p)
    exact ((FirstOrder.Field.ACF_isComplete (Or.inl hp)).realize_sentence_iff ψ (Ω p)).1 (h p)
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
  · haveI : CharP K (ringChar K) := ringChar.charP K
    exact ((FirstOrder.Field.ACF_isComplete (Or.inl hp)).realize_sentence_iff ψ K).2 (hACF _ hp)
  · haveI : CharP K 0 := h0 ▸ ringChar.charP K
    have h0' : Theory.ACF 0 ⊨ᵇ ψ := by
      rw [FirstOrder.Field.ACF_zero_realize_iff_infinite_ACF_prime_realize]
      have : {p : Nat.Primes | Theory.ACF p ⊨ᵇ ψ} = Set.univ := by
        ext p; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact hACF p p.2
      rw [this]
      exact Set.infinite_univ
    exact ((FirstOrder.Field.ACF_isComplete (Or.inr rfl)).realize_sentence_iff ψ K).2 h0'

/-! ### Kac's theorem over every algebraically closed field -/

lemma phiN_of_omega (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], PhiN (Ω p) B0 α N) (K : Type) [Field K] [IsAlgClosed K] :
    PhiN K B0 α N := by
  letI := compatibleRingOfRing K
  have := transfer_sentence (phiF B0 α N) (fun p _ => by
    letI := compatibleRingOfRing (Ω p)
    exact realize_phiF.2 (h p)) K
  exact realize_phiF.1 this

lemma not_phiN_of_omega (B0 : Mat n) (α : Fin n → ℕ) (N : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ¬ PhiN (Ω p) B0 α N) (K : Type) [Field K] [IsAlgClosed K] :
    ¬ PhiN K B0 α N := by
  letI := compatibleRingOfRing K
  have := transfer_sentence (phiF B0 α N).not (fun p _ => by
    letI := compatibleRingOfRing (Ω p)
    rw [Sentence.realize_not]
    exact fun h' => h p (realize_phiF.1 h')) K
  rw [Sentence.realize_not] at this
  exact fun h' => this (realize_phiF.2 h')

/-- **Kac's theorem** ([Kac80, Thm. 1, Thm. 2], [Kac83]) for a finite quiver `B0` without loops over an
algebraically closed field `K`, with `Δ⁺ = IsKMPosRoot (gcm B0)` the positive roots of the symmetric generalized
Cartan matrix of the underlying graph:
(a) there is an indecomposable representation of dimension `α` iff `α ∈ Δ⁺`;
(b) for a positive real root there is exactly one indecomposable up to isomorphism;
for a positive imaginary root there are infinitely many (`N` pairwise non-isomorphic ones for every `N`). -/
theorem kac_theorem (K : Type) [Field K] [IsAlgClosed K] (B0 : Mat n) (hl : LoopFree B0)
    (α : Fin n → ℕ) :
    (PhiN K B0 α 1 ↔ IsKMPosRoot (gcm B0) (toZ α)) ∧
    (IsPosRe (gcm B0) (toZ α) → PhiN K B0 α 1 ∧ ¬ PhiN K B0 α 2) ∧
    (IsPosIm (gcm B0) (toZ α) → ∀ N, PhiN K B0 α N) := by
  refine ⟨⟨fun h => ?_, fun h => phiN_of_omega B0 α 1 (fun p _ => (kac_omega p hl α).1.2 h) K⟩,
    fun h => ⟨phiN_of_omega B0 α 1 (fun p _ => ((kac_omega p hl α).2.1 h).1) K,
      not_phiN_of_omega B0 α 2 (fun p _ => ((kac_omega p hl α).2.1 h).2) K⟩,
    fun h N => phiN_of_omega B0 α N (fun p _ => (kac_omega p hl α).2.2 h N) K⟩
  by_contra hr
  exact not_phiN_of_omega B0 α 1 (fun p _ hp => hr ((kac_omega p hl α).1.1 hp)) K h

/-- **Kac's theorem**, stated with representations ([Kac80, Thm. 1, Thm. 2]): over an algebraically closed
field `K`, for a finite quiver without loops,
(a) the dimension vectors of indecomposable representations are exactly the positive roots `Δ⁺` of the
symmetric generalized Cartan matrix of the underlying graph;
(b) for a positive real root `α`, any two indecomposable representations of dimension `α` are isomorphic;
for a positive imaginary root there are `N` pairwise non-isomorphic indecomposables of dimension `α` for
every `N`. -/
theorem kac_theorem_rep (K : Type) [Field K] [IsAlgClosed K] (B0 : Mat n) (hl : LoopFree B0)
    (α : Fin n → ℕ) :
    (IsIndecDim K B0 (toZ α) ↔ IsKMPosRoot (gcm B0) (toZ α)) ∧
    (IsPosRe (gcm B0) (toZ α) → ∀ V W : Rep K B0, IsIndec V → IsIndec W → V.dimv = toZ α →
      W.dimv = toZ α → Nonempty (RepIso V W)) ∧
    (IsPosIm (gcm B0) (toZ α) → ∀ N, ∃ f : Fin N → Rep K B0, (∀ i, IsIndec (f i) ∧ (f i).dimv = toZ α) ∧
      ∀ i j, Nonempty (RepIso (f i) (f j)) → i = j) := by
  obtain ⟨ha, hb, hc⟩ := kac_theorem K B0 hl α
  have hout : ∀ c : RepCl K B0, c.Indec → c.dim = α →
      IsIndec (Quotient.out c) ∧ (Quotient.out c).dimv = toZ α := by
    intro c h1 h2
    rw [← RepCl.mk_out c] at h1 h2
    exact ⟨h1, by rw [dimv_eq_toZ]; exact congrArg toZ h2⟩
  have hphi1 : PhiN K B0 α 1 ↔ IsIndecDim K B0 (toZ α) := by
    constructor
    · rintro ⟨f, -, hf⟩
      exact ⟨_, (hout (f 0) (hf 0).1 (hf 0).2).1, (hout (f 0) (hf 0).1 (hf 0).2).2⟩
    · rintro ⟨V, hV, hd⟩
      refine ⟨fun _ => RepCl.mk V, fun a b _ => Subsingleton.elim a b, fun _ => ⟨hV, ?_⟩⟩
      apply toZ_injective
      rw [RepCl.dim_mk, ← dimv_eq_toZ, hd]
  refine ⟨hphi1.symm.trans ha, fun hre V W hV hW hVd hWd => ?_, fun him N => ?_⟩
  · by_contra hne
    apply (hb hre).2
    refine ⟨![RepCl.mk V, RepCl.mk W], fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (RepCl.mk_eq_iff.1 hij) hne
      · exact absurd (RepCl.mk_eq_iff.1 hij.symm) hne
      · rfl
    · fin_cases i
      · refine ⟨hV, toZ_injective ?_⟩
        show toZ (RepCl.mk V).dim = toZ α
        rw [RepCl.dim_mk, ← dimv_eq_toZ, hVd]
      · refine ⟨hW, toZ_injective ?_⟩
        show toZ (RepCl.mk W).dim = toZ α
        rw [RepCl.dim_mk, ← dimv_eq_toZ, hWd]
  · obtain ⟨f, hf, hfi⟩ := hc him N
    refine ⟨fun i => Quotient.out (f i), fun i => hout (f i) (hfi i).1 (hfi i).2, fun i j hij => hf ?_⟩
    rw [← RepCl.mk_out (f i), ← RepCl.mk_out (f j)]
    exact RepCl.mk_eq_iff.2 hij

end

end QuiverMutation.KacThm
