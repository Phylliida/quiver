import Mathlib

/-!
# Gate dynamics and legal gate words (P6 proof, §1.3 Lemma 2, §3.2 condition (7) and Lemma 4)

Gates are `(r, false) = A_r` and `(r, true) = B_r`. A sign pattern `χ` is recorded by the set `N` of
negative gates; `χ_i`, `τ_i` (product over the gates of the same type), `ρ_i` (product over the two
gates of the branch) and `ε` (product of all signs) are computed from `N`.

* `Legal N i`: condition (7), `χ_i = τ_i ∧ ρ_i = ε`.
* `blocks_of_legal` (**Lemma 4**): a legal gate word from the hub back to the hub, with consecutive
  gates distinct, is a concatenation of words `i, i', i, i'` (`i'` the partner of `i`).
* `gstep`, `gate_word_AB`, `gate_word_BA` (**Lemma 2**): the dynamics (1) of `(z, u)`; both orders
  `ABAB`, `BABA` map `(z, 0)` at the hub to `(F_r z, 0)` at the hub.
-/

namespace CounterSim

variable {β : Type*} [DecidableEq β]

/-- Gates: `(r, false)` is `A_r`, `(r, true)` is `B_r`. -/
abbrev Gate (β : Type*) := β × Bool

/-- The partner gate (the other gate of the same branch). -/
def partner (i : Gate β) : Gate β := (i.1, !i.2)

@[simp] lemma partner_partner (i : Gate β) : partner (partner i) = i := by simp [partner]

lemma partner_ne (i : Gate β) : partner i ≠ i := by
  intro h; have := congrArg Prod.snd h; simp [partner] at this

/-- `χ_i`. -/
def chi (N : Finset (Gate β)) (i : Gate β) : ℤ := if i ∈ N then -1 else 1

/-- `τ_i`: product of the signs of all gates of the same type as `i`. -/
def tau (N : Finset (Gate β)) (i : Gate β) : ℤ := (-1) ^ (N.filter (fun j => j.2 = i.2)).card

/-- `ρ_i = χ_{A_r} χ_{B_r}` for the branch `r` of `i`. -/
def rho (N : Finset (Gate β)) (i : Gate β) : ℤ := (-1) ^ (N.filter (fun j => j.1 = i.1)).card

/-- `ε`: product of all signs. -/
def eps (N : Finset (Gate β)) : ℤ := (-1) ^ N.card

/-- Condition (7): a complete firing of gate `i` is legal at `N`. -/
def Legal (N : Finset (Gate β)) (i : Gate β) : Prop := chi N i = tau N i ∧ rho N i = eps N

/-- Toggle the sign of gate `i`. -/
def tog (N : Finset (Gate β)) (i : Gate β) : Finset (Gate β) :=
  if i ∈ N then N.erase i else insert i N

/-- All gates of the word are legal when fired in turn from `N`. -/
def LegalRun : Finset (Gate β) → List (Gate β) → Prop
  | _, [] => True
  | N, i :: w => Legal N i ∧ LegalRun (tog N i) w

/-- Concatenations of four-gate words `i, i', i, i'`. -/
inductive Blocks : List (Gate β) → Prop
  | nil : Blocks []
  | cons (i : Gate β) {w : List (Gate β)} : Blocks w → Blocks (i :: partner i :: i :: partner i :: w)

lemma eps_neg_one_pow (n : ℕ) : ((-1 : ℤ) ^ n = 1 ∨ (-1 : ℤ) ^ n = -1) := by
  rcases Nat.even_or_odd n with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

/-! ### The reachable patterns -/

lemma tog_empty (i : Gate β) : tog ∅ i = {i} := by simp [tog]

lemma tog_single_partner (i : Gate β) : tog {i} (partner i) = {i, partner i} := by
  simp [tog, partner_ne i, Finset.pair_comm]

lemma tog_pair_self (i : Gate β) : tog {i, partner i} i = {partner i} := by
  have hne := partner_ne i
  simp only [tog, Finset.mem_insert, Finset.mem_singleton, true_or, if_true]
  ext j
  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h2 h1
    · exact h2
  · rintro rfl; exact ⟨hne, Or.inr rfl⟩

lemma tog_single_self (i : Gate β) : tog {i} i = ∅ := by simp [tog]

lemma legal_empty (i : Gate β) : Legal ∅ i := by simp [Legal, chi, tau, rho, eps]

lemma legal_single_iff (i j : Gate β) : Legal {i} j ↔ j = i ∨ j = partner i := by
  obtain ⟨r, a⟩ := i
  obtain ⟨r', b⟩ := j
  simp only [Legal, chi, tau, rho, eps, partner, Finset.mem_singleton, Prod.mk.injEq,
    Finset.card_singleton, pow_one]
  by_cases hr : r' = r
  · subst hr
    cases a <;> cases b <;> simp [Finset.filter_singleton]
  · simp only [hr, false_and, if_false, Finset.filter_singleton, Ne.symm hr, if_false,
      Finset.card_empty, pow_zero, false_or]
    simp

lemma legal_pair_iff (i j : Gate β) : Legal {i, partner i} j → j = i ∨ j = partner i := by
  obtain ⟨r, a⟩ := i
  obtain ⟨r', b⟩ := j
  intro h
  have h1 := h.1
  simp only [chi, tau, partner, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1
  by_cases hr : r' = r
  · subst hr
    cases a <;> cases b <;> simp [partner]
  · exfalso
    simp only [hr, false_and, or_self, if_false] at h1
    have : (Finset.filter (fun j : Gate β => j.2 = b) {(r, a), (r, !a)}) = {(r, b)} := by
      ext ⟨x, y⟩
      cases a <;> cases b <;> cases y <;> simp
    rw [this, Finset.card_singleton, pow_one] at h1
    omega

/-- The four-gate word is legal. -/
lemma legalRun_block (i : Gate β) (w : List (Gate β)) (hw : LegalRun ∅ w) :
    LegalRun ∅ (i :: partner i :: i :: partner i :: w) := by
  refine ⟨legal_empty i, ?_⟩
  rw [tog_empty]
  refine ⟨(legal_single_iff _ _).2 (Or.inr rfl), ?_⟩
  rw [tog_single_partner]
  refine ⟨?_, ?_⟩
  · -- `i` is legal at `{i, i'}`
    obtain ⟨r, a⟩ := i
    have : ∀ (f : Gate β → Prop) [DecidablePred f], f (r, a) → f (r, !a) →
        (Finset.filter f {(r, a), (r, !a)}) = {(r, a), (r, !a)} := by
      intro f _ h1 h2; rw [Finset.filter_true_of_mem]; intro x hx; simp at hx
      rcases hx with rfl | rfl <;> assumption
    have hne : ((r, a) : Gate β) ≠ (r, !a) := by simp
    have hc : ({(r, a), (r, !a)} : Finset (Gate β)).card = 2 := Finset.card_pair hne
    have htau : (Finset.filter (fun j : Gate β => j.2 = a) {(r, a), (r, !a)}) = {(r, a)} := by
      ext ⟨x, y⟩; cases a <;> cases y <;> simp
    simp only [Legal, chi, tau, rho, eps, partner, Finset.mem_insert, Finset.mem_singleton, true_or,
      if_true, htau, Finset.card_singleton, pow_one, this (fun j => j.1 = r) rfl rfl, hc]
    norm_num
  · rw [tog_pair_self]
    refine ⟨(legal_single_iff _ _).2 (Or.inl rfl), ?_⟩
    rw [tog_single_self]
    exact hw

/-- **Lemma 4.** A legal gate word from the hub back to the hub, with consecutive gates distinct,
is a concatenation of four-gate words. -/
theorem blocks_of_legal : ∀ (w : List (Gate β)), LegalRun ∅ w → w.IsChain (· ≠ ·) →
    w.foldl tog ∅ = ∅ → Blocks w
  | [], _, _, _ => Blocks.nil
  | [i], _, _, hf => by simp [tog_empty] at hf
  | [i, j], ⟨_, hj, _⟩, hc, hf => by
    simp only [List.foldl_cons, List.foldl_nil, tog_empty] at hf
    have hji : j ≠ i := fun h => (List.isChain_cons_cons.1 hc).1 h.symm
    rcases (legal_single_iff i j).1 hj with rfl | rfl
    · exact absurd rfl hji
    · simp [tog_single_partner] at hf
  | [i, j, k], ⟨_, hj, hk, _⟩, hc, hf => by
    simp only [List.foldl_cons, List.foldl_nil, tog_empty] at hf hj hk
    have hji : j ≠ i := fun h => (List.isChain_cons_cons.1 hc).1 h.symm
    rcases (legal_single_iff i j).1 hj with rfl | rfl
    · exact absurd rfl hji
    rw [tog_single_partner] at hk hf
    have hkj : k ≠ partner i := fun h => (List.isChain_cons_cons.1
      (List.isChain_cons_cons.1 hc).2).1 h.symm
    rcases legal_pair_iff i k hk with rfl | rfl
    · simp [tog_pair_self] at hf
    · exact absurd rfl hkj
  | i :: j :: k :: l :: w, ⟨_, hj, hk, hl, hw⟩, hc, hf => by
    simp only [List.foldl_cons, tog_empty] at hf hj hk hl hw
    have hc1 := List.isChain_cons_cons.1 hc
    have hc2 := List.isChain_cons_cons.1 hc1.2
    have hc3 := List.isChain_cons_cons.1 hc2.2
    rcases (legal_single_iff i j).1 hj with rfl | rfl
    · exact absurd rfl hc1.1
    rw [tog_single_partner] at hk hl hw hf
    rcases legal_pair_iff i k hk with rfl | rfl
    · rw [tog_pair_self] at hl hw hf
      rcases (legal_single_iff _ l).1 hl with rfl | rfl
      · rw [tog_single_self] at hw hf
        exact Blocks.cons k (blocks_of_legal w hw hc3.2.tail hf)
      · simp at hc3
    · exact absurd rfl hc2.1

/-! ### The dynamics (1) of `(z, u)` and Lemma 2 -/

/-- Gate-level state: the vector `z`, the scratch `u` and the negative set `N`. -/
@[ext] structure GS (β Z : Type*) where
  z : Z
  u : ℤ
  N : Finset (Gate β)

variable {Z : Type*} [AddCommGroup Z]

/-- One gate firing, (1): `A_r: u ← u + ε t_r(z)`, `B_r: z ← z − ε sgn(u) d_r`, then toggle. -/
def gstep (t : β → Z → ℤ) (d : β → Z) (σ : GS β Z) (i : Gate β) : GS β Z :=
  match i.2 with
  | false => ⟨σ.z, σ.u + eps σ.N * t i.1 σ.z, tog σ.N i⟩
  | true => ⟨σ.z - (eps σ.N * σ.u.sign) • d i.1, σ.u, tog σ.N i⟩

omit [DecidableEq β] in
lemma eps_single (i : Gate β) : eps {i} = -1 := by simp [eps]

lemma eps_pair (i : Gate β) : eps {i, partner i} = 1 := by
  simp [eps, Finset.card_pair (partner_ne i).symm]

/-- **Lemma 2** (order `A B A B`). -/
theorem gate_word_AB (t : β → Z → ℤ) (d : β → Z) (r : β) (z : Z)
    (ht : t r z = 0 ∨ t r z = 1 ∨ t r z = -1) (hF : t r (z + t r z • d r) = -t r z) :
    [((r, false) : Gate β), (r, true), (r, false), (r, true)].foldl (gstep t d) ⟨z, 0, ∅⟩ =
      ⟨z + t r z • d r, 0, ∅⟩ := by
  have hsg : (t r z).sign = t r z := by rcases ht with h | h | h <;> rw [h] <;> rfl
  have hp : partner ((r, false) : Gate β) = (r, true) := rfl
  simp only [List.foldl_cons, List.foldl_nil, gstep, tog_empty]
  rw [← hp, tog_single_partner, hp]
  have hpe : eps ({(r, false), (r, true)} : Finset (Gate β)) = 1 := by
    rw [← hp]; exact eps_pair _
  have h3 : tog ({(r, false), (r, true)} : Finset (Gate β)) (r, false) = {(r, true)} := by
    rw [← hp]; exact tog_pair_self _
  rw [h3, tog_single_self, eps_single, eps_single, hpe, eps]
  simp only [Finset.card_empty, pow_zero, one_mul, zero_add, neg_one_mul, hsg, neg_smul,
    sub_neg_eq_add]
  have hF' : t r (z + t r z • d r) = -t r z := hF
  simp [hF']

/-- **Lemma 2** (order `B A B A`). -/
theorem gate_word_BA (t : β → Z → ℤ) (d : β → Z) (r : β) (z : Z)
    (ht : t r z = 0 ∨ t r z = 1 ∨ t r z = -1) (hF : t r (z + t r z • d r) = -t r z) :
    [((r, true) : Gate β), (r, false), (r, true), (r, false)].foldl (gstep t d) ⟨z, 0, ∅⟩ =
      ⟨z + t r z • d r, 0, ∅⟩ := by
  have hsg : (-t r z).sign = -t r z := by rcases ht with h | h | h <;> rw [h] <;> rfl
  have hp : partner ((r, true) : Gate β) = (r, false) := rfl
  simp only [List.foldl_cons, List.foldl_nil, gstep, tog_empty]
  rw [← hp, tog_single_partner, hp]
  have hpe : eps ({(r, true), (r, false)} : Finset (Gate β)) = 1 := by
    rw [← hp]; exact eps_pair _
  have h3 : tog ({(r, true), (r, false)} : Finset (Gate β)) (r, true) = {(r, false)} := by
    rw [← hp]; exact tog_pair_self _
  rw [h3, tog_single_self, eps_single, eps_single, hpe, eps]
  simp only [Finset.card_empty, pow_zero, one_mul, zero_add, Int.sign_zero, mul_zero, zero_smul,
    sub_zero, neg_one_mul, hsg, neg_smul, sub_neg_eq_add]
  simp [hF]

end CounterSim
